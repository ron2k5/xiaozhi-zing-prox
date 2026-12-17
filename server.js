const express = require('express');
const axios = require('axios');
const crypto = require('crypto');
const { ZingMp3 } = require('zingmp3-api-full');

const app = express();
const PORT = process.env.PORT || 5005;

// Bộ nhớ tạm lưu link stream trong 15 phút để ESP32 chỉ cần gọi URL ngắn /play/<id>.mp3
const streamCache = new Map();
const CACHE_TTL_MS = 15 * 60 * 1000;

let cachedScClientId = null;
let cachedScClientTime = 0;

function saveStreamEntry(entry) {
  const now = Date.now();
  for (const [k, v] of streamCache.entries()) {
    if (now - v.createdAt > CACHE_TTL_MS) streamCache.delete(k);
  }
  if (streamCache.size > 100) {
    const oldestKey = streamCache.keys().next().value;
    streamCache.delete(oldestKey);
  }
  const id = crypto.randomBytes(8).toString('hex');
  streamCache.set(id, { ...entry, createdAt: now });
  return id;
}

async function getSoundCloudClientId() {
  if (cachedScClientId && Date.now() - cachedScClientTime < 6 * 3600 * 1000) {
    return cachedScClientId;
  }
  const home = await axios.get('https://soundcloud.com', {
    timeout: 10000,
    headers: { 'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36' },
  });
  const scripts = [...home.data.matchAll(/<script[^>]+src="(https:\/\/a-v2\.sndcdn\.com\/assets\/[^"]+\.js)"/g)]
    .map((m) => m[1]);

  for (const scriptUrl of scripts.reverse().slice(0, 6)) {
    try {
      const js = await axios.get(scriptUrl, { timeout: 10000 });
      const match = js.data.match(/client_id\s*[:=]\s*["']([a-zA-Z0-9]{32})["']/);
      if (match && match[1]) {
        cachedScClientId = match[1];
        cachedScClientTime = Date.now();
        return cachedScClientId;
      }
    } catch (_) {}
  }
  throw new Error('Cannot extract SoundCloud client_id');
}

async function searchSoundCloud(keyword) {
  const clientId = await getSoundCloudClientId();
  const { data } = await axios.get('https://api-v2.soundcloud.com/search/tracks', {
    params: { q: keyword, client_id: clientId, limit: 10 },
    timeout: 10000,
    headers: { 'User-Agent': 'Mozilla/5.0' },
  });

  const tracks = data?.collection || [];
  for (const t of tracks) {
    // Bỏ qua bài nghe thử 30s (SoundCloud Go+) hoặc đoạn quá ngắn
    if (t.policy === 'SNIP' || t.monetization_model === 'SUB_HIGH_TIER') continue;
    if (!t.duration || t.duration < 45000) continue;

    const transcodings = t.media?.transcodings || [];
    // Ưu tiên MP3 progressive, dự phòng sang MP3 HLS (vẫn là các mảnh MP3 nối tiếp)
    const picked =
      transcodings.find(
        (x) => x.format?.protocol === 'progressive' && x.format?.mime_type?.includes('mpeg') && !x.snipped
      ) ||
      transcodings.find(
        (x) => x.format?.protocol === 'hls' && x.format?.mime_type?.includes('mpeg') && !x.snipped
      );

    if (!picked?.url) continue;

    try {
      const meta = await axios.get(picked.url, {
        params: { client_id: clientId },
        timeout: 10000,
        headers: { 'User-Agent': 'Mozilla/5.0' },
      });
      if (meta.data?.url) {
        return {
          title: t.title || keyword,
          artist: t.user?.username || '',
          duration: Math.round((t.duration || 0) / 1000),
          url: meta.data.url,
          type: picked.format.protocol, // 'progressive' | 'hls'
          referer: 'https://soundcloud.com/',
        };
      }
    } catch (_) {}
  }
  return null;
}

app.get('/', (req, res) => res.status(200).send('Xiaozhi Music Proxy OK'));
app.get('/health', (req, res) => res.status(200).send('OK'));

app.get('/stream_pcm', async (req, res) => {
  const song = (req.query.song || '').trim();
  const artist = (req.query.artist || '').trim();
  const keyword = artist ? `${song} ${artist}` : song;
  if (!keyword) {
    return res.status(400).json({ error: 'Missing song query' });
  }

  let zingLyricId = null;
  let zingReason = '';

  // 1. Thử lấy từ Zing MP3 trước
  try {
    const search = await ZingMp3.search(keyword);
    const songs = search?.data?.songs || [];
    if (songs.length > 0) {
      zingLyricId = songs[0].encodeId || null;
      for (const item of songs.slice(0, 5)) {
        try {
          const stream = await ZingMp3.getSong(item.encodeId);
          const url128 = stream?.data?.['128'];
          if (stream?.err === 0 && typeof url128 === 'string' && url128.startsWith('http')) {
            const id = saveStreamEntry({
              url: url128,
              type: 'progressive',
              referer: 'https://zingmp3.vn/',
            });
            return res.json({
              title: item.title || song,
              artist: item.artistsNames || artist || '',
              audio_url: `/play/${id}.mp3`,
              lyric_url: item.encodeId ? `/lyric?id=${encodeURIComponent(item.encodeId)}` : '',
              duration: item.duration || 0,
              source: 'zingmp3',
            });
          } else {
            zingReason = stream?.msg || `err=${stream?.err}`;
          }
        } catch (e) {
          zingReason = e.message;
        }
      }
    }
  } catch (e) {
    zingReason = e.message;
  }

  // 2. Dự phòng sang SoundCloud (MP3 full bài, không bị chặn IP trên Render)
  try {
    const sc = await searchSoundCloud(keyword);
    if (sc) {
      const id = saveStreamEntry({
        url: sc.url,
        type: sc.type,
        referer: sc.referer,
      });
      return res.json({
        title: sc.title,
        artist: sc.artist,
        audio_url: `/play/${id}.mp3`,
        lyric_url: zingLyricId ? `/lyric?id=${encodeURIComponent(zingLyricId)}` : '',
        duration: sc.duration,
        source: `soundcloud_${sc.type}`,
      });
    }
  } catch (err) {
    console.error('SoundCloud error:', err.message);
    return res.status(502).json({
      error: 'Both Zing MP3 and SoundCloud failed',
      zing_reason: zingReason,
      sc_reason: err.message,
    });
  }

  return res.status(404).json({
    error: 'No playable MP3 stream found',
    zing_reason: zingReason,
  });
});

app.get('/play/:token', async (req, res) => {
  const id = req.params.token.replace(/\.mp3$/i, '');
  const entry = streamCache.get(id);
  if (!entry) {
    return res.status(404).send('Stream link expired');
  }

  let aborted = false;
  req.on('close', () => {
    aborted = true;
  });

  try {
    if (entry.type === 'hls') {
      const playlist = await axios.get(entry.url, {
        timeout: 10000,
        responseType: 'text',
        headers: { 'User-Agent': 'Mozilla/5.0' },
      });
      const segments = playlist.data
        .split('\n')
        .map((line) => line.trim())
        .filter((line) => line && !line.startsWith('#'));

      if (segments.length === 0) {
        return res.status(502).send('Empty HLS playlist');
      }

      res.setHeader('Content-Type', 'audio/mpeg');
      res.setHeader('Cache-Control', 'no-cache');

      for (const seg of segments) {
        if (aborted) break;
        const segUrl = seg.startsWith('http') ? seg : new URL(seg, entry.url).toString();
        const chunk = await axios.get(segUrl, {
          responseType: 'arraybuffer',
          timeout: 15000,
          headers: { 'User-Agent': 'Mozilla/5.0' },
        });
        if (aborted) break;
        const ok = res.write(Buffer.from(chunk.data));
        if (!ok) {
          await new Promise((resolve) => {
            const done = () => {
              res.off('drain', done);
              req.off('close', done);
              resolve();
            };
            res.once('drain', done);
            req.once('close', done);
          });
        }
      }
      if (!aborted) res.end();
      return;
    }

    // Phát trực tiếp MP3 progressive
    const upstream = await axios({
      method: 'GET',
      url: entry.url,
      responseType: 'stream',
      maxRedirects: 5,
      timeout: 15000,
      headers: {
        'User-Agent': 'Mozilla/5.0',
        Referer: entry.referer || 'https://soundcloud.com/',
      },
    });
    res.setHeader('Content-Type', upstream.headers['content-type'] || 'audio/mpeg');
    if (upstream.headers['content-length']) {
      res.setHeader('Content-Length', upstream.headers['content-length']);
    }
    upstream.data.pipe(res);
    req.on('close', () => {
      if (!res.writableEnded) upstream.data.destroy();
    });
  } catch (err) {
    console.error('play error:', err.message);
    if (!res.headersSent) res.status(502).send('Stream failed');
    else res.end();
  }
});

app.get('/lyric', async (req, res) => {
  try {
    const id = req.query.id;
    if (!id) return res.status(400).send('');
    const data = await ZingMp3.getLyric(id);
    const lrcUrl = data?.data?.file;
    if (!lrcUrl) return res.status(404).send('');
    const lrc = await axios.get(lrcUrl, { responseType: 'text', timeout: 10000 });
    res.setHeader('Content-Type', 'text/plain; charset=utf-8');
    res.send(lrc.data);
  } catch (_) {
    res.status(404).send('');
  }
});

app.listen(PORT, '0.0.0.0', () => {
  console.log(`Xiaozhi Music Proxy running on port ${PORT}`);
});
