const express = require('express');
const axios = require('axios');
const crypto = require('crypto');
const { ZingMp3 } = require('zingmp3-api-full');

const app = express();
const PORT = process.env.PORT || 5005;

const SC_HEADERS = {
  'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36',
  Origin: 'https://soundcloud.com',
  Referer: 'https://soundcloud.com/',
};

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

async function getSoundCloudClientId(forceRefresh = false) {
  if (!forceRefresh && cachedScClientId && Date.now() - cachedScClientTime < 6 * 3600 * 1000) {
    return cachedScClientId;
  }
  const home = await axios.get('https://soundcloud.com', {
    timeout: 10000,
    headers: { 'User-Agent': SC_HEADERS['User-Agent'] },
  });
  const scripts = [...home.data.matchAll(/<script[^>]+src="(https:\/\/a-v2\.sndcdn\.com\/assets\/[^"]+\.js)"/g)]
    .map((m) => m[1]);

  for (const scriptUrl of scripts.reverse().slice(0, 10)) {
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

async function fetchScTracks(keyword, clientId) {
  return axios.get('https://api-v2.soundcloud.com/search/tracks', {
    params: { q: keyword, client_id: clientId, limit: 20, offset: 0 },
    timeout: 10000,
    headers: SC_HEADERS,
  });
}

async function searchSoundCloud(keyword) {
  let clientId = await getSoundCloudClientId(false);
  let res;
  try {
    res = await fetchScTracks(keyword, clientId);
  } catch (err) {
    const status = err.response?.status;
    if (status === 401 || status === 403) {
      // Làm mới client_id nếu ID cũ hết hạn hoặc khớp nhầm chuỗi
      clientId = await getSoundCloudClientId(true);
      res = await fetchScTracks(keyword, clientId);
    } else {
      throw err;
    }
  }

  const tracks = res.data?.collection || [];
  const debug = {
    total_tracks: tracks.length,
    client_id_prefix: clientId.slice(0, 6),
    tried: [],
    errors: [],
  };

  for (const t of tracks) {
    const transcodings = t.media?.transcodings || [];
    const picked =
      transcodings.find(
        (x) =>
          x.format?.protocol === 'progressive' &&
          (x.format?.mime_type || '').toLowerCase().includes('mpeg') &&
          !x.snipped
      ) ||
      transcodings.find(
        (x) =>
          x.format?.protocol === 'hls' &&
          (x.format?.mime_type || '').toLowerCase().includes('mpeg') &&
          !x.snipped
      );

    if (debug.tried.length < 6) {
      debug.tried.push({
        title: t.title,
        policy: t.policy,
        duration_s: Math.round((t.duration || 0) / 1000),
        has_auth: Boolean(t.track_authorization),
        formats: transcodings.map(
          (x) => `${x.format?.protocol}:${x.format?.mime_type}${x.snipped ? ':SNIP' : ''}`
        ),
        picked: picked ? picked.format?.protocol : null,
      });
    }

    if (t.policy === 'SNIP' || t.policy === 'BLOCK') continue;
    if (!t.duration || t.duration < 40000) continue;
    if (!picked?.url) continue;

    try {
      const params = { client_id: clientId };
      if (t.track_authorization) {
        params.track_authorization = t.track_authorization;
      }
      const meta = await axios.get(picked.url, {
        params,
        timeout: 10000,
        headers: SC_HEADERS,
      });
      if (meta.data?.url) {
        return {
          track: {
            title: t.title || keyword,
            artist: t.user?.username || '',
            duration: Math.round((t.duration || 0) / 1000),
            url: meta.data.url,
            type: picked.format.protocol, // 'progressive' | 'hls'
            referer: 'https://soundcloud.com/',
          },
          debug,
        };
      } else {
        debug.errors.push({ title: t.title, msg: 'Empty stream URL in meta response' });
      }
    } catch (e) {
      debug.errors.push({
        title: t.title,
        status: e.response?.status || null,
        msg: e.message,
      });
    }
  }

  return { track: null, debug };
}

app.get('/', (req, res) => res.status(200).send('Xiaozhi Music Proxy OK'));
app.get('/health', (req, res) => res.status(200).send('OK'));

app.get('/debug', async (req, res) => {
  const song = (req.query.song || 'lac troi').trim();
  try {
    const result = await searchSoundCloud(song);
    res.json({
      found: Boolean(result.track),
      track_title: result.track?.title || null,
      track_type: result.track?.type || null,
      debug: result.debug,
    });
  } catch (err) {
    res.status(500).json({
      error: err.message,
      status: err.response?.status || null,
    });
  }
});

app.get('/stream_pcm', async (req, res) => {
  const song = (req.query.song || '').trim();
  const artist = (req.query.artist || '').trim();
  const keyword = artist ? `${song} ${artist}` : song;
  if (!keyword) {
    return res.status(400).json({ error: 'Missing song query' });
  }

  let zingLyricId = null;
  let zingReason = '';

  // 1. Thử lấy từ Zing MP3 trước (và giữ ID bài hát để lấy lời .lrc)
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
            zingReason = String(stream?.msg || `err=${stream?.err}`);
            if (zingReason.toLowerCase().includes('quốc gia')) {
              break;
            }
          }
        } catch (e) {
          zingReason = e.message;
        }
      }
    }
  } catch (e) {
    zingReason = e.message;
  }

  // 2. Dự phòng sang SoundCloud (MP3 full bài)
  try {
    const sc = await searchSoundCloud(keyword);
    if (sc.track) {
      const id = saveStreamEntry({
        url: sc.track.url,
        type: sc.track.type,
        referer: sc.track.referer,
      });
      return res.json({
        title: sc.track.title,
        artist: sc.track.artist,
        audio_url: `/play/${id}.mp3`,
        lyric_url: zingLyricId ? `/lyric?id=${encodeURIComponent(zingLyricId)}` : '',
        duration: sc.track.duration,
        source: `soundcloud_${sc.track.type}`,
      });
    }
    return res.status(404).json({
      error: 'No playable MP3 stream found',
      zing_reason: zingReason,
      sc_debug: sc.debug,
    });
  } catch (err) {
    console.error('SoundCloud error:', err.message);
    return res.status(502).json({
      error: 'Both Zing MP3 and SoundCloud failed',
      zing_reason: zingReason,
      sc_status: err.response?.status || null,
      sc_reason: err.message,
    });
  }
});

app.get('/play/:token', async (req, res) => {
  const id = req.params.token.replace(/\.mp3$/i, '');
  const entry = streamCache.get(id);
  if (!entry) {
    return res.status(404).send('Stream link expired');
  }

  let aborted = false;
  res.on('close', () => {
    if (!res.writableEnded) aborted = true;
  });

  try {
    if (entry.type === 'hls') {
      const playlist = await axios.get(entry.url, {
        timeout: 10000,
        responseType: 'text',
        headers: { 'User-Agent': SC_HEADERS['User-Agent'], Referer: entry.referer },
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
      res.setHeader('Accept-Ranges', 'none');

      for (const seg of segments) {
        if (aborted) break;
        const segUrl = seg.startsWith('http') ? seg : new URL(seg, entry.url).toString();
        const chunk = await axios.get(segUrl, {
          responseType: 'arraybuffer',
          timeout: 15000,
          headers: { 'User-Agent': SC_HEADERS['User-Agent'], Referer: entry.referer },
        });
        if (aborted) break;
        const ok = res.write(Buffer.from(chunk.data));
        if (!ok) {
          await new Promise((resolve) => {
            const done = () => {
              res.off('drain', done);
              res.off('close', done);
              resolve();
            };
            res.once('drain', done);
            res.once('close', done);
          });
        }
      }
      if (!aborted && !res.writableEnded) res.end();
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
        'User-Agent': SC_HEADERS['User-Agent'],
        Referer: entry.referer || 'https://soundcloud.com/',
      },
    });
    res.setHeader('Content-Type', upstream.headers['content-type'] || 'audio/mpeg');
    if (upstream.headers['content-length']) {
      res.setHeader('Content-Length', upstream.headers['content-length']);
    }
    upstream.data.on('error', (err) => {
      console.error('upstream stream error:', err.message);
      if (!res.writableEnded) res.end();
    });
    res.on('close', () => {
      if (!res.writableEnded) upstream.data.destroy();
    });
    upstream.data.pipe(res);
  } catch (err) {
    console.error('play error:', err.message);
    if (!res.headersSent) res.status(502).send('Stream failed');
    else if (!res.writableEnded) res.end();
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
