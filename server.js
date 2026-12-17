const express = require('express');
const axios = require('axios');
const crypto = require('crypto');
const fs = require('fs');
const os = require('os');
const { spawn, execFile } = require('child_process');
const ffmpegPath = require('ffmpeg-static');
const { ZingMp3 } = require('zingmp3-api-full');

const app = express();
const PORT = process.env.PORT || 5005;

if (ffmpegPath) {
  try { fs.chmodSync(ffmpegPath, 0o755); } catch (_) {}
}

const SC_HEADERS = {
  'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36',
  Origin: 'https://soundcloud.com',
  Referer: 'https://soundcloud.com/',
};

const streamCache = new Map();
const CACHE_TTL_MS = 15 * 60 * 1000;
let lastPlayError = null;
let cachedScClientId = null;
let cachedScClientTime = 0;

function saveStreamEntry(entry) {
  const now = Date.now();
  for (const [k, v] of streamCache.entries()) {
    if (now - v.createdAt > CACHE_TTL_MS) streamCache.delete(k);
  }
  if (streamCache.size > 80) streamCache.delete(streamCache.keys().next().value);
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

function rankTranscodings(transcodings) {
  const valid = transcodings.filter((x) => {
    if (!x || !x.url || x.snipped) return false;
    const proto = (x.format?.protocol || '').toLowerCase();
    const mime = (x.format?.mime_type || '').toLowerCase();
    if (proto.includes('encrypted') || mime.includes('mpegurl')) return false;
    return mime.startsWith('audio/mpeg') || mime.startsWith('audio/mp4') || mime.startsWith('audio/ogg');
  });
  const score = (x) => {
    const proto = (x.format?.protocol || '').toLowerCase();
    const mime = (x.format?.mime_type || '').toLowerCase();
    if (proto === 'progressive' && mime.startsWith('audio/mpeg')) return 1;
    if (proto === 'hls' && mime.startsWith('audio/mpeg')) return 2;
    if (proto === 'progressive' && mime.startsWith('audio/mp4')) return 3;
    if (proto === 'hls' && mime.startsWith('audio/mp4')) return 4;
    return 5;
  };
  return valid.sort((a, b) => score(a) - score(b));
}

async function searchSoundCloud(keyword) {
  let clientId = await getSoundCloudClientId(false);
  let res;
  try {
    res = await fetchScTracks(keyword, clientId);
  } catch (err) {
    const status = err.response?.status;
    if (status === 401 || status === 403) {
      clientId = await getSoundCloudClientId(true);
      res = await fetchScTracks(keyword, clientId);
    } else {
      throw err;
    }
  }
  const rawTracks = res.data?.collection || [];
  const wantsMix = /(nonstop|mix|remix|dj|medley)/i.test(keyword);
  const orderedTracks = [...rawTracks].sort((a, b) => {
    const aLong = !wantsMix && (a.duration || 0) > 600000 ? 1 : 0;
    const bLong = !wantsMix && (b.duration || 0) > 600000 ? 1 : 0;
    return aLong - bLong;
  });
  const debug = { total_tracks: rawTracks.length, errors: [] };
  for (const t of orderedTracks) {
    if (t.policy === 'SNIP' || t.policy === 'BLOCK' || !t.duration || t.duration < 40000) continue;
    for (const picked of rankTranscodings(t.media?.transcodings || [])) {
      try {
        const params = { client_id: clientId };
        if (t.track_authorization) params.track_authorization = t.track_authorization;
        const meta = await axios.get(picked.url, { params, timeout: 10000, headers: SC_HEADERS });
        if (meta.data?.url) {
          const proto = (picked.format?.protocol || '').toLowerCase();
          const mime = (picked.format?.mime_type || '').toLowerCase();
          const isDirectMp3 = proto === 'progressive' && mime.startsWith('audio/mpeg');
          return {
            track: {
              title: t.title || keyword,
              artist: t.user?.username || '',
              duration: Math.round((t.duration || 0) / 1000),
              url: meta.data.url,
              mode: isDirectMp3 ? 'direct_mp3' : 'ffmpeg_mp3',
              isHls: proto === 'hls',
              preset: picked.preset || `${proto}:${mime}`,
              referer: 'https://soundcloud.com/',
            },
            debug,
          };
        }
      } catch (e) {
        if (debug.errors.length < 10) {
          debug.errors.push({ title: t.title, status: e.response?.status || null, msg: e.message });
        }
      }
    }
  }
  return { track: null, debug };
}

async function writeToStdin(stream, buf) {
  if (!stream || stream.destroyed || stream.writableEnded) return false;
  if (!stream.write(buf)) {
    await new Promise((resolve) => {
      const done = () => {
        stream.off('drain', done);
        stream.off('error', done);
        stream.off('close', done);
        resolve();
      };
      stream.once('drain', done);
      stream.once('error', done);
      stream.once('close', done);
    });
  }
  return !stream.destroyed && !stream.writableEnded;
}

async function feedHlsToFfmpeg(playlistUrl, ff, referer, state) {
  const hdrs = { 'User-Agent': SC_HEADERS['User-Agent'], Referer: referer || 'https://soundcloud.com/' };
  let url = playlistUrl;
  let text = (await axios.get(url, { responseType: 'text', timeout: 10000, headers: hdrs, signal: state.ac.signal })).data;

  if (text.includes('#EXT-X-STREAM-INF')) {
    const next = text.split('\n').map((l) => l.trim()).find((l) => l && !l.startsWith('#'));
    if (!next) throw new Error('Empty master HLS playlist');
    url = next.startsWith('http') ? next : new URL(next, url).toString();
    text = (await axios.get(url, { responseType: 'text', timeout: 10000, headers: hdrs, signal: state.ac.signal })).data;
  }

  const lines = text.split('\n').map((l) => l.trim()).filter(Boolean);
  const items = [];
  let nextRange = null;
  let lastEnd = 0;

  for (const line of lines) {
    if (line.startsWith('#EXT-X-MAP:')) {
      const uriM = line.match(/URI="([^"]+)"/i);
      if (uriM) {
        let range = null;
        const brM = line.match(/BYTERANGE="(\d+)(?:@(\d+))?"/i);
        if (brM) {
          const len = parseInt(brM[1], 10);
          const start = brM[2] !== undefined ? parseInt(brM[2], 10) : 0;
          range = `bytes=${start}-${start + len - 1}`;
        }
        items.push({ url: uriM[1].startsWith('http') ? uriM[1] : new URL(uriM[1], url).toString(), range });
      }
    } else if (line.startsWith('#EXT-X-BYTERANGE:')) {
      const brM = line.slice(17).match(/(\d+)(?:@(\d+))?/);
      if (brM) {
        const len = parseInt(brM[1], 10);
        const start = brM[2] !== undefined ? parseInt(brM[2], 10) : lastEnd;
        lastEnd = start + len;
        nextRange = `bytes=${start}-${lastEnd - 1}`;
      }
    } else if (!line.startsWith('#')) {
      items.push({ url: line.startsWith('http') ? line : new URL(line, url).toString(), range: nextRange });
      nextRange = null;
    }
  }

  if (items.length === 0) throw new Error('Empty HLS segments');
  for (const seg of items) {
    if (state.aborted || ff.stdin.destroyed) break;
    const resp = await axios.get(seg.url, {
      responseType: 'arraybuffer',
      timeout: 15000,
      headers: seg.range ? { ...hdrs, Range: seg.range } : hdrs,
      signal: state.ac.signal,
    });
    if (state.aborted || ff.stdin.destroyed) break;
    if (!(await writeToStdin(ff.stdin, Buffer.from(resp.data)))) break;
  }
  if (!ff.stdin.destroyed && !ff.stdin.writableEnded) ff.stdin.end();
}

app.get('/', (req, res) => res.status(200).send('Xiaozhi Music Proxy OK'));
app.get('/health', (req, res) => res.status(200).send('OK'));

app.get('/debug_error', (req, res) => {
  res.json({ ffmpeg_path: ffmpegPath || null, cache_size: streamCache.size, last_play_error: lastPlayError });
});

app.get('/debug_ffmpeg', (req, res) => {
  const mem = process.memoryUsage();
  const info = {
    ffmpeg_path: ffmpegPath || null,
    ffmpeg_exists: Boolean(ffmpegPath && fs.existsSync(ffmpegPath)),
    arch: os.arch(),
    platform: os.platform(),
    rss_mb: Math.round(mem.rss / 1048576),
    free_mb: Math.round(os.freemem() / 1048576),
    total_mb: Math.round(os.totalmem() / 1048576),
  };
  if (!info.ffmpeg_exists) return res.json({ ...info, test: 'missing' });
  execFile(ffmpegPath, ['-version'], { timeout: 5000 }, (err, stdout, stderr) => {
    res.json({
      ...info,
      exit_code: err ? err.code : 0,
      signal: err ? err.signal : null,
      stdout: (stdout || '').split('\n').slice(0, 3).join(' | '),
      stderr: (stderr || '').slice(0, 400),
    });
  });
});

app.get('/stream_pcm', async (req, res) => {
  const song = (req.query.song || '').trim();
  const artist = (req.query.artist || '').trim();
  const keyword = artist ? `${song} ${artist}` : song;
  if (!keyword) return res.status(400).json({ error: 'Missing song query' });

  let zingLyricId = null;
  let zingReason = '';
  try {
    const search = await ZingMp3.search(keyword);
    const songs = search?.data?.songs || [];
    if (songs.length > 0) {
      zingLyricId = songs[0].encodeId || null;
      for (const item of songs.slice(0, 3)) {
        try {
          const stream = await ZingMp3.getSong(item.encodeId);
          const url128 = stream?.data?.['128'];
          if (stream?.err === 0 && typeof url128 === 'string' && url128.startsWith('http')) {
            const id = saveStreamEntry({ url: url128, mode: 'direct_mp3', isHls: false, referer: 'https://zingmp3.vn/' });
            return res.json({
              title: item.title || song, artist: item.artistsNames || artist || '',
              audio_url: `/play/${id}.mp3`, lyric_url: `/lyric?id=${encodeURIComponent(item.encodeId)}`,
              duration: item.duration || 0, source: 'zingmp3',
            });
          }
          zingReason = String(stream?.msg || `err=${stream?.err}`);
          if (zingReason.toLowerCase().includes('quốc gia')) break;
        } catch (e) { zingReason = e.message; }
      }
    }
  } catch (e) { zingReason = e.message; }

  try {
    const sc = await searchSoundCloud(keyword);
    if (sc.track) {
      const id = saveStreamEntry({ url: sc.track.url, mode: sc.track.mode, isHls: sc.track.isHls, referer: sc.track.referer });
      return res.json({
        title: sc.track.title, artist: sc.track.artist,
        audio_url: `/play/${id}.mp3`,
        lyric_url: zingLyricId ? `/lyric?id=${encodeURIComponent(zingLyricId)}` : '',
        duration: sc.track.duration, source: `soundcloud_${sc.track.preset}`,
      });
    }
    return res.status(404).json({ error: 'No playable stream found', zing_reason: zingReason, sc_debug: sc.debug });
  } catch (err) {
    return res.status(502).json({ error: 'Both sources failed', zing_reason: zingReason, sc_reason: err.message });
  }
});

app.head('/play/:token', (req, res) => {
  const id = req.params.token.replace(/\.mp3$/i, '');
  if (!streamCache.has(id)) return res.status(404).end();
  res.setHeader('Content-Type', 'audio/mpeg');
  res.setHeader('Accept-Ranges', 'none');
  res.setHeader('Cache-Control', 'no-cache');
  return res.status(200).end();
});

app.get('/play/:token', async (req, res) => {
  const id = req.params.token.replace(/\.mp3$/i, '');
  const entry = streamCache.get(id);
  if (!entry) return res.status(404).type('text/plain; charset=utf-8').send('Stream link expired');

  try {
    if (entry.mode === 'direct_mp3') {
      const upstream = await axios({
        method: 'GET', url: entry.url, responseType: 'stream', maxRedirects: 5, timeout: 15000,
        headers: { 'User-Agent': SC_HEADERS['User-Agent'], Referer: entry.referer || 'https://soundcloud.com/' },
      });
      res.setHeader('Content-Type', upstream.headers['content-type'] || 'audio/mpeg');
      if (upstream.headers['content-length']) res.setHeader('Content-Length', upstream.headers['content-length']);
      upstream.data.on('error', () => { if (!res.writableEnded) res.end(); });
      res.on('close', () => { if (!res.writableEnded) upstream.data.destroy(); });
      upstream.data.pipe(res);
      return;
    }

    if (!ffmpegPath || !fs.existsSync(ffmpegPath)) {
      return res.status(500).type('text/plain; charset=utf-8').send(`ffmpeg-static missing: ${ffmpegPath}`);
    }

    const args = [
      '-hide_banner', '-loglevel', 'warning',
      '-fflags', '+genpts', '-analyzeduration', '1500000', '-probesize', '524288',
      '-i', 'pipe:0',
      '-vn', '-sn', '-dn', '-threads', '1',
      '-c:a', 'libmp3lame', '-b:a', '128k', '-ar', '44100', '-ac', '2',
      '-f', 'mp3', 'pipe:1',
    ];

    const state = { aborted: false, finished: false, ac: new AbortController() };
    const ff = spawn(ffmpegPath, args, { stdio: ['pipe', 'pipe', 'pipe'] });
    ff.stdin.on('error', () => {});
    let started = false;
    let stderrBuf = '';

    const cleanup = () => {
      try { state.ac.abort(); } catch (_) {}
      if (!ff.killed) { try { ff.kill('SIGKILL'); } catch (_) {} }
    };

    const sendFail = (status, msg) => {
      lastPlayError = { time: new Date().toISOString(), status, is_hls: Boolean(entry.isHls), msg };
      console.error('play failed:', lastPlayError);
      if (!state.finished && !res.headersSent) {
        state.finished = true;
        res.status(status).type('text/plain; charset=utf-8').send(msg);
      }
    };

    const startTimer = setTimeout(() => {
      if (!started && !state.finished) {
        cleanup();
        sendFail(504, `ffmpeg timeout after 25s.\nstderr:\n${stderrBuf || '(empty)'}`);
      }
    }, 25000);

    ff.stderr.on('data', (chunk) => {
      const text = chunk.toString();
      if (stderrBuf.length < 2000) stderrBuf += text;
    });

    ff.stdout.on('data', (chunk) => {
      if (state.finished) return;
      if (!started) {
        started = true;
        clearTimeout(startTimer);
        res.setHeader('Content-Type', 'audio/mpeg');
        res.setHeader('Cache-Control', 'no-cache');
        res.setHeader('Accept-Ranges', 'none');
        res.flushHeaders();
      }
      if (!res.write(chunk)) {
        ff.stdout.pause();
        res.once('drain', () => { if (!state.finished) ff.stdout.resume(); });
      }
    });

    ff.on('error', (err) => {
      clearTimeout(startTimer);
      cleanup();
      sendFail(500, `ffmpeg spawn error: ${err.message}`);
    });

    ff.on('close', (code, signal) => {
      clearTimeout(startTimer);
      try { state.ac.abort(); } catch (_) {}
      if (!started) {
        const mem = process.memoryUsage();
        sendFail(502, `ffmpeg exited with code=${code} signal=${signal} rss=${Math.round(mem.rss / 1048576)}MB\nstderr:\n${stderrBuf || '(empty)'}`);
      } else if (!state.finished) {
        state.finished = true;
        if (!res.writableEnded) res.end();
      }
    });

    res.on('close', () => {
      clearTimeout(startTimer);
      if (!res.writableEnded) {
        state.aborted = true;
        state.finished = true;
        cleanup();
      }
    });

    if (entry.isHls || /\.m3u8/i.test(entry.url)) {
      feedHlsToFfmpeg(entry.url, ff, entry.referer, state).catch((err) => {
        if (state.aborted || state.finished) return;
        clearTimeout(startTimer);
        cleanup();
        sendFail(502, `HLS feed error: ${err.message}\nstderr:\n${stderrBuf || '(empty)'}`);
        if (res.headersSent && !res.writableEnded) res.end();
      });
    } else {
      axios({
        method: 'GET', url: entry.url, responseType: 'stream', maxRedirects: 5, timeout: 15000,
        headers: { 'User-Agent': SC_HEADERS['User-Agent'], Referer: entry.referer || 'https://soundcloud.com/' },
        signal: state.ac.signal,
      }).then((upstream) => {
        upstream.data.on('error', () => { if (!ff.stdin.destroyed) ff.stdin.end(); });
        upstream.data.pipe(ff.stdin);
      }).catch((err) => {
        if (state.aborted || state.finished) return;
        clearTimeout(startTimer);
        cleanup();
        sendFail(502, `Upstream feed error: ${err.message}\nstderr:\n${stderrBuf || '(empty)'}`);
        if (res.headersSent && !res.writableEnded) res.end();
      });
    }
  } catch (err) {
    lastPlayError = { time: new Date().toISOString(), msg: err.message };
    if (!res.headersSent) res.status(502).type('text/plain; charset=utf-8').send(`Stream failed: ${err.message}`);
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
