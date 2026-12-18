const express = require('express');
const axios = require('axios');
const crypto = require('crypto');
const fs = require('fs');
const os = require('os');
const path = require('path');
const { spawn, execFile } = require('child_process');
const ffmpegPath = require('ffmpeg-static');
const ytSearch = require('yt-search');
const { ZingMp3 } = require('zingmp3-api-full');

const app = express();
const PORT = process.env.PORT || 5005;

if (ffmpegPath) {
  try { fs.chmodSync(ffmpegPath, 0o755); } catch (_) {}
}

const TMP_AUDIO_DIR = path.join(os.tmpdir(), 'xiaozhi_mp3');
const YTDLP_PY_PATH = path.join(os.tmpdir(), 'yt-dlp-zipapp');
const YTDLP_BIN_PATH = path.join(os.tmpdir(), 'yt-dlp-bin');
const YT_COOKIE_FILE = path.join(os.tmpdir(), 'yt_cookies.txt');
try { fs.mkdirSync(TMP_AUDIO_DIR, { recursive: true }); } catch (_) {}

process.on('unhandledRejection', (err) => console.error('UnhandledRejection:', err?.message || err));
process.on('uncaughtException', (err) => console.error('UncaughtException:', err?.message || err));

const SC_HEADERS = {
  'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36',
  Origin: 'https://soundcloud.com',
  Referer: 'https://soundcloud.com/',
};

const streamCache = new Map();
const frameCache = new Map();
const ytSearchCache = new Map();
const CACHE_TTL_MS = 15 * 60 * 1000;
const FRAME_TTL_MS = 30 * 60 * 1000;

let lastPlayError = null;
let lastYtError = null;
let cachedScClientId = null;
let cachedScClientTime = 0;

let ytCookieCount = 0;
let ytCookieInit = false;
let ytCookiePath = null;

let ytDlpReadyPromise = null;
let ytDlpInfo = null; // { usePython, pythonVer, binPath, supportsJsRuntime }

function removeTmpFile(fp) {
  if (!fp) return;
  try { if (fs.existsSync(fp)) fs.unlinkSync(fp); } catch (_) {}
}

function pruneTmpFiles() {
  try {
    const files = fs.readdirSync(TMP_AUDIO_DIR)
      .map((name) => {
        const fp = path.join(TMP_AUDIO_DIR, name);
        try { return { fp, mtime: fs.statSync(fp).mtimeMs }; } catch (_) { return null; }
      })
      .filter(Boolean)
      .sort((a, b) => b.mtime - a.mtime);
    for (const old of files.slice(3)) removeTmpFile(old.fp);
  } catch (_) {}
}

function getYtCookieFile() {
  if (ytCookieInit) return ytCookiePath;
  ytCookieInit = true;
  const raw = (process.env.YT_COOKIES || '').trim();
  if (!raw) return null;

  try {
    if (raw.startsWith('# Netscape') || raw.includes('\tTRUE\t') || raw.includes('\tFALSE\t')) {
      fs.writeFileSync(YT_COOKIE_FILE, raw, { mode: 0o600 });
      ytCookieCount = raw.split('\n').filter((l) => l.trim() && !l.startsWith('#')).length;
      ytCookiePath = YT_COOKIE_FILE;
      console.log(`Loaded Netscape YT_COOKIES (${ytCookieCount} lines)`);
      return ytCookiePath;
    }

    const parsed = JSON.parse(raw);
    if (!Array.isArray(parsed) || parsed.length === 0) return null;

    const lines = ['# Netscape HTTP Cookie File'];
    for (const c of parsed) {
      if (!c || !c.domain || !c.name || c.value === undefined || c.value === null) continue;
      const domain = String(c.domain).trim();
      const includeSub = domain.startsWith('.') ? 'TRUE' : 'FALSE';
      const cookiePath = String(c.path || '/');
      const secure = c.secure ? 'TRUE' : 'FALSE';
      const exp = c.expirationDate ? Math.floor(Number(c.expirationDate)) : 0;
      const name = String(c.name).replace(/[\r\n\t]/g, '');
      const val = String(c.value).replace(/[\r\n\t]/g, '');
      lines.push(`${domain}\t${includeSub}\t${cookiePath}\t${secure}\t${exp}\t${name}\t${val}`);
    }
    if (lines.length <= 1) return null;

    fs.writeFileSync(YT_COOKIE_FILE, `${lines.join('\n')}\n`, { mode: 0o600 });
    ytCookieCount = lines.length - 1;
    ytCookiePath = YT_COOKIE_FILE;
    console.log(`Converted YT_COOKIES JSON -> Netscape (${ytCookieCount} cookies)`);
  } catch (e) {
    console.warn('Invalid YT_COOKIES:', e.message);
  }
  return ytCookiePath;
}

function detectPython3() {
  return new Promise((resolve) => {
    execFile('python3', ['--version'], { timeout: 3000 }, (err, stdout, stderr) => {
      if (err) return resolve(null);
      const out = `${stdout || ''} ${stderr || ''}`.trim();
      const m = out.match(/Python\s+(\d+)\.(\d+)/i);
      if (!m) return resolve(null);
      const major = parseInt(m[1], 10);
      const minor = parseInt(m[2], 10);
      if (major > 3 || (major === 3 && minor >= 9)) {
        return resolve(`${major}.${minor}`);
      }
      return resolve(null);
    });
  });
}

async function downloadFile(url, destPath) {
  const partPath = `${destPath}.part`;
  const resp = await axios.get(url, {
    responseType: 'stream',
    maxRedirects: 5,
    timeout: 60000,
    headers: { 'User-Agent': SC_HEADERS['User-Agent'] },
  });
  await new Promise((resolve, reject) => {
    const ws = fs.createWriteStream(partPath);
    resp.data.on('error', reject);
    ws.on('error', reject);
    ws.on('finish', resolve);
    resp.data.pipe(ws);
  });
  fs.chmodSync(partPath, 0o755);
  fs.renameSync(partPath, destPath);
}

async function ensureYtDlp() {
  if (ytDlpInfo && fs.existsSync(ytDlpInfo.binPath)) {
    return ytDlpInfo;
  }

  if (!ytDlpReadyPromise) {
    ytDlpReadyPromise = (async () => {
      const pyVer = await detectPython3();
      const usePython = Boolean(pyVer);
      const binPath = usePython ? YTDLP_PY_PATH : YTDLP_BIN_PATH;
      const minBytes = usePython ? 1500000 : 5000000;

      let needDownload = true;
      try {
        if (fs.existsSync(binPath) && fs.statSync(binPath).size > minBytes) {
          needDownload = false;
        }
      } catch (_) {}

      if (needDownload) {
        const asset = usePython
          ? 'yt-dlp'
          : (os.arch() === 'arm64' ? 'yt-dlp_linux_aarch64' : 'yt-dlp_linux');
        const url = `https://github.com/yt-dlp/yt-dlp/releases/latest/download/${asset}`;
        console.log(`[yt-dlp] Downloading ${asset} (python3=${pyVer || 'none'}) ...`);
        await downloadFile(url, binPath);
      }

      const cmd = usePython ? 'python3' : binPath;
      const helpArgs = usePython ? [binPath, '--help'] : ['--help'];
      const supportsJsRuntime = await new Promise((resolve) => {
        execFile(cmd, helpArgs, { timeout: 12000, maxBuffer: 2 * 1024 * 1024 }, (_err, stdout) => {
          resolve(Boolean(stdout && stdout.includes('--js-runtimes')));
        });
      });

      ytDlpInfo = { usePython, pythonVer: pyVer, binPath, supportsJsRuntime };
      console.log(`[yt-dlp] Ready mode=${usePython ? `python3(${pyVer})` : 'standalone'} js-runtimes=${supportsJsRuntime}`);
      return ytDlpInfo;
    })().catch((err) => {
      ytDlpReadyPromise = null;
      lastYtError = `yt-dlp init failed: ${err.message}`;
      console.error(lastYtError);
      return null;
    });
  }
  return ytDlpReadyPromise;
}

function saveFrameCache(key, buf, contentType) {
  const now = Date.now();
  for (const [k, v] of frameCache.entries()) {
    if (now - v.createdAt > FRAME_TTL_MS) frameCache.delete(k);
  }
  if (frameCache.size >= 60) frameCache.delete(frameCache.keys().next().value);
  frameCache.set(key, { buf, contentType, createdAt: now });
}

function withTimeout(promise, ms, label) {
  return Promise.race([
    promise,
    new Promise((_, reject) => setTimeout(() => reject(new Error(`${label} timeout (${ms}ms)`)), ms)),
  ]);
}

function buildYtFrames(videoId, size = 240) {
  if (!videoId) return [];
  return [0, 1, 2, 3].map((idx) => `/frame?id=${encodeURIComponent(videoId)}&idx=${idx}&size=${size}`);
}

function normalizeText(str) {
  return String(str || '')
    .toLowerCase()
    .normalize('NFD')
    .replace(/[\u0300-\u036f]/g, '')
    .replace(/đ/g, 'd')
    .replace(/[^a-z0-9\s]/g, ' ')
    .replace(/\s+/g, ' ')
    .trim();
}

function scoreTrackTitle(title, keyword, durationSec) {
  const t = normalizeText(title);
  const k = normalizeText(keyword);

  const wantsRemix = /\b(remix|mix|dj|nonstop|vinahouse|edm|mashup|medley)\b/.test(k);
  const wantsCover = /\b(cover|karaoke|beat|instrumental|acoustic|piano|guitar|live)\b/.test(k);
  const wantsAltered = /\b(sped up|speed up|slowed|reverb|nightcore|8d|lofi|lo fi)\b/.test(k);

  let score = 0;
  if (!wantsRemix && /\b(remix|mix|dj|nonstop|vinahouse|edm|trap|mashup|medley|bootleg|club)\b/.test(t)) score += 60;
  if (!wantsCover && /\b(cover|karaoke|beat|instrumental|piano|guitar|acoustic|violin|flute|live|fancam)\b/.test(t)) score += 45;
  if (!wantsAltered && /\b(sped up|speed up|slowed|reverb|nightcore|8d|lofi|lo fi|chipmunk)\b/.test(t)) score += 40;
  if (/\b(teaser|trailer|reaction|demo|preview|snippet|parody|che|nhac chuong|ringtone)\b/.test(t)) score += 50;
  if (!wantsRemix && durationSec > 600) score += 70;
  if (durationSec > 0 && durationSec < 90) score += 35;

  if (k && t.includes(k)) score -= 12;
  if (/\b(official|mv|music video|original)\b/.test(t)) score -= 6;
  return score;
}

/* ================================================================== */
/*  YouTube Search + Audio (via yt-dlp)                               */
/* ================================================================== */

function runYtDlpExtract(info, videoUrl, cookieFile, playerClients, timeoutMs = 22000) {
  return new Promise((resolve, reject) => {
    const t0 = Date.now();
    const args = [
      '--no-playlist',
      '--no-check-certificates',
      '--socket-timeout', '10',
      '-f', 'bestaudio[ext=m4a]/bestaudio/best',
      '--extractor-args', `youtube:player_client=${playerClients}`,
      '--print', '%(protocol)s',
      '--print', '%(http_headers.User-Agent)s',
      '--print', '%(url)s',
    ];
    if (info.supportsJsRuntime) {
      args.push('--js-runtimes', 'node');
    }
    if (cookieFile) {
      args.push('--cookies', cookieFile);
    }
    args.push(videoUrl);

    const cmd = info.usePython ? 'python3' : info.binPath;
    const cmdArgs = info.usePython ? [info.binPath, ...args] : args;

    execFile(cmd, cmdArgs, { timeout: timeoutMs, maxBuffer: 2 * 1024 * 1024 }, (err, stdout, stderr) => {
      const ms = Date.now() - t0;
      const errLines = (stderr || '').trim().split('\n').map((l) => l.trim()).filter(Boolean);
      const shortStderr = errLines.slice(-4).join(' | ');

      if (err) {
        const meta = `code=${err.code} signal=${err.signal || 'none'} killed=${Boolean(err.killed)} ms=${ms}`;
        return reject(new Error(`${meta} | ${shortStderr || err.message}`));
      }

      const lines = (stdout || '').split('\n').map((l) => l.trim()).filter(Boolean);
      const url = lines.find((l) => l.startsWith('http://') || l.startsWith('https://'));
      if (!url) {
        return reject(new Error(`no audio URL (ms=${ms}) | ${shortStderr}`));
      }
      const protocol = (lines[0] && !lines[0].startsWith('http')) ? lines[0].toLowerCase() : 'https';
      const userAgent = (lines[1] && !lines[1].startsWith('http') && lines[1] !== 'NA') ? lines[1] : SC_HEADERS['User-Agent'];
      resolve({ url, protocol, userAgent, ms, stderr: shortStderr });
    });
  });
}

async function cachedYtSearch(keyword) {
  const key = normalizeText(keyword);
  const now = Date.now();
  const cached = ytSearchCache.get(key);
  if (cached && now - cached.createdAt < FRAME_TTL_MS) {
    return cached.videos;
  }
  const res = await withTimeout(ytSearch(keyword), 12000, 'yt-search');
  const videos = (res?.videos || []).filter((v) => v && v.videoId && !v.live && (v.seconds || 0) >= 35);
  if (videos.length > 0) {
    if (ytSearchCache.size >= 50) ytSearchCache.delete(ytSearchCache.keys().next().value);
    ytSearchCache.set(key, { videos, createdAt: now });
  }
  return videos;
}

async function searchYouTube(keyword) {
  let ytMeta = null;
  let ytReason = '';

  try {
    const videos = await cachedYtSearch(keyword);
    if (videos.length === 0) {
      return { ytMeta: null, track: null, ytReason: 'No YouTube videos found' };
    }

    const ordered = [...videos].sort(
      (a, b) => scoreTrackTitle(a.title, keyword, a.seconds || 0) - scoreTrackTitle(b.title, keyword, b.seconds || 0)
    );

    const top = ordered[0];
    ytMeta = {
      videoId: top.videoId,
      title: top.title || keyword,
      artist: top.author?.name || '',
      duration: top.seconds || 0,
      frames: buildYtFrames(top.videoId, 240),
    };

    if (process.env.DISABLE_YT_AUDIO === '1') {
      return { ytMeta, track: null, ytReason: 'YT audio disabled by env' };
    }

    const info = await ensureYtDlp();
    if (!info) {
      return { ytMeta, track: null, ytReason: lastYtError || 'yt-dlp unavailable' };
    }

    const cookieFile = getYtCookieFile();
    const clients = cookieFile ? 'tv,mweb,web' : 'android_vr,tv';
    const videoUrl = `https://www.youtube.com/watch?v=${top.videoId}`;

    try {
      const ext = await runYtDlpExtract(info, videoUrl, cookieFile, clients, 22000);
      lastYtError = null;
      console.log(`[YT] Extracted ${top.videoId} in ${ext.ms}ms (${ext.protocol})`);
      return {
        ytMeta,
        track: {
          mode: 'ffmpeg_mp3',
          isHls: ext.protocol.includes('m3u8'),
          url: ext.url,
          userAgent: ext.userAgent,
          duration: ytMeta.duration,
          referer: 'https://www.youtube.com/',
        },
        ytReason: '',
      };
    } catch (e) {
      ytReason = e.message;
      lastYtError = e.message;
      console.warn(`[YT] Failed ${top.videoId}: ${e.message}`);
    }
  } catch (e) {
    ytReason = e.message;
    lastYtError = e.message;
  }

  return { ytMeta, track: null, ytReason };
}

/* ================================================================== */
/*  SoundCloud Fallback (ưu tiên bản gốc, đẩy remix/cover xuống sau)  */
/* ================================================================== */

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
  const orderedTracks = [...rawTracks].sort((a, b) => {
    const sa = scoreTrackTitle(a.title, keyword, Math.round((a.duration || 0) / 1000));
    const sb = scoreTrackTitle(b.title, keyword, Math.round((b.duration || 0) / 1000));
    return sa - sb;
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
          const artwork = (t.artwork_url || t.user?.avatar_url || '').replace('-large.', '-t500x500.');
          return {
            track: {
              title: t.title || keyword,
              artist: t.user?.username || '',
              duration: Math.round((t.duration || 0) / 1000),
              url: meta.data.url,
              artwork,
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

/* ================================================================== */
/*  Image Frame Processor (240x240 Baseline JPEG / RGB565)            */
/* ================================================================== */

function convertImageWithFfmpeg(imgBuf, size, isYtLetterbox, fmt) {
  return new Promise((resolve, reject) => {
    if (!ffmpegPath || !fs.existsSync(ffmpegPath)) {
      return reject(new Error('ffmpeg-static missing'));
    }
    const vf = isYtLetterbox
      ? `crop=min(iw\\,ih*0.75):min(iw\\,ih*0.75):(iw-min(iw\\,ih*0.75))/2:(ih-min(iw\\,ih*0.75))/2,scale=${size}:${size}:flags=lanczos`
      : `scale=${size}:${size}:force_original_aspect_ratio=increase:flags=lanczos,crop=${size}:${size}`;

    const outArgs =
      fmt === 'rgb565'
        ? ['-pix_fmt', 'rgb565le', '-f', 'rawvideo', 'pipe:1']
        : fmt === 'rgb565be'
          ? ['-pix_fmt', 'rgb565be', '-f', 'rawvideo', 'pipe:1']
          : ['-c:v', 'mjpeg', '-q:v', '6', '-pix_fmt', 'yuvj420p', '-f', 'mjpeg', 'pipe:1'];

    const args = [
      '-hide_banner', '-loglevel', 'error',
      '-i', 'pipe:0',
      '-vf', vf,
      '-frames:v', '1',
      ...outArgs,
    ];

    const ff = spawn(ffmpegPath, args, { stdio: ['pipe', 'pipe', 'pipe'] });
    const chunks = [];
    let errText = '';
    const timer = setTimeout(() => {
      try { ff.kill('SIGKILL'); } catch (_) {}
      reject(new Error('ffmpeg frame timeout'));
    }, 8000);

    ff.stdin.on('error', () => {});
    ff.stdout.on('data', (c) => chunks.push(c));
    ff.stderr.on('data', (c) => { if (errText.length < 500) errText += c.toString(); });
    ff.on('error', (e) => { clearTimeout(timer); reject(e); });
    ff.on('close', (code) => {
      clearTimeout(timer);
      const out = Buffer.concat(chunks);
      if (code === 0 && out.length > 0) resolve(out);
      else reject(new Error(`ffmpeg frame exit=${code}: ${errText}`));
    });
    ff.stdin.end(imgBuf);
  });
}

function isAllowedArtworkUrl(rawUrl) {
  try {
    const u = new URL(rawUrl);
    if (u.protocol !== 'https:' && u.protocol !== 'http:') return false;
    const h = u.hostname.toLowerCase();
    return (
      h.endsWith('.ytimg.com') ||
      h.endsWith('.sndcdn.com') ||
      h.endsWith('.zmdcdn.me') ||
      h.endsWith('.zadn.vn')
    );
  } catch (_) {
    return false;
  }
}

/* ================================================================== */
/*  HLS + Stream Pipe Helpers + Pre-encode MP3 (Content-Length)       */
/* ================================================================== */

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

async function fetchSegmentWithRetry(url, hdrs, range, signal, label) {
  let lastErr = null;
  for (let attempt = 1; attempt <= 3; attempt++) {
    try {
      const resp = await axios.get(url, {
        responseType: 'arraybuffer',
        timeout: 15000,
        headers: range ? { ...hdrs, Range: range } : hdrs,
        signal,
      });
      return Buffer.from(resp.data);
    } catch (err) {
      lastErr = err;
      if (signal?.aborted) throw err;
      console.warn(`[HLS] ${label} retry ${attempt}/3 failed: ${err.message}`);
      await new Promise((r) => setTimeout(r, 400 * attempt));
    }
  }
  throw lastErr;
}

async function feedHlsToFfmpeg(playlistUrl, ff, referer, userAgent, state) {
  const hdrs = { 'User-Agent': userAgent || SC_HEADERS['User-Agent'], Referer: referer || 'https://soundcloud.com/' };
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
  console.log(`[HLS] Start feeding ${items.length} segments`);
  let sentSeg = 0;
  for (let i = 0; i < items.length; i++) {
    if (state.aborted || ff.stdin.destroyed) break;
    const seg = items[i];
    const data = await fetchSegmentWithRetry(seg.url, hdrs, seg.range, state.ac.signal, `seg ${i + 1}/${items.length}`);
    if (state.aborted || ff.stdin.destroyed) break;
    if (!(await writeToStdin(ff.stdin, data))) break;
    sentSeg++;
  }
  console.log(`[HLS] Finished feeding ${sentSeg}/${items.length} segments (aborted=${state.aborted})`);
  if (!ff.stdin.destroyed && !ff.stdin.writableEnded) ff.stdin.end();
}

function startPrepareMp3(id, entry) {
  if (!entry || entry.mode === 'direct_mp3' || entry.prepPromise || !ffmpegPath || !fs.existsSync(ffmpegPath)) return;
  if ((entry.duration || 0) > 480) return;

  const outPath = path.join(TMP_AUDIO_DIR, `${id}.mp3`);
  const state = { aborted: false, ac: new AbortController() };
  let stderrBuf = '';

  const args = [
    '-hide_banner', '-loglevel', 'warning',
    '-fflags', '+genpts', '-analyzeduration', '1500000', '-probesize', '524288',
    '-i', 'pipe:0',
    '-vn', '-sn', '-dn', '-threads', '1',
    '-c:a', 'libmp3lame', '-b:a', '96k', '-compression_level', '9', '-ar', '44100', '-ac', '2',
    '-write_xing', '0', '-y', outPath,
  ];

  const ff = spawn(ffmpegPath, args, { stdio: ['pipe', 'ignore', 'pipe'] });
  ff.stdin.on('error', () => {});
  ff.stderr.on('data', (c) => { if (stderrBuf.length < 1500) stderrBuf += c.toString(); });

  entry.prepAbort = () => {
    state.aborted = true;
    try { state.ac.abort(); } catch (_) {}
    if (!ff.killed) { try { ff.kill('SIGKILL'); } catch (_) {} }
    removeTmpFile(outPath);
  };

  const t0 = Date.now();
  entry.prepPromise = new Promise((resolve) => {
    ff.on('error', (err) => {
      console.error(`[PREP] ${id} spawn error:`, err.message);
      removeTmpFile(outPath);
      resolve(false);
    });
    ff.on('close', (code) => {
      if (state.aborted) { removeTmpFile(outPath); return resolve(false); }
      try {
        const st = fs.statSync(outPath);
        if (code === 0 && st.size > 16384) {
          entry.filePath = outPath;
          entry.fileSize = st.size;
          pruneTmpFiles();
          console.log(`[PREP] ${id} ready: ${st.size} bytes in ${Date.now() - t0}ms`);
          return resolve(true);
        }
      } catch (_) {}
      console.warn(`[PREP] ${id} failed code=${code} stderr=${stderrBuf.slice(0, 300)}`);
      removeTmpFile(outPath);
      resolve(false);
    });

    if (entry.isHls || /\.m3u8/i.test(entry.url)) {
      feedHlsToFfmpeg(entry.url, ff, entry.referer, entry.userAgent, state).catch((err) => {
        if (!state.aborted) console.error(`[PREP] ${id} HLS error:`, err.message);
        if (!ff.stdin.destroyed) ff.stdin.end();
      });
    } else {
      axios({
        method: 'GET', url: entry.url, responseType: 'stream', maxRedirects: 5, timeout: 20000,
        headers: {
          'User-Agent': entry.userAgent || SC_HEADERS['User-Agent'],
          Referer: entry.referer || 'https://soundcloud.com/',
        },
        signal: state.ac.signal,
      }).then((upstream) => {
        upstream.data.on('error', () => { if (!ff.stdin.destroyed) ff.stdin.end(); });
        upstream.data.pipe(ff.stdin);
      }).catch((err) => {
        if (!state.aborted) console.error(`[PREP] ${id} upstream error:`, err.message);
        if (!ff.stdin.destroyed) ff.stdin.end();
      });
    }
  });
}

function saveStreamEntry(entry) {
  const now = Date.now();
  for (const [k, v] of streamCache.entries()) {
    if (now - v.createdAt > CACHE_TTL_MS) {
      if (v.prepAbort) v.prepAbort();
      removeTmpFile(v.filePath);
      streamCache.delete(k);
    }
  }
  if (streamCache.size >= 20) {
    const oldestKey = streamCache.keys().next().value;
    const oldest = streamCache.get(oldestKey);
    if (oldest) {
      if (oldest.prepAbort) oldest.prepAbort();
      removeTmpFile(oldest.filePath);
    }
    streamCache.delete(oldestKey);
  }
  const id = crypto.randomBytes(8).toString('hex');
  const stored = { ...entry, createdAt: now };
  streamCache.set(id, stored);
  startPrepareMp3(id, stored);
  return id;
}

/* ================================================================== */
/*  HTTP Routes                                                       */
/* ================================================================== */

app.get('/', (req, res) => res.status(200).send('Xiaozhi YouTube + MV Proxy v2.3 OK'));
app.get('/health', (req, res) => res.status(200).send('OK'));

app.get('/debug_error', (req, res) => {
  res.json({
    version: '2.3',
    ffmpeg_path: ffmpegPath || null,
    yt_dlp_ready: Boolean(ytDlpInfo && fs.existsSync(ytDlpInfo.binPath)),
    yt_dlp_mode: ytDlpInfo ? (ytDlpInfo.usePython ? `python3_${ytDlpInfo.pythonVer}` : 'standalone_bin') : 'not_ready',
    yt_dlp_js_runtime: Boolean(ytDlpInfo?.supportsJsRuntime),
    has_yt_cookies: Boolean(getYtCookieFile()),
    yt_cookie_count: ytCookieCount,
    stream_cache: streamCache.size,
    frame_cache: frameCache.size,
    last_yt_error: lastYtError,
    last_play_error: lastPlayError,
  });
});

app.get('/debug_yt', async (req, res) => {
  const id = (req.query.id || 'Llw9Q6akRo4').trim();
  const useCookie = req.query.nocookie !== '1';
  const cookieFile = useCookie ? getYtCookieFile() : null;
  const clients = (req.query.clients || (cookieFile ? 'tv,mweb,web' : 'android_vr,tv')).trim();

  const info = await ensureYtDlp();
  if (!info) {
    return res.status(500).json({ ok: false, error: lastYtError || 'yt-dlp unavailable' });
  }

  const videoUrl = `https://www.youtube.com/watch?v=${id}`;
  try {
    const ext = await runYtDlpExtract(info, videoUrl, cookieFile, clients, 25000);
    return res.json({
      ok: true,
      mode: info.usePython ? `python3_${info.pythonVer}` : 'standalone_bin',
      clients,
      used_cookie: Boolean(cookieFile),
      ms: ext.ms,
      protocol: ext.protocol,
      url_preview: ext.url.slice(0, 90) + '...',
      stderr: ext.stderr || '',
    });
  } catch (err) {
    return res.status(502).json({
      ok: false,
      mode: info.usePython ? `python3_${info.pythonVer}` : 'standalone_bin',
      clients,
      used_cookie: Boolean(cookieFile),
      error: err.message,
    });
  }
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

app.get('/frame', async (req, res) => {
  const id = (req.query.id || '').trim();
  const rawUrl = (req.query.url || '').trim();
  const idx = Math.max(0, Math.min(3, parseInt(req.query.idx || '0', 10) || 0));
  const size = Math.max(64, Math.min(320, parseInt(req.query.size || '240', 10) || 240));
  const fmt = ['jpg', 'rgb565', 'rgb565be'].includes(req.query.fmt) ? req.query.fmt : 'jpg';

  let cacheKey = '';
  let candidateUrls = [];
  let isYtLetterbox = false;

  if (id) {
    if (!/^[a-zA-Z0-9_-]{11}$/.test(id)) return res.status(400).send('Invalid YouTube id');
    const ytFiles = ['hqdefault.jpg', 'hq1.jpg', 'hq2.jpg', 'hq3.jpg'];
    candidateUrls = [
      `https://i.ytimg.com/vi/${id}/${ytFiles[idx]}`,
      `https://i.ytimg.com/vi/${id}/hqdefault.jpg`,
    ];
    isYtLetterbox = true;
    cacheKey = `yt:${id}:${idx}:${size}:${fmt}`;
  } else if (rawUrl) {
    if (!isAllowedArtworkUrl(rawUrl)) return res.status(400).send('Unsupported image host');
    candidateUrls = [rawUrl];
    isYtLetterbox = false;
    cacheKey = `url:${crypto.createHash('md5').update(rawUrl).digest('hex')}:${size}:${fmt}`;
  } else {
    return res.status(400).send('Missing id or url');
  }

  const cached = frameCache.get(cacheKey);
  if (cached && Date.now() - cached.createdAt < FRAME_TTL_MS) {
    res.setHeader('Content-Type', cached.contentType);
    res.setHeader('Content-Length', String(cached.buf.length));
    res.setHeader('Cache-Control', 'public, max-age=1800');
    return res.send(cached.buf);
  }

  let imgBuf = null;
  for (const u of candidateUrls) {
    try {
      const r = await axios.get(u, {
        responseType: 'arraybuffer',
        timeout: 8000,
        headers: { 'User-Agent': SC_HEADERS['User-Agent'] },
      });
      if (r.data && r.data.byteLength > 1500) {
        imgBuf = Buffer.from(r.data);
        break;
      }
    } catch (_) {}
  }

  if (!imgBuf) return res.status(404).send('Frame not found');

  try {
    const outBuf = await convertImageWithFfmpeg(imgBuf, size, isYtLetterbox, fmt);
    const contentType = fmt === 'jpg' ? 'image/jpeg' : 'application/octet-stream';
    saveFrameCache(cacheKey, outBuf, contentType);
    res.setHeader('Content-Type', contentType);
    res.setHeader('Content-Length', String(outBuf.length));
    res.setHeader('Cache-Control', 'public, max-age=1800');
    return res.send(outBuf);
  } catch (err) {
    console.error('Frame convert failed:', err.message);
    return res.status(500).send('Frame processing failed');
  }
});

app.get('/stream_pcm', async (req, res) => {
  const song = (req.query.song || '').trim();
  const artist = (req.query.artist || '').trim();
  const keyword = artist ? `${song} ${artist}` : song;
  if (!keyword) return res.status(400).json({ error: 'Missing song query' });

  const ytPromise = searchYouTube(keyword);
  const zingSearchPromise = withTimeout(ZingMp3.search(keyword), 3500, 'zing-search').catch(() => null);

  const [yt, zingSearch] = await Promise.all([ytPromise, zingSearchPromise]);
  const zingSongs = zingSearch?.data?.songs || [];
  const zingLyricId = zingSongs[0]?.encodeId || null;

  const buildMediaFields = (fallbackArtwork) => {
    if (yt.ytMeta && yt.ytMeta.videoId) {
      return {
        youtube_id: yt.ytMeta.videoId,
        cover_url: yt.ytMeta.frames[0],
        frames: yt.ytMeta.frames,
      };
    }
    if (fallbackArtwork && isAllowedArtworkUrl(fallbackArtwork)) {
      const f = `/frame?url=${encodeURIComponent(fallbackArtwork)}&size=240`;
      return { youtube_id: '', cover_url: f, frames: [f] };
    }
    return { youtube_id: '', cover_url: '', frames: [] };
  };

  if (yt.track && yt.ytMeta) {
    const id = saveStreamEntry(yt.track);
    return res.json({
      title: yt.ytMeta.title,
      artist: yt.ytMeta.artist,
      audio_url: `/play/${id}.mp3`,
      lyric_url: zingLyricId ? `/lyric?id=${encodeURIComponent(zingLyricId)}` : '',
      duration: yt.ytMeta.duration,
      source: 'youtube',
      ...buildMediaFields(''),
    });
  }

  let zingReason = '';
  for (const item of zingSongs.slice(0, 3)) {
    try {
      const stream = await ZingMp3.getSong(item.encodeId);
      const url128 = stream?.data?.['128'];
      if (stream?.err === 0 && typeof url128 === 'string' && url128.startsWith('http')) {
        const id = saveStreamEntry({ url: url128, mode: 'direct_mp3', isHls: false, referer: 'https://zingmp3.vn/' });
        return res.json({
          title: item.title || song,
          artist: item.artistsNames || artist || '',
          audio_url: `/play/${id}.mp3`,
          lyric_url: `/lyric?id=${encodeURIComponent(item.encodeId)}`,
          duration: item.duration || 0,
          source: 'zingmp3',
          yt_fallback_reason: yt.ytReason || undefined,
          ...buildMediaFields(item.thumbnailM || item.thumbnail || ''),
        });
      }
      zingReason = String(stream?.msg || `err=${stream?.err}`);
      if (zingReason.toLowerCase().includes('quốc gia')) break;
    } catch (e) {
      zingReason = e.message;
    }
  }

  try {
    const sc = await searchSoundCloud(keyword);
    if (sc.track) {
      const id = saveStreamEntry({
        url: sc.track.url,
        mode: sc.track.mode,
        isHls: sc.track.isHls,
        duration: sc.track.duration,
        referer: sc.track.referer,
      });
      return res.json({
        title: sc.track.title,
        artist: sc.track.artist,
        audio_url: `/play/${id}.mp3`,
        lyric_url: zingLyricId ? `/lyric?id=${encodeURIComponent(zingLyricId)}` : '',
        duration: sc.track.duration,
        source: `soundcloud_${sc.track.preset}`,
        yt_fallback_reason: yt.ytReason || undefined,
        ...buildMediaFields(sc.track.artwork || ''),
      });
    }
    return res.status(404).json({
      error: 'No playable stream found',
      yt_reason: yt.ytReason,
      zing_reason: zingReason,
      sc_debug: sc.debug,
    });
  } catch (err) {
    return res.status(502).json({
      error: 'All sources failed',
      yt_reason: yt.ytReason,
      zing_reason: zingReason,
      sc_reason: err.message,
    });
  }
});

app.head('/play/:token', (req, res) => {
  const id = req.params.token.replace(/\.mp3$/i, '');
  const entry = streamCache.get(id);
  if (!entry) return res.status(404).end();
  res.setHeader('Content-Type', 'audio/mpeg');
  if (entry.fileSize) res.setHeader('Content-Length', String(entry.fileSize));
  res.setHeader('Accept-Ranges', 'none');
  res.setHeader('Cache-Control', 'no-cache');
  res.setHeader('Connection', 'close');
  return res.status(200).end();
});

app.get('/play/:token', async (req, res) => {
  const id = req.params.token.replace(/\.mp3$/i, '');
  const entry = streamCache.get(id);
  if (!entry) return res.status(404).type('text/plain; charset=utf-8').send('Stream link expired');

  if (!entry.filePath && entry.prepPromise) {
    await Promise.race([entry.prepPromise, new Promise((r) => setTimeout(r, 12000))]);
  }
  if (entry.filePath && fs.existsSync(entry.filePath)) {
    const st = fs.statSync(entry.filePath);
    res.setHeader('Content-Type', 'audio/mpeg');
    res.setHeader('Content-Length', String(st.size));
    res.setHeader('Accept-Ranges', 'none');
    res.setHeader('Cache-Control', 'no-cache');
    res.setHeader('Connection', 'close');
    const rs = fs.createReadStream(entry.filePath);
    res.on('close', () => { if (!rs.destroyed) rs.destroy(); });
    rs.on('error', () => { if (!res.writableEnded) res.end(); });
    console.log(`[PLAY] ${id} serving cached MP3 (${st.size} bytes)`);
    rs.pipe(res);
    return;
  }
  if (entry.prepAbort) {
    entry.prepAbort();
    entry.prepAbort = null;
  }

  try {
    if (entry.mode === 'direct_mp3') {
      const upstream = await axios({
        method: 'GET', url: entry.url, responseType: 'stream', maxRedirects: 5, timeout: 15000,
        headers: { 'User-Agent': entry.userAgent || SC_HEADERS['User-Agent'], Referer: entry.referer || 'https://soundcloud.com/' },
      });
      res.setHeader('Content-Type', upstream.headers['content-type'] || 'audio/mpeg');
      if (upstream.headers['content-length']) res.setHeader('Content-Length', upstream.headers['content-length']);
      res.setHeader('Connection', 'close');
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
      '-c:a', 'libmp3lame', '-b:a', '96k', '-compression_level', '9', '-ar', '44100', '-ac', '2',
      '-write_xing', '0', '-f', 'mp3', 'pipe:1',
    ];

    const state = { aborted: false, finished: false, ac: new AbortController() };
    const ff = spawn(ffmpegPath, args, { stdio: ['pipe', 'pipe', 'pipe'] });
    ff.stdin.on('error', () => {});
    let started = false;
    let bytesSent = 0;
    let stderrBuf = '';

    const cleanup = () => {
      try { state.ac.abort(); } catch (_) {}
      if (!ff.killed) { try { ff.kill('SIGKILL'); } catch (_) {} }
    };

    const sendFail = (status, msg) => {
      lastPlayError = { time: new Date().toISOString(), status, mode: entry.mode, msg };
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
        res.setHeader('X-Accel-Buffering', 'no');
        res.setHeader('Connection', 'close');
        res.flushHeaders();
      }
      bytesSent += chunk.length;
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
      console.log(`[PLAY] ${id} live closed code=${code} signal=${signal} bytes=${bytesSent} aborted=${state.aborted} stderr=${stderrBuf.slice(0, 300)}`);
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
        console.warn(`[PLAY] ${id} client disconnected early after ${bytesSent} bytes`);
        state.aborted = true;
        state.finished = true;
        cleanup();
      }
    });

    if (entry.isHls || /\.m3u8/i.test(entry.url)) {
      feedHlsToFfmpeg(entry.url, ff, entry.referer, entry.userAgent, state).catch((err) => {
        if (state.aborted || state.finished) return;
        clearTimeout(startTimer);
        cleanup();
        console.error(`[PLAY] ${id} HLS feed failed after ${bytesSent} bytes:`, err.message);
        sendFail(502, `HLS feed error: ${err.message}\nstderr:\n${stderrBuf || '(empty)'}`);
        if (res.headersSent && !res.writableEnded) res.end();
      });
    } else {
      axios({
        method: 'GET', url: entry.url, responseType: 'stream', maxRedirects: 5, timeout: 20000,
        headers: {
          'User-Agent': entry.userAgent || SC_HEADERS['User-Agent'],
          Referer: entry.referer || 'https://soundcloud.com/',
        },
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
  console.log(`Xiaozhi YouTube + MV Proxy v2.3 running on port ${PORT}`);
  getYtCookieFile();
  ensureYtDlp();
});
