const express = require('express');
const axios = require('axios');
const crypto = require('crypto');
const dns = require('dns').promises;
const fs = require('fs');
const net = require('net');
const os = require('os');
const path = require('path');
const tls = require('tls');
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
const YTDLP_CACHE_DIR = path.join(os.tmpdir(), 'ytdlp_cache');
const YT_COOKIE_FILE = path.join(os.tmpdir(), 'yt_cookies.txt');

const WARP_DIR = path.join(os.tmpdir(), 'warp_proxy');
const WARP_ACCOUNT_FILE = path.join(WARP_DIR, 'warp_account.json');
const WARP_CONF_FILE = path.join(WARP_DIR, 'wireproxy.conf');
const WARP_SOCKS_PORT = 40000;
const WARP_SOCKS_URL = `socks5h://127.0.0.1:${WARP_SOCKS_PORT}`;
const WARP_PORTS = [2408, 500, 1701, 4500];

const DEFAULT_YT_CLIENTS = (process.env.YT_CLIENTS || 'web').trim();
const rawPrewait = process.env.YT_PREWAIT_MS !== undefined ? parseInt(process.env.YT_PREWAIT_MS, 10) : 4000;
const YT_PREWAIT_MS = Number.isFinite(rawPrewait) ? Math.max(0, Math.min(45000, rawPrewait)) : 4000;
const YT_FIRST_MP3_TIMEOUT_MS = Math.max(30000, Math.min(90000, parseInt(process.env.YT_TIMEOUT_MS || '55000', 10) || 55000));

const ID3V2_EMPTY_HEADER = Buffer.from('49443303000000000000', 'hex');
let silentMp3Chunk = null;

try { fs.mkdirSync(TMP_AUDIO_DIR, { recursive: true }); } catch (_) {}
try { fs.mkdirSync(YTDLP_CACHE_DIR, { recursive: true }); } catch (_) {}
try { fs.mkdirSync(WARP_DIR, { recursive: true }); } catch (_) {}

process.on('unhandledRejection', (err) => console.error('UnhandledRejection:', err?.message || err));
process.on('uncaughtException', (err) => console.error('UncaughtException:', err?.message || err));

const SC_HEADERS = {
  'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0.0.0 Safari/537.36',
  Origin: 'https://soundcloud.com',
  Referer: 'https://soundcloud.com/',
};

const streamCache = new Map();
const ytFileCache = new Map();
const frameCache = new Map();
const ytSearchCache = new Map();
const activeOutPaths = new Set();

const CACHE_TTL_MS = 20 * 60 * 1000;
const YT_FILE_TTL_MS = 30 * 60 * 1000;
const FRAME_TTL_MS = 30 * 60 * 1000;

let lastPlayError = null;
let lastYtError = null;
let cachedScClientId = null;
let cachedScClientTime = 0;

let ytCookieCount = 0;
let ytCookieInit = false;
let ytCookiePath = null;

let ytDlpReadyPromise = null;
let ytDlpInfo = null;
let preferredProxyIdx = 0;
let activeYtJob = null;

let warpInitPromise = null;
let warpState = {
  ready: false,
  proc: null,
  binPath: null,
  endpoint: null,
  trace: null,
  lastError: null,
  stderrTail: '',
  attempts: [],
};

function initSilentMp3Chunk() {
  if (!ffmpegPath || !fs.existsSync(ffmpegPath)) return;
  try {
    const pcmSilence = Buffer.alloc(44100);
    const ff = spawn(ffmpegPath, [
      '-hide_banner', '-loglevel', 'error',
      '-threads', '1',
      '-f', 's16le', '-ar', '44100', '-ac', '2',
      '-i', 'pipe:0',
      '-c:a', 'libmp3lame', '-b:a', '96k', '-compression_level', '9',
      '-id3v2_version', '0', '-write_xing', '0',
      '-f', 'mp3', 'pipe:1',
    ], { stdio: ['pipe', 'pipe', 'pipe'] });

    const chunks = [];
    ff.stdout.on('data', (c) => chunks.push(c));
    ff.on('error', () => {});
    ff.on('close', (code) => {
      const out = Buffer.concat(chunks);
      if (code === 0 && out.length > 512) {
        silentMp3Chunk = out;
        console.log(`[KEEPALIVE] Silent MP3 chunk ready (${out.length} bytes)`);
      } else {
        console.warn('[KEEPALIVE] Failed to build silent MP3 chunk');
      }
    });
    ff.stdin.on('error', () => {});
    ff.stdin.end(pcmSilence);
  } catch (e) {
    console.warn('[KEEPALIVE] init error:', e.message);
  }
}

function removeTmpFile(fp) {
  if (!fp || activeOutPaths.has(fp)) return;
  try { if (fs.existsSync(fp)) fs.unlinkSync(fp); } catch (_) {}
}

function pruneTmpFiles() {
  try {
    const files = fs.readdirSync(TMP_AUDIO_DIR)
      .map((name) => {
        const fp = path.join(TMP_AUDIO_DIR, name);
        try { return { fp, mtime: fs.statSync(fp).mtimeMs }; } catch (_) { return null; }
      })
      .filter((x) => x && !activeOutPaths.has(x.fp))
      .sort((a, b) => b.mtime - a.mtime);

    for (const old of files.slice(5)) {
      removeTmpFile(old.fp);
      for (const [vid, meta] of ytFileCache.entries()) {
        if (meta.filePath === old.fp) ytFileCache.delete(vid);
      }
    }
  } catch (_) {}
}

function findFileRecursive(dir, targetName) {
  try {
    const entries = fs.readdirSync(dir, { withFileTypes: true });
    for (const e of entries) {
      const full = path.join(dir, e.name);
      if (e.isDirectory()) {
        const found = findFileRecursive(full, targetName);
        if (found) return found;
      } else if (e.name === targetName) {
        return full;
      }
    }
  } catch (_) {}
  return null;
}

/* ================================================================== */
/*  Cloudflare WARP via wireproxy (Userspace SOCKS5 Proxy)            */
/* ================================================================== */

function generateWgKeyPair() {
  const { publicKey, privateKey } = crypto.generateKeyPairSync('x25519');
  const privDer = privateKey.export({ type: 'pkcs8', format: 'der' });
  const pubDer = publicKey.export({ type: 'spki', format: 'der' });
  return {
    privateKey: privDer.slice(-32).toString('base64'),
    publicKey: pubDer.slice(-32).toString('base64'),
  };
}

function createSocketReader(socket) {
  let buf = Buffer.alloc(0);
  let waiter = null;
  let closed = false;
  let errObj = null;

  const flush = () => {
    if (!waiter) return;
    if (buf.length >= waiter.n) {
      const out = buf.slice(0, waiter.n);
      buf = buf.slice(waiter.n);
      const w = waiter;
      waiter = null;
      w.resolve(out);
    } else if (errObj) {
      const w = waiter;
      waiter = null;
      w.reject(errObj);
    } else if (closed) {
      const w = waiter;
      waiter = null;
      w.reject(new Error('SOCKS5 socket closed unexpectedly'));
    }
  };

  const onData = (chunk) => {
    buf = Buffer.concat([buf, chunk]);
    flush();
  };
  const onErr = (err) => { errObj = err; flush(); };
  const onClose = () => { closed = true; flush(); };

  socket.on('data', onData);
  socket.on('error', onErr);
  socket.on('close', onClose);

  return {
    read(n) {
      return new Promise((resolve, reject) => {
        waiter = { n, resolve, reject };
        flush();
      });
    },
    detach() {
      socket.off('data', onData);
      socket.off('error', onErr);
      socket.off('close', onClose);
      return buf;
    },
  };
}

function checkWarpTrace(timeoutMs = 8000) {
  return new Promise((resolve, reject) => {
    const targetHost = 'www.cloudflare.com';
    const targetPort = 443;
    let settled = false;
    let tlsSock = null;

    const sock = net.connect(WARP_SOCKS_PORT, '127.0.0.1');
    const done = (err, data) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      try { if (tlsSock) tlsSock.destroy(); } catch (_) {}
      try { sock.destroy(); } catch (_) {}
      if (err) reject(err);
      else resolve(data);
    };

    const timer = setTimeout(() => done(new Error(`WARP trace timeout (${timeoutMs}ms)`)), timeoutMs);
    sock.on('error', (err) => done(err));

    sock.once('connect', async () => {
      try {
        const reader = createSocketReader(sock);
        sock.write(Buffer.from([0x05, 0x01, 0x00]));
        const authResp = await reader.read(2);
        if (authResp[0] !== 0x05 || authResp[1] !== 0x00) {
          return done(new Error(`SOCKS5 auth rejected: ${authResp.toString('hex')}`));
        }

        const hostBuf = Buffer.from(targetHost, 'ascii');
        const portBuf = Buffer.alloc(2);
        portBuf.writeUInt16BE(targetPort, 0);
        sock.write(Buffer.concat([Buffer.from([0x05, 0x01, 0x00, 0x03, hostBuf.length]), hostBuf, portBuf]));

        const head = await reader.read(4);
        if (head[0] !== 0x05 || head[1] !== 0x00) {
          return done(new Error(`SOCKS5 connect rejected: rep=${head[1]}`));
        }
        const atyp = head[3];
        if (atyp === 0x01) await reader.read(6);
        else if (atyp === 0x04) await reader.read(18);
        else if (atyp === 0x03) {
          const lenBuf = await reader.read(1);
          await reader.read(lenBuf[0] + 2);
        }

        reader.detach();
        tlsSock = tls.connect({ socket: sock, servername: targetHost });
        let rawResp = '';
        tlsSock.on('error', (err) => done(err));
        tlsSock.on('data', (c) => { rawResp += c.toString('utf8'); });
        tlsSock.on('end', () => {
          const parts = rawResp.split('\r\n\r\n');
          const body = parts.slice(1).join('\r\n\r\n').trim();
          const info = {};
          for (const line of body.split('\n')) {
            const eq = line.indexOf('=');
            if (eq > 0) info[line.slice(0, eq).trim()] = line.slice(eq + 1).trim();
          }
          if (!info.warp && !info.ip) {
            return done(new Error(`Invalid trace response: ${rawResp.slice(0, 120)}`));
          }
          done(null, info);
        });
        tlsSock.on('secureConnect', () => {
          tlsSock.write(`GET /cdn-cgi/trace HTTP/1.1\r\nHost: ${targetHost}\r\nUser-Agent: curl/8.0\r\nConnection: close\r\n\r\n`);
        });
      } catch (err) {
        done(err);
      }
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

async function ensureWireproxyBinary() {
  if (warpState.binPath && fs.existsSync(warpState.binPath)) return warpState.binPath;

  const extractDir = path.join(WARP_DIR, 'bin');
  try { fs.mkdirSync(extractDir, { recursive: true }); } catch (_) {}

  const existing = findFileRecursive(extractDir, 'wireproxy');
  if (existing && fs.statSync(existing).size > 2 * 1024 * 1024) {
    fs.chmodSync(existing, 0o755);
    warpState.binPath = existing;
    return existing;
  }

  const arch = os.arch() === 'arm64' ? 'arm64' : 'amd64';
  const candidateUrls = [];

  try {
    const rel = await axios.get('https://api.github.com/repos/windtf/wireproxy/releases/latest', {
      timeout: 12000,
      headers: { 'User-Agent': 'xiaozhi-proxy', Accept: 'application/vnd.github+json' },
    });
    const assets = Array.isArray(rel.data?.assets) ? rel.data.assets : [];
    const rx = new RegExp(`linux[_-]${arch}.*\\.tar\\.gz$`, 'i');
    const matched = assets.find((a) => rx.test(a.name || ''));
    if (matched?.browser_download_url) candidateUrls.push(matched.browser_download_url);
  } catch (e) {
    console.warn('[WARP] GitHub API failed:', e.message);
  }

  if (candidateUrls.length === 0) {
    try {
      const redir = await axios.get('https://github.com/windtf/wireproxy/releases/latest', {
        timeout: 12000,
        maxRedirects: 5,
        headers: { 'User-Agent': SC_HEADERS['User-Agent'] },
      });
      const finalUrl = redir.request?.res?.responseUrl || '';
      const m = finalUrl.match(/\/tag\/([^/?#]+)/);
      if (m && m[1]) {
        candidateUrls.push(`https://github.com/windtf/wireproxy/releases/download/${m[1]}/wireproxy_linux_${arch}.tar.gz`);
      }
    } catch (e) {
      console.warn('[WARP] GitHub tag lookup failed:', e.message);
    }
  }

  if (candidateUrls.length === 0) {
    throw new Error('Cannot discover wireproxy release asset URL');
  }

  const tgzPath = path.join(WARP_DIR, 'wireproxy.tar.gz');
  console.log(`[WARP] Downloading ${candidateUrls[0]} ...`);
  await downloadFile(candidateUrls[0], tgzPath);

  await new Promise((resolve, reject) => {
    execFile('tar', ['-xzf', tgzPath, '-C', extractDir], { timeout: 20000 }, (err, _stdout, stderr) => {
      if (err) reject(new Error(`tar extract failed: ${stderr || err.message}`));
      else resolve();
    });
  });
  removeTmpFile(tgzPath);

  const binPath = findFileRecursive(extractDir, 'wireproxy');
  if (!binPath) throw new Error('wireproxy binary not found after extraction');
  fs.chmodSync(binPath, 0o755);
  warpState.binPath = binPath;
  console.log(`[WARP] wireproxy ready at ${binPath}`);
  return binPath;
}

async function getOrRegisterWarpAccount(forceNew = false) {
  if (!forceNew && fs.existsSync(WARP_ACCOUNT_FILE)) {
    try {
      const saved = JSON.parse(fs.readFileSync(WARP_ACCOUNT_FILE, 'utf8'));
      if (saved.privateKey && saved.peerPublicKey && saved.v4 && saved.endpointHost) {
        return saved;
      }
    } catch (_) {}
  }

  const keys = generateWgKeyPair();
  const installId = crypto.randomBytes(11).toString('hex');
  const headers = {
    'Content-Type': 'application/json; charset=UTF-8',
    'User-Agent': 'okhttp/3.12.1',
    'CF-Client-Version': 'a-6.11-2223',
  };

  console.log('[WARP] Registering ephemeral Cloudflare WARP account ...');
  const regResp = await axios.post(
    'https://api.cloudflareclient.com/v0a2158/reg',
    {
      key: keys.publicKey,
      install_id: installId,
      fcm_token: `${installId}:APA91b${crypto.randomBytes(16).toString('hex')}`,
      tos: new Date().toISOString(),
      model: 'PC',
      serial_number: '',
      locale: 'en_US',
    },
    { headers, timeout: 15000 }
  );

  const data = regResp.data || {};
  const peer = data.config?.peers?.[0] || {};
  const addrV4 = data.config?.interface?.addresses?.v4;
  const peerPubKey = peer.public_key;
  const rawEndpoint = peer.endpoint?.host || 'engage.cloudflareclient.com:2408';

  if (!addrV4 || !peerPubKey) {
    throw new Error(`Invalid WARP reg response: ${JSON.stringify(data).slice(0, 200)}`);
  }

  if (data.id && data.token && data.warp_enabled === false) {
    await axios.patch(
      `https://api.cloudflareclient.com/v0a2158/reg/${data.id}`,
      { warp_enabled: true },
      { headers: { ...headers, Authorization: `Bearer ${data.token}` }, timeout: 10000 }
    ).catch(() => {});
  }

  const hostOnly = rawEndpoint.replace(/:\d+$/, '').replace(/^\[|\]$/g, '');
  const account = {
    privateKey: keys.privateKey,
    peerPublicKey: peerPubKey,
    v4: addrV4,
    endpointHost: hostOnly,
    createdAt: new Date().toISOString(),
  };
  fs.writeFileSync(WARP_ACCOUNT_FILE, JSON.stringify(account), { mode: 0o600 });
  console.log(`[WARP] Registered OK (addr=${addrV4}, host=${hostOnly})`);
  return account;
}

function stopWireproxy() {
  if (warpState.proc) {
    try { warpState.proc.kill('SIGKILL'); } catch (_) {}
    warpState.proc = null;
  }
  warpState.ready = false;
}

async function resolveEndpointHost(host) {
  const custom = (process.env.WARP_ENDPOINT || '').trim();
  if (custom) return custom;
  if (/^[a-z]/i.test(host)) {
    try {
      const ips = await dns.resolve4(host);
      if (ips && ips.length > 0) return ips[0];
    } catch (_) {}
  }
  return host;
}

async function startWireproxyWithConfig(binPath, confText, endpointLabel) {
  stopWireproxy();
  await new Promise((r) => setTimeout(r, 150));

  fs.writeFileSync(WARP_CONF_FILE, confText, { mode: 0o600 });
  warpState.stderrTail = '';

  const proc = spawn(binPath, ['-c', WARP_CONF_FILE], { stdio: ['ignore', 'pipe', 'pipe'] });
  warpState.proc = proc;

  let exitedEarly = false;
  let exitInfo = '';
  const appendLog = (chunk) => {
    warpState.stderrTail = (warpState.stderrTail + chunk.toString('utf8')).slice(-2000);
  };
  proc.stdout.on('data', appendLog);
  proc.stderr.on('data', appendLog);
  proc.on('exit', (code, sig) => {
    exitedEarly = true;
    exitInfo = `code=${code} signal=${sig}`;
    if (warpState.proc === proc) {
      warpState.proc = null;
      warpState.ready = false;
    }
  });
  proc.on('error', (err) => {
    exitedEarly = true;
    exitInfo = err.message;
  });

  await new Promise((r) => setTimeout(r, 1000));
  if (exitedEarly) {
    throw new Error(`wireproxy exited (${exitInfo}): ${warpState.stderrTail.slice(-300)}`);
  }

  let lastErr = null;
  for (let i = 0; i < 2; i++) {
    try {
      const trace = await checkWarpTrace(7000);
      const isWarp = trace.warp === 'on' || trace.warp === 'plus';
      if (!isWarp) {
        throw new Error(`Trace reachable but warp=${trace.warp} (ip=${trace.ip})`);
      }
      warpState.ready = true;
      warpState.endpoint = endpointLabel;
      warpState.trace = trace;
      warpState.lastError = null;
      console.log(`[WARP] Tunnel UP via ${endpointLabel} (ip=${trace.ip}, loc=${trace.loc}, colo=${trace.colo}, warp=${trace.warp})`);
      return true;
    } catch (err) {
      lastErr = err;
      if (exitedEarly) break;
      await new Promise((r) => setTimeout(r, 1000));
    }
  }

  stopWireproxy();
  throw lastErr || new Error('WARP trace check failed');
}

async function ensureWarp(forceRestart = false) {
  if (process.env.DISABLE_WARP === '1') {
    warpState.lastError = 'Disabled by DISABLE_WARP=1';
    return false;
  }

  if (!forceRestart && warpState.ready && warpState.proc) {
    return true;
  }

  if (warpInitPromise && !forceRestart) {
    return warpInitPromise;
  }

  warpInitPromise = (async () => {
    warpState.attempts = [];
    const binPath = await ensureWireproxyBinary();

    const customConf = (process.env.WARP_CONFIG || '').trim();
    if (customConf) {
      let conf = customConf;
      if (!/\[socks5\]/i.test(conf)) {
        conf += `\n\n[Socks5]\nBindAddress = 127.0.0.1:${WARP_SOCKS_PORT}\n`;
      }
      try {
        await startWireproxyWithConfig(binPath, conf, 'custom_WARP_CONFIG');
        warpState.attempts.push({ endpoint: 'custom_WARP_CONFIG', ok: true, error: null });
        return true;
      } catch (e) {
        warpState.lastError = e.message;
        warpState.attempts.push({ endpoint: 'custom_WARP_CONFIG', ok: false, error: e.message });
        return false;
      }
    }

    const account = await getOrRegisterWarpAccount(forceRestart);
    const resolvedHost = await resolveEndpointHost(account.endpointHost);

    const endpoints = [];
    if (resolvedHost.includes(':')) {
      endpoints.push(resolvedHost);
    } else {
      for (const p of WARP_PORTS) endpoints.push(`${resolvedHost}:${p}`);
    }

    for (const ep of endpoints) {
      const conf = [
        '[Interface]',
        `PrivateKey = ${account.privateKey}`,
        `Address = ${account.v4}/32`,
        'DNS = 1.1.1.1',
        'MTU = 1280',
        '',
        '[Peer]',
        `PublicKey = ${account.peerPublicKey}`,
        `Endpoint = ${ep}`,
        'AllowedIPs = 0.0.0.0/0',
        '',
        '[Socks5]',
        `BindAddress = 127.0.0.1:${WARP_SOCKS_PORT}`,
        '',
      ].join('\n');

      try {
        await startWireproxyWithConfig(binPath, conf, ep);
        warpState.attempts.push({ endpoint: ep, ok: true, error: null });
        return true;
      } catch (e) {
        console.warn(`[WARP] Failed ${ep}: ${e.message}`);
        warpState.lastError = `[${ep}] ${e.message}`;
        warpState.attempts.push({ endpoint: ep, ok: false, error: e.message });
      }
    }
    return false;
  })().catch((err) => {
    warpState.ready = false;
    warpState.lastError = err.message;
    console.error('[WARP] Init error:', err.message);
    return false;
  }).finally(() => {
    warpInitPromise = null;
  });

  return warpInitPromise;
}

process.on('SIGTERM', () => { stopWireproxy(); process.exit(0); });
process.on('SIGINT', () => { stopWireproxy(); process.exit(0); });

/* ================================================================== */
/*  Proxy & Cookie Helpers                                            */
/* ================================================================== */

function parseProxyList() {
  const raw = (process.env.YT_PROXY || '').trim();
  if (!raw) {
    return process.env.DISABLE_WARP === '1' ? [] : ['__WARP__'];
  }
  const items = raw.split(/[\r\n,;]+/).map((s) => s.trim()).filter(Boolean);
  const proxies = [];
  for (const item of items) {
    const low = item.toLowerCase();
    if (low === 'warp') {
      proxies.push('__WARP__');
      continue;
    }
    if (low === 'direct') {
      proxies.push('');
      continue;
    }
    if (/^(https?|socks4a?|socks5h?):\/\//i.test(item)) {
      proxies.push(item);
      continue;
    }
    const parts = item.split(':');
    if (parts.length === 4 && /^\d+$/.test(parts[1])) {
      proxies.push(`http://${encodeURIComponent(parts[2])}:${encodeURIComponent(parts[3])}@${parts[0]}:${parts[1]}`);
    } else if (parts.length === 2 && /^\d+$/.test(parts[1])) {
      proxies.push(`http://${parts[0]}:${parts[1]}`);
    }
  }
  return proxies;
}

function maskProxy(proxyUrl) {
  if (!proxyUrl) return 'direct';
  if (proxyUrl === '__WARP__' || proxyUrl === WARP_SOCKS_URL) return 'cloudflare_warp';
  try {
    const u = new URL(proxyUrl);
    return `${u.protocol}//${u.hostname}:${u.port || ''}`;
  } catch (_) {
    return 'configured';
  }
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
    console.log(`Loaded YT_COOKIES (${ytCookieCount} cookies)`);
  } catch (e) {
    console.warn('Invalid YT_COOKIES:', e.message);
  }
  return ytCookiePath;
}

/* ================================================================== */
/*  yt-dlp Bootstrap (Python3 zipapp uu tien tren Render Free)        */
/* ================================================================== */

function detectPython3() {
  return new Promise((resolve) => {
    execFile('python3', ['--version'], { timeout: 3000 }, (err, stdout, stderr) => {
      if (err) return resolve(null);
      const out = `${stdout || ''} ${stderr || ''}`.trim();
      const m = out.match(/Python\s+(\d+)\.(\d+)/i);
      if (!m) return resolve(null);
      const major = parseInt(m[1], 10);
      const minor = parseInt(m[2], 10);
      return (major > 3 || (major === 3 && minor >= 9)) ? resolve(`${major}.${minor}`) : resolve(null);
    });
  });
}

async function ensureYtDlp() {
  if (ytDlpInfo && fs.existsSync(ytDlpInfo.binPath)) return ytDlpInfo;

  if (!ytDlpReadyPromise) {
    ytDlpReadyPromise = (async () => {
      const pyVer = await detectPython3();
      const usePython = Boolean(pyVer);
      const binPath = usePython ? YTDLP_PY_PATH : YTDLP_BIN_PATH;
      const minBytes = usePython ? 1500000 : 5000000;

      let needDownload = true;
      try {
        if (fs.existsSync(binPath) && fs.statSync(binPath).size > minBytes) needDownload = false;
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
      console.log(`[yt-dlp] Ready mode=${usePython ? `python3_${pyVer}` : 'standalone'} js=${supportsJsRuntime}`);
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

/* ================================================================== */
/*  General Helpers + Bo loc ban goc                                  */
/* ================================================================== */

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

function scoreTrackTitle(title, keyword, durationSec, authorName = '', targetArtist = '', targetDuration = 0) {
  const t = normalizeText(title);
  const k = normalizeText(keyword);
  const a = normalizeText(authorName);
  const ta = normalizeText(targetArtist);

  const wantsRemix = /\b(remix|mix|dj|nonstop|vinahouse|edm|mashup|medley|synthwave|disco|vaporwave|retrowave|city pop|phonk|house|techno|trance|dubstep|hardstyle|drill|remake|flip|extended|80s|90s|ver|version|prod|bass)\b/.test(k);
  const wantsCover = /\b(cover|karaoke|beat|instrumental|acoustic|piano|guitar|live|fancam)\b/.test(k);
  const wantsAltered = /\b(sped up|speed up|slowed|reverb|nightcore|8d|lofi|lo fi)\b/.test(k);
  const wantsFanmade = /\b(fanmade|unofficial)\b/.test(k);

  let score = 0;
  if (!wantsRemix && /\b(remix|mix|dj|nonstop|vinahouse|edm|trap|mashup|medley|bootleg|club|synthwave|disco|vaporwave|retrowave|city pop|phonk|house|techno|trance|dubstep|hardstyle|drill|remake|flip|extended|prod|bass boosted)\b/.test(t)) {
    score += 75;
  }
  if (!wantsRemix && /\b(80s|90s|edit|version|tiktok|trend)\b/.test(t)) {
    score += 45;
  }
  if (!wantsCover && /\b(cover|karaoke|beat|instrumental|piano|guitar|acoustic|violin|flute|live|fancam)\b/.test(t)) {
    score += 50;
  }
  if (!wantsAltered && /\b(sped up|speed up|slowed|reverb|nightcore|8d|lofi|lo fi|chipmunk)\b/.test(t)) {
    score += 45;
  }
  if (!wantsFanmade && /\b(fanmade|unofficial)\b/.test(t)) {
    score += 12;
  }
  if (/\b(teaser|trailer|reaction|demo|preview|snippet|parody|che|nhac chuong|ringtone)\b/.test(t)) {
    score += 60;
  }

  if (targetDuration > 0 && durationSec > 0) {
    const diff = Math.abs(durationSec - targetDuration);
    if (diff > 90) score += 120;
    else if (diff > 45) score += 65;
    else if (diff > 20) score += 20;
  } else {
    if (!wantsRemix && durationSec > 480) score += 70;
    if (durationSec > 0 && durationSec < 90) score += 35;
  }

  if (ta && a) {
    const taShort = ta.split(' ').slice(0, 2).join(' ');
    if (a.includes(ta)) score -= 35;
    else if (taShort.length >= 4 && a.includes(taShort)) score -= 18;
  }

  if (k && t.includes(k)) score -= 10;
  if (/\b(official|mv|music video|original)\b/.test(t)) score -= 14;
  return score;
}

async function searchYouTubeMeta(keyword, targetArtist = '') {
  const key = normalizeText(keyword);
  const now = Date.now();
  let videos = null;

  const cached = ytSearchCache.get(key);
  if (cached && now - cached.createdAt < FRAME_TTL_MS) {
    videos = cached.videos;
  } else {
    const res = await withTimeout(ytSearch(keyword), 8000, 'yt-search');
    videos = (res?.videos || []).filter((v) => v && v.videoId && !v.live && (v.seconds || 0) >= 35);
    if (videos.length > 0) {
      if (ytSearchCache.size >= 50) ytSearchCache.delete(ytSearchCache.keys().next().value);
      ytSearchCache.set(key, { videos, createdAt: now });
    }
  }

  if (!videos || videos.length === 0) return null;

  const ordered = [...videos].sort(
    (a, b) =>
      scoreTrackTitle(a.title, keyword, a.seconds || 0, a.author?.name || '', targetArtist, 0) -
      scoreTrackTitle(b.title, keyword, b.seconds || 0, b.author?.name || '', targetArtist, 0)
  );
  const top = ordered[0];
  return {
    videoId: top.videoId,
    title: top.title || keyword,
    artist: top.author?.name || '',
    duration: top.seconds || 0,
    frames: buildYtFrames(top.videoId, 240),
  };
}

function getCachedYtFile(videoId) {
  if (!videoId) return null;
  const cached = ytFileCache.get(videoId);
  if (!cached) return null;
  if (Date.now() - cached.createdAt > YT_FILE_TTL_MS || !fs.existsSync(cached.filePath)) {
    ytFileCache.delete(videoId);
    return null;
  }
  try {
    const st = fs.statSync(cached.filePath);
    if (st.size > 16384) return { filePath: cached.filePath, fileSize: st.size };
  } catch (_) {}
  ytFileCache.delete(videoId);
  return null;
}

/* ================================================================== */
/*  Layer 1: YouTube Live-Streaming + Disk-Caching Job                */
/* ================================================================== */

function buildYtDlpArgs(info, videoUrl, proxyUrl, cookieFile, customClients) {
  const args = [
    '-4',
    '--no-playlist',
    '--no-part',
    '--no-progress',
    '--no-check-certificates',
    '--cache-dir', YTDLP_CACHE_DIR,
    '--socket-timeout', '15',
    '-f', 'bestaudio[abr<=128][ext=m4a]/bestaudio[abr<=128]/bestaudio[ext=m4a]/bestaudio/best',
  ];
  if (info.supportsJsRuntime) {
    args.push('--js-runtimes', 'node');
  }
  if (proxyUrl) {
    args.push('--proxy', proxyUrl);
  }
  if (cookieFile) {
    args.push('--cookies', cookieFile);
  }
  if (customClients) {
    args.push('--extractor-args', `youtube:player_client=${customClients}`);
  }
  args.push('-o', '-', videoUrl);
  return args;
}

function createYtLiveMp3Job(id, videoId, proxyUrl, cookieFile, info, customClients = DEFAULT_YT_CLIENTS, firstTimeoutMs = YT_FIRST_MP3_TIMEOUT_MS) {
  const outPath = path.join(TMP_AUDIO_DIR, `yt_${videoId}_${id}.mp3`);
  const videoUrl = `https://www.youtube.com/watch?v=${videoId}`;
  const ytArgs = buildYtDlpArgs(info, videoUrl, proxyUrl, cookieFile, customClients);
  const ytCmd = info.usePython ? 'python3' : info.binPath;
  const ytCmdArgs = info.usePython ? [info.binPath, ...ytArgs] : ytArgs;

  const ffArgs = [
    '-hide_banner', '-loglevel', 'warning',
    '-fflags', '+genpts', '-analyzeduration', '500000', '-probesize', '131072',
    '-i', 'pipe:0',
    '-vn', '-sn', '-dn', '-threads', '1',
    '-c:a', 'libmp3lame', '-b:a', '96k', '-compression_level', '9', '-ar', '44100', '-ac', '2',
    '-id3v2_version', '0', '-write_xing', '0', '-f', 'mp3', 'pipe:1',
  ];

  const t0 = Date.now();
  activeOutPaths.add(outPath);
  const fileStream = fs.createWriteStream(outPath);
  fileStream.on('error', () => {});

  const yt = spawn(ytCmd, ytCmdArgs, { stdio: ['ignore', 'pipe', 'pipe'] });
  const ff = spawn(ffmpegPath, ffArgs, { stdio: ['pipe', 'pipe', 'pipe'] });
  ff.stdin.on('error', () => {});

  const job = {
    id,
    videoId,
    proxyUrl,
    cookieFile,
    clients: customClients || 'default',
    outPath,
    startedAt: t0,
    chunks: [],
    totalMp3Bytes: 0,
    ytRawBytes: 0,
    listeners: new Set(),
    aborted: false,
    done: false,
    ok: false,
    error: null,
    filePath: null,
    fileSize: 0,
    firstMp3Ms: null,
    ytStderr: '',
    ffStderr: '',
    firstMp3Promise: null,
    abort: null,
  };

  let settledFirst = false;
  let resolveFirst;
  job.firstMp3Promise = new Promise((r) => { resolveFirst = r; });

  const formatErrTail = (fallback) => {
    const lines = job.ytStderr.trim().split('\n').map((l) => l.trim()).filter(Boolean);
    return lines.slice(-5).join(' | ') || fallback;
  };

  const settleFirst = (ok, errMsg = '') => {
    if (settledFirst) return;
    settledFirst = true;
    clearTimeout(firstTimer);
    if (!ok) {
      job.error = errMsg;
      lastYtError = `[${maskProxy(proxyUrl)}, ${job.clients}] ${errMsg}`;
    } else {
      job.firstMp3Ms = Date.now() - t0;
      lastYtError = null;
    }
    resolveFirst({ ok, error: errMsg || null, ms: Date.now() - t0, bytes: job.totalMp3Bytes });
  };

  const cleanupDisk = () => {
    activeOutPaths.delete(outPath);
    try { fileStream.destroy(); } catch (_) {}
    removeTmpFile(outPath);
  };

  job.abort = (reason = 'aborted') => {
    if (job.aborted || job.done) return;
    job.aborted = true;
    job.done = true;
    job.ok = false;
    job.error = reason;
    clearTimeout(firstTimer);
    if (!yt.killed) { try { yt.kill('SIGKILL'); } catch (_) {} }
    if (!ff.killed) { try { ff.kill('SIGKILL'); } catch (_) {} }
    if (activeYtJob === job) activeYtJob = null;
    settleFirst(false, reason);
    for (const l of job.listeners) {
      try { l.onEnd(false); } catch (_) {}
    }
    job.listeners.clear();
    job.chunks = null;
    cleanupDisk();
  };

  const firstTimer = setTimeout(() => {
    const msg = `TIMEOUT(${Math.round(firstTimeoutMs / 1000)}s): ${formatErrTail('no MP3 output')}`;
    console.warn(`[YT-JOB] ${id} ${msg}`);
    job.abort(msg);
  }, firstTimeoutMs);

  yt.stderr.on('data', (c) => {
    job.ytStderr = (job.ytStderr + c.toString('utf8')).slice(-2500);
  });
  ff.stderr.on('data', (c) => {
    job.ffStderr = (job.ffStderr + c.toString('utf8')).slice(-1200);
  });

  yt.stdout.on('data', (chunk) => {
    if (job.aborted) return;
    job.ytRawBytes += chunk.length;
    if (!ff.stdin.destroyed && !ff.stdin.writableEnded) {
      if (!ff.stdin.write(chunk)) {
        yt.stdout.pause();
        ff.stdin.once('drain', () => { if (!job.aborted) yt.stdout.resume(); });
      }
    }
  });

  yt.stdout.on('end', () => {
    if (!ff.stdin.destroyed && !ff.stdin.writableEnded) ff.stdin.end();
  });

  yt.on('error', (err) => {
    job.abort(`yt-dlp spawn error: ${err.message}`);
  });

  yt.on('close', (code) => {
    if (!job.aborted && job.ytRawBytes < 2048) {
      const msg = formatErrTail(`yt-dlp exit=${code} rawBytes=${job.ytRawBytes}`);
      console.warn(`[YT-JOB] ${id} failed before audio: ${msg}`);
      job.abort(msg);
    }
  });

  ff.stdout.on('data', (chunk) => {
    if (job.aborted) return;
    job.totalMp3Bytes += chunk.length;
    if (job.chunks) job.chunks.push(chunk);
    if (!fileStream.destroyed && !fileStream.writableEnded) {
      fileStream.write(chunk);
    }
    if (!settledFirst && job.totalMp3Bytes >= 2048) {
      console.log(`[YT-JOB] ${id} first MP3 ready in ${Date.now() - t0}ms via ${maskProxy(proxyUrl)} (${job.clients})`);
      settleFirst(true);
    }
    for (const l of job.listeners) {
      try { l.onChunk(chunk); } catch (_) {}
    }
  });

  ff.on('error', (err) => {
    job.abort(`ffmpeg spawn error: ${err.message}`);
  });

  ff.on('close', (code) => {
    if (job.aborted) return;
    clearTimeout(firstTimer);
    if (activeYtJob === job) activeYtJob = null;

    const finalize = () => {
      activeOutPaths.delete(outPath);
      const ok = code === 0 && job.totalMp3Bytes > 16384 && fs.existsSync(outPath);
      job.done = true;
      job.ok = ok;
      if (ok) {
        try {
          const st = fs.statSync(outPath);
          job.filePath = outPath;
          job.fileSize = st.size;
          ytFileCache.set(videoId, { filePath: outPath, fileSize: st.size, createdAt: Date.now() });
          pruneTmpFiles();
          console.log(`[YT-JOB] ${id} finished & cached (${st.size} bytes in ${Date.now() - t0}ms)`);
        } catch (_) {
          job.ok = false;
        }
      } else {
        const msg = formatErrTail(`ffmpeg exit=${code} mp3Bytes=${job.totalMp3Bytes} ff=${job.ffStderr.slice(-200)}`);
        console.warn(`[YT-JOB] ${id} incomplete: ${msg}`);
        removeTmpFile(outPath);
        settleFirst(false, msg);
      }

      if (!settledFirst) settleFirst(job.ok, job.error || 'empty stream');
      for (const l of job.listeners) {
        try { l.onEnd(job.ok); } catch (_) {}
      }
      job.listeners.clear();
      job.chunks = null;
    };

    if (!fileStream.destroyed && !fileStream.writableEnded) {
      fileStream.once('finish', finalize);
      fileStream.end();
    } else {
      finalize();
    }
  });

  return job;
}

async function resolveProxyForYt(forceWarp = false) {
  const proxies = forceWarp ? ['__WARP__'] : parseProxyList();
  if (proxies.length === 0) return { proxy: null, error: 'No proxy or WARP configured' };

  const idx = preferredProxyIdx % proxies.length;
  let proxy = proxies[idx];
  if (proxy === '__WARP__') {
    const warpOk = await ensureWarp(false);
    if (!warpOk) {
      return { proxy: null, error: warpState.lastError || 'Cloudflare WARP unavailable' };
    }
    proxy = WARP_SOCKS_URL;
  }
  return { proxy, error: null };
}

/* ================================================================== */
/*  Layer 2: SoundCloud Fallback (khop ten + ca si + thoi luong)      */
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

async function searchSoundCloud(keyword, targetArtist = '', targetDuration = 0) {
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
    const sa = scoreTrackTitle(a.title, keyword, Math.round((a.duration || 0) / 1000), a.user?.username || '', targetArtist, targetDuration);
    const sb = scoreTrackTitle(b.title, keyword, Math.round((b.duration || 0) / 1000), b.user?.username || '', targetArtist, targetDuration);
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
/*  Image Frame Processor (240x240 JPEG / RGB565, 1 thread)           */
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

    const args = ['-hide_banner', '-loglevel', 'error', '-threads', '1', '-i', 'pipe:0', '-vf', vf, '-frames:v', '1', ...outArgs];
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
    return h.endsWith('.ytimg.com') || h.endsWith('.sndcdn.com') || h.endsWith('.zmdcdn.me') || h.endsWith('.zadn.vn');
  } catch (_) {
    return false;
  }
}

/* ================================================================== */
/*  HLS + Stream Pipe Helpers + Pre-encode MP3 (SoundCloud)           */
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
  let sentSeg = 0;
  for (let i = 0; i < items.length; i++) {
    if (state.aborted || ff.stdin.destroyed) break;
    const seg = items[i];
    const data = await fetchSegmentWithRetry(seg.url, hdrs, seg.range, state.ac.signal, `seg ${i + 1}/${items.length}`);
    if (state.aborted || ff.stdin.destroyed) break;
    if (!(await writeToStdin(ff.stdin, data))) break;
    sentSeg++;
  }
  console.log(`[HLS] Fed ${sentSeg}/${items.length} segments (aborted=${state.aborted})`);
  if (!ff.stdin.destroyed && !ff.stdin.writableEnded) ff.stdin.end();
}

function startPrepareMp3(id, entry) {
  if (!entry || entry.mode !== 'ffmpeg_mp3' || entry.prepPromise) return;
  if (!ffmpegPath || !fs.existsSync(ffmpegPath) || (entry.duration || 0) > 480) return;

  const outPath = path.join(TMP_AUDIO_DIR, `sc_${id}.mp3`);
  const state = { aborted: false, ac: new AbortController() };
  let stderrBuf = '';
  activeOutPaths.add(outPath);

  const args = [
    '-hide_banner', '-loglevel', 'warning',
    '-fflags', '+genpts', '-analyzeduration', '1000000', '-probesize', '262144',
    '-i', 'pipe:0',
    '-vn', '-sn', '-dn', '-threads', '1',
    '-c:a', 'libmp3lame', '-b:a', '96k', '-compression_level', '9', '-ar', '44100', '-ac', '2',
    '-id3v2_version', '0', '-write_xing', '0', '-y', outPath,
  ];

  const ff = spawn(ffmpegPath, args, { stdio: ['pipe', 'ignore', 'pipe'] });
  ff.stdin.on('error', () => {});
  ff.stderr.on('data', (c) => { if (stderrBuf.length < 1500) stderrBuf += c.toString(); });

  entry.prepAbort = () => {
    state.aborted = true;
    try { state.ac.abort(); } catch (_) {}
    if (!ff.killed) { try { ff.kill('SIGKILL'); } catch (_) {} }
    activeOutPaths.delete(outPath);
    removeTmpFile(outPath);
  };

  const t0 = Date.now();
  entry.prepPromise = new Promise((resolve) => {
    ff.on('error', (err) => {
      console.error(`[PREP] ${id} spawn error:`, err.message);
      activeOutPaths.delete(outPath);
      removeTmpFile(outPath);
      resolve(false);
    });
    ff.on('close', (code) => {
      activeOutPaths.delete(outPath);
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
      feedHlsToFfmpeg(entry.url, ff, entry.referer, state).catch((err) => {
        if (!state.aborted) console.error(`[PREP] ${id} HLS error:`, err.message);
        if (!ff.stdin.destroyed) ff.stdin.end();
      });
    } else {
      axios({
        method: 'GET', url: entry.url, responseType: 'stream', maxRedirects: 5, timeout: 20000,
        headers: { 'User-Agent': SC_HEADERS['User-Agent'], Referer: entry.referer || 'https://soundcloud.com/' },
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

function saveStreamEntry(entry, customId = null) {
  const now = Date.now();
  for (const [k, v] of streamCache.entries()) {
    if (now - v.createdAt > CACHE_TTL_MS) {
      if (v.prepAbort) v.prepAbort();
      if (v.job && !v.job.done) v.job.abort('expired');
      streamCache.delete(k);
    }
  }
  if (streamCache.size >= 20) {
    const oldestKey = streamCache.keys().next().value;
    const oldest = streamCache.get(oldestKey);
    if (oldest) {
      if (oldest.prepAbort) oldest.prepAbort();
      if (oldest.job && !oldest.job.done) oldest.job.abort('evicted');
    }
    streamCache.delete(oldestKey);
  }
  const id = customId || crypto.randomBytes(8).toString('hex');
  const stored = { ...entry, streamCompleted: false, createdAt: now };
  streamCache.set(id, stored);
  if (stored.mode === 'ffmpeg_mp3') startPrepareMp3(id, stored);
  return id;
}

function serveFileWithLength(req, res, filePath, label, onFinished) {
  const st = fs.statSync(filePath);
  const total = st.size;
  const rangeHdr = req.headers.range;

  res.setHeader('Content-Type', 'audio/mpeg');
  res.setHeader('Accept-Ranges', 'bytes');
  res.setHeader('Cache-Control', 'no-cache');
  res.setHeader('Connection', 'close');

  let start = 0;
  let end = total - 1;
  let isPartial = false;

  if (rangeHdr) {
    const m = String(rangeHdr).match(/bytes=(\d*)-(\d*)/i);
    if (m) {
      start = m[1] ? parseInt(m[1], 10) : 0;
      end = m[2] ? Math.min(total - 1, parseInt(m[2], 10)) : total - 1;
      if (!Number.isFinite(start) || start >= total || start > end) {
        res.setHeader('Content-Range', `bytes */${total}`);
        return res.status(416).end();
      }
      isPartial = true;
    }
  }

  const chunkSize = end - start + 1;
  if (isPartial) {
    res.status(206);
    res.setHeader('Content-Range', `bytes ${start}-${end}/${total}`);
  }
  res.setHeader('Content-Length', String(chunkSize));

  const rs = fs.createReadStream(filePath, { start, end });
  res.on('close', () => { if (!rs.destroyed) rs.destroy(); });
  rs.on('error', () => { if (!res.writableEnded) res.end(); });
  rs.on('end', () => {
    if (end >= total - 1 && onFinished) onFinished();
  });

  console.log(`[PLAY] ${label} serving cached MP3 (${isPartial ? `206 ${start}-${end}/${total}` : `${total} bytes`})`);
  rs.pipe(res);
}

async function streamTrackLive(id, track, res, options = {}) {
  const headersAlreadySent = Boolean(options.headersAlreadySent || res.headersSent);

  if (track.mode === 'direct_mp3' && !headersAlreadySent) {
    const upstream = await axios({
      method: 'GET', url: track.url, responseType: 'stream', maxRedirects: 5, timeout: 15000,
      headers: { 'User-Agent': SC_HEADERS['User-Agent'], Referer: track.referer || 'https://soundcloud.com/' },
    });
    res.setHeader('Content-Type', upstream.headers['content-type'] || 'audio/mpeg');
    if (upstream.headers['content-length']) res.setHeader('Content-Length', upstream.headers['content-length']);
    res.setHeader('Connection', 'close');
    upstream.data.on('end', () => { if (options.onFinished) options.onFinished(); });
    upstream.data.on('error', () => { if (!res.writableEnded) res.end(); });
    res.on('close', () => { if (!res.writableEnded) upstream.data.destroy(); });
    upstream.data.pipe(res);
    return;
  }

  if (!ffmpegPath || !fs.existsSync(ffmpegPath)) {
    if (!headersAlreadySent) return res.status(500).type('text/plain; charset=utf-8').send(`ffmpeg-static missing: ${ffmpegPath}`);
    if (!res.writableEnded) res.end();
    return;
  }

  const args = [
    '-hide_banner', '-loglevel', 'warning',
    '-fflags', '+genpts', '-analyzeduration', '1000000', '-probesize', '262144',
    '-i', 'pipe:0',
    '-vn', '-sn', '-dn', '-threads', '1',
    '-c:a', 'libmp3lame', '-b:a', '96k', '-compression_level', '9', '-ar', '44100', '-ac', '2',
    '-id3v2_version', '0', '-write_xing', '0', '-f', 'mp3', 'pipe:1',
  ];

  const state = { aborted: false, finished: false, ac: new AbortController() };
  const ff = spawn(ffmpegPath, args, { stdio: ['pipe', 'pipe', 'pipe'] });
  ff.stdin.on('error', () => {});
  let started = headersAlreadySent;
  let bytesSent = 0;
  let stderrBuf = '';

  const cleanup = () => {
    try { state.ac.abort(); } catch (_) {}
    if (!ff.killed) { try { ff.kill('SIGKILL'); } catch (_) {} }
  };

  const sendFail = (status, msg) => {
    lastPlayError = { time: new Date().toISOString(), status, mode: track.mode, msg };
    console.error('play failed:', lastPlayError);
    if (!state.finished) {
      state.finished = true;
      if (!res.headersSent) res.status(status).type('text/plain; charset=utf-8').send(msg);
      else if (!res.writableEnded) res.end();
    }
  };

  const startTimer = setTimeout(() => {
    if (!started && !state.finished) {
      cleanup();
      sendFail(504, `ffmpeg timeout after 25s.\nstderr:\n${stderrBuf || '(empty)'}`);
    }
  }, 25000);

  ff.stderr.on('data', (chunk) => {
    stderrBuf = (stderrBuf + chunk.toString('utf8')).slice(-2000);
  });

  ff.stdout.on('data', (chunk) => {
    if (state.finished || res.writableEnded) return;
    if (!started) {
      started = true;
      clearTimeout(startTimer);
      res.setHeader('Content-Type', 'audio/mpeg');
      res.setHeader('Cache-Control', 'no-cache');
      res.setHeader('Accept-Ranges', 'none');
      res.setHeader('X-Accel-Buffering', 'no');
      res.setHeader('Connection', 'close');
      res.flushHeaders();
      res.write(ID3V2_EMPTY_HEADER);
    }
    bytesSent += chunk.length;
    if (!res.write(chunk)) {
      ff.stdout.pause();
      res.once('drain', () => { if (!state.finished && !res.writableEnded) ff.stdout.resume(); });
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
    console.log(`[PLAY] ${id} live closed code=${code} bytes=${bytesSent} aborted=${state.aborted}`);
    if (!started) {
      sendFail(502, `ffmpeg exited code=${code} signal=${signal}\n${stderrBuf}`);
    } else if (!state.finished) {
      state.finished = true;
      if (code === 0 && !state.aborted && bytesSent > 16384 && options.onFinished) {
        options.onFinished();
      }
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

  if (track.isHls || /\.m3u8/i.test(track.url)) {
    feedHlsToFfmpeg(track.url, ff, track.referer, state).catch((err) => {
      if (state.aborted || state.finished) return;
      clearTimeout(startTimer);
      cleanup();
      sendFail(502, `HLS feed error: ${err.message}`);
    });
  } else {
    axios({
      method: 'GET', url: track.url, responseType: 'stream', maxRedirects: 5, timeout: 20000,
      headers: { 'User-Agent': SC_HEADERS['User-Agent'], Referer: track.referer || 'https://soundcloud.com/' },
      signal: state.ac.signal,
    }).then((upstream) => {
      upstream.data.on('error', () => { if (!ff.stdin.destroyed) ff.stdin.end(); });
      upstream.data.pipe(ff.stdin);
    }).catch((err) => {
      if (state.aborted || state.finished) return;
      clearTimeout(startTimer);
      cleanup();
      sendFail(502, `Upstream feed error: ${err.message}`);
    });
  }
}

/* ================================================================== */
/*  HTTP Routes                                                       */
/* ================================================================== */

app.get('/', (req, res) => res.status(200).send('Xiaozhi YouTube WARP Proxy v2.9.1 OK'));
app.get('/health', (req, res) => res.status(200).send('OK'));

app.get('/debug_warp', async (req, res) => {
  const forceRestart = req.query.refresh === '1';
  const t0 = Date.now();
  const ok = await ensureWarp(forceRestart);
  return res.json({
    version: '2.9.1',
    ok,
    ms: Date.now() - t0,
    disabled_by_env: process.env.DISABLE_WARP === '1',
    has_custom_warp_config: Boolean((process.env.WARP_CONFIG || '').trim()),
    proxy: WARP_SOCKS_URL,
    endpoint: warpState.endpoint,
    trace: warpState.trace,
    last_error: warpState.lastError,
    attempts: warpState.attempts,
    effective_yt_proxy: parseProxyList().map(maskProxy),
  });
});

app.get('/debug_error', (req, res) => {
  let cacheFiles = 0;
  try { cacheFiles = fs.readdirSync(YTDLP_CACHE_DIR).length; } catch (_) {}
  res.json({
    version: '2.9.1',
    ffmpeg_path: ffmpegPath || null,
    silent_mp3_ready: Boolean(silentMp3Chunk),
    silent_mp3_bytes: silentMp3Chunk ? silentMp3Chunk.length : 0,
    yt_dlp_ready: Boolean(ytDlpInfo && fs.existsSync(ytDlpInfo.binPath)),
    yt_dlp_mode: ytDlpInfo ? (ytDlpInfo.usePython ? `python3_${ytDlpInfo.pythonVer}` : 'standalone_bin') : 'not_ready',
    yt_dlp_cache_entries: cacheFiles,
    yt_clients: DEFAULT_YT_CLIENTS,
    yt_prewait_ms: YT_PREWAIT_MS,
    yt_timeout_ms: YT_FIRST_MP3_TIMEOUT_MS,
    yt_cached_songs: ytFileCache.size,
    warp_ready: warpState.ready,
    warp_endpoint: warpState.endpoint,
    warp_ip: warpState.trace?.ip || null,
    warp_status: warpState.trace?.warp || null,
    warp_last_error: warpState.lastError,
    yt_proxies: parseProxyList().map(maskProxy),
    has_yt_cookies: Boolean(getYtCookieFile()),
    yt_cookie_count: ytCookieCount,
    stream_cache: streamCache.size,
    frame_cache: frameCache.size,
    last_yt_error: lastYtError,
    last_play_error: lastPlayError,
  });
});

app.get('/debug_yt', async (req, res) => {
  const videoId = (req.query.id || 'Llw9Q6akRo4').trim();
  const clients = (req.query.clients || DEFAULT_YT_CLIENTS).trim();
  const cookieParam = req.query.cookie;
  const forceWarp = req.query.mode === 'warp';
  const timeoutSec = Math.max(15, Math.min(90, parseInt(req.query.timeout || '60', 10) || 60));

  const info = await ensureYtDlp();
  if (!info) return res.json({ version: '2.9.1', ok: false, error: lastYtError || 'yt-dlp unavailable' });

  const resolved = await resolveProxyForYt(forceWarp);
  if (resolved.error) {
    return res.json({ version: '2.9.1', ok: false, video_id: videoId, error: resolved.error });
  }

  const cookieFile = cookieParam === '0' ? null : getYtCookieFile();
  const tempId = crypto.randomBytes(6).toString('hex');
  const job = createYtLiveMp3Job(tempId, videoId, resolved.proxy, cookieFile, info, clients, timeoutSec * 1000);
  const first = await job.firstMp3Promise;
  if (!job.done) job.abort('debug_test_done');

  return res.json({
    version: '2.9.1',
    video_id: videoId,
    ok: first.ok,
    proxy: maskProxy(resolved.proxy),
    warp_ip: warpState.trace?.ip || null,
    used_cookie: Boolean(cookieFile),
    clients,
    ms: first.ms,
    mp3_bytes: first.bytes,
    error: first.error,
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

  const [ytMeta, zingSearch] = await Promise.all([
    searchYouTubeMeta(keyword, artist).catch(() => null),
    withTimeout(ZingMp3.search(keyword), 3500, 'zing-search').catch(() => null),
  ]);

  const zingSongs = zingSearch?.data?.songs || [];
  const zingLyricId = zingSongs[0]?.encodeId || null;

  const buildMediaFields = (fallbackArtwork) => {
    if (ytMeta && ytMeta.videoId) {
      return {
        youtube_id: ytMeta.videoId,
        cover_url: ytMeta.frames[0],
        frames: ytMeta.frames,
      };
    }
    if (fallbackArtwork && isAllowedArtworkUrl(fallbackArtwork)) {
      const f = `/frame?url=${encodeURIComponent(fallbackArtwork)}&size=240`;
      return { youtube_id: '', cover_url: f, frames: [f] };
    }
    return { youtube_id: '', cover_url: '', frames: [] };
  };

  let ytReason = '';

  if (ytMeta && ytMeta.videoId) {
    const cachedFile = getCachedYtFile(ytMeta.videoId);
    if (cachedFile) {
      const id = saveStreamEntry({
        mode: 'cached_file',
        filePath: cachedFile.filePath,
        fileSize: cachedFile.fileSize,
        keyword,
        targetArtist: artist,
      });
      return res.json({
        title: ytMeta.title,
        artist: ytMeta.artist,
        audio_url: `/play/${id}.mp3`,
        lyric_url: zingLyricId ? `/lyric?id=${encodeURIComponent(zingLyricId)}` : '',
        duration: ytMeta.duration,
        source: 'youtube_warp_cached',
        ...buildMediaFields(''),
      });
    }

    const info = await ensureYtDlp();
    const resolved = info ? await resolveProxyForYt(false) : { proxy: null, error: 'yt-dlp unavailable' };

    if (info && !resolved.error && ffmpegPath && fs.existsSync(ffmpegPath)) {
      if (activeYtJob && !activeYtJob.done && activeYtJob.videoId !== ytMeta.videoId) {
        console.log(`[YT-JOB] Aborting previous job ${activeYtJob.id} for new song`);
        activeYtJob.abort('superseded_by_new_song');
      }

      const id = crypto.randomBytes(8).toString('hex');
      const cookieFile = getYtCookieFile();
      const job =
        activeYtJob && !activeYtJob.done && activeYtJob.videoId === ytMeta.videoId
          ? activeYtJob
          : createYtLiveMp3Job(id, ytMeta.videoId, resolved.proxy, cookieFile, info, DEFAULT_YT_CLIENTS, YT_FIRST_MP3_TIMEOUT_MS);

      activeYtJob = job;

      const parsedWait = req.query.wait !== undefined ? parseInt(req.query.wait, 10) : YT_PREWAIT_MS;
      const preWait = Number.isFinite(parsedWait) ? Math.max(0, Math.min(45000, parsedWait)) : YT_PREWAIT_MS;

      const early = preWait > 0
        ? await Promise.race([
            job.firstMp3Promise.then((r) => ({ done: true, ...r })),
            new Promise((r) => setTimeout(() => r({ done: false }), preWait)),
          ])
        : { done: false };

      if (!early.done || early.ok) {
        saveStreamEntry({
          mode: 'ytdlp_live',
          job,
          keyword,
          targetArtist: artist,
          videoId: ytMeta.videoId,
          duration: ytMeta.duration,
        }, id);

        return res.json({
          title: ytMeta.title,
          artist: ytMeta.artist,
          audio_url: `/play/${id}.mp3`,
          lyric_url: zingLyricId ? `/lyric?id=${encodeURIComponent(zingLyricId)}` : '',
          duration: ytMeta.duration,
          source: resolved.proxy === WARP_SOCKS_URL ? 'youtube_warp' : 'youtube',
          ready: Boolean(early.done && early.ok),
          ...buildMediaFields(''),
        });
      }

      ytReason = early.error || 'yt-dlp early failure';
    } else {
      ytReason = resolved.error || 'ffmpeg missing';
    }
  }

  try {
    const sc = await searchSoundCloud(keyword, artist, ytMeta?.duration || 0);
    if (sc.track) {
      const id = saveStreamEntry({
        url: sc.track.url,
        mode: sc.track.mode,
        isHls: sc.track.isHls,
        duration: sc.track.duration,
        referer: sc.track.referer,
        keyword,
        targetArtist: artist,
      });
      return res.json({
        title: sc.track.title,
        artist: sc.track.artist,
        audio_url: `/play/${id}.mp3`,
        lyric_url: zingLyricId ? `/lyric?id=${encodeURIComponent(zingLyricId)}` : '',
        duration: sc.track.duration,
        source: `soundcloud_${sc.track.preset}`,
        yt_fallback_reason: ytReason || undefined,
        ...buildMediaFields(sc.track.artwork || ''),
      });
    }
  } catch (err) {
    return res.status(502).json({ error: 'All sources failed', yt_reason: ytReason, sc_reason: err.message });
  }

  return res.status(404).json({ error: 'No playable stream found', yt_reason: ytReason });
});

app.head('/play/:token', (req, res) => {
  const id = req.params.token.replace(/\.mp3$/i, '');
  const entry = streamCache.get(id);
  if (!entry) return res.status(404).end();
  if (entry.streamCompleted) return res.status(410).end();
  res.setHeader('Content-Type', 'audio/mpeg');
  const size = entry.fileSize || (entry.job?.done && entry.job?.ok ? entry.job.fileSize : 0);
  if (size) {
    res.setHeader('Content-Length', String(size));
    res.setHeader('Accept-Ranges', 'bytes');
  } else {
    res.setHeader('Accept-Ranges', 'none');
  }
  res.setHeader('Cache-Control', 'no-cache');
  res.setHeader('Connection', 'close');
  return res.status(200).end();
});

app.get('/play/:token', async (req, res) => {
  const id = req.params.token.replace(/\.mp3$/i, '');
  const entry = streamCache.get(id);
  if (!entry) return res.status(404).type('text/plain; charset=utf-8').send('Stream link expired');

  // Chan ESP32 tu dong reconnect roi phat lap lai tu dau sau khi bai da gui het
  if (entry.streamCompleted) {
    console.log(`[PLAY] ${id} blocked post-EOF reconnect (prevent replay loop)`);
    return res.status(410).type('text/plain; charset=utf-8').send('Stream already completed');
  }

  // 1. Da co san file MP3 tren dia (phat tuc thi co Content-Length + Range)
  if (entry.filePath && fs.existsSync(entry.filePath)) {
    return serveFileWithLength(req, res, entry.filePath, id, () => {
      entry.streamCompleted = true;
    });
  }

  // 2. Luong YouTube live-streaming + keep-alive chong timeout 30s tren ESP32
  if (entry.mode === 'ytdlp_live' && entry.job) {
    const job = entry.job;
    let clientClosed = false;
    let headersFlushed = false;
    let silenceTimer = null;
    let silenceCount = 0;

    const stopSilence = () => {
      if (silenceTimer) {
        clearInterval(silenceTimer);
        silenceTimer = null;
      }
    };

    const ensureHeadersAndKeepAlive = () => {
      if (headersFlushed || clientClosed || res.writableEnded) return;
      headersFlushed = true;
      res.setHeader('Content-Type', 'audio/mpeg');
      res.setHeader('Cache-Control', 'no-cache');
      res.setHeader('Accept-Ranges', 'none');
      res.setHeader('X-Accel-Buffering', 'no');
      res.setHeader('Connection', 'close');
      res.flushHeaders();
      try {
        if (!res.writableEnded) res.write(ID3V2_EMPTY_HEADER);
        if (silentMp3Chunk && !res.writableEnded) {
          res.write(silentMp3Chunk);
          silenceCount++;
        }
      } catch (_) {}
      silenceTimer = setInterval(() => {
        if (clientClosed || res.writableEnded || silenceCount >= 36) {
          stopSilence();
          return;
        }
        if (silentMp3Chunk) {
          try {
            res.write(silentMp3Chunk);
            silenceCount++;
          } catch (_) {
            stopSilence();
          }
        }
      }, 1500);
    };

    const keepAliveTrigger = setTimeout(() => {
      if (!clientClosed && !job.done && job.totalMp3Bytes < 2048) {
        console.log(`[PLAY] ${id} sending early HTTP 200 + silent MP3 keep-alive`);
        ensureHeadersAndKeepAlive();
      }
    }, 2000);

    res.on('close', () => {
      if (!res.writableEnded) {
        clientClosed = true;
        clearTimeout(keepAliveTrigger);
        stopSilence();
      }
    });

    const first = await job.firstMp3Promise;
    clearTimeout(keepAliveTrigger);
    stopSilence();
    if (clientClosed) return;

    if (first.ok) {
      if (!headersFlushed && job.done && job.ok && job.filePath && fs.existsSync(job.filePath)) {
        return serveFileWithLength(req, res, job.filePath, id, () => {
          entry.streamCompleted = true;
        });
      }

      if (!headersFlushed) {
        headersFlushed = true;
        res.setHeader('Content-Type', 'audio/mpeg');
        res.setHeader('Cache-Control', 'no-cache');
        res.setHeader('Accept-Ranges', 'none');
        res.setHeader('X-Accel-Buffering', 'no');
        res.setHeader('Connection', 'close');
        res.flushHeaders();
        try {
          if (!res.writableEnded) res.write(ID3V2_EMPTY_HEADER);
        } catch (_) {}
      }

      console.log(`[PLAY] ${id} streaming YouTube WARP (buffered=${job.totalMp3Bytes} bytes, silenceFrames=${silenceCount})`);

      if (job.chunks && job.chunks.length > 0) {
        const snapshot = Buffer.concat(job.chunks);
        if (!res.writableEnded) res.write(snapshot);
      } else if (job.done && job.ok && job.filePath && fs.existsSync(job.filePath)) {
        const rs = fs.createReadStream(job.filePath);
        res.on('close', () => { if (!rs.destroyed) rs.destroy(); });
        rs.on('error', () => { if (!res.writableEnded) res.end(); });
        rs.on('end', () => { entry.streamCompleted = true; });
        rs.pipe(res);
        return;
      }

      if (job.done) {
        if (job.ok) entry.streamCompleted = true;
        if (!res.writableEnded) res.end();
        return;
      }

      const listener = {
        onChunk(chunk) {
          if (!res.writableEnded) {
            try { res.write(chunk); } catch (_) {}
          }
        },
        onEnd(ok) {
          job.listeners.delete(listener);
          if (ok) entry.streamCompleted = true;
          if (!res.writableEnded) res.end();
        },
      };
      job.listeners.add(listener);
      res.on('close', () => {
        job.listeners.delete(listener);
      });
      return;
    }

    // YouTube that bai trong luc chay nen -> chuyen sang SoundCloud
    console.warn(`[PLAY] ${id} YouTube job failed (${first.error}), falling back to SoundCloud ...`);
    if (entry.keyword) {
      try {
        const sc = await searchSoundCloud(entry.keyword, entry.targetArtist || '', entry.duration || 0);
        if (sc.track && !clientClosed) {
          console.log(`[PLAY] ${id} SoundCloud fallback OK: ${sc.track.title} (${sc.track.duration}s)`);
          return await streamTrackLive(id, sc.track, res, {
            headersAlreadySent: headersFlushed,
            onFinished: () => { entry.streamCompleted = true; },
          });
        }
      } catch (e) {
        console.error(`[PLAY] ${id} SoundCloud fallback error:`, e.message);
      }
    }
    if (!headersFlushed && !res.headersSent) {
      return res.status(502).type('text/plain; charset=utf-8').send(`YouTube stream failed: ${first.error}`);
    }
    if (!res.writableEnded) res.end();
    return;
  }

  // 3. Truong hop SoundCloud pre-encode (cho toi da 14s)
  if (!entry.filePath && entry.prepPromise) {
    await Promise.race([entry.prepPromise, new Promise((r) => setTimeout(r, 14000))]);
  }
  if (entry.filePath && fs.existsSync(entry.filePath)) {
    return serveFileWithLength(req, res, entry.filePath, id, () => {
      entry.streamCompleted = true;
    });
  }
  if (entry.prepAbort) {
    entry.prepAbort();
    entry.prepAbort = null;
  }

  try {
    await streamTrackLive(id, entry, res, {
      onFinished: () => { entry.streamCompleted = true; },
    });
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
  console.log(`Xiaozhi YouTube WARP Proxy v2.9.1 running on port ${PORT} (clients=${DEFAULT_YT_CLIENTS}, prewait=${YT_PREWAIT_MS}ms)`);
  initSilentMp3Chunk();
  getYtCookieFile();
  ensureYtDlp();
  if (parseProxyList().includes('__WARP__')) {
    ensureWarp(false);
  }
});
