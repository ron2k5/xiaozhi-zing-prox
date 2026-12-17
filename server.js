const express = require('express');
const axios = require('axios');
const { ZingMp3 } = require('zingmp3-api-full');

const app = express();
const PORT = process.env.PORT || 5005;

app.get('/', (req, res) => res.status(200).send('Xiaozhi Zing Proxy OK'));
app.get('/health', (req, res) => res.status(200).send('OK'));

app.get('/stream_pcm', async (req, res) => {
  try {
    const song = (req.query.song || '').trim();
    const artist = (req.query.artist || '').trim();
    const keyword = artist ? `${song} ${artist}` : song;
    if (!keyword) {
      return res.status(400).json({ error: 'Missing song query' });
    }

    const search = await ZingMp3.search(keyword);
    const songs = search?.data?.songs || [];
    if (songs.length === 0) {
      return res.status(404).json({ error: 'Song not found' });
    }

    let chosen = null;
    let audioDirectUrl = null;
    for (const item of songs.slice(0, 5)) {
      try {
        const stream = await ZingMp3.getSong(item.encodeId);
        const url128 = stream?.data?.['128'];
        if (stream?.err === 0 && typeof url128 === 'string' && url128.startsWith('http')) {
          chosen = item;
          audioDirectUrl = url128;
          break;
        }
      } catch (_) {}
    }

    if (!chosen || !audioDirectUrl) {
      return res.status(404).json({ error: 'No free 128kbps stream available' });
    }

    res.json({
      title: chosen.title || song,
      artist: chosen.artistsNames || artist || '',
      audio_url: `/proxy/stream?url=${encodeURIComponent(audioDirectUrl)}`,
      lyric_url: `/lyric?id=${encodeURIComponent(chosen.encodeId)}`,
      duration: chosen.duration || 0,
    });
  } catch (err) {
    console.error('search error:', err.message);
    res.status(500).json({ error: err.message });
  }
});

app.get('/proxy/stream', async (req, res) => {
  const targetUrl = req.query.url;
  if (!targetUrl || !/^https?:\/\//i.test(targetUrl)) {
    return res.status(400).send('Invalid url');
  }
  try {
    const upstream = await axios({
      method: 'GET',
      url: targetUrl,
      responseType: 'stream',
      maxRedirects: 5,
      timeout: 15000,
      headers: {
        'User-Agent': 'Mozilla/5.0',
        Referer: 'https://zingmp3.vn/',
      },
    });
    res.setHeader('Content-Type', upstream.headers['content-type'] || 'audio/mpeg');
    if (upstream.headers['content-length']) {
      res.setHeader('Content-Length', upstream.headers['content-length']);
    }
    upstream.data.pipe(res);
    res.on('close', () => {
      if (!res.writableEnded) upstream.data.destroy();
    });
  } catch (err) {
    console.error('stream error:', err.message);
    if (!res.headersSent) res.status(502).send('Stream failed');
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
  console.log(`Zing MP3 proxy running on port ${PORT}`);
});
