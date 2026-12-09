'use strict';
// 4.89: نقطة تشغيل السيرفر + طبقة المكالمات (من غير أي تعديل على server.js)
const http = require('http');
const crypto = require('crypto');
const calls = require('./calls');

const origCreateServer = http.createServer.bind(http);
let captured = null;

const DEFAULT_TURN = 'turn:staticauth.openrelay.metered.ca:80,turn:staticauth.openrelay.metered.ca:443,turns:staticauth.openrelay.metered.ca:443';

function turnIce(uid) {
  const ice = [{ urls: process.env.STUN_URL || 'stun:stun.l.google.com:19302' }];
  const turnUrls = String(process.env.TURN_URL || DEFAULT_TURN)
    .split(',')
    .map((s) => s.trim())
    .filter(Boolean);
  const turnSecret = String(process.env.TURN_SECRET || '');
  const turnUser = String(process.env.TURN_USER || 'openrelayproject');
  const turnPass = String(process.env.TURN_PASS || 'openrelayprojectsecret');
  let ttl = 3600;
  if (turnUrls.length && turnSecret) {
    ttl = Math.max(60, Math.min(Number(process.env.TURN_TTL_SECONDS) || 3600, 43200));
    const exp = Math.floor(Date.now() / 1000) + ttl;
    const username = exp + ':' + uid;
    const credential = crypto.createHmac('sha1', turnSecret).update(username).digest('base64');
    ice.push({ urls: turnUrls, username: username, credential: credential });
  } else if (turnUrls.length && turnUser && turnPass) {
    ice.push({ urls: turnUrls, username: turnUser, credential: turnPass });
  }
  return { iceServers: ice, ttl: ttl, turn: turnUrls.length > 0, ver: '4.89' };
}

http.createServer = function (handler) {
  const wrapped = async (req, res) => {
    let url = null;
    try { url = new URL(String(req.url || ''), 'http://localhost'); } catch (e) { url = null; }
    if (url && url.pathname === '/api/turn-credentials' && req.method === 'GET') {
      const port = Number(process.env.PORT) || 8080;
      const h = req.headers['authorization'];
      const token = (h && h.startsWith('Bearer ')) ? h.slice(7).trim() : (url.searchParams.get('t') || '');
      const me = await calls.whoAmI(port, token);
      res.setHeader('content-type', 'application/json; charset=utf-8');
      if (!me) { res.statusCode = 401; res.end(JSON.stringify({ error: 'unauthorized' })); return; }
      const body = Object.assign({ ok: true }, turnIce(String(me.id)));
      res.statusCode = 200;
      res.end(JSON.stringify(body));
      return;
    }
    return handler(req, res);
  };
  const s = origCreateServer(wrapped);
  captured = s;
  return s;
};

require('./server.js');

try {
  if (captured) calls.attach(captured, Number(process.env.PORT) || 8080);
  else console.error('مش قادر نمسك السيرفر — signaling متوقف');
} catch (e) {
  console.error('signaling error:', e && e.message);
}
