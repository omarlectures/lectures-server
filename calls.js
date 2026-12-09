'use strict';
// 4.88: signaling للمكالمات — WebSocket على نفس السيرفر، والتحقق بتوكن الجلسة عبر /api/me
const http = require('http');

let WebSocketServer = null;
try { WebSocketServer = require('ws').WebSocketServer; } catch (e) { console.error('ws مش متاح — signaling المكالمات متوقف'); }

const callSockets = new Map();
const liveCalls = new Map();

function socketsOf(uid) { return callSockets.get(String(uid)) || new Set(); }

function callSend(uid, payload) {
  let n = 0;
  for (const ws of socketsOf(uid)) {
    try { ws.send(JSON.stringify(payload)); n++; } catch (e) { }
  }
  return n;
}

function whoAmI(port, token) {
  return new Promise((resolve) => {
    if (!token) return resolve(null);
    const req = http.request({ host: '127.0.0.1', port: port, path: '/api/me', method: 'GET', headers: { authorization: 'Bearer ' + token } }, (res) => {
      let b = '';
      res.on('data', (d) => { b += d; });
      res.on('end', () => {
        try { const j = JSON.parse(b); resolve(j && j.user ? j.user : null); } catch (e) { resolve(null); }
      });
    });
    req.on('error', () => resolve(null));
    req.setTimeout(4000, () => { try { req.destroy(); } catch (e) { } resolve(null); });
    req.end();
  });
}

function canCall(port, token, toUid) {
  return new Promise((resolve) => {
    if (!token || !toUid) return resolve(false);
    const req = http.request({ host: '127.0.0.1', port: port, path: '/api/can-call/' + encodeURIComponent(toUid), method: 'GET', headers: { authorization: 'Bearer ' + token } }, (res) => {
      let b = '';
      res.on('data', (d) => { b += d; });
      res.on('end', () => {
        try { const j = JSON.parse(b); resolve(!!(j && j.canCall)); } catch (e) { resolve(false); }
      });
    });
    req.on('error', () => resolve(false));
    req.setTimeout(4000, () => { try { req.destroy(); } catch (e) { } resolve(false); });
    req.end();
  });
}
function attach(server, port) {
  if (!WebSocketServer) return;
  const wss = new WebSocketServer({ noServer: true });
  server.on('upgrade', async (req, socket, head) => {
    let url = null;
    try { url = new URL(String(req.url || ''), 'http://localhost'); } catch (e) { url = null; }
    if (!url || url.pathname !== '/ws/call') { try { socket.destroy(); } catch (e) { } return; }
    const token = url.searchParams.get('t') || '';
    const me = await whoAmI(port, token);
    if (!me) { try { socket.write('HTTP/1.1 401 Unauthorized\r\n\r\n'); socket.destroy(); } catch (e) { } return; }
    wss.handleUpgrade(req, socket, head, (ws) => { ws.callUid = String(me.id); ws.callName = String(me.displayName || me.username || ''); ws.callToken = token; wss.emit('connection', ws, req); });
  });
  wss.on('connection', (ws) => {
    const uid = ws.callUid;
    if (!callSockets.has(uid)) callSockets.set(uid, new Set());
    callSockets.get(uid).add(ws);
    ws.isAlive = true;
    ws.on('pong', () => { ws.isAlive = true; });
    try { ws.send(JSON.stringify({ t: 'ready', uid: uid })); } catch (e) { }
    ws.on('message', async (raw) => {
      let m = null;
      try { m = JSON.parse(String(raw)); } catch (e) { return; }
      if (!m || typeof m !== 'object') return;
      const t = String(m.t || '');
      if (t === 'ping') { try { ws.send(JSON.stringify({ t: 'pong', at: Date.now() })); } catch (e) { } return; }
      const callId = String(m.callId || '').slice(0, 80);
      if (!callId) return;
      const to = String(m.to || '');
      if (t === 'invite') {
        if (!(await canCall(port, ws.callToken, to))) { try { ws.send(JSON.stringify({ t: 'error', callId: callId, error: 'not_allowed' })); } catch (e) { } return; }
        if (!to || to === uid) { try { ws.send(JSON.stringify({ t: 'error', callId: callId, error: 'peer_invalid' })); } catch (e) { } return; }
        for (const [id, c] of Array.from(liveCalls.entries())) {
          if (c.state === 'active' && (String(c.from) === to || String(c.to) === to)) {
            try { ws.send(JSON.stringify({ t: 'busy', callId: callId })); } catch (e) { }
            return;
          }
        }
        liveCalls.set(callId, { from: uid, to: to, state: 'ringing', at: Date.now() });
        const delivered = callSend(to, { t: 'invite', callId: callId, from: uid, fromName: ws.callName, audioOnly: true });
        try { ws.send(JSON.stringify({ t: 'invited', callId: callId, delivered: delivered > 0 })); } catch (e) { }
        return;
      }
      const call = liveCalls.get(callId);
      if (!call) { try { ws.send(JSON.stringify({ t: 'error', callId: callId, error: 'no_call' })); } catch (e) { } return; }
      if (uid !== call.from && uid !== call.to) return;
      if (t === 'accept') { call.state = 'active'; call.startedAt = Date.now(); callSend(call.from, { t: 'accept', callId: callId }); return; }
      if (t === 'reject') { liveCalls.delete(callId); callSend(call.from, { t: 'reject', callId: callId, reason: String(m.reason || '') }); return; }
      if (t === 'busy') { liveCalls.delete(callId); callSend(call.from, { t: 'busy', callId: callId }); return; }
      if (t === 'hangup') {
        const dur = call.startedAt ? Math.round((Date.now() - call.startedAt) / 1000) : 0;
        liveCalls.delete(callId);
        callSend(uid === call.from ? call.to : call.from, { t: 'hangup', callId: callId, durationSec: dur });
        return;
      }
      if (t === 'sdp' || t === 'ice') {
        callSend(uid === call.from ? call.to : call.from, { t: t, callId: callId, payload: m.payload || null });
        return;
      }
    });
    ws.on('close', () => {
      const set = callSockets.get(uid);
      if (set) { set.delete(ws); if (!set.size) callSockets.delete(uid); }
    });
    ws.on('error', () => { });
  });
  const timer = setInterval(() => {
    for (const set of callSockets.values()) {
      for (const ws of set) {
        if (ws.isAlive === false) { try { ws.terminate(); } catch (e) { } continue; }
        ws.isAlive = false;
        try { ws.ping(); } catch (e) { }
      }
    }
    const now = Date.now();
    for (const [id, c] of Array.from(liveCalls.entries())) {
      if (c.state === 'ringing' && now - c.at > 120000) {
        liveCalls.delete(id);
        callSend(c.from, { t: 'hangup', callId: id, reason: 'timeout' });
        callSend(c.to, { t: 'hangup', callId: id, reason: 'timeout' });
      }
    }
  }, 30000);
  if (timer.unref) timer.unref();
  console.log('  signaling شغال على /ws/call');
}

module.exports = { attach: attach, whoAmI: whoAmI };
