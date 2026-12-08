'use strict';
/*
  محاضرات - سيرفر الدردشة (المرحلة الأولى)
  Node.js فقط، بدون أي مكتبات خارجية، وبدون أي تكلفة.
  التشغيل:  node server.js
*/
const http = require('http');
const fs = require('fs');
const path = require('path');
const os = require('os');
const crypto = require('crypto');

const ROOT = __dirname;
const DATA = path.join(ROOT, 'data');
const UPLOADS = path.join(DATA, 'uploads');
const MSG_DIR = path.join(DATA, 'messages');
const PORT = Number(process.env.PORT || 8080);
const MAX_UPLOAD = 100 * 1024 * 1024;

// ---------- التخزين الدائم على Supabase ----------
// لو المتغيرات مش موجودة، السيرفر بيرجع للملفات المحلية (للتجربة على اللابتوب).
const SB_URL = (process.env.SUPABASE_URL || '').replace(/\/$/, '');
const SB_KEY = process.env.SUPABASE_SECRET || '';
const SB_BUCKET = process.env.SUPABASE_BUCKET || 'topy';
const SB_ON = !!(SB_URL && SB_KEY);
const cache = new Map();
const pending = new Map();
let saveTimer = null;

const DEFAULT_SETTINGS = {
  appName: 'TOPY One',
  primaryColor: '#7B3DFF',
  accentColor: '#35C2FF',
  banner: '',
  bannerOn: false,
  privacyAr: '',
  privacyEn: '',
  adminHash: ''
};

function sbHeaders(extra) {
  return Object.assign({ apikey: SB_KEY, Authorization: 'Bearer ' + SB_KEY }, extra || {});
}
async function sbLoadAll() {
  const r = await fetch(SB_URL + '/rest/v1/kv?select=key,value', { headers: sbHeaders() });
  if (!r.ok) throw new Error('sb_load_' + r.status);
  const rows = await r.json();
  for (const row of rows) cache.set(row.key, row.value);
  const rs = await fetch(SB_URL + '/rest/v1/settings?select=data&id=eq.1', { headers: sbHeaders() });
  if (rs.ok) {
    const rows2 = await rs.json();
    if (rows2 && rows2[0] && rows2[0].data) cache.set('settings', rows2[0].data);
  }
  console.log('  اتقرأ من Supabase: ' + rows.length + ' صف');
}
function scheduleSave(key, value) {
  pending.set(key, value);
  if (saveTimer) return;
  saveTimer = setTimeout(() => { saveTimer = null; flushSaves(); }, 400);
}
async function flushSaves() {
  const batch = Array.from(pending.entries());
  pending.clear();
  for (const pair of batch) {
    const key = pair[0];
    const value = pair[1];
    try {
      const r = await fetch(SB_URL + '/rest/v1/kv', {
        method: 'POST',
        headers: sbHeaders({ 'Content-Type': 'application/json', Prefer: 'resolution=merge-duplicates,return=minimal' }),
        body: JSON.stringify([{ key: key, value: value, updated_at: new Date().toISOString() }])
      });
      if (!r.ok) console.error('فشل الحفظ في Supabase:', key, r.status, await r.text());
    } catch (e) {
      console.error('فشل الحفظ في Supabase:', key, e && e.message);
    }
  }
}
async function saveSettings(next) {
  settings = Object.assign({}, DEFAULT_SETTINGS, next);
  cache.set('settings', settings);
  if (!SB_ON) return;
  try {
    const r = await fetch(SB_URL + '/rest/v1/settings?id=eq.1', {
      method: 'PATCH',
      headers: sbHeaders({ 'Content-Type': 'application/json', Prefer: 'return=minimal' }),
      body: JSON.stringify({ data: settings, updated_at: new Date().toISOString() })
    });
    if (!r.ok) console.error('فشل حفظ الإعدادات:', r.status, await r.text());
  } catch (e) {
    console.error('فشل حفظ الإعدادات:', e && e.message);
  }
}

for (const d of [DATA, UPLOADS, MSG_DIR]) fs.mkdirSync(d, { recursive: true });

function readJson(file, fallback) {
  const key = path.basename(file, '.json');
  if (SB_ON) return cache.has(key) ? cache.get(key) : fallback;
  try { return JSON.parse(fs.readFileSync(file, 'utf8')); } catch (e) { return fallback; }
}
function writeJson(file, value) {
  const key = path.basename(file, '.json');
  if (SB_ON) { cache.set(key, value); scheduleSave(key, value); return; }
  const tmp = file + '.tmp';
  fs.writeFileSync(tmp, JSON.stringify(value, null, 2));
  fs.renameSync(tmp, file);
}

let users = [];
let rooms = [];
let sessions = {};
let reads = {};
let fileMeta = {};
let statuses = [];
let settings = Object.assign({}, DEFAULT_SETTINGS);

function loadState() {
  users = readJson(path.join(DATA, 'users.json'), []);
  rooms = readJson(path.join(DATA, 'rooms.json'), []);
  sessions = readJson(path.join(DATA, 'sessions.json'), {});
  reads = readJson(path.join(DATA, 'reads.json'), {});
  fileMeta = readJson(path.join(DATA, 'files.json'), {});
  statuses = readJson(path.join(DATA, 'statuses.json'), []);
  settings = Object.assign({}, DEFAULT_SETTINGS, cache.get('settings') || {});
  loadRoomIndex();
  migrateRooms();
}

const roomIndex = {};
const roomLast = {};

function loadRoomIndex() {
  if (SB_ON) {
    for (const pair of cache.entries()) {
      const key = pair[0];
      if (key.indexOf('msgs:') !== 0) continue;
      const roomId = key.slice(5);
      const list = Array.isArray(pair[1]) ? pair[1] : [];
      roomIndex[roomId] = list.map((m) => ({ id: m.id, uid: m.uid }));
      roomLast[roomId] = list.length ? list[list.length - 1] : null;
    }
    return;
  }
  for (const room of rooms) {
    const f = path.join(MSG_DIR, room.id + '.jsonl');
    const idx = [];
    let text = '';
    try { text = fs.readFileSync(f, 'utf8'); } catch (e) { text = ''; }
    for (const line of text.split('\n')) {
      if (!line.trim()) continue;
      try {
        const m = JSON.parse(line);
        idx.push({ id: m.id, uid: m.uid });
        roomLast[room.id] = m;
      } catch (e) { }
    }
    roomIndex[room.id] = idx;
  }
}
// ترقية الغرف القديمة: عضويات، أدمن، كود مشاركة
function migrateRooms() {
  let changed = false;
  for (const room of rooms) {
    if (!room.members || !room.members.length) {
      room.members = room.kind === 'dm' ? (room.members || []) : [room.createdBy];
      changed = true;
    }
    if (!room.admins || !room.admins.length) { room.admins = [room.createdBy]; changed = true; }
    if (room.kind !== 'dm' && !room.code) { room.code = newCode(); changed = true; }
  }
  if (changed) saveRooms();
}

function saveUsers() { writeJson(path.join(DATA, 'users.json'), users); }
function saveRooms() { writeJson(path.join(DATA, 'rooms.json'), rooms); }
function saveSessions() { writeJson(path.join(DATA, 'sessions.json'), sessions); }
function saveReads() { writeJson(path.join(DATA, 'reads.json'), reads); }
function saveFiles() { writeJson(path.join(DATA, 'files.json'), fileMeta); }
function saveStatuses() { writeJson(path.join(DATA, 'statuses.json'), statuses); }
function activeStatuses() {
  const now = Date.now();
  const alive = statuses.filter((st) => new Date(st.expiresAt).getTime() > now);
  if (alive.length !== statuses.length) { statuses = alive; saveStatuses(); }
  return alive;
}

function hashPassword(password, salt) {
  return crypto.scryptSync(password, salt, 64).toString('hex');
}
function newToken() { return crypto.randomBytes(24).toString('hex'); }
function newId() { return crypto.randomUUID(); }

const COLORS = ['#7C5CFF', '#2BB7F5', '#F5725C', '#3ED598', '#F5B23E', '#E85CC0', '#5C8CF5', '#39C2C9'];
function pickColor(seed) {
  let h = 0;
  for (const ch of seed) h = (h * 31 + ch.charCodeAt(0)) % 997;
  return COLORS[h % COLORS.length];
}

function publicUser(u) {
  return {
    id: u.id, username: u.username, displayName: u.displayName, color: u.color,
    avatar: u.avatar || null, phone: u.phone || null,
    birthYear: (typeof u.birthYear === 'number' ? u.birthYear : null),
    gender: u.gender || null, bio: u.bio || null,
    createdAt: u.createdAt
  };
}

function canAccessRoom(room, me) {
  if (!room) return false;
  if (room.kind === 'dm') return (room.members || []).includes(me.id);
  return true;
}
function isRoomAdmin(room, me) {
  if (!room) return false;
  if (room.createdBy === me.id) return true;
  return (room.admins || []).includes(me.id);
}
function isMember(room, me) {
  if (!room) return false;
  return (room.members || []).includes(me.id) || room.createdBy === me.id;
}
function messagePayload(m, me) {
  const u = userById(m.uid);
  return Object.assign({}, m, {
    senderName: u ? u.displayName : '؟',
    senderColor: u ? u.color : '#888',
    senderAvatar: u ? (u.avatar || null) : null,
    mine: m.uid === me.id,
    deleted: !!m.deleted,
    edited: !!m.editedAt
  });
}
function rewriteMessages(roomId, list) {
  if (SB_ON) {
    const key = 'msgs:' + roomId;
    cache.set(key, list);
    scheduleSave(key, list);
  } else {
    const f = path.join(MSG_DIR, roomId + '.jsonl');
    const tmp = f + '.tmp';
    fs.writeFileSync(tmp, list.map((m) => JSON.stringify(m)).join('\n') + (list.length ? '\n' : ''));
    fs.renameSync(tmp, f);
  }
  roomIndex[roomId] = list.map((m) => ({ id: m.id, uid: m.uid }));
  roomLast[roomId] = list.length ? list[list.length - 1] : null;
}
function newCode() {
  const alphabet = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  let out = '';
  const bytes = crypto.randomBytes(8);
  for (let i = 0; i < 8; i++) out += alphabet[bytes[i] % alphabet.length];
  return out;
}
function joinPage(room) {
  const name = String(room.name || '').replace(/[<>&]/g, '');
  return '<!doctype html><html lang="ar" dir="rtl"><meta charset="utf-8">'
    + '<meta name="viewport" content="width=device-width,initial-scale=1">'
    + '<title>انضم إلى ' + name + '</title>'
    + '<style>body{font-family:system-ui,Segoe UI,Tahoma,sans-serif;background:#0e1020;color:#eef;padding:24px;line-height:2;text-align:center}'
    + 'code{background:#1d2140;padding:6px 14px;border-radius:10px;display:inline-block;direction:ltr;font-size:20px;letter-spacing:2px}'
    + '.h{font-size:22px;font-weight:700}</style>'
    + '<p class="h">غرفة ' + name + '</p>'
    + '<p>افتح تطبيق محاضرات، اضغط زر + ثم «الانضمام بكود»، واكتب الكود:</p>'
    + '<p><code>' + room.code + '</code></p>'
    + '<p>أو من قائمة الغرف اختر الغرفة واضغط «انضمام».</p></html>';
}

function send(res, status, body, headers) {
  const h = Object.assign({
    'Access-Control-Allow-Origin': '*',
    'Access-Control-Allow-Headers': 'Content-Type, Authorization, X-File-Name, X-Duration-Ms',
    'Access-Control-Allow-Methods': 'GET, POST, PATCH, DELETE, OPTIONS'
  }, headers || {});
  if (typeof body === 'object' && body !== null) {
    const s = JSON.stringify(body);
    h['Content-Type'] = 'application/json; charset=utf-8';
    res.writeHead(status, h);
    res.end(s);
  } else {
    h['Content-Type'] = h['Content-Type'] || 'text/plain; charset=utf-8';
    res.writeHead(status, h);
    res.end(body == null ? '' : String(body));
  }
}
function fail(res, status, message) { send(res, status, { error: message }); }

function readBody(req, limit) {
  return new Promise((resolve, reject) => {
    const chunks = [];
    let size = 0;
    req.on('data', (c) => {
      size += c.length;
      if (size > limit) { reject(new Error('too_large')); req.destroy(); return; }
      chunks.push(c);
    });
    req.on('end', () => resolve(Buffer.concat(chunks)));
    req.on('error', reject);
  });
}
async function readJsonBody(req) {
  const buf = await readBody(req, 2 * 1024 * 1024);
  if (!buf.length) return {};
  try { return JSON.parse(buf.toString('utf8')); } catch (e) { return null; }
}

function authUser(req, url) {
  let token = null;
  const h = req.headers['authorization'];
  if (h && h.startsWith('Bearer ')) token = h.slice(7).trim();
  if (!token && url && url.searchParams.get('t')) token = url.searchParams.get('t');
  if (!token) return null;
  const uid = sessions[token];
  if (!uid) return null;
  return users.find((u) => u.id === uid) || null;
}

function roomById(id) { return rooms.find((r) => r.id === id) || null; }
function userById(id) { return users.find((u) => u.id === id) || null; }

function appendMessage(roomId, msg) {
  if (SB_ON) {
    const key = 'msgs:' + roomId;
    const list = (cache.get(key) || []).concat([msg]);
    cache.set(key, list);
    scheduleSave(key, list);
  } else {
    fs.appendFileSync(path.join(MSG_DIR, roomId + '.jsonl'), JSON.stringify(msg) + '\n');
  }
  if (!roomIndex[roomId]) roomIndex[roomId] = [];
  roomIndex[roomId].push({ id: msg.id, uid: msg.uid });
  roomLast[roomId] = msg;
}

function messagesOf(roomId, after, limit) {
  if (SB_ON) {
    const list = cache.get('msgs:' + roomId) || [];
    if (after > 0) return list.filter((m) => m.id > after).slice(0, limit);
    return list.slice(-limit);
  }
  const f = path.join(MSG_DIR, roomId + '.jsonl');
  let text = '';
  try { text = fs.readFileSync(f, 'utf8'); } catch (e) { return []; }
  const out = [];
  for (const line of text.split('\n')) {
    if (!line.trim()) continue;
    let m;
    try { m = JSON.parse(line); } catch (e) { continue; }
    if (after > 0 && m.id <= after) continue;
    out.push(m);
  }
  if (after > 0) return out.slice(0, limit);
  return out.slice(-limit);
}

function roomPayload(room, me) {
  const idx = roomIndex[room.id] || [];
  const lastRead = (reads[me.id] && reads[me.id][room.id]) || 0;
  let unread = 0;
  for (const m of idx) { if (m.id > lastRead && m.uid !== me.id) unread++; }
  const last = roomLast[room.id] || null;
  let title = room.name;
  let subtitle = room.description || '';
  if (room.kind === 'dm') {
    const other = (room.members || []).map(userById).find((u) => u && u.id !== me.id);
    title = other ? other.displayName : 'محادثة';
    subtitle = other ? '@' + other.username : '';
  }
  return {
    id: room.id,
    kind: room.kind || 'room',
    name: room.name,
    title,
    description: room.description || '',
    subtitle,
    emoji: room.emoji || (room.kind === 'dm' ? '💬' : '📚'),
    cover: room.cover || null,
    code: room.kind === 'dm' ? null : (room.code || null),
    members: (room.members || []).length,
    joined: isMember(room, me),
    admin: isRoomAdmin(room, me),
    onlyAdmins: !!room.onlyAdmins,
    createdBy: room.createdBy,
    createdAt: room.createdAt,
    lastId: idx.length ? idx[idx.length - 1].id : 0,
    unread,
    lastMessage: last ? {
      id: last.id,
      type: last.type,
      text: last.text || '',
      fileName: last.file ? last.file.name : null,
      senderName: (userById(last.uid) || {}).displayName || '',
      createdAt: last.createdAt
    } : null
  };
}

function parseUrl(req) {
  return new URL(req.url, 'http://' + (req.headers.host || 'localhost'));
}

function publicSettings() {
  return {
    appName: settings.appName || DEFAULT_SETTINGS.appName,
    primaryColor: settings.primaryColor || DEFAULT_SETTINGS.primaryColor,
    accentColor: settings.accentColor || DEFAULT_SETTINGS.accentColor,
    banner: settings.banner || '',
    bannerOn: !!settings.bannerOn,
    privacyAr: settings.privacyAr || '',
    privacyEn: settings.privacyEn || ''
  };
}

async function serveFile(req, res, id) {
  const meta = fileMeta[id];
  if (!meta) return fail(res, 404, 'file_not_found');
  if (SB_ON) {
    try {
      const r = await fetch(SB_URL + '/storage/v1/object/' + SB_BUCKET + '/' + meta.stored, { headers: sbHeaders() });
      if (!r.ok) return fail(res, 404, 'file_missing');
      const buf = Buffer.from(await r.arrayBuffer());
      res.writeHead(200, {
        'Content-Type': meta.mime || 'application/octet-stream',
        'Content-Disposition': 'inline; filename="' + encodeURIComponent(meta.name) + '"',
        'Cache-Control': 'private, max-age=86400',
        'Content-Length': buf.length
      });
      return res.end(buf);
    } catch (e) {
      return fail(res, 500, 'file_error');
    }
  }
  const p = path.join(UPLOADS, meta.stored);
  let stat;
  try { stat = fs.statSync(p); } catch (e) { return fail(res, 404, 'file_missing'); }
  const headers = {
    'Content-Type': meta.mime || 'application/octet-stream',
    'Content-Disposition': 'inline; filename="' + encodeURIComponent(meta.name) + '"',
    'Cache-Control': 'private, max-age=86400',
    'Accept-Ranges': 'bytes'
  };
  const range = req.headers.range;
  if (range) {
    const m = /bytes=(\d*)-(\d*)/.exec(range);
    if (m) {
      let start = m[1] ? parseInt(m[1], 10) : 0;
      let end = m[2] ? parseInt(m[2], 10) : stat.size - 1;
      if (isNaN(start) || start < 0) start = 0;
      if (isNaN(end) || end >= stat.size) end = stat.size - 1;
      if (start > end) { res.writeHead(416, { 'Content-Range': 'bytes */' + stat.size }); return res.end(); }
      headers['Content-Range'] = 'bytes ' + start + '-' + end + '/' + stat.size;
      headers['Content-Length'] = end - start + 1;
      res.writeHead(206, headers);
      return fs.createReadStream(p, { start, end }).pipe(res);
    }
  }
  headers['Content-Length'] = stat.size;
  res.writeHead(200, headers);
  fs.createReadStream(p).pipe(res);
}

function lanAddresses() {
  const out = [];
  const ifaces = os.networkInterfaces();
  for (const name of Object.keys(ifaces)) {
    for (const i of ifaces[name] || []) {
      if (i.family === 'IPv4' && !i.internal) out.push(i.address);
    }
  }
  return out;
}

function statusPage() {
  const addrs = lanAddresses();
  const urls = (addrs.length ? addrs : ['127.0.0.1']).map((a) => 'http://' + a + ':' + PORT);
  return '<!doctype html><html lang="ar" dir="rtl"><meta charset="utf-8">'
    + '<meta name="viewport" content="width=device-width,initial-scale=1">'
    + '<title>سيرفر محاضرات</title>'
    + '<style>body{font-family:system-ui,Segoe UI,Tahoma,sans-serif;background:#0e1020;color:#eef;padding:24px;line-height:1.9}'
    + 'code{background:#1d2140;padding:3px 8px;border-radius:8px;display:inline-block;direction:ltr}'
    + 'h1{font-size:22px}.ok{color:#3ED598}</style>'
    + '<h1>سيرفر محاضرات شغال <span class="ok">OK</span></h1>'
    + '<p>العنوان اللي تكتبه في التطبيق:</p>'
    + urls.map((u) => '<p><code>' + u + '</code></p>').join('')
    + '<p>المستخدمين: ' + users.length + ' | الغرف: ' + rooms.length + '</p>'
    + '<p>سيب الجهاز والشاشة شغالين على نفس شبكة الواي فاي مع التليفونات.</p></html>';
}

const server = http.createServer(async (req, res) => {
  const url = parseUrl(req);
  const p = url.pathname;

  if (req.method === 'OPTIONS') return send(res, 204, '');

  try {
    if (p === '/' && req.method === 'GET') {
      return send(res, 200, statusPage(), { 'Content-Type': 'text/html; charset=utf-8' });
    }
    if (p === '/api/health') {
      return send(res, 200, { ok: true, users: users.length, rooms: rooms.length, time: new Date().toISOString() });
    }
    if (p === '/api/settings' && req.method === 'GET') {
      return send(res, 200, { settings: publicSettings() });
    }
    if (p === '/api/register' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const username = String(body.username || '').trim().toLowerCase();
      const displayName = String(body.displayName || '').trim() || username;
      const password = String(body.password || '');
      if (!/^[a-z0-9_.]{3,24}$/.test(username)) return fail(res, 400, 'username_invalid');
      if (password.length < 6) return fail(res, 400, 'password_short');
      if (users.some((u) => u.username === username)) return fail(res, 409, 'username_taken');
      const salt = crypto.randomBytes(16).toString('hex');
      const user = {
        id: newId(), username, displayName: displayName.slice(0, 40),
        salt, hash: hashPassword(password, salt),
        color: pickColor(username), createdAt: new Date().toISOString()
      };
      users.push(user);
      saveUsers();
      const token = newToken();
      sessions[token] = user.id;
      saveSessions();
      return send(res, 200, { token, user: publicUser(user) });
    }
    if (p === '/api/login' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const username = String(body.username || '').trim().toLowerCase();
      const password = String(body.password || '');
      const user = users.find((u) => u.username === username);
      if (!user) return fail(res, 401, 'bad_credentials');
      if (hashPassword(password, user.salt) !== user.hash) return fail(res, 401, 'bad_credentials');
      const token = newToken();
      sessions[token] = user.id;
      saveSessions();
      return send(res, 200, { token, user: publicUser(user) });
    }

    const mJoinPage = /^\/j\/([A-Za-z0-9]{4,16})$/.exec(p);
    if (mJoinPage && req.method === 'GET') {
      const jr = rooms.find((r) => (r.code || '').toUpperCase() === mJoinPage[1].toUpperCase());
      if (!jr) return send(res, 404, '<!doctype html><html lang="ar" dir="rtl"><meta charset="utf-8"><p>الكود غير صحيح</p></html>', { 'Content-Type': 'text/html; charset=utf-8' });
      return send(res, 200, joinPage(jr), { 'Content-Type': 'text/html; charset=utf-8' });
    }

    const me = authUser(req, url);
    if (!me) return fail(res, 401, 'unauthorized');

    if (p === '/api/me' && req.method === 'GET') return send(res, 200, { user: publicUser(me) });

    if (p === '/api/me/profile' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      if (typeof body.displayName === 'string') {
        const d = body.displayName.trim().slice(0, 40);
        if (!d) return fail(res, 400, 'name_invalid');
        me.displayName = d;
      }
      if (typeof body.phone === 'string') me.phone = body.phone.trim().slice(0, 20) || null;
      if (body.birthYear === null) me.birthYear = null;
      else if (typeof body.birthYear === 'number') {
        const y = Math.trunc(body.birthYear);
        if (y < 1900 || y > 2025) return fail(res, 400, 'birth_year_invalid');
        me.birthYear = y;
      }
      if (typeof body.gender === 'string') me.gender = ['male', 'female', 'other'].includes(body.gender) ? body.gender : null;
      if (typeof body.bio === 'string') me.bio = body.bio.trim().slice(0, 200) || null;
      if (typeof body.avatar === 'string') {
        if (!body.avatar) me.avatar = null;
        else {
          if (!fileMeta[body.avatar]) return fail(res, 400, 'file_not_found');
          me.avatar = body.avatar;
        }
      }
      saveUsers();
      return send(res, 200, { user: publicUser(me) });
    }

    if (p === '/api/statuses' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const type = ['text', 'image', 'video'].includes(body.type) ? body.type : 'text';
      const text = String(body.text || '').slice(0, 300).trim();
      let file = null;
      if (body.fileId) {
        const fm = fileMeta[body.fileId];
        if (!fm) return fail(res, 400, 'file_not_found');
        file = { id: body.fileId, name: fm.name, mime: fm.mime, size: fm.size };
      }
      if (type === 'text' && !text) return fail(res, 400, 'empty_status');
      if (type !== 'text' && !file) return fail(res, 400, 'file_required');
      const now = Date.now();
      const st = {
        id: newId(), uid: me.id, type, text, file,
        createdAt: new Date(now).toISOString(),
        expiresAt: new Date(now + 24 * 3600 * 1000).toISOString()
      };
      statuses.push(st);
      saveStatuses();
      return send(res, 200, { status: st });
    }

    if (p === '/api/statuses' && req.method === 'GET') {
      const alive = activeStatuses();
      const byUser = new Map();
      for (const st of alive) {
        if (!byUser.has(st.uid)) byUser.set(st.uid, []);
        byUser.get(st.uid).push(st);
      }
      const groups = [];
      for (const [uid, items] of byUser) {
        const u = userById(uid);
        if (!u) continue;
        items.sort((a, b) => new Date(a.createdAt) - new Date(b.createdAt));
        groups.push({ user: publicUser(u), items, seen: !!(reads['status_' + uid] && reads['status_' + uid][me.id]) });
      }
      groups.sort((a, b) => (a.user.id === me.id ? -1 : b.user.id === me.id ? 1 : 0));
      return send(res, 200, { groups });
    }

    const mStatusOne = /^\/api\/statuses\/([^/]+)(\/(delete|seen))?$/.exec(p);
    if (mStatusOne) {
      const st = statuses.find((x) => x.id === mStatusOne[1]);
      if (!st) return fail(res, 404, 'status_not_found');
      const act = mStatusOne[3] || '';
      if (act === 'delete' && req.method === 'POST') {
        if (st.uid !== me.id) return fail(res, 403, 'not_yours');
        statuses = statuses.filter((x) => x.id !== st.id);
        saveStatuses();
        return send(res, 200, { ok: true });
      }
      if (act === 'seen' && req.method === 'POST') {
        if (!reads['status_' + st.uid]) reads['status_' + st.uid] = {};
        reads['status_' + st.uid][me.id] = Date.now();
        saveReads();
        return send(res, 200, { ok: true });
      }
      return fail(res, 405, 'method_not_allowed');
    }

    if (p === '/api/rooms/join' && req.method === 'POST') {
      const body = await readJsonBody(req);
      const code = String((body && body.code) || '').trim().toUpperCase();
      if (!code) return fail(res, 400, 'code_required');
      const room = rooms.find((r) => r.kind !== 'dm' && (r.code || '').toUpperCase() === code);
      if (!room) return fail(res, 404, 'code_not_found');
      room.members = room.members || [];
      if (!room.members.includes(me.id)) { room.members.push(me.id); saveRooms(); }
      return send(res, 200, { room: roomPayload(room, me) });
    }

    const mRoomOne = /^\/api\/rooms\/([^/]+)$/.exec(p);
    if (mRoomOne && req.method === 'PATCH') {
      const room = roomById(mRoomOne[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (room.kind === 'dm') return fail(res, 400, 'dm_room');
      if (!isRoomAdmin(room, me)) return fail(res, 403, 'admins_only');
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      if (typeof body.name === 'string') {
        const n = body.name.trim();
        if (n.length < 2 || n.length > 60) return fail(res, 400, 'name_invalid');
        room.name = n;
      }
      if (typeof body.description === 'string') room.description = body.description.trim().slice(0, 160);
      if (typeof body.onlyAdmins === 'boolean') room.onlyAdmins = body.onlyAdmins;
      if (typeof body.cover === 'string') {
        if (!body.cover) room.cover = null;
        else {
          if (!fileMeta[body.cover]) return fail(res, 400, 'file_not_found');
          room.cover = body.cover;
        }
      }
      saveRooms();
      return send(res, 200, { room: roomPayload(room, me) });
    }

    const mRoomAct = /^\/api\/rooms\/([^/]+)\/(join|leave|members)$/.exec(p);
    if (mRoomAct) {
      const room = roomById(mRoomAct[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      const act = mRoomAct[2];
      if (act === 'members' && req.method === 'GET') {
        const list = (room.members || []).map(userById).filter(Boolean).map((u) =>
          Object.assign(publicUser(u), { admin: isRoomAdmin(room, u) })
        );
        return send(res, 200, { members: list });
      }
      if (act === 'join' && req.method === 'POST') {
        if (room.kind === 'dm') return fail(res, 400, 'dm_room');
        room.members = room.members || [];
        if (!room.members.includes(me.id)) { room.members.push(me.id); saveRooms(); }
        return send(res, 200, { room: roomPayload(room, me) });
      }
      if (act === 'leave' && req.method === 'POST') {
        if (room.kind === 'dm') return fail(res, 400, 'dm_room');
        if (room.createdBy === me.id) return fail(res, 400, 'creator_cannot_leave');
        room.members = (room.members || []).filter((id) => id !== me.id);
        room.admins = (room.admins || []).filter((id) => id !== me.id);
        saveRooms();
        return send(res, 200, { ok: true });
      }
      return fail(res, 405, 'method_not_allowed');
    }

    const mAdmins = /^\/api\/rooms\/([^/]+)\/admins$/.exec(p);
    if (mAdmins && req.method === 'POST') {
      const room = roomById(mAdmins[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (room.createdBy !== me.id) return fail(res, 403, 'owner_only');
      const body = await readJsonBody(req);
      const uid = String((body && body.userId) || '');
      const target = userById(uid);
      if (!target) return fail(res, 404, 'user_not_found');
      room.admins = room.admins || [];
      if (body && body.add === false) room.admins = room.admins.filter((x) => x !== uid);
      else if (!room.admins.includes(uid)) room.admins.push(uid);
      saveRooms();
      return send(res, 200, { room: roomPayload(room, me) });
    }

    if (p === '/api/users' && req.method === 'GET') {
      const q = (url.searchParams.get('q') || '').trim().toLowerCase();
      const list = users
        .filter((u) => u.id !== me.id)
        .filter((u) => !q || u.username.includes(q) || u.displayName.toLowerCase().includes(q))
        .map(publicUser);
      return send(res, 200, { users: list });
    }

    if (p === '/api/rooms' && req.method === 'GET') {
      const list = rooms
        .filter((r) => (r.kind === 'dm' ? isMember(r, me) : true))
        .map((r) => roomPayload(r, me));
      list.sort((a, b) => (b.lastMessage ? b.lastMessage.id : 0) - (a.lastMessage ? a.lastMessage.id : 0));
      return send(res, 200, { rooms: list });
    }

    if (p === '/api/rooms' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const name = String(body.name || '').trim();
      if (name.length < 2 || name.length > 60) return fail(res, 400, 'name_invalid');
      const room = {
        id: newId(), kind: 'room', name,
        description: String(body.description || '').trim().slice(0, 160),
        emoji: String(body.emoji || '📚').slice(0, 8),
        members: [me.id], admins: [me.id], code: newCode(), onlyAdmins: false,
        createdBy: me.id, createdAt: new Date().toISOString()
      };
      if (body.cover) {
        const coverMeta = fileMeta[body.cover];
        if (!coverMeta) return fail(res, 400, 'file_not_found');
        room.cover = body.cover;
      }
      rooms.push(room);
      saveRooms();
      roomIndex[room.id] = [];
      return send(res, 200, { room: roomPayload(room, me) });
    }

    const mMsg = /^\/api\/rooms\/([^/]+)\/messages$/.exec(p);
    if (mMsg) {
      const room = roomById(mMsg[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (req.method === 'GET') {
        const after = parseInt(url.searchParams.get('after') || '0', 10) || 0;
        const limit = Math.min(parseInt(url.searchParams.get('limit') || '60', 10) || 60, 200);
        const list = messagesOf(room.id, after, limit).map((m) => messagePayload(m, me));
        const idx = roomIndex[room.id] || [];
        return send(res, 200, { messages: list, lastId: idx.length ? idx[idx.length - 1].id : 0 });
      }
      if (req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const type = ['text', 'image', 'file', 'audio', 'video'].includes(body.type) ? body.type : 'text';
        const text = String(body.text || '').slice(0, 4000);
        let file = null;
        if (body.fileId) {
          const meta = fileMeta[body.fileId];
          if (!meta) return fail(res, 400, 'file_not_found');
          file = {
            id: body.fileId, name: meta.name, mime: meta.mime, size: meta.size,
            durationMs: meta.durationMs || 0, width: meta.width || 0, height: meta.height || 0
          };
        }
        if (room.onlyAdmins && !isRoomAdmin(room, me)) return fail(res, 403, 'admins_only');
        if (!isMember(room, me) && room.kind !== 'dm') {
          room.members = room.members || [];
          if (!room.members.includes(me.id)) { room.members.push(me.id); saveRooms(); }
        }
        let files = [];
        if (Array.isArray(body.fileIds)) {
          for (const fid of body.fileIds.slice(0, 10)) {
            const fm = fileMeta[fid];
            if (fm) files.push({ id: fid, name: fm.name, mime: fm.mime, size: fm.size, durationMs: fm.durationMs || 0 });
          }
        }
        if (!file && files.length === 1) file = files[0];
        if (type === 'text' && !text.trim()) return fail(res, 400, 'empty_message');
        if (type !== 'text' && !file && !files.length) return fail(res, 400, 'file_required');
        const idx = roomIndex[room.id] || [];
        const id = idx.length ? idx[idx.length - 1].id + 1 : 1;
        const msg = { id, room: room.id, uid: me.id, type, text, file, replyTo: body.replyTo || null, createdAt: new Date().toISOString() };
        if (files.length) msg.files = files;
        appendMessage(room.id, msg);
        return send(res, 200, { message: messagePayload(msg, me) });
      }
    }

    const mMsgOne = /^\/api\/rooms\/([^/]+)\/messages\/(\d+)(?:\/(edit|delete))?$/.exec(p);
    if (mMsgOne) {
      const room = roomById(mMsgOne[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (!canAccessRoom(room, me)) return fail(res, 403, 'not_member');
      const mid = parseInt(mMsgOne[2], 10);
      const action = mMsgOne[3] || '';
      const all = messagesOf(room.id, 0, 100000);
      const pos = all.findIndex((m) => m.id === mid);
      if (pos < 0) return fail(res, 404, 'message_not_found');
      const msg = all[pos];
      if (action === 'edit' && req.method === 'POST') {
        if (msg.uid !== me.id) return fail(res, 403, 'not_yours');
        if (msg.type !== 'text') return fail(res, 400, 'not_text');
        if (msg.deleted) return fail(res, 400, 'deleted');
        const body = await readJsonBody(req);
        const t = String((body && body.text) || '').slice(0, 4000).trim();
        if (!t) return fail(res, 400, 'empty_message');
        msg.text = t;
        msg.editedAt = new Date().toISOString();
        rewriteMessages(room.id, all);
        return send(res, 200, { message: messagePayload(msg, me) });
      }
      if (action === 'delete' && req.method === 'POST') {
        if (msg.uid !== me.id && !isRoomAdmin(room, me)) return fail(res, 403, 'not_yours');
        msg.deleted = true;
        msg.text = '';
        msg.file = null;
        msg.deletedAt = new Date().toISOString();
        rewriteMessages(room.id, all);
        return send(res, 200, { ok: true, id: mid });
      }
      return fail(res, 405, 'method_not_allowed');
    }

    const mSearch = /^\/api\/rooms\/([^/]+)\/search$/.exec(p);
    if (mSearch && req.method === 'GET') {
      const room = roomById(mSearch[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (!canAccessRoom(room, me)) return fail(res, 403, 'not_member');
      const q = (url.searchParams.get('q') || '').trim().toLowerCase();
      if (q.length < 2) return send(res, 200, { messages: [] });
      const hits = messagesOf(room.id, 0, 100000)
        .filter((m) => !m.deleted)
        .filter((m) => (m.text || '').toLowerCase().includes(q) || String((m.file && m.file.name) || '').toLowerCase().includes(q))
        .slice(-80)
        .map((m) => messagePayload(m, me));
      return send(res, 200, { messages: hits });
    }

    const mRead = /^\/api\/rooms\/([^/]+)\/read$/.exec(p);
    if (mRead && req.method === 'POST') {
      const room = roomById(mRead[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      const body = await readJsonBody(req);
      const lastId = parseInt((body && body.lastId) || 0, 10) || 0;
      if (!reads[me.id]) reads[me.id] = {};
      const cur = reads[me.id][room.id] || 0;
      if (lastId > cur) { reads[me.id][room.id] = lastId; saveReads(); }
      return send(res, 200, { ok: true });
    }

    const mDm = /^\/api\/dm\/([^/]+)$/.exec(p);
    if (mDm && req.method === 'POST') {
      const other = userById(mDm[1]);
      if (!other) return fail(res, 404, 'user_not_found');
      if (other.id === me.id) return fail(res, 400, 'self_dm');
      let room = rooms.find((r) => r.kind === 'dm' && (r.members || []).includes(me.id) && (r.members || []).includes(other.id));
      if (!room) {
        room = { id: newId(), kind: 'dm', name: 'dm', description: '', emoji: '💬', members: [me.id, other.id], createdBy: me.id, createdAt: new Date().toISOString() };
        rooms.push(room);
        saveRooms();
        roomIndex[room.id] = [];
      }
      return send(res, 200, { room: roomPayload(room, me) });
    }

    if (p === '/api/upload' && req.method === 'POST') {
      const rawName = req.headers['x-file-name'] || '';
      let name = 'file';
      try { name = Buffer.from(String(rawName), 'base64').toString('utf8') || 'file'; } catch (e) { name = 'file'; }
      name = name.replace(/[\u0000-\u001f]/g, '').slice(0, 120) || 'file';
      const mime = String(req.headers['content-type'] || 'application/octet-stream').split(';')[0];
      const durationMs = parseInt(req.headers['x-duration-ms'] || '0', 10) || 0;
      const buf = await readBody(req, MAX_UPLOAD);
      if (!buf.length) return fail(res, 400, 'empty_file');
      const id = newId();
      const ext = (path.extname(name) || '').slice(0, 10);
      let stored = id + ext;
      if (SB_ON) {
        const key = 'files/' + id + ext;
        const up = await fetch(SB_URL + '/storage/v1/object/' + SB_BUCKET + '/' + key, {
          method: 'POST',
          headers: sbHeaders({ 'Content-Type': mime, 'x-upsert': 'true' }),
          body: buf
        });
        if (!up.ok) {
          console.error('فشل رفع الملف:', up.status, await up.text());
          return fail(res, 500, 'upload_failed');
        }
        stored = key;
      } else {
        fs.writeFileSync(path.join(UPLOADS, id + ext), buf);
      }
      fileMeta[id] = { id, name, mime, size: buf.length, durationMs, stored, uploadedBy: me.id, createdAt: new Date().toISOString() };
      saveFiles();
      return send(res, 200, { fileId: id, name, mime, size: buf.length, durationMs });
    }

    const mFile = /^\/files\/([^/]+)$/.exec(p);
    if (mFile && req.method === 'GET') return serveFile(req, res, mFile[1]);

    return fail(res, 404, 'not_found');
  } catch (err) {
    if (String(err && err.message) === 'too_large') return fail(res, 413, 'too_large');
    console.error('خطأ في الطلب:', err && err.message);
    return fail(res, 500, 'server_error');
  }
});

async function boot() {
  if (SB_ON) {
    try {
      await sbLoadAll();
    } catch (e) {
      console.error('مش قادر أقرأ من Supabase:', e && e.message);
    }
  }
  loadState();
  server.listen(PORT, '0.0.0.0', () => {
    console.log('');
    console.log('  سيرفر TOPY One شغال');
    console.log('  العنوان على الجهاز ده:  http://localhost:' + PORT);
    for (const a of lanAddresses()) console.log('  العنوان من التليفون:     http://' + a + ':' + PORT);
    console.log('  التخزين: ' + (SB_ON ? 'Supabase (دائم)' : 'ملفات محلية (مؤقت)'));
    console.log('  للإيقاف: Ctrl + C');
    console.log('');
  });
}
boot();
