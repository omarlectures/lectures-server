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
const tls = require('tls');
const net = require('net');
// 4.88: WebSocket للمكالمات — لو الحزمة مش موجودة السيرفر بيفضل شغال عادي
let WebSocketServer = null;
try { WebSocketServer = require('ws').WebSocketServer; } catch (e) { console.error('ws مش متاح — signaling المكالمات متوقف'); }

const ROOT = __dirname;
const DATA = path.join(ROOT, 'data');
const UPLOADS = path.join(DATA, 'uploads');
const MSG_DIR = path.join(DATA, 'messages');
const PORT = Number(process.env.PORT || 8080);
// أقصى حجم للملف الواحد: Supabase Free بيقفل الملف على 50 ميجا، فده السقف الحقيقي
const MAX_UPLOAD_MB = Number(process.env.MAX_UPLOAD_MB || 50);
const MAX_UPLOAD = MAX_UPLOAD_MB * 1024 * 1024;
// ===== 4.134: سقف التخزين الكلي + رسائل خطأ واضحة بالعربي =====
// Supabase Free = 1 جيجا. لو المخزن قرب يخلص، الرفع بيترفض برسالة واضحة بدل 500.
const APP_STORAGE_MB = Number(process.env.APP_STORAGE_MB || 1024);
const APP_STORAGE_BYTES = APP_STORAGE_MB * 1024 * 1024;
const UPLOAD_AR = {
  file_too_large: 'الملف أكبر من الحد المسموح',
  storage_full: 'مساحة التخزين على السيرفر خلصت، مش هينفع نرفع ملفات جديدة دلوقتي',
  storage_quota: 'مساحتك الشخصية للرفع خلصت، امسح ملفات قديمة وجرب تاني',
  unsupported_file_type: 'نوع الملف ده مش مدعوم',
  empty_file: 'الملف فاضي'
};
function mbRound(n) {
  return Math.round(((Number(n) || 0) / (1024 * 1024)) * 10) / 10;
}
function mediaErrBody(code, extra) {
  const o = { error: code };
  if (UPLOAD_AR[code]) o.errorAr = UPLOAD_AR[code];
  if (extra) { const ks = Object.keys(extra); for (let i = 0; i < ks.length; i++) o[ks[i]] = extra[ks[i]]; }
  return o;
}
// 4.109: server version in one place - /api/health and /admin/stats both read it
const SERVER_VER = '4.183';

// ---------- التخزين الدائم على Supabase ----------
// لو المتغيرات مش موجودة، السيرفر بيرجع للملفات المحلية (للتجربة على اللابتوب).
const SB_URL = (process.env.SUPABASE_URL || '').replace(/\/$/, '');
const SB_KEY = process.env.SUPABASE_SECRET || '';
const SB_BUCKET = process.env.SUPABASE_BUCKET || 'topy';
const SB_ON = !!(SB_URL && SB_KEY);
// ---------- 4.123: تشفير البيانات في قاعدة Supabase (AES-256-GCM) ----------
// المفتاح في متغير البيئة KV_CRYPT_KEY (64 حرف hex = 32 بايت).
// لو المتغير مش موجود: كل حاجة بتشتغل زي ما هي، والبيانات زي ما هي (بدون تشفير).
const KVC_RAW = String(process.env.KV_CRYPT_KEY || '').trim();
let KVC_KEY = null;
if (KVC_RAW) {
  if (/^[0-9a-fA-F]{64}$/.test(KVC_RAW)) KVC_KEY = Buffer.from(KVC_RAW, 'hex');
  else if (Buffer.from(KVC_RAW, 'base64').length === 32) KVC_KEY = Buffer.from(KVC_RAW, 'base64');
  if (!KVC_KEY) {
    console.error('KV_CRYPT_KEY غير صالح: لازم 32 بايت (64 hex أو base64 لـ32 بايت). السيرفر مش هيشتغل عشان ما يكتبش بيانات بمفتاح غلط.');
    process.exit(1);
  }
}
const KVC_ON = !!KVC_KEY;
const KVC_PREFIX = 'enc:1:';
let kvcEncRows = 0;
let kvcPlainRows = 0;
let kvcFailRows = 0;
let kvcBackfill = { done: 0, failed: 0, state: KVC_ON ? 'pending' : 'off' };
let kvcSettingsPlain = false;

function kvcIsEnc(raw) { return typeof raw === 'string' && raw.indexOf(KVC_PREFIX) === 0; }

function kvcEncrypt(value) {
  if (!KVC_ON) return value;
  const iv = crypto.randomBytes(12);
  const c = crypto.createCipheriv('aes-256-gcm', KVC_KEY, iv);
  const pt = Buffer.from(JSON.stringify(value === undefined ? null : value), 'utf8');
  const ct = Buffer.concat([c.update(pt), c.final()]);
  return KVC_PREFIX + iv.toString('base64') + ':' + c.getAuthTag().toString('base64') + ':' + ct.toString('base64');
}

function kvcDecrypt(raw) {
  const parts = String(raw).slice(KVC_PREFIX.length).split(':');
  if (parts.length !== 3) throw new Error('kvc_shape');
  const d = crypto.createDecipheriv('aes-256-gcm', KVC_KEY, Buffer.from(parts[0], 'base64'));
  d.setAuthTag(Buffer.from(parts[1], 'base64'));
  const pt = Buffer.concat([d.update(Buffer.from(parts[2], 'base64')), d.final()]);
  return JSON.parse(pt.toString('utf8'));
}

// الصفوف القديمة اللي لسه مكتوبة بلا تشفير بتتشفّر مرة واحدة عند الإقلاع.
async function kvcBackfillRows(keys) {
  if (!KVC_ON || !keys.length) { kvcBackfill.state = KVC_ON ? 'done' : 'off'; return; }
  kvcBackfill.state = 'running';
  for (const key of keys) {
    try {
      const r = await fetch(SB_URL + '/rest/v1/kv', {
        method: 'POST',
        headers: sbHeaders({ 'Content-Type': 'application/json', Prefer: 'resolution=merge-duplicates,return=minimal' }),
        body: JSON.stringify([{ key: key, value: kvcEncrypt(cache.get(key)), updated_at: new Date().toISOString() }])
      });
      if (r.ok) { kvcBackfill.done++; kvcPlainRows--; kvcEncRows++; }
      else { kvcBackfill.failed++; console.error('فشل تشفير الصف:', key, r.status); }
    } catch (e) {
      kvcBackfill.failed++;
      console.error('فشل تشفير الصف:', key, e && e.message);
    }
  }
  kvcBackfill.state = kvcBackfill.failed ? 'partial' : 'done';
  console.log('  تشفير الصفوف القديمة: نجح ' + kvcBackfill.done + ' / فشل ' + kvcBackfill.failed);
}

const PUBLIC_BASE = (process.env.PUBLIC_BASE || 'https://lectures-server.onrender.com').replace(/\/$/, '');

// صاحب التطبيق (لوحة الأدمن داخل التطبيق): معرّف واحد أو أكثر من متغير البيئة ADMIN_UID مفصولة بفاصلة
const ADMIN_UIDS = String(process.env.ADMIN_UID || '').split(',').map((s) => s.trim()).filter(Boolean);
function isAppOwner(u) { return !!u && ADMIN_UIDS.indexOf(String(u.id)) >= 0; }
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
  adminHash: '',
  // 4.181: إعدادات التطبيق — القيم الافتراضية دي هي نفس سلوك التطبيق النهارده،
  // فمفيش أي تغيير للمستخدمين لحد ما يتغيّر الإعداد من اللوحة.
  app_description: '',
  app_language: 'ar',
  launch_message_title: '',
  launch_message_body: '',
  launch_message_allow_dont_show: true,
  launch_message_dont_show_default: false,
  confirm_exit: false,
  exit_message: '',
  exit_notice_mode: 'off',
  exit_notice_body: '',
  keep_screen_on: false,
  allow_screenshots: true,
  block_rooted: false,
  inactivity_reminder_days: 0,
  open_links_in_app: false,
  show_notification_icon: true,
  // 4.182: ألوان الثيم. الفاضي = التطبيق يستخدم لونه المدمج، مفيش أي لون مخمّن هنا.
  theme_bg: '',
  theme_bg_2: '',
  theme_icon: '',
  theme_topbar_icon: '',
  theme_tab_active: '',
  theme_tab_inactive: '',
  theme_divider: '',
  theme_indicator: '',
  theme_indicator_style: 'line',
  theme_menu_line: ''
};

function sbHeaders(extra) {
  return Object.assign({ apikey: SB_KEY, Authorization: 'Bearer ' + SB_KEY }, extra || {});
}
async function sbLoadAll() {
  const r = await fetch(SB_URL + '/rest/v1/kv?select=key,value', { headers: sbHeaders() });
  if (!r.ok) throw new Error('sb_load_' + r.status);
  const rows = await r.json();
  const plainKeys = [];
  for (const row of rows) {
    if (kvcIsEnc(row.value)) {
      try { cache.set(row.key, kvcDecrypt(row.value)); kvcEncRows++; }
      catch (e) { kvcFailRows++; console.error('فشل فك تشفير الصف: ' + row.key + ' — ' + (e && e.message)); }
    } else {
      cache.set(row.key, row.value);
      kvcPlainRows++;
      if (KVC_ON) plainKeys.push(row.key);
    }
  }
  const rs = await fetch(SB_URL + '/rest/v1/settings?select=data&id=eq.1', { headers: sbHeaders() });
  if (rs.ok) {
    const rows2 = await rs.json();
    const sdata = rows2 && rows2[0] && rows2[0].data;
    if (kvcIsEnc(sdata)) {
      try { cache.set('settings', kvcDecrypt(sdata)); kvcEncRows++; }
      catch (e) { kvcFailRows++; console.error('فشل فك تشفير الإعدادات — ' + (e && e.message)); }
    } else if (sdata) { cache.set('settings', sdata); if (KVC_ON) kvcSettingsPlain = true; }
  }
  console.log('  اتقرأ من Supabase: ' + rows.length + ' صف' + (KVC_ON ? (' (مشفّر ' + kvcEncRows + ' / بلا تشفير ' + kvcPlainRows + ')') : ''));
  if (KVC_ON) kvcBackfill.pendingKeys = plainKeys;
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
        body: JSON.stringify([{ key: key, value: kvcEncrypt(value), updated_at: new Date().toISOString() }])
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
  if (!SB_ON) {
    try { fs.writeFileSync(path.join(DATA, 'settings.json'), JSON.stringify(settings, null, 2)); } catch (e) { }
    return;
  }
  try {
    const r = await fetch(SB_URL + '/rest/v1/settings?id=eq.1', {
      method: 'PATCH',
      headers: sbHeaders({ 'Content-Type': 'application/json', Prefer: 'return=minimal' }),
      body: JSON.stringify({ data: kvcEncrypt(settings), updated_at: new Date().toISOString() })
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
// 4.142: بيانات كل جلسة (من غير IP ومن غير بصمة جهاز — اللي العميل بيبعته بس)
let sessionMeta = {};
// 4.142: الأجهزة المسجلة لكل مستخدم — برضه من غير أي بصمة، اللي العميل بيبعته
let devices = [];
let reads = {};
let receipts = {};
let fileMeta = {};
// 4.141: سجل المكالمات — بيتحفظ زي باقي البيانات، مش في الذاكرة بس
let callLog = [];
// 4.140: سقف التخزين لكل مستخدم اتشال (0 = مفيش سقف خالص). لو حد رجّع المتغير في البيئة، السقف بيرجع يشتغل.
const USER_STORAGE_MB = Number(process.env.USER_STORAGE_MB || 0);
const USER_STORAGE_BYTES = USER_STORAGE_MB * 1024 * 1024;
function userStorageBytes(uid) {
  let n = 0;
  for (const k of Object.keys(fileMeta)) {
    const f = fileMeta[k];
    if (f && f.uploadedBy === uid) n += (Number(f.size) || 0);
  }
  return n;
}
let statuses = [];
let adminSessions = {};
let views = {};
let posts = [];
let pages = [];
let notifs = {};
let reports = [];
// ===== crash reports (3.28) =====
// diagnosis only: kind, message, stack, thread, screen, versionName, versionCode, ts.
// no trail, no ids, no ip, no user agent, no device.
// the admin key comes from env only; if it is not set the list endpoint answers 404.
const CRASH_KEY = String(process.env.CRASH_ADMIN_KEY || '').trim();
let crashes = [];
const crashHits = new Map();
// ===== rate limiting عام (3.35) =====
const rlHits = new Map();
function normIp(x) {
  const s = String(x || '').trim();
  if (!s) return '';
  const m6 = /^\[([0-9a-fA-F:]+)\](?::\d+)?$/.exec(s);
  if (m6) return m6[1];
  const m4 = /^(\d{1,3}(?:\.\d{1,3}){3})(?::\d+)?$/.exec(s);
  if (m4) return m4[1];
  return s;
}
function isPrivateIp(ip) {
  const s = String(ip || '');
  if (!s) return true;
  if (s === '::1' || s === '127.0.0.1' || /^127\./.test(s)) return true;
  if (/^10\./.test(s)) return true;
  if (/^192\.168\./.test(s)) return true;
  if (/^172\.(1[6-9]|2\d|3[01])\./.test(s)) return true;
  if (/^169\.254\./.test(s)) return true;
  if (/^f[cd][0-9a-f]{2}:/i.test(s)) return true;
  if (/^fe80:/i.test(s)) return true;
  return false;
}
function clientIp(req) {
  // 4.171: العنوان الحقيقي بيجي من Cloudflare في CF-Connecting-IP (هي بتحطه وبتستبدل أي قيمة من العميل)،
  // وبعده أول عنوان عام في X-Forwarded-For. آخر عنصر في القايمة مش صح: Render بيضيف عنوان داخلي
  // بيتغير من طلب لطلب، وده كان بيخلي حد الطلبات لكل عنوان مش شغال خالص على الإنتاج.
  const cf = normIp(req.headers['cf-connecting-ip']);
  if (cf && !isPrivateIp(cf)) return cf;
  const raw = String(req.headers['x-forwarded-for'] || '');
  const parts = raw.split(',').map(normIp).filter(Boolean);
  const firstPublic = parts.filter((ip) => !isPrivateIp(ip))[0];
  if (firstPublic) return firstPublic;
  if (parts.length) return parts[parts.length - 1];
  return normIp(req.socket && req.socket.remoteAddress) || 'unknown';
}
function rateLimit(key, max, windowMs) {
  const now = Date.now();
  let arr = rlHits.get(key);
  if (!arr) { arr = []; rlHits.set(key, arr); }
  while (arr.length && now - arr[0] > windowMs) arr.shift();
  if (arr.length >= max) return false;
  arr.push(now);
  if (rlHits.size > 5000) {
    for (const kv of rlHits.entries()) { if (!kv[1].length || now - kv[1][kv[1].length - 1] > 3600000) rlHits.delete(kv[0]); }
  }
  return true;
}
/** 3.40: X-Wave = "0,12,80,..." (٤٨ رقم من ٠ لـ١٠٠). بيرجّع نص منظّم أو '' لو مش صالح. */
function parseWaveHeader(raw) {
  const txt = String(raw || '').trim();
  if (!txt) return '';
  const parts = txt.split(',').slice(0, 64);
  if (parts.length < 4) return '';
  const nums = [];
  for (const p of parts) {
    const v = Math.round(Number(String(p).trim()));
    if (!isFinite(v)) return '';
    nums.push(Math.max(0, Math.min(100, v)));
  }
  return nums.join(',');
}
function waveToArray(w) {
  if (Array.isArray(w)) return w.slice(0, 64).map((v) => Math.max(0, Math.min(100, Math.round(Number(v) || 0))));
  const txt = String(w || '').trim();
  if (!txt) return null;
  const parts = txt.split(',').slice(0, 64);
  if (parts.length < 4) return null;
  const nums = [];
  for (const p of parts) {
    const v = Math.round(Number(String(p).trim()));
    if (!isFinite(v)) return null;
    nums.push(Math.max(0, Math.min(100, v)));
  }
  return nums;
}
function waveToText(w) {
  const a = waveToArray(w);
  return a ? a.join(',') : null;
}
// 4.107: أبعاد الصور ومدة الفيديو بتتحسب على السيرفر وقت الرفع
function imageSize(buf) {
  try {
    if (buf.length > 24 && buf[0] === 0x89 && buf[1] === 0x50) {
      return { width: buf.readUInt32BE(16), height: buf.readUInt32BE(20) };
    }
    if (buf.length > 10 && buf.slice(0, 4).toString('latin1') === 'GIF8') {
      return { width: buf.readUInt16LE(6), height: buf.readUInt16LE(8) };
    }
    if (buf.length > 30 && buf.slice(0, 4).toString('latin1') === 'RIFF' && buf.slice(8, 12).toString('latin1') === 'WEBP') {
      const fmt = buf.slice(12, 16).toString('latin1');
      if (fmt === 'VP8X') return { width: 1 + buf.readUIntLE(24, 3), height: 1 + buf.readUIntLE(27, 3) };
      if (fmt === 'VP8 ') return { width: buf.readUInt16LE(26) & 0x3fff, height: buf.readUInt16LE(28) & 0x3fff };
      if (fmt === 'VP8L') { const b = buf.readUInt32LE(21); return { width: (b & 0x3fff) + 1, height: ((b >> 14) & 0x3fff) + 1 }; }
    }
    if (buf.length > 4 && buf[0] === 0xFF && buf[1] === 0xD8) {
      let i = 2;
      while (i + 9 < buf.length) {
        if (buf[i] !== 0xFF) { i++; continue; }
        const mk = buf[i + 1];
        if (mk >= 0xC0 && mk <= 0xCF && mk !== 0xC4 && mk !== 0xC8 && mk !== 0xCC) {
          return { width: buf.readUInt16BE(i + 7), height: buf.readUInt16BE(i + 5) };
        }
        const len = buf.readUInt16BE(i + 2);
        if (len < 2) return null;
        i += 2 + len;
      }
    }
  } catch (e) { }
  return null;
}
function mp4DurationMs(buf) {
  try {
    const s = buf.toString('latin1');
    const i = s.indexOf('mvhd');
    if (i < 0) return 0;
    const version = buf[i + 4];
    if (version === 0) {
      const timescale = buf.readUInt32BE(i + 16);
      const duration = buf.readUInt32BE(i + 20);
      return timescale ? Math.round((duration / timescale) * 1000) : 0;
    }
    const timescale = buf.readUInt32BE(i + 24);
    const duration = Number(buf.readBigUInt64BE(i + 28));
    return timescale ? Math.round((duration / timescale) * 1000) : 0;
  } catch (e) { return 0; }
}
function mediaPayload(ids) {
  const list = Array.isArray(ids) ? ids : [];
  const out = [];
  for (const fid of list) {
    const fm = fileMeta[fid];
    if (!fm) continue;
    const m = String(fm.mime || '');
    const _kind = m.indexOf('video/') === 0 ? 'video' : 'image';
    out.push({ id: fid, type: _kind, kind: _kind, mime: m, size: Number(fm.size) || 0, url: fileUrl(fid), width: Number(fm.width) || 0, height: Number(fm.height) || 0, durationMs: Number(fm.durationMs) || 0 });
  }
  return out;
}
function sniffUploadMime(buf) {
  const b = buf;
  const at = (a, z) => b.slice(a, z).toString('latin1');
  if (b.length > 3 && b[0] === 0xFF && b[1] === 0xD8 && b[2] === 0xFF) return 'image/jpeg';
  if (b.length > 8 && b[0] === 0x89 && b[1] === 0x50 && b[2] === 0x4E && b[3] === 0x47) return 'image/png';
  if (b.length > 6 && at(0, 4) === 'GIF8') return 'image/gif';
  if (b.length > 12 && at(0, 4) === 'RIFF' && at(8, 12) === 'WEBP') return 'image/webp';
  if (b.length > 4 && at(0, 4) === '%PDF') return 'application/pdf';
  if (b.length > 4 && (at(0, 3) === 'ID3' || (b[0] === 0xFF && (b[1] & 0xE0) === 0xE0))) return 'audio/mpeg';
  if (b.length > 4 && at(0, 4) === 'fLaC') return 'audio/flac';
  if (b.length > 4 && at(0, 4) === 'OggS') return 'audio/ogg';
  if (b.length > 12 && at(0, 4) === 'RIFF' && at(8, 12) === 'WAVE') return 'audio/wav';
  if (b.length > 12 && at(4, 8) === 'ftyp') return 'video/mp4';
  if (b.length > 4 && at(0, 4) === '\x1a\x45\xdf\xa3') return 'video/webm';
  if (b.length > 4 && at(0, 4) === 'MThd') return 'audio/midi';
  return '';
}

function crashRateOk(ip) {
  const now = Date.now();
  const w = crashHits.get(ip);
  if (crashHits.size > 5000) crashHits.clear();
  if (!w || now - w.t > 60000) { crashHits.set(ip, { t: now, n: 1 }); return true; }
  w.n += 1;
  return w.n <= 20;
}
function saveCrashes() {
  try { writeJson(path.join(DATA, 'crashes.json'), crashes); } catch (e) { }
  if (SB_ON) { cache.set('crashes', crashes); scheduleSave('crashes', crashes); }
}
let savedPosts = {};
let postNotifs = {};
let settings = Object.assign({}, DEFAULT_SETTINGS);

// ===== إشعارات FCM (HTTP v1، رسائل بيانات فقط) =====
const FCM_SA_RAW = process.env.FIREBASE_SERVICE_ACCOUNT || '';
let pushTokens = {};
pushTokens = readJson(path.join(DATA, 'push-tokens.json'), {}) || {};
function savePushTokens() { try { writeJson(path.join(DATA, 'push-tokens.json'), pushTokens); } catch (e) { } }
function fcmServiceAccount() {
  if (!FCM_SA_RAW) return null;
  try {
    const sa = JSON.parse(FCM_SA_RAW);
    if (sa && sa.client_email && sa.private_key && sa.project_id) return sa;
  } catch (e) { }
  return null;
}
const fcmTokenCache = { token: '', exp: 0 };
function b64url(input) {
  return Buffer.from(input).toString('base64').replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}
async function fcmAccessToken() {
  const sa = fcmServiceAccount();
  if (!sa) return null;
  const now = Math.floor(Date.now() / 1000);
  if (fcmTokenCache.token && fcmTokenCache.exp - 120 > now) return fcmTokenCache.token;
  const head = b64url(JSON.stringify({ alg: 'RS256', typ: 'JWT' }));
  const claim = b64url(JSON.stringify({
    iss: sa.client_email,
    scope: 'https://www.googleapis.com/auth/firebase.messaging',
    aud: sa.token_uri || 'https://oauth2.googleapis.com/token',
    iat: now,
    exp: now + 3600
  }));
  const signer = crypto.createSign('RSA-SHA256');
  signer.update(head + '.' + claim);
  const assertion = head + '.' + claim + '.' + b64url(signer.sign(sa.private_key));
  const body = 'grant_type=' + encodeURIComponent('urn:ietf:params:oauth:grant-type:jwt-bearer') + '&assertion=' + encodeURIComponent(assertion);
  const r = await fetch(sa.token_uri || 'https://oauth2.googleapis.com/token', {
    method: 'POST',
    headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
    body: body
  });
  const j = await r.json().catch(() => null);
  if (!j || !j.access_token) return null;
  fcmTokenCache.token = j.access_token;
  fcmTokenCache.exp = now + (Number(j.expires_in) || 3600);
  return fcmTokenCache.token;
}
function pushPreview(msg) {
  if (msg.type === 'image') return 'صورة';
  if (msg.type === 'video') return 'فيديو';
  if (msg.type === 'audio') return 'رسالة صوتية';
  if (msg.type === 'file') return 'ملف';
  if (msg.type === 'post') return 'منشور';
  if (msg.type === 'contact') return 'جهة اتصال';
  if (msg.type === 'location') return 'موقع';
  return String(msg.text || '').slice(0, 180);
}
// ===== 4.147: تفضيلات الإشعارات =====
// تصنيف ثابت لكل دفعة عشان مفتاح التطبيق يطابقه. أي نوع مش هنا = مش مصنّف = بيتبعت زي الأول.
// 4.150: statuses = إشعارات الحالة، افتراضي مفتوح زي الباقي
const NOTIF_CATEGORIES = ['likes', 'comments', 'follows', 'messages', 'calls', 'mentions', 'statuses'];
// 4.148: المشاركة تفاعل مع المحتوى، فبتدخل تحت مفتاح likes (مفيش مفتاح سابع)
const PUSH_TYPE_CATEGORY = { like: 'likes', share: 'likes', comment: 'comments', follow: 'follows', message: 'messages', msg: 'messages', call: 'calls', mention: 'mentions', status: 'statuses' };
function pushCategory(data) {
  if (!data) return null;
  const explicit = String(data.category || '');
  if (NOTIF_CATEGORIES.indexOf(explicit) >= 0) return explicit;
  return PUSH_TYPE_CATEGORY[String(data.type || '')] || null;
}
function notifPrefsOf(u) {
  const p = (u && u.notifPrefs && typeof u.notifPrefs === 'object') ? u.notifPrefs : {};
  const out = {};
  for (let i = 0; i < NOTIF_CATEGORIES.length; i += 1) { const c = NOTIF_CATEGORIES[i]; out[c] = p[c] !== false; }
  return out;
}
function notifPaused(u) {
  const t = u && u.notifPausedUntil ? new Date(u.notifPausedUntil).getTime() : 0;
  return !!t && t > Date.now();
}
// القرار كله هنا: مفيش دفعة بتوصل للتليفون من غير ما تعدّي على الدالة دي.
function pushAllowed(uid, data) {
  const cat = pushCategory(data);
  if (!cat) return true;
  const u = userById(uid);
  if (!u) return true;
  if (notifPaused(u)) return false;
  return notifPrefsOf(u)[cat] !== false;
}
// 4.149: مين عايز إشعار لما الشخص ده ينزل حالة. الاختيار لكل شخص، والافتراضي مقفول (مفيش uid = مفيش إشعار).
function statusNotifSubscribersOf(authorUid) {
  const out = [];
  const who = String(authorUid || '');
  if (!who) return out;
  for (let i = 0; i < users.length; i += 1) {
    const u = users[i];
    if (!u || String(u.id) === who) continue;
    const l = Array.isArray(u.statusNotifUids) ? u.statusNotifUids : [];
    if (l.indexOf(who) >= 0) out.push(u.id);
  }
  return out;
}
// 4.150: دفعة الحالة — للي مفعّلين إشعارات الحالة من صاحبها بس، ومش للي الحالة مش ظاهرة له ولا للي بينهم حجب
function pushStatusToSubscribers(author, st) {
  try {
    if (!author || !st || !author.id) return 0;
    const subs = statusNotifSubscribersOf(author.id);
    if (!subs.length) return 0;
    const name = String(author.displayName || author.username || 'TOPY One');
    const preview = String(st.text || '').replace(/\s+/g, ' ').trim().slice(0, 120);
    const data = {
      type: 'status',
      category: 'statuses',
      statusId: String(st.id),
      userId: String(author.id),
      title: (name + ' • حالة').slice(0, 120),
      body: (preview || 'حالة جديدة').slice(0, 180)
    };
    let sent = 0;
    for (let i = 0; i < subs.length; i += 1) {
      const viewer = userById(subs[i]);
      if (!viewer) continue;
      if (String(viewer.id) === String(author.id)) continue;
      if (blockBetweenIds(author.id, viewer.id)) continue;
      if (!statusVisibleTo(author, viewer)) continue;
      fcmSendToUser(viewer.id, data).catch(() => { });
      sent += 1;
    }
    return sent;
  } catch (e) { return 0; }
}
async function fcmSendToUser(uid, data) {
  const sa = fcmServiceAccount();
  if (!sa) return;
  // 4.147: مفتاح مقفول أو إيقاف مؤقت = الدفعة مش بتتبعت. الإشعار في التطبيق بيفضل زي ما هو.
  if (!pushAllowed(uid, data)) return;
  const list = pushTokens[uid] || [];
  if (!list.length) return;
  const access = await fcmAccessToken();
  if (!access) return;
  const endpoint = 'https://fcm.googleapis.com/v1/projects/' + sa.project_id + '/messages:send';
  const dead = [];
  const pushCat = pushCategory(data);
  for (const item of list) {
    try {
      // 4.120: كلاينت v2 بيستلم ids بس وبينزّل النص بنفسه — مفيش نص بيتبعت لجوجل
      let payload = pushCat ? Object.assign({}, data, { category: pushCat }) : data;
      if ((Number(item.pushVersion) || 1) >= 2) {
        const v2 = {};
        for (const k of Object.keys(payload)) { if (k !== 'title' && k !== 'body') v2[k] = payload[k]; }
        v2.preview = 'fetch';
        if (!v2.type) v2.type = 'msg';
        payload = v2;
      }
      const r = await fetch(endpoint, {
        method: 'POST',
        headers: { 'Authorization': 'Bearer ' + access, 'Content-Type': 'application/json' },
        body: JSON.stringify({ message: { token: item.token, data: payload, android: { priority: 'high' } } })
      });
      if (r.status === 404 || r.status === 400) dead.push(item.token);
    } catch (e) { }
  }
  if (dead.length) {
    pushTokens[uid] = (pushTokens[uid] || []).filter((x) => dead.indexOf(x.token) < 0);
    savePushTokens();
  }
}
function notifyPush(room, msg) {
  try {
    if (!fcmServiceAccount()) return;
    const members = Array.isArray(room.members) ? room.members : [];
    const mutedNow = (uid) => {
      const pr = (room.prefs && room.prefs[uid]) || {};
      if (pr.mutedForever === true) return true;
      if (pr.mutedUntil && new Date(pr.mutedUntil).getTime() > Date.now()) return true;
      return pr.muted === true && !pr.mutedUntil && pr.mutedForever !== true;
    };
    const targets = members.filter((id) => id !== msg.uid && !mutedNow(id));
    if (!targets.length) return;
    const sender = userById(msg.uid);
    const senderName = (sender && (sender.displayName || sender.username)) || 'TOPY One';
    const title = room.kind === 'dm' ? senderName : ((room.name || '') + (senderName ? ' • ' + senderName : ''));
    const data = {
      roomId: String(room.id),
      // 4.147: الرسائل كانوا من غير type، فالتصنيف بيتحدد هنا صريح
      category: 'messages',
      title: String(title || senderName).slice(0, 120),
      body: pushPreview(msg)
    };
    for (const uid of targets) { fcmSendToUser(uid, data).catch(() => { }); }
  } catch (e) { }
}


function loadState() {
  users = readJson(path.join(DATA, 'users.json'), []);
  rooms = readJson(path.join(DATA, 'rooms.json'), []);
  sessions = readJson(path.join(DATA, 'sessions.json'), {});
  sessionMeta = readJson(path.join(DATA, 'sessionmeta.json'), {});
  if (!sessionMeta || typeof sessionMeta !== 'object') sessionMeta = {};
  devices = readJson(path.join(DATA, 'devices.json'), []);
  if (!Array.isArray(devices)) devices = [];
  reads = readJson(path.join(DATA, 'reads.json'), {});
  receipts = readJson(path.join(DATA, 'receipts.json'), {});
  if (!receipts || typeof receipts !== 'object' || Array.isArray(receipts)) receipts = {};
  fileMeta = readJson(path.join(DATA, 'files.json'), {});
  statuses = readJson(path.join(DATA, 'statuses.json'), []);
  callLog = readJson(path.join(DATA, 'calls.json'), []);
  if (!Array.isArray(callLog)) callLog = [];
  adminSessions = readJson(path.join(DATA, 'adminsess.json'), {});
  views = readJson(path.join(DATA, 'views.json'), {});
  posts = readJson(path.join(DATA, 'posts.json'), []);
  pages = readJson(path.join(DATA, 'pages.json'), []);
  if (!Array.isArray(pages)) pages = [];
  notifs = readJson(path.join(DATA, 'notifs.json'), {});
  if (!notifs || typeof notifs !== 'object' || Array.isArray(notifs)) notifs = {};
  reports = readJson(path.join(DATA, 'reports.json'), []);
  crashes = Array.isArray(cache.get('crashes')) ? cache.get('crashes') : readJson(path.join(DATA, 'crashes.json'), []);
  if (!Array.isArray(crashes)) crashes = [];
  if (crashes.length > 50) crashes = crashes.slice(-50);
  savedPosts = readJson(path.join(DATA, 'saved.json'), {});
  postNotifs = readJson(path.join(DATA, 'postnotif.json'), {});
  if (!Array.isArray(reports)) reports = [];
  if (!savedPosts || typeof savedPosts !== 'object' || Array.isArray(savedPosts)) savedPosts = {};
  if (!postNotifs || typeof postNotifs !== 'object' || Array.isArray(postNotifs)) postNotifs = {};
  migratePosts();
  migrateStatusUrls();
  settings = Object.assign({}, DEFAULT_SETTINGS, cache.get('settings') || readJson(path.join(DATA, 'settings.json'), {}));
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
      roomIndex[roomId] = list.map((m) => ({ id: m.id, uid: m.uid, text: String(m.text || '').slice(0, 140), type: m.type }));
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
// ===== 4.142: الجلسات والأجهزة =====
// مفيش IP ومفيش بصمة جهاز: اللي بيتخزن هو اللي العميل بيبعته (اسم الجهاز والمنصة ومعرّف بيولده العميل).
function saveSessionMeta() { writeJson(path.join(DATA, 'sessionmeta.json'), sessionMeta); }
function saveDevices() { writeJson(path.join(DATA, 'devices.json'), devices); }
// 4.166: اسم/نظام/موديل/إصدار التطبيق — من body.device أو من الهيدرز، ولو مش موجودين بيتوقع من User-Agent
const PLATFORM_LABEL = { android: 'أندرويد', ios: 'آيفون', ipados: 'آيباد', windows: 'ويندوز', mac: 'ماك', linux: 'لينكس', web: 'ويب' };
function platformFromUa(ua) {
  const s = String(ua || '');
  if (/android/i.test(s)) return 'android';
  if (/ipad/i.test(s)) return 'ipados';
  if (/iphone|ipod|ios/i.test(s)) return 'ios';
  if (/windows/i.test(s)) return 'windows';
  if (/macintosh|mac os/i.test(s)) return 'mac';
  if (/linux/i.test(s)) return 'linux';
  return 'unknown';
}
function reqDevice(req, body) {
  const b = (body && typeof body === 'object') ? body : {};
  const d = (b.device && typeof b.device === 'object') ? b.device : {};
  const id = String(d.id || req.headers['x-device-id'] || b.deviceId || '').trim().slice(0, 80);
  const model = String(d.model || req.headers['x-device-model'] || b.deviceModel || '').trim().slice(0, 60);
  const app = String(d.app || req.headers['x-app-version'] || b.appVersion || '').trim().slice(0, 40);
  let name = String(d.name || req.headers['x-device-name'] || b.deviceName || '').trim().slice(0, 60);
  let platform = String(d.platform || req.headers['x-device-platform'] || b.devicePlatform || '').trim().toLowerCase().slice(0, 20);
  if (!platform || platform === 'unknown') platform = platformFromUa(req.headers['user-agent']);
  if (!name) name = model || PLATFORM_LABEL[platform] || 'جهاز';
  return { id: id, name: name, platform: platform || 'unknown', model: model, app: app };
}
function newDeviceNotice(user, dev) {
  if (!user || !dev) return;
  const label = [dev.name, (dev.platform && dev.platform !== 'unknown') ? dev.platform : ''].filter(Boolean).join(' · ');
  try {
    fcmSendToUser(user.id, { type: 'login', title: 'تسجيل دخول جديد', body: 'جهاز جديد دخل على حسابك: ' + label, deviceId: String(dev.id) }).catch(function () { });
  } catch (e) { }
}
function startSession(req, body, user) {
  const token = newToken();
  sessions[token] = user.id;
  const dv = reqDevice(req, body);
  const now = new Date().toISOString();
  sessionMeta[token] = {
    id: 'sess_' + newId(), device: dv.name, platform: dv.platform, deviceId: dv.id || null,
    model: dv.model || null, app: dv.app || null,
    createdAt: now, lastSeenAt: now
  };
  // الجهاز بيتسجل بس لو العميل باعت معرّف جهاز — من غير معرّف مفيش سجل جهاز (ومفيش إشعار)
  if (dv.id) {
    let dev = devices.find(function (x) { return x && x.uid === user.id && x.deviceId === dv.id; }) || null;
    const isNew = !dev;
    if (!dev) {
      dev = { id: 'dev_' + newId(), uid: user.id, deviceId: dv.id, name: dv.name, platform: dv.platform,
        model: dv.model || null, app: dv.app || null,
        createdAt: now, lastSeenAt: now, trusted: false };
      devices.push(dev);
    } else {
      if (dv.name) dev.name = dv.name;
      if (dv.platform && dv.platform !== 'unknown') dev.platform = dv.platform;
      dev.lastSeenAt = now;
    }
    saveDevices();
    if (isNew) newDeviceNotice(user, dev);
  }
  saveSessions();
  saveSessionMeta();
  return token;
}
function sessionMetaOf(token) {
  if (!token) return null;
  if (!sessionMeta[token]) {
    const now = new Date().toISOString();
    sessionMeta[token] = { id: 'sess_' + newId(), device: 'جهاز', platform: 'unknown', deviceId: null, model: null, app: null, createdAt: null, lastSeenAt: null };
    void now;
  }
  return sessionMeta[token];
}
function saveReads() { writeJson(path.join(DATA, 'reads.json'), reads); }
function saveReceipts() { writeJson(path.join(DATA, 'receipts.json'), receipts); }
// 4.106: بيقبل id ملف أو /files/<id> أو لينك كامل ويرجّع الـid لو الملف معروف
function fileIdFromAny(v) {
  const s = String(v == null ? '' : v).trim();
  if (!s) return null;
  if (fileMeta[s]) return s;
  const m = /\/files\/([A-Za-z0-9_-]{6,})/.exec(s);
  if (m && fileMeta[m[1]]) return m[1];
  return null;
}
function saveFiles() { writeJson(path.join(DATA, 'files.json'), fileMeta); }
function saveStatuses() { writeJson(path.join(DATA, 'statuses.json'), statuses); }
function saveViews() { writeJson(path.join(DATA, 'views.json'), views); }
function savePosts() { writeJson(path.join(DATA, 'posts.json'), posts); }
function savePages() { writeJson(path.join(DATA, 'pages.json'), pages); }
function saveNotifs() { writeJson(path.join(DATA, 'notifs.json'), notifs); }

function notifListOf(uid) {
  if (!Array.isArray(notifs[uid])) notifs[uid] = [];
  return notifs[uid];
}

function addNotif(uid, rec) {
  if (!uid) return;
  const list = notifListOf(uid);
  list.unshift({
    id: newId(),
    type: String(rec.type || ''),
    at: new Date().toISOString(),
    read: false,
    actorUid: rec.actorUid || null,
    postId: rec.postId || null,
    pageId: rec.pageId || null,
    // 4.143: مراجع زيادة عشان العميل يعرف يفتح العنصر الصح — إضافة بس
    statusId: rec.statusId || null,
    commentId: rec.commentId || null,
    refType: rec.refType || null,
    text: String(rec.text || '').slice(0, 140)
  });
  if (list.length > 200) notifs[uid] = list.slice(0, 200);
  saveNotifs();
}

// 4.143: لما حد يلغي تفاعل أو متابعة، الإشعار بيتشال بدل ما يفضل مقلوب
function removeNotif(uid, match) {
  if (!uid || !match) return 0;
  const list = notifListOf(uid);
  const before = list.length;
  notifs[uid] = list.filter(function (n) {
    if (!n) return false;
    if (match.type && n.type !== match.type) return true;
    if (match.actorUid && String(n.actorUid) !== String(match.actorUid)) return true;
    if (match.postId && String(n.postId || '') !== String(match.postId)) return true;
    if (match.commentId && String(n.commentId || '') !== String(match.commentId)) return true;
    if (match.statusId && String(n.statusId || '') !== String(match.statusId)) return true;
    return false;
  });
  const removed = before - notifs[uid].length;
  if (removed) saveNotifs();
  return removed;
}

// 4.143: إشارة @ — بسيطة: أسماء المستخدمين الموجودين بس، ومن غير تكرار ولا لنفسك
function notifyMentions(text, actor, ref) {
  const raw = String(text || '');
  if (raw.indexOf('@') < 0 || !actor) return 0;
  const names = [];
  const re = /@([a-z0-9_.]{3,24})/gi;
  let m = null;
  while ((m = re.exec(raw)) !== null) {
    const un = String(m[1] || '').toLowerCase();
    if (un && names.indexOf(un) < 0) names.push(un);
    if (names.length >= 10) break;
  }
  let sent = 0;
  for (const un of names) {
    const target = users.find((u) => u && u.username === un);
    if (!target || String(target.id) === String(actor.id)) continue;
    addNotif(target.id, {
      type: 'mention', actorUid: actor.id,
      postId: (ref && ref.postId) || null, pageId: (ref && ref.pageId) || null,
      commentId: (ref && ref.commentId) || null, refType: (ref && ref.refType) || 'post',
      text: raw.slice(0, 100)
    });
    sent += 1;
  }
  return sent;
}

function notifPayload(n, viewer) {
  const u = n.actorUid ? userById(n.actorUid) : null;
  const out = {
    id: n.id,
    type: n.type,
    at: n.at,
    read: !!n.read,
    actorUid: n.actorUid || null,
    actorName: u ? (u.displayName || u.username || '') : '',
    actorAvatar: u ? (u.avatar || null) : null,
    postId: n.postId || null,
    pageId: n.pageId || null,
    statusId: n.statusId || null,
    commentId: n.commentId || null,
    refType: n.refType || null,
    text: n.text || '',
    postUrl: n.postId ? (PUBLIC_BASE + '/p/' + n.postId) : null
  };
  return noNullUrls(out);
}

function unreadNotifs(uid) {
  return notifListOf(uid).filter((n) => !n.read).length;
}

// ===== متابعة المستخدمين + الثيم =====
function followersOf(uid) {
  return users.filter((u) => Array.isArray(u.following) && u.following.indexOf(uid) >= 0).map((u) => u.id);
}
// 4.111: mutual friends = accounts both the viewer and that user follow
function mutualFollowingCount(viewer, other) {
  if (!viewer || !other) return 0;
  const mine = Array.isArray(viewer.following) ? viewer.following : [];
  const theirs = Array.isArray(other.following) ? other.following : [];
  if (!mine.length || !theirs.length) return 0;
  const set = new Set(mine);
  let n = 0;
  for (const id of theirs) { if (id !== viewer.id && id !== other.id && set.has(id)) n++; }
  return n;
}

function themeOf(u) {
  const t = (u && u.theme) || {};
  const mode = ['light', 'dark', 'system'].includes(String(t.mode)) ? String(t.mode) : 'system';
  const col = (v, d) => (typeof v === 'string' && /^#[0-9a-fA-F]{6}$/.test(v)) ? v : d;
  return {
    mode: mode,
    primary: col(t.primary, DEFAULT_SETTINGS.primaryColor),
    accent: col(t.accent, DEFAULT_SETTINGS.accentColor)
  };
}

function followedAtOf(owner, targetId) {
  const at = (owner && owner.followingAt && typeof owner.followingAt === 'object') ? owner.followingAt : {};
  return (typeof at[targetId] === 'string' && at[targetId]) ? at[targetId] : null;
}
function userBriefAt(u, atOwner, targetId, viewer) {
  const b = userBrief(u);
  if (!b) return null;
  b.followedAt = followedAtOf(atOwner, targetId);
  // 4.155: اتجاهين المتابعة لكل صف في قوايم المتابعين/المتابَعين، عشان زر «رد المتابعة» يتحدد من الرد نفسه
  b.followsMe = !!(viewer && u && String(viewer.id) !== String(u.id) && Array.isArray(u.following) && u.following.indexOf(viewer.id) >= 0);
  b.following = !!(viewer && u && String(viewer.id) !== String(u.id) && Array.isArray(viewer.following) && viewer.following.indexOf(u.id) >= 0);
  return b;
}

// 4.143: العميل المستقر عنده حقول روابط من نوع String غير قابلة للـ null، وnull واحد
// في أي حقل رابط بيكسر الرد كله (الحالات والفيد). القاعدة: الحقل الرابط بيطلع "" بدل null.
const NULL_URL_KEYS = ['artworkUrl', 'avatarUrl', 'coverUrl', 'audioUrl', 'thumbnail', 'thumbnailUrl', 'imageUrl', 'videoUrl', 'mediaUrl', 'postUrl', 'url'];
function normalizeUrlNulls(v, depth) {
  let changed = false;
  if (!v || typeof v !== 'object' || depth > 6) return false;
  if (Array.isArray(v)) {
    for (const it of v) { if (normalizeUrlNulls(it, depth + 1)) changed = true; }
    return changed;
  }
  for (const k of Object.keys(v)) {
    const val = v[k];
    if (val === null && NULL_URL_KEYS.indexOf(k) >= 0) { v[k] = ''; changed = true; continue; }
    if (val && typeof val === 'object') { if (normalizeUrlNulls(val, depth + 1)) changed = true; }
  }
  return changed;
}
function noNullUrls(obj) {
  if (!obj || typeof obj !== 'object') return obj;
  normalizeUrlNulls(obj, 0);
  return obj;
}

function userBrief(u) {
  if (!u) return null;
  return noNullUrls({ id: u.id, username: u.username, displayName: u.displayName, avatar: u.avatar || null,
    avatarUrl: u.avatar ? (fileMeta[u.avatar] ? fileUrl(u.avatar) : String(u.avatar)) : null,
    color: u.color || null, verified: u.verified === true });
}
function saveReports() { writeJson(path.join(DATA, 'reports.json'), reports); }
function saveSaved() { writeJson(path.join(DATA, 'saved.json'), savedPosts); }
function savePostNotifs() { writeJson(path.join(DATA, 'postnotif.json'), postNotifs); }

// ترقية المنشورات القديمة: اللايك الواحد بقى تفاعل من نوع like، وكل منشور ليه جمهور
function migratePosts() {
  let changed = false;
  for (const post of posts) {
    if (!post.audience || !['public', 'friends', 'close'].includes(post.audience)) { post.audience = 'public'; changed = true; }
    if (post.audienceInclude !== undefined && !Array.isArray(post.audienceInclude)) { post.audienceInclude = []; changed = true; }
    if (post.audienceExclude !== undefined && !Array.isArray(post.audienceExclude)) { post.audienceExclude = []; changed = true; }
    if (!post.reactions || typeof post.reactions !== 'object' || Array.isArray(post.reactions)) {
      const m = {};
      for (const uid of (Array.isArray(post.likes) ? post.likes : [])) m[uid] = 'like';
      post.reactions = m;
      changed = true;
    }
  }
  if (changed) savePosts();
}
// 4.143: نضّف صفوف الحالات المخزنة من نفس نوع الـ null، عشان أي عميل قديم يقراها كويس
function migrateStatusUrls() {
  let changed = false;
  for (const st of statuses) { if (normalizeUrlNulls(st, 0)) changed = true; }
  if (changed) saveStatuses();
}
// الحالة ممكن يكون معاها صوت (مزيكا/فويس) اختياري
function statusOut(st) {
  if (!st || typeof st !== 'object') return st;
  const out = Object.assign({}, st);
  const a = (out.audio && out.audio.id) ? out.audio : null;
  // 4.129: مزيكا الحالة — url موقّع جوه audio نفسه + عنوان وصورة غلاف اختيارية
  out.audio = a ? {
    id: a.id,
    url: fileUrl(a.id),
    durationMs: Number(a.durationMs) || 0,
    title: a.title || '',
    artworkUrl: a.artworkId ? fileUrl(a.artworkId) : null,
    name: a.name || '',
    mime: a.mime || '',
    size: Number(a.size) || 0
  } : null;
  out.audioUrl = a ? (fileUrl(a.id)) : (out.audioUrl || null);
  out.highlightedAt = st.highlightedAt || null;
  // 4.145: مكان كارت الصوت على الحالة. null = المكان والحجم الافتراضي القديم. بيطلع بس مع الحالات اللي فيها صوت.
  if (a || out.audioUrl) {
    const ap = st.audioPlacement;
    out.audioPlacement = (ap && typeof ap === 'object' && Number.isFinite(ap.x) && Number.isFinite(ap.y) && Number.isFinite(ap.scale))
      ? { x: ap.x, y: ap.y, scale: ap.scale } : null;
  }
  // 4.143: الحقول النصية جوه الحالة مالهاش null برضه
  out.text = (out.text === null || out.text === undefined) ? '' : String(out.text);
  if (out.file && typeof out.file === 'object') {
    out.file = Object.assign({}, out.file, { name: out.file.name || '', mime: out.file.mime || '' });
  }
  return noNullUrls(out);
}

// 4.146: أسماء محجوزة (مطابقة تامة بعد lowercase)
const RESERVED_USERNAMES = ['admin', 'administrator', 'support', 'help', 'topy', 'topyone', 'official', 'instinct', 'root', 'system', 'api', 'security'];
function activeStatuses() {
  const now = Date.now();
  // 4.146: الحالة اللي عليها highlightedAt بتفضل (مش بتنتهي ولا بتتمسح)
  const alive = statuses.filter((st) => st.highlightedAt || new Date(st.expiresAt).getTime() > now);
  if (alive.length !== statuses.length) { statuses = alive; saveStatuses(); }
  return alive;
}

function hashPassword(password, salt) {
  return crypto.scryptSync(password, salt, 64).toString('hex');
}
function newToken() { return crypto.randomBytes(24).toString('hex'); }
function newId() { return crypto.randomUUID(); }

// ---------------- Google Sign-In (server-side ID token check) ----------------
// The app never decides who the user is: it sends Google's signed ID token and
// we verify the signature against Google's published keys, the audience and the
// issuer here, on the server.
const GOOGLE_CLIENT_ID = process.env.GOOGLE_CLIENT_ID || '';
let googleCertCache = { at: 0, keys: {} };

async function googleCerts(force) {
  const fresh = Date.now() - googleCertCache.at < 3600 * 1000;
  if (!force && fresh && Object.keys(googleCertCache.keys).length) return googleCertCache.keys;
  const res = await fetch('https://www.googleapis.com/oauth2/v3/certs');
  const j = await res.json();
  const keys = {};
  for (const k of (j.keys || [])) {
    if (k.x5c && k.x5c[0]) {
      const b64 = String(k.x5c[0]);
      const lines = b64.match(/.{1,64}/g) || [b64];
      keys[k.kid] = '-----BEGIN CERTIFICATE-----\n' + lines.join('\n') + '\n-----END CERTIFICATE-----\n';
    } else if (k.kty === 'RSA' && k.n && k.e) {
      // Google's /oauth2/v3/certs now returns plain JWKs (n/e) with no x5c chain,
      // so build the RSA public key straight from the JWK. verify() takes either.
      keys[k.kid] = crypto.createPublicKey({ key: { kty: 'RSA', n: k.n, e: k.e }, format: 'jwk' });
    }
  }
  if (!Object.keys(keys).length) throw new Error('no_google_keys');
  googleCertCache = { at: Date.now(), keys };
  return keys;
}

async function verifyGoogleIdToken(idToken) {
  if (!GOOGLE_CLIENT_ID) return { error: 'google_not_configured' };
  const parts = String(idToken || '').split('.');
  if (parts.length !== 3) return { error: 'bad_token' };
  let header, payload;
  try {
    header = JSON.parse(Buffer.from(parts[0], 'base64url').toString('utf8'));
    payload = JSON.parse(Buffer.from(parts[1], 'base64url').toString('utf8'));
  } catch (e) { return { error: 'bad_token' }; }
  if (!header || header.alg !== 'RS256' || !header.kid) return { error: 'bad_alg' };
  let pem = (await googleCerts(false))[header.kid];
  if (!pem) pem = (await googleCerts(true))[header.kid];
  if (!pem) return { error: 'unknown_key' };
  const signed = parts[0] + '.' + parts[1];
  const okSig = crypto.createVerify('RSA-SHA256').update(signed).verify(pem, Buffer.from(parts[2], 'base64url'));
  if (!okSig) return { error: 'bad_signature' };
  const now = Math.floor(Date.now() / 1000);
  if (typeof payload.exp !== 'number' || payload.exp <= now) return { error: 'token_expired' };
  if (payload.iss !== 'https://accounts.google.com' && payload.iss !== 'accounts.google.com') return { error: 'bad_issuer' };
  const aud = Array.isArray(payload.aud) ? payload.aud : [payload.aud];
  if (aud.indexOf(GOOGLE_CLIENT_ID) < 0) return { error: 'bad_audience' };
  const verifiedEmail = payload.email_verified === true || payload.email_verified === 'true';
  if (!payload.email || !verifiedEmail) return { error: 'email_unverified' };
  return { payload };
}

function usernameFromEmail(email) {
  let base = String(email || '').split('@')[0].toLowerCase().replace(/[^a-z0-9_.]/g, '').slice(0, 20);
  if (base.length < 3) base = ('user' + base).slice(0, 20);
  let name = base, i = 1;
  while (users.some((u) => u.username === name)) { name = (base.slice(0, 20) + i).slice(0, 24); i++; }
  return name;
}

const COLORS = ['#7C5CFF', '#2BB7F5', '#F5725C', '#3ED598', '#F5B23E', '#E85CC0', '#5C8CF5', '#39C2C9'];
function pickColor(seed) {
  let h = 0;
  for (const ch of seed) h = (h * 31 + ch.charCodeAt(0)) % 997;
  return COLORS[h % COLORS.length];
}

// 4.127: الحضور وآخر ظهور — كل واحد بيتحكم في ظهوره بإعداد lastSeen بتاعه
function isOnline(uid) {
  const k = String(uid);
  if (eventSockets.has(k) && eventSockets.get(k).size > 0) return true;
  if (typeof callSockets !== 'undefined' && callSockets.has(k) && callSockets.get(k).size > 0) return true;
  return false;
}
function lastSeenVisibleTo(owner, viewer) {
  if (!owner) return null;
  if (viewer && String(viewer.id) === String(owner.id)) return owner.lastSeenAt || null;
  const mode = privacyOf(owner).lastSeen || 'everyone';
  if (mode === 'nobody') return null;
  if (mode === 'custom') return null;
  if (mode === 'contacts') return (viewer && hasDmWith(owner.id, viewer.id)) ? (owner.lastSeenAt || null) : null;
  return owner.lastSeenAt || null;
}
// 4.151: هل الظهور مسموح للشاهد؟ منفصل عن القيمة عشان حد لسه مفتحش يبان online:false مش مخفي خالص
function lastSeenAllowedTo(owner, viewer) {
  if (!owner) return false;
  if (viewer && String(viewer.id) === String(owner.id)) return true;
  const mode = privacyOf(owner).lastSeen || 'everyone';
  if (mode === 'nobody' || mode === 'custom') return false;
  if (mode === 'contacts') return !!(viewer && hasDmWith(owner.id, viewer.id));
  return true;
}
function touchLastSeen(u) {
  if (!u) return;
  const now = Date.now();
  const prev = u.lastSeenAt ? Date.parse(u.lastSeenAt) : 0;
  if (!prev || now - prev > 60000) {
    u.lastSeenAt = new Date(now).toISOString();
    try { saveUsers(); } catch (e) { }
  }
}
function emitPresence(uid) {
  const u = userById(uid);
  if (!u) return;
  const peers = new Set();
  for (const r of rooms) {
    const mem = (r.members || []).map(String);
    if (mem.indexOf(String(uid)) < 0) continue;
    for (const x of mem) if (String(x) !== String(uid)) peers.add(String(x));
  }
  for (const p of peers) {
    const viewer = userById(p);
    if (!viewer) continue;
    const allowed = lastSeenAllowedTo(u, viewer);
    const ls = allowed ? (u.lastSeenAt || null) : null;
    emitToUid(p, { t: 'presence', uid: String(uid), online: allowed ? isOnline(uid) : false, lastSeenAt: ls });
  }
}
function publicUser(u, viewer) {
  const showPhoto = photoVisibleTo(u, viewer);
  // 4.159: بيانات الملف الشخصي التفصيلية (النوع، المدينة، البلد، الشغل، التعليم، حالة العلاقة، اللينكات)
  // بقت محكومة بإعداد الخصوصية profileInfo زي البايو والصور بالظبط.
  const showInfo = privAllows(u, viewer, 'profileInfo');
  const out = {
    id: u.id, username: u.username, displayName: u.displayName, color: u.color,
    verified: u.verified === true,
    avatar: showPhoto ? (u.avatar || null) : null,
    avatarUrl: (showPhoto && u.avatar) ? (fileMeta[u.avatar] ? fileUrl(u.avatar) : String(u.avatar)) : null,
    phone: (viewer && viewer.id === u.id) ? (u.phone || null) : null,
    birthYear: (privAllows(u, viewer, 'birthday') && typeof u.birthYear === 'number') ? u.birthYear : null,
    birthday: privAllows(u, viewer, 'birthday') ? (u.birthday || null) : null,
    birthdayShowYear: u.birthdayShowYear !== false,
    relationshipSince: u.relationshipSince || null,
    family: Array.isArray(u.family) ? u.family : [],
    gender: showInfo ? (u.gender || null) : null, genderCustom: (showInfo && u.gender === 'other' && u.genderCustom) ? u.genderCustom : null, bio: privAllows(u, viewer, 'bio') ? (u.bio || null) : null,
    canSeeBio: privAllows(u, viewer, 'bio'),
    canSeePhotos: privAllows(u, viewer, 'photos'),
    canSeeInfo: showInfo,
    canAdd: privAllows(u, viewer, 'addMe'),
    canCall: privAllows(u, viewer, 'callMe'),
    category: u.category || null,
    city: showInfo ? (u.city || null) : null,
    hometown: showInfo ? (u.hometown || null) : null,
    country: showInfo ? (u.country || null) : null,
    relationshipStatus: showInfo ? (u.relationshipStatus || null) : null,
    relationshipStatusCode: showInfo ? (u.relationshipStatusCode || null) : null,
    work: showInfo && Array.isArray(u.work) ? u.work : [],
    education: showInfo && Array.isArray(u.education) ? u.education : [],
    hobbies: Array.isArray(u.hobbies) ? u.hobbies : [],
    interests: Array.isArray(u.interests) ? u.interests : [],
    links: showInfo && Array.isArray(u.links) ? u.links : [],
    cover: showPhoto ? (u.cover || null) : null,
    coverUrl: showPhoto && u.cover ? ((fileMeta[u.cover] ? fileUrl(u.cover) : String(u.cover))) : null,
    followersCount: followersOf(u.id).length,
    followingCount: Array.isArray(u.following) ? u.following.length : 0,
    // 4.155: following = أنا متابعه؟ (قبل كده كانت نسخة مكررة من followsMe، فالزر ما كانش يعرف حالته)
    following: !!(viewer && viewer.id !== u.id && Array.isArray(viewer.following) && viewer.following.indexOf(u.id) >= 0),
    mine: !!(viewer && viewer.id === u.id),
    followsMe: !!(viewer && viewer.id !== u.id && Array.isArray(u.following) && u.following.indexOf(viewer.id) >= 0),
    createdAt: u.createdAt,
    hasPassword: (viewer && viewer.id === u.id) ? !!u.hash : undefined
  };
  // 4.151: الحضور. لو إعداد lastSeen مخفي، الحقلين مش بيتبعتوا خالص (مش null) عشان التطبيق يخفي السطر
  if (lastSeenAllowedTo(u, viewer)) { out.lastSeenAt = u.lastSeenAt || null; out.online = isOnline(u.id); }
  return noNullUrls(out);
}

// قاعدة ظهور واحدة: { mode: everyone|custom|close|nobody, ids: [..], close: [..] }
function normVis(v, withClose) {
  const out = { mode: 'everyone', ids: [], close: [] };
  if (withClose) { out.exceptIds = []; out.allowReshare = true; }
  const allowed = withClose ? ['everyone', 'custom', 'close', 'nobody', 'except'] : ['everyone', 'custom', 'close', 'nobody'];
  const clean = (x) => (Array.isArray(x) ? x.filter((i) => typeof i === 'string').slice(0, 500) : []);
  if (typeof v === 'string') {
    const m = v === 'contacts' ? 'everyone' : v;
    out.mode = allowed.includes(m) ? m : 'everyone';
    if (out.mode === 'close' && !withClose) out.mode = 'custom';
    return out;
  }
  if (v && typeof v === 'object') {
    const m = String(v.mode || 'everyone');
    out.mode = allowed.includes(m) ? m : 'everyone';
    if (out.mode === 'close' && !withClose) out.mode = 'custom';
    out.ids = clean(v.ids);
    out.close = clean(v.close);
    if (withClose) {
      out.exceptIds = clean(v.exceptIds !== undefined ? v.exceptIds : v.ids);
      if (out.mode !== 'except') out.exceptIds = out.exceptIds.filter(() => false);
      out.allowReshare = v.allowReshare !== false;
    }
  }
  return out;
}

function privacyOf(u) {
  const cur = (u && u.privacy) || {};
  const ls = typeof cur.lastSeen === 'string' ? cur.lastSeen : 'everyone';
  return {
    lastSeen: (ls === 'nobody' || ls === 'custom' || ls === 'contacts') ? ls : 'everyone',
    profilePhoto: normVis(cur.profilePhoto, false),
    statusAudience: normVis(cur.statusAudience, true),
    readReceipts: cur.readReceipts !== false
  };
}

const PRIV_MODES = ['everyone', 'contacts', 'nobody'];
function cleanNames(x) {
  return Array.isArray(x) ? x.filter((s) => typeof s === 'string').map((s) => String(s).trim().toLowerCase()).filter(Boolean).slice(0, 200) : [];
}
function normPrivField(v) {
  if (typeof v === 'string') return { mode: PRIV_MODES.includes(v) ? v : 'everyone', allow: [], deny: [] };
  const o = (v && typeof v === 'object') ? v : {};
  const mode = PRIV_MODES.includes(String(o.mode)) ? String(o.mode) : 'everyone';
  return { mode: mode, allow: cleanNames(o.allow), deny: cleanNames(o.deny) };
}
function privacySettingsOf(u) {
  const p = (u && u.privacy) || {};
  return { bio: normPrivField(p.bio), photos: normPrivField(p.photos), addMe: normPrivField(p.addMe), callMe: normPrivField(p.callMe), birthday: normPrivField(p.birthday), profileInfo: normPrivField(p.profileInfo) };
}
function hasDmWith(ownerId, viewerId) {
  if (!ownerId || !viewerId) return false;
  return rooms.some((r) => r.kind === 'dm' && (r.members || []).includes(ownerId) && (r.members || []).includes(viewerId));
}
function privAllows(u, viewer, field) {
  if (!u) return false;
  if (viewer && viewer.id === u.id) return true;
  const st = privacySettingsOf(u)[field] || { mode: 'everyone', allow: [], deny: [] };
  const vname = viewer ? String(viewer.username || '').toLowerCase() : '';
  if (vname && st.deny.includes(vname)) return false;
  if (vname && st.allow.includes(vname)) return true;
  if (st.mode === 'everyone') return true;
  if (st.mode === 'nobody') return false;
  if (!viewer) return false;
  return hasDmWith(u.id, viewer.id);
}
function photoVisibleTo(owner, viewer) {
  if (!owner) return false;
  if (!privAllows(owner, viewer, 'photos')) return false;
  const p = privacyOf(owner).profilePhoto;
  if (viewer && viewer.id === owner.id) return true;
  if (p.mode === 'everyone') return true;
  if (p.mode === 'nobody') return false;
  if (!viewer) return false;
  return p.ids.includes(viewer.id);
}

function statusVisibleTo(owner, viewer) {
  if (!owner) return false;
  const p = privacyOf(owner).statusAudience;
  if (viewer && viewer.id === owner.id) return true;
  if (p.mode === 'everyone') return true;
  if (p.mode === 'nobody') return false;
  if (!viewer) return false;
  if (p.mode === 'close') return p.close.includes(viewer.id);
  if (p.mode === 'except') return !(p.exceptIds || []).includes(viewer.id);
  return p.ids.includes(viewer.id);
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
// ===== عدّاد المشاهدات (مشترك بين المنشورات والحالات والرسائل والفيديو بعدين) =====

function viewKey(type, id) { return String(type) + ':' + String(id); }

function viewCount(type, id) {
  const list = views[viewKey(type, id)];
  return list ? list.length : 0;
}

/** يسجل مشاهدة واحدة لكل مستخدم، ويرجع العدد بعد التسجيل */
function addView(type, id, uid) {
  if (!uid) return viewCount(type, id);
  const k = viewKey(type, id);
  const list = views[k] || (views[k] = []);
  if (list.some((v) => v.uid === uid)) return list.length;
  list.push({ uid: uid, at: new Date().toISOString() });
  saveViews();
  return list.length;
}

/** قائمة اللي شافوا (الأسماء بس، من غير أي بيانات تانية) */
function viewersOf(type, id) {
  const list = views[viewKey(type, id)] || [];
  let owner = null;
  if (type === 'status') { const st = statuses.find((x) => x.id === id); owner = st ? userById(st.uid) : null; }
  else if (type === 'post') { const po = posts.find((x) => x.id === id); owner = po ? userById(po.uid) : null; }
  const out = [];
  for (const v of list) {
    const u = userById(v.uid);
    if (!u) continue;
    const showPhoto = owner ? photoVisibleTo(u, owner) : true;
    out.push({
      id: u.id,
      uid: u.id,
      username: u.username || null,
      displayName: u.displayName || null,
      name: u.displayName || null,
      verified: u.verified === true,
      avatar: showPhoto ? (u.avatar || null) : null,
      avatarUrl: (showPhoto && u.avatar) ? (fileMeta[u.avatar] ? fileUrl(u.avatar) : String(u.avatar)) : null,
      color: u.color || null,
      viewedAt: v.at || null,
      at: v.at || null
    });
  }
  out.sort((a, b) => String(b.viewedAt || '').localeCompare(String(a.viewedAt || '')));
  return out;
}

// 4.163: صاحب الحالة مش مشاهد لنفسه — الاستثناء وقت القراءة، فالقديم اللي اتسجل برضه مش بيتحسب
function statusViewCount(st) {
  if (!st) return 0;
  const list = views[viewKey('status', st.id)] || [];
  let n = 0;
  for (const v of list) { if (String(v.uid) !== String(st.uid)) n++; }
  return n;
}
function statusViewersList(status) {
  const list = views[viewKey('status', status.id)] || [];
  const owner = userById(status.uid);
  const out = [];
  for (const v of list) {
    if (String(v.uid) === String(status.uid)) continue;
    const u = userById(v.uid);
    if (!u) continue;
    const showPhoto = photoVisibleTo(u, owner);
    out.push({
      id: u.id,
      uid: u.id,
      username: u.username || null,
      displayName: u.displayName || null,
      name: u.displayName || null,
      verified: u.verified === true,
      avatar: showPhoto ? (u.avatar || null) : null,
      avatarUrl: (showPhoto && u.avatar) ? (fileMeta[u.avatar] ? fileUrl(u.avatar) : String(u.avatar)) : null,
      color: u.color || null,
      viewedAt: v.at || null,
      at: v.at || null
    });
  }
  out.sort((a, b) => String(b.viewedAt || '').localeCompare(String(a.viewedAt || '')));
  return out;
}

/** كام عضو في الغرفة شاف الرسالة دي (غير صاحبها) */
function seenCountFor(room, msgId, ownerId) {
  let n = 0;
  for (const uid of (room.members || [])) {
    if (uid === ownerId) continue;
    const last = reads[uid] && reads[uid][room.id];
    if (last && last >= msgId) n++;
  }
  return n;
}

// ===== الصفحات =====
function cleanLinks(v) {
  const arr = Array.isArray(v) ? v : [];
  const out = [];
  for (const raw of arr) {
    const t = String(raw == null ? '' : raw).trim();
    if (!t) continue;
    out.push(t.slice(0, 300));
    if (out.length >= 5) break;
  }
  return out;
}

function cleanTextList(v, maxItems, maxLen) {
  const arr = Array.isArray(v) ? v : [];
  const out = [];
  for (const raw of arr) {
    const t = String(raw == null ? '' : raw).trim().slice(0, maxLen);
    if (!t) continue;
    if (out.indexOf(t) >= 0) continue;
    out.push(t);
    if (out.length >= maxItems) break;
  }
  return out;
}

// 4.111: date-only value, YYYY-MM-DD, null when not valid
function cleanDateOnly(v) {
  const s = String(v == null ? '' : v).trim();
  if (!/^\d{4}-\d{2}-\d{2}$/.test(s)) return null;
  const y = Number(s.slice(0, 4));
  const m = Number(s.slice(5, 7));
  const d = Number(s.slice(8, 10));
  const nowY = new Date().getFullYear();
  if (y < 1900 || y > nowY) return null;
  const dt = new Date(Date.UTC(y, m - 1, d));
  if (dt.getUTCFullYear() !== y || dt.getUTCMonth() !== m - 1 || dt.getUTCDate() !== d) return null;
  return s;
}
// 4.111: family list, uid kept only when the account exists
function cleanFamily(v) {
  if (!Array.isArray(v)) return null;
  const out = [];
  for (const raw of v) {
    if (!raw || typeof raw !== 'object') return null;
    const name = String(raw.name == null ? '' : raw.name).trim().slice(0, 60);
    if (!name) return null;
    const rec = { name: name, relation: String(raw.relation == null ? '' : raw.relation).trim().slice(0, 30) };
    const uid = String(raw.uid == null ? '' : raw.uid).trim();
    if (uid && userById(uid)) rec.uid = uid;
    out.push(rec);
    if (out.length >= 10) break;
  }
  return out;
}
// 4.112: relationship status is a fixed set - one stable code per option, Arabic stays the stored value
const REL_STATUSES = [
  { code: 'single', ar: 'أعزب' },
  { code: 'in_relationship', ar: 'مرتبط' },
  { code: 'engaged', ar: 'مخطوب' },
  { code: 'married', ar: 'متزوج' },
  { code: 'civil_marriage', ar: 'زواج مدني' },
  { code: 'domestic_partnership', ar: 'شراكة أسرية' },
  { code: 'open_relationship', ar: 'في علاقة مفتوحة' },
  { code: 'complicated', ar: 'علاقة معقدة' },
  { code: 'separated', ar: 'منفصل' },
  { code: 'divorced', ar: 'مطلق' },
  { code: 'widowed', ar: 'أرمل' }
];
// {code, ar} for a known option, null for empty, 'invalid' for an unknown code
function relStatusFromInput(v) {
  const s = String(v == null ? '' : v).trim();
  if (!s) return null;
  const byAr = REL_STATUSES.find((x) => x.ar === s);
  if (byAr) return { code: byAr.code, ar: byAr.ar };
  const low = s.toLowerCase();
  const byCode = REL_STATUSES.find((x) => x.code === low);
  if (byCode) return { code: byCode.code, ar: byCode.ar };
  // anything ASCII is treated as a code and must be one of the 11
  if (/^[A-Za-z_]+$/.test(s)) return 'invalid';
  // legacy free Arabic text from an older client: accepted as-is, no code
  return { code: null, ar: s.slice(0, 40) };
}
const EDU_TYPES = ['institute', 'school', 'university'];
const EDU_AR = { 'معهد': 'institute', 'مدرسة': 'school', 'جامعة': 'university' };
// array of education entries with an optional validated type, 'invalid' for a bad type
function cleanEducation(v) {
  if (!Array.isArray(v)) return 'invalid';
  const out = [];
  for (const raw of v) {
    if (!raw || typeof raw !== 'object') continue;
    const rec = {
      school: String(raw.school == null ? '' : raw.school).trim().slice(0, 80),
      degree: String(raw.degree == null ? '' : raw.degree).trim().slice(0, 80),
      from: String(raw.from == null ? '' : raw.from).trim().slice(0, 80),
      to: String(raw.to == null ? '' : raw.to).trim().slice(0, 80),
      type: ''
    };
    let t = String(raw.type == null ? '' : raw.type).trim().toLowerCase();
    if (EDU_AR[t]) t = EDU_AR[t];
    if (t) {
      if (EDU_TYPES.indexOf(t) < 0) return 'invalid';
      rec.type = t;
    }
    if (!rec.school && !rec.degree && !rec.from && !rec.to) continue;
    out.push(rec);
    if (out.length >= 10) break;
  }
  return out;
}
function cleanRecordList(v, fields, maxItems, maxLen) {
  const arr = Array.isArray(v) ? v : [];
  const out = [];
  for (const raw of arr) {
    if (!raw || typeof raw !== 'object') continue;
    const rec = {};
    let any = false;
    for (const f of fields) {
      const t = String(raw[f] == null ? '' : raw[f]).trim().slice(0, maxLen);
      rec[f] = t;
      if (t) any = true;
    }
    if (!any) continue;
    out.push(rec);
    if (out.length >= maxItems) break;
  }
  return out;
}

function pageFollowerCount(page) {
  return Array.isArray(page.followers) ? page.followers.length : 0;
}

function pagePayload(page, me) {
  const owner = userById(page.ownerUid);
  const mediaUrl = (v) => {
    if (!v) return null;
    if (fileMeta[v]) return fileUrl(v);
    return String(v);
  };
  const followers = Array.isArray(page.followers) ? page.followers : [];
  const out = {
    id: page.id,
    name: page.name,
    category: page.category || '',
    bio: page.bio || '',
    avatar: page.avatar || null,
    cover: page.cover || null,
    avatarUrl: mediaUrl(page.avatar),
    coverUrl: mediaUrl(page.cover),
    links: Array.isArray(page.links) ? page.links : [],
    ownerUid: page.ownerUid,
    ownerName: owner ? (owner.displayName || owner.username || '') : '',
    createdAt: page.createdAt,
    followerCount: followers.length,
    following: !!(me && followers.indexOf(me.id) >= 0),
    mine: !!(me && page.ownerUid === me.id),
    posts: posts.filter((x) => x && x.pageId === page.id).length
  };
  return noNullUrls(out);
}

function pageById(id) { return pages.find((x) => x.id === id) || null; }

function followingPagesOf(uid) {
  const out = [];
  for (const page of pages) {
    const f = Array.isArray(page.followers) ? page.followers : [];
    if (f.indexOf(uid) >= 0) out.push(page.id);
  }
  return out;
}

// ===== تفاعلات المنشور: سبعة أنواع =====
const REACTIONS = ['like', 'love', 'care', 'haha', 'wow', 'sad', 'angry'];
const REACTION_AR = { like: 'لايك', love: 'قلب', care: 'اهتمام', haha: 'ضحك', wow: 'مفاجأة', sad: 'حزين', angry: 'غاضب' };

function postAudience(post) {
  const a = String((post && post.audience) || 'public');
  return ['public', 'friends', 'close'].includes(a) ? a : 'public';
}

// ===== قوائم الجمهور بالاسم: مضمونين ومستثنيين (زي واتس) =====
const AUDIENCE_LIST_MAX = 200;

function audienceIds(post, key) {
  const list = (post && Array.isArray(post[key])) ? post[key] : [];
  const out = [];
  for (const v of list) {
    const id = String(v || '').trim();
    if (id && out.indexOf(id) < 0) out.push(id);
  }
  return out;
}

function cleanAudienceIds(raw, me) {
  if (!Array.isArray(raw)) return [];
  const out = [];
  for (const v of raw.slice(0, AUDIENCE_LIST_MAX)) {
    const id = String(v || '').trim();
    if (!id || id === me.id) continue;
    if (out.indexOf(id) >= 0) continue;
    if (!userById(id)) continue;
    out.push(id);
  }
  return out;
}

function reactionMap(post) {
  if (!post.reactions || typeof post.reactions !== 'object' || Array.isArray(post.reactions)) {
    post.reactions = {};
    for (const uid of (Array.isArray(post.likes) ? post.likes : [])) post.reactions[uid] = 'like';
  }
  return post.reactions;
}

// 4.151: ملخص المتفاعلين — آخر ٣ بترتيب reactionAt (الأحدث الأول)، مع احترام خصوصية الصورة والحجب.
// العدد الكامل بيفضل في likes، والقايمة دي للصور المتراكبة بس.
function postReactors(post, viewer) {
  try {
    const m = reactionMap(post);
    const at = (post.reactionAt && typeof post.reactionAt === 'object') ? post.reactionAt : {};
    const uids = Object.keys(m);
    uids.sort((a, b) => {
      const ta = Date.parse(at[a] || '') || 0;
      const tb = Date.parse(at[b] || '') || 0;
      return tb - ta;
    });
    const out = [];
    for (let i = 0; i < uids.length && out.length < 3; i += 1) {
      const ru = userById(uids[i]);
      if (!ru) continue;
      if (viewer && blockBetweenIds(viewer.id, ru.id)) continue;
      const showPhoto = photoVisibleTo(ru, viewer);
      out.push({
        id: ru.id,
        name: ru.displayName || ru.username || '',
        avatar: showPhoto ? (ru.avatar || null) : null,
        avatarUrl: (showPhoto && ru.avatar) ? (fileMeta[ru.avatar] ? fileUrl(ru.avatar) : String(ru.avatar)) : null,
        kind: String(m[uids[i]] || 'like')
      });
    }
    return out;
  } catch (e) { return []; }
}

function reactionCounts(post) {
  const m = reactionMap(post);
  const out = {};
  for (const k of REACTIONS) out[k] = 0;
  for (const uid of Object.keys(m)) {
    const t = String(m[uid] || 'like');
    out[t] = (out[t] || 0) + 1;
  }
  return out;
}

function myReactionOf(post, me) {
  if (!me) return null;
  const m = reactionMap(post);
  return m[me.id] || null;
}

// الأصدقاء = اللي بينك وبينهم محادثة خاصة، والأقربون = قايمة المقربين في الخصوصية
function friendIdsOf(uid) {
  const out = [];
  for (const r of rooms) {
    if (r.kind !== 'dm') continue;
    const ms = r.members || [];
    if (ms.indexOf(uid) < 0) continue;
    for (const o of ms) if (o !== uid && out.indexOf(o) < 0) out.push(o);
  }
  return out;
}

function closeIdsOf(uid) {
  const u = userById(uid);
  return u ? (privacyOf(u).statusAudience.close || []) : [];
}

// ===== الحظر =====
function blockedIds(u) {
  return (u && Array.isArray(u.blocked)) ? u.blocked.filter((x) => typeof x === 'string') : [];
}
function hasBlocked(u, otherId) {
  return blockedIds(u).indexOf(String(otherId)) >= 0;
}
function blockBetweenIds(aId, bId) {
  if (!aId || !bId || String(aId) === String(bId)) return false;
  const a = userById(aId);
  const b = userById(bId);
  return hasBlocked(a, bId) || hasBlocked(b, aId);
}

function postVisibleTo(post, me) {
  if (!post || !me) return false;
  if (post.uid === me.id) return true;
  if (blockBetweenIds(post.uid, me.id)) return false;
  if (audienceIds(post, 'audienceExclude').indexOf(me.id) >= 0) return false;
  if (audienceIds(post, 'audienceInclude').indexOf(me.id) >= 0) return true;
  const a = postAudience(post);
  if (a === 'public') return true;
  if (a === 'friends') return friendIdsOf(post.uid).indexOf(me.id) >= 0;
  if (a === 'close') return closeIdsOf(post.uid).indexOf(me.id) >= 0;
  return false;
}

function postUrl(post) { return PUBLIC_BASE + '/p/' + post.id; }

function postSavedBy(uid, postId) {
  const list = savedPosts[uid];
  return Array.isArray(list) ? list.indexOf(postId) >= 0 : false;
}

function createReport(type, targetId, me, body) {
  const dayAgo = Date.now() - 24 * 3600 * 1000;
  const dup = reports.find((r) => r.by === me.id && r.type === type && r.targetId === targetId && new Date(r.at).getTime() > dayAgo);
  if (dup) return dup;
  const rec = {
    id: newId(), by: me.id, type: String(type), targetId: String(targetId),
    postId: body && body.postId ? String(body.postId) : (type === 'post' ? String(targetId) : null),
    reason: String((body && (body.reason || body.why)) || '').slice(0, 200),
    note: String((body && body.note) || '').slice(0, 500),
    at: new Date().toISOString(), status: 'open'
  };
  reports.push(rec);
  if (reports.length > 5000) reports = reports.slice(-5000);
  saveReports();
  return rec;
}

// إشعارات المنشور: اللي مشغل الإشعارات على المنشور ده، وصاحب المنشور إلا لو قفلها
function notifyPostWatchers(post, actor, kind, extra) {
  try {
    if (!fcmServiceAccount()) return;
    const actorName = (actor && (actor.displayName || actor.username)) || 'TOPY One';
    const data = {
      postId: String(post.id),
      type: kind === 'comment' ? 'comment' : 'like',
      title: String(actorName + ' • منشور').slice(0, 120),
      body: String(kind === 'comment' ? ('علق: ' + String(extra || '').slice(0, 140)) : ('تفاعل: ' + (REACTION_AR[extra] || ''))).slice(0, 180)
    };
    const targets = [];
    for (const uid of Object.keys(postNotifs)) {
      const m = postNotifs[uid];
      if (m && m[post.id] === true && targets.indexOf(uid) < 0) targets.push(uid);
    }
    // صاحب المنشور بياخد إشعار التفاعل من pushInteraction، فمش بنبعتهوله تاني هنا
    for (const uid of targets) {
      if (uid === actor.id) continue;
      fcmSendToUser(uid, data).catch(() => { });
    }
  } catch (e) { }
}

function postPayload(post, me) {
  const u = userById(post.uid);
  const images = (post.images || []).map((fid) => {
    const fm = fileMeta[fid];
    return fm ? { id: fid, name: fm.name, mime: fm.mime, size: fm.size, url: fileUrl(fid) } : null;
  }).filter(Boolean);
  const list = views[viewKey('post', post.id)] || [];
  const out = {
    id: post.id,
    uid: post.uid,
    authorName: u ? u.displayName : '؟',
    authorVerified: !!(u && u.verified === true),
    authorAvatar: u ? (photoVisibleTo(u, me) ? (u.avatar || null) : null) : null,
    authorColor: u ? (u.color || null) : null,
    text: post.text || '',
    images: images,
    media: mediaPayload(post.media),
    createdAt: post.createdAt,
    views: list.length,
    canSeeBio: privAllows(u, me, 'bio'),
    canSeePhotos: privAllows(u, me, 'photos'),
    canAdd: privAllows(u, me, 'addMe'),
    canCall: privAllows(u, me, 'callMe'),
    viewedByMe: list.some((v) => v.uid === me.id),
    isSaved: postSavedBy(me.id, post.id),
    likes: Object.keys(reactionMap(post)).length,
    likedByMe: !!myReactionOf(post, me),
    // 4.151: آخر ٣ متفاعلين — إضافة بس، والعدد الكامل في likes
    reactors: postReactors(post, me),
    comments: (post.comments || []).length,
    shares: Number(post.shares) || 0,
    audience: postAudience(post),
    audienceIncludeCount: audienceIds(post, 'audienceInclude').length,
    audienceExcludeCount: audienceIds(post, 'audienceExclude').length,
    audienceInclude: post.uid === me.id ? audienceIds(post, 'audienceInclude') : undefined,
    audienceExclude: post.uid === me.id ? audienceIds(post, 'audienceExclude') : undefined,
    archivedAt: post.archivedAt || null,
    trashedAt: post.trashedAt || null,
    editedAt: post.editedAt || null,
    pageId: post.pageId || null,
    page: post.pageId ? (function () {
      const pg = pageById(post.pageId);
      return pg ? { id: pg.id, name: pg.name, avatar: pg.avatar || null, avatarUrl: pg.avatar ? ((fileMeta[pg.avatar] ? fileUrl(pg.avatar) : pg.avatar)) : null } : null;
    })() : null,
    reactions: reactionCounts(post),
    myReaction: myReactionOf(post, me),
    saved: postSavedBy(me.id, post.id),
    notify: !!((postNotifs[me.id] || {})[post.id]),
    url: postUrl(post),
    mine: post.uid === me.id
  };
  return noNullUrls(out);
}

function commentPayload(c, me, postUid) {
  const u = userById(c.uid);
  const isMine = !!(me && c.uid === me.id);
  const out = {
    id: c.id,
    uid: c.uid,
    name: u ? u.displayName : '؟',
    verified: !!(u && u.verified === true),
    avatar: u ? (u.avatar || null) : null,
    color: u ? (u.color || null) : null,
    type: c.audio ? 'voice' : 'text',
    text: c.text || '',
    audio: c.audio ? { id: c.audio.id, name: c.audio.name || '', mime: c.audio.mime || '', size: Number(c.audio.size) || 0, durationMs: Number(c.audio.durationMs) || 0 } : null,
    audioUrl: c.audio ? (fileUrl(c.audio.id)) : (c.audioUrl || null),
    durationMs: c.audio ? (Number(c.audio.durationMs) || 0) : 0,
    media: mediaPayload(c.media),
    createdAt: c.createdAt,
    mine: isMine,
    canDelete: !!(me && (isMine || postUid === me.id)),
    likeCount: Array.isArray(c.likes) ? c.likes.length : 0,
    likedByMe: !!(me && Array.isArray(c.likes) && c.likes.indexOf(me.id) >= 0)
  };
  return noNullUrls(out);
}

function commentsPayloadOf(post, me) {
  const list = (post.comments || []).filter((c) => !blockBetweenIds(c.uid, me.id)).slice().sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)));
  return { comments: list.map((c) => commentPayload(c, me, post.uid)), count: list.length };
}

function deletePostById(id) {
  const i = posts.findIndex((p) => p.id === id);
  if (i < 0) return false;
  posts.splice(i, 1);
  savePosts();
  const k = viewKey('post', id);
  if (views[k]) { delete views[k]; saveViews(); }
  let touched = false;
  for (const uid of Object.keys(savedPosts)) {
    const list = savedPosts[uid];
    if (Array.isArray(list) && list.indexOf(id) >= 0) { savedPosts[uid] = list.filter((x) => x !== id); touched = true; }
  }
  if (touched) saveSaved();
  for (const uid of Object.keys(postNotifs)) {
    if (postNotifs[uid] && postNotifs[uid][id] !== undefined) { delete postNotifs[uid][id]; touched = true; }
  }
  if (touched) savePostNotifs();
  return true;
}

// 4.126: تفاعلات الرسائل — {emoji, count, mine} لكل رسالة
function reactionsOf(m, me) {
  const map = (m && m.reactions && typeof m.reactions === 'object' && !Array.isArray(m.reactions)) ? m.reactions : {};
  const counts = {};
  for (const uid of Object.keys(map)) {
    const e = String(map[uid] || '');
    if (!e) continue;
    counts[e] = (counts[e] || 0) + 1;
  }
  return Object.keys(counts).map(function (e) { return { emoji: e, count: counts[e], mine: !!(me && map[me.id] === e) }; });
}
// 4.126: قائمة المثبّتات في الغرفة (نفس شكل pinned في room payload + pinnedAt)
function roomPinnedOf(room) {
  const pins = Array.isArray(room && room.pins) ? room.pins : [];
  const at = (room && room.pinAt && typeof room.pinAt === 'object') ? room.pinAt : {};
  return pins.map(function (mid) {
    const m = (roomIndex[room.id] || []).find(function (x) { return x.id === mid; });
    if (!m) return null;
    return {
      id: m.id,
      type: m.type,
      text: String(m.text || '').slice(0, 140),
      fileName: m.file ? m.file.name : null,
      senderName: (userById(m.uid) || {}).displayName || '',
      createdAt: m.createdAt,
      pinnedAt: at[String(mid)] || null
    };
  }).filter(Boolean);
}
function messagePayload(m, me) {
  const u = userById(m.uid);
  const extra = {};
  if (m.postId) {
    const sp = posts.find((x) => x.id === m.postId);
    if (sp) {
      const su = userById(sp.uid);
      extra.postAuthor = su ? su.displayName : '؟';
      extra.postText = String(sp.text || '').slice(0, 300);
      extra.postImages = (sp.images || []).length;
    }
  }
  if (m.replyTo) {
    const rm = (roomIndex[m.room] || []).find((x) => x.id === m.replyTo);
    if (rm) {
      const ru = userById(rm.uid);
      extra.reply = {
        id: rm.id,
        text: String(rm.text || '').slice(0, 140),
        type: rm.type,
        senderName: ru ? ru.displayName : ''
      };
    }
  }
  extra.starred = (Array.isArray(me.starred) ? me.starred : []).some((x) => x.room === m.room && x.id === m.id);
  const _dur = Number((m.file && m.file.durationMs) || (m.audio && m.audio.durationMs) || m.durationMs) || 0;
  const _wave = waveToText(m.wave) || waveToText(m.file && m.file.wave);
  return Object.assign({}, m, extra, {
    durationMs: _dur,
    wave: _wave,
    senderName: u ? u.displayName : '؟',
    senderVerified: !!(u && u.verified === true),
    senderColor: u ? u.color : '#888',
    senderAvatar: u ? (photoVisibleTo(u, me) ? (u.avatar || null) : null) : null,
    mine: m.uid === me.id,
    deleted: !!m.deleted,
    edited: !!m.editedAt,
    reactions: reactionsOf(m, me)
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
  roomIndex[roomId] = list.map((m) => ({ id: m.id, uid: m.uid, text: String(m.text || '').slice(0, 140), type: m.type }));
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
    'Access-Control-Allow-Origin': PUBLIC_BASE,
    'Vary': 'Origin',
    'Access-Control-Allow-Headers': 'Content-Type, Authorization, X-File-Name, X-Duration-Ms, X-Wave',
    'Access-Control-Allow-Methods': 'GET, POST, PATCH, DELETE, OPTIONS',
    'X-Content-Type-Options': 'nosniff',
    'X-Frame-Options': 'DENY',
    'Referrer-Policy': 'no-referrer',
    'Permissions-Policy': 'geolocation=(), microphone=(), camera=()',
    'Strict-Transport-Security': 'max-age=31536000; includeSubDomains'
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

function tokenOf(req, url) {
  let token = null;
  const h = req.headers['authorization'];
  if (h && h.startsWith('Bearer ')) token = h.slice(7).trim();
  if (!token && url && url.searchParams.get('t')) token = url.searchParams.get('t');
  return token || null;
}

// ===== 4.161: بريد SMTP من غير أي مكتبة (implicit TLS على 465، أو عادي لو MAIL_SMTP_SECURE=0) =====
const MAIL_FROM = String(process.env.MAIL_FROM || '').trim();
const MAIL_HOST = String(process.env.MAIL_SMTP_HOST || '').trim();
const MAIL_PORT = Number(process.env.MAIL_SMTP_PORT || 465) || 465;
const MAIL_USER = String(process.env.MAIL_SMTP_USER || '').trim();
const MAIL_PASS = String(process.env.MAIL_SMTP_PASS || '');
const MAIL_SECURE = String(process.env.MAIL_SMTP_SECURE || '1') !== '0';
const MAIL_READY = !!(MAIL_HOST && MAIL_USER && MAIL_PASS && MAIL_FROM);
function smtpSend(to, subject, text) {
  return new Promise((resolve) => {
    if (!MAIL_READY) return resolve({ ok: false, reason: 'mail_not_configured' });
    let sock = null;
    try {
      sock = MAIL_SECURE
        ? tls.connect({ host: MAIL_HOST, port: MAIL_PORT, servername: MAIL_HOST })
        : net.connect({ host: MAIL_HOST, port: MAIL_PORT });
    } catch (e) { return resolve({ ok: false, reason: 'connect_failed' }); }
    let buf = '', step = 0, finished = false;
    const finish = (ok, reason) => {
      if (finished) return;
      finished = true;
      try { sock.write('QUIT\r\n'); } catch (e) { }
      try { sock.end(); sock.destroy(); } catch (e) { }
      resolve({ ok: !!ok, reason: reason || null });
    };
    const timer = setTimeout(() => finish(false, 'timeout'), 20000);
    const send = (s) => { try { sock.write(s + '\r\n'); } catch (e) { } };
    const subj = '=?UTF-8?B?' + Buffer.from(String(subject), 'utf8').toString('base64') + '?=';
    const bodyB64 = Buffer.from(String(text), 'utf8').toString('base64').replace(/(.{76})/g, '$1\r\n');
    const payload = 'From: ' + MAIL_FROM + '\r\nTo: ' + to + '\r\nSubject: ' + subj +
      '\r\nMIME-Version: 1.0\r\nContent-Type: text/plain; charset=UTF-8\r\nContent-Transfer-Encoding: base64\r\n\r\n' +
      bodyB64 + '\r\n.';
    const stepFn = (code) => {
      if (step === 0 && code === 220) { send('EHLO topyone'); step = 1; return; }
      if (step === 1 && code === 250) { send('AUTH LOGIN'); step = 2; return; }
      if (step === 2 && code === 334) { send(Buffer.from(MAIL_USER, 'utf8').toString('base64')); step = 3; return; }
      if (step === 3 && code === 334) { send(Buffer.from(MAIL_PASS, 'utf8').toString('base64')); step = 4; return; }
      if (step === 4 && code === 235) { send('MAIL FROM:<' + MAIL_FROM + '>'); step = 5; return; }
      if (step === 5 && code === 250) { send('RCPT TO:<' + to + '>'); step = 6; return; }
      if (step === 6 && (code === 250 || code === 251)) { send('DATA'); step = 7; return; }
      if (step === 7 && code === 354) { send(payload); step = 8; return; }
      if (step === 8 && code === 250) { clearTimeout(timer); return finish(true); }
      if (code >= 400) { clearTimeout(timer); return finish(false, 'smtp_' + code); }
    };
    sock.on('data', (chunk) => {
      buf += chunk.toString('utf8');
      let i;
      while ((i = buf.indexOf('\r\n')) >= 0) {
        const line = buf.slice(0, i);
        buf = buf.slice(i + 2);
        if (line.length > 3 && line.charAt(3) === '-') continue;
        stepFn(parseInt(line.slice(0, 3), 10) || 0);
        if (finished) return;
      }
    });
    sock.on('error', () => { clearTimeout(timer); finish(false, 'socket_error'); });
    sock.on('close', () => { clearTimeout(timer); finish(false, 'closed'); });
  });
}
const MAIL_CODE_TTL_MS = 15 * 60 * 1000;
function mailCodeNew() { return String(Math.floor(100000 + Math.random() * 900000)); }
function mailCodeHash(uid, code) {
  return crypto.createHash('sha256').update('mailcode:' + String(uid) + ':' + String(code)).digest('hex');
}
function mailCodeState(rec, uid, code) {
  if (!rec || !rec.hash || !rec.at) return 'none';
  if (Date.now() - (Date.parse(rec.at) || 0) > MAIL_CODE_TTL_MS) return 'expired';
  if (Number(rec.tries || 0) >= 8) return 'too_many';
  const want = Buffer.from(rec.hash, 'utf8');
  const got = Buffer.from(mailCodeHash(uid, String(code || '')), 'utf8');
  if (want.length !== got.length) return 'bad';
  try { return crypto.timingSafeEqual(want, got) ? 'ok' : 'bad'; } catch (e) { return 'bad'; }
}
function validEmail(em) {
  return /^[^@\s]{1,64}@[^@\s]{1,190}\.[A-Za-z]{2,10}$/.test(em) && em.length <= 254;
}
// 4.158: ملكية الملف — تربط ملف أنت رافعه بس، مش ملف حد تاني بالـid
function fileOwnedBy(fid, me) {
  const fm = fileMeta[String(fid || '')];
  if (!fm || !me) return false;
  return String(fm.uploadedBy || '') === String(me.id);
}
// 4.157: عمر الجلسة — ٣٠ يوم من آخر استخدام
const SESSION_TTL_MS = 30 * 24 * 60 * 60 * 1000;
// 4.157: إلغاء كل جلسات المستخدم ما عدا الجلسة الحالية (بيتنادى لما كلمة السر تتغير)
function revokeOtherSessions(uid, keepToken) {
  let n = 0;
  for (const t of Object.keys(sessions)) {
    if (sessions[t] === uid && t !== keepToken) {
      delete sessions[t];
      if (sessionMeta[t]) delete sessionMeta[t];
      n++;
    }
  }
  if (n) { saveSessions(); saveSessionMeta(); }
  return n;
}
function authUser(req, url) {
  const token = tokenOf(req, url);
  if (!token) return null;
  const uid = sessions[token];
  if (!uid) return null;
  const meta = sessionMeta[token];
  if (meta) {
    // 4.157: ٣٠ يوم من غير استخدام = الجلسة انتهت، وبتتجدد مع كل استخدام
    const seen = Date.parse(meta.lastSeenAt || meta.createdAt || '') || 0;
    if (seen && Date.now() - seen > SESSION_TTL_MS) {
      delete sessions[token];
      delete sessionMeta[token];
      saveSessions();
      saveSessionMeta();
      return null;
    }
    const last = Date.parse(meta.lastSeenAt || '') || 0;
    if (!last || Date.now() - last > 60000) {
      meta.lastSeenAt = new Date().toISOString();
      saveSessionMeta();
    }
  }
  return users.find((u) => u.id === uid) || null;
}

function roomById(id) { return rooms.find((r) => r.id === id) || null; }
function userById(id) { return users.find((u) => u.id === id) || null; }

// ===== 4.173: إيقاف حساب مؤقت =====
// التاريخ في المستقبل = الحساب موقوف. لما يعدّي التاريخ بيرجع لوحده من غير أي تدخل.
function userSuspended(u) {
  if (!u || !u.suspendedUntil) return false;
  const t = Date.parse(u.suspendedUntil);
  return !!t && t > Date.now();
}
function suspendBody(u) {
  return { error: 'account_suspended', suspendedUntil: u.suspendedUntil || null, suspendedReason: u.suspendedReason || null };
}
function killSessionsOf(uid) {
  let n = 0;
  for (const t of Object.keys(sessions)) {
    if (sessions[t] === uid) { delete sessions[t]; if (sessionMeta[t]) delete sessionMeta[t]; n++; }
  }
  if (n) { saveSessions(); saveSessionMeta(); }
  return n;
}
function adminUserCounts() {
  const c = { posts: {}, comments: {}, statuses: {}, messages: {}, reportsOpen: {}, reportsTotal: {} };
  const bump = (m, k) => { const s = String(k || ''); if (!s) return; m[s] = (m[s] || 0) + 1; };
  for (const p of posts) { if (!p) continue; bump(c.posts, p.uid); if (Array.isArray(p.comments)) for (const cm of p.comments) if (cm) bump(c.comments, cm.uid); }
  for (const s of statuses) if (s) bump(c.statuses, s.uid);
  for (const rid of Object.keys(roomIndex)) { const list = roomIndex[rid] || []; for (const m of list) if (m) bump(c.messages, m.uid); }
  for (const r of reports) {
    if (!r) continue;
    const k = String(r.targetId || '');
    if (!k) continue;
    bump(c.reportsTotal, k);
    if ((r.status || 'open') === 'open') bump(c.reportsOpen, k);
  }
  return c;
}
function adminUserRow(u, c) {
  const uid = String(u.id);
  const g = (m) => (m && m[uid]) || 0;
  return {
    id: uid,
    username: u.username || '',
    displayName: u.displayName || u.username || '',
    verified: u.verified === true,
    avatarUrl: u.avatar ? (fileMeta[u.avatar] ? fileUrl(u.avatar) : String(u.avatar)) : null,
    createdAt: u.createdAt || null,
    lastSeenAt: u.lastSeenAt || null,
    suspended: userSuspended(u),
    suspendedUntil: u.suspendedUntil || null,
    suspendedReason: u.suspendedReason || null,
    isOwner: isAppOwner(u),
    posts: g(c.posts),
    comments: g(c.comments),
    statuses: g(c.statuses),
    messages: g(c.messages),
    reportsOpen: g(c.reportsOpen),
    reportsTotal: g(c.reportsTotal)
  };
}
function adminPostRow(post, repByPost) {
  const u = userById(post.uid);
  return {
    id: post.id,
    uid: String(post.uid || ''),
    authorName: u ? (u.displayName || u.username || '') : '',
    authorUsername: u ? (u.username || '') : '',
    text: String(post.text || '').slice(0, 400),
    images: Array.isArray(post.images) ? post.images.length : 0,
    comments: Array.isArray(post.comments) ? post.comments.length : 0,
    likes: Object.keys(reactionMap(post)).length,
    createdAt: post.createdAt || null,
    pageId: post.pageId || null,
    reports: (repByPost && repByPost[String(post.id)]) || 0
  };
}
function adminPostDetail(post) {
  const u = userById(post.uid);
  const imgs = (Array.isArray(post.images) ? post.images : []).filter((fid) => !!fileMeta[fid])
    .map((fid) => ({ id: String(fid), name: fileMeta[fid].name || '', mime: fileMeta[fid].mime || '', url: fileUrl(fid) }));
  const cmts = (Array.isArray(post.comments) ? post.comments : []).map((c) => {
    const cu = userById(c.uid);
    return {
      id: String(c.id),
      uid: String(c.uid || ''),
      name: cu ? (cu.displayName || cu.username || '') : '',
      username: cu ? (cu.username || '') : '',
      text: String(c.text || '').slice(0, 1000),
      createdAt: c.createdAt || null,
      likes: Array.isArray(c.likes) ? c.likes.length : 0,
      media: (Array.isArray(c.media) ? c.media : []).filter((fid) => !!fileMeta[fid])
        .map((fid) => ({ id: String(fid), name: fileMeta[fid].name || '', mime: fileMeta[fid].mime || '', url: fileUrl(fid) })),
      audioUrl: c.audioUrl || null
    };
  });
  return {
    id: post.id,
    uid: String(post.uid || ''),
    authorName: u ? (u.displayName || u.username || '') : '',
    authorUsername: u ? (u.username || '') : '',
    text: String(post.text || ''),
    images: imgs,
    createdAt: post.createdAt || null,
    likes: Object.keys(reactionMap(post)).length,
    commentsCount: cmts.length,
    pageId: post.pageId || null,
    comments: cmts
  };
}
function adminUserDetail(u) {
  const c = adminUserCounts();
  const row = adminUserRow(u, c);
  row.phone = u.phone || null;
  row.email = u.email || null;
  row.emailVerified = !!(u.emailVerified === true || (u.googleSub && u.email));
  row.google = !!u.googleSub;
  row.hasPassword = !!(u.hash && u.salt);
  row.twoFactor = userTotpEnabled(u);
  row.verifiedAt = u.verifiedAt || null;
  row.bio = u.bio || null;
  row.city = u.city || null;
  row.country = u.country || null;
  row.work = Array.isArray(u.work) ? u.work : [];
  row.education = Array.isArray(u.education) ? u.education : [];
  row.followers = (Array.isArray(u.followers) ? u.followers : []).length;
  row.following = (Array.isArray(u.following) ? u.following : []).length;
  row.suspendedAt = u.suspendedAt || null;
  row.suspendedBy = u.suspendedBy || null;
  row.sessions = Object.keys(sessions).filter((t) => sessions[t] === u.id).length;
  row.recentReports = reports.filter((r) => r && String(r.targetId || '') === String(u.id)).slice(-10).reverse()
    .map((r) => ({ id: r.id, type: r.type, status: r.status || 'open', at: r.at, reason: r.reason || '' }));
  return row;
}

// 4.127: رسالة نظام (إضافة/إزالة عضو) — type:"system" والعرض رمادي في التطبيق
function appendSystemMessage(room, actor, text) {
  const idx = roomIndex[room.id] || [];
  const id = idx.length ? idx[idx.length - 1].id + 1 : 1;
  const msg = { id: id, room: room.id, uid: actor.id, type: 'system', text: String(text || '').slice(0, 200), createdAt: new Date().toISOString() };
  appendMessage(room.id, msg);
  return msg;
}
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
  roomIndex[roomId].push({ id: msg.id, uid: msg.uid, text: String(msg.text || '').slice(0, 140), type: msg.type });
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

function markReceipt(roomId, uid, kind, id, at) {
  if (!id) return false;
  if (!receipts[roomId]) receipts[roomId] = {};
  if (!receipts[roomId][uid]) receipts[roomId][uid] = {};
  const cur = receipts[roomId][uid][kind];
  if (cur && Number(cur.id) >= Number(id)) return false;
  receipts[roomId][uid][kind] = { id: Number(id), at: at || new Date().toISOString() };
  return true;
}
function receiptStamp(room, m, me) {
  const out = { deliveredAt: null, readAt: null, deliveredCount: 0, readCount: 0 };
  if (!room || !m || !me || m.uid !== me.id) return out;
  const others = (room.members || []).filter((x) => x !== m.uid);
  let dAt = null, rAt = null, dN = 0, rN = 0;
  for (const uid of others) {
    const st = receipts[room.id] && receipts[room.id][uid];
    if (!st) continue;
    if (st.delivered && Number(st.delivered.id) >= Number(m.id)) { dN++; if (st.delivered.at && (!dAt || st.delivered.at < dAt)) dAt = st.delivered.at; }
    if (st.read && Number(st.read.id) >= Number(m.id)) { rN++; if (st.read.at && (!rAt || st.read.at < rAt)) rAt = st.read.at; }
  }
  out.deliveredAt = dAt; out.readAt = rAt; out.deliveredCount = dN; out.readCount = rN;
  return out;
}
function roomPayload(room, me) {
  const idx = roomIndex[room.id] || [];
  const lastRead = (reads[me.id] && reads[me.id][room.id]) || 0;
  let unread = 0;
  for (const m of idx) { if (m.id > lastRead && m.uid !== me.id) unread++; }
  const last = roomLast[room.id] || null;
  let title = room.name;
  let subtitle = room.description || '';
  let peer = null;
  if (room.kind === 'dm') {
    const other = (room.members || []).map(userById).find((u) => u && u.id !== me.id);
    title = other ? other.displayName : 'محادثة';
    subtitle = other ? '@' + other.username : '';
    if (other) {
      const showPeerPhoto = photoVisibleTo(other, me);
      peer = {
        id: other.id,
        uid: other.id,
        username: other.username || null,
        displayName: other.displayName || null,
        name: other.displayName || null,
        avatar: showPeerPhoto ? (other.avatar || null) : null,
        avatarUrl: (showPeerPhoto && other.avatar) ? (fileMeta[other.avatar] ? fileUrl(other.avatar) : String(other.avatar)) : null,
        color: other.color || null,
        verified: other.verified === true
      };
      // 4.151: نفس قاعدة الظهور في هيدر المحادثة
      if (lastSeenAllowedTo(other, me)) { peer.lastSeenAt = other.lastSeenAt || null; peer.online = isOnline(other.id); }
    }
  }
  const myPrefs = (room.prefs && room.prefs[me.id]) || {};
  const mutedForever = myPrefs.mutedForever === true;
  const mutedUntil = myPrefs.mutedUntil || null;
  const mutedNow = mutedForever || (!!mutedUntil && new Date(mutedUntil).getTime() > Date.now()) || (myPrefs.muted === true && !mutedUntil && !mutedForever);
  return {
    muted: mutedNow,
    mutedUntil: mutedUntil,
    mutedForever: mutedForever,
    archived: !!myPrefs.archived,
    hidden: !!myPrefs.hidden,
    id: room.id,
    kind: room.kind || 'room',
    name: room.name,
    title,
    description: room.description || '',
    subtitle,
    peer: peer,
    emoji: room.emoji || (room.kind === 'dm' ? '💬' : '📚'),
    cover: room.cover || null,
    code: room.kind === 'dm' ? null : (room.code || null),
    members: (room.members || []).length,
    joined: isMember(room, me),
    admin: isRoomAdmin(room, me),
    owner: room.createdBy,
    onlyAdmins: !!room.onlyAdmins,
    type: room.onlyAdmins ? 'channel' : 'group',
    joinMode: room.joinMode || 'open',
    banned: (room.bans || []).includes(me.id),
    requested: (room.requests || []).some((r) => r.uid === me.id),
    requestCount: isRoomAdmin(room, me) ? (room.requests || []).length : 0,
    pins: (room.pins || []).length,
    pinned: roomPinnedOf(room),
    createdBy: room.createdBy,
    createdAt: room.createdAt,
    lastId: idx.length ? idx[idx.length - 1].id : 0,
    unread,
    lastMessage: last ? {
      id: last.id,
      uid: last.uid,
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
    privacyEn: settings.privacyEn || '',
    maxUploadMb: MAX_UPLOAD_MB,
    maxUploadBytes: MAX_UPLOAD,
    // 4.181: إعدادات التطبيق — بتتقرأ من GET /api/settings بلا توكن
    app_description: String(settings.app_description || ''),
    app_language: settings.app_language === 'en' ? 'en' : 'ar',
    launch_message_title: String(settings.launch_message_title || ''),
    launch_message_body: String(settings.launch_message_body || ''),
    launch_message_allow_dont_show: settings.launch_message_allow_dont_show !== false,
    launch_message_dont_show_default: settings.launch_message_dont_show_default === true,
    confirm_exit: settings.confirm_exit === true,
    exit_message: String(settings.exit_message || ''),
    exit_notice_mode: ['off', 'default', 'custom'].indexOf(settings.exit_notice_mode) >= 0 ? settings.exit_notice_mode : 'off',
    exit_notice_body: String(settings.exit_notice_body || ''),
    keep_screen_on: settings.keep_screen_on === true,
    allow_screenshots: settings.allow_screenshots !== false,
    block_rooted: settings.block_rooted === true,
    inactivity_reminder_days: Math.max(0, Math.min(90, Math.floor(Number(settings.inactivity_reminder_days) || 0))),
    open_links_in_app: settings.open_links_in_app === true,
    show_notification_icon: settings.show_notification_icon !== false,
    theme_bg: String(settings.theme_bg || '').toUpperCase(),
    theme_bg_2: String(settings.theme_bg_2 || '').toUpperCase(),
    theme_icon: String(settings.theme_icon || '').toUpperCase(),
    theme_topbar_icon: String(settings.theme_topbar_icon || '').toUpperCase(),
    theme_tab_active: String(settings.theme_tab_active || '').toUpperCase(),
    theme_tab_inactive: String(settings.theme_tab_inactive || '').toUpperCase(),
    theme_divider: String(settings.theme_divider || '').toUpperCase(),
    theme_indicator: String(settings.theme_indicator || '').toUpperCase(),
    theme_indicator_style: settings.theme_indicator_style === 'none' ? 'none' : 'line',
    theme_menu_line: String(settings.theme_menu_line || '').toUpperCase()
  };
}

// ===== لوحة التحكم (Admin panel) =====
// ===== أدمن التطبيق: إحصاءات + بلاغات + حذف =====
function appStorageBytes() {
  let n = 0;
  for (const k of Object.keys(fileMeta)) {
    const fm = fileMeta[k];
    if (fm && fm.backend !== 'b2' && isFinite(Number(fm.size))) n += Number(fm.size);
  }
  return n;
}
// ===== 4.130: TURN — بيانات مؤقتة من المزوّد =====
// لو مفيش أي مفاتيح في env الدالة turnIceFor بترجع null والسيرفر بيرجع STUN بس (نفس سلوك 4.129 بالظبط).
const TURN_CF_BASE = String(process.env.TURN_CF_BASE || 'https://rtc.live.cloudflare.com').replace(/\/+$/, '');
const TURN_METERED_BASE = String(process.env.TURN_METERED_BASE || (process.env.METERED_DOMAIN ? ('https://' + String(process.env.METERED_DOMAIN).replace(/^https?:\/\//, '')) : 'https://global.relay.metered.ca')).replace(/\/+$/, '');
let turnCache = { ice: null, exp: 0, provider: '' };
let turnLastError = '';
function turnEnv(name) { return String(process.env[name] || '').trim(); }
function turnUrlsFromEnv() { return String(process.env.TURN_URL || '').split(',').map((s) => s.trim()).filter(Boolean); }
function turnProviderName() {
  if (turnEnv('TURN_CF_KEY_ID') && turnEnv('TURN_CF_API_TOKEN')) return 'cloudflare';
  if (turnEnv('METERED_API_KEY') || turnEnv('METERED_TURN_API_KEY')) return 'metered';
  if (turnUrlsFromEnv().length && turnEnv('TURN_SECRET')) return 'hmac';
  if (turnUrlsFromEnv().length && (turnEnv('TURN_USER') || turnEnv('TURN_USERNAME')) && (turnEnv('TURN_PASS') || turnEnv('TURN_CREDENTIAL'))) return 'static';
  return '';
}
function turnTtl() {
  const asked = Number(process.env.TURN_TTL_SECONDS) || 3600;
  return Math.max(60, Math.min(asked, 43200));
}
function normTurnIce(entry) {
  if (!entry || !entry.urls) return null;
  const urls = (Array.isArray(entry.urls) ? entry.urls : String(entry.urls).split(',')).map((s) => String(s).trim()).filter(Boolean);
  if (!urls.length) return null;
  const out = { urls: urls };
  if (entry.username) out.username = String(entry.username);
  if (entry.credential) out.credential = String(entry.credential);
  return out;
}
async function turnIceFor(meId) {
  const prov = turnProviderName();
  if (!prov) return null;
  const ttl = turnTtl();
  if (prov === 'hmac') {
    const exp = Math.floor(Date.now() / 1000) + ttl;
    const username = exp + ':' + meId;
    const credential = crypto.createHmac('sha1', turnEnv('TURN_SECRET')).update(username).digest('base64');
    return { provider: 'hmac', ttl: ttl, ice: { urls: turnUrlsFromEnv(), username: username, credential: credential } };
  }
  if (prov === 'static') {
    const username = turnEnv('TURN_USER') || turnEnv('TURN_USERNAME');
    const credential = turnEnv('TURN_PASS') || turnEnv('TURN_CREDENTIAL');
    return { provider: 'static', ttl: ttl, ice: { urls: turnUrlsFromEnv(), username: username, credential: credential } };
  }
  // مزوّدين بيرجعوا بيانات مؤقتة — بنكاش النتيجة لحد ما تنتهي
  const now = Date.now();
  if (turnCache.ice && turnCache.provider === prov && turnCache.exp > now + 120000) {
    return { provider: prov, ttl: Math.max(60, Math.floor((turnCache.exp - now) / 1000)), ice: turnCache.ice };
  }
  let ice = null;
  let lifeMs = 0;
  if (prov === 'cloudflare') {
    const r = await fetch(TURN_CF_BASE + '/v1/turn/keys/' + encodeURIComponent(turnEnv('TURN_CF_KEY_ID')) + '/credentials/generate', {
      method: 'POST',
      headers: { Authorization: 'Bearer ' + turnEnv('TURN_CF_API_TOKEN'), 'Content-Type': 'application/json' },
      body: JSON.stringify({ ttl: ttl })
    });
    if (!r.ok) throw new Error('cloudflare ' + r.status);
    const j = await r.json();
    const is = (j && j.iceServers) || null;
    ice = normTurnIce(Array.isArray(is) ? is[0] : is);
    lifeMs = ttl * 1000;
  } else {
    const r = await fetch(TURN_METERED_BASE + '/api/v1/turn/credentials?apiKey=' + encodeURIComponent(turnEnv('METERED_API_KEY') || turnEnv('METERED_TURN_API_KEY')), { headers: { Accept: 'application/json' } });
    if (!r.ok) throw new Error('metered ' + r.status);
    const j = await r.json();
    const list = Array.isArray(j) ? j : ((j && j.iceServers) || []);
    const entries = list.map(normTurnIce).filter((x) => x && x.username && x.urls.some((u) => /^turns?:/.test(u)));
    if (!entries.length) throw new Error('metered no-turn');
    const urls = [];
    for (const e of entries) for (const u of e.urls) if (/^turns?:/.test(u) && urls.indexOf(u) < 0) urls.push(u);
    ice = { urls: urls, username: entries[0].username, credential: entries[0].credential };
    lifeMs = Math.min(ttl, 3600) * 1000;
  }
  if (!ice) throw new Error('no-ice');
  turnCache = { ice: ice, exp: now + lifeMs, provider: prov };
  turnLastError = '';
  return { provider: prov, ttl: ttl, ice: ice };
}
function turnStatus() {
  return {
    provider: turnProviderName() || 'none',
    cached: !!turnCache.ice,
    exp: turnCache.exp ? new Date(turnCache.exp).toISOString() : null,
    lastError: turnLastError,
    openrelay: false
  };
}
// ===== 4.132: Gemini — المفتاح على السيرفر بس، ومفيش نص رسايل في أي لوج =====
const GEMINI_MODEL = String(process.env.GEMINI_MODEL || 'gemini-3.5-flash-lite');
const GEMINI_BASE = String(process.env.GEMINI_BASE || 'https://generativelanguage.googleapis.com').replace(/\/+$/, '');
function aiPrompt(task, text, lang) {
  const ar = String(lang).slice(0, 2) === 'ar';
  const where = ar ? 'Arabic' : ('the language with ISO code ' + lang);
  if (task === 'translate') return 'Translate the following text into ' + where + '. Reply with the translation only, no notes, no quotes.\n\n' + text;
  if (task === 'caption') return 'Write one short caption (max 12 words) for the following, in ' + where + '. At most two emoji. Reply with the caption only.\n\n' + text;
  return 'Summarize the following text in 3 to 5 short bullet points, in ' + where + '. Reply with the bullets only.\n\n' + text;
}
async function geminiGenerate(task, text, lang) {
  const t0 = Date.now();
  const ctrl = new AbortController();
  const timer = setTimeout(() => ctrl.abort(), 20000);
  try {
    const r = await fetch(GEMINI_BASE + '/v1beta/models/' + encodeURIComponent(GEMINI_MODEL) + ':generateContent', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json', 'x-goog-api-key': String(process.env.GEMINI_API_KEY || '') },
      body: JSON.stringify({
        contents: [{ role: 'user', parts: [{ text: aiPrompt(task, text, lang) }] }],
        generationConfig: { temperature: 0.4, maxOutputTokens: 512 }
      }),
      signal: ctrl.signal
    });
    let j = null;
    try { j = await r.json(); } catch (e) { j = null; }
    const errTxt = j && j.error ? String(j.error.status || '') + ' ' + String(j.error.message || '') : '';
    if (r.status === 429 || /RESOURCE_EXHAUSTED|quota/i.test(errTxt)) { const e = new Error('quota'); e.code = 'quota'; throw e; }
    if (!r.ok || !j) { const e = new Error('upstream ' + r.status); e.code = 'upstream'; throw e; }
    const cand = (j.candidates && j.candidates[0]) || null;
    const parts = (cand && cand.content && cand.content.parts) || [];
    const out = parts.map((x) => String((x && x.text) || '')).join('').trim();
    if (!out) { const e = new Error('empty'); e.code = 'empty'; throw e; }
    return { model: GEMINI_MODEL, text: out.slice(0, 4000), ms: Date.now() - t0 };
  } finally {
    clearTimeout(timer);
  }
}
// ===== 4.133: GIF — جيبي من السيرفر بس، والمفتاح مش بيطلع للتطبيق =====
const GIPHY_BASE = String(process.env.GIPHY_BASE || 'https://api.giphy.com').replace(/\/+$/, '');
const gifCache = new Map();
function gifNorm(it) {
  const im = (it && it.images) || {};
  const full = im.fixed_height || im.downsized || im.original || null;
  const prev = im.fixed_height_small || im.fixed_height_downsampled || full;
  if (!full || !full.url) return null;
  const w = Number(full.width) || 0;
  const h = Number(full.height) || 0;
  return {
    id: String((it && it.id) || ''),
    previewUrl: String((prev && prev.url) || full.url),
    url: String(full.url),
    w: w, h: h, width: w, height: h
  };
}
function gifSafeUrl(u) {
  const s = String(u || '').trim();
  if (!/^https:\/\//i.test(s)) return null;
  let host = '';
  try { host = new URL(s).hostname.toLowerCase(); } catch (e) { return null; }
  if (!/(^|\.)giphy\.com$/.test(host)) return null;
  return s.slice(0, 500);
}
async function gifSearch(q, limN) {
  const key = String(process.env.GIPHY_API_KEY || '').trim();
  const ck = (q ? 'q:' : 'trend:') + q.toLowerCase() + '|' + limN;
  const hit = gifCache.get(ck);
  const now = Date.now();
  if (hit && now - hit.at < 5 * 60 * 1000) return hit.items;
  const ctrl = new AbortController();
  const timer = setTimeout(() => ctrl.abort(), 12000);
  let j = null;
  try {
    const endpoint = q ? '/v1/gifs/search' : '/v1/gifs/trending';
    const qs = '?api_key=' + encodeURIComponent(key) + '&limit=' + limN + '&rating=pg-13&offset=0' + (q ? '&q=' + encodeURIComponent(q) : '');
    const r = await fetch(GIPHY_BASE + endpoint + qs, { headers: { Accept: 'application/json' }, signal: ctrl.signal });
    if (!r.ok) { const e = new Error('giphy ' + r.status); e.code = 'upstream'; throw e; }
    j = await r.json();
  } finally {
    clearTimeout(timer);
  }
  const arr = (j && Array.isArray(j.data)) ? j.data : [];
  const items = arr.map(gifNorm).filter(Boolean).slice(0, limN);
  if (gifCache.size > 200) gifCache.clear();
  gifCache.set(ck, { at: now, items: items });
  return items;
}
// ===== 4.135: نسخة احتياطية على Backblaze B2 — عمر ما بيقفش شغل لو B2 وقع =====
// Supabase هو التخزين الأساسي زي ما هو. B2 بيتاخد نسخة تانية، وبيبقى بديل للقراءة
// لو الملف الأصلي مش موجود. لو المتغيرات مش موجودة، كله بيتقفل ومفيش أي تأثير.
const B2_KEY_ID = String(process.env.B2_KEY_ID || '').trim();
const B2_APP_KEY = String(process.env.B2_APP_KEY || '').trim();
const B2_BUCKET = String(process.env.B2_BUCKET || 'topy-one-media').trim();
let B2_ENDPOINT = String(process.env.B2_ENDPOINT || 'https://s3.us-west-004.backblazeb2.com').replace(/\/+$/, '');
let B2_REGION = String(process.env.B2_REGION || (/([a-z]{2}-[a-z]+-\d{3})/.exec(B2_ENDPOINT) || [])[1] || 'us-west-004');
// 4.137: B2Endpoint الصح بييجي من authorize_account مش من تخمين المنطقة
const B2_API_BASE = String(process.env.B2_API_BASE || 'https://api.backblazeb2.com').replace(/\/+$/, '');
const B2_ON = !!(B2_KEY_ID && B2_APP_KEY && B2_BUCKET);
const B2_FREE_MB = Number(process.env.B2_FREE_MB || 10240);
const b2State = { pending: 0, backed: 0, failed: 0, lastError: '', lastAt: '', usage: null, usageAt: 0, selfTest: 'pending', authOk: false, authError: '', endpoint: '' };
const b2Queue = [];
let b2Busy = false;

function b2Sha256(buf) { return crypto.createHash('sha256').update(buf).digest('hex'); }
function b2Hmac(key, str) { return crypto.createHmac('sha256', key).update(str, 'utf8').digest(); }
function b2EncodePath(p) {
  return String(p).split('/').map(function (s) {
    return encodeURIComponent(s).replace(/[!'()*]/g, function (c) { return '%' + c.charCodeAt(0).toString(16).toUpperCase(); });
  }).join('/');
}
function b2SignedFetch(method, key, body, contentType, query) {
  const now = new Date();
  const amzDate = now.toISOString().replace(/[:-]|\.\d{3}/g, '');
  const dateStamp = amzDate.slice(0, 8);
  const payload = body ? Buffer.from(body) : Buffer.alloc(0);
  const payloadHash = b2Sha256(payload);
  const host = B2_ENDPOINT.replace(/^https?:\/\//, '');
  const canonUri = '/' + b2EncodePath(B2_BUCKET + (key ? '/' + key : ''));
  const canonQuery = query || '';
  const signHeaders = { host: host, 'x-amz-content-sha256': payloadHash, 'x-amz-date': amzDate };
  if (contentType) signHeaders['content-type'] = contentType;
  const signedList = Object.keys(signHeaders).sort();
  const canonHeaders = signedList.map(function (h) { return h + ':' + String(signHeaders[h]).trim() + '\n'; }).join('');
  const signedHeaders = signedList.join(';');
  const canonRequest = [method, canonUri, canonQuery, canonHeaders, signedHeaders, payloadHash].join('\n');
  const scope = dateStamp + '/' + B2_REGION + '/s3/aws4_request';
  const stringToSign = ['AWS4-HMAC-SHA256', amzDate, scope, b2Sha256(Buffer.from(canonRequest, 'utf8'))].join('\n');
  let k = b2Hmac('AWS4' + B2_APP_KEY, dateStamp);
  k = b2Hmac(k, B2_REGION); k = b2Hmac(k, 's3'); k = b2Hmac(k, 'aws4_request');
  const signature = crypto.createHmac('sha256', k).update(stringToSign, 'utf8').digest('hex');
  const sendHeaders = {};
  Object.keys(signHeaders).forEach(function (h) { if (h !== 'host') sendHeaders[h] = signHeaders[h]; });
  sendHeaders.authorization = 'AWS4-HMAC-SHA256 Credential=' + B2_KEY_ID + '/' + scope + ', SignedHeaders=' + signedHeaders + ', Signature=' + signature;
  const ctrl = new AbortController();
  const timer = setTimeout(function () { ctrl.abort(); }, 20000);
  const url = B2_ENDPOINT + canonUri + (canonQuery ? '?' + canonQuery : '');
  const init = { method: method, headers: sendHeaders, signal: ctrl.signal };
  if (method !== 'GET' && method !== 'HEAD') init.body = payload;
  return fetch(url, init).finally(function () { clearTimeout(timer); });
}
async function readStoredBuf(fm) {
  if (!fm || !fm.stored) return null;
  if (SB_ON) {
    const r = await fetch(SB_URL + '/storage/v1/object/' + SB_BUCKET + '/' + fm.stored, { headers: sbHeaders({}) });
    if (!r.ok) return null;
    return Buffer.from(await r.arrayBuffer());
  }
  try { return fs.readFileSync(path.join(UPLOADS, path.basename(String(fm.stored)))); } catch (e) { return null; }
}
function b2Enqueue(id) {
  if (!B2_ON) return;
  b2Queue.push(String(id));
  if (b2Queue.length > 500) b2Queue.shift();
  b2State.pending = b2Queue.length;
  b2Pump().catch(function () {});
}
async function b2Pump() {
  if (b2Busy || !B2_ON) return;
  b2Busy = true;
  try {
    while (b2Queue.length) {
      const id = b2Queue.shift();
      b2State.pending = b2Queue.length;
      const fm = fileMeta[id];
      if (!fm || fm.backend === 'b2' || (fm.b2 && fm.b2.key)) continue;
      const b2Key = 'media/' + id + (path.extname(fm.stored || '') || '');
      let ok = false; let lastErr = '';
      for (let attempt = 0; attempt < 3 && !ok; attempt++) {
        try {
          const buf = await readStoredBuf(fm);
          if (!buf) throw new Error('no source bytes');
          const r = await b2SignedFetch('PUT', b2Key, buf, fm.mime || 'application/octet-stream');
          if (!r.ok) throw new Error('b2 put ' + r.status);
          fm.b2 = { key: b2Key, at: new Date().toISOString(), size: buf.length };
          ok = true;
        } catch (e) {
          lastErr = String((e && e.message) || e);
          await new Promise(function (r) { setTimeout(r, 400 * (attempt + 1)); });
        }
      }
      b2State.lastAt = new Date().toISOString();
      if (ok) { b2State.backed++; saveFiles(); console.log('B2 backup ok fileId=' + id + ' bytes=' + (Number(fm.size) || 0)); }
      else { b2State.failed++; b2State.lastError = lastErr; console.log('B2 backup failed fileId=' + id + ' ' + lastErr); }
    }
  } finally { b2Busy = false; }
}
// 4.136: فحص ذاتي لـ B2 عند كل تشغيل — بيكتب ملف صغير ويقراه ويمسحه، عشان نتأكد
// إن المفتاح والـ bucket والمنطقة صح، من غير ما نلمس أي ملف حقيقي.
// 4.137: بنسأل B2 نفسه عن الـ S3 endpoint الصح للمفتاح ده. الشغل ده مش بيعتمد على
// المنطقة، فلو المفتاح غلط بيبان على طول، ولو المنطقة مختلفة بناخد الصح منها.
async function b2ResolveEndpoint() {
  if (!B2_ON) return;
  try {
    const auth = Buffer.from(B2_KEY_ID + ':' + B2_APP_KEY).toString('base64');
    const ctrl = new AbortController();
    const timer = setTimeout(function () { ctrl.abort(); }, 15000);
    const r = await fetch(B2_API_BASE + '/b2api/v3/b2_authorize_account', { headers: { Authorization: 'Basic ' + auth }, signal: ctrl.signal }).finally(function () { clearTimeout(timer); });
    let j = null;
    try { j = await r.json(); } catch (e) { j = null; }
    if (!r.ok) {
      b2State.authError = ((j && j.code) ? j.code + ': ' : '') + ((j && j.message) ? j.message : ('http ' + r.status));
      console.log('B2 authorize failed: ' + b2State.authError);
      return;
    }
    b2State.authOk = true;
    b2State.authError = '';
    const s3 = j && j.apiInfo && j.apiInfo.storageApi && j.apiInfo.storageApi.s3ApiUrl;
    if (s3) {
      B2_ENDPOINT = String(s3).replace(/\/+$/, '');
      const m = /s3\.([a-z]{2}-[a-z]+-\d{3})\./.exec(B2_ENDPOINT);
      if (m) B2_REGION = m[1];
      b2State.endpoint = B2_ENDPOINT;
      console.log('B2 authorize ok: s3=' + B2_ENDPOINT + ' region=' + B2_REGION);
    } else {
      console.log('B2 authorize ok: no s3ApiUrl in response, keeping ' + B2_ENDPOINT);
    }
  } catch (e) {
    b2State.authError = String((e && e.message) || e);
    console.log('B2 authorize error: ' + b2State.authError);
  }
}
async function b2SelfTest() {
  if (!B2_ON) return;
  const key = '_selftest/' + Date.now() + '.txt';
  const body = Buffer.from('topy-one b2 selftest ' + new Date().toISOString());
  try {
    const put = await b2SignedFetch('PUT', key, body, 'text/plain');
    if (!put.ok) {
      b2State.selfTest = 'put_' + put.status;
      b2State.lastError = 'selftest put ' + put.status;
      console.log('B2 selftest: PUT failed ' + put.status + ' region=' + B2_REGION + ' bucket=' + B2_BUCKET);
      try { console.log('B2 selftest body: ' + (await put.text()).slice(0, 300)); } catch (e2) {}
      return;
    }
    const get = await b2SignedFetch('GET', key, null, null);
    let gotLen = 0;
    if (get.ok) { try { gotLen = Buffer.from(await get.arrayBuffer()).length; } catch (e3) { gotLen = 0; } }
    const del = await b2SignedFetch('DELETE', key, null, null);
    b2State.selfTest = (get.ok && gotLen === body.length && del.ok) ? 'ok' : ('bad_' + (del.ok ? 'read' : 'delete'));
    if (b2State.selfTest === 'ok') b2State.lastError = '';
    console.log('B2 selftest: ' + b2State.selfTest + ' bucket=' + B2_BUCKET + ' region=' + B2_REGION + ' bytes=' + gotLen);
  } catch (e) {
    b2State.selfTest = 'error';
    b2State.lastError = String((e && e.message) || e);
    console.log('B2 selftest error: ' + b2State.lastError + ' region=' + B2_REGION + ' bucket=' + B2_BUCKET);
  }
}
async function b2Usage(force) {
  if (!B2_ON) return null;
  const now = Date.now();
  if (!force && b2State.usage && (now - b2State.usageAt) < 5 * 60 * 1000) return b2State.usage;
  let bytes = 0; let objects = 0; let token = ''; let pages = 0; let truncated = false;
  try {
    do {
      let q = 'list-type=2&max-keys=1000';
      if (token) q += '&continuation-token=' + encodeURIComponent(token);
      const r = await b2SignedFetch('GET', '', null, null, q);
      if (!r.ok) throw new Error('b2 list ' + r.status);
      const xml = await r.text();
      const keys = xml.match(/<Key>[\s\S]*?<\/Key>/g) || [];
      const sizes = xml.match(/<Size>\d+<\/Size>/g) || [];
      objects += keys.length;
      for (let i = 0; i < sizes.length; i++) bytes += Number(sizes[i].replace(/[^0-9]/g, '')) || 0;
      truncated = /<IsTruncated>true<\/IsTruncated>/.test(xml);
      const nt = /<NextContinuationToken>([^<]+)<\/NextContinuationToken>/.exec(xml);
      token = nt ? nt[1] : '';
      pages++;
    } while (truncated && token && pages < 20);
    b2State.usage = { objects: objects, bytes: bytes, truncated: truncated && pages >= 20 };
    b2State.usageAt = now;
    return b2State.usage;
  } catch (e) {
    b2State.lastError = String((e && e.message) || e);
    b2State.usage = { objects: objects, bytes: bytes, error: b2State.lastError };
    b2State.usageAt = now;
    return b2State.usage;
  }
}
async function serveFromB2(req, res, meta) {
  if (!B2_ON || !meta || !meta.b2 || !meta.b2.key) return false;
  try {
    const r = await b2SignedFetch('GET', meta.b2.key, null, null);
    if (!r.ok) return false;
    const buf = Buffer.from(await r.arrayBuffer());
    const base = {
      'Content-Type': safeServeMime(meta.mime),
      'X-Content-Type-Options': 'nosniff',
      'Content-Disposition': 'inline; filename="' + encodeURIComponent(meta.name) + '"',
      'Cache-Control': 'private, max-age=86400',
      'Accept-Ranges': 'bytes',
      'X-Backup-Source': 'b2'
    };
    const pr = parseRangeHeader(req.headers.range, buf.length);
    if (pr === 'invalid') { res.writeHead(416, { 'Content-Range': 'bytes */' + buf.length, 'Accept-Ranges': 'bytes' }); res.end(); return true; }
    if (pr) {
      const slice = buf.slice(pr.start, pr.end + 1);
      base['Content-Range'] = 'bytes ' + pr.start + '-' + pr.end + '/' + buf.length;
      base['Content-Length'] = slice.length;
      res.writeHead(206, base); res.end(slice); return true;
    }
    base['Content-Length'] = buf.length;
    res.writeHead(200, base); res.end(buf); return true;
  } catch (e) {
    b2State.lastError = String((e && e.message) || e);
    return false;
  }
}
function adminStatsPayload() {
  let comments = 0;
  for (const po of posts) if (po && Array.isArray(po.comments)) comments += po.comments.length;
  const bytes = appStorageBytes();
  return {
    ver: SERVER_VER,
    users: users.length,
    posts: posts.length,
    statuses: statuses.length,
    rooms: rooms.length,
    pages: pages.length,
    comments: comments,
    reportsOpen: reports.filter((r) => r && (r.status || 'open') === 'open').length,
    reportsTotal: reports.length,
    storageUsedBytes: bytes,
    storageUsedMb: Math.round((bytes / (1024 * 1024)) * 10) / 10,
    storage: SB_ON ? 'supabase' : 'local',
    // 4.124: الحقول التشغيلية اللي كانت مكشوفة في /api/health بقت هنا (أدمن فقط)
    filesAuth: FILES_AUTH_MODE,
    filesAnon: filesAnonCount,
    filesAnonLast: filesAnonLast,
    ownerConfigured: ADMIN_UIDS.length > 0,
    adminConfigured: adminIsSet(),
    pushV2: Object.keys(pushTokens).reduce(function (n, k) { return n + (pushTokens[k] || []).filter(function (x) { return (Number(x.pushVersion) || 1) >= 2; }).length; }, 0),
    setupGuard: (String(process.env.ADMIN_SETUP_KEY || '').trim() ? 'key_or_owner' : 'owner_only'),
    cleanup: cleanupSummary(),
    kvCrypt: KVC_ON ? 'on' : 'off',
    kvCryptRows: { enc: kvcEncRows, plain: kvcPlainRows, failed: kvcFailRows },
    kvCryptBackfill: kvcBackfill.state,
    kvKeys: SB_ON ? cache.size : 0,
    uploadQuotaMb: USER_STORAGE_MB > 0 ? USER_STORAGE_MB : null,
    storageLimitMb: APP_STORAGE_MB,
    storageLimitBytes: APP_STORAGE_BYTES,
    storageFreeMb: mbRound(Math.max(0, APP_STORAGE_BYTES - bytes)),
    storageFiles: Object.keys(fileMeta).filter(function (k) { return !!fileMeta[k]; }).length,
    maxUploadMb: MAX_UPLOAD_MB,
    b2: { on: B2_ON, bucket: B2_ON ? B2_BUCKET : '', backed: b2State.backed, pending: b2State.pending, failed: b2State.failed, lastError: b2State.lastError, lastAt: b2State.lastAt },
    turn: turnStatus()
  };
}
function adminUserBrief(uid) {
  if (!uid) return null;
  const u = userById(String(uid));
  if (!u) return { uid: String(uid), name: '', username: '', avatar: null, missing: true };
  return {
    uid: u.id,
    name: u.displayName || u.username || '',
    username: u.username || '',
    verified: u.verified === true,
    avatar: u.avatar ? (fileMeta[u.avatar] ? fileUrl(u.avatar) : String(u.avatar)) : null
  };
}
function adminReportPayload(r) {
  const post = r && r.postId ? posts.find((x) => x && x.id === r.postId) : null;
  const targetUser = (r && r.type === 'user') ? userById(String(r.targetId)) : null;
  const postAuthor = post ? userById(post.uid) : null;
  // 4.174: معاينة هدف البلاغ لما ما يكونش منشور — الحالة/الصفحة/الصورة
  const statusT = (r && r.type === 'status') ? statuses.find((x) => x && String(x.id) === String(r.targetId)) : null;
  const pageT = (r && r.type === 'page') ? pageById(String(r.targetId)) : null;
  const fileT = (r && r.type === 'image') ? fileMeta[String(r.targetId)] : null;
  const statusAuthor = statusT ? userById(statusT.uid) : null;
  return {
    id: r.id,
    type: r.type,
    status: r.status || 'open',
    at: r.at,
    reason: r.reason || '',
    note: r.note || '',
    targetId: r.targetId,
    resolvedAt: r.resolvedAt || null,
    reporter: adminUserBrief(r.by),
    target: {
      type: r.type,
      id: String(r.targetId),
      user: targetUser ? adminUserBrief(targetUser.id) : null,
      exists: (r.type === 'user') ? !!targetUser : true
    },
    post: post ? {
      id: post.id,
      text: String(post.text || '').slice(0, 500),
      imageUrl: (Array.isArray(post.images) && post.images.length && fileMeta[post.images[0]]) ? (fileUrl(post.images[0])) : null,
      images: (Array.isArray(post.images) ? post.images : []).filter((fid) => !!fileMeta[fid]).map((fid) => fileUrl(fid)),
      authorUid: post.uid,
      authorName: postAuthor ? (postAuthor.displayName || postAuthor.username || '') : '',
      url: postUrl(post),
      at: post.createdAt || null
    } : null,
    statusTarget: statusT ? {
      id: String(statusT.id),
      text: String(statusT.text || '').slice(0, 300),
      mediaUrl: (statusT.file && fileMeta[statusT.file]) ? fileUrl(statusT.file) : null,
      authorName: statusAuthor ? (statusAuthor.displayName || statusAuthor.username || '') : '',
      authorUid: statusT.uid ? String(statusT.uid) : '',
      at: statusT.createdAt || null
    } : null,
    pageTarget: pageT ? { id: String(pageT.id), name: String(pageT.name || ''), ownerUid: pageT.ownerUid ? String(pageT.ownerUid) : null, at: pageT.createdAt || null } : null,
    fileTarget: fileT ? { id: String(r.targetId), name: fileT.name || '', mime: fileT.mime || '', size: Number(fileT.size) || 0, url: fileUrl(String(r.targetId)) } : null
  };
}
async function adminPurgeUser(target) {
  const uid = target.id;
  const out = { posts: 0, statuses: 0, pages: 0, files: 0, messages: 0 };
  for (const room of rooms) {
    let list = [];
    try { list = messagesOf(room.id, 0, 1e9) || []; } catch (e) { list = []; }
    let touched = false;
    const next = list.map((m) => {
      if (!m || m.uid !== uid) return m;
      touched = true;
      out.messages++;
      return { id: m.id, uid: 'deleted', ts: m.ts, type: 'text', text: '[الحساب اتحذف]', deletedAccount: true };
    });
    if (touched) { try { rewriteMessages(room.id, next); } catch (e) { } }
    if (Array.isArray(room.members) && room.members.indexOf(uid) >= 0) room.members = room.members.filter((x) => x !== uid);
  }
  saveRooms();
  const myStatuses = statuses.filter((x) => x && x.uid === uid);
  for (const st of myStatuses) { const k = viewKey('status', st.id); if (views[k]) delete views[k]; }
  if (myStatuses.length) { statuses = statuses.filter((x) => !x || x.uid !== uid); saveStatuses(); saveViews(); out.statuses = myStatuses.length; }
  const myPosts = posts.filter((x) => x && x.uid === uid);
  for (const po of myPosts) { const k = viewKey('post', po.id); if (views[k]) delete views[k]; }
  if (myPosts.length) { posts = posts.filter((x) => !x || x.uid !== uid); savePosts(); saveViews(); out.posts = myPosts.length; }
  const myPages = pages.filter((x) => x && x.ownerUid === uid);
  if (myPages.length) {
    const pageIds = myPages.map((x) => x.id);
    pages = pages.filter((x) => !x || pageIds.indexOf(x.id) < 0);
    posts = posts.filter((x) => !x || !x.pageId || pageIds.indexOf(x.pageId) < 0);
    savePages(); savePosts(); out.pages = myPages.length;
  }
  let pageTouched = false;
  for (const page of pages) {
    if (Array.isArray(page.followers) && page.followers.indexOf(uid) >= 0) { page.followers = page.followers.filter((u) => u !== uid); pageTouched = true; }
  }
  if (pageTouched) savePages();
  if (savedPosts[uid]) { delete savedPosts[uid]; saveSaved(); }
  if (postNotifs[uid]) { delete postNotifs[uid]; savePostNotifs(); }
  if (notifs[uid]) { delete notifs[uid]; saveNotifs(); }
  if (pushTokens[uid]) { delete pushTokens[uid]; savePushTokens(); }
  const fids = Object.keys(fileMeta).filter((k) => fileMeta[k] && fileMeta[k].uploadedBy === uid);
  if (target.avatar && fids.indexOf(target.avatar) < 0) fids.push(target.avatar);
  for (const fid of fids) {
    const fm = fileMeta[fid] || {};
    try {
      if (fm.stored && SB_ON) {
        await fetch(SB_URL + '/storage/v1/object/' + SB_BUCKET + '/' + fm.stored, { method: 'DELETE', headers: sbHeaders({}) });
      } else {
        for (const f of fs.readdirSync(UPLOADS)) { if (f.indexOf(fid) === 0) { try { fs.unlinkSync(path.join(UPLOADS, f)); } catch (e) { } } }
      }
    } catch (e) { }
    delete fileMeta[fid];
  }
  if (fids.length) saveFiles();
  out.files = fids.length;
  for (const t of Object.keys(sessions)) { if (sessions[t] === uid) delete sessions[t]; }
  saveSessions();
  users = users.filter((u) => u.id !== uid);
  saveUsers();
  return out;
}
// إشعار "مشاركة": مرة واحدة لكل (مشارك + منشور) في دقيقتين
function notifyPostShare(post, actor, roomName) {
  try {
    if (!post || !actor || post.uid === actor.id) return;
    const list = notifListOf(post.uid);
    const now = Date.now();
    const dup = list.some((n) => n && n.type === 'share' && n.actorUid === actor.id && n.postId === post.id && (now - new Date(n.at).getTime()) < 120000);
    if (dup) return;
    const where = roomName ? (' في ' + roomName) : '';
    const text = ('شارك منشورك' + where).slice(0, 140);
    addNotif(post.uid, { type: 'share', actorUid: actor.id, postId: post.id, pageId: post.pageId || null, text: text });
    const actorName = actor.displayName || actor.username || 'TOPY One';
    pushInteraction(post.uid, 'share', { title: String(actorName + ' • مشاركة'), body: text, postId: post.id });
  } catch (e) { }
}

// دفعة FCM للتفاعلات بالشكل اللي التطبيق بيقراه: type = like | comment | share | follow
function pushInteraction(uid, kind, opts) {
  try {
    if (!uid) return;
    const o = opts || {};
    const data = {
      type: String(kind),
      title: String(o.title || 'TOPY One').slice(0, 120),
      body: String(o.body || '').slice(0, 180)
    };
    if (o.postId) data.postId = String(o.postId);
    if (o.userId) data.userId = String(o.userId);
    fcmSendToUser(uid, data).catch(() => { });
  } catch (e) { }
}

// ===== 4.162: التحقق بخطوتين للوحة التحكم (TOTP - RFC 6238، ٦ أرقام كل ٣٠ ثانية) =====
const B32 = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ234567';
const adminChallenges = new Map();
function b32Encode(buf) {
  let bits = 0, val = 0, out = '';
  for (const b of buf) {
    val = (val << 8) | b; bits += 8;
    while (bits >= 5) { out += B32[(val >>> (bits - 5)) & 31]; bits -= 5; }
  }
  if (bits > 0) out += B32[(val << (5 - bits)) & 31];
  return out;
}
function b32Decode(str) {
  const clean = String(str || '').toUpperCase().replace(/[^A-Z2-7]/g, '');
  let bits = 0, val = 0;
  const out = [];
  for (const ch of clean) {
    const i = B32.indexOf(ch);
    if (i < 0) continue;
    val = (val << 5) | i; bits += 5;
    if (bits >= 8) { out.push((val >>> (bits - 8)) & 255); bits -= 8; }
  }
  return Buffer.from(out);
}
function totpAt(secret, ms) {
  const key = b32Decode(secret);
  if (!key.length) return '';
  const counter = Math.floor((ms === undefined ? Date.now() : ms) / 30000);
  const buf = Buffer.alloc(8);
  buf.writeUInt32BE(Math.floor(counter / 4294967296), 0);
  buf.writeUInt32BE(counter % 4294967296, 4);
  const h = crypto.createHmac('sha1', key).update(buf).digest();
  const o = h[h.length - 1] & 15;
  const n = ((h[o] & 127) << 24) | ((h[o + 1] & 255) << 16) | ((h[o + 2] & 255) << 8) | (h[o + 3] & 255);
  return String(n % 1000000).padStart(6, '0');
}
function totpOk(secret, code) {
  const c = String(code || '').replace(/\D/g, '');
  if (!secret || c.length !== 6) return false;
  const now = Date.now();
  for (let d = -1; d <= 1; d++) {
    const want = totpAt(secret, now + d * 30000);
    if (want && want === c) return true;
  }
  return false;
}
function adminTotpEnabled() { return !!(settings.adminTotp && settings.adminTotp.secret); }
function recoveryHash(code) {
  return crypto.createHash('sha256').update('recovery:' + String(code || '').toUpperCase().replace(/[^A-Z0-9]/g, '')).digest('hex');
}
function recoveryCodesNew(n) {
  const out = [];
  for (let i = 0; i < n; i++) { const raw = b32Encode(crypto.randomBytes(5)); out.push(raw.slice(0, 5) + '-' + raw.slice(5)); }
  return out;
}
function recoveryLeftCount() {
  const list = Array.isArray(settings.adminRecovery) ? settings.adminRecovery : [];
  return list.filter((x) => x && !x.usedAt).length;
}
async function consumeRecoveryCode(code) {
  const c = String(code || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
  if (!c) return false;
  const h = recoveryHash(c);
  const list = Array.isArray(settings.adminRecovery) ? settings.adminRecovery : [];
  let hit = -1;
  for (let i = 0; i < list.length; i++) { if (list[i] && list[i].h === h && !list[i].usedAt) { hit = i; break; } }
  if (hit < 0) return false;
  const next = list.slice();
  next[hit] = { h: h, usedAt: new Date().toISOString() };
  await saveSettings(Object.assign({}, settings, { adminRecovery: next }));
  return true;
}

// ===== 4.167: التحقق بخطوتين على حساب المستخدم العادي =====
// نفس دوال TOTP بتاعة اللوحة، والسر بيتخزن على سجل المستخدم نفسه (اللي أصلاً في Supabase KV)
const userChallenges = new Map();
function userTotpEnabled(u) { return !!(u && u.userTotp && u.userTotp.secret); }
function userRecoveryLeft(u) {
  const list = (u && Array.isArray(u.userRecovery)) ? u.userRecovery : [];
  return list.filter((x) => x && !x.usedAt).length;
}
async function consumeUserRecovery(u, code) {
  const c = String(code || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
  if (!u || !c) return false;
  const h = recoveryHash(c);
  const list = Array.isArray(u.userRecovery) ? u.userRecovery : [];
  let hit = -1;
  for (let i = 0; i < list.length; i++) { if (list[i] && list[i].h === h && !list[i].usedAt) { hit = i; break; } }
  if (hit < 0) return false;
  list[hit] = { h: h, usedAt: new Date().toISOString() };
  u.userRecovery = list;
  saveUsers();
  return true;
}

const ADMIN_TTL = 12 * 60 * 60 * 1000;

function saveAdminSessions() { writeJson(path.join(DATA, 'adminsess.json'), adminSessions); }

function adminIsSet() { return !!(settings.adminHash && settings.adminHash.indexOf(':') > 0); }

function adminPasswordOk(password) {
  const raw = String(settings.adminHash || '');
  const i = raw.indexOf(':');
  if (i < 1) return false;
  return hashPassword(String(password || ''), raw.slice(0, i)) === raw.slice(i + 1);
}

async function setAdminPassword(password) {
  const salt = crypto.randomBytes(16).toString('hex');
  const next = Object.assign({}, settings, { adminHash: salt + ':' + hashPassword(String(password), salt) });
  await saveSettings(next);
}

function newAdminToken() {
  const t = crypto.randomBytes(24).toString('hex');
  adminSessions[t] = Date.now() + ADMIN_TTL;
  for (const k of Object.keys(adminSessions)) if (!(adminSessions[k] > Date.now())) delete adminSessions[k];
  saveAdminSessions();
  return t;
}

function adminTokenOf(req, url) {
  const h = req.headers['authorization'];
  if (h && h.startsWith('Bearer ')) return h.slice(7).trim();
  return url ? url.searchParams.get('at') : null;
}

function adminAuthed(req, url) {
  const t = adminTokenOf(req, url);
  if (!t) return false;
  const exp = adminSessions[t];
  return !!(exp && exp > Date.now());
}

function adminRoomsData() {
  return rooms.map((r) => ({
    id: r.id, kind: r.kind || 'room', name: r.name || '', emoji: r.emoji || '📚',
    description: r.description || '', code: r.code || '',
    members: (r.members || []).length, memberIds: (r.members || []).slice(),
    messages: (roomIndex[r.id] || []).length,
    createdBy: r.createdBy || null, createdAt: r.createdAt || null
  }));
}

function deleteRoomById(id) {
  const i = rooms.findIndex((r) => r.id === id);
  if (i < 0) return false;
  rooms.splice(i, 1);
  saveRooms();
  delete roomIndex[id];
  delete roomLast[id];
  for (const uid of Object.keys(reads)) {
    if (reads[uid] && Object.prototype.hasOwnProperty.call(reads[uid], id)) delete reads[uid][id];
  }
  saveReads();
  if (SB_ON) { cache.set('msgs:' + id, []); scheduleSave('msgs:' + id, []); }
  else { try { fs.unlinkSync(path.join(MSG_DIR, id + '.jsonl')); } catch (e) { } }
  return true;
}

function isGibberishMsg(t) {
  const s = String(t == null ? '' : t).trim();
  if (!s) return false;
  const chars = Array.from(s.replace(/[\s\p{P}\p{S}]/gu, ''));
  if (!chars.length || chars.length > 40) return false;
  const freq = new Map();
  for (const c of chars) freq.set(c, (freq.get(c) || 0) + 1);
  let top = 0;
  for (const v of freq.values()) if (v > top) top = v;
  return top >= 3 && top / chars.length >= 0.7;
}

function rewriteRoomMessages(roomId, list) {
  if (SB_ON) { cache.set('msgs:' + roomId, list); scheduleSave('msgs:' + roomId, list); }
  else {
    const f = path.join(MSG_DIR, roomId + '.jsonl');
    fs.writeFileSync(f, list.map((m) => JSON.stringify(m)).join('\n') + (list.length ? '\n' : ''));
  }
  roomIndex[roomId] = list.map((m) => ({ id: m.id, uid: m.uid, text: String(m.text || '').slice(0, 140), type: m.type }));
  roomLast[roomId] = list.length ? list[list.length - 1] : null;
}

function purgeNotifsForRoom(roomId) {
  let n = 0;
  for (const uid of Object.keys(notifs)) {
    const arr = notifs[uid];
    if (!Array.isArray(arr)) continue;
    const before = arr.length;
    notifs[uid] = arr.filter((x) => !(x && String(x.roomId || x.room || x.room_id || '') === String(roomId)));
    n += before - notifs[uid].length;
  }
  if (n) saveNotifs();
  return n;
}

function purgeUserNotifs(uid) {
  let n = 0;
  if (notifs[uid]) { n += notifs[uid].length; delete notifs[uid]; saveNotifs(); }
  for (const k of Object.keys(notifs)) {
    const arr = notifs[k];
    if (!Array.isArray(arr)) continue;
    const before = arr.length;
    notifs[k] = arr.filter((x) => !(x && (String(x.from || x.fromId || x.uid || '') === String(uid))));
    n += before - notifs[k].length;
  }
  saveNotifs();
  return n;
}

const ADMIN_PURGE_CODE =

function deleteMessageById(roomId, messageId) {
  const list = messagesOf(roomId, 0, 1000000).slice();
  const i = list.findIndex((m) => m.id === messageId);
  if (i < 0) return false;
  list.splice(i, 1);
  if (SB_ON) { cache.set('msgs:' + roomId, list); scheduleSave('msgs:' + roomId, list); }
  else {
    const f = path.join(MSG_DIR, roomId + '.jsonl');
    fs.writeFileSync(f, list.map((m) => JSON.stringify(m)).join('\n') + (list.length ? '\n' : ''));
  }
  roomIndex[roomId] = list.map((m) => ({ id: m.id, uid: m.uid, text: String(m.text || '').slice(0, 140), type: m.type }));
  roomLast[roomId] = list.length ? list[list.length - 1] : null;
  return true;
}

const ADMIN_HTML = `<!doctype html>
<html lang="ar" dir="rtl">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>لوحة تحكم TOPY One</title>
<style>
  :root{
    --bg:#0B0918; --panel:#171233; --panel2:#1E1840; --line:#2E2757;
    --text:#EDEAFB; --muted:#A79FD0; --primary:#7B3DFF; --accent:#35C2FF; --danger:#FF5C7A;
  }
  *{box-sizing:border-box}
  body{margin:0;background:var(--bg);color:var(--text);font-family:system-ui,-apple-system,"Segoe UI",Tahoma,sans-serif;line-height:1.7;font-size:15px}
  a{color:var(--accent)}
  .wrap{max-width:860px;margin:0 auto;padding:18px 16px 60px}
  header.top{display:flex;align-items:center;gap:12px;padding:14px 16px;background:var(--panel);border-bottom:1px solid var(--line);position:sticky;top:0;z-index:5}
  .logo{width:38px;height:38px;border-radius:12px;background:linear-gradient(135deg,var(--primary),var(--accent));display:flex;align-items:center;justify-content:center;font-weight:800;color:#fff;font-size:19px;flex:0 0 auto}
  .brand{font-weight:700;font-size:17px}
  .brand small{display:block;color:var(--muted);font-weight:400;font-size:12px}
  .card{background:var(--panel);border:1px solid var(--line);border-radius:18px;padding:18px;margin:14px 0}
  h1{font-size:20px;margin:0 0 4px}
  h2{font-size:16px;margin:0 0 12px}
  p.hint{color:var(--muted);font-size:13px;margin:6px 0 14px}
  label{display:block;font-size:13px;color:var(--muted);margin:12px 0 6px}
  input[type=text],input[type=password],input[type=color],textarea,select{
    width:100%;background:var(--panel2);border:1px solid var(--line);color:var(--text);
    border-radius:12px;padding:11px 12px;font-family:inherit;font-size:15px;outline:none
  }
  .pwwrap{position:relative}
  .pwwrap input{padding-left:44px}
  .pweye{position:absolute;left:8px;top:50%;transform:translateY(-50%);background:none;border:0;
    font-size:12px;cursor:pointer;color:var(--muted);padding:4px;line-height:1;font-family:inherit}
  input[type=color]{height:46px;padding:4px}
  textarea{min-height:110px;resize:vertical}
  .row{display:flex;gap:12px;flex-wrap:wrap}
  .row>*{flex:1 1 220px}
  button{font-family:inherit;font-size:15px;border:0;border-radius:12px;padding:11px 18px;cursor:pointer;background:var(--panel2);color:var(--text);border:1px solid var(--line)}
  button.primary{background:linear-gradient(135deg,var(--primary),var(--accent));color:#fff;font-weight:700;border:0}
  button.danger{background:#3A1730;color:var(--danger);border-color:#5A2444}
  button.small{padding:7px 12px;font-size:13px;border-radius:10px}
  .tabs{display:flex;gap:8px;flex-wrap:wrap;padding:4px 0 10px}
  .tabs button{white-space:nowrap;border-radius:999px;padding:9px 15px;font-size:14px;flex:0 0 auto}
  .tabs button.on{background:linear-gradient(135deg,var(--primary),var(--accent));color:#fff;font-weight:700;border:0}
  .item{background:var(--panel2);border:1px solid var(--line);border-radius:14px;padding:12px;margin:10px 0}
  .item .t{font-weight:700}
  .item .m{color:var(--muted);font-size:13px}
  .msg{background:var(--panel2);border:1px solid var(--line);border-radius:12px;padding:10px 12px;margin:8px 0}
  .msg .who{font-size:12px;color:var(--accent)}
  .msg .body{white-space:pre-wrap;word-break:break-word;margin:2px 0 6px}
  .flex{display:flex;gap:10px;align-items:center;justify-content:space-between;flex-wrap:wrap}
  .pill{font-size:12px;background:var(--panel2);border:1px solid var(--line);border-radius:999px;padding:4px 10px;color:var(--muted)}
  .swatch{width:100%;height:44px;border-radius:12px;border:1px solid var(--line)}
  .note{background:#12203A;border:1px solid #23406B;color:#B9D6FF;border-radius:14px;padding:12px;font-size:13px}
  .err{background:#3A1730;border:1px solid #5A2444;color:#FFB3C4;border-radius:14px;padding:12px;font-size:14px;margin:10px 0;display:none}
  .ok{background:#0F2A22;border:1px solid #1E5A46;color:#8CE8C2;border-radius:14px;padding:12px;font-size:14px;margin:10px 0;display:none}
  .hidden{display:none !important}
  .users{max-height:260px;overflow:auto}
</style>
</head>
<body>
<header class="top">
  <div class="logo">T</div>
  <div class="brand">لوحة تحكم TOPY One<small id="modeLine">جارٍ الاتصال…</small></div>
</header>

<div class="wrap">
  <div id="err" class="err"></div>
  <div id="ok" class="ok"></div>
  <!-- 4.169: جسم الصفحة ما يبقاش فاضي أبداً — بنحمّل بنشوفه من أول لحظة -->
  <div id="bootState" class="card">
    <h2>بيحمّل…</h2>
    <p class="hint">بنجيب حالة السيرفر. أول فتحة بعد فترة سكون ممكن تاخد من ٣٠ لـ ٦٠ ثانية على الخطة المجانية.</p>
  </div>

  <!-- تسجيل الدخول -->
  <div id="authScreen" class="card hidden">
    <h1 id="authTitle">دخول لوحة التحكم</h1>
    <p class="hint" id="authHint">اكتب كلمة السر الخاصة بلوحة التحكم.</p>
    <label>كلمة السر</label>
    <input id="pass1" type="password" autocomplete="current-password" placeholder="••••••••">
    <div id="otpExtra" class="hidden">
      <label>كود التحقق بخطوتين</label>
      <input id="otpCode" inputmode="numeric" autocomplete="one-time-code" placeholder="٦ أرقام من التطبيق، أو كود استرجاع">
    </div>
    <div id="setupExtra" class="hidden">
      <label>تأكيد كلمة السر</label>
      <input id="pass2" type="password" autocomplete="new-password" placeholder="••••••••">
      <p class="hint">٨ حروف على الأقل. احفظها في مكان آمن، مفيش استرجاع بكلمة سر تانية.</p>
      <label>مفتاح التهيئة (ADMIN_SETUP_KEY)</label>
      <input id="setupKey" type="password" autocomplete="off" placeholder="سيبها فاضية لو السيرفر مش بيطلبها">
    </div>
    <div style="margin-top:16px"><button class="primary" id="authBtn">دخول</button></div>
  </div>

  <!-- اللوحة -->
  <div id="panel" class="hidden">
    <div class="tabs">
      <button data-tab="overview" class="on">النظرة العامة</button>
      <button data-tab="brand">الهوية</button>
      <button data-tab="banner">البانر</button>
      <button data-tab="privacy">الخصوصية</button>
      <button data-tab="users">المستخدمون</button>
      <button data-tab="reports">البلاغات</button>
      <button data-tab="posts">المنشورات</button>
      <button data-tab="app">إعدادات التطبيق</button>
      <button data-tab="rooms">الغرف</button>
      <button data-tab="msgs">الرسائل</button>
      <button data-tab="security">الأمان</button>
    </div>

    <div class="card" id="tab-overview">
      <h2>النظرة العامة</h2>
      <p class="hint" id="dashVer">أرقام التطبيق دلوقتي.</p>
      <div id="dashGrid"></div>
      <div style="margin-top:16px" id="dashStorage"></div>
      <div style="margin-top:12px" id="dashB2"></div>
    </div>

    <div class="card hidden" id="tab-brand">
      <h2>هوية التطبيق</h2>
      <p class="hint">الاسم والألوان اللي التطبيق بيستخدمها. التطبيق بيقرأها أول ما يفتح.</p>
      <label>اسم التطبيق</label>
      <input id="appName" type="text" maxlength="30">
      <div class="row">
        <div>
          <label>اللون الأساسي</label>
          <input id="primaryColor" type="color">
          <div class="swatch" id="sw1" style="margin-top:8px"></div>
        </div>
        <div>
          <label>اللون الثاني</label>
          <input id="accentColor" type="color">
          <div class="swatch" id="sw2" style="margin-top:8px"></div>
        </div>
      </div>
      <div style="margin-top:16px"><button class="primary" id="saveBrand">حفظ الهوية</button></div>
    </div>

    <div class="card hidden" id="tab-banner">
      <h2>شريط الإعلانات</h2>
      <p class="hint">رسالة قصيرة تظهر أعلى شاشة الرئيسية في التطبيق (مثلاً: صيانة، محاضرة جديدة).</p>
      <label>نص البانر</label>
      <textarea id="banner" maxlength="200" placeholder="مثال: محاضرة الأحد اتأجلت للساعة ٦"></textarea>
      <label style="display:flex;gap:10px;align-items:center;color:var(--text)">
        <input id="bannerOn" type="checkbox" style="width:auto"> إظهار البانر في التطبيق
      </label>
      <div style="margin-top:16px"><button class="primary" id="saveBanner">حفظ البانر</button></div>
    </div>

    <div class="card hidden" id="tab-privacy">
      <h2>سياسة الخصوصية</h2>
      <p class="hint">النص ده بيظهر جوه التطبيق وفي صفحة المتجر. اكتبه عربي وإنجليزي.</p>
      <p class="hint" id="policyMeta">جارٍ قراءة حالة النشر…</p>
      <label>العربي</label>
      <textarea id="privacyAr" style="min-height:180px"></textarea>
      <label>English</label>
      <textarea id="privacyEn" dir="ltr" style="min-height:180px"></textarea>
      <div style="margin-top:16px;display:flex;gap:10px;flex-wrap:wrap">
        <button class="primary" id="savePrivacy">حفظ الخصوصية</button>
        <a class="hint" id="policyPreview" href="/api/legal/privacy" target="_blank" rel="noopener" style="align-self:center">معاينة اللي التطبيق بيقراه</a>
      </div>
      <p class="hint">الإصدار بيزيد لوحده بس لما النص يتغير فعلاً. الحفظ من غير تغيير مبيحركش الإصدار.</p>
    </div>

    <div class="card hidden" id="tab-users">
      <h2>المستخدمون</h2>
      <p class="hint">ابحث بالاسم أو باسم المستخدم، افتح الحساب، ووقّفه أو احذفه.</p>
      <label>بحث</label>
      <input id="userQ" type="text" placeholder="اسم أو اسم مستخدم" autocomplete="off">
      <div style="margin-top:10px;display:flex;gap:8px;flex-wrap:wrap">
        <button class="primary small" id="userSearch">بحث</button>
        <button class="small" id="userClear">مسح البحث</button>
      </div>
      <div id="userList" style="margin-top:14px"></div>
      <div id="userDetail" class="hidden" style="margin-top:16px"></div>
    </div>

    <div class="card hidden" id="tab-reports">
      <h2>البلاغات</h2>
      <p class="hint">كل بلاغ على منشور أو حساب أو حالة. من هنا تحله، أو تحذف المنشور أو التعليق أو الحالة اللي فيه.</p>
      <div id="repFilter" style="display:flex;gap:8px;flex-wrap:wrap;margin-bottom:12px">
        <button class="small" data-st="open">المفتوحة</button>
        <button class="small" data-st="resolved">المحلولة</button>
        <button class="small" data-st="all">الكل</button>
      </div>
      <div id="repList"></div>
      <div id="postDetail" class="hidden" style="margin-top:16px"></div>
    </div>

    <div class="card hidden" id="tab-posts">
      <h2>المنشورات</h2>
      <p class="hint">كل منشور في التطبيق. افتح أي منشور تشوف تعليقاته وتحذف اللي مش عاجبك.</p>
      <label>بحث</label>
      <input id="postQ" type="text" placeholder="كلام في المنشور أو اسم صاحبه" autocomplete="off">
      <div style="margin-top:10px"><button class="primary small" id="postSearch">بحث</button></div>
      <div id="postList" style="margin-top:14px"></div>
      <div id="postDetail2" class="hidden" style="margin-top:16px"></div>
    </div>

    <div class="card hidden" id="tab-app">
      <h2>إعدادات التطبيق</h2>
      <p class="hint">كل إعداد بيتحفظ لوحده من غير ما تعيد تحميل اللوحة. التطبيق بيقراها أول ما يفتح.</p>
      <div id="appSetList"></div>
    </div>

    <div class="card hidden" id="tab-rooms">
      <h2>الغرف والأعضاء</h2>
      <p class="hint">تعديل اسم الغرفة، حذف غرفة، أو إضافة/إزالة عضو.</p>
      <div id="roomList"></div>
    </div>

    <div class="card hidden" id="tab-msgs">
      <h2>الرسائل</h2>
      <p class="hint">اختار غرفة لعرض آخر الرسائل وحذف أي رسالة مخالفة.</p>
      <label>الغرفة</label>
      <select id="msgRoom"></select>
      <div id="msgList" style="margin-top:14px"></div>
    </div>

    <div class="card hidden" id="tab-security">
      <h2>الأمان</h2>
      <p class="hint">تغيير كلمة سر اللوحة، وتسجيل الخروج.</p>
      <label>كلمة سر جديدة</label>
      <input id="newPass" type="password" autocomplete="new-password">
      <div style="margin-top:14px;display:flex;gap:10px;flex-wrap:wrap">
        <button class="primary" id="savePass">تغيير كلمة السر</button>
        <button id="logoutBtn">تسجيل الخروج</button>
      </div>
      <div style="margin-top:22px;border-top:1px solid #1b2a3a;padding-top:16px">
        <h2 style="margin-top:0">التحقق بخطوتين</h2>
        <p class="hint" id="twoFaState">جارٍ القراءة…</p>
        <div id="twoFaSetup" class="hidden">
          <p class="hint">١) افتح تطبيق مصادقة (Google Authenticator أو Authy) وضيف الحساب بالسر ده، أو بالرابط:</p>
          <input id="twoFaSecret" readonly style="direction:ltr;font-family:monospace">
          <p class="hint" style="word-break:break-all"><a id="twoFaUri" href="#" style="direction:ltr">الرابط</a></p>
          <label>٢) اكتب الكود اللي ظهر في التطبيق</label>
          <input id="twoFaCode" inputmode="numeric" autocomplete="one-time-code" placeholder="٦ أرقام">
          <div style="margin-top:10px"><button class="primary" id="twoFaEnable">تشغيل التحقق بخطوتين</button></div>
        </div>
        <div style="margin-top:12px"><button id="twoFaStart">إعداد التحقق بخطوتين</button></div>
        <div id="twoFaCodes" class="hidden" style="margin-top:12px">
          <p class="hint">أكواد الاسترجاع — كل كود بيشتغل مرة واحدة. احفظهم بره الموبايل:</p>
          <pre id="twoFaCodeList" style="white-space:pre-wrap;font-family:monospace;direction:ltr"></pre>
        </div>
      </div>
    </div>
  </div>
</div>

<script>
(function(){
  var TOKEN_KEY = 'topyAdminToken';
  var token = localStorage.getItem(TOKEN_KEY) || '';
  var state = { needsSetup:false, authed:false, data:null, challenge:null };

  function $(id){ return document.getElementById(id); }
  function show(id, on){ $(id).classList.toggle('hidden', !on); }
  function err(m){ var e=$('err'); e.textContent=m; e.style.display='block'; setTimeout(function(){ e.style.display='none'; }, 6000); }
  function ok(m){ var e=$('ok'); e.textContent=m; e.style.display='block'; setTimeout(function(){ e.style.display='none'; }, 3500); }

  function api(path, opts){
    opts = opts || {};
    var headers = { 'Content-Type':'application/json' };
    if (token) headers['Authorization'] = 'Bearer ' + token;
    return fetch(path, {
      method: opts.method || 'GET',
      headers: headers,
      body: opts.body ? JSON.stringify(opts.body) : undefined
    }).then(function(r){
      return r.json().catch(function(){ return {}; }).then(function(j){
        if (!r.ok) { var e = new Error(j.error || ('http_' + r.status)); e.status = r.status; throw e; }
        return j;
      });
    });
  }

  function setMode(){
    var d = state.data;
    $('modeLine').textContent = d ? ('متصل · ' + (d.storage === 'supabase' ? 'البيانات في Supabase' : 'البيانات على السيرفر')) : 'جارٍ الاتصال…';
  }

  function bootMsg(title, hint, retry){
    var el = $('bootState');
    if (!el) return;
    el.innerHTML = '<h2>' + title + '</h2>' + (hint ? '<p class="hint">' + hint + '</p>' : '') +
      (retry ? '<div style="margin-top:12px"><button class="primary" id="bootRetry">حاول تاني</button></div>' : '');
    show('bootState', true);
    if (retry && $('bootRetry')) $('bootRetry').addEventListener('click', function(){ start(); });
  }
  function start(){
    bootMsg('بيحمّل…', 'بنجيب حالة السيرفر. أول فتحة بعد فترة سكون ممكن تاخد من ٣٠ لـ ٦٠ ثانية على الخطة المجانية.', false);
    var settled = false;
    var slow = setTimeout(function(){
      if (settled) return;
      bootMsg('السيرفر لسه بيصحى', 'مفيش رد في ١٥ ثانية. ده غالباً بداية باردة على الخطة المجانية، مش عطل. اضغط حاول تاني.', true);
      $('modeLine').textContent = 'مش متصل لسه';
    }, 15000);
    api('/api/admin/state').then(function(s){
      settled = true; clearTimeout(slow);
      show('bootState', false);
      state.needsSetup = s.needsSetup;
      state.authed = s.authed;
      $('modeLine').textContent = s.storage ? ('متصل · ' + (s.storage === 'supabase' ? 'البيانات في Supabase' : 'البيانات على السيرفر')) : 'متصل';
      if (!s.needsSetup && !s.authed) { show('authScreen', true); $('authTitle').textContent='دخول لوحة التحكم'; $('authHint').textContent='اكتب كلمة السر الخاصة بلوحة التحكم.'; show('setupExtra', false); }
      else if (s.needsSetup) { show('authScreen', true); $('authTitle').textContent='أول مرة: اعمل كلمة سر للوحة'; $('authHint').textContent='دي كلمة السر اللي هتدخل بيها لوحة التحكم من أي متصفح.'; show('setupExtra', true); $('authBtn').textContent='تعيين كلمة السر'; }
      else { enterPanel(); }
    }).catch(function(e){
      settled = true; clearTimeout(slow);
      $('modeLine').textContent = 'مش متصل';
      bootMsg('مش قادر أوصل للسيرفر', 'مفيش رد من السيرفر. اضغط حاول تاني بعد لحظة.', true);
      err('مش قادر أوصل للسيرفر: ' + e.message);
    });
  }

  function enterPanel(){
    show('authScreen', false); show('panel', true);
    loadData();
  }

  function loadData(){
    return api('/api/admin/data').then(function(d){
      state.data = d; setMode(); renderBrand(); renderBanner(); renderPrivacy(); renderRooms(); renderMsgRooms(); loadDashboard();
    }).catch(function(e){
      if (e.status === 401) { localStorage.removeItem(TOKEN_KEY); token=''; show('panel', false); show('authScreen', true); err('الجلسة انتهت، دخل تاني.'); }
      else err(e.message);
    });
  }

  function renderBrand(){
    var s = state.data.settings;
    $('appName').value = s.appName || '';
    $('primaryColor').value = s.primaryColor || '#7B3DFF';
    $('accentColor').value = s.accentColor || '#35C2FF';
    $('sw1').style.background = $('primaryColor').value;
    $('sw2').style.background = $('accentColor').value;
  }
  function renderBanner(){
    var s = state.data.settings;
    $('banner').value = s.banner || '';
    $('bannerOn').checked = !!s.bannerOn;
  }
  function renderPrivacy(){
    var s = state.data.settings;
    $('privacyAr').value = s.privacyAr || '';
    $('privacyEn').value = s.privacyEn || '';
  }

  function renderRooms(){
    var d = state.data, html = '';
    if (!d.rooms.length) html = '<p class="hint">مفيش غرف لحد الآن.</p>';
    d.rooms.forEach(function(r){
      html += '<div class="item">'
        + '<div class="flex"><div class="t">' + esc(r.name) + '</div>'
        + '<span class="pill">' + r.members + ' عضو · ' + r.messages + ' رسالة</span></div>'
        + '<div class="m">اتعملت ' + shortDate(r.createdAt) + ' · كود الدعوة: ' + esc(r.code || '—') + '</div>'
        + '<div style="margin-top:10px;display:flex;gap:8px;flex-wrap:wrap">'
        + '<button class="small" data-act="rename" data-id="' + r.id + '">تعديل الاسم</button>'
        + '<button class="small" data-act="members" data-id="' + r.id + '">الأعضاء</button>'
        + '<button class="small danger" data-act="delroom" data-id="' + r.id + '">حذف الغرفة</button>'
        + '</div>'
        + '<div class="users hidden" id="mem-' + r.id + '"></div>'
        + '</div>';
    });
    $('roomList').innerHTML = html;
    var btns = $('roomList').querySelectorAll('button[data-act]');
    for (var i=0;i<btns.length;i++){
      btns[i].addEventListener('click', onRoomAction);
    }
  }

  function onRoomAction(ev){
    var b = ev.currentTarget, id = b.getAttribute('data-id'), act = b.getAttribute('data-act');
    if (act === 'rename') {
      var room = findRoom(id);
      var name = prompt('اسم الغرفة الجديد:', room ? room.name : '');
      if (!name) return;
      api('/api/admin/room', { method:'POST', body:{ id:id, name:name } }).then(function(){ ok('تم تعديل الاسم'); loadData(); }).catch(function(e){ err(e.message); });
    } else if (act === 'delroom') {
      if (!confirm('حذف الغرفة وكل رسائلها؟ مش ممكن الرجوع.')) return;
      api('/api/admin/room', { method:'POST', body:{ id:id, delete:true } }).then(function(){ ok('اتحذفت الغرفة'); loadData(); }).catch(function(e){ err(e.message); });
    } else if (act === 'members') {
      toggleMembers(id);
    }
  }

  function toggleMembers(roomId){
    var box = $('mem-' + roomId);
    if (!box.classList.contains('hidden')) { box.classList.add('hidden'); return; }
    var room = findRoom(roomId);
    if (!room) return;
    var users = state.data.users, html = '<div class="m" style="margin:10px 0 6px">الأعضاء الحاليين</div>';
    if (!room.memberIds.length) html += '<div class="m">مفيش أعضاء.</div>';
    room.memberIds.forEach(function(uid){
      var u = userById(uid);
      html += '<div class="flex" style="padding:6px 0;border-bottom:1px solid var(--line)">'
        + '<span>' + esc(u ? (u.displayName + ' @' + u.username) : uid) + '</span>'
        + '<button class="small danger" data-mact="remove" data-room="' + roomId + '" data-user="' + uid + '">إزالة</button></div>';
    });
    var outside = users.filter(function(u){ return room.memberIds.indexOf(u.id) < 0; });
    if (outside.length) {
      html += '<div class="m" style="margin:12px 0 6px">إضافة عضو</div><select id="addsel-' + roomId + '">';
      outside.forEach(function(u){ html += '<option value="' + u.id + '">' + esc(u.displayName + ' @' + u.username) + '</option>'; });
      html += '</select><div style="margin-top:8px"><button class="small primary" data-mact="add" data-room="' + roomId + '">إضافة</button></div>';
    }
    box.innerHTML = html;
    box.classList.remove('hidden');
    var bs = box.querySelectorAll('button[data-mact]');
    for (var i=0;i<bs.length;i++){
      bs[i].addEventListener('click', function(ev){
        var btn = ev.currentTarget, roomId2 = btn.getAttribute('data-room'), act = btn.getAttribute('data-mact');
        var userId = act === 'add' ? $('addsel-' + roomId2).value : btn.getAttribute('data-user');
        api('/api/admin/member', { method:'POST', body:{ roomId:roomId2, userId:userId, action:act } })
          .then(function(){ ok('تم'); loadData(); }).catch(function(e){ err(e.message); });
      });
    }
  }

  function renderMsgRooms(){
    var sel = $('msgRoom'), cur = sel.value, html = '';
    state.data.rooms.forEach(function(r){ html += '<option value="' + r.id + '">' + esc(r.name) + '</option>'; });
    sel.innerHTML = html;
    if (cur) sel.value = cur;
    if (sel.value) loadMessages(sel.value);
  }

  function loadMessages(roomId){
    api('/api/admin/messages?roomId=' + encodeURIComponent(roomId)).then(function(d){
      var html = '';
      if (!d.messages.length) html = '<p class="hint">مفيش رسائل في الغرفة دي.</p>';
      d.messages.forEach(function(m){
        html += '<div class="msg"><div class="who">' + esc(m.senderName || '؟') + ' · ' + shortDate(m.createdAt) + '</div>'
          + '<div class="body">' + esc(m.text || (m.file ? ('ملف: ' + m.file.name) : '')) + '</div>'
          + '<button class="small danger" data-mid="' + m.id + '" data-room="' + roomId + '">حذف الرسالة</button></div>';
      });
      $('msgList').innerHTML = html;
      var bs = $('msgList').querySelectorAll('button[data-mid]');
      for (var i=0;i<bs.length;i++){
        bs[i].addEventListener('click', function(ev){
          var btn = ev.currentTarget;
          if (!confirm('حذف الرسالة دي؟')) return;
          api('/api/admin/message/delete', { method:'POST', body:{ roomId:btn.getAttribute('data-room'), messageId:Number(btn.getAttribute('data-mid')) } })
            .then(function(){ ok('اتحذفت الرسالة'); loadMessages(btn.getAttribute('data-room')); })
            .catch(function(e){ err(e.message); });
        });
      }
    }).catch(function(e){ err(e.message); });
  }

  // ===== 4.181: إعدادات التطبيق =====
  var APP_SETTINGS = [
    { key:'app_description', label:'وصف التطبيق', hint:'النص اللي بيظهر في «عن التطبيق».', type:'text', max:300 },
    { key:'launch_message_title', label:'عنوان رسالة الفتح', hint:'عنوان اختياري فوق الرسالة.', type:'text', max:120 },
    { key:'launch_message_body', label:'نص رسالة الفتح', hint:'لو سيبته فاضي مفيش رسالة خالص هتظهر، حتى لو فيه عنوان.', type:'text', max:500 },
    { key:'launch_message_allow_dont_show', label:'خيار «عدم العرض مرة أخرى»', hint:'يظهر مربع اختيار يخلي المستخدم يقفل الرسالة نهائي.', type:'bool' },
    { key:'launch_message_dont_show_default', label:'«عدم العرض» متعلّم من الأول', hint:'المربع يبدأ متعلّم لما الرسالة تظهر.', type:'bool' },
    { key:'confirm_exit', label:'تأكيد الخروج', hint:'لما يدوس رجوع، التطبيق يسأله إن كان متأكد إنه عايز يخرج.', type:'bool' },
    { key:'exit_message', label:'رسالة الخروج', hint:'نص سؤال الخروج. سيبها فاضية والنص الافتراضي هو اللي هيظهر.', type:'text', max:200 },
    { key:'exit_notice_mode', label:'رسالة الوداع عند إغلاق التطبيق', hint:'بتظهر مرة واحدة أول ما المستخدم يقفل التطبيق. «النص الافتراضي» جاي من التطبيق نفسه.', type:'select', options:[['off','مقفول'],['default','النص الافتراضي'],['custom','نص مخصص']] },
    { key:'exit_notice_body', label:'نص رسالة الوداع', hint:'بيتقرا بس لما تختار «نص مخصص». لو سيبته فاضي، الرسالة بتتعامل كمقفولة.', type:'text', max:500 },
    { key:'keep_screen_on', label:'إبقاء الشاشة مفتوحة', hint:'الشاشة ما تنطفئش والتطبيق مفتوح.', type:'bool' },
    { key:'allow_screenshots', label:'السماح بتصوير الشاشة', hint:'لو قفلتها، التطبيق يمنع أخذ سكرين شوت.', type:'bool' },
    { key:'block_rooted', label:'منع الأجهزة المعمولة روت', hint:'التطبيق يرفض يشتغل على جهاز فيه روت.', type:'bool' },
    { key:'inactivity_reminder_days', label:'تنبيه بعد كام يوم من غير استخدام', hint:'صفر يعني مقفول. من ٠ لـ ٩٠ يوم.', type:'int', min:0, max:90 },
    { key:'theme_bg', label:'لون الخلفية', hint:'الفاضي = لون التطبيق المدمج.', type:'color' },
    { key:'theme_icon', label:'لون الأيقونات', hint:'الفاضي = لون التطبيق المدمج.', type:'color' },
    { key:'theme_topbar_icon', label:'لون أيقونات الشريط العلوي', hint:'الفاضي = لون التطبيق المدمج.', type:'color' },
    { key:'theme_tab_active', label:'لون القسم المفتوح', hint:'الفاضي = لون التطبيق المدمج.', type:'color' },
    { key:'theme_tab_inactive', label:'لون الأقسام المقفولة', hint:'الفاضي = لون التطبيق المدمج.', type:'color' },
    { key:'theme_divider', label:'لون خط الفصل', hint:'الفاضي = مفيش خط فصل خالص.', type:'color', clearLabel:'لا تُظهر' },
    { key:'theme_indicator', label:'لون مؤشر القسم', hint:'الفاضي = لون التطبيق المدمج.', type:'color' },
    { key:'theme_indicator_style', label:'شكل مؤشر القسم', hint:'خط تحت القسم، أو من غير مؤشر.', type:'select', options:[['line','خط'],['none','من غير مؤشر']] },
    { key:'theme_menu_line', label:'لون خط القائمة', hint:'الفاضي = لون التطبيق المدمج.', type:'color' },
    { key:'open_links_in_app', label:'فتح الروابط داخل التطبيق', hint:'الروابط تفتح جوه التطبيق مش في المتصفح.', type:'bool' },
    { key:'show_notification_icon', label:'إظهار أيقونة الإشعارات', hint:'أيقونة صغيرة في شريط الحالة مع الإشعار.', type:'bool' }
  ];
  function renderAppSettings(){
    var s = state.data.settings || {};
    var html = '';
    APP_SETTINGS.forEach(function(it){
      html += '<div class="item" id="row-' + it.key + '">'
        + '<div class="t">' + esc(it.label) + '</div>'
        + '<div class="m" style="margin-bottom:8px">' + esc(it.hint) + '</div>';
      if (it.type === 'bool') {
        html += '<label style="display:flex;gap:10px;align-items:center;color:var(--text);margin:0">'
          + '<input id="in-' + it.key + '" type="checkbox" style="width:auto"' + (s[it.key] === true ? ' checked' : '') + '> '
          + '<span class="m">' + (s[it.key] === true ? 'مفتوح' : 'مقفول') + '</span></label>';
      } else if (it.type === 'select') {
        html += '<select id="in-' + it.key + '">';
        it.options.forEach(function(op){
          html += '<option value="' + esc(op[0]) + '"' + (String(s[it.key] || '') === op[0] ? ' selected' : '') + '>' + esc(op[1]) + '</option>';
        });
        html += '</select>';
      } else if (it.type === 'color') {
        var cv = String(s[it.key] || '');
        var pick = /^#([0-9A-F]{6}|[0-9A-F]{8})$/.test(cv) ? (cv.length === 9 ? '#' + cv.slice(3) : cv) : '#000000';
        html += '<div style="display:flex;gap:10px;align-items:center;flex-wrap:wrap">'
          + '<input id="cp-' + it.key + '" type="color" value="' + esc(pick) + '" style="width:58px;height:38px;padding:0;border-radius:8px">'
          + '<input id="in-' + it.key + '" type="text" maxlength="9" placeholder="افتراضي" value="' + esc(cv) + '" style="max-width:150px">'
          + '</div>';
      } else if (it.type === 'int') {
        html += '<input id="in-' + it.key + '" type="text" inputmode="numeric" value="' + esc(String(s[it.key] === undefined ? 0 : s[it.key])) + '">';
      } else {
        html += '<input id="in-' + it.key + '" type="text" maxlength="' + it.max + '" value="' + esc(String(s[it.key] || '')) + '">';
      }
      html += '<div style="margin-top:10px;display:flex;gap:10px;align-items:center;flex-wrap:wrap">'
        + '<button class="small primary" data-aset="' + esc(it.key) + '">حفظ</button>'
        + (it.type === 'color' ? '<button class="small" data-aclr="' + esc(it.key) + '">' + esc(it.clearLabel || 'امسح') + '</button>' : '')
        + '<span class="m" id="st-' + it.key + '"></span></div></div>';
    });
    $('appSetList').innerHTML = html;
    var bs = $('appSetList').querySelectorAll('button[data-aset]');
    for (var i=0;i<bs.length;i++) bs[i].addEventListener('click', onAppSettingSave);
    var cs = $('appSetList').querySelectorAll('button[data-aclr]');
    for (var j=0;j<cs.length;j++) cs[j].addEventListener('click', onAppSettingClear);
    var ps = $('appSetList').querySelectorAll('input[type=color]');
    for (var k=0;k<ps.length;k++) ps[k].addEventListener('input', function(ev){
      var kk = ev.currentTarget.id.slice(3);
      var tx = $('in-' + kk);
      if (tx) tx.value = String(ev.currentTarget.value).toUpperCase();
    });
  }
  function onAppSettingSave(ev){
    var key = ev.currentTarget.getAttribute('data-aset');
    var def = null;
    for (var i=0;i<APP_SETTINGS.length;i++) if (APP_SETTINGS[i].key === key) def = APP_SETTINGS[i];
    if (!def) return;
    var el = $('in-' + key);
    var value;
    if (def.type === 'bool') value = el.checked === true;
    else if (def.type === 'color') {
      var rawC = String(el.value || '').trim();
      if (rawC !== '' && !/^#([0-9a-fA-F]{6}|[0-9a-fA-F]{8})$/.test(rawC)) { appSetStatus(key, 'اللون لازم يكون زي ‎#7B3DFF', true); return; }
      value = rawC === '' ? '' : rawC.toUpperCase();
    }
    else if (def.type === 'int') {
      var raw = String(el.value || '').trim();
      if (!/^[0-9]+$/.test(raw)) { appSetStatus(key, 'اكتب رقم من ٠ لـ ٩٠', true); return; }
      value = parseInt(raw, 10);
      if (value < def.min || value > def.max) { appSetStatus(key, 'من ٠ لـ ٩٠ بس', true); return; }
    } else value = String(el.value || '');
    var body = {};
    body[key] = value;
    appSetStatus(key, 'بيتحفظ…', false);
    api('/api/admin/settings', { method:'POST', body:body }).then(function(d){
      state.data.settings = d.settings;
      if (key.indexOf('launch_message_') === 0 || key.indexOf('exit_notice_') === 0 || key.indexOf('theme_') === 0) { renderAppSettings(); appSetStatus(key, 'اتحفظ', false); return; }
      if (def.type === 'bool') {
        var lbl = el.parentNode.querySelector('span.m');
        if (lbl) lbl.textContent = value ? 'مفتوح' : 'مقفول';
      }
      appSetStatus(key, 'اتحفظ', false);
    }).catch(function(e){
      if (e.message === 'bad_setting' || e.message === 'bad_boolean' || e.message === 'bad_integer' || e.message === 'bad_value') appSetStatus(key, 'القيمة دي مش مقبولة', true);
      else if (e.status === 429) appSetStatus(key, 'محاولات كتير، استنى دقيقة', true);
      else appSetStatus(key, e.message, true);
    });
  }
  function onAppSettingClear(ev){
    var key = ev.currentTarget.getAttribute('data-aclr');
    var body = {};
    body[key] = '';
    appSetStatus(key, 'بيتمسح…', false);
    api('/api/admin/settings', { method:'POST', body:body }).then(function(d){
      state.data.settings = d.settings;
      renderAppSettings();
      appSetStatus(key, 'اتمسح', false);
    }).catch(function(e){
      appSetStatus(key, e.message, true);
    });
  }
  function appSetStatus(key, text, isErr){
    var el = $('st-' + key);
    if (!el) return;
    el.textContent = text;
    el.style.color = isErr ? 'var(--danger)' : 'var(--accent)';
  }

  // ===== 4.175: النظرة العامة =====
  function dashTile(label, value, hint){
    return '<div class="item" style="margin:0">'
      + '<div class="m">' + esc(label) + '</div>'
      + '<div class="t" style="font-size:22px">' + esc(String(value)) + '</div>'
      + (hint ? '<div class="m">' + esc(hint) + '</div>' : '')
      + '</div>';
  }
  function dashBar(pct){
    var p = Math.max(0, Math.min(100, Number(pct) || 0));
    return '<div style="height:10px;background:var(--panel2);border:1px solid var(--line);border-radius:999px;overflow:hidden;margin-top:8px">'
      + '<div style="height:100%;width:' + p + '%;background:linear-gradient(135deg,var(--primary),var(--accent))"></div></div>';
  }
  function loadDashboard(){
    $('dashGrid').innerHTML = '<p class="hint">بيحمّل…</p>';
    api('/api/admin/stats').then(function(d){
      var s = d.stats;
      $('dashGrid').innerHTML = '<div style="display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px">'
        + dashTile('المستخدمون', s.users, '')
        + dashTile('المنشورات', s.posts, '')
        + dashTile('الحالات', s.statuses, '')
        + dashTile('الغرف', s.rooms, '')
        + dashTile('الصفحات', s.pages, '')
        + dashTile('التعليقات', s.comments, '')
        + dashTile('بلاغات مفتوحة', s.reportsOpen, 'من ' + s.reportsTotal + ' إجمالي')
        + dashTile('أجهزة الإشعارات', s.pushV2, '')
        + '</div>';
      $('dashVer').textContent = 'إصدار السيرفر ' + s.ver + ' · البيانات في ' + (s.storage === 'supabase' ? 'Supabase' : 'السيرفر');
    }).catch(function(e){ $('dashGrid').innerHTML = ''; err(e.message); });
    api('/api/admin/storage').then(function(d){
      var st = d.storage;
      $('dashStorage').innerHTML = '<div class="m">تخزين التطبيق: ' + st.usedMb + ' ميجا من ' + st.limitMb + ' (' + st.usedPct + '%) · ' + st.files + ' ملف · أقصى حجم للملف ' + st.maxUploadMb + ' ميجا</div>' + dashBar(st.usedPct);
    }).catch(function(e){ $('dashStorage').innerHTML = ''; err(e.message); });
    api('/api/admin/storage/b2').then(function(d){
      var b = d.b2;
      if (!b || !b.configured) { $('dashB2').innerHTML = '<div class="m">النسخ الاحتياطي على Backblaze مش متظبط.</div>'; return; }
      $('dashB2').innerHTML = '<div class="m">Backblaze: ' + b.usedMb + ' ميجا من ' + b.limitMb + ' (' + b.usedPct + '%) · ' + b.objects + ' ملف · مرفوع ' + (b.backed || 0) + ' · مستني ' + (b.pending || 0) + ' · فشل ' + (b.failed || 0) + '</div>' + dashBar(b.usedPct);
    }).catch(function(e){ $('dashB2').innerHTML = ''; err(e.message); });
  }

  // ===== 4.174: تبويب البلاغات =====
  var reportStatus = 'open';
  function loadReports(st){
    if (st) reportStatus = st;
    var bs = document.querySelectorAll('#repFilter button');
    for (var i=0;i<bs.length;i++) bs[i].classList.toggle('primary', bs[i].getAttribute('data-st') === reportStatus);
    $('repList').innerHTML = '<p class="hint">بيحمّل…</p>';
    api('/api/admin/reports?status=' + encodeURIComponent(reportStatus)).then(function(d){
      renderReports(d);
    }).catch(function(e){ $('repList').innerHTML = ''; err(e.message); });
  }
  function repTypeName(t){
    var m = { post:'منشور', image:'صورة', status:'حالة', message:'رسالة', user:'حساب', page:'صفحة' };
    return m[t] || String(t || '');
  }
  function renderReports(d){
    var html = '';
    if (!d.reports || !d.reports.length) html = '<p class="hint">مفيش بلاغات في القسم ده.</p>';
    else {
      html = '<p class="hint">' + d.count + ' من ' + d.total + ' بلاغ</p>';
      d.reports.forEach(function(r){
        html += '<div class="item">'
          + '<div class="flex"><div class="t">بلاغ على ' + esc(repTypeName(r.type)) + '</div>'
          + '<span class="pill">' + (r.status === 'open' ? 'مفتوح' : 'محلول') + ' · ' + shortDate(r.at) + '</span></div>'
          + '<div class="m">من: ' + esc((r.reporter && (r.reporter.name + ' @' + r.reporter.username)) || '؟') + '</div>';
        if (r.reason) html += '<div class="m">السبب: ' + esc(r.reason) + '</div>';
        if (r.note) html += '<div class="m">ملاحظة: ' + esc(r.note) + '</div>';
        if (r.post) html += '<div class="m">المنشور لـ ' + esc(r.post.authorName || '؟') + ': ' + esc(String(r.post.text || '').slice(0, 140)) + '</div>';
        if (r.statusTarget) html += '<div class="m">الحالة لـ ' + esc(r.statusTarget.authorName || '؟') + ': ' + esc(String(r.statusTarget.text || '').slice(0, 140)) + '</div>';
        if (r.pageTarget) html += '<div class="m">الصفحة: ' + esc(r.pageTarget.name || '') + '</div>';
        if (r.fileTarget) html += '<div class="m">الملف: <a href="' + esc(r.fileTarget.url) + '" target="_blank" rel="noopener">' + esc(r.fileTarget.name || 'ملف') + '</a></div>';
        if (r.type === 'message') html += '<div class="m">رسالة — دور عليها في تبويب الرسائل بالغرفة.</div>';
        html += '<div style="margin-top:10px;display:flex;gap:8px;flex-wrap:wrap">';
        if (r.status === 'open') html += '<button class="small primary" data-ract="resolve" data-rid="' + esc(r.id) + '">حل البلاغ</button>';
        if (r.post) html += '<button class="small" data-ract="post" data-pid="' + esc(r.post.id) + '">فتح المنشور</button>';
        if (r.post) html += '<button class="small danger" data-ract="delpost" data-pid="' + esc(r.post.id) + '">حذف المنشور</button>';
        if (r.type === 'user' && r.target && r.target.user) html += '<button class="small" data-ract="user" data-uid="' + esc(r.target.user.uid) + '">فتح الحساب</button>';
        if (r.statusTarget) html += '<button class="small danger" data-ract="delstatus" data-sid="' + esc(r.statusTarget.id) + '">حذف الحالة</button>';
        html += '</div></div>';
      });
    }
    $('repList').innerHTML = html;
    var bs = $('repList').querySelectorAll('button[data-ract]');
    for (var i=0;i<bs.length;i++) bs[i].addEventListener('click', onReportAction);
  }
  function onReportAction(ev){
    var b = ev.currentTarget, act = b.getAttribute('data-ract');
    if (act === 'resolve') {
      api('/api/admin/reports/' + encodeURIComponent(b.getAttribute('data-rid')) + '/resolve', { method:'POST', body:{} })
        .then(function(){ ok('اتحل البلاغ'); loadReports(); })
        .catch(function(e){ err(e.message); });
      return;
    }
    if (act === 'post') { openAdminPost(b.getAttribute('data-pid')); return; }
    if (act === 'delpost') {
      if (!confirm('حذف المنشور نهائياً؟')) return;
      api('/api/admin/posts/' + encodeURIComponent(b.getAttribute('data-pid')), { method:'DELETE' })
        .then(function(){ ok('اتحذف المنشور'); $('postDetail').classList.add('hidden'); loadReports(); })
        .catch(function(e){ err(e.message); });
      return;
    }
    if (act === 'user') {
      var tabBtn = document.querySelector('.tabs button[data-tab="users"]');
      if (tabBtn) tabBtn.click();
      openUser(b.getAttribute('data-uid'));
      return;
    }
    if (act === 'delstatus') {
      if (!confirm('حذف الحالة نهائياً؟')) return;
      api('/api/admin/statuses/' + encodeURIComponent(b.getAttribute('data-sid')), { method:'DELETE' })
        .then(function(){ ok('اتحذفت الحالة'); loadReports(); })
        .catch(function(e){ err(e.message); });
      return;
    }
  }
  var postBoxId = 'postDetail';
  function openAdminPost(pid, boxId){
    if (boxId) postBoxId = boxId;
    api('/api/admin/posts/' + encodeURIComponent(pid)).then(function(d){
      var p = d.post;
      var html = '<div class="item">'
        + '<div class="flex"><div class="t">' + esc(p.authorName || '؟') + ' @' + esc(p.authorUsername || '') + '</div><span class="pill">' + shortDate(p.createdAt) + '</span></div>'
        + '<div class="m">' + p.likes + ' تفاعل · ' + p.commentsCount + ' تعليق</div>'
        + '<div class="msg"><div class="body">' + esc(p.text || '') + '</div></div>';
      p.images.forEach(function(im){
        html += '<div class="m"><a href="' + esc(im.url) + '" target="_blank" rel="noopener">' + esc(im.name || 'صورة') + '</a></div>';
      });
      html += '<div style="margin-top:10px;display:flex;gap:8px;flex-wrap:wrap">'
        + '<button class="small danger" data-pact="delpost" data-pid="' + esc(p.id) + '">حذف المنشور</button>'
        + '<button class="small" data-pact="close">إغلاق</button></div>';
      html += '<div style="margin-top:14px"><div class="m">التعليقات</div>';
      if (!p.comments.length) html += '<p class="hint">مفيش تعليقات.</p>';
      p.comments.forEach(function(c){
        html += '<div class="msg"><div class="who">' + esc(c.name || '؟') + ' @' + esc(c.username || '') + ' · ' + shortDate(c.createdAt) + '</div>'
          + '<div class="body">' + esc(c.text || '') + '</div>'
          + '<button class="small danger" data-pact="delcmt" data-pid="' + esc(p.id) + '" data-cid="' + esc(c.id) + '">حذف التعليق</button></div>';
      });
      html += '</div></div>';
      var box = $(postBoxId);
      box.innerHTML = html;
      box.classList.remove('hidden');
      var bs = box.querySelectorAll('button[data-pact]');
      for (var i=0;i<bs.length;i++) bs[i].addEventListener('click', onPostAction);
    }).catch(function(e){ err(e.message); });
  }
  function onPostAction(ev){
    var b = ev.currentTarget, act = b.getAttribute('data-pact'), pid = b.getAttribute('data-pid');
    if (act === 'close') { $(postBoxId).classList.add('hidden'); return; }
    if (act === 'delpost') {
      if (!confirm('حذف المنشور نهائياً؟')) return;
      api('/api/admin/posts/' + encodeURIComponent(pid), { method:'DELETE' })
        .then(function(){ ok('اتحذف المنشور'); $(postBoxId).classList.add('hidden'); loadReports(); loadPosts($('postQ').value.trim()); })
        .catch(function(e){ err(e.message); });
      return;
    }
    if (act === 'delcmt') {
      if (!confirm('حذف التعليق؟')) return;
      api('/api/admin/posts/' + encodeURIComponent(pid) + '/comments/' + encodeURIComponent(b.getAttribute('data-cid')), { method:'DELETE' })
        .then(function(){ ok('اتحذف التعليق'); openAdminPost(pid); loadPosts($('postQ').value.trim()); })
        .catch(function(e){ err(e.message); });
      return;
    }
  }
  // ===== 4.176: تبويب المنشورات =====
  function loadPosts(q){
    $('postList').innerHTML = '<p class="hint">بيحمّل…</p>';
    api('/api/admin/posts?limit=50&q=' + encodeURIComponent(q || '')).then(function(d){
      var html = '';
      if (!d.posts || !d.posts.length) html = '<p class="hint">مفيش منشورات.</p>';
      else {
        html = '<p class="hint">' + d.count + ' من ' + d.total + ' منشور</p>';
        d.posts.forEach(function(p){
          html += '<div class="item">'
            + '<div class="flex"><div class="t">' + esc(p.authorName || '؟') + ' @' + esc(p.authorUsername || '') + '</div>'
            + '<span class="pill">' + shortDate(p.createdAt) + '</span></div>'
            + '<div class="m">' + esc(String(p.text || '').slice(0, 160)) + '</div>'
            + '<div class="m">' + p.likes + ' تفاعل · ' + p.comments + ' تعليق · ' + p.images + ' صورة' + (p.reports ? (' · ' + p.reports + ' بلاغ') : '') + '</div>'
            + '<div style="margin-top:10px;display:flex;gap:8px;flex-wrap:wrap">'
            + '<button class="small" data-pact2="open" data-pid="' + esc(p.id) + '">فتح المنشور والتعليقات</button>'
            + '<button class="small danger" data-pact2="del" data-pid="' + esc(p.id) + '">حذف المنشور</button>'
            + '</div></div>';
        });
      }
      $('postList').innerHTML = html;
      var bs = $('postList').querySelectorAll('button[data-pact2]');
      for (var i=0;i<bs.length;i++) bs[i].addEventListener('click', onPostsListAction);
    }).catch(function(e){ $('postList').innerHTML = ''; err(e.message); });
  }
  function onPostsListAction(ev){
    var b = ev.currentTarget, act = b.getAttribute('data-pact2'), pid = b.getAttribute('data-pid');
    if (act === 'open') { openAdminPost(pid, 'postDetail2'); return; }
    if (act === 'del') {
      if (!confirm('حذف المنشور نهائياً؟')) return;
      api('/api/admin/posts/' + encodeURIComponent(pid), { method:'DELETE' })
        .then(function(){ ok('اتحذف المنشور'); $('postDetail2').classList.add('hidden'); loadPosts($('postQ').value.trim()); })
        .catch(function(e){ err(e.message); });
      return;
    }
  }
  $('postSearch').addEventListener('click', function(){ loadPosts($('postQ').value.trim()); });
  $('postQ').addEventListener('keydown', function(ev){ if (ev.key === 'Enter') loadPosts($('postQ').value.trim()); });

  var repBtns = document.querySelectorAll('#repFilter button');
  for (var rb=0; rb<repBtns.length; rb++){
    repBtns[rb].addEventListener('click', function(ev){ loadReports(ev.currentTarget.getAttribute('data-st')); });
  }

  // ===== 4.173: تبويب المستخدمين =====
  function loadUsers(q){
    $('userList').innerHTML = '<p class="hint">بيحمّل…</p>';
    api('/api/admin/users?limit=50&q=' + encodeURIComponent(q || '')).then(function(d){
      renderUserList(d);
    }).catch(function(e){ $('userList').innerHTML = ''; err(e.message); });
  }
  function renderUserList(d){
    var html = '';
    if (!d.users || !d.users.length) { html = '<p class="hint">مفيش نتايج.</p>'; }
    else {
      html = '<p class="hint">' + d.count + ' من ' + d.total + ' حساب</p>';
      d.users.forEach(function(u){
        html += '<div class="item">'
          + '<div class="flex"><div class="t">' + esc(u.displayName || u.username)
          + (u.verified ? ' <span class="pill">موثّق</span>' : '')
          + (u.suspended ? ' <span class="pill">موقوف</span>' : '')
          + '</div><span class="pill">@' + esc(u.username) + '</span></div>'
          + '<div class="m">' + u.posts + ' منشور · ' + u.comments + ' تعليق · ' + u.statuses + ' حالة · ' + u.reportsOpen + ' بلاغ مفتوح</div>'
          + '<div style="margin-top:10px"><button class="small" data-uact="open" data-uid="' + esc(u.id) + '">فتح الحساب</button></div>'
          + '</div>';
      });
    }
    $('userList').innerHTML = html;
    wireUserButtons($('userList'));
  }
  function wireUserButtons(root){
    var bs = root.querySelectorAll('button[data-uact]');
    for (var i=0;i<bs.length;i++) bs[i].addEventListener('click', onUserAction);
  }
  function openUser(uid){
    api('/api/admin/users/' + encodeURIComponent(uid)).then(function(d){
      var u = d.user, c = u;
      var html = '<div class="item">'
        + '<div class="flex"><div class="t">' + esc(u.displayName || u.username) + '</div><span class="pill">@' + esc(u.username) + '</span></div>'
        + '<div class="m">' + (u.verified ? 'موثّق' : 'مش موثّق') + ' · الحساب اتعمل ' + shortDate(u.createdAt) + ' · آخر ظهور ' + shortDate(u.lastSeenAt) + '</div>'
        + '<div class="m">' + (c.posts || 0) + ' منشور · ' + (c.comments || 0) + ' تعليق · ' + (c.statuses || 0) + ' حالة · ' + (c.messages || 0) + ' رسالة</div>'
        + '<div class="m">' + (c.followers || 0) + ' متابع · بيتابع ' + (c.following || 0) + ' · بلاغات ضده ' + (c.reportsOpen || 0) + ' مفتوح من ' + (c.reportsTotal || 0) + '</div>'
        + '<div class="m">جلسات مفتوحة: ' + (u.sessions || 0) + ' · التحقق بخطوتين: ' + (u.twoFactor ? 'شغال' : 'مقفول') + '</div>';
      if (u.suspended) html += '<div class="note" style="margin-top:10px">الحساب موقوف لحد ' + shortDate(u.suspendedUntil) + (u.suspendedReason ? ' · السبب: ' + esc(u.suspendedReason) : '') + '</div>';
      html += '<div style="margin-top:12px;display:flex;gap:8px;flex-wrap:wrap">'
        + '<button class="small" data-uact="verify" data-uid="' + esc(u.id) + '" data-on="' + (u.verified ? '1' : '0') + '">' + (u.verified ? 'إلغاء التوثيق' : 'توثيق الحساب') + '</button>';
      if (u.suspended) html += '<button class="small" data-uact="unsuspend" data-uid="' + esc(u.id) + '">إلغاء الإيقاف</button>';
      else html += '<button class="small danger" data-uact="suspend" data-uid="' + esc(u.id) + '">إيقاف الحساب</button>';
      if (!u.isOwner) html += '<button class="small danger" data-uact="delete" data-uid="' + esc(u.id) + '" data-uname="' + esc(u.username) + '">حذف الحساب نهائياً</button>';
      html += '<button class="small" data-uact="close">إغلاق</button></div></div>';
      var box = $('userDetail');
      box.innerHTML = html;
      box.classList.remove('hidden');
      wireUserButtons(box);
    }).catch(function(e){ err(e.message); });
  }
  function onUserAction(ev){
    var b = ev.currentTarget, act = b.getAttribute('data-uact'), uid = b.getAttribute('data-uid');
    if (act === 'close') { $('userDetail').classList.add('hidden'); return; }
    if (act === 'open') { openUser(uid); return; }
    if (act === 'verify') {
      var on = b.getAttribute('data-on') !== '1';
      api('/api/admin/users/' + encodeURIComponent(uid) + '/verify', { method:'POST', body:{ verified:on } })
        .then(function(){ ok(on ? 'اتوثّق الحساب' : 'اتشال التوثيق'); refreshUser(uid); })
        .catch(function(e){ err(e.message); });
      return;
    }
    if (act === 'suspend') {
      var d = prompt('الحساب يتوقف كام يوم؟ من ١ لـ ٣٦٥', '7');
      if (d === null) return;
      var days = parseInt(d, 10);
      if (!(days >= 1 && days <= 365)) { err('اكتب رقم من ١ لـ ٣٦٥'); return; }
      var why = prompt('سبب الإيقاف (اختياري، بيظهر لصاحب الحساب)', '');
      if (why === null) why = '';
      api('/api/admin/users/' + encodeURIComponent(uid) + '/suspend', { method:'POST', body:{ days:days, reason:why } })
        .then(function(r){ ok('اتوقف لحد ' + shortDate(r.user.suspendedUntil)); refreshUser(uid); })
        .catch(function(e){ err(e.message); });
      return;
    }
    if (act === 'unsuspend') {
      api('/api/admin/users/' + encodeURIComponent(uid) + '/unsuspend', { method:'POST', body:{} })
        .then(function(){ ok('اتلغى الإيقاف'); refreshUser(uid); })
        .catch(function(e){ err(e.message); });
      return;
    }
    if (act === 'delete') {
      var want = b.getAttribute('data-uname');
      var typed = prompt('للحذف النهائي اكتب اسم المستخدم زي ما هو: ' + want);
      if (typed === null) return;
      if (String(typed).trim().toLowerCase() !== String(want).toLowerCase()) { err('الاسم مش مطابق، مفيش حذف'); return; }
      api('/api/admin/users/' + encodeURIComponent(uid), { method:'DELETE' })
        .then(function(){ ok('اتحذف الحساب نهائياً'); $('userDetail').classList.add('hidden'); loadUsers($('userQ').value.trim()); })
        .catch(function(e){ err(e.message); });
      return;
    }
  }
  function refreshUser(uid){
    loadUsers($('userQ').value.trim());
    if (!$('userDetail').classList.contains('hidden')) openUser(uid);
  }
  $('userSearch').addEventListener('click', function(){ loadUsers($('userQ').value.trim()); });
  $('userClear').addEventListener('click', function(){ $('userQ').value = ''; loadUsers(''); });
  $('userQ').addEventListener('keydown', function(ev){ if (ev.key === 'Enter') loadUsers($('userQ').value.trim()); });

  function findRoom(id){ var r = state.data.rooms.filter(function(x){ return x.id === id; }); return r[0]; }
  function userById(id){ var r = state.data.users.filter(function(x){ return x.id === id; }); return r[0]; }
  function esc(s){ return String(s == null ? '' : s).replace(/[&<>"]/g, function(c){ return ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'})[c]; }); }
  function shortDate(iso){ if (!iso) return '—'; var d = new Date(iso); return d.toLocaleDateString('ar-EG') + ' ' + d.toLocaleTimeString('ar-EG', { hour:'2-digit', minute:'2-digit' }); }

  // الأحداث
  $('authBtn').addEventListener('click', function(){
    // 4.162: الخطوة التانية — الكود بعد كلمة السر
    if (state.challenge) {
      var oc = $('otpCode').value.trim();
      if (!oc) { err('اكتب كود التحقق بخطوتين'); return; }
      api('/api/admin/login/2fa', { method:'POST', body:{ challenge: state.challenge, code: oc } }).then(function(r){
        state.challenge = null; show('otpExtra', false); $('otpCode').value = '';
        token = r.token; localStorage.setItem(TOKEN_KEY, token); enterPanel(); ok('أهلاً بيك');
      }).catch(function(e){
        err(e.status === 401 ? 'الكود غلط أو انتهت مدة الدخول، اضغط دخول تاني' : e.message);
      });
      return;
    }
    var p1 = $('pass1').value, p2 = $('pass2').value;
    if (!p1) { err('اكتب كلمة السر'); return; }
    if (state.needsSetup) {
      if (p1.length < 8) { err('كلمة السر ٨ حروف على الأقل'); return; }
      if (p1 !== p2) { err('كلمتين السر مش زي بعض'); return; }
      var sk = $('setupKey') ? $('setupKey').value : '';
      api('/api/admin/setup', { method:'POST', body:{ password:p1, setupKey:sk } }).then(function(r){
        token = r.token; localStorage.setItem(TOKEN_KEY, token); state.needsSetup = false; enterPanel(); ok('اتعملت كلمة السر');
      }).catch(function(e){
        if (e.status === 403) { err('التهيئة مقفولة: محتاج مفتاح التهيئة من إعدادات السيرفر (ADMIN_SETUP_KEY) أو تدخل بحساب صاحب التطبيق.'); return; }
        err(e.message);
      });
    } else {
      api('/api/admin/login', { method:'POST', body:{ password:p1 } }).then(function(r){
        if (r && r.twoFactorRequired) {
          state.challenge = r.challenge; show('otpExtra', true); $('otpCode').focus();
          err('اكتب كود التحقق بخطوتين من تطبيق المصادقة.'); return;
        }
        token = r.token; localStorage.setItem(TOKEN_KEY, token); enterPanel(); ok('أهلاً بيك');
      }).catch(function(e){
        if (e.status === 429) { err('محاولات كتير على كلمة السر. استنى دقيقة وجرب تاني.'); return; }
        err(e.status === 401 ? 'كلمة السر غلط' : e.message);
      });
    }
  });

  var tabBtns = document.querySelectorAll('.tabs button');
  for (var i=0;i<tabBtns.length;i++){
    tabBtns[i].addEventListener('click', function(ev){
      var b = ev.currentTarget, t = b.getAttribute('data-tab');
      for (var j=0;j<tabBtns.length;j++) tabBtns[j].classList.remove('on');
      b.classList.add('on');
      ['overview','brand','banner','privacy','users','reports','posts','app','rooms','msgs','security'].forEach(function(x){ show('tab-' + x, x === t); });
      if (t === 'app') renderAppSettings();
      if (t === 'overview') loadDashboard();
      if (t === 'posts') loadPosts($('postQ').value.trim());
      if (t === 'users') loadUsers($('userQ').value.trim());
      if (t === 'reports') loadReports();
      if (t === 'msgs' && $('msgRoom').value) loadMessages($('msgRoom').value);
      if (t === 'security') refreshTwoFa();
      if (t === 'privacy') refreshPolicy();
    });
  }

  $('primaryColor').addEventListener('input', function(){ $('sw1').style.background = this.value; });
  $('accentColor').addEventListener('input', function(){ $('sw2').style.background = this.value; });

  $('saveBrand').addEventListener('click', function(){
    api('/api/admin/settings', { method:'POST', body:{ appName:$('appName').value.trim(), primaryColor:$('primaryColor').value, accentColor:$('accentColor').value } })
      .then(function(d){ state.data.settings = d.settings; ok('اتحفظت الهوية'); })
      .catch(function(e){ err(e.message); });
  });
  $('saveBanner').addEventListener('click', function(){
    api('/api/admin/settings', { method:'POST', body:{ banner:$('banner').value, bannerOn:$('bannerOn').checked } })
      .then(function(d){ state.data.settings = d.settings; ok('اتحفظ البانر'); })
      .catch(function(e){ err(e.message); });
  });
  function refreshPolicy(){
    var el = $('policyMeta');
    if (!el) return;
    fetch('/api/legal/privacy?cb=' + Date.now(), { cache: 'no-store' }).then(function(r){ return r.json(); }).then(function(p){
      var when = p.updatedAt ? new Date(p.updatedAt).toLocaleString('ar-EG') : 'لسه ماتحفظتش';
      el.textContent = p.filled
        ? ('الإصدار ' + p.version + ' · آخر تحديث ' + when + ' · منشورة')
        : ('لسه مفيش نص محفوظ · الإصدار ' + p.version + ' · التطبيق بيقرا نص فاضي');
    }).catch(function(){ el.textContent = 'مش قادر أقرا حالة النشر'; });
  }
  $('savePrivacy').addEventListener('click', function(){
    api('/api/admin/settings', { method:'POST', body:{ privacyAr:$('privacyAr').value, privacyEn:$('privacyEn').value } })
      .then(function(d){
        state.data.settings = d.settings;
        fetch('/api/legal/privacy?cb=' + Date.now(), { cache: 'no-store' }).then(function(r){ return r.json(); }).then(function(p){
          ok('اتحفظت الخصوصية — الإصدار بقى ' + p.version);
          refreshPolicy();
        }).catch(function(){ ok('اتحفظت الخصوصية'); refreshPolicy(); });
      })
      .catch(function(e){ err(e.message); });
  });
  $('savePass').addEventListener('click', function(){
    var p = $('newPass').value;
    if (p.length < 8) { err('كلمة السر ٨ حروف على الأقل'); return; }
    api('/api/admin/password', { method:'POST', body:{ password:p } })
      .then(function(){ $('newPass').value=''; ok('اتغيرت كلمة السر'); })
      .catch(function(e){ err(e.message); });
  });
  function refreshTwoFa(){
    api('/api/admin/2fa/status').then(function(s){
      var el = $('twoFaState');
      if (!el) return;
      if (s.enabled) {
        el.textContent = 'التحقق بخطوتين شغال. أكواد الاسترجاع الفاضلة: ' + s.recoveryLeft + ' من 8.';
        show('twoFaSetup', false); show('twoFaStart', false);
      } else {
        el.textContent = 'التحقق بخطوتين مش شغال — كلمة السر لوحدها بتفتح اللوحة.';
        show('twoFaStart', true);
      }
    }).catch(function(){ });
  }
  if ($('twoFaStart')) $('twoFaStart').addEventListener('click', function(){
    api('/api/admin/2fa/setup', { method:'POST', body:{} }).then(function(r){
      $('twoFaSecret').value = r.secret;
      var a = $('twoFaUri'); a.textContent = r.otpauth; a.href = r.otpauth;
      show('twoFaSetup', true); show('twoFaStart', false);
      ok('السر جاهز — ضيفه في تطبيق المصادقة');
    }).catch(function(e){ err(e.message); });
  });
  if ($('twoFaEnable')) $('twoFaEnable').addEventListener('click', function(){
    var c = $('twoFaCode').value.trim();
    if (!c) { err('اكتب الكود'); return; }
    api('/api/admin/2fa/enable', { method:'POST', body:{ code:c } }).then(function(r){
      $('twoFaCodeList').textContent = (r.recoveryCodes || []).join('\\n');
      show('twoFaCodes', true); show('twoFaSetup', false); $('twoFaCode').value = '';
      ok('اتشغل التحقق بخطوتين — احفظ أكواد الاسترجاع');
      refreshTwoFa();
    }).catch(function(e){ err(e.status === 400 ? 'الكود غلط، جرب الكود الجديد' : e.message); });
  });
  $('logoutBtn').addEventListener('click', function(){
    api('/api/admin/logout', { method:'POST' }).catch(function(){}).then(function(){
      localStorage.removeItem(TOKEN_KEY); token=''; show('panel', false); show('authScreen', true);
    });
  });
  $('msgRoom').addEventListener('change', function(){ loadMessages(this.value); });

  start();
})();
// عين إظهار/إخفاء كلمة السر في كل حقول الباسورد
(function(){
  var inputs = document.querySelectorAll('input[type=password]');
  for (var i = 0; i < inputs.length; i++) {
    (function(inp){
      if (inp.getAttribute('data-eye') === '1') return;
      inp.setAttribute('data-eye','1');
      var wrap = document.createElement('div');
      wrap.className = 'pwwrap';
      inp.parentNode.insertBefore(wrap, inp);
      wrap.appendChild(inp);
      var b = document.createElement('button');
      b.type = 'button';
      b.className = 'pweye';
      b.textContent = 'إظهار';
      b.setAttribute('aria-label', 'إظهار كلمة السر');
      b.onclick = function(){
        var hidden = inp.type === 'password';
        inp.type = hidden ? 'text' : 'password';
        b.textContent = hidden ? 'إخفاء' : 'إظهار';
      };
      wrap.appendChild(b);
    })(inputs[i]);
  }
})();

</script>
</body>
</html>
`;

function adminPage() { return ADMIN_HTML; }

function escHtml(s) {
  return String(s == null ? '' : s)
    .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;').replace(/'/g, '&#39;');
}

function safeServeMime(mime) {
  const m = String(mime || '').toLowerCase();
  if (/^(image\/(jpeg|png|gif|webp)|audio\/(mpeg|mp4|ogg|wav|flac|midi|aac)|video\/(mp4|webm)|application\/pdf)$/.test(m)) return m;
  return 'application/octet-stream';
}

async function servePublicFile(res, meta) {
  if (SB_ON) {
    try {
      const r = await fetch(SB_URL + '/storage/v1/object/' + SB_BUCKET + '/' + meta.stored, { headers: sbHeaders() });
      if (!r.ok) return fail(res, 404, 'file_missing');
      const buf = Buffer.from(await r.arrayBuffer());
      res.writeHead(200, {
        'Content-Type': safeServeMime(meta.mime),
        'X-Content-Type-Options': 'nosniff',
        'Cache-Control': 'public, max-age=86400',
        'Content-Length': buf.length
      });
      return res.end(buf);
    } catch (e) {
      return fail(res, 500, 'file_error');
    }
  }
  try {
    const buf = fs.readFileSync(path.join(UPLOADS, meta.stored));
    res.writeHead(200, {
      'Content-Type': safeServeMime(meta.mime),
      'X-Content-Type-Options': 'nosniff',
      'Cache-Control': 'public, max-age=86400',
      'Content-Length': buf.length
    });
    return res.end(buf);
  } catch (e) {
    return fail(res, 404, 'file_missing');
  }
}

function postSharePage(post) {
  const head = '<!doctype html><html lang="ar" dir="rtl"><head><meta charset="utf-8">' +
    '<meta name="viewport" content="width=device-width,initial-scale=1">';
  const foot = '<p style="margin-top:28px"><a style="color:#7B3DFF;text-decoration:none" href="' + PUBLIC_BASE + '">TOPY One</a></p></body></html>';
  if (!post) {
    return head + '<title>المنشور غير موجود</title></head><body style="font-family:system-ui;background:#0f1115;color:#eee;padding:32px;text-align:center">' +
      '<h2>المنشور غير موجود</h2><p>يمكن صاحبه مسحه أو الرابط غلط.</p>' + foot;
  }
  const u = userById(post.uid);
  const name = u ? (u.displayName || u.username || 'TOPY One') : 'TOPY One';
  const limited = postAudience(post) !== 'public';
  const text = String(post.text || '');
  const desc = limited ? ('منشور ' + name + ' على TOPY One') : (text.slice(0, 180) || ('منشور من ' + name));
  const imgs = (post.images || []).filter((fid) => fileMeta[fid]);
  const firstImg = (!limited && imgs.length) ? shareImgUrl(post, 0) : '';
  let h = head + '<title>' + escHtml(name) + ' • TOPY One</title>' +
    '<meta name="description" content="' + escHtml(desc) + '">' +
    '<meta property="og:type" content="article">' +
    '<meta property="og:site_name" content="TOPY One">' +
    '<meta property="og:title" content="' + escHtml(name) + '">' +
    '<meta property="og:description" content="' + escHtml(desc) + '">' +
    '<meta property="og:url" content="' + PUBLIC_BASE + '/p/' + post.id + '">';
  if (firstImg) {
    h += '<meta property="og:image" content="' + firstImg + '">' +
      '<meta name="twitter:card" content="summary_large_image">';
  }
  h += '</head><body style="font-family:system-ui;background:#0f1115;color:#eee;margin:0;padding:24px">' +
    '<div style="max-width:620px;margin:0 auto;background:#171a21;border:1px solid #262b36;border-radius:16px;padding:18px">' +
    '<div style="display:flex;align-items:center;gap:10px;margin-bottom:10px">' +
    '<div style="width:38px;height:38px;border-radius:50%;background:' + escHtml((u && u.color) || '#7B3DFF') + '"></div>' +
    '<div><div style="font-weight:700">' + escHtml(name) + '</div>' +
    '<div style="color:#8b93a7;font-size:13px">' + escHtml(new Date(post.createdAt).toLocaleString('ar-EG')) + '</div></div></div>';
  if (limited) {
    h += '<p style="color:#c9d0e0;line-height:1.8">المنشور ده مش عام — ظاهر لأصدقاء أو المقربين بس، فمش بيتعرض هنا. افتح تطبيق TOPY One عشان تشوفه لو انت من ضمنهم.</p>';
  } else {
    if (text) h += '<p style="white-space:pre-wrap;line-height:1.9;margin:6px 0 12px">' + escHtml(text) + '</p>';
    for (let i = 0; i < imgs.length; i++) {
      h += '<img src="' + escHtml(shareImgUrl(post, i)) + '" alt="" style="width:100%;border-radius:12px;margin:6px 0">';
    }
    const counts = reactionCounts(post);
    const parts = [];
    for (const k of REACTIONS) if (counts[k]) parts.push(counts[k] + ' ' + REACTION_AR[k]);
    if (parts.length) h += '<div style="color:#8b93a7;font-size:13px;margin-top:8px">' + escHtml(parts.join(' · ')) + '</div>';
    h += '<div style="color:#8b93a7;font-size:13px;margin-top:6px">' + ((post.comments || []).length) + ' تعليق</div>';
    h += appOpenButton('p/' + post.id);
  }
  h += '</div>' + foot;
  return h;
}

// ===== توقيع روابط الصور العامة (3.37) =====
// الصفحات العامة (/p/<id> و /u/<username>) بتحط ?s=<hmac> على كل صورة، فمش محتاجة توكن.
// التوقيع مربوط بمعرف المنشور ورقم الصورة، من غير تاريخ انتهاء، وبيسقط لو المنشور بقى خاص/مؤرشف.
const SHARE_IMG_SECRET = String(process.env.SHARE_IMG_SECRET || process.env.CRASH_ADMIN_KEY || 'topyone-share-dev');
function shareImgSig(postId, idx) {
  return crypto.createHmac('sha256', SHARE_IMG_SECRET).update(String(postId) + ':' + String(idx)).digest('hex').slice(0, 32);
}
function shareImgUrl(post, idx) {
  return PUBLIC_BASE + '/p/' + post.id + '/img/' + idx + '?s=' + shareImgSig(post.id, idx);
}

// ===== 4.116: روابط /files بتتوقّع (HMAC + صلاحية) والتوكن بقى إلزامي اختياري =====
// FILES_AUTH=off | soft | enforce
//   off     = زي الأول بالظبط
//   soft    = التوقيع والتوكن شغالين، والزائر بيعدّي بس بيتعدّ (الافتراضي دلوقتي)
//   enforce = لازم توكن صحيح أو توقيع صحيح، غير كده 401
const FILES_AUTH_MODE = (function () {
  const m = String(process.env.FILES_AUTH || '').toLowerCase().trim();
  if (m === 'off' || m === 'soft' || m === 'enforce') return m;
  return String(process.env.FILE_AUTH_REQUIRED || '') === '1' ? 'enforce' : 'soft';
})();
const FILE_URL_TTL = (function () {
  const n = Number(process.env.FILE_URL_TTL || 0);
  return (n >= 3600 && n <= 2592000) ? Math.floor(n) : 604800;
})();
const FILE_URL_BUCKET = 86400;
let fileUrlKeyCache = null;
let filesAnonCount = 0;
let filesAnonLast = null;

function fileUrlKey() {
  if (fileUrlKeyCache) return fileUrlKeyCache;
  let base = String(process.env.FILE_URL_SECRET || '').trim();
  if (!base) {
    try {
      const kp = path.join(DATA, 'fileurl.key');
      if (!fs.existsSync(kp)) {
        try { fs.mkdirSync(DATA, { recursive: true }); } catch (e) { }
        fs.writeFileSync(kp, crypto.randomBytes(32).toString('hex'));
      }
      base = String(fs.readFileSync(kp, 'utf8') || '').trim();
    } catch (e) { base = ''; }
  }
  if (!base) base = crypto.randomBytes(32).toString('hex');
  fileUrlKeyCache = crypto.createHash('sha256').update('files-v1:' + base).digest();
  return fileUrlKeyCache;
}

function fileSig(id, exp) {
  return crypto.createHmac('sha256', fileUrlKey()).update(String(id) + '.' + String(exp)).digest('hex').slice(0, 32);
}

// التوقيع ثابت خلال اليوم عشان كاش الكلاينت ما يتلغيش مع كل طلب.
function fileUrl(id, ttlSec) {
  const ttl = Number(ttlSec) > 0 ? Number(ttlSec) : FILE_URL_TTL;
  const exp = Math.floor(Date.now() / (FILE_URL_BUCKET * 1000)) * FILE_URL_BUCKET + ttl;
  return '/files/' + id + '?s=' + exp + '.' + fileSig(id, exp);
}

// ok | expired | bad | none
function fileSigState(id, s) {
  const raw = String(s || '');
  if (!raw) return 'none';
  const i = raw.indexOf('.');
  if (i < 1) return 'bad';
  const exp = Number(raw.slice(0, i));
  const given = raw.slice(i + 1);
  if (!isFinite(exp) || exp <= 0) return 'bad';
  const want = fileSig(id, exp);
  if (given.length !== want.length) return 'bad';
  let same = false;
  try { same = crypto.timingSafeEqual(Buffer.from(given), Buffer.from(want)); } catch (e) { same = false; }
  if (!same) return 'bad';
  return (exp * 1000 < Date.now()) ? 'expired' : 'ok';
}

function appOpenButton(path) {
  const fallback = encodeURIComponent(PUBLIC_BASE + '/');
  return '<a href="intent://' + path + '#Intent;scheme=topyone;package=com.omar.lectures;S.browser_fallback_url=' + fallback + ';end" ' +
    'style="display:inline-block;margin-top:16px;padding:11px 20px;border-radius:12px;background:#7B3DFF;color:#fff;text-decoration:none;font-weight:700">افتح في التطبيق</a>';
}

function profileSharePage(user) {
  const head = '<!doctype html><html lang="ar" dir="rtl"><head><meta charset="utf-8">' +
    '<meta name="viewport" content="width=device-width,initial-scale=1">';
  const foot = '<p style="margin-top:28px"><a style="color:#7B3DFF;text-decoration:none" href="' + PUBLIC_BASE + '">TOPY One</a></p></body></html>';
  if (!user) {
    return head + '<title>الملف الشخصي غير موجود</title></head><body style="font-family:system-ui;background:#0f1115;color:#eee;padding:32px;text-align:center">' +
      '<h2>الملف الشخصي غير موجود</h2><p>ممكن الرابط غلط أو الحساب اتحذف.</p>' + foot;
  }
  const name = user.displayName || user.username || 'TOPY One';
  const uname = String(user.username || '');
  const bio = String(user.bio || '').slice(0, 300);
  const ava = (user.avatar && fileMeta[user.avatar]) ? (PUBLIC_BASE + '/u/' + encodeURIComponent(uname) + '/avatar') : '';
  const minePosts = posts.filter((x) => x.uid === user.id && !x.trashedAt && !x.archivedAt && postAudience(x) === 'public');
  minePosts.sort((a, b) => new Date(b.createdAt) - new Date(a.createdAt));
  const shown = minePosts.slice(0, 12);
  const desc = bio || ('ملف ' + name + ' على TOPY One');
  let h = head + '<title>' + escHtml(name) + ' • TOPY One</title>' +
    '<meta name="description" content="' + escHtml(desc) + '">' +
    '<meta property="og:type" content="profile">' +
    '<meta property="og:site_name" content="TOPY One">' +
    '<meta property="og:title" content="' + escHtml(name) + '">' +
    '<meta property="og:description" content="' + escHtml(desc) + '">' +
    '<meta property="og:url" content="' + PUBLIC_BASE + '/u/' + encodeURIComponent(uname) + '">';
  if (ava) h += '<meta property="og:image" content="' + ava + '"><meta name="twitter:card" content="summary">';
  h += '</head><body style="font-family:system-ui;background:#0f1115;color:#eee;margin:0;padding:24px">' +
    '<div style="max-width:620px;margin:0 auto;background:#171a21;border:1px solid #262b36;border-radius:16px;padding:20px">' +
    '<div style="display:flex;align-items:center;gap:14px">';
  if (ava) h += '<img src="' + ava + '" alt="" style="width:64px;height:64px;border-radius:50%;object-fit:cover">';
  else h += '<div style="width:64px;height:64px;border-radius:50%;background:' + escHtml(user.color || '#7B3DFF') + '"></div>';
  h += '<div><div style="font-weight:700;font-size:19px">' + escHtml(name) + '</div>' +
    '<div style="color:#8b93a7;font-size:14px">@' + escHtml(uname) + '</div></div></div>';
  if (bio) h += '<p style="white-space:pre-wrap;line-height:1.8;margin:14px 0 0;color:#c9d0e0">' + escHtml(bio) + '</p>';
  if (user.city) h += '<div style="color:#8b93a7;font-size:13px;margin-top:8px">' + escHtml(String(user.city)) + '</div>';
  h += '<div style="color:#8b93a7;font-size:13px;margin-top:8px">' + minePosts.length + ' منشور عام</div>';
  if (shown.length) {
    h += '<div style="margin-top:16px;border-top:1px solid #262b36;padding-top:12px">';
    for (const post of shown) {
      const txt = String(post.text || '').replace(/\s+/g, ' ').slice(0, 140);
      const fid = (post.images || []).find((x) => fileMeta[x]);
      h += '<a href="' + PUBLIC_BASE + '/p/' + post.id + '" style="display:flex;gap:10px;align-items:center;padding:10px 0;text-decoration:none;color:#eee;border-bottom:1px solid #20242e">';
      if (fid) h += '<img src="' + escHtml(shareImgUrl(post, 0)) + '" alt="" style="width:52px;height:52px;border-radius:10px;object-fit:cover">';
      h += '<div><div style="font-size:14px;line-height:1.7">' + escHtml(txt || '(صورة)') + '</div>' +
        '<div style="color:#8b93a7;font-size:12px;margin-top:2px">' + escHtml(new Date(post.createdAt).toLocaleDateString('ar-EG')) + '</div></div></a>';
    }
    h += '</div>';
  }
  h += appOpenButton('u/' + uname);
  h += '</div>' + foot;
  return h;
}

// قراءة الملفات: بتقبل Authorization: Bearer أو ?t=token (3.35) أو توقيع ?s= (4.116).
// FILE_AUTH_REQUIRED=1 لسه شغال كاختصار لـ FILES_AUTH=enforce.
const FILE_AUTH_REQUIRED = FILES_AUTH_MODE === 'enforce';

// 4.128: تحليل هيدر Range — بيرجع {start,end} أو 'invalid' أو null لو مفيش مدى
function parseRangeHeader(h, total) {
  const m = /^bytes=(\d*)-(\d*)$/.exec(String(h || '').trim());
  if (!m) return null;
  const hasS = m[1] !== '';
  const hasE = m[2] !== '';
  if (!hasS && !hasE) return null;
  let start, end;
  if (!hasS) {
    const n = parseInt(m[2], 10);
    if (!isFinite(n) || n <= 0) return 'invalid';
    start = Math.max(0, total - n);
    end = total - 1;
  } else {
    start = parseInt(m[1], 10);
    end = hasE ? parseInt(m[2], 10) : total - 1;
    if (!isFinite(start) || start < 0) return 'invalid';
    if (!isFinite(end) || end >= total) end = total - 1;
  }
  if (start > end || start >= total) return 'invalid';
  return { start: start, end: end };
}

async function serveFile(req, res, id) {
  const meta = fileMeta[id];
  if (!meta) return fail(res, 404, 'file_not_found');
  const fUrl = new URL(req.url, 'http://' + (req.headers.host || 'localhost'));
  let meFile = null;
  try { meFile = authUser(req, fUrl); } catch (e) { meFile = null; }
  const fSigState = fileSigState(id, fUrl.searchParams.get('s'));
  if (fSigState === 'bad') return fail(res, 403, 'bad_signature');
  const fSigned = fSigState === 'ok';
  if (!meFile && !fSigned) {
    if (FILES_AUTH_MODE === 'enforce') return fail(res, 401, 'unauthorized');
    filesAnonCount++;
    filesAnonLast = { id: id, at: new Date().toISOString(), referer: String(req.headers.referer || '').slice(0, 120) };
  }
  // 4.135: الملفات اللي اتحفظت على B2 وقت ما Supabase كان مليان
  if (meta.backend === 'b2') {
    if (await serveFromB2(req, res, meta)) return;
    return fail(res, 404, 'file_missing');
  }
  if (SB_ON) {
    try {
      const reqRange = String(req.headers.range || '');
      const upHeaders = sbHeaders(reqRange ? { Range: reqRange } : {});
      const r = await fetch(SB_URL + '/storage/v1/object/' + SB_BUCKET + '/' + meta.stored, { headers: upHeaders });
      if (!r.ok) {
        // 4.135: لو الأصل مش موجود، بنجرب النسخة الاحتياطية
        if (await serveFromB2(req, res, meta)) return;
        return fail(res, 404, 'file_missing');
      }
      const base = {
        'Content-Type': safeServeMime(meta.mime),
        'X-Content-Type-Options': 'nosniff',
        'Content-Disposition': 'inline; filename="' + encodeURIComponent(meta.name) + '"',
        'Cache-Control': 'private, max-age=86400',
        'Accept-Ranges': 'bytes'
      };
      const upRange = r.headers.get('content-range');
      const buf = Buffer.from(await r.arrayBuffer());
      // لو التخزين نفسه رجّع 206 نمرّره زي ما هو
      if (r.status === 206 && upRange) {
        base['Content-Range'] = upRange;
        base['Content-Length'] = buf.length;
        res.writeHead(206, base);
        return res.end(buf);
      }
      // غير كده نقصّه إحنا
      const pr = parseRangeHeader(reqRange, buf.length);
      if (pr === 'invalid') {
        res.writeHead(416, { 'Content-Range': 'bytes */' + buf.length, 'Accept-Ranges': 'bytes' });
        return res.end();
      }
      if (pr) {
        const slice = buf.slice(pr.start, pr.end + 1);
        base['Content-Range'] = 'bytes ' + pr.start + '-' + pr.end + '/' + buf.length;
        base['Content-Length'] = slice.length;
        res.writeHead(206, base);
        return res.end(slice);
      }
      base['Content-Length'] = buf.length;
      res.writeHead(200, base);
      return res.end(buf);
    } catch (e) {
      return fail(res, 500, 'file_error');
    }
  }
  const p = path.join(UPLOADS, meta.stored);
  let stat;
  try { stat = fs.statSync(p); } catch (e) { return fail(res, 404, 'file_missing'); }
  const headers = {
    'Content-Type': safeServeMime(meta.mime),
    'X-Content-Type-Options': 'nosniff',
    'Content-Disposition': 'inline; filename="' + encodeURIComponent(meta.name) + '"',
    'Cache-Control': 'private, max-age=86400',
    'Accept-Ranges': 'bytes'
  };
  const pr = parseRangeHeader(req.headers.range, stat.size);
  if (pr === 'invalid') { res.writeHead(416, { 'Content-Range': 'bytes */' + stat.size, 'Accept-Ranges': 'bytes' }); return res.end(); }
  if (pr) {
    headers['Content-Range'] = 'bytes ' + pr.start + '-' + pr.end + '/' + stat.size;
    headers['Content-Length'] = pr.end - pr.start + 1;
    res.writeHead(206, headers);
    return fs.createReadStream(p, { start: pr.start, end: pr.end }).pipe(res);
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

// ===== one-time cleanup of test / gibberish conversations (3.29) =====
let cleanupReport = null;
function cleanupSummary() { return cleanupReport; }
function msgTextOf(m) {
  if (!m || typeof m !== 'object') return '';
  const t = m.text != null ? m.text : (m.body != null ? m.body : m.content);
  return String(t == null ? '' : t);
}
function isGibberishText(v) {
  const dense = String(v == null ? '' : v).replace(/\s+/g, '');
  if (dense.length < 3) return false;
  for (let unit = 1; unit <= 4; unit++) {
    if (dense.length % unit !== 0) continue;
    const part = dense.slice(0, unit);
    if (part.repeat(dense.length / unit) === dense) return true;
  }
  const uniq = new Set(dense).size;
  if (dense.length >= 20 && uniq <= 3) return true;
  if (dense.length >= 40 && uniq <= Math.max(4, Math.floor(dense.length * 0.05))) return true;
  return false;
}
// 4.153: شرط "حساب تجريبي" بقى ضيّق ومطابق للتنظيف اللي بيحصل مرة واحدة:
// الاسم TEST ... (temporary) + متعمل في آخر 48 ساعة + مفيش أي محتوى (منشور/حالة/تفاعل/رسالة).
// قبل كده كان أي اسم فيه كلمة test أو agent أو demo بيتحذف — يعني حساب حقيقي اسمه "Test Account" كان بيتمسح.
function isTestAccount(u) {
  if (!u || !u.id) return false;
  const name = String(u.displayName || '');
  if (!/^TEST\s/i.test(name) || !/\(temporary\)\s*$/i.test(name)) return false;
  const created = Date.parse(u.createdAt || '') || 0;
  if (!created || created < Date.now() - 48 * 3600 * 1000) return false;
  const uid = String(u.id);
  if (posts.some((p) => p && String(p.uid) === uid)) return false;
  if (statuses.some((s) => s && String(s.uid) === uid)) return false;
  if (posts.some((p) => p && p.reactions && typeof p.reactions === 'object' && Object.prototype.hasOwnProperty.call(p.reactions, uid))) return false;
  if (statuses.some((s) => s && Array.isArray(s.reactions) && s.reactions.some((r) => r && String(r.uid) === uid))) return false;
  for (const rid of Object.keys(roomIndex)) {
    const list = roomIndex[rid] || [];
    for (let i = 0; i < list.length; i += 1) { if (list[i] && String(list[i].uid) === uid) return false; }
  }
  return true;
}
// ===== 4.152: تنظيف لمرة واحدة لحسابات الفحص اللي سابتها سكربتات الاختبار =====
// بيدور مرة واحدة بس (علامة على الديسك)، والشرط ضيّق: اسم TEST ... (temporary) + مفيش أي محتوى + متعمل في آخر 48 ساعة.
let tempCleanupInfo = null;
function cleanupTempAccountsOnce() {
  // 4.154: العلامة بتتقرأ من نفس مخزن البيانات (Supabase KV على السيرفر)، مش من ملف على الديسك —
  // الديسك بيتمسح مع كل نشر، فكان التنظيف بيعيد نفسه كل مرة.
  const marker = path.join(DATA, 'temp-cleanup-4152.json');
  try {
    const prev = readJson(marker, null);
    if (prev && typeof prev === 'object') { tempCleanupInfo = prev; return; }
  } catch (e) { }
  const info = { at: new Date().toISOString(), removed: 0, ids: [], usernames: [] };
  try {
    const cutoff = Date.now() - 48 * 3600 * 1000;
    const gone = [];
    for (const u of users.slice()) {
      // 4.153: نفس الشرط الضيّق بالظبط، مصدر واحد للحقيقة
      if (!isTestAccount(u)) continue;
      gone.push(u);
    }
    for (const u of gone) {
      const uid = String(u.id);
      const deadTokens = [];
      for (const t of Object.keys(sessions)) { if (String(sessions[t]) === uid) { delete sessions[t]; deadTokens.push(t); } }
      for (const t of deadTokens) { if (sessionMeta[t]) delete sessionMeta[t]; }
      if (pushTokens[uid]) delete pushTokens[uid];
      if (notifs[uid]) delete notifs[uid];
      if (reads[uid]) delete reads[uid];
      if (savedPosts[uid]) delete savedPosts[uid];
      if (postNotifs[uid]) delete postNotifs[uid];
      users = users.filter((x) => !x || String(x.id) !== uid);
      info.ids.push(uid);
      info.usernames.push(String(u.username || ''));
      info.removed += 1;
    }
    if (gone.length) {
      saveUsers();
      try { saveSessions(); } catch (e) { }
      try { saveSessionMeta(); } catch (e) { }
      try { savePushTokens(); } catch (e) { }
      try { saveNotifs(); } catch (e) { }
      try { saveReads(); } catch (e) { }
      try { saveSaved(); } catch (e) { }
      try { savePostNotifs(); } catch (e) { }
    }
  } catch (e) { info.error = String((e && e.message) || e); }
  try { writeJson(marker, info); } catch (e) { }
  tempCleanupInfo = info;
  try { console.log('[4.152] temp cleanup removed ' + info.removed + ' account(s)'); } catch (e) { }
}

function cleanupTestData() {
  const ownerIds = ADMIN_UIDS.slice();
  const rep = { at: new Date().toISOString(), rooms: 0, messages: 0, users: 0, posts: 0, statuses: 0, comments: 0, keptOwnerRooms: 0, roomIds: [], userIds: [] };
  const backup = { at: rep.at, rooms: [], messages: {}, users: [], posts: [], statuses: [] };
  try {
    const delRoomIds = [];
    for (const room of rooms.slice()) {
      if (!room || !room.id) continue;
      const members = Array.isArray(room.members) ? room.members : [];
      const others = members.filter((id) => ownerIds.indexOf(String(id)) < 0);
      const msgs = Array.isArray(roomIndex[room.id]) ? roomIndex[room.id] : [];
      const otherAllTest = others.length > 0 && others.every((id) => isTestAccount(userById(id)));
      const creatorTest = room.createdBy ? isTestAccount(userById(room.createdBy)) : false;
      const allGibberish = msgs.length > 0 && msgs.every((m) => isGibberishText(msgTextOf(m)));
      if (otherAllTest || creatorTest || allGibberish) delRoomIds.push(room.id);
    }
    for (const id of delRoomIds) {
      const room = roomById(id);
      if (!room) continue;
      backup.rooms.push(room);
      const msgs = messagesOf(id, 0, 1000000);
      backup.messages[id] = Array.isArray(msgs) ? msgs.slice() : [];
      rep.messages += backup.messages[id].length;
      if (deleteRoomById(id)) { rep.rooms += 1; rep.roomIds.push(id); }
    }

    // 4.117: غرف صاحبها اتحذف ومفيش فيها عضو موجود = حمل ميت، بتتشال
    for (const room of rooms.slice()) {
      if (!room || room.kind === 'dm' || !room.id) continue;
      const members = Array.isArray(room.members) ? room.members : [];
      const alive = members.filter((id) => userById(id));
      const creatorGone = !!room.createdBy && !userById(room.createdBy);
      if (!creatorGone || alive.length > 0) continue;
      backup.rooms.push(room);
      const msgs = messagesOf(room.id, 0, 1000000);
      backup.messages[room.id] = Array.isArray(msgs) ? msgs.slice() : [];
      rep.messages += backup.messages[room.id].length;
      if (deleteRoomById(room.id)) { rep.rooms += 1; rep.roomIds.push(room.id); }
    }

    // 4.104: DM rooms whose member accounts no longer exist are dead weight — drop them
    for (const room of rooms.slice()) {
      if (!room || room.kind !== 'dm' || !room.id) continue;
      const members = Array.isArray(room.members) ? room.members : [];
      if (members.length >= 2 && members.every((id) => userById(id))) continue;
      backup.rooms.push(room);
      const msgs = messagesOf(room.id, 0, 1000000);
      backup.messages[room.id] = Array.isArray(msgs) ? msgs.slice() : [];
      rep.messages += backup.messages[room.id].length;
      if (deleteRoomById(room.id)) { rep.rooms += 1; rep.roomIds.push(room.id); }
    }

    // 4.122: توكنات دفع لأصحاب مش موجودين — بتتشال مع أي cleanup
    let pvTouched = false;
    for (const uid of Object.keys(pushTokens)) {
      if (!userById(uid)) { delete pushTokens[uid]; pvTouched = true; }
    }
    if (pvTouched) savePushTokens();

    const delUserIds = [];
    for (const u of users.slice()) {
      if (!u || !u.id) continue;
      if (ownerIds.indexOf(String(u.id)) >= 0) continue;
      if (!isTestAccount(u)) continue;
      delUserIds.push(u.id);
    }
    for (const uid of delUserIds) {
      const i = users.findIndex((u) => u.id === uid);
      if (i < 0) continue;
      backup.users.push(users[i]);
      users.splice(i, 1);
      rep.users += 1;
      rep.userIds.push(uid);
    }
    if (rep.users) saveUsers();

    const delPosts = [];
    for (const po of posts.slice()) {
      if (!po || !po.id) continue;
      const byTest = po.uid && delUserIds.indexOf(po.uid) >= 0;
      if (!byTest) continue;
      delPosts.push(po.id);
      backup.posts.push(po);
    }
    for (const pid of delPosts) {
      if (deletePostById(pid)) { rep.posts += 1; }
    }
    const delStatuses = [];
    for (const st of statuses.slice()) {
      if (!st || !st.id) continue;
      if (st.uid && delUserIds.indexOf(st.uid) >= 0) { delStatuses.push(st.id); backup.statuses.push(st); }
    }
    if (delStatuses.length) {
      statuses = statuses.filter((st) => delStatuses.indexOf(st.id) < 0);
      saveStatuses();
      rep.statuses = delStatuses.length;
    }
    let comments = 0;
    for (const po of posts) {
      if (!po || !Array.isArray(po.comments)) continue;
      const before = po.comments.length;
      po.comments = po.comments.filter((c) => !(c && c.uid && delUserIds.indexOf(c.uid) >= 0));
      comments += before - po.comments.length;
    }
    if (comments) { rep.comments = comments; savePosts(); }

    for (const room of rooms) {
      const members = Array.isArray(room.members) ? room.members : [];
      if (members.some((id) => ownerIds.indexOf(String(id)) >= 0)) rep.keptOwnerRooms += 1;
    }
    cleanupReport = rep;
    try { writeJson(path.join(DATA, 'cleanup-3.29.json'), rep); } catch (e) { }
    if (SB_ON) { cache.set('cleanup_backup_3_29', backup); scheduleSave('cleanup_backup_3_29', backup); }
    console.log('cleanup 3.29: rooms=' + rep.rooms + ' messages=' + rep.messages + ' users=' + rep.users + ' posts=' + rep.posts + ' statuses=' + rep.statuses + ' comments=' + rep.comments + ' keptOwnerRooms=' + rep.keptOwnerRooms);
  } catch (e) {
    console.error('cleanup failed:', e && e.message);
  }
  return cleanupReport;
}

// ===== calls signaling (3.30) =====
// signaling only: SDP/ICE live in memory for the life of the call and are dropped when it ends.
// nothing about the call content, ip or user agent is stored.
const calls = new Map();
// ===== 4.141: سجل المكالمات =====
// بيتكتب أول ما المكالمة ترن (عشان اللي ماردش يبان missed)، وبيتحدث لما تترد أو تترفض أو تخلص.
// مفيش محتوى المكالمة ولا IP ولا جهاز — بيانات المكالمة بس.
const CALL_LOG_MAX = 1000;
const CALL_LOG_DAYS = 90;
const CALL_RING_TIMEOUT_MS = 60000;
function saveCallLog() { writeJson(path.join(DATA, 'calls.json'), callLog); }
function callLogPrune() {
  const cutoff = Date.now() - CALL_LOG_DAYS * 24 * 60 * 60 * 1000;
  callLog = callLog.filter((r) => r && r.id && Date.parse(r.createdAt || '') >= cutoff);
  if (callLog.length > CALL_LOG_MAX) callLog = callLog.slice(callLog.length - CALL_LOG_MAX);
}
function callLogUpsert(c) {
  if (!c || !c.id) return;
  const rec = {
    id: String(c.id), from: String(c.from), to: String(c.to),
    kind: c.kind === 'video' ? 'video' : 'audio', state: c.state,
    createdAt: c.createdAt || new Date().toISOString(),
    startedAt: c.startedAt || null, endedAt: c.endedAt || null
  };
  const i = callLog.findIndex((x) => x && String(x.id) === rec.id);
  if (i >= 0) callLog[i] = rec; else callLog.push(rec);
  callLogPrune();
  saveCallLog();
}
function callLogFinalize(id) {
  const rec = callLog.find((x) => x && String(x.id) === String(id));
  if (!rec) return;
  if (rec.state === 'active') { rec.state = 'ended'; saveCallLog(); return; }
  if (rec.state === 'ringing') { rec.state = 'missed'; saveCallLog(); }
}
function callLogView(rec, meId) {
  const incoming = String(rec.to) === String(meId);
  const peerId = incoming ? rec.from : rec.to;
  const peer = userBrief(userById(peerId));
  const st = rec.startedAt ? Date.parse(rec.startedAt) : 0;
  const en = rec.endedAt ? Date.parse(rec.endedAt) : 0;
  let state = rec.state || 'ended';
  if (state === 'ringing' && !rec.startedAt) {
    const created = Date.parse(rec.createdAt || 0);
    if (!created || (Date.now() - created) > CALL_RING_TIMEOUT_MS) state = 'missed';
  }
  return {
    id: String(rec.id),
    peer: peer,
    direction: incoming ? 'in' : 'out',
    kind: rec.kind === 'video' ? 'video' : 'audio',
    state: state,
    startedAt: rec.startedAt || null,
    endedAt: rec.endedAt || null,
    durationSec: (st && en && en > st) ? Math.round((en - st) / 1000) : 0
  };
}
function callById(id) { return calls.get(String(id || '')) || null; }
function callPayload(c) {
  return { id: c.id, state: c.state, from: c.from, to: c.to, kind: c.kind, startedAt: c.startedAt || null, endedAt: c.endedAt || null };
}
function callWake(c) {
  const list = c.waiters || [];
  c.waiters = [];
  for (const fn of list) { try { fn(); } catch (e) { } }
}
function callsPurge() {
  const now = Date.now();
  for (const pair of calls.entries()) {
    const id = pair[0];
    const c = pair[1];
    const ended = c.endedAt ? Date.parse(c.endedAt) : 0;
    const created = c.createdAt ? Date.parse(c.createdAt) : now;
    if (ended && now - ended > 120000) calls.delete(id);
    else if (!c.startedAt && !ended && now - created > 300000) { callLogFinalize(id); calls.delete(id); }
    else if (c.startedAt && !ended && now - created > 6 * 60 * 60 * 1000) { callLogFinalize(id); calls.delete(id); }
  }
}

function statusPage(req) {
  // العنوان اللي بيتعرض لازم يكون العنوان اللي التليفون يقدر يوصله فعلاً:
  // لو السيرفر مستضاف على نت، بنعرض عنوانه العام مش عنوان الشبكة المحلية.
  const host = (req && req.headers && req.headers.host) ? String(req.headers.host) : '';
  const hostOnly = host.split(':')[0];
  const isLocalHost = !hostOnly || hostOnly === 'localhost' || hostOnly === '127.0.0.1'
    || /^10\./.test(hostOnly) || /^192\.168\./.test(hostOnly) || /^172\.(1[6-9]|2\d|3[01])\./.test(hostOnly);
  let urls;
  let note = '';
  if (process.env.PUBLIC_URL) {
    urls = [String(process.env.PUBLIC_URL).replace(/\/+$/, '')];
  } else if (!isLocalHost) {
    const proto = (req.headers['x-forwarded-proto'] === 'https' || /onrender\.com$/i.test(hostOnly)) ? 'https' : 'http';
    urls = [proto + '://' + host];
  } else {
    const addrs = lanAddresses();
    urls = (addrs.length ? addrs : ['127.0.0.1']).map((a) => 'http://' + a + ':' + PORT);
    note = '<p>سيب الجهاز والشاشة شغالين على نفس شبكة الواي فاي مع التليفونات.</p>';
  }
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
    + note + '</html>';
}

const server = http.createServer(async (req, res) => {
  const url = parseUrl(req);
  const p = url.pathname;

  if (req.method === 'OPTIONS') return send(res, 204, '');

  // ===== rate limits (3.35) =====
  try {
    const ip = clientIp(req);
    const tooMany = (name, max, win) => !rateLimit(name + ':' + ip, max, win);
    if (req.method === 'POST' && (p === '/api/login' || p === '/api/register') && tooMany('auth', 12, 60000)) {
      return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
    }
    if (req.method === 'POST' && p === '/api/login/2fa' && tooMany('login2fa', 20, 60000)) {
      return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
    }
    if (req.method === 'POST' && p === '/api/me/password' && tooMany('pwchange', 10, 60000)) {
      return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
    }
    if (req.method === 'POST' && (p === '/api/admin/login' || p === '/api/admin/setup') && tooMany('adminauth', 8, 60000)) {
      return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
    }
    if (p === '/api/upload' && req.method === 'POST' && tooMany('upload', 40, 60000)) {
      return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
    }
    if (req.method === 'POST' && (/\/comments$/.test(p) || /\/messages$/.test(p) || /^\/api\/posts$/.test(p) || /^\/api\/statuses$/.test(p)) && tooMany('write', 80, 60000)) {
      return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
    }
    if (req.method === 'POST' && /^\/api\/reports$/.test(p) && tooMany('report', 20, 60000)) {
      return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
    }
  } catch (e) { }

  try {
    if (p === '/' && req.method === 'GET') {
      return send(res, 200, statusPage(req), { 'Content-Type': 'text/html; charset=utf-8' });
    }
    // ===== rooms inventory / delete (x-admin, 3.31) =====
    if ((p === '/api/admin/rooms' || /^\/api\/admin\/rooms\/[^/]+$/.test(p)) && CRASH_KEY && String(req.headers['x-admin'] || '') === CRASH_KEY) {
      if (p === '/api/admin/rooms' && req.method === 'GET') {
        const out = rooms.map((r) => {
          const members = (r.members || []).map((id) => {
            const u = userById(id);
            return u ? { id: String(u.id), username: u.username || '', displayName: u.displayName || '', verified: u.verified === true } : { id: String(id), username: '', displayName: '', verified: false };
          });
          const msgs = messagesOf(r.id, 0, 1000000);
          const last = msgs.length ? msgs[msgs.length - 1] : null;
          return {
            id: String(r.id),
            name: String(r.name || ''),
            kind: String(r.kind || 'room'),
            createdBy: r.createdBy ? String(r.createdBy) : null,
            createdAt: r.createdAt || null,
            members: members,
            messages: msgs.length,
            lastMessageAt: last ? (last.at || null) : null,
            lastMessageType: last ? (last.type || 'text') : null,
            lastMessagePreview: last ? String(last.text == null ? '' : last.text).slice(0, 60) : ''
          };
        });
        out.sort((a, b) => (b.messages - a.messages));
        return send(res, 200, { ok: true, count: out.length, ownerIds: ADMIN_UIDS, rooms: out });
      }
      const mDel = /^\/api\/admin\/rooms\/([^/]+)$/.exec(p);
      if (mDel && req.method === 'DELETE') {
        const rid = mDel[1];
        const room = roomById(rid);
        if (!room) return fail(res, 404, 'room_not_found');
        const before = messagesOf(rid, 0, 1000000).length;
        const okDel = deleteRoomById(rid);
        return send(res, 200, { ok: !!okDel, deletedRoom: rid, deletedMessages: before });
      }
      return fail(res, 405, 'method_not_allowed');
    }
    // ===== admin purge: gibberish messages + delete users (3.32) =====
    if (p === '/api/admin/purge' && CRASH_KEY && String(req.headers['x-admin'] || '') === CRASH_KEY && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const dry = !!body.dry;
      const what = String(body.what || 'gibberish');
      const counts = {};
      const bump = (k, n) => { counts[k] = (counts[k] || 0) + n; };
      if (what === 'gibberish') {
        const roomHits = [];
        for (const r of rooms.slice()) {
          const list = messagesOf(r.id, 0, 1000000).slice();
          const keep = [];
          const drop = [];
          for (const m of list) { if (isGibberishMsg(m.text)) drop.push(m); else keep.push(m); }
          if (!drop.length) continue;
          roomHits.push({ roomId: String(r.id), roomName: String(r.name || ''), dropped: drop.length, samples: drop.slice(0, 5).map((m) => String(m.text || '').slice(0, 40)) });
          bump('messages', drop.length);
          if (!dry) { rewriteRoomMessages(r.id, keep); bump('notifications', purgeNotifsForRoom(r.id)); }
        }
        const junkRooms = rooms.filter((r) => isGibberishMsg(r.name));
        for (const r of junkRooms) {
          bump('rooms', 1);
          bump('messages', messagesOf(r.id, 0, 1000000).length);
          if (!dry) { purgeNotifsForRoom(r.id); deleteRoomById(r.id); }
        }
        return send(res, 200, { ok: true, dry, ver: SERVER_VER, what, counts, rooms: roomHits, junkRooms: junkRooms.map((r) => ({ id: String(r.id), name: String(r.name || '') })) });
      }
      if (what === 'probe') {
        const strs = Array.isArray(body.strings) ? body.strings.map((x) => String(x)) : [];
        return send(res, 200, { ok: true, ver: SERVER_VER, results: strs.map((x) => ({ s: x, gib: isGibberishMsg(x), chars: Array.from(String(x).replace(/[\s\p{P}\p{S}]/gu, '')) })) });
      }
      if (what === 'members') {
        const fixed = [];
        for (const r of rooms.slice()) {
          const mem = Array.isArray(r.members) ? r.members.map((x) => String(x)) : [];
          const keep = mem.filter((id) => !!userById(id));
          const drop = mem.filter((id) => !userById(id));
          if (!drop.length) continue;
          fixed.push({ roomId: String(r.id), name: String(r.name || ''), removed: drop.length, remaining: keep.length, droppedIds: drop.slice(0, 20) });
          bump('memberships', drop.length);
          if (!dry) { r.members = keep; saveRooms(); }
        }
        return send(res, 200, { ok: true, dry, ver: SERVER_VER, what, counts, rooms: fixed });
      }
      if (what === 'users') {
        const names = Array.isArray(body.usernames) ? body.usernames.map((x) => String(x || '').replace(/^@/, '').trim().toLowerCase()).filter(Boolean) : [];
        if (!names.length) return fail(res, 400, 'no_usernames');
        const targets = users.filter((u) => names.indexOf(String(u.username || '').toLowerCase()) >= 0);
        const tids = targets.map((u) => String(u.id));
        const keptRooms = [];
        for (const tid of tids) {
          const myRooms = rooms.filter((r) => (r.members || []).map(String).indexOf(tid) >= 0);
          for (const r of myRooms.slice()) {
            const others = (r.members || []).map(String).filter((x) => x !== tid);
            const realOthers = others.filter((id) => { const u = userById(id); return !!(u && String(u.username || '').trim()); });
            if ((r.kind || 'room') === 'dm' && realOthers.length === 0) {
              bump('rooms', 1);
              bump('messages', messagesOf(r.id, 0, 1000000).length);
              if (!dry) { purgeNotifsForRoom(r.id); deleteRoomById(r.id); }
            } else {
              const list = messagesOf(r.id, 0, 1000000).slice();
              const keep = list.filter((m) => String(m.uid || '') !== tid);
              const dropN = list.length - keep.length;
              bump('messages', dropN);
              bump('memberships', 1);
              if (!dry) { rewriteRoomMessages(r.id, keep); r.members = (r.members || []).filter((x) => String(x) !== tid); saveRooms(); }
              keptRooms.push({ roomId: String(r.id), name: String(r.name || ''), kind: String(r.kind || 'room'), removedMessages: dropN, remainingMembers: (r.members || []).length, remainingMessages: (dry ? list.length - dropN : keep.length) });
            }
          }
          if (!dry) {
            users = users.filter((u) => String(u.id) !== tid);
            saveUsers();
            for (const k of Object.keys(sessions)) { if (sessions[k] && String(sessions[k].uid || sessions[k].userId || '') === tid) delete sessions[k]; }
            saveSessions();
            for (const k of Object.keys(reads)) { if (String(k) === tid) { delete reads[k]; bump('reads', 1); } }
            saveReads();
            for (const k of Object.keys(pushTokens)) { if (String(k) === tid) { delete pushTokens[k]; bump('pushTokens', 1); } }
            savePushTokens();
            for (const k of Object.keys(views)) { const v = views[k]; if (v && typeof v === 'object' && Array.isArray(v.by)) { const before = v.by.length; v.by = v.by.filter((x) => String(x) !== tid); if (v.by.length !== before) bump('views', before - v.by.length); } }
            saveViews();
            const beforeSaved = Object.keys(savedPosts).length;
            for (const k of Object.keys(savedPosts)) { const arr = savedPosts[k]; if (Array.isArray(arr)) savedPosts[k] = arr.filter((x) => String(x && x.uid || '') !== tid); }
            if (Object.keys(savedPosts).length !== beforeSaved) saveSaved();
            const beforeStatuses = statuses.length;
            statuses = statuses.filter((x) => String(x && x.uid || '') !== tid);
            if (statuses.length !== beforeStatuses) { bump('statuses', beforeStatuses - statuses.length); saveStatuses(); }
            bump('notifications', purgeUserNotifs(tid));
            let unfollowed = 0;
            for (const u of users) {
              for (const f of ['followers', 'following', 'blocked', 'blockedBy']) {
                if (Array.isArray(u[f])) { const b = u[f].length; u[f] = u[f].filter((x) => String(x) !== tid); unfollowed += b - u[f].length; }
              }
            }
            for (const pg of pages) { if (Array.isArray(pg.followers)) { const b = pg.followers.length; pg.followers = pg.followers.filter((x) => String(x) !== tid); unfollowed += b - pg.followers.length; } }
            if (unfollowed) { bump('followRows', unfollowed); saveUsers(); savePages(); }
            bump('users', 1);
          }
        }
        return send(res, 200, { ok: true, dry, ver: SERVER_VER, what, counts, targets: targets.map((u) => ({ id: String(u.id), username: String(u.username || ''), displayName: String(u.displayName || '') })), keptRooms });
      }
      return fail(res, 400, 'unknown_what');
    }
    // ===== calls signaling (3.30) =====
    // 4.141: سجل مكالمات المستخدم — الأحدث الأول، ومحدش بيشوف مكالمات حد تاني
    if (p === '/api/calls' && req.method === 'GET') {
      const meLog = authUser(req, url);
      if (!meLog) return fail(res, 401, 'unauthorized');
      callsPurge();
      const limRaw = Number(url.searchParams.get('limit') || 50);
      const lim = Math.max(1, Math.min(Number.isFinite(limRaw) && limRaw > 0 ? Math.trunc(limRaw) : 50, 200));
      const mine = callLog
        .filter((r) => r && (String(r.from) === String(meLog.id) || String(r.to) === String(meLog.id)))
        .sort((a, b) => (Date.parse(b.createdAt || 0) - Date.parse(a.createdAt || 0)))
        .slice(0, lim)
        .map((r) => callLogView(r, meLog.id));
      return send(res, 200, { ok: true, count: mine.length, calls: mine });
    }
    if (p === '/api/calls' && req.method === 'POST') {
      const meCall = authUser(req, url);
      if (!meCall) return fail(res, 401, 'unauthorized');
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const toId = String(body.to || '').trim();
      const kind = String(body.kind || 'audio') === 'video' ? 'video' : 'audio';
      const peer = userById(toId);
      if (!peer) return fail(res, 404, 'user_not_found');
      if (String(peer.id) === String(meCall.id)) return fail(res, 400, 'self_call');
      callsPurge();
      const c = { id: 'call_' + newId(), from: String(meCall.id), to: String(peer.id), kind: kind, state: 'ringing', createdAt: new Date().toISOString(), startedAt: null, endedAt: null, seq: 0, signals: [], waiters: [] };
      calls.set(c.id, c);
      callLogUpsert(c);
      try { fcmSendToUser(peer.id, { type: 'call', callId: c.id, from: String(meCall.id), kind: kind, state: 'ringing' }); } catch (e) { }
      return send(res, 200, { ok: true, callId: c.id, state: c.state });
    }
    const mCall = /^\/api\/calls\/([^/]+)(\/[a-z]+)?$/.exec(p);
    if (mCall) {
      const meCall = authUser(req, url);
      if (!meCall) return fail(res, 401, 'unauthorized');
      const c = callById(mCall[1]);
      if (!c) return fail(res, 404, 'call_not_found');
      if (String(c.from) !== String(meCall.id) && String(c.to) !== String(meCall.id)) return fail(res, 403, 'forbidden');
      const act = mCall[2] || '';
      if (act === '' && req.method === 'GET') return send(res, 200, { ok: true, call: callPayload(c) });
      if (act === '/accept' && req.method === 'POST') {
        if (c.state !== 'ringing') return fail(res, 409, 'bad_state');
        c.state = 'active';
        c.startedAt = new Date().toISOString();
        callWake(c);
        callLogUpsert(c);
        try { fcmSendToUser(c.from, { type: 'call', callId: c.id, state: 'active' }); } catch (e) { }
        return send(res, 200, { ok: true, state: c.state });
      }
      if (act === '/reject' && req.method === 'POST') {
        if (c.state === 'ended' || c.state === 'rejected') return send(res, 200, { ok: true, state: c.state });
        c.state = 'rejected';
        c.endedAt = new Date().toISOString();
        callWake(c);
        callLogUpsert(c);
        try { fcmSendToUser(c.from, { type: 'call', callId: c.id, state: 'rejected' }); } catch (e) { }
        return send(res, 200, { ok: true, state: c.state });
      }
      if (act === '/end' && req.method === 'POST') {
        if (c.state === 'ended') return send(res, 200, { ok: true, state: c.state });
        c.state = 'ended';
        c.endedAt = new Date().toISOString();
        callWake(c);
        callLogUpsert(c);
        try { fcmSendToUser(String(c.from) === String(meCall.id) ? c.to : c.from, { type: 'call', callId: c.id, state: 'ended' }); } catch (e) { }
        return send(res, 200, { ok: true, state: c.state });
      }
      if (act === '/signal' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const stype = String(body.type || '');
        if (stype !== 'offer' && stype !== 'answer' && stype !== 'ice') return fail(res, 400, 'bad_type');
        const payload = body.payload === undefined ? null : body.payload;
        const sizeTxt = typeof payload === 'string' ? payload : JSON.stringify(payload);
        if (sizeTxt && sizeTxt.length > 65536) return fail(res, 413, 'too_large');
        c.seq += 1;
        c.signals.push({ seq: c.seq, type: stype, payload: payload, at: new Date().toISOString() });
        if (c.signals.length > 200) c.signals = c.signals.slice(-200);
        callWake(c);
        return send(res, 200, { ok: true, seq: c.seq });
      }
      if (act === '/signal' && req.method === 'GET') {
        const after = Number(url.searchParams.get('after') || 0) || 0;
        const deadline = Date.now() + 20000;
        while (Date.now() < deadline) {
          if (c.signals.some((sg) => sg.seq > after)) break;
          if (c.state === 'ended' || c.state === 'rejected') break;
          await new Promise((resolve) => { c.waiters.push(resolve); setTimeout(resolve, 1000); });
        }
        const fresh = c.signals.filter((sg) => sg.seq > after);
        return send(res, 200, { ok: true, seq: c.seq, state: c.state, signals: fresh });
      }
      return fail(res, 404, 'not_found');
    }
    // ===== crash reports (3.28) =====
    if (p === '/api/crash' && req.method === 'POST') {
      const ip = String(req.headers['x-forwarded-for'] || '').split(',')[0].trim() || 'unknown';
      if (!crashRateOk(ip)) return fail(res, 429, 'rate_limited');
      let buf = null;
      try { buf = await readBody(req, 64 * 1024); } catch (e) { return fail(res, 413, 'too_large'); }
      let body = {};
      if (buf && buf.length) {
        try { body = JSON.parse(buf.toString('utf8')); } catch (e) { return fail(res, 400, 'bad_json'); }
      }
      if (!body || typeof body !== 'object' || Array.isArray(body)) return fail(res, 400, 'bad_body');
      const clip = (v, n) => String(v == null ? '' : v).slice(0, n);
      const vcode = Number(body.versionCode);
      const rec = {
        id: 'cr_' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
        at: new Date().toISOString(),
        kind: clip(body.kind || 'crash', 16),
        message: clip(body.message, 4000),
        stack: clip(body.stack, 20000),
        thread: clip(body.thread, 120),
        screen: clip(body.screen, 120),
        version: clip(body.version || body.versionName, 40),
        versionCode: Number.isFinite(vcode) ? vcode : null,
        ts: body.ts == null ? null : (typeof body.ts === 'number' ? body.ts : clip(body.ts, 60))
      };
      crashes.push(rec);
      if (crashes.length > 50) crashes = crashes.slice(-50);
      saveCrashes();
      console.log('crash: ' + rec.kind + ' ' + rec.version + ' / ' + rec.screen + ' / ' + rec.message.slice(0, 80));
      return send(res, 200, { ok: true, id: rec.id, count: crashes.length });
    }
    if (p === '/api/crash/list' && req.method === 'GET') {
      if (!CRASH_KEY) return fail(res, 404, 'not_found');
      const given = String(req.headers['x-admin'] || '');
      if (given !== CRASH_KEY) return fail(res, 401, 'unauthorized');
      const list = crashes.slice().sort((a, b) => String((b && b.at) || '').localeCompare(String((a && a.at) || '')));
      return send(res, 200, { ok: true, count: list.length, crashes: list });
    }
    // ===== 4.88: ICE servers للمكالمات — من env بس =====
    if (p === '/api/turn-credentials' && req.method === 'GET') {
      const meTurn = authUser(req, url);
      if (!meTurn) return fail(res, 401, 'unauthorized');
      // 4.115: STUN from more than one source - Cloudflare is free and unlimited (no account), Google stays as fallback.
      const stunList = [];
      const envStun = String(process.env.STUN_URL || '').split(',').map((s) => s.trim()).filter(Boolean);
      for (const u of (envStun.length ? envStun : ['stun:stun.l.google.com:19302'])) stunList.push(u);
      if (stunList.indexOf('stun:stun.cloudflare.com:3478') < 0) stunList.push('stun:stun.cloudflare.com:3478');
      // 4.130: كل سيرفر بيرجع urls كـ array (الشكل اللي العميل بيقراه فعلاً) — قبل كده كانت string
      const ice = stunList.map((u) => ({ urls: [u] }));
      // 4.130: TURN حقيقي ببيانات مؤقتة. من غير مفاتيح = STUN بس، تمامًا زي 4.129 (تطبيق 4.95 ميتأثرش).
      let turn = null;
      try {
        turn = await turnIceFor(meTurn.id);
      } catch (e) {
        const msg = String((e && e.message) || e);
        turnLastError = /^(cloudflare|metered) \d+$/.test(msg) ? msg : 'provider_error';
        turn = null;
      }
      if (turn && turn.ice) ice.push(turn.ice);
      // 4.144: مدخل Open Relay (Metered) اتشال. الـ host بقى بيحل على 192.0.2.1 / 100::1 (عناوين محجوبة)
      // ومش بيرد على TURN Allocate، فكان بيخلي العميل يحاول على سيرفر ميت. لحد ما يبقى فيه مزوّد حقيقي:
      // STUN بس، و turn:false بصراحة عشان العميل يعرف إنه مفيش relay.
      const payload = { ok: true, iceServers: ice, ttl: turn ? turn.ttl : 3600, turn: !!(turn && turn.ice) };
      if (turn && turn.ice) {
        payload.urls = turn.ice.urls;
        payload.username = turn.ice.username;
        payload.credential = turn.ice.credential;
      }
      return send(res, 200, payload);
    }
    if (p === '/api/health') {
      // 4.124: /api/health بقى للتشغيل بس — العدادات والإعدادات اتشالت ورا /api/admin/stats
      return send(res, 200, {
        ok: true, ver: SERVER_VER, maxUploadMb: MAX_UPLOAD_MB,
        b2: B2_ON ? 'on' : 'off', b2selftest: B2_ON ? b2State.selfTest : 'off',
        b2auth: B2_ON ? (b2State.authOk ? 'ok' : (b2State.authError ? 'failed' : 'pending')) : 'off',
        b2region: B2_ON ? B2_REGION : 'off',
        b2backed: B2_ON ? b2State.backed : 0, b2failed: B2_ON ? b2State.failed : 0,
        // 4.152: عدد حسابات الفحص اللي اتشالت في التنظيف اللي بيحصل مرة واحدة (من غير أي أسماء)
        tempCleanup: tempCleanupInfo ? { removed: Number(tempCleanupInfo.removed) || 0, at: tempCleanupInfo.at || null } : null,
        time: new Date().toISOString()
      });
    }
    // نبضة يومية: قراءة صف واحد من Supabase بس، عشان المشروع المجاني ميتوقفش بعد أسبوع من السكون
    if (p === '/api/keepalive' && req.method === 'GET') {
      if (!SB_ON) return send(res, 200, { ok: true, storage: 'local', time: new Date().toISOString() });
      try {
        const kr = await fetch(SB_URL + '/rest/v1/kv?select=key&limit=1', { headers: sbHeaders() });
        if (!kr.ok) return send(res, 503, { ok: false, storage: 'supabase', status: kr.status, time: new Date().toISOString() });
        const krows = await kr.json();
        return send(res, 200, { ok: true, storage: 'supabase', rows: (krows || []).length, time: new Date().toISOString() });
      } catch (e) {
        return send(res, 503, { ok: false, storage: 'supabase', error: String((e && e.message) || e), time: new Date().toISOString() });
      }
    }
    if (p === '/api/settings' && req.method === 'GET') {
      return send(res, 200, { settings: publicSettings() });
    }
    // ===== 4.165: سياسة الخصوصية من السيرفر — نسخة وتاريخ ونص، وفاضية لحد ما تتكتب =====
    // مفيش أي نص متولّد هنا: اللي بيتكتب في اللوحة هو اللي بيتقرأ، ولو مفيش نص بيرجع فاضي
    if (p === '/api/legal/privacy' && req.method === 'GET') {
      const lg = settings.legal || {};
      const arTxt = String(settings.privacyAr || '');
      const enTxt = String(settings.privacyEn || '');
      return send(res, 200, {
        ok: true,
        version: Number(lg.version || 0),
        updatedAt: lg.updatedAt || null,
        filled: !!(arTxt.trim() || enTxt.trim()),
        title: 'سياسة الخصوصية',
        titleEn: 'Privacy Policy',
        text: arTxt,
        textEn: enTxt
      });
    }
    // ===== أدمن التطبيق (صاحب الحساب فقط عبر ADMIN_UID) =====
    if (p === '/api/admin/stats' || p === '/api/admin/reports' || p === '/api/admin/storage' || p === '/api/admin/storage/b2' || p === '/api/admin/users' || /^\/api\/admin\/users\/[^/]+\/(verify|suspend|unsuspend)$/.test(p) || /^\/api\/admin\/reports\/[^/]+\/resolve$/.test(p) || p === '/api/admin/posts' || /^\/api\/admin\/posts\/[^/]+$/.test(p) || /^\/api\/admin\/posts\/[^/]+\/comments\/[^/]+$/.test(p) || /^\/api\/admin\/statuses\/[^/]+$/.test(p) || /^\/api\/admin\/users\/[^/]+$/.test(p)) {
      // 4.172: جسر اللوحة — جلسة اللوحة (كلمة سر + تحقق بخطوتين) بقت كافية للمسارات دي،
      // بدل ما اللوحة تحتاج توكن حساب المالك. نفس الحارس القديم باقي لأي حد تاني.
      let meAdmin = null;
      if (adminAuthed(req, url)) {
        meAdmin = { id: 'panel-admin', panel: true };
      } else {
        meAdmin = authUser(req, url);
        if (!meAdmin) return fail(res, 401, 'unauthorized');
        if (!isAppOwner(meAdmin)) return fail(res, 403, 'forbidden');
      }
      if (p === '/api/admin/stats' && req.method === 'GET') {
        return send(res, 200, { ok: true, stats: adminStatsPayload() });
      }
      // 4.135: تقرير استخدام B2 — قراءة فقط
      if (p === '/api/admin/storage/b2' && req.method === 'GET') {
        if (!B2_ON) return send(res, 200, { ok: true, b2: { configured: false, reason: 'b2_not_configured' } });
        const force = String(url.searchParams.get('force') || '') === '1';
        const u = await b2Usage(force);
        const usedBytes = (u && u.bytes) || 0;
        const limitBytes = B2_FREE_MB * 1024 * 1024;
        return send(res, 200, { ok: true, b2: {
          configured: true, bucket: B2_BUCKET, endpoint: B2_ENDPOINT, region: B2_REGION,
          objects: (u && u.objects) || 0, usedBytes: usedBytes, usedMb: mbRound(usedBytes),
          limitMb: B2_FREE_MB, limitBytes: limitBytes,
          freeMb: mbRound(Math.max(0, limitBytes - usedBytes)),
          usedPct: limitBytes ? Math.round((usedBytes / limitBytes) * 1000) / 10 : 0,
          truncated: !!(u && u.truncated), usageError: (u && u.error) || null, selfTest: b2State.selfTest,
          auth: b2State.authOk ? 'ok' : (b2State.authError || 'pending'), endpoint: b2State.endpoint || B2_ENDPOINT,
          backed: b2State.backed, pending: b2State.pending, failed: b2State.failed,
          lastError: b2State.lastError || null, lastAt: b2State.lastAt || null
        } });
      }
      // 4.134: تقرير التخزين — قراءة فقط، مفيش أي مسح
      // 4.139: علامة التوثيق — صاحب التطبيق بس اللي بيقدر يظبطها أو يشيلها
      const mAVer = /^\/api\/admin\/users\/([^/]+)\/verify$/.exec(p);
      if (mAVer && req.method === 'POST') {
        const bodyVer = await readJsonBody(req);
        if (!bodyVer) return fail(res, 400, 'bad_json');
        const targetVer = userById(mAVer[1]);
        if (!targetVer) return fail(res, 404, 'user_not_found');
        targetVer.verified = (bodyVer.verified === undefined) ? true : !!bodyVer.verified;
        targetVer.verifiedAt = targetVer.verified ? new Date().toISOString() : null;
        saveUsers();
        return send(res, 200, { ok: true, user: { id: targetVer.id, username: targetVer.username, verified: targetVer.verified === true, verifiedAt: targetVer.verifiedAt || null } });
      }
      if (p === '/api/admin/storage' && req.method === 'GET') {
        const usedNow = appStorageBytes();
        let newest = null; let oldest = null;
        for (const k of Object.keys(fileMeta)) {
          const fm = fileMeta[k];
          if (!fm || !fm.createdAt) continue;
          if (!newest || fm.createdAt > newest) newest = fm.createdAt;
          if (!oldest || fm.createdAt < oldest) oldest = fm.createdAt;
        }
        return send(res, 200, { ok: true, storage: {
          usedBytes: usedNow, usedMb: mbRound(usedNow),
          limitMb: APP_STORAGE_MB, limitBytes: APP_STORAGE_BYTES,
          freeMb: mbRound(Math.max(0, APP_STORAGE_BYTES - usedNow)),
          usedPct: APP_STORAGE_BYTES ? Math.round((usedNow / APP_STORAGE_BYTES) * 1000) / 10 : 0,
          files: Object.keys(fileMeta).filter(function (k) { return !!fileMeta[k]; }).length,
          maxUploadMb: MAX_UPLOAD_MB,
          newestFileAt: newest, oldestFileAt: oldest,
          backend: SB_ON ? 'supabase' : 'local'
        } });
      }
      if (p === '/api/admin/reports' && req.method === 'GET') {
        const want = String(url.searchParams.get('status') || 'open').toLowerCase();
        const rows = reports.filter((r) => !!r && (want === 'all' ? true : String(r.status || 'open') === want));
        rows.sort((a, b) => String(b.at || '').localeCompare(String(a.at || '')));
        const list = rows.slice(0, 200).map(adminReportPayload);
        return send(res, 200, { ok: true, status: want, count: list.length, total: rows.length, reports: list });
      }
      const mARes = /^\/api\/admin\/reports\/([^/]+)\/resolve$/.exec(p);
      if (mARes && req.method === 'POST') {
        const rec = reports.find((r) => r && r.id === mARes[1]);
        if (!rec) return fail(res, 404, 'report_not_found');
        rec.status = 'resolved';
        rec.resolvedAt = new Date().toISOString();
        rec.resolvedBy = meAdmin.id;
        saveReports();
        return send(res, 200, { ok: true, report: adminReportPayload(rec) });
      }
      // 4.176: قائمة المنشورات للوحة — بحث بالكلام أو بصاحب المنشور
      if (p === '/api/admin/posts' && req.method === 'GET') {
        const qP = String(url.searchParams.get('q') || '').trim().toLowerCase();
        const limitP = Math.min(200, Math.max(1, Math.floor(Number(url.searchParams.get('limit')) || 50)));
        const offsetP = Math.max(0, Math.floor(Number(url.searchParams.get('offset')) || 0));
        const repByPost = {};
        for (const r of reports) { if (r && r.postId) { const k = String(r.postId); repByPost[k] = (repByPost[k] || 0) + 1; } }
        let rowsP = posts.filter((x) => !!x).map((po) => adminPostRow(po, repByPost));
        if (qP) rowsP = rowsP.filter((r) => String(r.text || '').toLowerCase().indexOf(qP) >= 0 || String(r.authorName || '').toLowerCase().indexOf(qP) >= 0 || String(r.authorUsername || '').toLowerCase().indexOf(qP) >= 0);
        rowsP.sort((a, b) => String(b.createdAt || '').localeCompare(String(a.createdAt || '')));
        const totalP = rowsP.length;
        const pageP = rowsP.slice(offsetP, offsetP + limitP);
        return send(res, 200, { ok: true, q: qP, total: totalP, count: pageP.length, posts: pageP });
      }
      const mAPost = /^\/api\/admin\/posts\/([^/]+)$/.exec(p);
      if (mAPost && req.method === 'GET') {
        const postG = posts.find((x) => x && x.id === mAPost[1]);
        if (!postG) return fail(res, 404, 'post_not_found');
        return send(res, 200, { ok: true, post: adminPostDetail(postG) });
      }
      if (mAPost && req.method === 'DELETE') {
        if (!deletePostById(mAPost[1])) return fail(res, 404, 'post_not_found');
        return send(res, 200, { ok: true, deleted: { post: mAPost[1] } });
      }
      const mACmt = /^\/api\/admin\/posts\/([^/]+)\/comments\/([^/]+)$/.exec(p);
      if (mACmt && req.method === 'DELETE') {
        const postC = posts.find((x) => x && x.id === mACmt[1]);
        if (!postC) return fail(res, 404, 'post_not_found');
        const listC = Array.isArray(postC.comments) ? postC.comments : [];
        const idxC = listC.findIndex((c) => String(c && c.id) === String(mACmt[2]));
        if (idxC < 0) return fail(res, 404, 'comment_not_found');
        listC.splice(idxC, 1);
        postC.comments = listC;
        savePosts();
        return send(res, 200, { ok: true, deleted: { post: postC.id, comment: String(mACmt[2]) } });
      }
      const mAStat = /^\/api\/admin\/statuses\/([^/]+)$/.exec(p);
      if (mAStat && req.method === 'DELETE') {
        const idxS = statuses.findIndex((x) => x && String(x.id) === String(mAStat[1]));
        if (idxS < 0) return fail(res, 404, 'status_not_found');
        const kS = viewKey('status', mAStat[1]);
        if (views[kS]) { delete views[kS]; saveViews(); }
        statuses.splice(idxS, 1);
        saveStatuses();
        return send(res, 200, { ok: true, deleted: { status: String(mAStat[1]) } });
      }
      // 4.173: قائمة المستخدمين + البحث — نفس شكل الصف اللي بيرجع للبحث وللقائمة
      if (p === '/api/admin/users' && req.method === 'GET') {
        const q = String(url.searchParams.get('q') || '').trim().toLowerCase();
        const limit = Math.min(200, Math.max(1, Math.floor(Number(url.searchParams.get('limit')) || 50)));
        const offset = Math.max(0, Math.floor(Number(url.searchParams.get('offset')) || 0));
        const countsU = adminUserCounts();
        let rowsU = users.map((u) => adminUserRow(u, countsU));
        if (q) rowsU = rowsU.filter((r) => String(r.username || '').toLowerCase().indexOf(q) >= 0 || String(r.displayName || '').toLowerCase().indexOf(q) >= 0 || String(r.id) === q);
        rowsU.sort((a, b) => String(b.createdAt || '').localeCompare(String(a.createdAt || '')));
        const totalU = rowsU.length;
        const pageU = rowsU.slice(offset, offset + limit);
        return send(res, 200, { ok: true, q: q, total: totalU, count: pageU.length, users: pageU });
      }
      const mASus = /^\/api\/admin\/users\/([^/]+)\/suspend$/.exec(p);
      if (mASus && req.method === 'POST') {
        const targetSus = userById(mASus[1]);
        if (!targetSus) return fail(res, 404, 'user_not_found');
        if (isAppOwner(targetSus)) return fail(res, 400, 'cannot_suspend_owner');
        const bodySus = await readJsonBody(req);
        if (!bodySus) return fail(res, 400, 'bad_json');
        const daysSus = Math.floor(Number(bodySus.days));
        if (!(daysSus >= 1 && daysSus <= 365)) return fail(res, 400, 'days_invalid');
        targetSus.suspendedUntil = new Date(Date.now() + daysSus * 24 * 3600 * 1000).toISOString();
        targetSus.suspendedReason = String(bodySus.reason || '').slice(0, 300) || null;
        targetSus.suspendedAt = new Date().toISOString();
        targetSus.suspendedBy = meAdmin.id || 'panel';
        saveUsers();
        const killedSus = killSessionsOf(targetSus.id);
        return send(res, 200, { ok: true, revokedSessions: killedSus, user: { id: targetSus.id, username: targetSus.username, suspended: true, suspendedUntil: targetSus.suspendedUntil, suspendedReason: targetSus.suspendedReason } });
      }
      const mAUn = /^\/api\/admin\/users\/([^/]+)\/unsuspend$/.exec(p);
      if (mAUn && req.method === 'POST') {
        const targetUn = userById(mAUn[1]);
        if (!targetUn) return fail(res, 404, 'user_not_found');
        targetUn.suspendedUntil = null;
        targetUn.suspendedReason = null;
        targetUn.suspendedAt = null;
        targetUn.suspendedBy = null;
        saveUsers();
        return send(res, 200, { ok: true, user: { id: targetUn.id, username: targetUn.username, suspended: false, suspendedUntil: null, suspendedReason: null } });
      }
      const mAUser = /^\/api\/admin\/users\/([^/]+)$/.exec(p);
      if (mAUser && req.method === 'GET') {
        const targetGet = userById(mAUser[1]);
        if (!targetGet) return fail(res, 404, 'user_not_found');
        return send(res, 200, { ok: true, user: adminUserDetail(targetGet) });
      }
      if (mAUser && req.method === 'DELETE') {
        const target = userById(mAUser[1]);
        if (!target) return fail(res, 404, 'user_not_found');
        if (isAppOwner(target)) return fail(res, 400, 'cannot_delete_owner');
        const deleted = await adminPurgeUser(target);
        return send(res, 200, { ok: true, deleted: deleted });
      }
      return fail(res, 404, 'not_found');
    }

    // ===== لوحة التحكم =====
    if ((p === '/admin' || p === '/admin/') && req.method === 'GET') {
      return send(res, 200, adminPage(), { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
    }
    // 4.118: من غير توكن مش بنقول غير needsSetup — مفيش داعي نعلن تفاصيل السيرفر
    if (p === '/api/admin/state') {
      const stAuthed = adminAuthed(req, url);
      // 4.167: الرد ده لازم يقول التخزين حتى للي مش داخل، وإلا اللوحة تفضل «جارٍ الاتصال…»
      if (!stAuthed) return send(res, 200, { needsSetup: !adminIsSet(), authed: false, storage: SB_ON ? 'supabase' : 'local' });
      return send(res, 200, {
        needsSetup: false,
        authed: true,
        storage: SB_ON ? 'supabase' : 'local',
        appName: settings.appName || DEFAULT_SETTINGS.appName
      });
    }
    if (p === '/api/admin/setup' && req.method === 'POST') {
      if (adminIsSet()) return fail(res, 409, 'already_setup');
      // 4.118: مفيش setup من غير مفتاح ENV أو حساب المالك — الباب اللي أي حد يسبق فيه اتقفل
      const setupKey = String(process.env.ADMIN_SETUP_KEY || '').trim();
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      let setupAllowed = false;
      if (setupKey && String(body.setupKey || '') === setupKey) setupAllowed = true;
      if (!setupAllowed) {
        const meSetup = authUser(req, url);
        if (meSetup && isAppOwner(meSetup)) setupAllowed = true;
      }
      if (!setupAllowed) return fail(res, 403, setupKey ? 'setup_key_required' : 'setup_owner_required');
      if (String(body.password || '').length < 8) return fail(res, 400, 'password_short');
      await setAdminPassword(body.password);
      return send(res, 200, { token: newAdminToken() });
    }
    if (p === '/api/admin/login' && req.method === 'POST') {
      // 4.179: اللوحة كانت من غير أي حد للمحاولات — كلمة سر واحدة هي كل الأمان، فتخمينها كان مفتوح
      if (!rateLimit('adminlogin:ip:' + clientIp(req), 8, 60000)) return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      if (!adminIsSet()) return fail(res, 409, 'not_setup');
      if (!adminPasswordOk(body.password)) return fail(res, 401, 'bad_password');
      // 4.162: لو التحقق بخطوتين شغال، كلمة السر لوحدها مبقتش كفاية — تذكرة قصيرة وبعدها الكود
      if (adminTotpEnabled()) {
        const ch = crypto.randomBytes(18).toString('hex');
        adminChallenges.set(ch, { at: Date.now(), tries: 0 });
        for (const kv of adminChallenges.entries()) if (Date.now() - kv[1].at > 5 * 60 * 1000) adminChallenges.delete(kv[0]);
        return send(res, 200, { twoFactorRequired: true, challenge: ch, expiresInSec: 300 });
      }
      return send(res, 200, { token: newAdminToken() });
    }
    if (p === '/api/admin/login/2fa' && req.method === 'POST') {
      if (!rateLimit('admin2fa:ip:' + clientIp(req), 12, 60000)) return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const cid = String(body.challenge || '');
      const rec = adminChallenges.get(cid);
      if (!rec) return fail(res, 401, 'challenge_invalid');
      if (Date.now() - rec.at > 5 * 60 * 1000) { adminChallenges.delete(cid); return fail(res, 401, 'challenge_expired'); }
      if (rec.tries >= 6) { adminChallenges.delete(cid); return fail(res, 429, 'too_many_tries'); }
      rec.tries++;
      const secret = (settings.adminTotp || {}).secret || '';
      let good = totpOk(secret, body.code);
      if (!good) good = await consumeRecoveryCode(body.code);
      if (!good) return fail(res, 401, 'code_invalid');
      adminChallenges.delete(cid);
      return send(res, 200, { token: newAdminToken() });
    }
    if (p.indexOf('/api/admin/') === 0) {
      if (!adminAuthed(req, url)) return fail(res, 401, 'unauthorized');
      if (p === '/api/admin/logout' && req.method === 'POST') {
        const t = adminTokenOf(req, url);
        if (t) { delete adminSessions[t]; saveAdminSessions(); }
        return send(res, 200, { ok: true });
      }
      // ===== 4.162: إدارة التحقق بخطوتين =====
      if (p === '/api/admin/2fa/status' && req.method === 'GET') {
        return send(res, 200, { enabled: adminTotpEnabled(), pending: !!(settings.adminTotpPending && settings.adminTotpPending.secret), recoveryLeft: recoveryLeftCount() });
      }
      if (p === '/api/admin/2fa/setup' && req.method === 'POST') {
        if (adminTotpEnabled()) return fail(res, 409, 'already_enabled');
        const secret = b32Encode(crypto.randomBytes(20));
        await saveSettings(Object.assign({}, settings, { adminTotpPending: { secret: secret, at: new Date().toISOString() } }));
        const otpauth = 'otpauth://totp/' + encodeURIComponent('TOPY One admin') + '?secret=' + secret + '&issuer=' + encodeURIComponent('TOPY One') + '&algorithm=SHA1&digits=6&period=30';
        return send(res, 200, { ok: true, secret: secret, otpauth: otpauth, digits: 6, period: 30 });
      }
      if (p === '/api/admin/2fa/enable' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const pend = settings.adminTotpPending;
        if (!pend || !pend.secret) return fail(res, 400, 'setup_required');
        if (!totpOk(pend.secret, body.code)) return fail(res, 400, 'code_invalid');
        const codes = recoveryCodesNew(8);
        await saveSettings(Object.assign({}, settings, {
          adminTotp: { secret: pend.secret, enabledAt: new Date().toISOString() },
          adminRecovery: codes.map((c) => ({ h: recoveryHash(c), usedAt: null })),
          adminTotpPending: null
        }));
        return send(res, 200, { ok: true, enabled: true, recoveryCodes: codes });
      }
      if (p === '/api/admin/2fa/disable' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        if (!adminPasswordOk(body.password)) return fail(res, 401, 'bad_password');
        if (!adminTotpEnabled()) return send(res, 200, { ok: true, enabled: false });
        let good = totpOk((settings.adminTotp || {}).secret, body.code);
        if (!good) good = await consumeRecoveryCode(body.code);
        if (!good) return fail(res, 400, 'code_invalid');
        await saveSettings(Object.assign({}, settings, { adminTotp: null, adminRecovery: [], adminTotpPending: null }));
        return send(res, 200, { ok: true, enabled: false });
      }
      if (p === '/api/admin/data' && req.method === 'GET') {
        return send(res, 200, {
          settings: publicSettings(),
          users: users.map(publicUser),
          rooms: adminRoomsData(),
          reports: reports.slice(-200),
          storage: SB_ON ? 'supabase' : 'local',
          twoFactorEnabled: adminTotpEnabled()
        });
      }
      if (p === '/api/admin/settings' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const next = Object.assign({}, settings);
        if (typeof body.appName === 'string') {
          const n = body.appName.trim().slice(0, 30);
          if (n) next.appName = n;
        }
        for (const k of ['primaryColor', 'accentColor']) {
          if (typeof body[k] === 'string' && /^#[0-9a-fA-F]{6}$/.test(body[k])) next[k] = body[k];
        }
        if (typeof body.banner === 'string') next.banner = body.banner.slice(0, 300);
        if (typeof body.bannerOn === 'boolean') next.bannerOn = body.bannerOn;
        if (typeof body.privacyAr === 'string') next.privacyAr = body.privacyAr.slice(0, 20000);
        if (typeof body.privacyEn === 'string') next.privacyEn = body.privacyEn.slice(0, 20000);
        // 4.181: إعدادات التطبيق — تحقق صارم على السيرفر. الحقل الغايب = من غير تغيير،
        // والقيمة الغلط = 400 بأسماء الحقول، مش تجاهل صامت ولا تحويل نوع.
        const appSetRules = {
          app_description: { type: 'string', max: 300 },
          app_language: { type: 'enum', values: ['ar', 'en'] },
          launch_message_title: { type: 'string', max: 120 },
          launch_message_body: { type: 'string', max: 500 },
          launch_message_allow_dont_show: { type: 'bool' },
          launch_message_dont_show_default: { type: 'bool' },
          confirm_exit: { type: 'bool' },
          exit_message: { type: 'string', max: 200 },
          exit_notice_mode: { type: 'enum', values: ['off', 'default', 'custom'] },
          exit_notice_body: { type: 'string', max: 500 },
          keep_screen_on: { type: 'bool' },
          allow_screenshots: { type: 'bool' },
          block_rooted: { type: 'bool' },
          inactivity_reminder_days: { type: 'int', min: 0, max: 90 },
          open_links_in_app: { type: 'bool' },
          show_notification_icon: { type: 'bool' },
          theme_bg: { type: 'color' },
          theme_bg_2: { type: 'color' },
          theme_icon: { type: 'color' },
          theme_topbar_icon: { type: 'color' },
          theme_tab_active: { type: 'color' },
          theme_tab_inactive: { type: 'color' },
          theme_divider: { type: 'color' },
          theme_indicator: { type: 'color' },
          theme_indicator_style: { type: 'enum', values: ['line', 'none'] },
          theme_menu_line: { type: 'color' }
        };
        const appSetErrs = [];
        for (const keyApp of Object.keys(appSetRules)) {
          if (!Object.prototype.hasOwnProperty.call(body, keyApp)) continue;
          const ruleApp = appSetRules[keyApp];
          const valApp = body[keyApp];
          if (ruleApp.type === 'bool') {
            if (typeof valApp !== 'boolean') { appSetErrs.push({ field: keyApp, error: 'bad_boolean' }); continue; }
            next[keyApp] = valApp;
          } else if (ruleApp.type === 'string') {
            if (typeof valApp !== 'string') { appSetErrs.push({ field: keyApp, error: 'bad_string' }); continue; }
            next[keyApp] = valApp.slice(0, ruleApp.max);
          } else if (ruleApp.type === 'enum') {
            if (typeof valApp !== 'string' || ruleApp.values.indexOf(valApp) < 0) { appSetErrs.push({ field: keyApp, error: 'bad_value' }); continue; }
            next[keyApp] = valApp;
          } else if (ruleApp.type === 'color') {
            if (typeof valApp !== 'string') { appSetErrs.push({ field: keyApp, error: 'bad_color' }); continue; }
            const cApp = valApp.trim();
            if (cApp === '') { next[keyApp] = ''; continue; }
            if (!/^#([0-9a-fA-F]{6}|[0-9a-fA-F]{8})$/.test(cApp)) { appSetErrs.push({ field: keyApp, error: 'bad_color' }); continue; }
            next[keyApp] = cApp.toUpperCase();
          } else if (ruleApp.type === 'int') {
            if (typeof valApp !== 'number' || !Number.isInteger(valApp) || valApp < ruleApp.min || valApp > ruleApp.max) { appSetErrs.push({ field: keyApp, error: 'bad_integer' }); continue; }
            next[keyApp] = valApp;
          }
        }
        if (appSetErrs.length) return send(res, 400, { error: 'bad_setting', fields: appSetErrs });
        // 4.182: قاعدة الإخفاء. لو نص رسالة الفتح فاضي، العنوان بيتمسح معاه —
        // عشان مايتخزنش عنوان من غير نص، والتطبيق مايعرضش دايلوج فاضي.
        if (String(next.launch_message_body || '') === '') next.launch_message_title = '';
        // 4.182: رسالة الوداع — «مخصص» بنص فاضي بتتعامل كمقفول، مش رسالة فاضية.
        if (next.exit_notice_mode === 'custom' && String(next.exit_notice_body || '') === '') next.exit_notice_mode = 'off';
        // 4.183: تدرّج الخلفية محتاج لون بداية. من غير theme_bg مفيش تدرّج خالص.
        if (String(next.theme_bg || '') === '') next.theme_bg_2 = '';
        // 4.165: النسخة بتزيد لوحدها لما نص السياسة يتغير فعلاً — حفظ من غير تغيير مبيغيّرهاش
        if (next.privacyAr !== (settings.privacyAr || '') || next.privacyEn !== (settings.privacyEn || '')) {
          const prevLegal = settings.legal || {};
          next.legal = { version: Number(prevLegal.version || 0) + 1, updatedAt: new Date().toISOString() };
        }
        await saveSettings(next);
        return send(res, 200, { settings: publicSettings() });
      }
      if (p === '/api/admin/password' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body || String(body.password || '').length < 8) return fail(res, 400, 'password_short');
        await setAdminPassword(body.password);
        return send(res, 200, { ok: true });
      }
      if (p === '/api/admin/room' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body || !body.id) return fail(res, 400, 'bad_json');
        const room = roomById(body.id);
        if (!room) return fail(res, 404, 'room_not_found');
        if (body.delete) { deleteRoomById(room.id); return send(res, 200, { ok: true }); }
        if (typeof body.name === 'string') {
          const n = body.name.trim().slice(0, 100000);
          if (n.length < 2) return fail(res, 400, 'name_invalid');
          room.name = n;
        }
        if (typeof body.description === 'string') room.description = body.description.trim().slice(0, 200000);
        if (typeof body.emoji === 'string' && body.emoji.trim()) room.emoji = body.emoji.trim().slice(0, 8);
        saveRooms();
        return send(res, 200, { ok: true });
      }
      if (p === '/api/admin/member' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body || !body.roomId || !body.userId) return fail(res, 400, 'bad_json');
        const room = roomById(body.roomId);
        if (!room) return fail(res, 404, 'room_not_found');
        if (!userById(body.userId)) return fail(res, 404, 'user_not_found');
        room.members = room.members || [];
        if (body.action === 'add') {
          if (room.members.indexOf(body.userId) < 0) room.members.push(body.userId);
        } else {
          room.members = room.members.filter((x) => x !== body.userId);
        }
        saveRooms();
        return send(res, 200, { ok: true, members: room.members.length });
      }
      if (p === '/api/admin/messages' && req.method === 'GET') {
        const roomId = url.searchParams.get('roomId') || '';
        if (!roomById(roomId)) return fail(res, 404, 'room_not_found');
        const list = messagesOf(roomId, 0, 200).map((m) => ({
          id: m.id, text: m.text || '', type: m.type || 'text',
          senderName: (userById(m.uid) || {}).displayName || '؟',
          createdAt: m.createdAt || null, file: m.file || null
        }));
        return send(res, 200, { messages: list });
      }
      if (p === '/api/admin/message/delete' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body || !body.roomId || body.messageId == null) return fail(res, 400, 'bad_json');
        if (!deleteMessageById(body.roomId, Number(body.messageId))) return fail(res, 404, 'message_not_found');
        return send(res, 200, { ok: true });
      }
      return fail(res, 404, 'not_found');
    }

    if (p === '/api/register' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const username = String(body.username || '').trim().toLowerCase();
      const displayName = String(body.displayName || '').trim() || username;
      const password = String(body.password || '');
      if (!/^[a-z0-9_.]{3,24}$/.test(username)) return fail(res, 400, 'username_invalid');
      if (RESERVED_USERNAMES.indexOf(username) >= 0) return send(res, 400, { error: 'username_reserved', message: 'الاسم ده محجوز، اختار اسم تاني' });
      if (password.length < 6) return fail(res, 400, 'password_short');
      if (users.some((u) => u.username === username)) return fail(res, 409, 'username_taken');
      const salt = crypto.randomBytes(16).toString('hex');
      const user = {
        id: newId(), username, displayName: displayName.slice(0, 40),
        salt, hash: hashPassword(password, salt),
        color: pickColor(username), createdAt: new Date().toISOString()
      };
      // 4.161: إيميل اختياري وقت التسجيل — بيتخزن غير مؤكد لحد ما الكود يتأكد
      const regEmail = String(body.email || '').trim().toLowerCase();
      if (regEmail && validEmail(regEmail)) { user.email = regEmail; user.emailVerified = false; }
      users.push(user);
      saveUsers();
      const token = startSession(req, body, user);
      return send(res, 200, { token, user: publicUser(user, user), emailVerificationRequired: !!user.email });
    }
    // ===== 4.161: تأكيد الإيميل =====
    if (p === '/api/auth/email/start' && req.method === 'POST') {
      const meEm3 = authUser(req, url);
      if (!meEm3) return fail(res, 401, 'unauthorized');
      const bodyEm3 = await readJsonBody(req);
      if (!bodyEm3) return fail(res, 400, 'bad_json');
      const em3 = String(bodyEm3.email || meEm3.email || '').trim().toLowerCase();
      if (!validEmail(em3)) return fail(res, 400, 'email_invalid');
      const taken3 = users.find((u) => u && u.id !== meEm3.id && String(u.email || '').toLowerCase() === em3);
      if (taken3) return fail(res, 409, 'email_taken');
      if (!rateLimit('mailcode:' + meEm3.id, 5, 3600000)) return send(res, 429, { error: 'rate_limited', retryAfterSec: 600 });
      const code3 = mailCodeNew();
      meEm3.email = em3;
      meEm3.emailVerified = false;
      meEm3.emailCode = { hash: mailCodeHash(meEm3.id, code3), at: new Date().toISOString(), tries: 0 };
      saveUsers();
      const sent3 = await smtpSend(em3, 'TOPY One - كود تأكيد الإيميل', 'كود تأكيد الإيميل بتاعك في TOPY One:\n\n' + code3 + '\n\nالكود صالح 15 دقيقة. لو مش إنت اللي طلبته، اتجاهل الرسالة دي.');
      return send(res, 200, { ok: true, sent: !!sent3.ok, reason: sent3.reason || null, email: em3 });
    }
    if (p === '/api/auth/email/confirm' && req.method === 'POST') {
      const meEm4 = authUser(req, url);
      if (!meEm4) return fail(res, 401, 'unauthorized');
      const bodyEm4 = await readJsonBody(req);
      if (!bodyEm4) return fail(res, 400, 'bad_json');
      const rec4 = meEm4.emailCode;
      if (rec4) rec4.tries = Number(rec4.tries || 0) + 1;
      const st4 = mailCodeState(rec4, meEm4.id, String(bodyEm4.code || '').trim());
      saveUsers();
      if (st4 !== 'ok') return fail(res, 400, st4 === 'expired' ? 'code_expired' : (st4 === 'too_many' ? 'too_many_tries' : 'code_invalid'));
      meEm4.emailVerified = true;
      delete meEm4.emailCode;
      saveUsers();
      return send(res, 200, { ok: true, email: meEm4.email || null, emailVerified: true });
    }
    // ===== 4.161: استعادة كلمة السر — نفس الرد دايماً عشان مفيش تسريب لحسابات موجودة =====
    if (p === '/api/auth/password/reset/request' && req.method === 'POST') {
      const bodyR1 = await readJsonBody(req);
      if (!bodyR1) return fail(res, 400, 'bad_json');
      const emR = String(bodyR1.email || '').trim().toLowerCase();
      if (!validEmail(emR)) return fail(res, 400, 'email_invalid');
      if (!rateLimit('resetmail:' + emR, 3, 3600000)) return send(res, 429, { error: 'rate_limited', retryAfterSec: 600 });
      const ownerR = users.find((u) => String(u.email || '').toLowerCase() === emR);
      if (ownerR) {
        const codeR = mailCodeNew();
        ownerR.resetCode = { hash: mailCodeHash(ownerR.id, codeR), at: new Date().toISOString(), tries: 0 };
        saveUsers();
        await smtpSend(emR, 'TOPY One - كود استعادة كلمة السر', 'كود استعادة كلمة السر بتاعك في TOPY One:\n\n' + codeR + '\n\nالكود صالح 15 دقيقة. لو مش إنت اللي طلبته، اتجاهل الرسالة دي ومفيش حاجة هتتغير.');
      }
      return send(res, 200, { ok: true });
    }
    if (p === '/api/auth/password/reset/confirm' && req.method === 'POST') {
      const bodyR2 = await readJsonBody(req);
      if (!bodyR2) return fail(res, 400, 'bad_json');
      const emR2 = String(bodyR2.email || '').trim().toLowerCase();
      const codeR2 = String(bodyR2.code || '').trim();
      const newR2 = String(bodyR2.new || bodyR2.newPassword || '');
      if (!validEmail(emR2)) return fail(res, 400, 'email_invalid');
      if (newR2.length < 6) return fail(res, 400, 'password_short');
      if (!rateLimit('resetconfirm:' + emR2, 10, 3600000)) return send(res, 429, { error: 'rate_limited', retryAfterSec: 600 });
      const ownerR2 = users.find((u) => String(u.email || '').toLowerCase() === emR2);
      const recR2 = ownerR2 ? ownerR2.resetCode : null;
      if (recR2) recR2.tries = Number(recR2.tries || 0) + 1;
      const stR2 = ownerR2 ? mailCodeState(recR2, ownerR2.id, codeR2) : 'bad';
      if (ownerR2) saveUsers();
      if (!ownerR2 || stR2 !== 'ok') return fail(res, 400, stR2 === 'expired' ? 'code_expired' : (stR2 === 'too_many' ? 'too_many_tries' : 'code_invalid'));
      const saltR2 = crypto.randomBytes(16).toString('hex');
      ownerR2.salt = saltR2;
      ownerR2.hash = hashPassword(newR2, saltR2);
      ownerR2.emailVerified = true;
      delete ownerR2.resetCode;
      saveUsers();
      // كل الجلسات القديمة تتلغي — صاحب الإيميل بس اللي يعرف كلمة السر الجديدة
      let revokedR2 = 0;
      for (const t of Object.keys(sessions)) { if (sessions[t] === ownerR2.id) { delete sessions[t]; if (sessionMeta[t]) delete sessionMeta[t]; revokedR2++; } }
      if (revokedR2) { saveSessions(); saveSessionMeta(); }
      return send(res, 200, { ok: true, sessionsRevoked: revokedR2 });
    }
    if (p === '/api/login' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const username = String(body.username || '').trim().toLowerCase();
      const password = String(body.password || '');
      // 4.157: عدّاد لكل اسم مستخدم فوق عدّاد الـIP — حساب واحد ما يتضربش من عناوين كتير
      if (!rateLimit('login:u:' + (username || '-'), 10, 60000)) return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
      const user = users.find((u) => u.username === username);
      if (!user) return fail(res, 401, 'bad_credentials');
      if (hashPassword(password, user.salt) !== user.hash) return fail(res, 401, 'bad_credentials');
      // 4.173: الحساب الموقوف — بعد التأكد من كلمة السر، عشان ما نكشفش حالة الحساب لأي حد
      if (userSuspended(user)) return send(res, 403, suspendBody(user));
      // 4.167: لو التحقق بخطوتين شغال على الحساب، الباسورد لوحده مبيرجعش توكن
      if (userTotpEnabled(user)) {
        const ch = crypto.randomBytes(18).toString('hex');
        userChallenges.set(ch, { uid: user.id, at: Date.now(), tries: 0, loginBody: body });
        for (const kv of userChallenges.entries()) if (Date.now() - kv[1].at > 5 * 60 * 1000) userChallenges.delete(kv[0]);
        return send(res, 200, { twoFactorRequired: true, challenge: ch, expiresInSec: 300 });
      }
      const token = startSession(req, body, user);
      return send(res, 200, { token, user: publicUser(user, user) });
    }
    if (p === '/api/login/2fa' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const cid = String(body.challenge || '');
      const rec = userChallenges.get(cid);
      if (!rec) return fail(res, 401, 'challenge_invalid');
      if (Date.now() - rec.at > 5 * 60 * 1000) { userChallenges.delete(cid); return fail(res, 401, 'challenge_expired'); }
      if (rec.tries >= 6) { userChallenges.delete(cid); return fail(res, 429, 'too_many_tries'); }
      rec.tries++;
      const u2 = userById(rec.uid);
      if (!u2) { userChallenges.delete(cid); return fail(res, 401, 'challenge_invalid'); }
      let good2 = totpOk((u2.userTotp || {}).secret, body.code);
      if (!good2) good2 = await consumeUserRecovery(u2, body.code);
      if (!good2) return fail(res, 401, 'code_invalid');
      userChallenges.delete(cid);
      // 4.173: نفس الفحص بعد الكود، عشان التوكن ما يتصدرش لحساب موقوف
      if (userSuspended(u2)) return send(res, 403, suspendBody(u2));
      const token2 = startSession(req, (rec.loginBody && typeof rec.loginBody === 'object') ? rec.loginBody : body, u2);
      return send(res, 200, { token: token2, user: publicUser(u2, u2) });
    }

    // ===== 4.142: كلمة السر =====
    if (p === '/api/auth/password' && req.method === 'POST') {
      const mePw = authUser(req, url);
      if (!mePw) return fail(res, 401, 'unauthorized');
      const bodyPw = await readJsonBody(req);
      if (!bodyPw) return fail(res, 400, 'bad_json');
      if (!mePw.hash || !mePw.salt) return fail(res, 400, 'password_not_set');
      const curPw = String(bodyPw.current || '');
      const newPw = String(bodyPw.new || bodyPw.newPassword || '');
      if (hashPassword(curPw, mePw.salt) !== mePw.hash) return fail(res, 401, 'bad_current_password');
      if (newPw.length < 6) return fail(res, 400, 'password_short');
      const saltPw = crypto.randomBytes(16).toString('hex');
      mePw.salt = saltPw;
      mePw.hash = hashPassword(newPw, saltPw);
      saveUsers();
      // 4.157: تغيير كلمة السر بيلغي باقي الجلسات
      const revokedPw2 = revokeOtherSessions(mePw.id, tokenOf(req, url));
      return send(res, 200, { ok: true, otherSessionsRevoked: revokedPw2 });
    }

    // ===== 4.142: إيميل الحساب (تخزين بس — مفيش إرسال لسه) =====
    if (p === '/api/me/email' && req.method === 'POST') {
      const meEm = authUser(req, url);
      if (!meEm) return fail(res, 401, 'unauthorized');
      const bodyEm = await readJsonBody(req);
      if (!bodyEm) return fail(res, 400, 'bad_json');
      const em = String(bodyEm.email || '').trim().toLowerCase();
      if (!/^[^@\s]{1,64}@[^@\s]{1,190}\.[A-Za-z]{2,10}$/.test(em) || em.length > 254) return fail(res, 400, 'email_invalid');
      const taken = users.find((u) => u && u.id !== meEm.id && String(u.email || '').toLowerCase() === em);
      if (taken) return fail(res, 409, 'email_taken');
      const same = String(meEm.email || '').toLowerCase() === em;
      meEm.email = em;
      if (!same) {
        meEm.emailVerified = false;
        meEm.emailVerifiedAt = null;
      }
      meEm.emailAddedAt = meEm.emailAddedAt || new Date().toISOString();
      saveUsers();
      return send(res, 200, { ok: true, user: { id: meEm.id, username: meEm.username, email: meEm.email, emailVerified: !!(meEm.emailVerified === true || (meEm.googleSub && meEm.email)) } });
    }

    // ===== 4.142: الجلسات =====
    if (p === '/api/sessions' && req.method === 'GET') {
      const meSs = authUser(req, url);
      if (!meSs) return fail(res, 401, 'unauthorized');
      const curTok = tokenOf(req, url);
      const toks = Object.keys(sessions).filter((t) => String(sessions[t]) === String(meSs.id));
      const list = toks.map((t) => {
        const m = sessionMetaOf(t);
        return { id: m.id, device: m.device || 'جهاز', platform: m.platform || 'unknown',
          model: m.model || null, app: m.app || null,
          createdAt: m.createdAt || null, lastSeenAt: m.lastSeenAt || null, current: t === curTok };
      }).sort((a, b) => String(b.lastSeenAt || '').localeCompare(String(a.lastSeenAt || '')));
      saveSessionMeta();
      return send(res, 200, { ok: true, sessions: list });
    }
    if (p === '/api/sessions/revoke-others' && req.method === 'POST') {
      const meRv = authUser(req, url);
      if (!meRv) return fail(res, 401, 'unauthorized');
      const keepTok = tokenOf(req, url);
      let revoked = 0;
      for (const t of Object.keys(sessions)) {
        if (String(sessions[t]) !== String(meRv.id)) continue;
        if (t === keepTok) continue;
        delete sessions[t];
        delete sessionMeta[t];
        revoked += 1;
      }
      saveSessions();
      saveSessionMeta();
      return send(res, 200, { ok: true, revoked: revoked });
    }
    // ===== 4.166: خروج حقيقي من الجهاز ده، وخروج من كل الأجهزة =====
    if (p === '/api/logout' && req.method === 'POST') {
      const meLo = authUser(req, url);
      if (!meLo) return fail(res, 401, 'unauthorized');
      const tLo = tokenOf(req, url);
      let nLo = 0;
      if (tLo && sessions[tLo]) { delete sessions[tLo]; delete sessionMeta[tLo]; nLo = 1; saveSessions(); saveSessionMeta(); }
      return send(res, 200, { ok: true, sessionsRevoked: nLo });
    }
    if (p === '/api/sessions/revoke-all' && req.method === 'POST') {
      const meRa = authUser(req, url);
      if (!meRa) return fail(res, 401, 'unauthorized');
      let nRa = 0;
      for (const t of Object.keys(sessions)) {
        if (String(sessions[t]) !== String(meRa.id)) continue;
        delete sessions[t];
        delete sessionMeta[t];
        nRa += 1;
      }
      saveSessions();
      saveSessionMeta();
      return send(res, 200, { ok: true, revoked: nRa });
    }
    if (p === '/api/sessions/current' && req.method === 'POST') {
      const meSc = authUser(req, url);
      if (!meSc) return fail(res, 401, 'unauthorized');
      const bodySc = await readJsonBody(req);
      if (!bodySc) return fail(res, 400, 'bad_json');
      const tSc = tokenOf(req, url);
      const mSc = sessionMetaOf(tSc);
      const dvSc = reqDevice(req, bodySc);
      if (bodySc.device && typeof bodySc.device === 'object') {
        if (dvSc.name) mSc.device = dvSc.name;
        if (dvSc.platform && dvSc.platform !== 'unknown') mSc.platform = dvSc.platform;
        if (dvSc.model) mSc.model = dvSc.model;
        if (dvSc.app) mSc.app = dvSc.app;
        if (dvSc.id && !mSc.deviceId) mSc.deviceId = dvSc.id;
      }
      mSc.lastSeenAt = new Date().toISOString();
      saveSessionMeta();
      return send(res, 200, { ok: true, session: { id: mSc.id, device: mSc.device || 'جهاز', platform: mSc.platform || 'unknown', model: mSc.model || null, app: mSc.app || null, createdAt: mSc.createdAt || null, lastSeenAt: mSc.lastSeenAt || null, current: true } });
    }
    const mSessOne = /^\/api\/sessions\/([^/]+)$/.exec(p);
    if (mSessOne && req.method === 'DELETE') {
      const meSd = authUser(req, url);
      if (!meSd) return fail(res, 401, 'unauthorized');
      let found = null;
      for (const t of Object.keys(sessions)) {
        if (String(sessions[t]) !== String(meSd.id)) continue;
        const m = sessionMeta[t];
        if (m && String(m.id) === String(mSessOne[1])) { found = t; break; }
      }
      if (!found) return fail(res, 404, 'session_not_found');
      delete sessions[found];
      delete sessionMeta[found];
      saveSessions();
      saveSessionMeta();
      return send(res, 200, { ok: true });
    }

    // ===== 4.142: الأجهزة =====
    if (p === '/api/devices' && req.method === 'GET') {
      const meDv = authUser(req, url);
      if (!meDv) return fail(res, 401, 'unauthorized');
      const listDv = devices.filter((d) => d && d.uid === meDv.id).map((d) => ({
        id: d.id, device: d.name || 'جهاز', platform: d.platform || 'unknown',
        model: d.model || null, app: d.app || null,
        createdAt: d.createdAt || null, lastSeenAt: d.lastSeenAt || null, trusted: d.trusted === true
      })).sort((a, b) => String(b.lastSeenAt || '').localeCompare(String(a.lastSeenAt || '')));
      return send(res, 200, { ok: true, devices: listDv });
    }
    const mDevTrust = /^\/api\/devices\/([^/]+)\/trust$/.exec(p);
    if (mDevTrust && req.method === 'POST') {
      const meDt = authUser(req, url);
      if (!meDt) return fail(res, 401, 'unauthorized');
      const bodyDt = await readJsonBody(req);
      if (!bodyDt) return fail(res, 400, 'bad_json');
      const devT = devices.find((d) => d && d.uid === meDt.id && String(d.id) === String(mDevTrust[1]));
      if (!devT) return fail(res, 404, 'device_not_found');
      devT.trusted = bodyDt.trusted === undefined ? true : !!bodyDt.trusted;
      saveDevices();
      return send(res, 200, { ok: true, device: { id: devT.id, device: devT.name || 'جهاز', platform: devT.platform || 'unknown', createdAt: devT.createdAt || null, lastSeenAt: devT.lastSeenAt || null, trusted: devT.trusted === true } });
    }
    const mDevOne = /^\/api\/devices\/([^/]+)$/.exec(p);
    if (mDevOne && req.method === 'DELETE') {
      const meDd = authUser(req, url);
      if (!meDd) return fail(res, 401, 'unauthorized');
      const idxD = devices.findIndex((d) => d && d.uid === meDd.id && String(d.id) === String(mDevOne[1]));
      if (idxD < 0) return fail(res, 404, 'device_not_found');
      const devId = devices[idxD].deviceId;
      devices.splice(idxD, 1);
      saveDevices();
      // الجلسات اللي جاية من الجهاز ده بتتقفل معاه
      let killed = 0;
      if (devId) {
        for (const t of Object.keys(sessions)) {
          if (String(sessions[t]) !== String(meDd.id)) continue;
          const m = sessionMeta[t];
          if (m && m.deviceId === devId) { delete sessions[t]; delete sessionMeta[t]; killed += 1; }
        }
        saveSessions();
        saveSessionMeta();
      }
      return send(res, 200, { ok: true, sessionsRevoked: killed });
    }

    if (p === '/api/auth/config' && req.method === 'GET') {
      return send(res, 200, { googleEnabled: !!GOOGLE_CLIENT_ID, googleClientId: GOOGLE_CLIENT_ID || null });
    }
    if (p === '/api/auth/google' && req.method === 'POST') {
      if (!GOOGLE_CLIENT_ID) return fail(res, 503, 'google_not_configured');
      const body = await readJsonBody(req);
      if (!body || !body.idToken) return fail(res, 400, 'bad_json');
      let v;
      try { v = await verifyGoogleIdToken(body.idToken); }
      catch (e) { console.error('google_login', 'exception', e && e.message); return fail(res, 502, 'google_keys_unreachable'); }
      console.error('google_login', v.error || 'ok');
      if (v.error) return fail(res, 401, v.error);
      const g = v.payload;
      const email = String(g.email || '').toLowerCase();
      let user = users.find((u) => (u.email || '').toLowerCase() === email || (u.googleSub && u.googleSub === g.sub));
      if (!user) {
        user = {
          id: newId(),
          username: usernameFromEmail(email),
          displayName: String(g.name || email.split('@')[0]).slice(0, 40),
          email, googleSub: String(g.sub || ''),
          salt: '', hash: '',
          color: pickColor(email),
          createdAt: new Date().toISOString()
        };
        users.push(user);
        saveUsers();
      } else {
        let dirty = false;
        if (!user.googleSub && g.sub) { user.googleSub = String(g.sub); dirty = true; }
        if (!user.email && email) { user.email = email; dirty = true; }
        if (dirty) saveUsers();
      }
      const token = startSession(req, body, user);
      return send(res, 200, { token, user: publicUser(user, user) });
    }
    const mJoinPage = /^\/j\/([A-Za-z0-9]{4,16})$/.exec(p);
    if (mJoinPage && req.method === 'GET') {
      const jr = rooms.find((r) => (r.code || '').toUpperCase() === mJoinPage[1].toUpperCase());
      if (!jr) return send(res, 404, '<!doctype html><html lang="ar" dir="rtl"><meta charset="utf-8"><p>الكود غير صحيح</p></html>', { 'Content-Type': 'text/html; charset=utf-8' });
      return send(res, 200, joinPage(jr), { 'Content-Type': 'text/html; charset=utf-8' });
    }

    // ===== صفحة عامة للمنشور: نسخ الرابط يفتح حاجة حقيقية =====
    const mPubImg = /^\/p\/([A-Za-z0-9-]{6,})\/img\/(\d+)$/.exec(p);
    if (mPubImg && req.method === 'GET') {
      const post = posts.find((x) => x.id === mPubImg[1]);
      if (!post || post.trashedAt || post.archivedAt || postAudience(post) !== 'public') return fail(res, 404, 'not_found');
      const idx = Number(mPubImg[2]);
      const given = String(url.searchParams.get('s') || '');
      const expect = shareImgSig(post.id, idx);
      let sigOk = false;
      if (given.length === expect.length) {
        try { sigOk = crypto.timingSafeEqual(Buffer.from(given), Buffer.from(expect)); } catch (e) { sigOk = false; }
      }
      if (!sigOk) {
        let meImg = null;
        try { meImg = authUser(req, url); } catch (e) { meImg = null; }
        if (!meImg) return fail(res, 403, 'bad_signature');
        if (!postVisibleTo(post, meImg)) return fail(res, 403, 'not_visible');
      }
      const fid = (post.images || [])[idx];
      const meta = fid ? fileMeta[fid] : null;
      if (!meta) return fail(res, 404, 'file_not_found');
      return servePublicFile(res, meta);
    }
    const mPubPost = /^\/p\/([A-Za-z0-9-]{6,})$/.exec(p);
    if (mPubPost && req.method === 'GET') {
      const post = posts.find((x) => x.id === mPubPost[1]);
      const hidden = !post || !!post.trashedAt || !!post.archivedAt || postAudience(post) !== 'public';
      if (hidden) return send(res, 404, postSharePage(null), { 'Content-Type': 'text/html; charset=utf-8' });
      return send(res, 200, postSharePage(post), { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'public, max-age=60' });
    }

    // ===== صفحة عامة للبروفايل (3.36): قراءة بس، من غير توكن =====
    const mPubAvatar = /^\/u\/([A-Za-z0-9_.-]{2,24})\/avatar$/.exec(p);
    if (mPubAvatar && req.method === 'GET') {
      const uAva = users.find((x) => String(x.username || '').toLowerCase() === mPubAvatar[1].toLowerCase());
      const fidAva = (uAva && uAva.avatar && fileMeta[uAva.avatar]) ? uAva.avatar : null;
      if (!fidAva) return fail(res, 404, 'not_found');
      return servePublicFile(res, fileMeta[fidAva]);
    }
    const mPubUser = /^\/u\/([A-Za-z0-9_.-]{2,24})$/.exec(p);
    if (mPubUser && req.method === 'GET') {
      const uPub = users.find((x) => String(x.username || '').toLowerCase() === mPubUser[1].toLowerCase());
      if (!uPub) return send(res, 404, profileSharePage(null), { 'Content-Type': 'text/html; charset=utf-8' });
      return send(res, 200, profileSharePage(uPub), { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'public, max-age=60' });
    }

    const mFilePub = /^\/files\/([^/]+)$/.exec(p);
    if (mFilePub && req.method === 'GET') return serveFile(req, res, mFilePub[1]);
    const me = authUser(req, url);
    if (!me) return fail(res, 401, 'unauthorized');
    // 4.173: الحساب الموقوف بيتقفل فورًا على أي طلب، والجلسة بتتمسح
    if (userSuspended(me)) {
      const tokS = tokenOf(req, url);
      if (tokS) { delete sessions[tokS]; if (sessionMeta[tokS]) delete sessionMeta[tokS]; saveSessions(); saveSessionMeta(); }
      return send(res, 403, suspendBody(me));
    }
    touchLastSeen(me);

    // 4.125: حد لكل مستخدم فوق حد الـIP — الرسائل والرفع والتقارير
    if (req.method === 'POST') {
      let lim = null;
      if (p === '/api/upload') lim = ['uploadU', 25, 60000];
      else if (/^\/api\/reports$/.test(p)) lim = ['reportU', 10, 60000];
      else if (/\/comments$/.test(p) || /\/messages$/.test(p) || /^\/api\/posts$/.test(p) || /^\/api\/statuses$/.test(p) || /\/react$/.test(p) || /\/(pin|unpin)$/.test(p)) lim = ['writeU', 60, 60000];
      else if (p === '/api/ai') lim = ['aiU', 10, 60000];
      else if (p === '/api/gifs') lim = ['gifU', 30, 60000];
      if (lim && !rateLimit(lim[0] + ':u:' + me.id, lim[1], lim[2])) {
        return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
      }
    }

    // 4.180: طريق النجدة لكلمة سر اللوحة — صاحب التطبيق بس، من توكن حسابه في التطبيق
    // لو الكلمة اتنسيت، مفيش طريقة تانية: /api/admin/setup بيرفض لو الكلمة متعينة،
    // و/api/admin/password محتاج جلسة لوحة أصلًا.
    if (p === '/api/owner/panel-password' && req.method === 'POST') {
      if (!rateLimit('panelpw:ip:' + clientIp(req), 8, 60000)) return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
      if (!rateLimit('panelpw:u:' + me.id, 5, 60000)) return send(res, 429, { error: 'rate_limited', retryAfterSec: 60 });
      if (!isAppOwner(me)) return fail(res, 403, 'forbidden');
      const bodyPwReset = await readJsonBody(req);
      if (!bodyPwReset) return fail(res, 400, 'bad_json');
      const newPanelPw = String(bodyPwReset.password || bodyPwReset.newPassword || '');
      if (newPanelPw.length < 8) return fail(res, 400, 'password_short');
      if (newPanelPw.length > 200) return fail(res, 400, 'password_too_long');
      await setAdminPassword(newPanelPw);
      // الكلمة اتغيرت، فكل جلسات اللوحة القديمة بتتقفل وكل واحد يدخل بالجديدة
      adminSessions = {};
      saveAdminSessions();
      return send(res, 200, { ok: true });
    }

    if (p === '/api/delete-account' && req.method === 'POST') {
      const me = authUser(req, url);
      if (!me) return fail(res, 401, 'unauthorized');
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      if (me.hash) {
        const pw = String(body.password || '');
        if (!pw) return fail(res, 400, 'password_required');
        if (hashPassword(pw, me.salt) !== me.hash) return fail(res, 401, 'bad_password');
      } else if (String(body.confirm || '') !== 'DELETE') {
        return fail(res, 400, 'confirm_required');
      }

      const PLACEHOLDER = '[الحساب اتحذف]';
      let msgCount = 0;
      for (const room of rooms) {
        let list = [];
        try { list = messagesOf(room.id, 0, 1e9) || []; } catch (e) { list = []; }
        let touched = false;
        const next = list.map((m) => {
          if (!m || m.uid !== me.id) return m;
          touched = true;
          msgCount++;
          return { id: m.id, uid: 'deleted', ts: m.ts, type: 'text', text: PLACEHOLDER, deletedAccount: true };
        });
        if (touched) { try { rewriteMessages(room.id, next); } catch (e) { } }
      }

      const myStatuses = statuses.filter((x) => x && x.uid === me.id);
      for (const st of myStatuses) { const k = viewKey('status', st.id); if (views[k]) delete views[k]; }
      if (myStatuses.length) { statuses = statuses.filter((x) => !x || x.uid !== me.id); saveStatuses(); saveViews(); }

      const myPosts = posts.filter((x) => x && x.uid === me.id);
      for (const po of myPosts) { const k = viewKey('post', po.id); if (views[k]) delete views[k]; }
      if (myPosts.length) { posts = posts.filter((x) => !x || x.uid !== me.id); savePosts(); saveViews(); }

      // صفحاته تروح معاه، وأي متابعة ليه تتشال من أي صفحة
      const myPages = pages.filter((x) => x && x.ownerUid === me.id);
      if (myPages.length) {
        const pageIds = myPages.map((x) => x.id);
        pages = pages.filter((x) => !x || pageIds.indexOf(x.id) < 0);
        posts = posts.filter((x) => !x || !x.pageId || pageIds.indexOf(x.pageId) < 0);
        savePages();
        savePosts();
      }
      let pageTouched = false;
      for (const page of pages) {
        if (Array.isArray(page.followers) && page.followers.indexOf(me.id) >= 0) {
          page.followers = page.followers.filter((u) => u !== me.id);
          pageTouched = true;
        }
      }
      if (pageTouched) savePages();
      // ومحفوظاته وإشعارات المنشورات بتاعته
      if (savedPosts[me.id]) { delete savedPosts[me.id]; saveSaved(); }
      if (postNotifs[me.id]) { delete postNotifs[me.id]; savePostNotifs(); }

      const fids = Object.keys(fileMeta).filter((k) => fileMeta[k] && fileMeta[k].uploadedBy === me.id);
      if (me.avatar && fids.indexOf(me.avatar) < 0) fids.push(me.avatar);
      for (const fid of fids) {
        const fm = fileMeta[fid] || {};
        try {
          if (fm.stored && SB_ON) {
            await fetch(SB_URL + '/storage/v1/object/' + SB_BUCKET + '/' + fm.stored, { method: 'DELETE', headers: sbHeaders({}) });
          } else {
            for (const f of fs.readdirSync(UPLOADS)) {
              if (f.indexOf(fid) === 0) { try { fs.unlinkSync(path.join(UPLOADS, f)); } catch (e) { } }
            }
          }
        } catch (e) { }
        delete fileMeta[fid];
      }
      if (fids.length) saveFiles();

      // 4.160: تنضيف كل اللي بيفضل مربوط بالحساب بعد الحذف — جلسات، أجهزة، سجل مكالمات، إشعارات، بلاغات
      let sessionsN = 0;
      for (const t of Object.keys(sessions)) {
        if (sessions[t] === me.id) {
          delete sessions[t];
          if (sessionMeta[t]) { delete sessionMeta[t]; sessionsN++; }
        }
      }
      saveSessions();
      saveSessionMeta();
      const devicesBefore = devices.length;
      devices = devices.filter((d) => !d || String(d.uid || '') !== String(me.id));
      const devicesN = devicesBefore - devices.length;
      if (devicesN) saveDevices();
      const callsBefore = callLog.length;
      callLog = callLog.filter((c) => !c || (String(c.from || '') !== String(me.id) && String(c.to || '') !== String(me.id)));
      const callsN = callsBefore - callLog.length;
      if (callsN) saveCallLog();
      let notifsN = 0;
      if (notifs[me.id]) { notifsN += (notifs[me.id] || []).length; delete notifs[me.id]; }
      for (const k of Object.keys(notifs)) {
        const arr = notifs[k];
        if (!Array.isArray(arr)) continue;
        const before = arr.length;
        notifs[k] = arr.filter((x) => !(x && String(x.from || x.fromId || x.uid || x.actorUid || '') === String(me.id)));
        notifsN += before - notifs[k].length;
      }
      if (notifsN) saveNotifs();
      const reportsBefore = reports.length;
      reports = reports.filter((r) => !r || (String(r.by || '') !== String(me.id) && !(String(r.type || '') === 'user' && String(r.targetId || '') === String(me.id))));
      const reportsN = reportsBefore - reports.length;
      if (reportsN) saveReports();
      // 4.121: توكن الدفع بتاع الحساب المحذوف ميفضلش متسجل — كان بيفضل في العدّاد للأبد
      if (pushTokens[me.id]) { delete pushTokens[me.id]; savePushTokens(); }

      users = users.filter((u) => u.id !== me.id);
      saveUsers();

      return send(res, 200, {
        ok: true,
        deleted: {
          messages: msgCount, statuses: myStatuses.length, posts: myPosts.length, files: fids.length,
          sessions: sessionsN, devices: devicesN, calls: callsN, notifications: notifsN, reports: reportsN
        }
      });
    }

    // 4.120: الكلاينت بيسأل هنا بدل ما النص يعدي على FCM. الرد دايماً فيه body، مفيش إشعار فاضي.
    if (p === '/api/push/preview' && req.method === 'GET') {
      const FB = { title: 'TOPY One', body: 'رسالة جديدة', fallback: true };
      try {
        const kind = String(url.searchParams.get('kind') || 'msg');
        if (kind === 'comment') {
          const post = posts.find((x) => x.id === String(url.searchParams.get('postId') || ''));
          if (!post || !postVisibleTo(post, me)) return send(res, 200, FB);
          const cs = Array.isArray(post.comments) ? post.comments : [];
          const last = cs.length ? cs[cs.length - 1] : null;
          const txt = last ? String(last.text || '').slice(0, 140) : '';
          if (!txt) return send(res, 200, FB);
          const actor = last.uid ? userById(last.uid) : null;
          const an = (actor && (actor.displayName || actor.username)) || 'TOPY One';
          return send(res, 200, { title: String(an + ' • منشور').slice(0, 120), body: String('علق: ' + txt).slice(0, 180) });
        }
        const room = roomById(String(url.searchParams.get('roomId') || ''));
        if (!room || !isMember(room, me)) return send(res, 200, FB);
        let list = [];
        try { list = messagesOf(room.id, 0, 1e9) || []; } catch (e) { list = []; }
        const last = list.length ? list[list.length - 1] : null;
        if (!last || last.deletedAccount) return send(res, 200, FB);
        const sender = userById(last.uid);
        const senderName = (sender && (sender.displayName || sender.username)) || 'TOPY One';
        const title = room.kind === 'dm' ? senderName : ((room.name || '') + (senderName ? ' • ' + senderName : ''));
        const bodyTxt = String(pushPreview(last) || '').slice(0, 180) || 'رسالة جديدة';
        return send(res, 200, { title: String(title || senderName).slice(0, 120), body: bodyTxt });
      } catch (e) { return send(res, 200, FB); }
    }
    if (p === '/api/push/register' && req.method === 'POST') {
      const me = authUser(req, url);
      if (!me) return fail(res, 401, 'unauthorized');
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const token = String(body.token || '').trim();
      if (token.length < 20 || token.length > 4096) return fail(res, 400, 'token_invalid');
      const platform = String(body.platform || 'android').slice(0, 20);
      // 4.120: pushVersion 2 = الكلاينت بيجيب نص الإشعار بنفسه، السيرفر مش بيبعته
      const pushVersion = Math.min(9, Math.max(1, Math.floor(Number(body.pushVersion) || 1)));
      for (const uid of Object.keys(pushTokens)) {
        if (uid !== me.id) pushTokens[uid] = (pushTokens[uid] || []).filter((x) => x.token !== token);
      }
      const list = pushTokens[me.id] || (pushTokens[me.id] = []);
      const found = list.find((x) => x.token === token);
      if (found) { found.ts = new Date().toISOString(); found.platform = platform; found.pushVersion = pushVersion; }
      else list.push({ token: token, platform: platform, pushVersion: pushVersion, ts: new Date().toISOString() });
      if (list.length > 20) pushTokens[me.id] = list.slice(-20);
      savePushTokens();
      return send(res, 200, { ok: true, count: pushTokens[me.id].length });
    }
    if (p === '/api/push/unregister' && req.method === 'POST') {
      const me = authUser(req, url);
      if (!me) return fail(res, 401, 'unauthorized');
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const token = String(body.token || '').trim();
      if (pushTokens[me.id]) {
        pushTokens[me.id] = pushTokens[me.id].filter((x) => x.token !== token);
        savePushTokens();
      }
      return send(res, 200, { ok: true });
    }
    if (p === '/api/me' && req.method === 'GET') {
      const u = publicUser(me, me);
      u.avatar = me.avatar || null;
      u.cover = me.cover || null;
      u.coverUrl = me.cover ? (fileMeta[me.cover] ? fileUrl(me.cover) : String(me.cover)) : null;
      u.avatarUrl = me.avatar ? (fileMeta[me.avatar] ? fileUrl(me.avatar) : String(me.avatar)) : null;
      u.email = me.email || null;
      u.emailVerified = !!(me.emailVerified === true || (me.googleSub && me.email));
      u.hasPassword = !!(me.hash && me.salt);
      return send(res, 200, {
        user: u,
        // 4.173: صاحب التطبيق — بيتحسب على السيرفر من ADMIN_UID، والكلاينت مبيقدرش يظبطه
        isOwner: isAppOwner(me),
        privacy: privacyOf(me),
        followingPages: followingPagesOf(me.id),
        theme: themeOf(me),
        following: (Array.isArray(me.following) ? me.following : []).map((id) => userBriefAt(userById(id), me, id, me)).filter(Boolean),
        followers: followersOf(me.id).map((id) => { const f = userById(id); return userBriefAt(f, f, me.id, me); }).filter(Boolean),
        unreadNotifications: unreadNotifs(me.id)
      });
    }

    // ===== الثيم =====
    if (p === '/api/me/theme' && (req.method === 'POST' || req.method === 'PATCH')) {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const next = themeOf(me);
      if (typeof body.mode === 'string') {
        const m = body.mode.trim().toLowerCase();
        if (!['light', 'dark', 'system'].includes(m)) return fail(res, 400, 'bad_mode');
        next.mode = m;
      }
      for (const k of ['primary', 'accent']) {
        if (typeof body[k] === 'string') {
          if (!/^#[0-9a-fA-F]{6}$/.test(body[k].trim())) return fail(res, 400, 'bad_color');
          next[k] = body[k].trim();
        }
      }
      me.theme = next;
      saveUsers();
      return send(res, 200, { ok: true, theme: themeOf(me) });
    }

    // ===== متابعة مستخدم =====
    if (p === '/api/me/blocked' && req.method === 'GET') {
      const ids = blockedIds(me);
      return send(res, 200, { count: ids.length, ids: ids, users: ids.map((id) => userBrief(userById(id))).filter(Boolean) });
    }

    // 4.111: mutual friend counts for a whole list of uids in one pass (friends row)
    if (p === '/api/mutual-friends' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const uids = Array.isArray(body.uids) ? body.uids.slice(0, 200) : [];
      const mine = new Set(Array.isArray(me.following) ? me.following : []);
      const counts = {};
      for (const raw of uids) {
        const id = String(raw || '').trim();
        if (!id || counts[id] !== undefined) continue;
        const other = userById(id);
        if (!other) { counts[id] = 0; continue; }
        let n = 0;
        for (const f of (Array.isArray(other.following) ? other.following : [])) {
          if (f !== me.id && f !== other.id && mine.has(f)) n++;
        }
        counts[id] = n;
      }
      return send(res, 200, { counts: counts });
    }

    const mUserOne = /^\/api\/users\/([^/]+)(\/(follow|unfollow|followers|following|block|unblock|highlights))?$/.exec(p);
    if (mUserOne) {
      const other = userById(mUserOne[1]);
      if (!other) return fail(res, 404, 'user_not_found');
      const act = mUserOne[3] || '';
      if (!act && req.method === 'GET') {
        const pu = publicUser(other, me);
        pu.isBlocked = hasBlocked(me, other.id);
        pu.blockedMe = hasBlocked(other, me.id);
        return send(res, 200, {
          user: pu,
          mutualFriendsCount: mutualFollowingCount(me, other),
          followersCount: followersOf(other.id).length,
          followingCount: Array.isArray(other.following) ? other.following.length : 0,
          following: !!(Array.isArray(me.following) && me.following.indexOf(other.id) >= 0),
          followsMe: !!(other.id !== me.id && Array.isArray(other.following) && other.following.indexOf(me.id) >= 0),
          isBlocked: hasBlocked(me, other.id),
          blockedMe: hasBlocked(other, me.id)
        });
      }
      if (act === 'follow' && req.method === 'POST') {
        if (other.id === me.id) return fail(res, 400, 'self_follow');
        if (!Array.isArray(me.following)) me.following = [];
        if (me.following.indexOf(other.id) < 0) {
          me.following.push(other.id);
          if (!me.followingAt || typeof me.followingAt !== 'object') me.followingAt = {};
          me.followingAt[other.id] = new Date().toISOString();
          saveUsers();
          addNotif(other.id, { type: 'follow', actorUid: me.id });
          pushInteraction(other.id, 'follow', { title: ((me.displayName || me.username || 'TOPY One') + ' • متابعة'), body: 'بدأ يتابعك', userId: me.id });
        }
        return send(res, 200, {
          ok: true, following: true,
          followersCount: followersOf(other.id).length,
          followingCount: me.following.length
        });
      }
      if (act === 'unfollow' && req.method === 'POST') {
        if (!Array.isArray(me.following)) me.following = [];
        const i = me.following.indexOf(other.id);
        if (i >= 0) { me.following.splice(i, 1); if (me.followingAt && typeof me.followingAt === 'object') delete me.followingAt[other.id]; saveUsers(); removeNotif(other.id, { type: 'follow', actorUid: me.id }); }
        return send(res, 200, {
          ok: true, following: false,
          followersCount: followersOf(other.id).length,
          followingCount: me.following.length
        });
      }
      if (act === 'followers' && req.method === 'GET') {
        const all = followersOf(other.id);
        const limit = Math.min(Math.max(parseInt(url.searchParams.get('limit') || '50', 10) || 50, 1), 200);
        const offset = Math.max(parseInt(url.searchParams.get('offset') || '0', 10) || 0, 0);
        const ids = all.slice(offset, offset + limit);
        return send(res, 200, {
          count: all.length, total: all.length, offset: offset, limit: limit,
          users: ids.map((id) => { const f = userById(id); return userBriefAt(f, f, other.id, me); }).filter(Boolean)
        });
      }
      if (act === 'following' && req.method === 'GET') {
        const all = Array.isArray(other.following) ? other.following : [];
        const limit = Math.min(Math.max(parseInt(url.searchParams.get('limit') || '50', 10) || 50, 1), 200);
        const offset = Math.max(parseInt(url.searchParams.get('offset') || '0', 10) || 0, 0);
        const ids = all.slice(offset, offset + limit);
        return send(res, 200, {
          count: all.length, total: all.length, offset: offset, limit: limit,
          users: ids.map((id) => userBriefAt(userById(id), other, id, me)).filter(Boolean)
        });
      }
      if (act === 'highlights' && req.method === 'GET') {
        // 4.146: الهايلايتس بتتبع statusAudience بتاع صاحبها زي القصص. من غير صلاحية = قايمة فاضية (مفيش تسريب).
        const hidden = !statusVisibleTo(other, me) || blockBetweenIds(other.id, me.id);
        const rows = hidden ? [] : statuses.filter((st) => st && st.uid === other.id && st.highlightedAt)
          .sort((a, b) => String(b.createdAt).localeCompare(String(a.createdAt)))
          .map((st) => {
            const o = statusOut(st);
            o.views = viewCount('status', st.id);
            if (other.id === me.id) { o.reactions = Array.isArray(st.reactions) ? st.reactions : []; o.viewers = statusViewersList(st); }
            return o;
          });
        return send(res, 200, { count: rows.length, highlights: rows });
      }
      if (act === 'block' && req.method === 'POST') {
        if (other.id === me.id) return fail(res, 400, 'self_block');
        if (!Array.isArray(me.blocked)) me.blocked = [];
        if (me.blocked.indexOf(other.id) < 0) me.blocked.push(other.id);
        if (Array.isArray(me.following)) {
          const i = me.following.indexOf(other.id);
          if (i >= 0) me.following.splice(i, 1);
        }
        if (Array.isArray(other.following)) {
          const j = other.following.indexOf(me.id);
          if (j >= 0) other.following.splice(j, 1);
        }
        if (me.followingAt && typeof me.followingAt === 'object') delete me.followingAt[other.id];
        if (other.followingAt && typeof other.followingAt === 'object') delete other.followingAt[me.id];
        saveUsers();
        return send(res, 200, { ok: true, blocked: true, isBlocked: true, userId: other.id, count: blockedIds(me).length });
      }
      if (act === 'unblock' && req.method === 'POST') {
        if (!Array.isArray(me.blocked)) me.blocked = [];
        const i = me.blocked.indexOf(other.id);
        if (i >= 0) me.blocked.splice(i, 1);
        saveUsers();
        return send(res, 200, { ok: true, blocked: false, isBlocked: false, userId: other.id, count: blockedIds(me).length });
      }
      return fail(res, 400, 'bad_action');
    }

    // ===== البحث =====
    if (p === '/api/search' && req.method === 'GET') {
      const q = String(url.searchParams.get('q') || '').trim();
      const limit = Math.min(parseInt(url.searchParams.get('limit') || '20', 10) || 20, 50);
      if (q.length < 2) return send(res, 200, { q: q, users: [], posts: [], people: [], rooms: [], messages: [], count: 0 });
      const ql = q.toLowerCase();
      const foundUsers = users.filter((u) => {
        const n = String(u.displayName || '').toLowerCase();
        const un = String(u.username || '').toLowerCase();
        return n.indexOf(ql) >= 0 || un.indexOf(ql) >= 0;
      }).slice(0, limit).map((u) => publicUser(u, me));
      let foundPosts = posts.filter((x) => x && postAudience(x) === 'public' && postVisibleTo(x, me) && String(x.text || '').toLowerCase().indexOf(ql) >= 0);
      foundPosts.sort((a, b) => new Date(b.createdAt) - new Date(a.createdAt));
      foundPosts = foundPosts.slice(0, limit);
      const foundPages = pages.filter((x) => String(x.name || '').toLowerCase().indexOf(ql) >= 0).slice(0, limit).map((x) => pagePayload(x, me));
      // 4.127: بحث داخل الغرف والرسائل (عربي: تشكيل وألف/همزة/تاء مربوطة بيتوحّدوا)
      const norm = (s) => String(s || '').toLowerCase()
        .replace(/[\u064B-\u065F\u0670]/g, '')
        .replace(/[\u0623\u0625\u0622]/g, '\u0627')
        .replace(/\u0649/g, '\u064A')
        .replace(/\u0629/g, '\u0647')
        .replace(/\s+/g, ' ');
      const qn = norm(q);
      const myRooms = rooms.filter((r) => canAccessRoom(r, me));
      const foundRooms = myRooms.filter((r) => norm(r.name).indexOf(qn) >= 0 || norm(r.description).indexOf(qn) >= 0).slice(0, limit).map((r) => roomPayload(r, me));
      const foundMsgs = [];
      for (const r of myRooms) {
        const list = messagesOf(r.id, 0, 400);
        for (let i = list.length - 1; i >= 0 && foundMsgs.length < limit; i--) {
          const m = list[i];
          if (!m || m.deleted || m.type === 'system') continue;
          if (norm(m.text).indexOf(qn) < 0) continue;
          foundMsgs.push({
            roomId: r.id,
            roomName: r.name || '',
            messageId: m.id,
            text: String(m.text || '').slice(0, 200),
            createdAt: m.createdAt,
            senderName: (userById(m.uid) || {}).displayName || ''
          });
        }
        if (foundMsgs.length >= limit) break;
      }
      return send(res, 200, {
        q: q,
        users: foundUsers,
        people: foundUsers,
        rooms: foundRooms,
        messages: foundMsgs,
        posts: foundPosts.map((x) => postPayload(x, me)),
        pages: foundPages,
        count: foundUsers.length + foundPosts.length + foundPages.length + foundRooms.length + foundMsgs.length
      });
    }

    // ===== الإشعارات =====
    if (p === '/api/notifications' && req.method === 'GET') {
      const limit = Math.min(parseInt(url.searchParams.get('limit') || '50', 10) || 50, 100);
      const list = notifListOf(me.id);
      return send(res, 200, {
        notifications: list.slice(0, limit).map((n) => notifPayload(n, me)),
        count: Math.min(list.length, limit),
        total: list.length,
        unread: list.filter((n) => !n.read).length
      });
    }

    if (p === '/api/notifications/read' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const list = notifListOf(me.id);
      let changed = 0;
      if (body.all === true || body.all === 'true') {
        for (const n of list) if (!n.read) { n.read = true; changed++; }
      } else {
        const ids = Array.isArray(body.ids) ? body.ids.map((x) => String(x)) : (body.id ? [String(body.id)] : []);
        for (const n of list) {
          if (!n.read && ids.indexOf(String(n.id)) >= 0) { n.read = true; changed++; }
        }
      }
      if (changed) saveNotifs();
      return send(res, 200, { ok: true, marked: changed, unread: list.filter((n) => !n.read).length });
    }

    // ===== الصفحات =====
    if (p === '/api/pages' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const name = String(body.name || '').trim();
      if (name.length < 2 || name.length > 60) return fail(res, 400, 'name_invalid');
      const avatar = body.avatar ? String(body.avatar).slice(0, 300) : null;
      const cover = body.cover ? String(body.cover).slice(0, 300) : null;
      const page = {
        id: newId(),
        name: name,
        category: String(body.category || '').trim().slice(0, 30),
        bio: String(body.bio || '').trim().slice(0, 500),
        avatar: avatar,
        cover: cover,
        links: cleanLinks(body.links),
        ownerUid: me.id,
        createdAt: new Date().toISOString(),
        followers: []
      };
      pages.push(page);
      savePages();
      return send(res, 200, { page: pagePayload(page, me) });
    }

    if (p === '/api/pages' && req.method === 'GET') {
      const limit = Math.min(parseInt(url.searchParams.get('limit') || '50', 10) || 50, 100);
      const q = String(url.searchParams.get('q') || '').trim().toLowerCase();
      const mine = url.searchParams.get('mine') === '1';
      const following = url.searchParams.get('following') === '1';
      let list = pages.slice();
      if (mine) list = list.filter((x) => x.ownerUid === me.id);
      if (following) list = list.filter((x) => (x.followers || []).indexOf(me.id) >= 0);
      if (q) list = list.filter((x) => String(x.name || '').toLowerCase().indexOf(q) >= 0);
      list.sort((a, b) => new Date(b.createdAt) - new Date(a.createdAt));
      list = list.slice(0, limit);
      return send(res, 200, { pages: list.map((x) => pagePayload(x, me)), count: list.length });
    }

    const mPageOne = /^\/api\/pages\/([^/]+)(\/(posts|follow|unfollow|followers))?$/.exec(p);
    if (mPageOne) {
      const page = pageById(mPageOne[1]);
      if (!page) return fail(res, 404, 'page_not_found');
      const act = mPageOne[3] || '';
      if (!act && req.method === 'GET') return send(res, 200, { page: pagePayload(page, me) });
      if (!act && (req.method === 'PATCH' || req.method === 'POST')) {
        if (page.ownerUid !== me.id) return fail(res, 403, 'not_yours');
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        if (typeof body.name === 'string') {
          const n = body.name.trim();
          if (n.length < 2 || n.length > 60) return fail(res, 400, 'name_invalid');
          page.name = n;
        }
        if (typeof body.category === 'string') page.category = body.category.trim().slice(0, 30);
        if (typeof body.bio === 'string') page.bio = body.bio.trim().slice(0, 500);
        if (typeof body.avatar === 'string') page.avatar = body.avatar ? body.avatar.slice(0, 300) : null;
        if (typeof body.cover === 'string') page.cover = body.cover ? body.cover.slice(0, 300) : null;
        if (body.links !== undefined) page.links = cleanLinks(body.links);
        savePages();
        return send(res, 200, { page: pagePayload(page, me) });
      }
      if (act === 'follow' && req.method === 'POST') {
        if (page.ownerUid === me.id) return fail(res, 400, 'own_page');
        const body = await readJsonBody(req);
        const on = body && (body.on === false || body.on === 'false') ? false : true;
        if (!Array.isArray(page.followers)) page.followers = [];
        const i = page.followers.indexOf(me.id);
        if (on && i < 0) page.followers.push(me.id);
        if (!on && i >= 0) page.followers.splice(i, 1);
        savePages();
        return send(res, 200, { ok: true, following: on, followerCount: pageFollowerCount(page), pageId: page.id });
      }
      if (act === 'unfollow' && req.method === 'POST') {
        if (!Array.isArray(page.followers)) page.followers = [];
        const i = page.followers.indexOf(me.id);
        if (i >= 0) { page.followers.splice(i, 1); savePages(); }
        return send(res, 200, { ok: true, following: false, followerCount: pageFollowerCount(page), pageId: page.id });
      }
      if (act === 'followers' && req.method === 'GET') {
        const list = (page.followers || []).map((uid) => {
          const u = userById(uid);
          return u ? { id: u.id, name: u.displayName, avatar: u.avatar || null } : null;
        }).filter(Boolean);
        return send(res, 200, { count: list.length, followers: list });
      }
      if (act === 'posts' && req.method === 'GET') {
        const limit = Math.min(parseInt(url.searchParams.get('limit') || '30', 10) || 30, 100);
        const before = url.searchParams.get('before') || '';
        let list = posts.filter((x) => x && x.pageId === page.id && postVisibleTo(x, me));
        list.sort((a, b) => new Date(b.createdAt) - new Date(a.createdAt));
        if (before) list = list.filter((x) => new Date(x.createdAt) < new Date(before));
        list = list.slice(0, limit);
        return send(res, 200, { page: pagePayload(page, me), posts: list.map((x) => postPayload(x, me)), count: list.length });
      }
      return fail(res, 400, 'bad_action');
    }

    // ===== المنشورات (فيد الرئيسية: نص + صور بس، مفيش فيديو في المرحلة دي) =====

    if (p === '/api/posts' && req.method === 'GET') {
      const limit = Math.min(parseInt(url.searchParams.get('limit') || '30', 10) || 30, 100);
      const before = url.searchParams.get('before') || '';
      const wantArchived = url.searchParams.get('archived') === '1';
      let list = posts.filter((x) => postVisibleTo(x, me) && !x.trashedAt && (wantArchived ? !!x.archivedAt : !x.archivedAt));
      list.sort((a, b) => new Date(b.createdAt) - new Date(a.createdAt));
      if (before) list = list.filter((x) => new Date(x.createdAt) < new Date(before));
      list = list.slice(0, limit);
      return send(res, 200, { posts: list.map((x) => postPayload(x, me)) });
    }

    if (p === '/api/posts' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const text = String(body.text || '').slice(0, 2000).trim();
      // 4.108: more than 4 attachments = clear error, not a silent trim
      const rawPostIds = Array.isArray(body.fileIds) ? body.fileIds : [];
      if (rawPostIds.length > 4) return fail(res, 400, 'media_too_many');
      const ids = rawPostIds.slice(0, 4);
      const images = [];
      const mediaIds = [];
      for (const rawFid of ids) {
        const fid = String(rawFid || '').trim();
        const fm = fid ? fileMeta[fid] : null;
        if (!fm) return fail(res, 400, 'media_file_not_found');
        if (!fileOwnedBy(fid, me)) return fail(res, 403, 'file_not_owned');
        const fmime = String(fm.mime || '');
        const isImg = fmime.indexOf('image/') === 0;
        const isVid = fmime.indexOf('video/') === 0;
        if (!isImg && !isVid) return fail(res, 400, 'media_type_not_allowed');
        const fsize = Number(fm.size) || 0;
        if (isImg && fsize > 10 * 1024 * 1024) return fail(res, 400, 'media_image_too_large');
        if (isVid && fsize > 20 * 1024 * 1024) return fail(res, 400, 'media_video_too_large');
        if (isImg) images.push(fid);
        mediaIds.push(fid);
      }
      if (!text && !mediaIds.length) return fail(res, 400, 'empty_post');
      const asked = String(body.audience || '').trim();
      const audience = ['public', 'friends', 'close'].includes(asked) ? asked : 'public';
      const audienceInclude = cleanAudienceIds(body.audienceInclude || body.include, me);
      const audienceExclude = cleanAudienceIds(body.audienceExclude || body.exclude, me);
      let pageId = null;
      if (body.pageId) {
        const pg = pageById(String(body.pageId));
        if (!pg) return fail(res, 404, 'page_not_found');
        if (pg.ownerUid !== me.id) return fail(res, 403, 'page_not_yours');
        pageId = pg.id;
      }
      const post = {
        id: newId(), uid: me.id, text: text, images: images, media: mediaIds,
        audience: audience, pageId: pageId, likes: [], reactions: {}, comments: [],
        audienceInclude: audienceInclude, audienceExclude: audienceExclude,
        createdAt: new Date().toISOString()
      };
      posts.push(post);
      savePosts();
      notifyMentions(text, me, { postId: post.id, pageId: post.pageId || null, refType: 'post' });
      return send(res, 200, { post: postPayload(post, me) });
    }

    if (p === '/api/posts/saved' && req.method === 'GET') {
      const limit = Math.min(parseInt(url.searchParams.get('limit') || '30', 10) || 30, 100);
      const ids = Array.isArray(savedPosts[me.id]) ? savedPosts[me.id] : [];
      const list = [];
      for (const id of ids) {
        const post = posts.find((x) => x.id === id);
        if (!post || !postVisibleTo(post, me)) continue;
        list.push(postPayload(post, me));
        if (list.length >= limit) break;
      }
      return send(res, 200, { posts: list, count: list.length });
    }

    if (p === '/api/reports' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const type = String(body.type || 'post');
      if (!['post', 'image', 'status', 'message', 'user', 'page'].includes(type)) return fail(res, 400, 'bad_type');
      const targetId = String(body.id || body.targetId || body.postId || body.fileId || '').trim();
      if (!targetId) return fail(res, 400, 'id_required');
      if (type === 'post' && !posts.find((x) => x.id === targetId)) return fail(res, 404, 'post_not_found');
      if (type === 'status' && !statuses.find((x) => x.id === targetId)) return fail(res, 404, 'status_not_found');
      if (type === 'user' && !userById(targetId)) return fail(res, 404, 'user_not_found');
      if (type === 'page' && !pageById(targetId)) return fail(res, 404, 'page_not_found');
      const rec = createReport(type, targetId, me, body);
      return send(res, 200, { ok: true, report: { id: rec.id, type: rec.type, targetId: rec.targetId, at: rec.at } });
    }

    const mCommentLike = /^\/api\/posts\/([^/]+)\/comments\/([^/]+)\/like$/.exec(p);
    if (mCommentLike && req.method === 'POST') {
      const post = posts.find((x) => x.id === mCommentLike[1]);
      if (!post) return fail(res, 404, 'post_not_found');
      if (!postVisibleTo(post, me)) return fail(res, 403, 'not_allowed');
      const list = Array.isArray(post.comments) ? post.comments : [];
      const c = list.find((x) => String(x.id) === String(mCommentLike[2]));
      if (!c) return fail(res, 404, 'comment_not_found');
      if (!Array.isArray(c.likes)) c.likes = [];
      const i = c.likes.indexOf(me.id);
      if (i >= 0) c.likes.splice(i, 1); else c.likes.push(me.id);
      savePosts();
      if (String(c.uid) !== String(me.id)) {
        if (i < 0) addNotif(c.uid, { type: 'reaction', actorUid: me.id, postId: post.id, commentId: String(c.id), refType: 'comment', text: 'أعجب بتعليقك' });
        else removeNotif(c.uid, { type: 'reaction', actorUid: me.id, commentId: String(c.id) });
      }
      return send(res, 200, {
        ok: true,
        commentId: String(c.id),
        likeCount: c.likes.length,
        likedByMe: i < 0,
        likes: c.likes.length
      });
    }

    const mCommentOne = /^\/api\/posts\/([^/]+)\/comments\/([^/]+?)(\/delete)?$/.exec(p);
    if (mCommentOne && (req.method === 'DELETE' || (req.method === 'POST' && mCommentOne[3]))) {
      const post = posts.find((x) => x.id === mCommentOne[1]);
      if (!post) return fail(res, 404, 'post_not_found');
      if (!postVisibleTo(post, me)) return fail(res, 403, 'not_allowed');
      const list = Array.isArray(post.comments) ? post.comments : [];
      const i = list.findIndex((c) => String(c.id) === String(mCommentOne[2]));
      if (i < 0) return fail(res, 404, 'comment_not_found');
      const c = list[i];
      if (c.uid !== me.id && post.uid !== me.id) return fail(res, 403, 'not_yours');
      list.splice(i, 1);
      post.comments = list;
      savePosts();
      const out = commentsPayloadOf(post, me);
      return send(res, 200, { ok: true, deletedId: String(c.id), comments: out.comments, count: out.count });
    }

    const mPostOne = /^\/api\/posts\/([^/]+)(\/(view|viewers|delete|like|comments|react|reactions|report|notify|save|share|archive|unarchive|trash|restore|audience))?$/.exec(p);
    if (mPostOne) {
      const post = posts.find((x) => x.id === mPostOne[1]);
      if (!post) return fail(res, 404, 'post_not_found');
      const act = mPostOne[3] || '';
      if (!act && req.method === 'PATCH') {
        if (post.uid !== me.id) return fail(res, 403, 'not_yours');
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        if (body.text !== undefined) {
          const text = String(body.text || '').slice(0, 2000).trim();
          if (!text && !(post.images || []).length) return fail(res, 400, 'empty_post');
          post.text = text;
          post.editedAt = new Date().toISOString();
        }
        savePosts();
        return send(res, 200, { ok: true, post: postPayload(post, me) });
      }
      if (act === 'audience' && req.method === 'POST') {
        if (post.uid !== me.id) return fail(res, 403, 'not_yours');
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const asked = String(body.audience || '').trim();
        if (asked && !['public', 'friends', 'close'].includes(asked)) return fail(res, 400, 'bad_audience');
        if (asked) post.audience = asked;
        if (body.include !== undefined || body.audienceInclude !== undefined) post.audienceInclude = cleanAudienceIds(body.audienceInclude !== undefined ? body.audienceInclude : body.include, me);
        if (body.exclude !== undefined || body.audienceExclude !== undefined) post.audienceExclude = cleanAudienceIds(body.audienceExclude !== undefined ? body.audienceExclude : body.exclude, me);
        post.audienceUpdatedAt = new Date().toISOString();
        savePosts();
        return send(res, 200, { ok: true, post: postPayload(post, me) });
      }
      if ((act === 'archive' || act === 'unarchive') && req.method === 'POST') {
        if (post.uid !== me.id) return fail(res, 403, 'not_yours');
        if (act === 'archive') post.archivedAt = new Date().toISOString(); else delete post.archivedAt;
        savePosts();
        return send(res, 200, { ok: true, archived: !!post.archivedAt, post: postPayload(post, me) });
      }
      if ((act === 'trash' || act === 'restore') && req.method === 'POST') {
        if (post.uid !== me.id) return fail(res, 403, 'not_yours');
        if (act === 'trash') post.trashedAt = new Date().toISOString(); else delete post.trashedAt;
        savePosts();
        return send(res, 200, { ok: true, trashed: !!post.trashedAt, post: postPayload(post, me) });
      }
      if (act === 'view' && req.method === 'POST') {
        const n = addView('post', post.id, me.id);
        return send(res, 200, { views: n, viewedByMe: true });
      }
      if (act === 'viewers' && req.method === 'GET') {
        if (post.uid !== me.id) return fail(res, 403, 'not_yours');
        return send(res, 200, { views: viewCount('post', post.id), viewers: viewersOf('post', post.id) });
      }
      if (!act && req.method === 'GET') {
        if (!postVisibleTo(post, me)) return fail(res, 404, 'post_not_found');
        return send(res, 200, { post: postPayload(post, me) });
      }
      if ((act === 'react' || act === 'like') && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const type = act === 'like' ? 'like' : String(body.type || body.reaction || '').trim();
        if (!REACTIONS.includes(type)) return fail(res, 400, 'bad_reaction');
        if (!postVisibleTo(post, me)) return fail(res, 403, 'not_allowed');
        const m = reactionMap(post);
        if (!post.reactionAt || typeof post.reactionAt !== 'object') post.reactionAt = {};
        const before = m[me.id] || null;
        if (before === type) { delete m[me.id]; delete post.reactionAt[me.id]; removeNotif(post.uid, { type: 'reaction', actorUid: me.id, postId: post.id }); }
        else { m[me.id] = type; post.reactionAt[me.id] = new Date().toISOString(); }
        post.reactions = m;
        savePosts();
        const counts = reactionCounts(post);
        if (before !== type) {
          notifyPostWatchers(post, me, 'reaction', type);
          if (post.uid !== me.id) addNotif(post.uid, { type: 'reaction', actorUid: me.id, postId: post.id, pageId: post.pageId || null, text: (REACTION_AR[type] || type) });
          if (post.uid !== me.id) pushInteraction(post.uid, 'like', { title: ((me.displayName || me.username || 'TOPY One') + ' • إعجاب'), body: (REACTION_AR[type] || 'تفاعل'), postId: post.id });
        }
        return send(res, 200, {
          reactions: counts, total: Object.keys(m).length,
          myReaction: m[me.id] || null,
          likes: Object.keys(m).length, likedByMe: !!m[me.id]
        });
      }
      if (act === 'reactions' && req.method === 'GET') {
        if (!postVisibleTo(post, me)) return fail(res, 404, 'post_not_found');
        const m = reactionMap(post);
        const at = (post.reactionAt && typeof post.reactionAt === 'object') ? post.reactionAt : {};
        const people = [];
        for (const uid of Object.keys(m)) {
          const u = userById(uid);
          const showPhoto = u ? photoVisibleTo(u, me) : false;
          people.push({
            id: uid,
            uid: uid,
            username: u ? (u.username || null) : null,
            displayName: u ? (u.displayName || null) : null,
            name: u ? (u.displayName || u.username || '') : '',
            avatar: showPhoto ? (u.avatar || null) : null,
            avatarUrl: (showPhoto && u.avatar) ? (fileMeta[u.avatar] ? fileUrl(u.avatar) : String(u.avatar)) : null,
            color: u ? (u.color || null) : null,
            type: String(m[uid] || 'like'),
            reactedAt: at[uid] || null,
            at: at[uid] || null
          });
        }
        people.sort((a, b) => String(b.at || '').localeCompare(String(a.at || '')));
        return send(res, 200, {
          counts: reactionCounts(post),
          total: people.length,
          people: people.slice(0, 200),
          myReaction: myReactionOf(post, me)
        });
      }
      if (act === 'report' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        if (body.fileId) {
          const rec = createReport('image', String(body.fileId), me, Object.assign({}, body, { postId: post.id }));
          return send(res, 200, { ok: true, report: { id: rec.id, type: rec.type, targetId: rec.targetId, at: rec.at } });
        }
        const rec = createReport('post', post.id, me, body);
        return send(res, 200, { ok: true, report: { id: rec.id, type: rec.type, targetId: rec.targetId, at: rec.at } });
      }
      if (act === 'notify' && req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const on = (body.on === true || body.on === 'true' || body.notify === true || body.notify === 'true');
        if (!postNotifs[me.id]) postNotifs[me.id] = {};
        if (on) postNotifs[me.id][post.id] = true; else delete postNotifs[me.id][post.id];
        savePostNotifs();
        return send(res, 200, { ok: true, notify: on, postId: post.id });
      }
      if (act === 'save' && (req.method === 'POST' || req.method === 'DELETE')) {
        if (!postVisibleTo(post, me)) return fail(res, 403, 'not_allowed');
        const cur = postSavedBy(me.id, post.id);
        let want = !cur;
        if (req.method === 'POST') {
          const body = await readJsonBody(req);
          if (!body) return fail(res, 400, 'bad_json');
          want = (body.saved === true || body.saved === 'true') ? true : ((body.saved === false || body.saved === 'false') ? false : !cur);
        }
        const list = Array.isArray(savedPosts[me.id]) ? savedPosts[me.id].filter((x) => x !== post.id) : [];
        if (want) list.unshift(post.id);
        savedPosts[me.id] = list.slice(0, 500);
        saveSaved();
        return send(res, 200, { ok: true, saved: want, count: savedPosts[me.id].length });
      }
      if (act === 'share' && req.method === 'POST') {
        if (!postVisibleTo(post, me)) return fail(res, 404, 'post_not_found');
        let sBody = null;
        try { sBody = await readJsonBody(req); } catch (e) { sBody = null; }
        const sRoomId = sBody && sBody.roomId ? String(sBody.roomId) : '';
        const sRoom = sRoomId ? roomById(sRoomId) : null;
        post.shares = (Number(post.shares) || 0) + 1;
        savePosts();
        notifyPostShare(post, me, sRoom ? (sRoom.name || 'محادثة') : '');
        return send(res, 200, { ok: true, shares: post.shares });
      }
      if (act === 'comments' && req.method === 'GET') {
        return send(res, 200, commentsPayloadOf(post, me));
      }
      if (act === 'comments' && req.method === 'POST') {
        if (blockBetweenIds(post.uid, me.id)) return fail(res, 403, 'blocked');
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const text = String(body.text || '').slice(0, 1000).trim();
        let audio = null;
        const audioId = String(body.file || body.fileId || body.audioFileId || body.audioId || (body.audio && body.audio.id) || '').trim();
        if (audioId) {
          const am = fileMeta[audioId];
          if (!am) return fail(res, 400, 'audio_file_not_found');
          if (!String(am.mime || '').startsWith('audio/')) return fail(res, 400, 'not_audio');
          const rawDur = Number(body.durationMs || body.audioDurationMs || (body.audio && body.audio.durationMs) || am.durationMs) || 0;
          const dur = Math.min(Math.max(Math.round(rawDur), 0), 600000);
          audio = { id: audioId, name: am.name || '', mime: am.mime || '', size: Number(am.size) || 0, durationMs: dur };
        }
        // 4.107: مرفقات التعليق — لحد 4 مرفقات، صور أو فيديو
        const commentMedia = [];
        // 4.108: more than 4 attachments = clear error, not a silent trim
        const rawIds = Array.isArray(body.fileIds) ? body.fileIds : (Array.isArray(body.mediaIds) ? body.mediaIds : []);
        if (rawIds.length > 4) return fail(res, 400, 'media_too_many');
        const rawCommentIds = rawIds.slice(0, 4);
        for (const rawFid of rawCommentIds) {
          const fid = String(rawFid || '').trim();
          const fm = fid ? fileMeta[fid] : null;
          if (!fm) return fail(res, 400, 'media_file_not_found');
          if (!fileOwnedBy(fid, me)) return fail(res, 403, 'file_not_owned');
          const fmime = String(fm.mime || '');
          const isImg = fmime.indexOf('image/') === 0;
          const isVid = fmime.indexOf('video/') === 0;
          if (!isImg && !isVid) return fail(res, 400, 'media_type_not_allowed');
          const fsize = Number(fm.size) || 0;
          if (isImg && fsize > 10 * 1024 * 1024) return fail(res, 400, 'media_image_too_large');
          if (isVid && fsize > 20 * 1024 * 1024) return fail(res, 400, 'media_video_too_large');
          commentMedia.push(fid);
        }
        if (!text && !audio && !commentMedia.length) return fail(res, 400, 'empty_comment');
        if (!Array.isArray(post.comments)) post.comments = [];
        const c = { id: newId(), uid: me.id, text: text, createdAt: new Date().toISOString() };
        if (audio) { c.audio = audio; c.audioUrl = fileUrl(audio.id); }
        if (commentMedia.length) c.media = commentMedia;
        post.comments.push(c);
        savePosts();
        const label = text || (audio ? 'رسالة صوتية' : 'مرفق');
        notifyPostWatchers(post, me, 'comment', label);
        if (post.uid !== me.id) addNotif(post.uid, { type: 'comment', actorUid: me.id, postId: post.id, pageId: post.pageId || null, text: label });
        notifyMentions(text, me, { postId: post.id, pageId: post.pageId || null, commentId: String(c.id), refType: 'comment' });
        if (post.uid !== me.id) pushInteraction(post.uid, 'comment', { title: ((me.displayName || me.username || 'TOPY One') + ' • تعليق'), body: label, postId: post.id });
        const out = commentsPayloadOf(post, me);
        return send(res, 200, { comment: commentPayload(c, me, post.uid), comments: out.comments, count: out.count });
      }
      if (act === 'delete' && req.method === 'POST') {
        if (post.uid !== me.id) return fail(res, 403, 'not_yours');
        deletePostById(post.id);
        return send(res, 200, { ok: true });
      }
      return fail(res, 400, 'bad_action');
    }

    // عدّاد مشاهدات عام لأي حاجة (حالة، رسالة، فيديو بعدين)
    if (p === '/api/views' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body || !body.type || !body.id) return fail(res, 400, 'bad_json');
      const type = String(body.type);
      if (!['post', 'status', 'message', 'video'].includes(type)) return fail(res, 400, 'bad_type');
      if (type === 'status') {
        const st = statuses.find((x) => x.id === body.id);
        if (!st) return fail(res, 404, 'status_not_found');
      }
      const n = addView(type, body.id, me.id);
      return send(res, 200, { count: n });
    }

    if (p === '/api/views' && req.method === 'GET') {
      const type = String(url.searchParams.get('type') || '');
      const id = String(url.searchParams.get('id') || '');
      if (!type || !id) return fail(res, 400, 'bad_request');
      const out = { type: type, id: id, count: viewCount(type, id) };
      if (url.searchParams.get('viewers') === '1') {
        let ownerId = null;
        if (type === 'status') { const st = statuses.find((x) => x.id === id); ownerId = st ? st.uid : null; }
        if (type === 'post') { const po = posts.find((x) => x.id === id); ownerId = po ? po.uid : null; }
        if (ownerId !== me.id) return fail(res, 403, 'not_yours');
        out.viewers = viewersOf(type, id);
      }
      return send(res, 200, out);
    }



    if (p === '/api/me/account' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      if (typeof body.username === 'string') {
        const un = body.username.trim().toLowerCase();
        if (!/^[a-z0-9_.]{3,24}$/.test(un)) return fail(res, 400, 'username_invalid');
        if (un !== String(me.username || '').toLowerCase() && RESERVED_USERNAMES.indexOf(un) >= 0) return send(res, 400, { error: 'username_reserved', message: 'الاسم ده محجوز، اختار اسم تاني' });
        const taken = users.find((x) => x.id !== me.id && String(x.username || '').toLowerCase() === un);
        if (taken) return fail(res, 409, 'username_taken');
        me.username = un;
      }
      saveUsers();
      const u = publicUser(me, me);
      u.avatar = me.avatar || null;
      u.cover = me.cover || null;
      u.coverUrl = me.cover ? (fileMeta[me.cover] ? fileUrl(me.cover) : String(me.cover)) : null;
      u.avatarUrl = me.avatar ? (fileMeta[me.avatar] ? fileUrl(me.avatar) : String(me.avatar)) : null;
      u.email = me.email || null;
      u.emailVerified = !!(me.emailVerified === true || (me.googleSub && me.email));
      u.hasPassword = !!(me.hash && me.salt);
      return send(res, 200, { user: u });
    }

    // ===== 4.167: التحقق بخطوتين على الحساب =====
    if (p === '/api/me/2fa/status' && req.method === 'GET') {
      return send(res, 200, { ok: true, enabled: userTotpEnabled(me), pending: !!(me.userTotpPending && me.userTotpPending.secret), recoveryLeft: userRecoveryLeft(me) });
    }
    if (p === '/api/me/2fa/setup' && req.method === 'POST') {
      if (userTotpEnabled(me)) return fail(res, 409, 'already_enabled');
      if (!rateLimit('user2fa:' + me.id, 10, 3600000)) return send(res, 429, { error: 'rate_limited', retryAfterSec: 600 });
      const secret = b32Encode(crypto.randomBytes(20));
      me.userTotpPending = { secret: secret, at: new Date().toISOString() };
      saveUsers();
      const label = encodeURIComponent('TOPY One: ' + (me.username || me.id));
      const otpauth = 'otpauth://totp/' + label + '?secret=' + secret + '&issuer=' + encodeURIComponent('TOPY One') + '&algorithm=SHA1&digits=6&period=30';
      return send(res, 200, { ok: true, secret: secret, otpauth: otpauth, digits: 6, period: 30 });
    }
    if (p === '/api/me/2fa/enable' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const pend = me.userTotpPending;
      if (!pend || !pend.secret) return fail(res, 400, 'setup_required');
      if (!totpOk(pend.secret, body.code)) return fail(res, 400, 'code_invalid');
      const codes = recoveryCodesNew(8);
      me.userTotp = { secret: pend.secret, enabledAt: new Date().toISOString() };
      me.userRecovery = codes.map((c) => ({ h: recoveryHash(c), usedAt: null }));
      delete me.userTotpPending;
      saveUsers();
      return send(res, 200, { ok: true, enabled: true, recoveryCodes: codes });
    }
    if (p === '/api/me/2fa/disable' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      if (me.hash && me.salt) {
        if (hashPassword(String(body.password || ''), me.salt) !== me.hash) return fail(res, 401, 'bad_credentials');
      } else if (!userTotpEnabled(me)) {
        return send(res, 200, { ok: true, enabled: false });
      }
      if (!userTotpEnabled(me)) return send(res, 200, { ok: true, enabled: false });
      let goodD = totpOk((me.userTotp || {}).secret, body.code);
      if (!goodD) goodD = await consumeUserRecovery(me, body.code);
      if (!goodD) return fail(res, 400, 'code_invalid');
      me.userTotp = null;
      me.userRecovery = [];
      delete me.userTotpPending;
      saveUsers();
      return send(res, 200, { ok: true, enabled: false });
    }
    if (p === '/api/me/password' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const next = String(body.next || '');
      if (next.length < 6) return fail(res, 400, 'password_short');
      if (me.hash && me.salt) {
        const cur = String(body.current || '');
        if (hashPassword(cur, me.salt) !== me.hash) return fail(res, 401, 'bad_credentials');
      }
      const salt = crypto.randomBytes(16).toString('hex');
      me.salt = salt;
      me.hash = hashPassword(next, salt);
      saveUsers();
      // 4.157: تغيير كلمة السر بيلغي باقي الجلسات، الجلسة الحالية بس هي اللي تفضل
      const revokedPw = revokeOtherSessions(me.id, tokenOf(req, url));
      return send(res, 200, { ok: true, otherSessionsRevoked: revokedPw });
    }

    if (p === '/api/me/privacy' && req.method === 'GET') {
      const cur = privacyOf(me);
      const st = privacySettingsOf(me);
      return send(res, 200, { ok: true, privacy: Object.assign({}, cur, st), settings: st, modes: PRIV_MODES });
    }
    if (p === '/api/me/privacy' && (req.method === 'POST' || req.method === 'PUT')) {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const cur = privacyOf(me);
      // 4.159: الحقول اللي مش في الطلب ما تضيعش لما نحفظ (كانت بتتمسح لو الطلب مش شاملها)
      for (const k of ['bio', 'photos', 'addMe', 'callMe', 'birthday', 'profileInfo']) {
        if (me.privacy && me.privacy[k] !== undefined) cur[k] = normPrivField(me.privacy[k]);
      }
      if (typeof body.lastSeen === 'string') cur.lastSeen = ['everyone', 'contacts', 'nobody', 'custom'].includes(body.lastSeen) ? body.lastSeen : 'everyone';
      if (body.profilePhoto !== undefined) {
        const pv = normVis(body.profilePhoto, false);
        const badPv = [].concat(pv.ids || [], pv.close || []).filter((id) => !userById(id));
        if (badPv.length) return send(res, 400, { ok: false, error: 'invalid_ids', field: 'profilePhoto', invalidIds: badPv.slice(0, 20) });
        cur.profilePhoto = pv;
      }
      if (body.statusAudience !== undefined) {
        const sv = normVis(body.statusAudience, true);
        const badSv = [].concat(sv.ids || [], sv.close || [], sv.exceptIds || []).filter((id) => !userById(id));
        if (badSv.length) return send(res, 400, { ok: false, error: 'invalid_ids', field: 'statusAudience', invalidIds: badSv.slice(0, 20) });
        cur.statusAudience = sv;
      }
      if (typeof body.allowReshare === 'boolean') cur.statusAudience.allowReshare = body.allowReshare;
      if (typeof body.readReceipts === 'boolean') cur.readReceipts = body.readReceipts;
      const exSrc = (body.exceptions && typeof body.exceptions === 'object') ? body.exceptions : {};
      for (const f of ['bio', 'photos', 'addMe', 'callMe', 'birthday', 'profileInfo']) {
        if (body[f] === undefined && exSrc[f] === undefined) continue;
        if (typeof body[f] === 'string' && !PRIV_MODES.includes(body[f])) return send(res, 400, { ok: false, error: 'bad_value', field: f, allowed: PRIV_MODES });
        const bm = (body[f] && typeof body[f] === 'object') ? String(body[f].mode || '') : '';
        if (bm && !PRIV_MODES.includes(bm)) return send(res, 400, { ok: false, error: 'bad_value', field: f, allowed: PRIV_MODES });
        let next = normPrivField(cur[f]);
        if (body[f] !== undefined) next = normPrivField(body[f]);
        const ex = exSrc[f];
        if (ex && typeof ex === 'object') {
          next = { mode: next.mode, allow: cleanNames(ex.allow), deny: cleanNames(ex.deny) };
        }
        const bad = [].concat(next.allow, next.deny).filter((nm) => !users.some((x) => String(x.username || '').toLowerCase() === nm));
        if (bad.length) return send(res, 400, { ok: false, error: 'unknown_username', field: f, usernames: bad.slice(0, 20) });
        cur[f] = next;
      }
      me.privacy = cur;
      saveUsers();
      return send(res, 200, { ok: true, privacy: Object.assign({}, cur, privacySettingsOf(me)), settings: privacySettingsOf(me) });
    }

    const mPrefs = /^\/api\/rooms\/([^/]+)\/prefs$/.exec(p);
    if (mPrefs && req.method === 'POST') {
      const room = roomById(mPrefs[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (!canAccessRoom(room, me)) return fail(res, 403, 'not_member');
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      if (!room.prefs) room.prefs = {};
      const mine = room.prefs[me.id] || {};
      if (typeof body.muted === 'boolean') {
        mine.muted = body.muted;
        if (!body.muted) { mine.mutedUntil = null; mine.mutedForever = false; }
      }
      const muteHours = (body.muteHours !== undefined && body.muteHours !== null) ? Number(body.muteHours) : null;
      if (muteHours !== null) {
        if (!isFinite(muteHours) || muteHours <= 0 || muteHours > 24 * 365) return fail(res, 400, 'bad_mute_hours');
        mine.muted = true;
        mine.mutedForever = false;
        mine.mutedUntil = new Date(Date.now() + muteHours * 3600 * 1000).toISOString();
      }
      if (body.muteForever === true) { mine.muted = true; mine.mutedForever = true; mine.mutedUntil = null; }
      if (body.muteForever === false) mine.mutedForever = false;
      if (typeof body.mutedUntil === 'string' && body.mutedUntil) {
        const t = new Date(body.mutedUntil);
        if (isNaN(t.getTime())) return fail(res, 400, 'bad_muted_until');
        mine.muted = true;
        mine.mutedForever = false;
        mine.mutedUntil = t.toISOString();
      }
      if (body.mutedUntil === null) mine.mutedUntil = null;
      if (typeof body.archived === 'boolean') mine.archived = body.archived;
      if (typeof body.hidden === 'boolean') mine.hidden = body.hidden;
      mine.updatedAt = new Date().toISOString();
      room.prefs[me.id] = mine;
      saveRooms();
      return send(res, 200, { prefs: mine, room: roomPayload(room, me) });
    }

    // حذف غرفة: المالك بيمسحها للكل، وأي عضو بيشيلها من لسته بس (خروج)
    const mRoomDelete = /^\/api\/rooms\/([^/]+)\/delete$/.exec(p);
    const mRoomDelRest = (!mRoomDelete && req.method === 'DELETE') ? /^\/api\/rooms\/([^/]+)$/.exec(p) : null;
    if ((mRoomDelete && req.method === 'POST') || mRoomDelRest) {
      const delId = (mRoomDelete || mRoomDelRest)[1];
      const room = roomById(delId);
      if (!room) return fail(res, 404, 'room_not_found');
      const hideForMe = () => {
        if (!room.prefs) room.prefs = {};
        const mine = room.prefs[me.id] || {};
        mine.hidden = true;
        mine.hiddenAt = new Date().toISOString();
        room.prefs[me.id] = mine;
        saveRooms();
      };
      if (room.kind === 'dm') {
        // المحادثة الخاصة مش بتتمسح من عند الطرف التاني — بتتشال من لستة اللي طلب
        hideForMe();
        return send(res, 200, { ok: true, left: true, dm: true });
      }
      if (room.createdBy === me.id) {
        const msgCount = (roomIndex[room.id] || []).length;
        console.error('room_delete', room.id, 'by', me.id, 'msgs', msgCount);
        deleteRoomById(room.id);
        return send(res, 200, { ok: true, deleted: true });
      }
      // عضو عادي: خروج، الغرفة بتفضل شغالة لباقي الأعضاء
      room.members = (room.members || []).filter((u) => u !== me.id);
      room.admins = (room.admins || []).filter((u) => u !== me.id);
      hideForMe();
      console.error('room_leave', room.id, 'by', me.id);
      return send(res, 200, { ok: true, left: true });
    }

    // ===== 4.147: تفضيلات الإشعارات — قراءة كاملة، كتابة جزئية =====
    if (p === '/api/me/notifications' && (req.method === 'GET' || req.method === 'POST')) {
      if (req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const prefs = (me.notifPrefs && typeof me.notifPrefs === 'object') ? me.notifPrefs : {};
        for (let i = 0; i < NOTIF_CATEGORIES.length; i += 1) {
          const c = NOTIF_CATEGORIES[i];
          if (!Object.prototype.hasOwnProperty.call(body, c)) continue;
          if (typeof body[c] !== 'boolean') return fail(res, 400, 'bad_notification_pref');
          prefs[c] = body[c];
        }
        me.notifPrefs = prefs;
        if (Object.prototype.hasOwnProperty.call(body, 'pausedUntil')) {
          const v = body.pausedUntil;
          if (v === null || v === '') me.notifPausedUntil = null;
          else {
            const t = new Date(String(v)).getTime();
            if (!t || !isFinite(t)) return fail(res, 400, 'bad_paused_until');
            me.notifPausedUntil = new Date(t).toISOString();
          }
        }
        saveUsers();
      }
      const map = notifPrefsOf(me);
      const out = {};
      for (let i = 0; i < NOTIF_CATEGORIES.length; i += 1) { const c = NOTIF_CATEGORIES[i]; out[c] = map[c]; }
      out.pausedUntil = me.notifPausedUntil || null;
      out.paused = notifPaused(me);
      return send(res, 200, out);
    }

    // ===== 4.149: إشعارات الحالة لكل شخص — قايمة uids، الافتراضي فاضية =====
    if (p === '/api/me/status-notifications' && (req.method === 'GET' || req.method === 'POST')) {
      let list = Array.isArray(me.statusNotifUids) ? me.statusNotifUids.filter((x) => typeof x === 'string' && x) : [];
      if (req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const add = (body.add === undefined || body.add === null) ? '' : String(body.add).trim();
        const rem = (body.remove === undefined || body.remove === null) ? '' : String(body.remove).trim();
        if (add && rem) return fail(res, 400, 'bad_request');
        if (!add && !rem) return fail(res, 400, 'nothing_to_change');
        if (add) {
          if (add === String(me.id)) return fail(res, 400, 'self');
          if (!userById(add)) return fail(res, 404, 'user_not_found');
          if (list.indexOf(add) < 0) {
            if (list.length >= 500) return fail(res, 400, 'too_many');
            list = list.concat([add]);
          }
        } else {
          list = list.filter((x) => x !== rem);
        }
        me.statusNotifUids = list;
        saveUsers();
      }
      return send(res, 200, { uids: list });
    }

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
        if (y < 1900 || y > new Date().getFullYear()) return fail(res, 400, 'birth_year_invalid');
        me.birthYear = y;
        if (me.birthday) me.birthday = String(y) + String(me.birthday).slice(4);
      }
      if (body.gender === null) me.gender = null;
      else if (typeof body.gender === 'string') me.gender = ['male', 'female', 'other'].includes(body.gender) ? body.gender : null;
      // 4.146: genderCustom نص حر (40 حرف) بيتخزن بس لما gender = other، وبيتمسح لما gender يتغير لأي حاجة تانية
      if (me.gender !== 'other') me.genderCustom = null;
      else if (body.genderCustom === null) me.genderCustom = null;
      else if (typeof body.genderCustom === 'string') me.genderCustom = body.genderCustom.replace(/[\u0000-\u001f]/g, '').trim().slice(0, 40) || null;
      if (body.bio === null) me.bio = null;
      else if (typeof body.bio === 'string') me.bio = body.bio.trim().slice(0, 200) || null;
      if (body.avatar === null) me.avatar = null;
      else if (typeof body.avatar === 'string') {
        if (!body.avatar) me.avatar = null;
        else {
          const aid = fileIdFromAny(body.avatar);
          if (!aid) return fail(res, 400, 'file_not_found');
          if (!fileOwnedBy(aid, me)) return fail(res, 403, 'file_not_owned');
          me.avatar = aid;
        }
      }
      const coverVal = (body.cover !== undefined) ? body.cover : (body.coverUrl !== undefined ? body.coverUrl : body.coverFileId);
      if (coverVal === null) me.cover = null;
      else if (typeof coverVal === 'string') {
        const coverRaw = coverVal.trim();
        // 4.106: سلسلة فاضية = مفيش تغيير (مش مسح) — المسح بـnull
        if (coverRaw) {
          const cid = fileIdFromAny(coverRaw);
          if (cid && !fileOwnedBy(cid, me)) return fail(res, 403, 'file_not_owned');
          if (cid) me.cover = cid;
          else if (/^https?:\/\//.test(coverRaw)) me.cover = coverRaw.slice(0, 300);
          else return fail(res, 400, 'file_not_found');
        }
      }
      if (body.links !== undefined) me.links = cleanLinks(body.links);
      if (body.category === null) me.category = null;
      else if (typeof body.category === 'string') me.category = body.category.trim().slice(0, 30) || null;
      if (body.city === null) me.city = null;
      else if (typeof body.city === 'string') me.city = body.city.trim().slice(0, 80) || null;
      if (body.country === null) me.country = null;
      else if (typeof body.country === 'string') me.country = body.country.trim().slice(0, 80) || null;
      if (body.hometown === null) me.hometown = null;
      else if (typeof body.hometown === 'string') me.hometown = body.hometown.trim().slice(0, 80) || null;
      const rsInput = (body.relationshipStatusCode !== undefined) ? body.relationshipStatusCode
        : (body.relationshipStatus !== undefined ? body.relationshipStatus : undefined);
      if (rsInput !== undefined) {
        if (rsInput === null || rsInput === '') { me.relationshipStatus = null; me.relationshipStatusCode = null; }
        else {
          const rs = relStatusFromInput(rsInput);
          if (rs === 'invalid') return fail(res, 400, 'relationship_status_invalid');
          me.relationshipStatus = rs ? rs.ar : null;
          me.relationshipStatusCode = rs ? rs.code : null;
        }
      }
      if (body.birthday !== undefined) {
        if (body.birthday === null || body.birthday === '') { me.birthday = null; me.birthYear = null; }
        else {
          const bd = cleanDateOnly(body.birthday);
          if (!bd) return fail(res, 400, 'birthday_invalid');
          me.birthday = bd;
          me.birthYear = Number(bd.slice(0, 4));
        }
      }
      if (typeof body.birthdayShowYear === 'boolean') me.birthdayShowYear = body.birthdayShowYear;
      if (body.relationshipSince !== undefined) {
        if (body.relationshipSince === null || body.relationshipSince === '') me.relationshipSince = null;
        else {
          const rs = cleanDateOnly(body.relationshipSince);
          if (!rs) return fail(res, 400, 'relationship_since_invalid');
          me.relationshipSince = rs;
        }
      }
      if (body.family !== undefined) {
        if (body.family === null) me.family = [];
        else {
          const fam = cleanFamily(body.family);
          if (!fam) return fail(res, 400, 'family_invalid');
          me.family = fam;
        }
      }
      if (body.work !== undefined) me.work = cleanRecordList(body.work, ['title', 'company', 'from', 'to'], 10, 80);
      if (body.education !== undefined) {
        if (body.education === null) me.education = [];
        else {
          const edu = cleanEducation(body.education);
          if (!Array.isArray(edu)) return fail(res, 400, 'education_type_invalid');
          me.education = edu;
        }
      }
      // 4.139: verified بيتظبط من لوحة الأدمن بس — أي قيمة جاية من هنا بتتطنش
      if (body.hobbies !== undefined) me.hobbies = cleanTextList(body.hobbies, 10, 80);
      if (body.interests !== undefined) me.interests = cleanTextList(body.interests, 10, 80);
      saveUsers();
      return send(res, 200, { user: publicUser(me, me) });
    }

    // ===== 4.132: /api/ai — تلخيص/ترجمة/كابشن. المفتاح على السيرفر بس والنص مش بيتسجل. =====
    // ===== 4.133: /api/gifs — بحث GIF عبر جيبي، المفتاح على السيرفر والكاش 5 دقايق =====
    if (p === '/api/gifs' && req.method === 'GET') {
      const qGif = String(url.searchParams.get('q') || '').trim().slice(0, 80);
      const limGif = Math.max(1, Math.min(Number(url.searchParams.get('limit')) || 24, 50));
      if (!String(process.env.GIPHY_API_KEY || '').trim()) return fail(res, 503, 'gif_not_configured');
      let itemsGif = null;
      try {
        itemsGif = await gifSearch(qGif, limGif);
      } catch (e) {
        return fail(res, 502, 'gif_unavailable');
      }
      return send(res, 200, { ok: true, q: qGif, count: itemsGif.length, gifs: itemsGif });
    }
    if (p === '/api/ai' && req.method === 'POST') {
      const bodyAi = await readJsonBody(req);
      if (!bodyAi) return fail(res, 400, 'bad_json');
      const task = String(bodyAi.task || '').toLowerCase();
      if (['summarize', 'translate', 'caption'].indexOf(task) < 0) return fail(res, 400, 'bad_task');
      const textAi = String(bodyAi.text || '').trim();
      if (!textAi) return fail(res, 400, 'text_required');
      if (textAi.length > 2000) return fail(res, 400, 'text_too_long');
      const langAi = /^[a-z]{2}(-[A-Za-z]{2})?$/.test(String(bodyAi.lang || '')) ? String(bodyAi.lang) : 'ar';
      if (!String(process.env.GEMINI_API_KEY || '').trim()) return fail(res, 503, 'ai_not_configured');
      let aiOut = null;
      try {
        aiOut = await geminiGenerate(task, textAi, langAi);
      } catch (e) {
        const code = String((e && e.code) || '');
        if (code === 'quota') return fail(res, 503, 'ai_quota');
        return fail(res, 502, 'ai_unavailable');
      }
      return send(res, 200, { ok: true, task: task, lang: langAi, model: aiOut.model, text: aiOut.text, ms: aiOut.ms });
    }
    if (p === '/api/statuses' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const type = ['text', 'image', 'video', 'audio'].includes(body.type) ? body.type : 'text';
      const text = String(body.text || '').slice(0, 300).trim();
      let file = null;
      if (body.fileId) {
        const fm = fileMeta[body.fileId];
        if (!fm) return fail(res, 400, 'file_not_found');
        if (!fileOwnedBy(body.fileId, me)) return fail(res, 403, 'file_not_owned');
        file = { id: body.fileId, name: fm.name, mime: fm.mime, size: fm.size };
      }
      // صوت اختياري (مزيكا من جهاز المستخدم) — بيترفع من نفس مسار /api/upload
      let audio = null;
      const audioId = String(body.audioFileId || body.audioId || (body.audio && body.audio.id) || '').trim();
      if (audioId) {
        const am = fileMeta[audioId];
        if (!am) return fail(res, 400, 'audio_file_not_found');
        if (!fileOwnedBy(audioId, me)) return fail(res, 403, 'file_not_owned');
        if (!String(am.mime || '').startsWith('audio/')) return fail(res, 400, 'not_audio');
        // 4.129: حدود المزيكا — 10 ميجا و5 دقايق
        const amSize = Number(am.size) || 0;
        if (amSize > 10 * 1024 * 1024) return fail(res, 400, 'audio_too_large');
        const amDur = Number(am.durationMs) || 0;
        if (amDur > 300000) return fail(res, 400, 'audio_too_long');
        const audioTitle = String(body.audioTitle || (body.audio && body.audio.title) || '').replace(/[\u0000-\u001f]/g, '').trim().slice(0, 120);
        const artworkId = String(body.audioArtworkFileId || (body.audio && body.audio.artworkFileId) || '').trim();
        if (artworkId && !fileMeta[artworkId]) return fail(res, 400, 'artwork_file_not_found');
        audio = { id: audioId, name: am.name || '', mime: am.mime || '', size: amSize, durationMs: amDur };
        if (audioTitle) audio.title = audioTitle;
        if (artworkId) audio.artworkId = artworkId;
      }
      let audioUrl = null;
      if (!audio) {
        const givenUrl = String(body.audioUrl || '').trim();
        if (givenUrl) {
          if (!/^(\/files\/[^\s]+|https?:\/\/\S+)$/.test(givenUrl)) return fail(res, 400, 'bad_audio_url');
          audioUrl = givenUrl.slice(0, 500);
        }
      }
      // 4.145: audioPlacement اختياري. null/ناقص = الافتراضي. x,y بيتقصوا لـ 0..1 و scale لـ 0.65..1.5. غير الأرقام = رفض.
      let audioPlacement = null;
      if (body.audioPlacement !== undefined && body.audioPlacement !== null) {
        const ap = body.audioPlacement;
        if (typeof ap !== 'object' || Array.isArray(ap) || typeof ap.x !== 'number' || typeof ap.y !== 'number' || typeof ap.scale !== 'number' || !Number.isFinite(ap.x) || !Number.isFinite(ap.y) || !Number.isFinite(ap.scale)) {
          return fail(res, 400, 'bad_audio_placement');
        }
        const cl = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
        audioPlacement = { x: cl(ap.x, 0, 1), y: cl(ap.y, 0, 1), scale: cl(ap.scale, 0.65, 1.5) };
      }
      if (type === 'text' && !text && !audio && !audioUrl) return fail(res, 400, 'empty_status');
      if (type === 'audio' && !audio && !audioUrl) return fail(res, 400, 'audio_required');
      if (type !== 'text' && type !== 'audio' && !file) return fail(res, 400, 'file_required');
      const now = Date.now();
      // مدة الحالة: 6/12/24/48/72 ساعة، والافتراضي ٢٤
      const askedHours = Number(body.hours || body.durationHours);
      const hours = [6, 12, 24, 48, 72].includes(askedHours) ? askedHours : 24;
      const st = {
        id: newId(), uid: me.id, type, text, file, hours: hours,
        createdAt: new Date(now).toISOString(),
        expiresAt: new Date(now + hours * 3600 * 1000).toISOString()
      };
      if (audio) st.audio = audio;
      if (audioUrl) st.audioUrl = audioUrl;
      if (audioPlacement && (audio || audioUrl)) st.audioPlacement = audioPlacement;
      statuses.push(st);
      saveStatuses();
      // 4.150: الإشعار بيتبعت وقت الإنشاء بس — مفيش مسار تعديل للحالة، فمفيش دفعة تانية
      pushStatusToSubscribers(me, st);
      return send(res, 200, { status: statusOut(st) });
    }

    const mStatusReact = /^\/api\/statuses\/([^/]+)\/react$/.exec(p);
    if (mStatusReact && req.method === 'POST') {
      const st = statuses.find((x) => x.id === mStatusReact[1]);
      if (!st) return fail(res, 404, 'status_not_found');
      if (st.uid === me.id) return fail(res, 400, 'own_status');
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const emoji = String(body.emoji || '').slice(0, 8);
      const quick = String(body.text || '').slice(0, 500).trim();
      if (!emoji && !quick) return fail(res, 400, 'empty_reaction');
      const owner = userById(st.uid);
      if (!owner) return fail(res, 404, 'user_not_found');
      let room = rooms.find((r) => r.kind === 'dm' && (r.members || []).includes(me.id) && (r.members || []).includes(owner.id));
      if (!room) {
        room = { id: newId(), kind: 'dm', name: 'dm', description: '', emoji: '\uD83D\uDCAC', members: [me.id, owner.id], createdBy: me.id, createdAt: new Date().toISOString() };
        rooms.push(room);
        saveRooms();
        roomIndex[room.id] = [];
      }
      const storyLabel = st.text ? String(st.text).slice(0, 40) : '\u0635\u0648\u0631\u0629';
      const msgText = (emoji ? emoji + ' ' : '') + (quick ? quick + '\n' : '') + '\u21A9 \u0627\u0644\u062d\u0627\u0644\u0629: ' + storyLabel;
      const idx = roomIndex[room.id] || [];
      const mid = idx.length ? idx[idx.length - 1].id + 1 : 1;
      const msg = { id: mid, room: room.id, uid: me.id, type: 'text', text: msgText, file: null, replyTo: null, createdAt: new Date().toISOString() };
      appendMessage(room.id, msg);
      if (!Array.isArray(st.reactions)) st.reactions = [];
      st.reactions.push({ uid: me.id, emoji: emoji, text: quick, at: new Date().toISOString() });
      saveStatuses();
      // 4.143: صاحب الحالة بيوصله إشعار تفاعل — ومفيش تكرار لو تفاعل أكتر من مرة
      removeNotif(st.uid, { type: 'status_reaction', actorUid: me.id, statusId: st.id });
      addNotif(st.uid, { type: 'status_reaction', actorUid: me.id, statusId: st.id, refType: 'status', text: (emoji || quick || 'تفاعل') });
      return send(res, 200, { ok: true, roomId: room.id, message: messagePayload(msg, me) });
    }

    if (p === '/api/statuses' && req.method === 'GET') {
      // 3.38: الفلترة على السيرفر مش في الواجهة.
      // الافتراضي: حالاتي + حالات اللي متابعهم. ?scope=all = كل اللي مسموح له يشوفه، ?scope=mine = حالاتي بس.
      const scope = String(url.searchParams.get('scope') || 'following').toLowerCase();
      const myFollowing = Array.isArray(me.following) ? me.following : [];
      const alive = activeStatuses().filter((st) => {
        // 4.146: الهايلايت المنتهي مش بيظهر في شريط القصص الحية
        if (new Date(st.expiresAt).getTime() <= Date.now()) return false;
        if (st.uid === me.id) return true;
        if (scope === 'mine') return false;
        if (scope === 'all') return true;
        return myFollowing.indexOf(st.uid) >= 0;
      });
      const byUser = new Map();
      for (const st of alive) {
        if (!byUser.has(st.uid)) byUser.set(st.uid, []);
        byUser.get(st.uid).push(st);
      }
      const groups = [];
      for (const [uid, items] of byUser) {
        const u = userById(uid);
        if (!u) continue;
        if (!statusVisibleTo(u, me)) continue;
        if (blockBetweenIds(u.id, me.id)) continue;
        items.sort((a, b) => new Date(a.createdAt) - new Date(b.createdAt));
        // 4.164: حلقة حالاتي عندي دايماً مقفولة (seen=true) من غير ما تتسجل مشاهدة لنفسي
        groups.push({ user: publicUser(u, me), items: items.map(statusOut), seen: String(uid) === String(me.id) ? true : !!(reads['status_' + uid] && reads['status_' + uid][me.id]) });
      }
      for (const g of groups) {
        for (const st of g.items) {
          st.views = statusViewCount(st);
          st.reactions = Array.isArray(st.reactions) ? st.reactions : [];
          if (g.user.id === me.id) st.viewers = statusViewersList(st);
        }
      }
      groups.sort((a, b) => (a.user.id === me.id ? -1 : b.user.id === me.id ? 1 : 0));
      return send(res, 200, { groups });
    }

    const mStatusOne = /^\/api\/statuses\/([^/]+)(\/(delete|seen|viewers|react|unreact|highlight|unhighlight))?$/.exec(p);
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
      if (act === 'viewers' && req.method === 'GET') {
        if (st.uid !== me.id) return fail(res, 403, 'not_yours');
        const users = statusViewersList(st);
        // 4.163: count = عدد الصفوف بالظبط (صاحب الحالة مش منهم)، وviews/viewers أسماء بديلة للعميل
        return send(res, 200, { ok: true, count: users.length, views: users.length, users: users, viewers: users });
      }
      if ((act === 'react' || act === 'unreact') && req.method === 'POST') {
        // 3.39: التفاعل على الحالة بيتحفظ على السيرفر (emoji + نص)، ومحدش بيتفاعل مع حالة مش مسموح له يشوفها.
        const ownerSt = userById(st.uid);
        if (!statusVisibleTo(ownerSt, me)) return fail(res, 403, 'not_allowed');
        if (!Array.isArray(st.reactions)) st.reactions = [];
        const ri = st.reactions.findIndex((r) => r && r.uid === me.id);
        if (act === 'unreact') {
          if (ri >= 0) st.reactions.splice(ri, 1);
        } else {
          const body = await readJsonBody(req);
          if (!body) return fail(res, 400, 'bad_json');
          const emoji = String(body.emoji || '').slice(0, 16);
          const rtext = String(body.text || '').slice(0, 200);
          if (!emoji && !rtext) return fail(res, 400, 'empty_reaction');
          const rec = { uid: me.id, emoji: emoji, text: rtext, at: new Date().toISOString() };
          if (ri >= 0) st.reactions[ri] = rec; else st.reactions.push(rec);
        }
        if (String(st.uid) !== String(me.id)) {
          if (act === 'unreact') {
            removeNotif(st.uid, { type: 'status_reaction', actorUid: me.id, statusId: st.id });
          } else {
            removeNotif(st.uid, { type: 'status_reaction', actorUid: me.id, statusId: st.id });
            const lastR = (st.reactions || []).find((r) => r && String(r.uid) === String(me.id));
            addNotif(st.uid, { type: 'status_reaction', actorUid: me.id, statusId: st.id, refType: 'status', text: (lastR && (lastR.emoji || lastR.text)) || 'تفاعل' });
          }
        }
        saveStatuses();
        return send(res, 200, { ok: true, reactions: st.reactions });
      }
      if ((act === 'highlight' || act === 'unhighlight') && req.method === 'POST') {
        // 4.146: تثبيت الحالة بعد 24 ساعة — علامة على نفس الصف، صاحب الحالة بس
        if (st.uid !== me.id) return fail(res, 403, 'not_yours');
        if (act === 'highlight') { if (!st.highlightedAt) st.highlightedAt = new Date().toISOString(); }
        else delete st.highlightedAt;
        saveStatuses();
        return send(res, 200, { ok: true, highlighted: act === 'highlight', status: statusOut(st) });
      }
      if (act === 'seen' && req.method === 'POST') {
        // 4.163: صاحب الحالة مش بيتسجل مشاهدة لنفسه — 200 بالعدد الحالي من غير أي تغيير
        if (String(st.uid) === String(me.id)) {
          const nOwn = statusViewCount(st);
          return send(res, 200, { ok: true, views: nOwn, count: nOwn, self: true });
        }
        if (!reads['status_' + st.uid]) reads['status_' + st.uid] = {};
        reads['status_' + st.uid][me.id] = Date.now();
        saveReads();
        addView('status', st.id, me.id);
        const n = statusViewCount(st);
        return send(res, 200, { ok: true, views: n, count: n });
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
      if (!room.members.includes(me.id)) { room.members.push(me.id); }
      if (room.prefs && room.prefs[me.id] && room.prefs[me.id].hidden) { room.prefs[me.id].hidden = false; }
      saveRooms();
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
        const n = body.name.trim().slice(0, 100000);
        if (n.length < 2) return fail(res, 400, 'name_invalid');
        room.name = n;
      }
      if (typeof body.description === 'string') room.description = body.description.trim().slice(0, 200000);
      if (typeof body.onlyAdmins === 'boolean') room.onlyAdmins = body.onlyAdmins;
      if (typeof body.type === 'string') {
        if (!['group', 'channel'].includes(body.type)) return fail(res, 400, 'bad_type');
        room.onlyAdmins = body.type === 'channel';
      }
      if (typeof body.joinMode === 'string') {
        if (!['open', 'request'].includes(body.joinMode)) return fail(res, 400, 'bad_join_mode');
        room.joinMode = body.joinMode;
      }
      if (typeof body.cover === 'string') {
        if (!body.cover) room.cover = null;
        else {
          if (!fileMeta[body.cover]) return fail(res, 400, 'file_not_found');
          if (!fileOwnedBy(body.cover, me)) return fail(res, 403, 'file_not_owned');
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
        if (!isMember(room, me)) return fail(res, 403, 'not_member');
        const list = (room.members || []).map(userById).filter(Boolean).map((u) =>
          Object.assign(publicUser(u, me), { admin: isRoomAdmin(room, u) })
        );
        return send(res, 200, { members: list });
      }
      if (act === 'members' && req.method === 'POST') {
        if (!isRoomAdmin(room, me)) return fail(res, 403, 'not_admin');
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const target = userById(String(body.uid || ''));
        if (!target) return fail(res, 404, 'user_not_found');
        if (!Array.isArray(room.members)) room.members = [];
        if (room.members.indexOf(target.id) >= 0) return send(res, 200, { ok: true, added: false, members: room.members.slice() });
        room.members.push(target.id);
        if (Array.isArray(room.bans)) room.bans = room.bans.filter((x) => x !== target.id);
        if (Array.isArray(room.requests)) room.requests = room.requests.filter((x) => x.uid !== target.id);
        saveRooms();
        const sysMsg = appendSystemMessage(room, me, (me.displayName || me.username || '') + ' أضاف ' + (target.displayName || target.username || ''));
        return send(res, 200, { ok: true, added: true, members: room.members.slice(), systemMessage: messagePayload(sysMsg, me) });
      }
      if (act === 'join' && req.method === 'POST') {
        if (room.kind === 'dm') return fail(res, 400, 'dm_room');
        if ((room.bans || []).includes(me.id)) return fail(res, 403, 'banned');
        room.members = room.members || [];
        if (!room.members.includes(me.id)) {
          if ((room.joinMode || 'open') === 'request') {
            room.requests = room.requests || [];
            if (!room.requests.some((r) => r.uid === me.id)) {
              room.requests.push({ uid: me.id, at: new Date().toISOString() });
              saveRooms();
            }
            return send(res, 200, { room: roomPayload(room, me), pending: true });
          }
          room.members.push(me.id);
          saveRooms();
        }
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

    const mRoomOps = /^\/api\/rooms\/([^/]+)\/(pin|ban|kick|request|requests|media)$/.exec(p);
    if (mRoomOps) {
      const room = roomById(mRoomOps[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (!canAccessRoom(room, me)) return fail(res, 403, 'not_member');
      const op = mRoomOps[2];

      // تثبيت رسالة في أعلى الغرفة (للأدمن بس)
      if (op === 'pin' && req.method === 'POST') {
        if (!isRoomAdmin(room, me)) return fail(res, 403, 'admins_only');
        const body = await readJsonBody(req);
        const mid = parseInt(String((body && body.messageId) || '0'), 10) || 0;
        const exists = (roomIndex[room.id] || []).some((m) => m.id === mid);
        if (!exists) return fail(res, 404, 'message_not_found');
        room.pins = room.pins || [];
        const on = !(body && body.on === false);
        if (on) {
          if (!room.pins.includes(mid)) room.pins.push(mid);
          if (room.pins.length > 50) room.pins = room.pins.slice(-50);
        } else {
          room.pins = room.pins.filter((x) => x !== mid);
        }
        saveRooms();
        return send(res, 200, { room: roomPayload(room, me) });
      }

      // حظر عضو أو فكه (للأدمن بس)
      if (op === 'ban' && req.method === 'POST') {
        if (!isRoomAdmin(room, me)) return fail(res, 403, 'admins_only');
        const body = await readJsonBody(req);
        const uid = String((body && body.userId) || '');
        if (!uid) return fail(res, 400, 'user_required');
        if (uid === room.createdBy) return fail(res, 400, 'cannot_ban_owner');
        if (uid === me.id) return fail(res, 400, 'cannot_ban_self');
        room.bans = room.bans || [];
        const on = !(body && body.on === false);
        if (on) {
          if (!room.bans.includes(uid)) room.bans.push(uid);
          room.members = (room.members || []).filter((x) => x !== uid);
          room.admins = (room.admins || []).filter((x) => x !== uid);
          room.requests = (room.requests || []).filter((r) => r.uid !== uid);
        } else {
          room.bans = room.bans.filter((x) => x !== uid);
        }
        saveRooms();
        return send(res, 200, { room: roomPayload(room, me) });
      }

      // إزالة عضو من غير حظر
      if (op === 'kick' && req.method === 'POST') {
        if (!isRoomAdmin(room, me)) return fail(res, 403, 'admins_only');
        const body = await readJsonBody(req);
        const uid = String((body && body.userId) || '');
        if (!uid) return fail(res, 400, 'user_required');
        if (uid === room.createdBy) return fail(res, 400, 'cannot_remove_owner');
        room.members = (room.members || []).filter((x) => x !== uid);
        room.admins = (room.admins || []).filter((x) => x !== uid);
        saveRooms();
        return send(res, 200, { room: roomPayload(room, me) });
      }

      // طلب انضمام للغرفة
      if (op === 'request' && req.method === 'POST') {
        if (room.kind === 'dm') return fail(res, 400, 'dm_room');
        if ((room.bans || []).includes(me.id)) return fail(res, 403, 'banned');
        room.members = room.members || [];
        if (!room.members.includes(me.id)) {
          room.requests = room.requests || [];
          if (!room.requests.some((r) => r.uid === me.id)) {
            room.requests.push({ uid: me.id, at: new Date().toISOString() });
            saveRooms();
          }
        }
        return send(res, 200, { room: roomPayload(room, me) });
      }

      // قايمة الطلبات + الموافقة أو الرفض (للأدمن بس)
      if (op === 'requests') {
        if (!isRoomAdmin(room, me)) return fail(res, 403, 'admins_only');
        if (req.method === 'GET') {
          const list = (room.requests || []).map((r) => {
            const u = userById(r.uid);
            return u ? Object.assign(publicUser(u, me), { at: r.at }) : null;
          }).filter(Boolean);
          return send(res, 200, { requests: list });
        }
        if (req.method === 'POST') {
          const body = await readJsonBody(req);
          const uid = String((body && body.userId) || '');
          if (!uid) return fail(res, 400, 'user_required');
          const approve = !!(body && body.approve);
          room.requests = (room.requests || []).filter((r) => r.uid !== uid);
          if (approve) {
            room.members = room.members || [];
            if (!room.members.includes(uid)) room.members.push(uid);
          }
          saveRooms();
          return send(res, 200, { room: roomPayload(room, me) });
        }
      }

      // معرض الصور والملفات والصوت في الغرفة
      if (op === 'media' && req.method === 'GET') {
        const kind = (url.searchParams.get('kind') || 'image');
        const want = kind === 'all' ? ['image', 'file', 'audio', 'video'] : [kind];
        const out = messagesOf(room.id, 0, 100000)
          .filter((m) => !m.deleted && (want.includes(m.type) || (m.files || []).some((f) => want.includes(m.type))))
          .slice(-300)
          .reverse()
          .map((m) => {
            const u = userById(m.uid);
            return {
              id: m.id,
              type: m.type,
              text: String(m.text || '').slice(0, 200),
              file: m.file || (m.files && m.files[0]) || null,
              files: m.files || (m.file ? [m.file] : []),
              senderName: u ? u.displayName : '',
              createdAt: m.createdAt
            };
          });
        return send(res, 200, { items: out });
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
      // 4.159: الدليل بيرجع الحقول الأساسية بس — مفيش نوع ولا مدينة ولا بلد ولا شغل ولا تعليم ولا حالة علاقة ولا لينكات
      const slimUser = (u) => {
        const pu = publicUser(u, me);
        const row = {
          id: pu.id, username: pu.username, displayName: pu.displayName, color: pu.color,
          verified: pu.verified, avatar: pu.avatar, avatarUrl: pu.avatarUrl, category: pu.category,
          followersCount: pu.followersCount, followingCount: pu.followingCount,
          following: pu.following, followsMe: pu.followsMe, mine: pu.mine,
          canAdd: pu.canAdd, canCall: pu.canCall, createdAt: pu.createdAt
        };
        if (pu.lastSeenAt !== undefined) { row.lastSeenAt = pu.lastSeenAt; row.online = pu.online; }
        return row;
      };
      const list = users
        .filter((u) => u.id !== me.id)
        .filter((u) => !q || u.username.includes(q) || u.displayName.toLowerCase().includes(q))
        .map(slimUser);
      return send(res, 200, { users: list });
    }

    if (p === '/api/rooms' && req.method === 'GET') {
      const hiddenByMe = (r) => !!(r && r.prefs && r.prefs[me.id] && r.prefs[me.id].hidden);
      const list = rooms
        .filter((r) => (r.kind === 'dm' ? isMember(r, me) : true))
        .filter((r) => !hiddenByMe(r))
        .map((r) => roomPayload(r, me));
      list.sort((a, b) => (b.lastMessage ? b.lastMessage.id : 0) - (a.lastMessage ? a.lastMessage.id : 0));
      return send(res, 200, { rooms: list });
    }

    if (p === '/api/rooms' && req.method === 'POST') {
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const name = String(body.name || '').trim().slice(0, 100000);
      if (name.length < 2) return fail(res, 400, 'name_invalid');
      const room = {
        id: newId(), kind: 'room', name,
        description: String(body.description || '').trim().slice(0, 200000),
        emoji: String(body.emoji || '📚').slice(0, 8),
        members: [me.id], admins: [me.id], code: newCode(), onlyAdmins: false,
        createdBy: me.id, createdAt: new Date().toISOString()
      };
      if (body.cover) {
        const coverMeta = fileMeta[body.cover];
        if (!coverMeta) return fail(res, 400, 'file_not_found');
        if (!fileOwnedBy(body.cover, me)) return fail(res, 403, 'file_not_owned');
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
      // 4.156: رسائل الغرفة الخاصة (dm) للمشاركين بس — نفس حماية باقي مسارات الغرفة
      if (!canAccessRoom(room, me)) return fail(res, 403, 'not_member');
      if (req.method === 'GET') {
        const after = parseInt(url.searchParams.get('after') || '0', 10) || 0;
        const limit = Math.min(parseInt(url.searchParams.get('limit') || '60', 10) || 60, 200);
        const rawList = messagesOf(room.id, after, limit);
        let maxGot = 0;
        for (const m of rawList) { if (m.uid !== me.id && m.id > maxGot) maxGot = m.id; }
        if (maxGot && markReceipt(room.id, me.id, 'delivered', maxGot)) saveReceipts();
        const list = rawList.map((m) => {
          const p = messagePayload(m, me);
          p.seenCount = seenCountFor(room, m.id, m.uid);
          const rc = receiptStamp(room, m, me);
          p.deliveredAt = rc.deliveredAt;
          p.readAt = rc.readAt;
          p.deliveredCount = rc.deliveredCount;
          p.readCount = rc.readCount;
          return p;
        });
        const idx = roomIndex[room.id] || [];
        return send(res, 200, { messages: list, lastId: idx.length ? idx[idx.length - 1].id : 0 });
      }
      if (req.method === 'POST') {
        const body = await readJsonBody(req);
        if (!body) return fail(res, 400, 'bad_json');
        const type = ['text', 'image', 'file', 'audio', 'video', 'post', 'contact', 'location'].includes(body.type) ? body.type : 'text';
        const text = String(body.text || '').slice(0, 4000);
        let file = null;
        if (body.fileId) {
          const meta = fileMeta[body.fileId];
          if (!meta) return fail(res, 400, 'file_not_found');
          if (!fileOwnedBy(body.fileId, me)) return fail(res, 403, 'file_not_owned');
          file = {
            id: body.fileId, name: meta.name, mime: meta.mime, size: meta.size,
            durationMs: meta.durationMs || 0, wave: waveToText(meta.wave), width: meta.width || 0, height: meta.height || 0
          };
        }
        if (room.kind === 'dm') {
          const peer = (room.members || []).find((x) => x !== me.id);
          if (peer && blockBetweenIds(me.id, peer)) return fail(res, 403, 'blocked');
        }
        if ((room.bans || []).includes(me.id)) return fail(res, 403, 'banned');
        if (room.onlyAdmins && !isRoomAdmin(room, me)) return fail(res, 403, 'admins_only');
        if (!isMember(room, me) && room.kind !== 'dm') {
          room.members = room.members || [];
          if (!room.members.includes(me.id)) { room.members.push(me.id); }
          if (room.prefs && room.prefs[me.id] && room.prefs[me.id].hidden) { room.prefs[me.id].hidden = false; }
          saveRooms();
        }
        let files = [];
        if (Array.isArray(body.fileIds)) {
          for (const fid of body.fileIds.slice(0, 10)) {
            const fm = fileMeta[fid];
            if (fm && !fileOwnedBy(fid, me)) return fail(res, 403, 'file_not_owned');
            if (fm) files.push({ id: fid, name: fm.name, mime: fm.mime, size: fm.size, durationMs: fm.durationMs || 0, wave: waveToText(fm.wave), url: fileUrl(fid) });
          }
        }
        if (!file && files.length === 1) file = files[0];
        let postRef = null;
        if (type === 'post') {
          const sp = posts.find((x) => x.id === String(body.postId || ''));
          if (!sp) return fail(res, 400, 'post_not_found');
          postRef = sp.id;
        }
        // 4.133: رسالة GIF — بترجع روابط جيبي بس، مفيش رفع ملف
        let gif = null;
        const gifRaw = body.gif && typeof body.gif === 'object' ? body.gif : null;
        const gifUrlIn = body.gifUrl !== undefined ? body.gifUrl : (gifRaw ? gifRaw.url : undefined);
        if (gifUrlIn !== undefined && gifUrlIn !== null && String(gifUrlIn) !== '') {
          const safeGif = gifSafeUrl(gifUrlIn);
          if (!safeGif) return fail(res, 400, 'gif_url_invalid');
          gif = {
            url: safeGif,
            id: String(body.gifId !== undefined ? body.gifId : (gifRaw && gifRaw.id) || '').slice(0, 64),
            w: Math.max(0, Math.min(Number(body.w !== undefined ? body.w : (gifRaw && gifRaw.w)) || 0, 4000)),
            h: Math.max(0, Math.min(Number(body.h !== undefined ? body.h : (gifRaw && gifRaw.h)) || 0, 4000))
          };
        }
        if (type === 'text' && !text.trim() && !gif) return fail(res, 400, 'empty_message');
        let contact = null;
        if (type === 'contact') {
          const c = body.contact || {};
          const phone = String(c.phone || '').replace(/[^0-9+]/g, '').slice(0, 32);
          const cname = String(c.name || '').slice(0, 120);
          if (!phone) return fail(res, 400, 'contact_required');
          contact = { name: cname, phone };
        }
        let loc = null;
        if (type === 'location') {
          const l = body.location || {};
          const lat = Number(l.lat !== undefined ? l.lat : l.latitude), lon = Number(l.lon !== undefined ? l.lon : (l.lng !== undefined ? l.lng : l.longitude));
          if (!isFinite(lat) || !isFinite(lon) || Math.abs(lat) > 90 || Math.abs(lon) > 180) return fail(res, 400, 'location_required');
          loc = { lat, lon, label: String(l.label || l.name || l.address || '').slice(0, 120) };
        }
        if (type !== 'text' && type !== 'post' && type !== 'contact' && type !== 'location' && !file && !files.length) return fail(res, 400, 'file_required');
        const idx = roomIndex[room.id] || [];
        const id = idx.length ? idx[idx.length - 1].id + 1 : 1;
        // 3.39: موجة الرسالة الصوتية (أرقام 0..100) بتتخزن مع الرسالة وترجع معاها زي ما هي.
        let wave = null;
        if (Array.isArray(body.wave) && body.wave.length >= 4) {
          wave = body.wave.slice(0, 64).map((v) => Math.max(0, Math.min(100, Math.round(Number(v) || 0))));
        }
        if (!wave) {
          const wsrc = waveToArray(file && file.wave) || waveToArray(files.length === 1 ? files[0].wave : null);
          if (wsrc && wsrc.length >= 4) wave = wsrc.slice(0, 64);
        }
        const msg = { id, room: room.id, uid: me.id, type, text, file, replyTo: body.replyTo || null, wave: wave, createdAt: new Date().toISOString() };
        if (files.length) msg.files = files;
        if (postRef) msg.postId = postRef;
        if (contact) msg.contact = contact;
        if (loc) msg.location = loc;
        if (gif) msg.gif = gif;
        if (body.forwarded) msg.forwarded = true;
        appendMessage(room.id, msg);
        notifyPush(room, msg);
        if (postRef) {
          const sharedPost = posts.find((x) => x.id === postRef);
          if (sharedPost) notifyPostShare(sharedPost, me, room.name || (room.kind === 'dm' ? 'محادثة' : ''));
        }
        const _mp = messagePayload(msg, me);
        const _rc = receiptStamp(room, msg, me);
        _mp.deliveredAt = _rc.deliveredAt; _mp.readAt = _rc.readAt;
        return send(res, 200, { message: _mp });
      }
    }

    const mMemberOne = /^\/api\/rooms\/([^/]+)\/members\/([^/]+)$/.exec(p);
    if (mMemberOne && req.method === 'DELETE') {
      const room = roomById(mMemberOne[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (!canAccessRoom(room, me)) return fail(res, 403, 'not_member');
      if (!isRoomAdmin(room, me)) return fail(res, 403, 'not_admin');
      const target = userById(mMemberOne[2]);
      if (!target) return fail(res, 404, 'user_not_found');
      if (room.createdBy === target.id) return fail(res, 400, 'cannot_remove_owner');
      if (!Array.isArray(room.members)) room.members = [];
      if (room.members.indexOf(target.id) < 0) return send(res, 200, { ok: true, removed: false, members: room.members.slice() });
      room.members = room.members.filter((x) => x !== target.id);
      saveRooms();
      const sysMsg = appendSystemMessage(room, me, (me.displayName || me.username || '') + ' أزال ' + (target.displayName || target.username || ''));
      return send(res, 200, { ok: true, removed: true, members: room.members.slice(), systemMessage: messagePayload(sysMsg, me) });
    }

    const mReact = /^\/api\/rooms\/([^/]+)\/messages\/(\d+)\/react$/.exec(p);
    if (mReact && req.method === 'POST') {
      const room = roomById(mReact[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (!canAccessRoom(room, me)) return fail(res, 403, 'not_member');
      const mid = parseInt(mReact[2], 10);
      const list = messagesOf(room.id, 0, 100000);
      const msg = list.find((m) => m.id === mid);
      if (!msg) return fail(res, 404, 'message_not_found');
      if (msg.deleted) return fail(res, 400, 'deleted');
      const body = await readJsonBody(req);
      if (!body) return fail(res, 400, 'bad_json');
      const emoji = String(body.emoji == null ? '' : body.emoji).replace(/[\u0000-\u001f\u007f]/g, '').trim().slice(0, 32);
      if (!msg.reactions || typeof msg.reactions !== 'object' || Array.isArray(msg.reactions)) msg.reactions = {};
      if (!emoji) delete msg.reactions[me.id];
      else msg.reactions[me.id] = emoji;
      if (!Object.keys(msg.reactions).length) delete msg.reactions;
      rewriteMessages(room.id, list);
      const reacts = reactionsOf(msg, me);
      // 4.127: mine بيتحسب لكل مستلم على حدة، مش للي عمل التفاعل
      for (const ruid of roomMemberIds(room)) {
        emitToUid(ruid, { t: 'message_react', roomId: room.id, messageId: mid, reactions: reactionsOf(msg, { id: ruid }) });
      }
      return send(res, 200, { ok: true, messageId: mid, reactions: reacts });
    }

    const mPinOne = /^\/api\/rooms\/([^/]+)\/messages\/(\d+)\/(pin|unpin)$/.exec(p);
    if (mPinOne && req.method === 'POST') {
      const room = roomById(mPinOne[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (!canAccessRoom(room, me)) return fail(res, 403, 'not_member');
      const mid = parseInt(mPinOne[2], 10);
      const exists = (roomIndex[room.id] || []).some((m) => m.id === mid);
      if (!exists) return fail(res, 404, 'message_not_found');
      if (!Array.isArray(room.pins)) room.pins = [];
      if (!room.pinAt || typeof room.pinAt !== 'object') room.pinAt = {};
      if (mPinOne[3] === 'pin') {
        if (room.pins.indexOf(mid) < 0) {
          if (room.pins.length >= 3) return fail(res, 400, 'pinned_limit');
          room.pins.push(mid);
          room.pinAt[String(mid)] = new Date().toISOString();
        }
      } else {
        room.pins = room.pins.filter((x) => x !== mid);
        delete room.pinAt[String(mid)];
      }
      saveRooms();
      const pinned = roomPinnedOf(room);
      emitRoomEvent(room, { t: 'message_pin', roomId: room.id, pinned: pinned });
      return send(res, 200, { ok: true, pinned: pinned });
    }

    const mStar = /^\/api\/rooms\/([^/]+)\/messages\/(\d+)\/star$/.exec(p);
    if (mStar && req.method === 'POST') {
      const room = roomById(mStar[1]);
      if (!room) return fail(res, 404, 'room_not_found');
      if (!canAccessRoom(room, me)) return fail(res, 403, 'not_member');
      const mid = parseInt(mStar[2], 10);
      const exists = (roomIndex[room.id] || []).some((m) => m.id === mid);
      if (!exists) return fail(res, 404, 'message_not_found');
      const body = await readJsonBody(req);
      const on = !(body && body.on === false);
      me.starred = (Array.isArray(me.starred) ? me.starred : []).filter((x) => !(x.room === room.id && x.id === mid));
      if (on) me.starred.push({ room: room.id, id: mid, at: new Date().toISOString() });
      if (me.starred.length > 500) me.starred = me.starred.slice(-500);
      saveUsers();
      return send(res, 200, { starred: on });
    }

    const mCanCall = /^\/api\/can-call\/([^/]+)$/.exec(p);
    if (mCanCall && req.method === 'GET') {
      const target = userById(mCanCall[1]);
      if (!target) return fail(res, 404, 'user_not_found');
      return send(res, 200, { ok: true, canCall: privAllows(target, me, 'callMe') });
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
        msg.files = null;
        msg.wave = null;
        msg.deletedAt = new Date().toISOString();
        rewriteMessages(room.id, all);
        return send(res, 200, { ok: true, id: mid });
      }
      return fail(res, 405, 'method_not_allowed');
    }

    if (p === '/api/starred' && req.method === 'GET') {
      const out = [];
      const list = (Array.isArray(me.starred) ? me.starred : []).slice(-200).reverse();
      for (const st of list) {
        const m = (roomIndex[st.room] || []).find((x) => x.id === st.id);
        if (m && !m.deleted) {
          const p2 = messagePayload(m, me);
          p2.roomId = st.room;
          p2.starredAt = st.at;
          out.push(p2);
        }
      }
      return send(res, 200, { messages: out });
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
      let rcChanged = markReceipt(room.id, me.id, 'read', lastId);
      if (markReceipt(room.id, me.id, 'delivered', lastId)) rcChanged = true;
      if (rcChanged) saveReceipts();
      return send(res, 200, { ok: true });
    }

    const mDm = /^\/api\/dm\/([^/]+)$/.exec(p);
    if (mDm && req.method === 'POST') {
      const other = userById(mDm[1]);
      if (!other) return fail(res, 404, 'user_not_found');
      if (other.id === me.id) return fail(res, 400, 'self_dm');
      if (blockBetweenIds(me.id, other.id)) return fail(res, 403, 'blocked');
      const hadDm = rooms.some((r) => r.kind === 'dm' && (r.members || []).includes(me.id) && (r.members || []).includes(other.id));
      if (!hadDm && !privAllows(other, me, 'addMe')) return fail(res, 403, 'not_allowed');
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
      const declared = parseInt(req.headers['content-length'] || '0', 10) || 0;
      if (declared > MAX_UPLOAD) {
        return send(res, 413, mediaErrBody('file_too_large', { maxUploadMb: MAX_UPLOAD_MB, maxUploadBytes: MAX_UPLOAD, sizeBytes: declared }));
      }
      // 4.125: سقف التخزين لكل مستخدم — بيتحسب من الملفات المسجّلة باسمه
      const usedBytes = userStorageBytes(me.id);
      if (USER_STORAGE_BYTES > 0 && usedBytes + Math.max(declared, 0) > USER_STORAGE_BYTES) {
        return send(res, 403, mediaErrBody('storage_quota', { usedMb: mbRound(usedBytes), limitMb: USER_STORAGE_MB }));
      }
      // 4.134: سقف التخزين الكلي للمشروع — بنرفض قبل ما نرفع أي بايت
      const appUsedPre = appStorageBytes();
      // 4.135: لو المخزن الأساسي اتملى و B2 متظبط، بنكمل على B2 بدل ما نرفض
      const appFull = (appUsedPre + Math.max(declared, 0) > APP_STORAGE_BYTES);
      if (appFull && !B2_ON) {
        return send(res, 507, mediaErrBody('storage_full', {
          usedMb: mbRound(appUsedPre), limitMb: APP_STORAGE_MB, usedBytes: appUsedPre,
          limitBytes: APP_STORAGE_BYTES, freeMb: mbRound(Math.max(0, APP_STORAGE_BYTES - appUsedPre))
        }));
      }
      const buf = await readBody(req, MAX_UPLOAD);
      if (!buf.length) return fail(res, 400, 'empty_file');
      const sniffed = sniffUploadMime(buf);
      if (!sniffed) return fail(res, 415, 'unsupported_file_type');
      if (/^(text\/html|image\/svg|application\/javascript|text\/javascript)/i.test(mime)) return fail(res, 415, 'unsupported_file_type');
      let safeMimeCheck = mime;
      if (!/^(image|audio|video|application)\//.test(mime)) safeMimeCheck = sniffed;
      else if (mime.split('/')[0] !== sniffed.split('/')[0]) {
        if (mime.indexOf('audio/') === 0 && sniffed === 'video/mp4') safeMimeCheck = 'audio/mp4';
        else if (mime.indexOf('audio/') === 0 && sniffed === 'video/webm') safeMimeCheck = 'audio/webm';
        else safeMimeCheck = sniffed;
      }
      if (buf.length > MAX_UPLOAD) {
        return send(res, 413, mediaErrBody('file_too_large', { maxUploadMb: MAX_UPLOAD_MB, maxUploadBytes: MAX_UPLOAD, sizeBytes: buf.length }));
      }
      if (USER_STORAGE_BYTES > 0 && usedBytes + buf.length > USER_STORAGE_BYTES) {
        return send(res, 403, mediaErrBody('storage_quota', { usedMb: mbRound(usedBytes), limitMb: USER_STORAGE_MB }));
      }
      if ((appUsedPre + buf.length > APP_STORAGE_BYTES) && !B2_ON) {
        return send(res, 507, mediaErrBody('storage_full', {
          usedMb: mbRound(appUsedPre), limitMb: APP_STORAGE_MB, usedBytes: appUsedPre,
          limitBytes: APP_STORAGE_BYTES, freeMb: mbRound(Math.max(0, APP_STORAGE_BYTES - appUsedPre))
        }));
      }
      const id = newId();
      const safeMime = safeMimeCheck;
      const ext = (path.extname(name) || '').slice(0, 10);
      let stored = id + ext;
      let backend = 'supabase';
      let fallbackReason = '';
      const b2Key = 'media/' + id + ext;
      if (SB_ON && !appFull) {
        const key = 'files/' + id + ext;
        const up = await fetch(SB_URL + '/storage/v1/object/' + SB_BUCKET + '/' + key, {
          method: 'POST',
          headers: sbHeaders({ 'Content-Type': safeMime, 'x-upsert': 'true' }),
          body: buf
        });
        if (!up.ok) {
          const upText = await up.text();
          console.error('فشل رفع الملف:', up.status, upText);
          const tooBig = (up.status === 413 || /too large|exceeded the maximum allowed size/i.test(upText));
          // 4.134: لو Supabase نفسها رفضت بسبب المساحة، ده مش خطأ سيرفر — قوله بصراحة
          const quotaHit = (up.status === 402 || up.status === 507 || /quota|storage.*(full|exceed)|exceeded.*(storage|quota)|insufficient/i.test(upText));
          if (tooBig) {
            return send(res, 413, mediaErrBody('file_too_large', { maxUploadMb: MAX_UPLOAD_MB, maxUploadBytes: MAX_UPLOAD, sizeBytes: buf.length }));
          }
          if (quotaHit && B2_ON) { backend = 'b2'; fallbackReason = 'primary_full'; }
          else if (quotaHit) {
            return send(res, 507, mediaErrBody('storage_full', {
              usedMb: mbRound(appUsedPre), limitMb: APP_STORAGE_MB, usedBytes: appUsedPre,
              limitBytes: APP_STORAGE_BYTES, freeMb: mbRound(Math.max(0, APP_STORAGE_BYTES - appUsedPre))
            }));
          } else {
            return fail(res, 500, 'upload_failed');
          }
        } else {
          stored = key;
        }
      } else if (SB_ON && appFull) {
        backend = 'b2'; fallbackReason = 'primary_full';
      } else {
        fs.writeFileSync(path.join(UPLOADS, id + ext), buf);
      }
      if (backend === 'b2') {
        try {
          const upB2 = await b2SignedFetch('PUT', b2Key, buf, safeMime || 'application/octet-stream');
          if (!upB2.ok) throw new Error('b2 put ' + upB2.status);
          stored = b2Key;
          b2State.backed++;
        } catch (e) {
          b2State.failed++;
          b2State.lastError = String((e && e.message) || e);
          if (fallbackReason === 'primary_full') {
            return send(res, 507, mediaErrBody('storage_full', {
              usedMb: mbRound(appUsedPre), limitMb: APP_STORAGE_MB, usedBytes: appUsedPre,
              limitBytes: APP_STORAGE_BYTES, freeMb: mbRound(Math.max(0, APP_STORAGE_BYTES - appUsedPre))
            }));
          }
          backend = 'supabase';
        }
      }
      // 3.40: الموجة الحقيقية بتيجي في هيدر X-Wave (أرقام 0..100 مفصولة بفاصلة) وبتتخزن مع الملف.
      const wave = parseWaveHeader(req.headers['x-wave']);
      const dims = imageSize(buf) || { width: 0, height: 0 };
      let finalDur = durationMs;
      if (!finalDur && String(safeMime).indexOf('video/') === 0) finalDur = mp4DurationMs(buf);
      fileMeta[id] = { id, name, mime: safeMime, size: buf.length, durationMs: finalDur, wave: wave, stored, uploadedBy: me.id, createdAt: new Date().toISOString(), width: dims.width || 0, height: dims.height || 0, backend: backend };
      if (backend === 'b2') fileMeta[id].b2 = { key: b2Key, at: new Date().toISOString(), size: buf.length };
      saveFiles();
      // 4.135: نسخة احتياطية على B2 في الخلفية — مش بتأخر الرد ومش بتوقّفه
      if (backend === 'supabase') b2Enqueue(id);
      return send(res, 200, { fileId: id, name, mime: safeMime, size: buf.length, durationMs: finalDur, wave: wave, width: dims.width || 0, height: dims.height || 0, url: fileUrl(id), backend: backend, storageFallback: fallbackReason || null });
    }

    const mFile = /^\/files\/([^/]+)$/.exec(p);
    if (mFile && req.method === 'GET') return serveFile(req, res, mFile[1]);

    return fail(res, 404, 'not_found');
  } catch (err) {
    if (String(err && err.message) === 'too_large') {
      return send(res, 413, { error: 'file_too_large', maxUploadMb: MAX_UPLOAD_MB, maxUploadBytes: MAX_UPLOAD });
    }
    console.error('خطأ في الطلب:', err && err.message);
    return fail(res, 500, 'server_error');
  }
});

// ===== 4.88: signaling للمكالمات (WebSocket على نفس السيرفر) =====
const callSockets = new Map();   // uid -> Set(ws)
const liveCalls = new Map();     // callId -> { from, to, state, at, startedAt }

function callSocketsOf(uid) { return callSockets.get(String(uid)) || new Set(); }

// 4.126: قناة أحداث الغرف (/ws/events) — تفاعلات، تثبيت، وحضور لاحقًا
const eventSockets = new Map();
function emitToUid(uid, payload) {
  const key = String(uid);
  const push = function (set) {
    if (!set) return;
    for (const ws of set) { try { if (ws.readyState === 1) ws.send(JSON.stringify(payload)); } catch (e) { } }
  };
  push(eventSockets.get(key));
  push(typeof callSockets !== 'undefined' ? callSockets.get(key) : null);
}
function roomMemberIds(room) {
  const ids = new Set((room.members || []).map(String));
  if (room.creator) ids.add(String(room.creator));
  if (room.createdBy) ids.add(String(room.createdBy));
  return Array.from(ids);
}
function emitRoomEvent(room, payload) {
  const ids = roomMemberIds(room);
  for (const uid of ids) emitToUid(uid, payload);
}
function attachEventSignaling(server) {
  if (!WebSocketServer) return;
  const wss = new WebSocketServer({ noServer: true });
  server.on('upgrade', (req, socket, head) => {
    let url = null;
    try { url = new URL(String(req.url || ''), 'http://localhost'); } catch (e) { return; }
    if (!url || url.pathname !== '/ws/events') return;
    const me = authUser(req, url);
    if (!me) { try { socket.write('HTTP/1.1 401 Unauthorized\r\n\r\n'); socket.destroy(); } catch (e) { } return; }
    wss.handleUpgrade(req, socket, head, (ws) => { ws.eventUid = String(me.id); wss.emit('connection', ws, req); });
  });
  wss.on('connection', (ws) => {
    const uid = ws.eventUid;
    if (!eventSockets.has(uid)) eventSockets.set(uid, new Set());
    eventSockets.get(uid).add(ws);
    ws.isAlive = true;
    ws.on('pong', () => { ws.isAlive = true; });
    try { ws.send(JSON.stringify({ t: 'ready', uid: uid })); } catch (e) { }
    try { const eu = userById(uid); if (eu) { eu.lastSeenAt = new Date().toISOString(); saveUsers(); } } catch (e) { }
    try { emitPresence(uid); } catch (e) { }
    ws.on('close', () => {
      const set = eventSockets.get(uid);
      if (set) { set.delete(ws); if (!set.size) eventSockets.delete(uid); }
      if (!isOnline(uid)) {
        try { const eu = userById(uid); if (eu) { eu.lastSeenAt = new Date().toISOString(); saveUsers(); } } catch (e) { }
        try { emitPresence(uid); } catch (e) { }
      }
    });
    ws.on('error', () => { });
  });
  const ping = setInterval(() => {
    for (const set of eventSockets.values()) {
      for (const ws of set) { if (ws.isAlive === false) { try { ws.terminate(); } catch (e) { } continue; } ws.isAlive = false; try { ws.ping(); } catch (e) { } }
    }
  }, 30000);
  if (ping.unref) ping.unref();
  console.log('  قناة الأحداث شغالة على /ws/events');
}

function callSend(uid, payload) {
  let n = 0;
  for (const ws of callSocketsOf(uid)) {
    try { ws.send(JSON.stringify(payload)); n++; } catch (e) { }
  }
  return n;
}

function attachCallSignaling(server) {
  if (!WebSocketServer) return;
  const wss = new WebSocketServer({ noServer: true });
  server.on('upgrade', (req, socket, head) => {
    let url = null;
    try { url = new URL(String(req.url || ''), 'http://localhost'); } catch (e) { url = null; }
    if (!url || (url.pathname !== '/ws/call' && url.pathname !== '/ws/events')) { try { socket.destroy(); } catch (e) { } return; }
    if (url.pathname === '/ws/events') return;
    const me = authUser(req, url);
    if (!me) { try { socket.write('HTTP/1.1 401 Unauthorized\r\n\r\n'); socket.destroy(); } catch (e) { } return; }
    wss.handleUpgrade(req, socket, head, (ws) => { ws.callUid = String(me.id); wss.emit('connection', ws, req); });
  });
  wss.on('connection', (ws) => {
    const uid = ws.callUid;
    if (!callSockets.has(uid)) callSockets.set(uid, new Set());
    callSockets.get(uid).add(ws);
    ws.isAlive = true;
    ws.on('pong', () => { ws.isAlive = true; });
    try { ws.send(JSON.stringify({ t: 'ready', uid: uid })); } catch (e) { }
    ws.on('message', (raw) => {
      let m = null;
      try { m = JSON.parse(String(raw)); } catch (e) { return; }
      if (!m || typeof m !== 'object') return;
      const t = String(m.t || '');
      if (t === 'ping') { try { ws.send(JSON.stringify({ t: 'pong', at: Date.now() })); } catch (e) { } return; }
      const callId = String(m.callId || '').slice(0, 80);
      if (!callId) return;
      const to = String(m.to || '');
      if (t === 'invite') {
        const target = userById(to);
        if (!to || !target) { try { ws.send(JSON.stringify({ t: 'error', callId: callId, error: 'peer_not_found' })); } catch (e) { } return; }
        const callerMe = userById(uid) || {};
        if (String(to) === String(uid)) { try { ws.send(JSON.stringify({ t: 'error', callId: callId, error: 'peer_invalid' })); } catch (e) { } return; }
        if (!privAllows(target, callerMe, 'callMe')) { try { ws.send(JSON.stringify({ t: 'error', callId: callId, error: 'not_allowed' })); } catch (e) { } return; }
        const me = userById(uid) || {};
        if (callSocketsOf(to).size) {
          const busy = false;
          for (const [id, c] of liveCalls) {
            if (c.state === 'active' && (String(c.from) === to || String(c.to) === to)) { liveCalls.delete(id); callSend(uid, { t: 'busy', callId: callId }); return; }
          }
          if (!busy) { }
        }
        const wantVideo = (m.video === true) || (m.audioOnly === false) || (String(m.kind || '') === 'video');
        liveCalls.set(callId, { from: uid, to: to, state: 'ringing', at: Date.now(), video: wantVideo });
        const delivered = callSend(to, { t: 'invite', callId: callId, from: uid, fromName: String(me.displayName || me.username || ''), audioOnly: !wantVideo, video: wantVideo });
        if (!delivered) {
          pushInteraction(to, 'call', { title: 'مكالمة واردة', body: String(me.displayName || me.username || 'TOPY One') + ' بيتصل بيك', userId: uid });
        }
        try { ws.send(JSON.stringify({ t: 'invited', callId: callId, delivered: delivered > 0 })); } catch (e) { }
        return;
      }
      const call = liveCalls.get(callId);
      if (!call) { try { ws.send(JSON.stringify({ t: 'error', callId: callId, error: 'no_call' })); } catch (e) { } return; }
      if (uid !== call.from && uid !== call.to) return;
      if (t === 'accept') {
        call.state = 'active'; call.startedAt = Date.now();
        callSend(call.from, { t: 'accept', callId: callId });
        return;
      }
      if (t === 'reject') {
        liveCalls.delete(callId);
        callSend(call.from, { t: 'reject', callId: callId, reason: String(m.reason || '') });
        return;
      }
      if (t === 'busy') {
        liveCalls.delete(callId);
        callSend(call.from, { t: 'busy', callId: callId });
        return;
      }
      if (t === 'hangup') {
        const dur = call.startedAt ? Math.round((Date.now() - call.startedAt) / 1000) : 0;
        liveCalls.delete(callId);
        const other = uid === call.from ? call.to : call.from;
        callSend(other, { t: 'hangup', callId: callId, durationSec: dur });
        return;
      }
      if (t === 'sdp' || t === 'ice') {
        const other = uid === call.from ? call.to : call.from;
        callSend(other, { t: t, callId: callId, payload: m.payload || null });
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

async function boot() {
  if (SB_ON) {
    try {
      await sbLoadAll();
    } catch (e) {
      console.error('مش قادر أقرأ من Supabase:', e && e.message);
    }
    // 4.123: لو التشفير شغال وفيه صف مش مقروء، السيرفر بيقف بدل ما يكتب فوق البيانات
    if (KVC_ON && kvcFailRows) {
      console.error('وقفت: ' + kvcFailRows + ' صف مش قادر أفك تشفيره. المفتاح KV_CRYPT_KEY غالبًا اتغير أو غلط. مش هكتب أي حاجة فوق البيانات.');
      process.exit(1);
    }
    if (!cache.size) console.error('تحذير: مفيش أي بيانات مقروءة من Supabase — راجع جدول kv والمفاتيح');
    if (KVC_ON && kvcSettingsPlain) {
      try { await saveSettings(Object.assign({}, DEFAULT_SETTINGS, cache.get('settings') || {})); kvcSettingsPlain = false; console.log('  الإعدادات اتشفرت'); }
      catch (e) { console.error('فشل تشفير الإعدادات:', e && e.message); }
    }
    if (KVC_ON && kvcBackfill.pendingKeys && kvcBackfill.pendingKeys.length) {
      const keys = kvcBackfill.pendingKeys;
      kvcBackfill.pendingKeys = null;
      setTimeout(function () { kvcBackfillRows(keys); }, 1500);
    } else if (KVC_ON) {
      kvcBackfill.state = 'done';
    }
  }
  loadState();
  try { cleanupTempAccountsOnce(); } catch (e) { console.error('temp cleanup error:', e && e.message); }
  try { cleanupTestData(); } catch (e) { console.error('cleanup error:', e && e.message); }
  attachCallSignaling(server);
  try { attachEventSignaling(server); } catch (e) { console.error('events socket error:', e && e.message); }
  server.listen(PORT, '0.0.0.0', () => {
    console.log('');
    console.log('  سيرفر TOPY One شغال');
    console.log('  العنوان على الجهاز ده:  http://localhost:' + PORT);
    for (const a of lanAddresses()) console.log('  العنوان من التليفون:     http://' + a + ':' + PORT);
    console.log('  التخزين: ' + (SB_ON ? 'Supabase (دائم)' : 'ملفات محلية (مؤقت)'));
    if (B2_ON) console.log('  النسخة الاحتياطية: B2 bucket=' + B2_BUCKET + ' region=' + B2_REGION);
    else console.log('  النسخة الاحتياطية: B2 مقفول');
    console.log('  للإيقاف: Ctrl + C');
    if (B2_ON) setTimeout(function () { b2ResolveEndpoint().then(function () { return b2SelfTest(); }).catch(function () {}); }, 1500);
    console.log('');
  });
}
boot();
