const express = require('express');
const http = require('http');
const { Server } = require('socket.io');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const app = express();
const server = http.createServer(app);
const io = new Server(server, { cors: { origin: '*' } });

app.use(express.json({ limit: '6mb' }));

const PORT = process.env.PORT || 3000;
const DB_FILE = path.join(__dirname, 'data.json');
const UPLOADS_DIR = path.join(__dirname, 'uploads');

if (!fs.existsSync(UPLOADS_DIR)) {
  fs.mkdirSync(UPLOADS_DIR, { recursive: true });
}
app.use('/uploads', express.static(UPLOADS_DIR));

const ADMIN_USER = process.env.ADMIN_USER || 'admin';
const ADMIN_PASS = process.env.ADMIN_PASS || 'umpire123';
const adminTokens = new Set();
const settlingMatches = new Set();

const ENTRY_TIERS = [10, 20, 25, 50, 100, 200, 300, 500, 1000, 5000];
const HOME_BONUS_PER_GOTI = 56;
const MAX_TURNS_25 = 25;
const FIVE_MIN_MS = 5 * 60 * 1000;
const MATCHMAKING_TIMEOUT_MS = 60 * 1000;
const STALE_MATCH_MS = 30 * 60 * 1000;
const TURN_TIMEOUT_MS = 15 * 1000;
const MAX_SKIPS = 3;
const TIMED_MODES = ['25_turn', '5_minute'];
const VALID_MODES = ['classic_4goti', '25_turn', '5_minute', 'sportsbaazi_6min', '3_dice', 'mania_22'];

const defaultData = {
  settings: {
    minDeposit: 20,
    maxDeposit: 100000,
    minWithdraw: 100,
    maxWithdraw: 5000,
    winnerPercent: 95,
    commissionPercent: 5,
    referralPercent: 2,
    upiId: 'umpireludo@upi',
    qrImage: '',
    telegramUrl: 'https://t.me/umpireludo_help'
  },
  users: [],
  deposits: [],
  withdrawals: [],
  matches: [],
  passwordRequests: []
};

function readDB() {
  if (!fs.existsSync(DB_FILE)) {
    fs.writeFileSync(DB_FILE, JSON.stringify(defaultData, null, 2));
  }
  const parsed = JSON.parse(fs.readFileSync(DB_FILE, 'utf8'));
  return {
    ...defaultData,
    ...parsed,
    settings: { ...defaultData.settings, ...(parsed.settings || {}) }
  };
}

function writeDB(data) {
  fs.writeFileSync(DB_FILE, JSON.stringify(data, null, 2));
}

const safeUser = ({ password, ...rest }) => rest;

function saveBase64Image(input, prefix) {
  if (!input || typeof input !== 'string') return '';
  if (!input.startsWith('data:image/')) return input.trim();

  const match = input.match(/^data:image\/(png|jpeg|jpg|webp|gif);base64,(.+)$/);
  if (!match) return '';

  const ext = match[1] === 'jpeg' ? 'jpg' : match[1];
  const fileName = `${prefix}-${Date.now()}-${crypto.randomBytes(4).toString('hex')}.${ext}`;
  const filePath = path.join(UPLOADS_DIR, fileName);

  fs.writeFileSync(filePath, Buffer.from(match[2], 'base64'));
  return `/uploads/${fileName}`;
}

function calculateScore(stepsMoved = 0, gotisHome = 0) {
  const steps = Math.max(0, Number(stepsMoved) || 0);
  const homes = Math.max(0, Math.min(4, Number(gotisHome) || 0));
  return steps * 1 + homes * HOME_BONUS_PER_GOTI;
}

function withNow(match) {
  return { ...match, serverNow: Date.now() };
}

function emitMatchUpdate(match) {
  io.to(`match:${match.id}`).emit('match:update', withNow(match));
  io.emit('matches:mode', { mode: match.mode, match });
}

function isTimed(match) {
  return TIMED_MODES.includes(match.mode) || match.mode === 'sportsbaazi_6min';
}

function resetTurnTimer(match, userId) {
  match.turnDeadlines = match.turnDeadlines || {};
  match.turnDeadlines[userId] = Date.now() + TURN_TIMEOUT_MS;
}

function initTimers(match) {
  match.skips = { [match.creatorId]: 0, [match.joinerId]: 0 };
  match.turnDeadlines = {};
  if (isTimed(match)) {
    const startAt = Date.now() + 3000;
    match.turnDeadlines[match.creatorId] = startAt + TURN_TIMEOUT_MS;
    match.turnDeadlines[match.joinerId] = startAt + TURN_TIMEOUT_MS;
  }
}

function applySkip(match, userId) {
  match.skips = match.skips || {};
  match.scores = match.scores || {};
  match.skips[userId] = (match.skips[userId] || 0) + 1;
  const prev = match.scores[userId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  if (match.mode === '25_turn' || match.mode === 'mania_22') {
    const maxT = match.mode === 'mania_22' ? 22 : MAX_TURNS_25;
    prev.turnsPlayed = Math.min(maxT, (prev.turnsPlayed || 0) + 1);
  }
  match.scores[userId] = prev;
  resetTurnTimer(match, userId);
}

function settleIfTurnsDone(db, match) {
  if (match.status !== 'active') return null;
  if (match.mode === '25_turn' || match.mode === 'mania_22') {
    const maxT = match.mode === 'mania_22' ? 22 : MAX_TURNS_25;
    const c = match.scores?.[match.creatorId]?.turnsPlayed || 0;
    const j = match.scores?.[match.joinerId]?.turnsPlayed || 0;
    if (c >= maxT && j >= maxT) return settleMatchAutomatic(db, match);
  }
  return null;
}

function forfeitMatch(db, match, leaverId, reason) {
  if (!match || match.status !== 'active' || settlingMatches.has(match.id)) return null;
  settlingMatches.add(match.id);
  try {
    const winnerId = leaverId === match.creatorId ? match.joinerId : match.creatorId;
    const winner = db.users.find(u => u.id === winnerId);
    if (!winner) return null;
    const pool = match.entryFee * 2;
    const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
    winner.winningBalance = (winner.winningBalance || 0) + prize;
    winner.balance = (winner.depositBalance || 0) + (winner.winningBalance || 0) + (winner.referralEarnings || 0);
    match.status = 'completed';
    match.winnerId = winnerId;
    match.loserId = leaverId;
    match.winnerPrize = prize;
    match.leftBy = leaverId;
    match.leaveReason = reason;
    match.settledAt = new Date().toISOString();
    return { outcome: 'forfeit', winnerId, prize };
  } finally {
    settlingMatches.delete(match.id);
  }
}

function processTurnTimeouts(db, match) {
  if (match.status !== 'active' || !isTimed(match) || !match.turnDeadlines) return false;
  const now = Date.now();
  let changed = false;
  for (const uid of [match.creatorId, match.joinerId]) {
    const sc = match.scores?.[uid] || { turnsPlayed: 0 };
    if (match.mode === '25_turn' && sc.turnsPlayed >= MAX_TURNS_25) continue;
    const deadline = match.turnDeadlines[uid];
    if (!deadline || now < deadline) continue;
    const used = match.skips?.[uid] || 0;
    if (used >= MAX_SKIPS) {
      forfeitMatch(db, match, uid, 'skips');
      return true;
    }
    applySkip(match, uid);
    changed = true;
  }
  if (changed) settleIfTurnsDone(db, match);
  return changed;
}

function settleMatchAutomatic(db, match) {
  if (!match || match.status !== 'active' || settlingMatches.has(match.id)) return null;
  settlingMatches.add(match.id);
  try {
    const creator = db.users.find(u => u.id === match.creatorId);
    const joiner = db.users.find(u => u.id === match.joinerId);
    if (!creator || !joiner) return null;

    const scores = match.scores || {};
    const cScore = scores[match.creatorId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
    const jScore = scores[match.joinerId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };

    let winnerId = null;
    if (match.mode === 'classic_4goti') {
      if (cScore.gotisHome >= 4 && jScore.gotisHome < 4) winnerId = match.creatorId;
      else if (jScore.gotisHome >= 4 && cScore.gotisHome < 4) winnerId = match.joinerId;
      else if (cScore.totalScore > jScore.totalScore) winnerId = match.creatorId;
      else if (jScore.totalScore > cScore.totalScore) winnerId = match.joinerId;
    } else {
      if (cScore.totalScore > jScore.totalScore) winnerId = match.creatorId;
      else if (jScore.totalScore > cScore.totalScore) winnerId = match.joinerId;
    }

    if (!winnerId) {
      creator.depositBalance = (creator.depositBalance || 0) + match.entryFee;
      joiner.depositBalance = (joiner.depositBalance || 0) + match.entryFee;
      creator.balance = creator.depositBalance + (creator.winningBalance || 0) + (creator.referralEarnings || 0);
      joiner.balance = joiner.depositBalance + (joiner.winningBalance || 0) + (joiner.referralEarnings || 0);
      match.status = 'refunded_draw';
      match.winnerId = null;
      match.loserId = null;
      match.settledAt = new Date().toISOString();
      return { outcome: 'draw', refunded: match.entryFee };
    }

    const pool = match.entryFee * 2;
    const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
    const winner = winnerId === creator.id ? creator : joiner;
    const loser = winnerId === creator.id ? joiner : creator;
    winner.winningBalance = (winner.winningBalance || 0) + prize;
    winner.balance = (winner.depositBalance || 0) + winner.winningBalance + (winner.referralEarnings || 0);
    match.status = 'completed';
    match.winnerId = winner.id;
    match.loserId = loser.id;
    match.winnerPrize = prize;
    match.settledAt = new Date().toISOString();
    return { outcome: 'win', winnerId, prize };
  } finally {
    settlingMatches.delete(match.id);
  }
}

function expireOpenMatches(db) {
  const expired = [];
  const now = Date.now();
  for (const match of db.matches) {
    if (match.status === 'open' && match.createdAt) {
      if (now - new Date(match.createdAt).getTime() >= MATCHMAKING_TIMEOUT_MS) {
        const creator = db.users.find(u => u.id === match.creatorId);
        if (creator) {
          creator.depositBalance = (creator.depositBalance || 0) + match.entryFee;
          creator.balance = creator.depositBalance + (creator.winningBalance || 0) + (creator.referralEarnings || 0);
        }
        match.status = 'expired_refunded';
        match.settledAt = new Date().toISOString();
        expired.push(match);
      }
    }
  }
  return expired;
}

function requireAdmin(req, res, next) {
  const token = req.headers['x-admin-token'];
  if (!token || !adminTokens.has(token)) {
    return res.status(401).json({ error: 'Admin login required' });
  }
  next();
}

function deductForEntry(user, fee) {
  const dep = Number(user.depositBalance || 0);
  const win = Number(user.winningBalance || 0);
  if (dep + win < fee) return false;
  let rem = fee;
  const fromDep = Math.min(dep, rem);
  user.depositBalance = dep - fromDep;
  rem -= fromDep;
  if (rem > 0) {
    user.winningBalance = win - rem;
  }
  user.balance = (user.depositBalance || 0) + (user.winningBalance || 0) + (user.referralEarnings || 0);
  return true;
}

// ---------- SOCKET.IO ----------
io.on('connection', (socket) => {
  socket.on('match:join_room', (matchId) => {
    if (!matchId) return;
    socket.join(`match:${matchId}`);
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (match) socket.emit('match:update', withNow(match));
  });

  socket.on('match:skip', (payload = {}, cb) => {
    const { matchId, userId } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') return cb && cb({ error: 'Match active nahi hai' });
    if (![match.creatorId, match.joinerId].includes(userId)) return cb && cb({ error: 'Aap is match ke player nahi hain' });
    if ((match.skips?.[userId] || 0) >= MAX_SKIPS) return cb && cb({ error: 'Aapke 3 skip khatam ho gaye' });
    applySkip(match, userId);
    const settlement = settleIfTurnsDone(db, match);
    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, match: withNow(match), settlement });
  });

  socket.on('match:score', (payload = {}, cb) => {
    const { matchId, userId, stepsMoved, gotisHome, turnsPlayed, finishClassic } = payload;
    const db = readDB();
    const match = db.matches.find(m => m.id === matchId);
    if (!match || match.status !== 'active') return cb && cb({ error: 'Match active nahi hai' });
    if (![match.creatorId, match.joinerId].includes(userId)) return cb && cb({ error: 'Aap is match ke player nahi hain' });

    match.scores = match.scores || {};
    const prev = match.scores[userId] || { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
    const nextSteps = stepsMoved !== undefined ? Math.max(0, Number(stepsMoved) || 0) : prev.stepsMoved;
    const nextHomes = gotisHome !== undefined ? Math.max(0, Math.min(4, Number(gotisHome) || 0)) : prev.gotisHome;
    const nextTurns = turnsPlayed !== undefined ? Math.max(0, Number(turnsPlayed) || 0) : prev.turnsPlayed;

    match.scores[userId] = {
      stepsMoved: nextSteps,
      gotisHome: nextHomes,
      turnsPlayed: nextTurns,
      totalScore: calculateScore(nextSteps, nextHomes)
    };

    const progressed = nextSteps > prev.stepsMoved || nextHomes > prev.gotisHome || nextTurns > prev.turnsPlayed;
    if (progressed && isTimed(match)) resetTurnTimer(match, userId);

    const cTurns = match.scores[match.creatorId]?.turnsPlayed || 0;
    const jTurns = match.scores[match.joinerId]?.turnsPlayed || 0;
    const elapsed = match.startedAt ? Date.now() - new Date(match.startedAt).getTime() : 0;

    let settlement = null;
    const shouldSettle =
      (match.mode === '25_turn' && cTurns >= MAX_TURNS_25 && jTurns >= MAX_TURNS_25) ||
      (match.mode === 'mania_22' && cTurns >= 22 && jTurns >= 22) ||
      (match.mode === '5_minute' && elapsed >= FIVE_MIN_MS) ||
      (match.mode === 'sportsbaazi_6min' && elapsed >= 6 * 60 * 1000) ||
      (match.mode === 'classic_4goti' && (finishClassic || nextHomes >= 4));

    if (shouldSettle) settlement = settleMatchAutomatic(db, match);
    writeDB(db);
    emitMatchUpdate(match);
    cb && cb({ success: true, match: withNow(match), settlement });
  });
});

// ---------- USER APIs ----------
app.get('/api/settings', (req, res) => res.json(readDB().settings));

app.post('/api/register', (req, res) => {
  const { name, phone, password, referralCode } = req.body;
  if (!name || !phone || !password) return res.status(400).json({ error: 'Name, mobile aur password zaroori hai' });
  const db = readDB();
  const cleanPhone = String(phone).trim();
  if (db.users.some(u => u.phone === cleanPhone)) return res.status(400).json({ error: 'Ye mobile number pehle se registered hai' });
  const refCode = (referralCode || '').trim().toUpperCase();
  const validRef = refCode && db.users.some(u => u.referralCode === refCode) ? refCode : null;

  const user = {
    id: 'U' + Date.now(),
    name: String(name).trim(),
    phone: cleanPhone,
    password: String(password),
    avatar: '',
    depositBalance: 0,
    winningBalance: 0,
    referralEarnings: 0,
    balance: 0,
    referralCode: 'UL' + Math.floor(1000 + Math.random() * 9000),
    referredBy: validRef,
    blocked: false
  };
  db.users.push(user);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/login', (req, res) => {
  const { phone, password } = req.body;
  const db = readDB();
  const user = db.users.find(u => u.phone === String(phone || '').trim() && u.password === String(password || ''));
  if (!user) return res.status(401).json({ error: 'Galat mobile number ya password' });
  if (user.blocked) return res.status(403).json({ error: 'Account admin ne block kiya hai' });
  user.depositBalance = Number(user.depositBalance || 0);
  user.winningBalance = Number(user.winningBalance || 0);
  user.referralEarnings = Number(user.referralEarnings || 0);
  user.balance = user.depositBalance + user.winningBalance + user.referralEarnings;
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/forgot-password', (req, res) => {
  const { phone, note } = req.body;
  const cleanPhone = String(phone || '').trim();
  if (!cleanPhone) return res.status(400).json({ error: 'Mobile number dalein' });
  const db = readDB();
  const reqItem = { id: 'P' + Date.now(), phone: cleanPhone, note: String(note || '').trim(), status: 'pending', createdAt: new Date().toISOString() };
  db.passwordRequests.unshift(reqItem);
  writeDB(db);
  res.json({ success: true, request: reqItem, telegramUrl: db.settings.telegramUrl });
});

app.get('/api/user/:id', (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  user.depositBalance = Number(user.depositBalance || 0);
  user.winningBalance = Number(user.winningBalance || 0);
  user.referralEarnings = Number(user.referralEarnings || 0);
  user.balance = user.depositBalance + user.winningBalance + user.referralEarnings;
  const referralsCount = db.users.filter(u => u.referredBy === user.referralCode).length;
  res.json({ ...safeUser(user), referralsCount });
});

app.post('/api/user/:id/profile', (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  if (typeof req.body.name === 'string' && req.body.name.trim()) user.name = req.body.name.trim();
  if (typeof req.body.avatar === 'string' && req.body.avatar) user.avatar = saveBase64Image(req.body.avatar, `avatar-${user.id}`);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.get('/api/user/:id/history', (req, res) => {
  const db = readDB();
  const uid = req.params.id;
  res.json({
    deposits: db.deposits.filter(d => d.userId === uid),
    withdrawals: db.withdrawals.filter(w => w.userId === uid),
    games: db.matches.filter(m => m.creatorId === uid || m.joinerId === uid)
  });
});

app.post('/api/wallet/convert', (req, res) => {
  const { userId, amount } = req.body;
  const db = readDB();
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const amt = Number(amount);
  if (!Number.isFinite(amt) || amt <= 0) return res.status(400).json({ error: 'Sahi amount dalein' });
  if ((user.winningBalance || 0) < amt) return res.status(400).json({ error: 'Winning cash kam hai' });
  user.winningBalance -= amt;
  user.depositBalance = (user.depositBalance || 0) + amt;
  user.balance = user.depositBalance + user.winningBalance + (user.referralEarnings || 0);
  writeDB(db);
  res.json({ success: true, user: safeUser(user) });
});

app.post('/api/wallet/redeem-referral', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const refAmt = Number(user.referralEarnings || 0);
  if (refAmt <= 0) return res.status(400).json({ error: 'Redeem karne ke liye referral balance nahi hai' });
  user.referralEarnings = 0;
  user.depositBalance = (user.depositBalance || 0) + refAmt;
  user.balance = user.depositBalance + (user.winningBalance || 0);
  writeDB(db);
  res.json({ success: true, redeemed: refAmt, user: safeUser(user) });
});

app.post('/api/deposits', (req, res) => {
  const { userId, amount, utr, orderId } = req.body;
  const db = readDB();
  const numAmount = Number(amount);
  const cleanUtr = String(utr || '').trim().toUpperCase();
  if (!Number.isFinite(numAmount) || numAmount < 20 || numAmount > 100000) {
    return res.status(400).json({ error: 'Deposit ₹20 se ₹1,00,000 ke beech hona chahiye' });
  }
  if (!cleanUtr || cleanUtr.length < 6) return res.status(400).json({ error: 'Sahi UTR dalein' });
  if (db.deposits.some(d => d.utr === cleanUtr)) return res.status(400).json({ error: 'Ye UTR pehle hi use ho chuka hai' });
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });

  const dep = {
    id: 'D' + Date.now(),
    orderId: orderId || ('TXN' + crypto.randomBytes(4).toString('hex').toUpperCase()),
    userId, name: user.name, phone: user.phone, amount: numAmount, utr: cleanUtr,
    status: 'pending', createdAt: new Date().toISOString()
  };
  db.deposits.unshift(dep);
  writeDB(db);
  res.json({ success: true, deposit: dep });
});

app.post('/api/withdrawals', (req, res) => {
  const { userId, amount, upiId } = req.body;
  const db = readDB();
  const numAmount = Number(amount);
  const cleanUpi = String(upiId || '').trim();
  const user = db.users.find(u => u.id === userId);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  if (user.blocked) return res.status(403).json({ error: 'Account inactive' });
  if (!Number.isFinite(numAmount) || numAmount < db.settings.minWithdraw || numAmount > db.settings.maxWithdraw) {
    return res.status(400).json({ error: `Withdrawal ₹${db.settings.minWithdraw} se ₹${db.settings.maxWithdraw} ke beech hona chahiye` });
  }
  if (!cleanUpi || !cleanUpi.includes('@')) return res.status(400).json({ error: 'Sahi UPI ID dalein' });
  if ((user.winningBalance || 0) < numAmount) return res.status(400).json({ error: 'Winning Cash mein paryapt balance nahi hai' });

  user.winningBalance -= numAmount;
  user.balance = (user.depositBalance || 0) + user.winningBalance + (user.referralEarnings || 0);
  const wd = {
    id: 'W' + Date.now(), userId, name: user.name, phone: user.phone,
    amount: numAmount, upiId: cleanUpi, status: 'pending', createdAt: new Date().toISOString()
  };
  db.withdrawals.unshift(wd);
  writeDB(db);
  res.json({ success: true, withdrawal: wd, balance: user.balance });
});

app.get('/api/matches', (req, res) => {
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }
  const mode = req.query.mode;
  const list = mode ? db.matches.filter(m => m.mode === mode) : db.matches;
  res.json(list);
});

app.get('/api/matches/:id', (req, res) => {
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) { writeDB(db); expired.forEach(emitMatchUpdate); }
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match) return res.status(404).json({ error: 'Match nahi mila' });
  res.json({ match: withNow(match) });
});

app.post('/api/matches', (req, res) => {
  const { userId, mode, entryFee, roomCode } = req.body;
  if (!VALID_MODES.includes(mode)) return res.status(400).json({ error: 'Invalid game mode' });
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) expired.forEach(emitMatchUpdate);

  const fee = Number(entryFee);
  if (!ENTRY_TIERS.includes(fee)) return res.status(400).json({ error: 'Invalid entry tier' });
  const user = db.users.find(u => u.id === userId);
  if (!user || user.blocked) return res.status(403).json({ error: 'Account inactive' });
  if (!deductForEntry(user, fee)) return res.status(400).json({ error: 'Balance kam hai' });

  const pool = fee * 2;
  const winnerPrize = Math.floor((pool * db.settings.winnerPercent) / 100);
  const match = {
    id: 'M' + Date.now(), mode, entryFee: fee, pool, winnerPrize,
    roomCode: String(roomCode || '').trim(),
    creatorId: userId, creatorName: user.name, creatorAvatar: user.avatar || '',
    joinerId: null, joinerName: null, joinerAvatar: '',
    status: 'open', winnerId: null, loserId: null, startedAt: null,
    scores: { [userId]: { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 } },
    createdAt: new Date().toISOString()
  };
  db.matches.unshift(match);
  writeDB(db);
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

app.post('/api/matches/:id/join', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const expired = expireOpenMatches(db);
  if (expired.length) expired.forEach(emitMatchUpdate);

  const match = db.matches.find(m => m.id === req.params.id);
  const user = db.users.find(u => u.id === userId);
  if (!match || match.status !== 'open' || match.creatorId === userId) return res.status(400).json({ error: 'Match join nahi ho sakta' });
  if (!user || user.blocked || !deductForEntry(user, match.entryFee)) return res.status(400).json({ error: 'Balance kam hai' });

  match.joinerId = userId;
  match.joinerName = user.name;
  match.joinerAvatar = user.avatar || '';
  match.status = 'active';
  match.startedAt = new Date().toISOString();
  match.scores = match.scores || {};
  match.scores[userId] = { stepsMoved: 0, gotisHome: 0, turnsPlayed: 0, totalScore: 0 };
  initTimers(match);
  writeDB(db);

  io.to(`match:${match.id}`).emit('match:countdown', { matchId: match.id, seconds: 3 });
  emitMatchUpdate(match);
  res.json({ success: true, match: withNow(match), balance: user.balance });
});

app.post('/api/matches/:id/leave', (req, res) => {
  const { userId } = req.body;
  const db = readDB();
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match) return res.status(404).json({ error: 'Match nahi mila' });
  if (![match.creatorId, match.joinerId].includes(userId)) return res.status(403).json({ error: 'Aap is match ke player nahi hain' });

  if (match.status === 'open') {
    const creator = db.users.find(u => u.id === match.creatorId);
    if (creator) {
      creator.depositBalance = (creator.depositBalance || 0) + match.entryFee;
      creator.balance = creator.depositBalance + (creator.winningBalance || 0) + (creator.referralEarnings || 0);
    }
    match.status = 'cancelled_refunded';
    match.settledAt = new Date().toISOString();
    writeDB(db);
    emitMatchUpdate(match);
    return res.json({ success: true, match: withNow(match), balance: creator ? creator.balance : 0 });
  }

  if (match.status === 'active') {
    const result = forfeitMatch(db, match, userId, 'manual');
    if (!result) return res.status(400).json({ error: 'Match leave nahi ho paya' });
    writeDB(db);
    emitMatchUpdate(match);
    return res.json({ success: true, match: withNow(match), result });
  }

  res.status(400).json({ error: 'Match pehle hi khatam ho chuka hai' });
});

// ---------- ADMIN APIs ----------
app.post('/api/admin/login', (req, res) => {
  if (req.body.username === ADMIN_USER && req.body.password === ADMIN_PASS) {
    const token = crypto.randomBytes(16).toString('hex');
    adminTokens.add(token);
    return res.json({ success: true, token });
  }
  res.status(401).json({ error: 'Galat admin credentials' });
});

app.get('/api/admin/data', requireAdmin, (req, res) => res.json(readDB()));

app.post('/api/admin/users/:id/wallet', requireAdmin, (req, res) => {
  const db = readDB();
  const user = db.users.find(u => u.id === req.params.id);
  if (!user) return res.status(404).json({ error: 'User nahi mila' });
  const delta = Number(req.body.delta || 0);
  if (!Number.isFinite(delta)) return res.status(400).json({ error: 'Invalid amount' });
  user.depositBalance = Math.max(0, (user.depositBalance || 0) + delta);
  user.balance = user.depositBalance + (user.winningBalance || 0) + (user.referralEarnings || 0);
  if (typeof req.body.blocked === 'boolean') user.blocked = req.body.blocked;
  writeDB(db);
  res.json({ success: true, balance: user.balance });
});

app.post('/api/admin/password-requests/:id/resolve', requireAdmin, (req, res) => {
  const db = readDB();
  const item = db.passwordRequests.find(p => p.id === req.params.id);
  if (!item) return res.status(404).json({ error: 'Request nahi mili' });
  const user = db.users.find(u => u.phone === item.phone);
  if (user && req.body.newPassword) user.password = String(req.body.newPassword).trim();
  item.status = 'resolved';
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/deposits/:id', requireAdmin, (req, res) => {
  const db = readDB();
  const dep = db.deposits.find(d => d.id === req.params.id);
  if (!dep || dep.status !== 'pending') return res.status(400).json({ error: 'Invalid deposit' });
  dep.status = req.body.action === 'approve' ? 'approved' : 'rejected';
  if (dep.status === 'approved') {
    const user = db.users.find(u => u.id === dep.userId);
    if (user) {
      user.depositBalance = (user.depositBalance || 0) + dep.amount;
      user.balance = user.depositBalance + (user.winningBalance || 0) + (user.referralEarnings || 0);
      if (user.referredBy) {
        const ref = db.users.find(u => u.referralCode === user.referredBy);
        if (ref) {
          const bonus = Math.floor((dep.amount * db.settings.referralPercent) / 100);
          ref.referralEarnings = (ref.referralEarnings || 0) + bonus;
          ref.balance = (ref.depositBalance || 0) + (ref.winningBalance || 0) + ref.referralEarnings;
        }
      }
    }
  }
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/withdrawals/:id', requireAdmin, (req, res) => {
  const db = readDB();
  const wd = db.withdrawals.find(w => w.id === req.params.id);
  if (!wd || wd.status !== 'pending') return res.status(400).json({ error: 'Invalid withdrawal' });
  wd.status = req.body.action === 'approve' ? 'approved' : 'rejected';
  if (wd.status === 'rejected') {
    const user = db.users.find(u => u.id === wd.userId);
    if (user) {
      user.winningBalance = (user.winningBalance || 0) + wd.amount;
      user.balance = (user.depositBalance || 0) + user.winningBalance + (user.referralEarnings || 0);
    }
  }
  writeDB(db);
  res.json({ success: true });
});

app.post('/api/admin/matches/:id/resolve', requireAdmin, (req, res) => {
  const db = readDB();
  const match = db.matches.find(m => m.id === req.params.id);
  if (!match || match.status !== 'active') return res.status(400).json({ error: 'Match active nahi hai' });
  const pool = match.entryFee * 2;
  const prize = Math.floor((pool * db.settings.winnerPercent) / 100);
  const winner = db.users.find(u => u.id === req.body.winnerId);
  if (!winner) return res.status(404).json({ error: 'Winner nahi mila' });
  winner.winningBalance = (winner.winningBalance || 0) + prize;
  winner.balance = (winner.depositBalance || 0) + winner.winningBalance + (winner.referralEarnings || 0);
  match.winnerId = winner.id;
  match.loserId = match.creatorId === winner.id ? match.joinerId : match.creatorId;
  match.winnerPrize = prize;
  match.status = 'completed';
  writeDB(db);
  emitMatchUpdate(match);
  res.json({ success: true, prize });
});

app.post('/api/admin/settings', requireAdmin, (req, res) => {
  const db = readDB();
  const winPct = Number(req.body.winnerPercent ?? db.settings.winnerPercent);
  let savedQr = db.settings.qrImage;
  if (typeof req.body.qrImage === 'string' && req.body.qrImage.trim()) {
    savedQr = saveBase64Image(req.body.qrImage, 'admin-qr');
  }
  db.settings = {
    ...db.settings, ...req.body, qrImage: savedQr,
    minDeposit: 20, maxDeposit: 100000, minWithdraw: 100, maxWithdraw: 5000,
    winnerPercent: winPct, commissionPercent: 100 - winPct, referralPercent: 2
  };
  writeDB(db);
  res.json({ success: true, settings: db.settings });
});

setInterval(() => {
  const db = readDB();
  let changed = false;
  const expired = expireOpenMatches(db);
  if (expired.length) { changed = true; expired.forEach(emitMatchUpdate); }
  for (const match of db.matches) {
    if (match.status !== 'active' || !match.startedAt) continue;
    const elapsed = Date.now() - new Date(match.startedAt).getTime();
    const limit = match.mode === '5_minute' ? FIVE_MIN_MS : (match.mode === 'sportsbaazi_6min' ? 6 * 60 * 1000 : STALE_MATCH_MS);
    if (elapsed >= limit) {
      if (settleMatchAutomatic(db, match)) { changed = true; emitMatchUpdate(match); }
      continue;
    }
    if (processTurnTimeouts(db, match)) { changed = true; emitMatchUpdate(match); }
  }
  if (changed) writeDB(db);
}, 1000);

// ---------- USER APP (LIGHT THEME + MODE ANIMATIONS + HUD) ----------
app.get('/', (req, res) => {
  res.type('html').send(`<!DOCTYPE html><html lang="hi"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Umpire Ludo</title>
<style>
:root{--bg:#f4f6fb;--card:#ffffff;--ink:#0f172a;--muted:#64748b;--line:#e2e8f0;--green:#16a34a;--navy:#0f172a;--gold:#facc15}
*{box-sizing:border-box}body{margin:0;font-family:system-ui,-apple-system,sans-serif;background:var(--bg);color:var(--ink);padding-bottom:84px}
.wrap{max-width:600px;margin:auto;padding:12px}
.topbar{position:sticky;top:0;z-index:30;display:flex;justify-content:space-between;align-items:center;background:#fff;border-bottom:1px solid var(--line);padding:10px 14px;box-shadow:0 2px 10px rgba(15,23,42,.04)}
.brand{display:flex;align-items:center;gap:8px;font-weight:900;letter-spacing:.3px}
.logo-badge{width:34px;height:34px;border-radius:10px;background:linear-gradient(135deg,#f59e0b,#ef4444);display:grid;place-items:center;color:#fff;font-size:16px;animation:floatSlow 3s ease-in-out infinite}
.cash-pill{background:var(--navy);color:#fff;border:none;border-radius:999px;padding:7px 12px;font-weight:800;cursor:pointer;display:flex;align-items:center;gap:6px}
.cash-pill .plus{background:var(--gold);color:#0f172a;border-radius:50%;width:18px;height:18px;display:inline-grid;place-items:center;font-weight:900}
.login-btn{background:var(--navy);color:#fff;border:none;border-radius:999px;padding:8px 16px;font-weight:800;cursor:pointer}
.card{background:var(--card);border:1px solid var(--line);border-radius:16px;padding:16px;margin-bottom:12px;box-shadow:0 6px 20px rgba(15,23,42,.04)}

/* Mode Cards + Unique Animations per Mode */
.mode-card{position:relative;overflow:hidden;display:flex;justify-content:space-between;align-items:center;border-radius:18px;padding:18px;margin-bottom:12px;color:#fff;cursor:pointer;transition:transform .2s ease,box-shadow .2s ease}
.mode-card:active{transform:scale(.98)}
.mode-card:hover{box-shadow:0 12px 26px rgba(15,23,42,.18)}
.mode-sportsbaazi{background:linear-gradient(125deg,#78350f,#d97706)}
.mode-3dice{background:linear-gradient(125deg,#0f766e,#0284c7)}
.mode-5min{background:linear-gradient(125deg,#1d4ed8,#0ea5e9)}
.mode-classic{background:linear-gradient(125deg,#15803d,#22c55e)}
.mode-mania{background:linear-gradient(125deg,#c2410c,#f97316)}
.mode-grid-2{display:grid;grid-template-columns:1fr 1fr;gap:10px}
.mode-grid-2 .mode-card{flex-direction:column;align-items:flex-start;gap:10px;min-height:148px}
.tag-pill{display:inline-block;background:rgba(255,255,255,.2);backdrop-filter:blur(4px);padding:4px 9px;border-radius:999px;font-size:11px;font-weight:800;margin-right:6px}
.anim-clock{font-size:40px;animation:tickPulse 1.6s ease-in-out infinite}
.anim-dice{font-size:38px;animation:diceSpin 2.8s ease-in-out infinite}
.anim-flame{font-size:34px;animation:flameFlicker .9s ease-in-out infinite alternate}
.anim-board{font-size:36px;animation:boardBounce 2s ease-in-out infinite}
.anim-mania{font-size:36px;animation:maniaWobble 1.2s ease-in-out infinite}

@keyframes floatSlow{0%,100%{transform:translateY(0)}50%{transform:translateY(-3px)}}
@keyframes tickPulse{0%,100%{transform:scale(1) rotate(0deg)}50%{transform:scale(1.1) rotate(8deg)}}
@keyframes diceSpin{0%,100%{transform:rotate(0deg) scale(1)}50%{transform:rotate(18deg) scale(1.12)}}
@keyframes flameFlicker{0%{transform:scale(1) translateY(0)}100%{transform:scale(1.14) translateY(-3px)}}
@keyframes boardBounce{0%,100%{transform:translateY(0)}50%{transform:translateY(-6px)}}
@keyframes maniaWobble{0%,100%{transform:rotate(-6deg) scale(1)}50%{transform:rotate(6deg) scale(1.12)}}

/* Match List (Image 2 style) */
.match-row{background:#fff;border:1px solid var(--line);border-radius:16px;padding:14px;margin-bottom:10px;box-shadow:0 4px 14px rgba(15,23,42,.04)}
.match-top{display:flex;justify-content:space-between;font-size:12px;color:var(--muted);font-weight:700;margin-bottom:10px}
.match-grid{display:grid;grid-template-columns:1fr auto 1fr;gap:8px;align-items:center}
.pool-box{background:#f1f5f9;border-radius:12px;padding:10px;text-align:center;font-weight:900}
.ready-pill{background:#fef3c7;color:#b45309;padding:6px 12px;border-radius:999px;font-size:12px;font-weight:800}
.entry-btn{background:var(--green);color:#fff;border:none;border-radius:12px;padding:11px 16px;font-weight:900;cursor:pointer}

/* Wallet & Withdraw (Image 3 & 4 style) */
.wallet-card{background:#fff;border:1px solid var(--line);border-radius:18px;padding:18px;margin-bottom:12px}
.bal-big{font-size:32px;font-weight:900;margin:6px 0}
.chip-grid{display:grid;grid-template-columns:repeat(4,1fr);gap:8px;margin:12px 0}
.chip{background:#f1f5f9;color:var(--ink);border:1px solid var(--line);border-radius:12px;padding:10px;font-weight:800;cursor:pointer}
.chip.active{background:#dcfce7;border-color:var(--green);color:#14532d}
input,select,button.full{width:100%;padding:12px;margin:6px 0;border-radius:12px;font-size:14px}
input,select{background:#f8fafc;color:var(--ink);border:1px solid var(--line)}
.btn{background:var(--green);color:#fff;border:none;font-weight:800;cursor:pointer}
.btn-navy{background:var(--navy);color:#fff;border:none;font-weight:800;cursor:pointer}
.btn-blue{background:#4f46e5;color:#fff;border:none;font-weight:800;cursor:pointer}
.btn-red{background:#ef4444;color:#fff;border:none;font-weight:800;cursor:pointer}

/* Ludo Board + HUD + Hearts + Yellow Dice Timer Ring */
.hud-bar{display:flex;justify-content:space-between;align-items:center;background:#fff;border:1px solid var(--line);border-radius:16px;padding:12px 14px;margin-bottom:10px}
.hearts{display:flex;gap:6px;font-size:20px}
.heart.lost{filter:grayscale(1) brightness(.25);opacity:.55;transform:scale(.9);transition:all .25s ease}
.ludo-board{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;background:#0f172a;padding:8px;border-radius:18px;margin:10px 0}
.quad{border-radius:12px;padding:10px;min-height:106px;display:flex;flex-direction:column;justify-content:space-between;color:#fff;font-weight:800}
.q-red{background:#ef4444}.q-green{background:#16a34a}.q-yellow{background:#eab308;color:#0f172a}.q-blue{background:#2563eb}
.q-center{background:#f8fafc;color:#0f172a;display:grid;place-items:center;border-radius:12px;font-size:24px}
.tokens{display:flex;gap:6px;flex-wrap:wrap}
.tok{width:22px;height:22px;border-radius:50%;background:#fff;color:#0f172a;display:grid;place-items:center;font-size:11px;font-weight:900;box-shadow:0 2px 6px rgba(0,0,0,.25)}

.dice-ring{width:92px;height:92px;padding:6px;border-radius:24px;background:conic-gradient(var(--gold) var(--p,100%),#e2e8f0 0);display:grid;place-items:center;margin:10px auto;transition:background .2s linear}
.dice-btn{width:100%;height:100%;border-radius:18px;border:none;background:#0f172a;color:#fff;font-size:34px;cursor:pointer}
.dice-btn.rolling{animation:diceSpin .45s linear infinite}

.nav{position:fixed;bottom:0;left:0;right:0;display:grid;grid-template-columns:repeat(5,1fr);background:#fff;border-top:1px solid var(--line);padding:6px 0;z-index:30}
.nav button{background:none;border:none;color:var(--muted);font-size:11px;font-weight:800;cursor:pointer;padding:6px 2px}
.nav button.active{color:var(--navy)}
.popup{position:fixed;inset:0;background:rgba(15,23,42,.65);display:none;align-items:center;justify-content:center;z-index:60;padding:16px}
.popup-card{background:#fff;color:var(--ink);border-radius:18px;padding:22px;max-width:360px;width:100%;text-align:center}
.row{border-bottom:1px solid var(--line);padding:8px 0;font-size:13px}
.avatar{width:64px;height:64px;border-radius:50%;object-fit:cover;background:#e2e8f0}
</style></head><body>

<div class="topbar">
  <div class="brand">
    <button onclick="openTab('profile')" style="background:none;border:none;font-size:20px;cursor:pointer">☰</button>
    <div class="logo-badge">🎲</div>
    <span>UMPIRE LUDO</span>
  </div>
  <div>
    <button id="topWalletBtn" class="cash-pill" style="display:none" onclick="openTab('wallet')">
      <span>CASH ₹<span id="topBal">0</span></span><span class="plus">+</span>
    </button>
    <button id="topLoginBtn" class="login-btn" onclick="openTab('auth')">LOGIN</button>
  </div>
</div>

<div class="wrap">
  <button id="backToMatch" class="btn-blue full" style="display:none" onclick="returnToMatch()">▶ Match mein wapas jao</button>

  <!-- AUTH -->
  <section id="tab-auth" style="display:none">
    <div class="card"><h3>Login</h3><input id="lPhone" placeholder="Mobile Number"><input id="lPass" type="password" placeholder="Password"><button class="btn full" onclick="login()">Login</button>
      <button class="btn-navy full" onclick="toggleAdminBox()">Admin Login</button></div>
    <div id="adminBox" class="card" style="display:none"><h3>Admin Panel Login</h3><input id="admUser" placeholder="Admin Username"><input id="admPass" type="password" placeholder="Admin Password"><button class="btn-blue full" onclick="panelAdminLogin()">Open /admin</button></div>
    <div class="card"><h3>Register</h3><input id="rName" placeholder="Full Name"><input id="rPhone" placeholder="Mobile Number"><input id="rPass" type="password" placeholder="Password"><input id="rRef" placeholder="Referral Code (Optional)"><button class="btn full" onclick="register()">Create Account</button></div>
  </section>

  <!-- HOME (Image 1 Modes + Animations) -->
  <section id="tab-home">
    <div class="mode-card mode-sportsbaazi" onclick="selectMode('sportsbaazi_6min')">
      <div><span class="tag-pill">★ 6 MIN PRO</span><span class="tag-pill">▶ PLAY</span><h3 style="margin:8px 0 4px">Sportsbaazi Ludo</h3><small>6 Minutes · Highest Score Wins</small></div>
      <div class="anim-clock">⏱️</div>
    </div>
    <div class="mode-card mode-3dice" onclick="selectMode('3_dice')">
      <div><span class="tag-pill">⚡ PICK YOUR DICE</span><span class="tag-pill">▶ PLAY</span><h3 style="margin:8px 0 4px">3 Dice 🎲</h3><small>Shared Dice · 30 Turns</small></div>
      <div class="anim-dice">🎲</div>
    </div>
    <div class="mode-card mode-5min" onclick="selectMode('5_minute')">
      <div><span class="tag-pill">★ SCORE MODE</span><span class="tag-pill">▶ PLAY</span><h3 style="margin:8px 0 4px">Timer 5 Min 🔥</h3><small>5 Min Decrease · Highest Score Wins</small></div>
      <div class="anim-flame">🔥</div>
    </div>
    <div class="mode-grid-2">
      <div class="mode-card mode-classic" onclick="selectMode('classic_4goti')">
        <span class="tag-pill">▶ PLAY</span>
        <div><h3 style="margin:0 0 4px">Classic Ludo</h3><small>2 Player · 4 Goti Home</small></div>
        <div class="anim-board">🎯</div>
      </div>
      <div class="mode-card mode-mania" onclick="selectMode('mania_22')">
        <span class="tag-pill">▶ PLAY</span>
        <div><h3 style="margin:0 0 4px">Mania ✨</h3><small>22 Turns · Chaos Mode</small></div>
        <div class="anim-mania">🤪</div>
      </div>
    </div>
    <div class="mode-card mode-classic" style="background:linear-gradient(125deg,#0f766e,#16a34a)" onclick="selectMode('25_turn')">
      <div><span class="tag-pill">★ TURN MODE</span><span class="tag-pill">▶ PLAY</span><h3 style="margin:8px 0 4px">25 Turn Mode</h3><small>Live Turns Decrease · 3 Red Hearts Skip</small></div>
      <div class="anim-clock">🔢</div>
    </div>
  </section>

  <!-- AVAILABLE MATCHES (Image 2 style) -->
  <section id="tab-matches" style="display:none">
    <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:10px">
      <button onclick="openTab('home')" style="background:#fff;border:1px solid var(--line);border-radius:10px;padding:8px 12px;font-weight:800;cursor:pointer">← Modes</button>
      <span style="background:#fee2e2;color:#dc2626;padding:6px 12px;border-radius:999px;font-weight:900;font-size:12px">● LIVE NOW</span>
    </div>
    <div class="card">
      <h3 id="modeTitle" style="margin:0 0 8px"></h3>
      <div id="tierChips" class="chip-grid" style="grid-template-columns:repeat(5,1fr)"></div>
      <input id="roomCode" placeholder="Room Code (optional)">
      <button class="btn full" onclick="createMatch()">Create Match</button>
    </div>
    <div id="modeMatches"></div>
  </section>

  <!-- MATCHING / COUNTDOWN -->
  <section id="tab-matching" style="display:none">
    <div class="card" style="text-align:center">
      <h3 id="matchStatusText">Opponent waiting...</h3>
      <p id="matchTimerText" style="color:var(--muted)"></p>
      <div style="font-size:24px;font-weight:900;color:var(--green)">Pool: ₹<span id="matchPoolText">0</span></div>
      <button class="btn-red full" style="margin-top:12px" onclick="leaveMatch()">Cancel Match</button>
    </div>
  </section>

  <section id="tab-countdown" style="display:none">
    <div class="card" style="text-align:center">
      <h3>Match Starting...</h3>
      <div id="cdNum" style="font-size:52px;font-weight:900;color:var(--green)">3</div>
    </div>
  </section>

  <!-- LUDO BOARD + MODE HUD (Image 6 style) -->
  <section id="tab-game" style="display:none">
    <div class="hud-bar">
      <div>POT: <b style="color:var(--green)">₹<span id="gPool">0</span></b></div>
      <div id="hudModeStat" style="font-weight:900">Turns Left: <span id="hudStatVal">25</span></div>
      <div id="hudHearts" class="hearts">❤️❤️❤️</div>
    </div>

    <div class="ludo-board">
      <div class="quad q-red"><span id="qSelfName">You</span><div class="tokens"><span class="tok">1</span><span class="tok">2</span><span class="tok">3</span><span class="tok">4</span></div><span id="gMyScore">0</span></div>
      <div class="q-center">🏠</div>
      <div class="quad q-green"><span id="qOppName">Opponent</span><div class="tokens"><span class="tok">1</span><span class="tok">2</span><span class="tok">3</span><span class="tok">4</span></div><span id="gOppScore">Hidden</span></div>
      <div class="quad q-blue"><small>Score</small><b id="gMyHomes">0 Home</b></div>
      <div class="q-center" style="font-size:12px;font-weight:900" id="gModeBadge">25_TURN</div>
      <div class="quad q-yellow"><small>Turns</small><b id="gMyTurns">0</b></div>
    </div>

    <div class="card" style="text-align:center">
      <div style="font-size:13px;color:var(--muted)">Skip Timer: <b id="turnTimer">15</b>s</div>
      <div class="dice-ring" id="diceRing" style="--p:100%">
        <button id="diceBtn" class="dice-btn" onclick="rollDice()">🎲</button>
      </div>
      <button id="skipBtn" class="btn-navy full" onclick="skipTurn()">Skip Turn (Heart Use)</button>
      <div style="display:grid;grid-template-columns:1fr 1fr 1fr;gap:6px;margin-top:8px">
        <input id="gSteps" type="number" placeholder="Steps">
        <input id="gHomes" type="number" min="0" max="4" placeholder="Home 0-4">
        <input id="gTurns" type="number" placeholder="Turns">
      </div>
      <button class="btn full" onclick="submitScore()">Update Score</button>
      <button class="btn-red full" onclick="leaveMatch()">Leave Match</button>
    </div>
  </section>

  <!-- WALLET (Image 3 style) -->
  <section id="tab-wallet" style="display:none">
    <div class="wallet-card">
      <small style="color:var(--muted);font-weight:800">DEPOSIT CASH</small>
      <div class="bal-big">₹<span id="wDep">0</span></div>
      <small style="color:var(--muted)">For playing games. Can't be withdrawn.</small>
      <button class="btn-blue full" style="margin-top:10px" onclick="openAddMoney()">+ ADD MONEY</button>
    </div>
    <div class="wallet-card">
      <small style="color:var(--muted);font-weight:800">WINNING CASH</small>
      <div class="bal-big">₹<span id="wWin">0</span></div>
      <small style="color:var(--muted)">Withdraw to UPI or convert to deposit cash.</small>
      <div style="display:grid;grid-template-columns:1fr 1fr;gap:8px;margin-top:10px">
        <button class="btn" onclick="openTab('withdraw')">↑ WITHDRAW</button>
        <button onclick="convertWinning()" style="background:#fff;border:1px solid var(--line);border-radius:12px;font-weight:800;cursor:pointer">⇄ CONVERT</button>
      </div>
    </div>
    <div class="wallet-card">
      <small style="color:var(--muted);font-weight:800">REFERRAL EARNING</small>
      <div class="bal-big">₹<span id="wRef">0</span></div>
      <button class="btn-navy full" style="background:#f59e0b;color:#0f172a" onclick="redeemRef()">REDEEM</button>
    </div>
    <div class="card"><h3>History</h3><div id="depHist"></div><div id="wdHist"></div></div>
  </section>

  <!-- ADD MONEY + QR (Image 4 & 5 style) -->
  <section id="tab-addmoney" style="display:none">
    <div class="card">
      <small style="color:#4f46e5;font-weight:900">ADD CASH</small>
      <h2 style="margin:4px 0">Top up your wallet</h2>
      <p style="color:var(--muted);font-size:13px">₹20 – ₹1,00,000 · 2% referral bonus on approved deposits.</p>
      <input id="depAmt" type="number" value="20" min="20" max="100000">
      <div class="chip-grid">
        <button class="chip" onclick="setDepAmt(100)">+100</button>
        <button class="chip" onclick="setDepAmt(250)">+250</button>
        <button class="chip" onclick="setDepAmt(500)">+500</button>
        <button class="chip" onclick="setDepAmt(1000)">+1000</button>
        <button class="chip" onclick="setDepAmt(2000)">+2000</button>
        <button class="chip" onclick="setDepAmt(3000)">+3000</button>
        <button class="chip" onclick="setDepAmt(5000)">+5000</button>
        <button class="chip" onclick="setDepAmt(10000)">+10000</button>
      </div>
      <button class="btn-navy full" onclick="showQrStep()">ADD CASH</button>
    </div>
    <div id="qrBox" class="card" style="display:none;text-align:center">
      <div style="background:linear-gradient(90deg,#4f46e5,#7c3aed);color:#fff;padding:12px;border-radius:12px;margin-bottom:12px">
        <div>ORDER ID: <b id="qrOrderId"></b></div>
        <div style="font-size:22px;font-weight:900">PAYABLE: ₹<span id="qrPayAmt"></span></div>
      </div>
      <p>UPI ID: <b id="upiIdText"></b></p>
      <img id="qrImg" style="max-width:210px;display:none;margin:8px auto;border-radius:12px">
      <input id="depUtr" placeholder="Enter UTR / Ref No">
      <button class="btn full" onclick="submitDeposit()">Submit Payment Proof</button>
    </div>
  </section>

  <!-- WITHDRAW -->
  <section id="tab-withdraw" style="display:none">
    <div class="card">
      <h3>Withdraw Winning Cash</h3>
      <p style="color:var(--muted);font-size:13px">Available Winning Cash: <b>₹<span id="wdAvail">0</span></b> (₹100 – ₹5,000)</p>
      <input id="wdAmt" type="number" placeholder="Amount (100 - 5000)">
      <input id="wdUpi" placeholder="Your UPI ID (e.g. name@upi)">
      <button class="btn full" onclick="submitWithdraw()">Request Withdraw</button>
    </div>
  </section>

  <!-- PROFILE -->
  <section id="tab-profile" style="display:none">
    <div class="card" style="text-align:center">
      <img id="pAvatar" class="avatar" src=""><br>
      <input id="pName" placeholder="Username">
      <button class="btn full" onclick="saveProfile()">Save Profile</button>
      <p style="color:var(--muted);font-size:13px">Referral Code: <b id="refCodeText"></b></p>
      <button class="btn-red full" onclick="logout()">Logout</button>
    </div>
  </section>
</div>

<nav class="nav">
  <button id="nav-home" class="active" onclick="openTab('home')">HOME</button>
  <button id="nav-matches" onclick="openTab('matches')">LIVE</button>
  <button id="nav-game" onclick="openTab('game')">BOARD</button>
  <button id="nav-wallet" onclick="openTab('wallet')">WALLET</button>
  <button id="nav-profile" onclick="openTab('profile')">ACCOUNT</button>
</nav>

<script src="/socket.io/socket.io.js"></script>
<script>
const socket = io();
const TIERS = [10,20,25,50,100,200,300,500,1000,5000];
const MODE_NAMES = {
  classic_4goti:'Classic Ludo', '25_turn':'25 Turn Mode', '5_minute':'5 Minute Mode',
  sportsbaazi_6min:'Sportsbaazi Ludo (6 Min)', '3_dice':'3 Dice Mode', mania_22:'Mania (22 Turns)'
};
let user = JSON.parse(localStorage.getItem('ul_user')||'null');
let settings = {}, currentMode = '25_turn', selectedTier = 10;
let activeMatchId = null, currentMatch = null, countdownDoneForMatch = null;
let timeOffset = 0, myDeadline = 0, turnTick = null, currentOrderId = '';
const api = (u,o={}) => fetch(u,{headers:{'Content-Type':'application/json'},...o}).then(async r=>{const d=await r.json();if(!r.ok)throw new Error(d.error);return d;});

function openTab(t){
  ['auth','home','matches','matching','countdown','game','wallet','addmoney','withdraw','profile'].forEach(k=>{
    const el=document.getElementById('tab-'+k); if(el) el.style.display = k===t ? 'block' : 'none';
  });
  ['home','matches','game','wallet','profile'].forEach(k=>{
    const b=document.getElementById('nav-'+k); if(b) b.classList.toggle('active', k===t);
  });
  if(t==='wallet' || t==='withdraw') refreshUser();
}
function toggleAdminBox(){ adminBox.style.display = adminBox.style.display==='none' ? 'block' : 'none'; }
async function panelAdminLogin(){
  try{
    const d=await api('/api/admin/login',{method:'POST',body:JSON.stringify({username:admUser.value,password:admPass.value})});
    localStorage.setItem('ul_adm',d.token); window.location.href='/admin';
  }catch(e){ alert(e.message); }
}
async function login(){
  try{ user=(await api('/api/login',{method:'POST',body:JSON.stringify({phone:lPhone.value,password:lPass.value})})).user; localStorage.setItem('ul_user',JSON.stringify(user)); boot(); }catch(e){ alert(e.message); }
}
async function register(){
  try{ user=(await api('/api/register',{method:'POST',body:JSON.stringify({name:rName.value,phone:rPhone.value,password:rPass.value,referralCode:rRef.value})})).user; localStorage.setItem('ul_user',JSON.stringify(user)); boot(); }catch(e){ alert(e.message); }
}
function logout(){ user=null; localStorage.removeItem('ul_user'); boot(); }

function selectMode(m){
  if(!user) return openTab('auth');
  currentMode = m;
  modeTitle.textContent = MODE_NAMES[m] || m;
  renderTiers();
  loadModeMatches();
  openTab('matches');
}
function renderTiers(){
  tierChips.innerHTML = TIERS.map(t=>'<button class="chip '+(t===selectedTier?'active':'')+'" onclick="pickTier('+t+')">₹'+t+'</button>').join('');
}
function pickTier(t){ selectedTier=t; renderTiers(); }

async function loadModeMatches(){
  const ms = await api('/api/matches?mode='+currentMode);
  const pct = settings.winnerPercent || 95;
  modeMatches.innerHTML = ms.map(m=>{
    const pool = Math.floor(m.entryFee*2*pct/100);
    return '<div class="match-row"><div class="match-top"><span>👥 2 PLAYERS · 1 WINNER</span><span>⏱️</span></div><div class="match-grid"><div class="pool-box"><small>PRIZE POOL</small><br>₹'+pool+'</div><span class="ready-pill">Ready</span>'+(m.status==='open'&&m.creatorId!==user.id?'<button class="entry-btn" onclick="joinMatch(\''+m.id+'\','+m.entryFee+')">₹'+m.entryFee+'</button>':'<div class="pool-box">'+m.status+'</div>')+'</div></div>';
  }).join('') || '<div class="card" style="text-align:center;color:var(--muted)">No live matches in this mode yet. Create one!</div>';
}

async function createMatch(){
  try{
    const d=await api('/api/matches',{method:'POST',body:JSON.stringify({userId:user.id,mode:currentMode,entryFee:selectedTier,roomCode:roomCode.value})});
    activeMatchId=d.match.id; socket.emit('match:join_room',activeMatchId);
    matchPoolText.textContent=d.match.pool; openTab('matching'); handleMatchUpdate(d.match);
  }catch(e){ alert(e.message); }
}
async function joinMatch(id,fee){
  try{
    const d=await api('/api/matches/'+id+'/join',{method:'POST',body:JSON.stringify({userId:user.id})});
    activeMatchId=id; socket.emit('match:join_room',id); handleMatchUpdate(d.match);
  }catch(e){ alert(e.message); }
}
async function leaveMatch(){
  if(!activeMatchId) return;
  try{ const d=await api('/api/matches/'+activeMatchId+'/leave',{method:'POST',body:JSON.stringify({userId:user.id})}); handleMatchUpdate(d.match); }catch(e){ alert(e.message); }
}

function handleMatchUpdate(m){
  if(!user||!m) return;
  if(m.serverNow) timeOffset = m.serverNow - Date.now();
  if(m.id !== activeMatchId) return;
  currentMatch = m;
  if(m.status==='open'){ matchPoolText.textContent=m.pool; openTab('matching'); return; }
  if(m.status==='active'){
    if(countdownDoneForMatch!==m.id){
      countdownDoneForMatch=m.id; openTab('countdown');
      let n=3; cdNum.textContent=n;
      const iv=setInterval(()=>{ n--; if(n<=0){ clearInterval(iv); renderGame(m); openTab('game'); } else cdNum.textContent=n; },1000);
    } else { renderGame(m); }
    return;
  }
  if(m.status==='completed'||m.status==='refunded_draw'||m.status==='cancelled_refunded'||m.status==='expired_refunded'){
    activeMatchId=null; currentMatch=null; clearInterval(turnTick); refreshUser();
    alert('Match ended: '+m.status+(m.winnerPrize?' | Prize ₹'+m.winnerPrize:''));
    openTab('home');
  }
}
socket.on('match:update', handleMatchUpdate);

function renderGame(m){
  const isCreator = m.creatorId === user.id;
  const sc = (m.scores && m.scores[user.id]) || { stepsMoved:0, gotisHome:0, turnsPlayed:0, totalScore:0 };
  gPool.textContent = m.pool;
  qSelfName.textContent = user.name;
  qOppName.textContent = (isCreator ? m.joinerName : m.creatorName) || 'Opponent';
  gMyScore.textContent = sc.totalScore;
  gMyHomes.textContent = sc.gotisHome + ' Home';
  gMyTurns.textContent = sc.turnsPlayed;
  gModeBadge.textContent = m.mode.toUpperCase();

  const usedSkips = (m.skips && m.skips[user.id]) || 0;
  hudHearts.innerHTML = [0,1,2].map(i=>'<span class="heart '+(i<usedSkips?'lost':'')+'">❤️</span>').join('');

  clearInterval(turnTick);
  myDeadline = (m.turnDeadlines && m.turnDeadlines[user.id]) || 0;
  const tick = ()=>{
    const now = Date.now() + timeOffset;
    if(m.mode === '5_minute' && m.startedAt){
      const leftMs = Math.max(0, 5*60*1000 - (now - new Date(m.startedAt).getTime()));
      const mm = String(Math.floor(leftMs/60000)).padStart(2,'0');
      const ss = String(Math.floor((leftMs%60000)/1000)).padStart(2,'0');
      hudModeStat.innerHTML = 'Time Left: <span>'+mm+':'+ss+'</span>';
    } else if(m.mode === 'sportsbaazi_6min' && m.startedAt){
      const leftMs = Math.max(0, 6*60*1000 - (now - new Date(m.startedAt).getTime()));
      const mm = String(Math.floor(leftMs/60000)).padStart(2,'0');
      const ss = String(Math.floor((leftMs%60000)/1000)).padStart(2,'0');
      hudModeStat.innerHTML = 'Time Left: <span>'+mm+':'+ss+'</span>';
    } else {
      const maxT = m.mode === 'mania_22' ? 22 : 25;
      hudModeStat.innerHTML = 'Turns Left: <span>'+Math.max(0, maxT - sc.turnsPlayed)+'</span>';
    }
    const leftSkip = myDeadline ? Math.max(0, (myDeadline - now)/1000) : 0;
    turnTimer.textContent = Math.ceil(leftSkip);
    const pct = Math.max(0, Math.min(100, (leftSkip / 15) * 100));
    diceRing.style.setProperty('--p', pct + '%');
  };
  tick(); turnTick = setInterval(tick, 150);
}

function rollDice(){
  diceBtn.classList.add('rolling');
  const val = Math.floor(Math.random()*6)+1;
  setTimeout(()=>{ diceBtn.classList.remove('rolling'); diceBtn.textContent = ['⚀','⚁','⚂','⚃','⚄','⚅'][val-1]; }, 450);
}
function skipTurn(){
  if(!activeMatchId) return;
  socket.emit('match:skip',{matchId:activeMatchId,userId:user.id},(r)=>{ if(r&&r.error) alert(r.error); });
}
function submitScore(){
  if(!activeMatchId) return;
  socket.emit('match:score',{
    matchId:activeMatchId, userId:user.id,
    stepsMoved: gSteps.value===''?undefined:Number(gSteps.value),
    gotisHome: gHomes.value===''?undefined:Number(gHomes.value),
    turnsPlayed: gTurns.value===''?undefined:Number(gTurns.value)
  });
}

function openAddMoney(){ qrBox.style.display='none'; openTab('addmoney'); }
function setDepAmt(v){ depAmt.value=v; }
function showQrStep(){
  const amt=Number(depAmt.value);
  if(amt<20||amt>100000) return alert('Amount ₹20 से ₹1,00,000 के बीच रखें');
  currentOrderId = 'TXN'+Math.random().toString(36).slice(2,10).toUpperCase();
  qrOrderId.textContent=currentOrderId; qrPayAmt.textContent=amt;
  upiIdText.textContent=settings.upiId||'umpireludo@upi';
  if(settings.qrImage){ qrImg.src=settings.qrImage; qrImg.style.display='block'; }
  qrBox.style.display='block';
}
async function submitDeposit(){
  try{ await api('/api/deposits',{method:'POST',body:JSON.stringify({userId:user.id,amount:depAmt.value,utr:depUtr.value,orderId:currentOrderId})}); alert('Deposit submitted'); depUtr.value=''; refreshUser(); }catch(e){ alert(e.message); }
}
async function submitWithdraw(){
  try{ await api('/api/withdrawals',{method:'POST',body:JSON.stringify({userId:user.id,amount:wdAmt.value,upiId:wdUpi.value})}); alert('Withdraw requested'); wdAmt.value=''; wdUpi.value=''; refreshUser(); }catch(e){ alert(e.message); }
}
async function convertWinning(){
  const amt=prompt('Kitna Winning Cash Deposit Cash mein convert karna hai?'); if(!amt) return;
  try{ await api('/api/wallet/convert',{method:'POST',body:JSON.stringify({userId:user.id,amount:Number(amt)})}); refreshUser(); }catch(e){ alert(e.message); }
}
async function redeemRef(){
  try{ const d=await api('/api/wallet/redeem-referral',{method:'POST',body:JSON.stringify({userId:user.id})}); alert('Redeemed ₹'+d.redeemed); refreshUser(); }catch(e){ alert(e.message); }
}
async function saveProfile(){
  try{ const d=await api('/api/user/'+user.id+'/profile',{method:'POST',body:JSON.stringify({name:pName.value})}); user={...user,...d.user}; localStorage.setItem('ul_user',JSON.stringify(user)); alert('Saved'); }catch(e){ alert(e.message); }
}

async function refreshUser(){
  if(!user) return;
  const u=await api('/api/user/'+user.id);
  user={...user,...u}; localStorage.setItem('ul_user',JSON.stringify(user));
  topBal.textContent=user.balance||0;
  wDep.textContent=user.depositBalance||0;
  wWin.textContent=user.winningBalance||0;
  wdAvail.textContent=user.winningBalance||0;
  wRef.textContent=user.referralEarnings||0;
  refCodeText.textContent=user.referralCode||'';
  pName.value=user.name||'';
  const h=await api('/api/user/'+user.id+'/history');
  depHist.innerHTML=(h.deposits||[]).map(d=>'<div class="row">+₹'+d.amount+' | '+d.status+'</div>').join('');
  wdHist.innerHTML=(h.withdrawals||[]).map(w=>'<div class="row">-₹'+w.amount+' | '+w.status+'</div>').join('');
}

async function boot(){
  settings=await api('/api/settings');
  topWalletBtn.style.display=user?'inline-flex':'none';
  topLoginBtn.style.display=user?'none':'inline-block';
  if(user){ await refreshUser(); openTab('home'); } else { openTab('auth'); }
}
boot();
</script></body></html>`);
});

// ---------- ADMIN PANEL ----------
app.get('/admin', (req, res) => {
  res.type('html').send(`<!DOCTYPE html><html lang="hi"><head><meta charset="UTF-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Admin</title>
<style>body{font-family:system-ui,sans-serif;background:#0b1120;color:#f1f5f9;max-width:980px;margin:auto;padding:16px}.card{background:#1e293b;padding:14px;border-radius:10px;margin-bottom:12px}input,button{padding:8px 10px;border-radius:6px;border:none;margin:3px}button{background:#22c55e;color:#052e16;font-weight:700;cursor:pointer}.red{background:#ef4444;color:#fff}.row{border-bottom:1px solid #334155;padding:8px 0;font-size:13px}</style></head><body>
<h2>UmpireLudo Admin Panel</h2>
<div id="loginBox" class="card"><input id="admUser" placeholder="Username"><input id="admPass" type="password" placeholder="Password"><button onclick="adminLogin()">Login</button></div>
<div id="panelBox" style="display:none">
  <button onclick="loadData()">Refresh</button><button class="red" onclick="logout()">Logout</button>
  <div class="card"><h3>QR & Settings</h3>
    UPI: <input id="sUpi"><br>Telegram: <input id="sTg" style="width:260px"><br>Winner %: <input id="sWin" type="number" style="width:70px"><br>
    QR URL: <input id="sQrUrl" style="width:280px" placeholder="https://... or upload below"><input type="file" accept="image/*" onchange="onQrFile(event)"><br>
    <img id="qrPreview" style="max-width:160px;display:none;margin-top:6px"><br><button onclick="saveSettings()">Save QR & Settings</button></div>
  <div class="card"><h3>Pending Deposits</h3><div id="depList"></div></div>
  <div class="card"><h3>Pending Withdrawals</h3><div id="wdList"></div></div>
  <div class="card"><h3>Password Reset Requests</h3><div id="pwdList"></div></div>
  <div class="card"><h3>Active Matches</h3><div id="matchList"></div></div>
  <div class="card"><h3>Users</h3><div id="userList"></div></div>
</div>
<script>
let token=localStorage.getItem('ul_adm')||'',qrData='';
const aApi=(u,o={})=>fetch(u,{headers:{'Content-Type':'application/json','x-admin-token':token},...o}).then(async r=>{const d=await r.json();if(!r.ok)throw new Error(d.error);return d;});
async function adminLogin(){try{token=(await aApi('/api/admin/login',{method:'POST',body:JSON.stringify({username:admUser.value,password:admPass.value})})).token;localStorage.setItem('ul_adm',token);show();}catch(e){alert(e.message);}}
function logout(){token='';localStorage.removeItem('ul_adm');loginBox.style.display='block';panelBox.style.display='none';}
function show(){loginBox.style.display='none';panelBox.style.display='block';loadData();}
function onQrFile(e){const f=e.target.files[0];if(!f)return;const r=new FileReader();r.onload=()=>{qrData=r.result;qrPreview.src=qrData;qrPreview.style.display='block';};r.readAsDataURL(f);}
async function loadData(){try{const db=await aApi('/api/admin/data');
  sUpi.value=db.settings.upiId||'';sTg.value=db.settings.telegramUrl||'';sWin.value=db.settings.winnerPercent||95;qrData=db.settings.qrImage||'';if(qrData){qrPreview.src=qrData;qrPreview.style.display='block';}
  depList.innerHTML=db.deposits.filter(d=>d.status==='pending').map(d=>'<div class="row">'+d.name+' ('+d.phone+') ₹'+d.amount+' UTR:'+d.utr+' <button onclick="act(\'deposits\',\''+d.id+'\',\'approve\')">Approve</button><button class="red" onclick="act(\'deposits\',\''+d.id+'\',\'reject\')">Reject</button></div>').join('')||'<small>None</small>';
  wdList.innerHTML=db.withdrawals.filter(w=>w.status==='pending').map(w=>'<div class="row">'+w.name+' ('+w.phone+') ₹'+w.amount+' UPI:'+w.upiId+' <button onclick="act(\'withdrawals\',\''+w.id+'\',\'approve\')">Approve</button><button class="red" onclick="act(\'withdrawals\',\''+w.id+'\',\'reject\')">Reject</button></div>').join('')||'<small>None</small>';
  pwdList.innerHTML=db.passwordRequests.filter(p=>p.status==='pending').map(p=>'<div class="row">'+p.phone+' ('+(p.note||'')+') <input id="np_'+p.id+'" placeholder="New password"><button onclick="resolvePwd(\''+p.id+'\')">Set & Resolve</button></div>').join('')||'<small>None</small>';
  matchList.innerHTML=db.matches.filter(m=>m.status==='active').map(m=>'<div class="row"><b>'+m.mode+'</b> ₹'+m.entryFee+' '+m.creatorName+' vs '+m.joinerName+' <button onclick="resMatch(\''+m.id+'\',\''+m.creatorId+'\')">'+m.creatorName+'</button><button onclick="resMatch(\''+m.id+'\',\''+m.joinerId+'\')">'+m.joinerName+'</button></div>').join('')||'<small>None</small>';
  userList.innerHTML=db.users.map(u=>'<div class="row"><b>'+u.name+'</b> | '+u.phone+' | Bal: ₹'+(u.balance||0)+' <button onclick="adjWallet(\''+u.id+'\',100)">+100</button><button class="red" onclick="toggleBlock(\''+u.id+'\','+(!u.blocked)+')">'+(u.blocked?'Unblock':'Block')+'</button></div>').join('')||'<small>No users</small>';
}catch(e){logout();}}
async function saveSettings(){const qr=sQrUrl.value.trim()||qrData;const d=await aApi('/api/admin/settings',{method:'POST',body:JSON.stringify({upiId:sUpi.value.trim(),telegramUrl:sTg.value.trim(),winnerPercent:Number(sWin.value),qrImage:qr})});qrData=d.settings.qrImage||'';sQrUrl.value='';alert('Saved');loadData();}
async function act(type,id,action){await aApi('/api/admin/'+type+'/'+id,{method:'POST',body:JSON.stringify({action})});loadData();}
async function resolvePwd(id){await aApi('/api/admin/password-requests/'+id+'/resolve',{method:'POST',body:JSON.stringify({newPassword:document.getElementById('np_'+id).value})});loadData();}
async function resMatch(id,winnerId){const r=await aApi('/api/admin/matches/'+id+'/resolve',{method:'POST',body:JSON.stringify({winnerId})});alert('Prize ₹'+r.prize);loadData();}
async function adjWallet(id,delta){await aApi('/api/admin/users/'+id+'/wallet',{method:'POST',body:JSON.stringify({delta})});loadData();}
async function toggleBlock(id,blocked){await aApi('/api/admin/users/'+id+'/wallet',{method:'POST',body:JSON.stringify({blocked})});loadData();}
if(token)show();
</script></body></html>`);
});

server.listen(PORT, () => console.log(`App: http://localhost:${PORT} | Admin: http://localhost:${PORT}/admin`));
