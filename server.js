const express = require("express");
const fs = require("node:fs/promises");
const path = require("node:path");
const {
  createHash,
  pbkdf2,
  randomBytes,
  randomInt,
  randomUUID,
  timingSafeEqual,
} = require("node:crypto");
const mysql = require("mysql2/promise");
const {
  del: deleteBlob,
  get: getBlob,
  getDownloadUrl,
  issueSignedToken,
  presignUrl,
} = require("@vercel/blob");
const { handleUpload } = require("@vercel/blob/client");
require("dotenv").config();

const app = express();
const PORT = Number(process.env.PORT) || 3000;
const DATA_FILE = path.join(__dirname, "data", "database.json");
const EBOOK_DIR = path.join(__dirname, "data", "ebooks");
const BACKGROUND_DIR = path.join(__dirname, "data", "backgrounds");
const MYSQL_HOST = process.env.MYSQL_HOST || "127.0.0.1";
const MYSQL_PORT = Number(process.env.MYSQL_PORT) || 3306;
const MYSQL_USER = process.env.MYSQL_USER || "root";
const MYSQL_PASSWORD = process.env.MYSQL_PASSWORD || "";
const MYSQL_DATABASE = process.env.MYSQL_DATABASE || "lanrian";
const MYSQL_SSL = process.env.MYSQL_SSL === "true";
const MYSQL_CREATE_DATABASE =
  process.env.MYSQL_CREATE_DATABASE === "true" ||
  (!process.env.VERCEL && process.env.MYSQL_CREATE_DATABASE !== "false");
const DEMO_PASSWORD_RESET =
  process.env.DEMO_PASSWORD_RESET === "true" &&
  process.env.NODE_ENV !== "production";
const COLLECTIONS = [
  "cats",
  "courses",
  "lessons",
  "qs",
  "res",
  "certs",
  "users",
  "news",
  "videos",
];
const SESSION_COOKIE = "botany_session";
const VISITOR_COOKIE = "botany_visitor";
const SESSION_TTL_MS = 7 * 24 * 60 * 60 * 1000;
const RESET_TTL_MS = 15 * 60 * 1000;
const PASSWORD_HASH_ITERATIONS = 600000;
const PASSWORD_HASH_BYTES = 32;
const PASSWORD_SALT_BYTES = 16;
const MAX_EBOOK_SIZE = 20 * 1024 * 1024;
const MAX_CHAT_MESSAGE_LENGTH = 2000;
const chatMessageRates = new Map();
const passwordResetRequests = new Map();
let pool;

app.disable("x-powered-by");
app.use((req, res, next) => {
  res.set({
    "Content-Security-Policy":
      "default-src 'self'; base-uri 'self'; form-action 'self'; object-src 'none'; frame-ancestors 'none'; connect-src 'self' https://vercel.com https://*.blob.vercel-storage.com; img-src 'self' data:; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; font-src 'self' https://fonts.gstatic.com; frame-src https://www.youtube-nocookie.com",
    "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
    "Referrer-Policy": "strict-origin-when-cross-origin",
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
  });
  next();
});
app.use(express.json({ limit: "2mb" }));

function hashPassword(password) {
  const salt = randomBytes(PASSWORD_SALT_BYTES);
  return new Promise((resolve, reject) => {
    pbkdf2(
      password,
      salt,
      PASSWORD_HASH_ITERATIONS,
      PASSWORD_HASH_BYTES,
      "sha256",
      (error, derivedKey) => {
        if (error) return reject(error);
        resolve(
          `pbkdf2-sha256$${PASSWORD_HASH_ITERATIONS}$${salt.toString("hex")}$${derivedKey.toString("hex")}`,
        );
      },
    );
  });
}

function derivePasswordHash(password, salt, iterations) {
  return new Promise((resolve, reject) => {
    pbkdf2(
      password,
      salt,
      iterations,
      PASSWORD_HASH_BYTES,
      "sha256",
      (error, key) => {
        if (error) return reject(error);
        resolve(key);
      },
    );
  });
}

async function verifyPassword(password, encodedHash) {
  if (/^[a-f0-9]{64}$/i.test(encodedHash || "")) {
    const suppliedHash = createHash("sha256").update(password).digest();
    const storedHash = Buffer.from(encodedHash, "hex");
    return {
      valid:
        storedHash.length === suppliedHash.length &&
        timingSafeEqual(suppliedHash, storedHash),
      needsUpgrade: true,
    };
  }

  const match =
    typeof encodedHash === "string" &&
    encodedHash.match(
      /^pbkdf2-sha256\$(\d{6})\$([a-f0-9]{32})\$([a-f0-9]{64})$/i,
    );
  if (!match || Number(match[1]) !== PASSWORD_HASH_ITERATIONS) {
    return { valid: false, needsUpgrade: false };
  }

  const suppliedHash = await derivePasswordHash(
    password,
    Buffer.from(match[2], "hex"),
    PASSWORD_HASH_ITERATIONS,
  );
  const storedHash = Buffer.from(match[3], "hex");
  return {
    valid:
      storedHash.length === suppliedHash.length &&
      timingSafeEqual(suppliedHash, storedHash),
    needsUpgrade: false,
  };
}

function isValidPasswordHash(value) {
  return (
    typeof value === "string" &&
    (/^[a-f0-9]{64}$/i.test(value) ||
      /^pbkdf2-sha256\$600000\$[a-f0-9]{32}\$[a-f0-9]{64}$/i.test(value))
  );
}

function ensureVideoCollection(database) {
  if (
    database &&
    typeof database === "object" &&
    !Array.isArray(database) &&
    !Object.prototype.hasOwnProperty.call(database, "videos")
  ) {
    database.videos = [];
  }
  if (
    database &&
    typeof database === "object" &&
    !Array.isArray(database) &&
    !Object.prototype.hasOwnProperty.call(database, "backgroundImage")
  ) {
    database.backgroundImage = null;
  }
  return database;
}

function isBackgroundUrl(value) {
  return (
    typeof value === "string" &&
    /^\/api\/backgrounds\/[0-9a-f-]{36}\.(?:jpg|png|webp|gif)$/i.test(value)
  );
}

function getBackgroundExtension(buffer) {
  if (
    buffer.length >= 8 &&
    buffer.subarray(0, 8).equals(Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]))
  ) {
    return "png";
  }
  if (
    buffer.length >= 3 &&
    buffer[0] === 0xff &&
    buffer[1] === 0xd8 &&
    buffer[2] === 0xff
  ) {
    return "jpg";
  }
  if (
    buffer.length >= 6 &&
    ["GIF87a", "GIF89a"].includes(buffer.subarray(0, 6).toString("ascii"))
  ) {
    return "gif";
  }
  if (
    buffer.length >= 12 &&
    buffer.subarray(0, 4).toString("ascii") === "RIFF" &&
    buffer.subarray(8, 12).toString("ascii") === "WEBP"
  ) {
    return "webp";
  }
  return "";
}

async function readDatabase() {
  const [rows] = await pool.query(
    "SELECT payload FROM app_state WHERE id = 1",
  );
  if (!rows.length) return null;
  const database = ensureVideoCollection(
    typeof rows[0].payload === "string"
      ? JSON.parse(rows[0].payload)
      : rows[0].payload,
  );
  const [users] = await pool.query(
    "SELECT id, name, email, role FROM users ORDER BY id",
  );
  database.me = 0;
  database.users = users.map((user) => ({
    id: user.id,
    name: user.name,
    email: user.email,
    role: user.role,
  }));
  return database;
}

function isValidDatabase(database) {
  return (
    database !== null &&
    typeof database === "object" &&
    !Array.isArray(database) &&
    Number.isInteger(database.me) &&
    Number.isInteger(database.pass) &&
    Number.isInteger(database.nid) &&
    COLLECTIONS.every((collection) => Array.isArray(database[collection])) &&
    database.cats.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        typeof item.n === "string" &&
        typeof item.em === "string",
    ) &&
    database.courses.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        Number.isSafeInteger(item.cat) &&
        typeof item.t === "string" &&
        typeof item.ins === "string" &&
        typeof item.em === "string" &&
        typeof item.d === "string",
    ) &&
    database.lessons.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        Number.isSafeInteger(item.cid) &&
        typeof item.t === "string" &&
        typeof item.c === "string",
    ) &&
    database.qs.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        Number.isSafeInteger(item.cid) &&
        typeof item.q === "string" &&
        Array.isArray(item.o) &&
        item.o.every((option) => typeof option === "string") &&
        Number.isInteger(item.a) &&
        typeof item.x === "string",
    ) &&
    database.res.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.u) &&
        Number.isSafeInteger(item.c) &&
        (item.t === "pre" || item.t === "post") &&
        Number.isSafeInteger(item.s) &&
        Number.isSafeInteger(item.n) &&
        typeof item.at === "string",
    ) &&
    database.certs.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.u) &&
        Number.isSafeInteger(item.c) &&
        typeof item.at === "string" &&
        typeof item.code === "string",
    ) &&
    database.users.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        typeof item.name === "string" &&
        typeof item.email === "string" &&
        (item.role === "admin" || item.role === "student") &&
        (typeof item.h !== "undefined"
          ? /^[a-f0-9]{64}$/i.test(item.h)
          : true),
    ) &&
    database.news.every(
      (item) =>
        item &&
        typeof item === "object" &&
        Number.isSafeInteger(item.id) &&
        typeof item.t === "string" &&
        typeof item.d === "string" &&
        typeof item.c === "string",
    ) &&
    database.videos.every(
      (video) =>
        video &&
        typeof video === "object" &&
        !Array.isArray(video) &&
        Number.isSafeInteger(video.id) &&
        video.id > 0 &&
        typeof video.t === "string" &&
        video.t.trim().length > 0 &&
        video.t.length <= 255 &&
        typeof video.d === "string" &&
        video.d.length <= 5000 &&
        isYouTubeUrl(video.url),
    ) &&
    database.prog !== null &&
    typeof database.prog === "object" &&
    !Array.isArray(database.prog)
  );
}

function isYouTubeUrl(value) {
  if (typeof value !== "string") return false;
  try {
    const url = new URL(value);
    if (url.protocol !== "https:") return false;
    const host = url.hostname.toLowerCase();
    let id = "";
    if (host === "youtu.be") {
      id = url.pathname.split("/")[1] || "";
    } else if (
      host === "youtube.com" ||
      host === "www.youtube.com" ||
      host === "m.youtube.com"
    ) {
      id =
        url.pathname === "/watch"
          ? url.searchParams.get("v") || ""
          : url.pathname.match(/^\/(?:embed|shorts)\/([^/]+)\/?$/)?.[1] || "";
    }
    return /^[A-Za-z0-9_-]{11}$/.test(id);
  } catch {
    return false;
  }
}

async function writeDatabase(database) {
  const connection = await pool.getConnection();
  const { users, ...state } = database;
  try {
    await connection.beginTransaction();
    const [storedUsers] = await connection.query(
      "SELECT id, password_hash FROM users FOR UPDATE",
    );
    const passwordHashes = new Map(
      storedUsers.map((user) => [user.id, user.password_hash]),
    );
    const usersToWrite = users.map((user) => ({
      ...user,
      h: user.h || passwordHashes.get(user.id),
    }));
    if (usersToWrite.some((user) => !isValidPasswordHash(user.h))) {
      throw new Error("Cannot save a user without a valid password hash");
    }
    state.me = 0;
    await connection.execute(
      `INSERT INTO app_state (id, payload) VALUES (1, ?)
       ON DUPLICATE KEY UPDATE payload = VALUES(payload)`,
      [JSON.stringify(state)],
    );
    await connection.query("DELETE FROM users");
    for (const user of usersToWrite) {
      await connection.execute(
        `INSERT INTO users (id, name, email, password_hash, role)
         VALUES (?, ?, ?, ?, ?)`,
        [user.id, user.name, user.email, user.h, user.role],
      );
    }
    await connection.query(
      "DELETE FROM user_sessions WHERE user_id NOT IN (SELECT id FROM users)",
    );
    await connection.commit();
  } catch (error) {
    await connection.rollback();
    throw error;
  } finally {
    connection.release();
  }
}

function getSessionToken(req) {
  return getCookie(req, SESSION_COOKIE);
}

function getCookie(req, name) {
  const cookies = (req.headers.cookie || "").split(";");
  const entry = cookies.find((cookie) =>
    cookie.trim().startsWith(`${name}=`),
  );
  return entry ? entry.trim().slice(name.length + 1) : "";
}

function getVisitorId(req, res) {
  let visitorId = getCookie(req, VISITOR_COOKIE);
  if (!isValidVisitorId(visitorId)) {
    visitorId = randomUUID();
    const secure = process.env.NODE_ENV === "production" ? "; Secure" : "";
    res.append(
      "Set-Cookie",
      `${VISITOR_COOKIE}=${visitorId}; HttpOnly; Path=/; SameSite=Lax; Max-Age=31536000${secure}`,
    );
  }
  return visitorId.toLowerCase();
}

function isValidVisitorId(value) {
  return /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i.test(
    value,
  );
}

function allowChatMessage(visitorId) {
  const now = Date.now();
  const windowMs = 60 * 1000;
  const rate = chatMessageRates.get(visitorId);
  if (!rate || now - rate.startedAt >= windowMs) {
    chatMessageRates.set(visitorId, { startedAt: now, count: 1 });
    if (chatMessageRates.size > 5000) {
      for (const [id, entry] of chatMessageRates) {
        if (now - entry.startedAt >= windowMs) chatMessageRates.delete(id);
      }
    }
    return true;
  }
  if (rate.count >= 15) return false;
  rate.count += 1;
  return true;
}

function setSessionCookie(res, token) {
  const secure = process.env.NODE_ENV === "production" ? "; Secure" : "";
  res.setHeader(
    "Set-Cookie",
    `${SESSION_COOKIE}=${token}; HttpOnly; Path=/; SameSite=Strict; Max-Age=${SESSION_TTL_MS / 1000}${secure}`,
  );
}

async function getAuthenticatedUser(req) {
  const token = getSessionToken(req);
  if (!token) return null;

  const [users] = await pool.execute(
    `SELECT users.id, users.name, users.email, users.role
     FROM user_sessions
     INNER JOIN users ON users.id = user_sessions.user_id
     WHERE user_sessions.token = ?
       AND user_sessions.expires_at > CURRENT_TIMESTAMP`,
    [token],
  );
  return users[0] ? { ...users[0], token } : null;
}

async function optionalAuth(req, res, next) {
  try {
    req.auth = await getAuthenticatedUser(req);
    next();
  } catch (error) {
    next(error);
  }
}

function requireAuth(req, res, next) {
  optionalAuth(req, res, () => {
    if (!req.auth) {
      return res.status(401).json({ error: "กรุณาเข้าสู่ระบบ" });
    }
    next();
  });
}

function requireAdmin(req, res, next) {
  requireAuth(req, res, () => {
    if (req.auth.role !== "admin") {
      return res.status(403).json({ error: "ต้องเป็นผู้ดูแลระบบ" });
    }
    next();
  });
}

function publicUser(user) {
  return {
    id: user.id,
    name: user.name,
    email: user.email,
    role: user.role,
  };
}

async function createSession(user, res) {
  const token = randomUUID();
  const expiresAt = new Date(Date.now() + SESSION_TTL_MS);
  await pool.execute(
    "INSERT INTO user_sessions (token, user_id, expires_at) VALUES (?, ?, ?)",
    [token, user.id, expiresAt],
  );
  setSessionCookie(res, token);
}

function requestError(statusCode, message) {
  return Object.assign(new Error(message), { statusCode });
}

function normalizeEbookMetadata(metadata) {
  if (
    !metadata ||
    typeof metadata !== "object" ||
    typeof metadata.title !== "string" ||
    !metadata.title.trim() ||
    metadata.title.trim().length > 255 ||
    typeof metadata.author !== "string" ||
    metadata.author.length > 255 ||
    typeof metadata.description !== "string" ||
    metadata.description.length > 5000
  ) {
    throw requestError(400, "กรุณากรอกข้อมูล E-book ให้ถูกต้อง");
  }

  const originalName = String(metadata.originalName || "")
    .split(/[\\/]/)
    .pop()
    .replace(/[\u0000-\u001f\u007f]/g, "")
    .slice(0, 255);
  if (!originalName.toLowerCase().endsWith(".pdf")) {
    throw requestError(400, "รองรับเฉพาะไฟล์ PDF");
  }
  return {
    title: metadata.title.trim(),
    author: metadata.author.trim(),
    description: metadata.description.trim(),
    originalName,
  };
}

async function saveBlobEbook(pathname, metadata) {
  if (typeof pathname !== "string") {
    throw requestError(400, "ข้อมูล E-book จาก Blob ไม่ถูกต้อง");
  }
  const pathMatch = pathname.match(
    /^ebooks\/([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})\.pdf$/i,
  );
  if (!pathMatch || !Number.isSafeInteger(metadata.createdBy)) {
    throw requestError(400, "ข้อมูล E-book จาก Blob ไม่ถูกต้อง");
  }
  const storageName = pathMatch[1].toLowerCase();
  if (pathname !== `ebooks/${storageName}.pdf`) {
    throw requestError(400, "ข้อมูล E-book จาก Blob ไม่ถูกต้อง");
  }
  const [existing] = await pool.execute(
    "SELECT id FROM ebooks WHERE blob_path = ?",
    [pathname],
  );
  if (existing.length) return;

  const uploaded = await getBlob(pathname, { access: "private" });
  if (!uploaded || uploaded.statusCode !== 200) {
    throw requestError(404, "ไม่พบไฟล์ E-book ใน Blob Store");
  }
  if (
    uploaded.blob.contentType !== "application/pdf" ||
    uploaded.blob.size < 5 ||
    uploaded.blob.size > MAX_EBOOK_SIZE
  ) {
    await deleteBlob(pathname);
    throw requestError(400, "ไฟล์ไม่ใช่เอกสาร PDF ที่ถูกต้อง");
  }
  const reader = uploaded.stream.getReader();
  let prefix = Buffer.alloc(0);
  try {
    while (prefix.length < 5) {
      const { value, done } = await reader.read();
      if (done) break;
      prefix = Buffer.concat([prefix, Buffer.from(value)]);
    }
  } finally {
    await reader.cancel();
  }
  if (prefix.subarray(0, 5).toString("ascii") !== "%PDF-") {
    await deleteBlob(pathname);
    throw requestError(400, "ไฟล์ไม่ใช่เอกสาร PDF ที่ถูกต้อง");
  }

  await pool.execute(
    `INSERT INTO ebooks
      (title, author, description, original_name, storage_name,
       blob_path, file_size, created_by)
     VALUES (?, ?, ?, ?, ?, ?, ?, ?)
     ON DUPLICATE KEY UPDATE id = LAST_INSERT_ID(id)`,
    [
      metadata.title,
      metadata.author,
      metadata.description,
      metadata.originalName,
      storageName,
      pathname,
      uploaded.blob.size,
      metadata.createdBy,
    ],
  );
}

function getInitialAdminConfig() {
  const unavailable = (message) =>
    Object.assign(new Error(message), { statusCode: 503 });
  const email = String(process.env.INITIAL_ADMIN_EMAIL || "")
    .trim()
    .toLowerCase();
  const password = process.env.INITIAL_ADMIN_PASSWORD || "";
  if (
    !/^\S+@\S+\.\S+$/.test(email) ||
    email.length > 320 ||
    ["admin@demo.test", "student@demo.test"].includes(email)
  ) {
    throw unavailable(
      "ตั้งค่า INITIAL_ADMIN_EMAIL ที่ถูกต้องก่อนเริ่มใช้งาน Vercel",
    );
  }
  if (password.length < 8 || password.length > 1024) {
    throw unavailable(
      "ตั้งค่า INITIAL_ADMIN_PASSWORD ความยาว 8 ถึง 1,024 ตัวอักษรก่อนเริ่มใช้งาน Vercel",
    );
  }
  return { email, password };
}

async function secureDemoAdmin() {
  if (!process.env.VERCEL) return;

  const [demoAdmins] = await pool.execute(
    "SELECT id FROM users WHERE email = ?",
    ["admin@demo.test"],
  );
  if (demoAdmins.length) {
    const { email, password } = getInitialAdminConfig();
    const passwordHash = await hashPassword(password);
    const demoAdminId = demoAdmins[0].id;
    const [existingAdmins] = await pool.execute(
      "SELECT id FROM users WHERE email = ? AND id <> ?",
      [email, demoAdminId],
    );
    if (existingAdmins.length) {
      const adminId = existingAdmins[0].id;
      await pool.execute(
        "UPDATE users SET name = ?, password_hash = ?, role = 'admin' WHERE id = ?",
        ["ผู้ดูแลระบบ", passwordHash, adminId],
      );
      await pool.execute("DELETE FROM users WHERE id = ?", [demoAdminId]);
      await pool.execute(
        "DELETE FROM user_sessions WHERE user_id IN (?, ?)",
        [demoAdminId, adminId],
      );
    } else {
      await pool.execute(
        "UPDATE users SET name = ?, email = ?, password_hash = ?, role = 'admin' WHERE id = ?",
        ["ผู้ดูแลระบบ", email, passwordHash, demoAdminId],
      );
      await pool.execute(
        "DELETE FROM user_sessions WHERE user_id = ?",
        [demoAdminId],
      );
    }
  }

  const [demoStudents] = await pool.execute(
    "SELECT id FROM users WHERE email = ?",
    ["student@demo.test"],
  );
  for (const student of demoStudents) {
    await pool.execute("DELETE FROM user_sessions WHERE user_id = ?", [
      student.id,
    ]);
  }
  await pool.execute("DELETE FROM users WHERE email = ?", [
    "student@demo.test",
  ]);
}

async function initializeDatabase() {
  if (!/^[A-Za-z0-9_]+$/.test(MYSQL_DATABASE)) {
    throw new Error("MYSQL_DATABASE must contain only letters, numbers, or _");
  }

  if (MYSQL_CREATE_DATABASE) {
    const connection = await mysql.createConnection({
      host: MYSQL_HOST,
      port: MYSQL_PORT,
      user: MYSQL_USER,
      password: MYSQL_PASSWORD,
      ssl: MYSQL_SSL ? {} : undefined,
    });
    try {
      await connection.query(
        `CREATE DATABASE IF NOT EXISTS \`${MYSQL_DATABASE}\` CHARACTER SET utf8mb4 COLLATE utf8mb4_unicode_ci`,
      );
    } finally {
      await connection.end();
    }
  }

  pool = mysql.createPool({
    host: MYSQL_HOST,
    port: MYSQL_PORT,
    user: MYSQL_USER,
    password: MYSQL_PASSWORD,
    database: MYSQL_DATABASE,
    ssl: MYSQL_SSL ? {} : undefined,
    waitForConnections: true,
    connectionLimit: 10,
  });
  await pool.query(`
    CREATE TABLE IF NOT EXISTS app_state (
      id TINYINT UNSIGNED NOT NULL PRIMARY KEY,
      payload JSON NOT NULL,
      updated_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP ON UPDATE CURRENT_TIMESTAMP
    ) ENGINE=InnoDB
  `);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS users (
      id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
      name VARCHAR(255) NOT NULL,
      email VARCHAR(320) NOT NULL UNIQUE,
      password_hash VARCHAR(255) NOT NULL,
      role VARCHAR(32) NOT NULL
    ) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4
  `);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS user_sessions (
      token CHAR(36) NOT NULL PRIMARY KEY,
      user_id INT UNSIGNED NOT NULL,
      expires_at DATETIME NOT NULL,
      created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
      INDEX user_sessions_user_id (user_id),
      INDEX user_sessions_expires_at (expires_at)
    ) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4
  `);
  await pool.query(
    "DELETE FROM user_sessions WHERE expires_at <= CURRENT_TIMESTAMP",
  );
  const [userIdColumn] = await pool.query("SHOW COLUMNS FROM users LIKE 'id'");
  if (!userIdColumn[0].Extra.toLowerCase().includes("auto_increment")) {
    await pool.query(
      "ALTER TABLE users MODIFY id INT UNSIGNED NOT NULL AUTO_INCREMENT",
    );
  }
  const [passwordHashColumn] = await pool.query(
    "SHOW COLUMNS FROM users LIKE 'password_hash'",
  );
  if (passwordHashColumn[0]?.Type?.toLowerCase() !== "varchar(255)") {
    await pool.query(
      "ALTER TABLE users MODIFY password_hash VARCHAR(255) NOT NULL",
    );
  }
  await pool.query(`
    CREATE TABLE IF NOT EXISTS visitor_registry (
      visitor_id CHAR(36) NOT NULL PRIMARY KEY,
      first_seen TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
      last_seen TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
    ) ENGINE=InnoDB
  `);
  const [lastSeenColumn] = await pool.query(
    "SHOW COLUMNS FROM visitor_registry LIKE 'last_seen'",
  );
  if (!lastSeenColumn.length) {
    await pool.query(
      "ALTER TABLE visitor_registry ADD COLUMN last_seen TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP",
    );
  }
  await pool.query(`
    CREATE TABLE IF NOT EXISTS chat_conversations (
      visitor_id CHAR(36) NOT NULL PRIMARY KEY,
      created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
      updated_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
        ON UPDATE CURRENT_TIMESTAMP
    ) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4
  `);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS chat_messages (
      id BIGINT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
      visitor_id CHAR(36) NOT NULL,
      sender ENUM('visitor', 'admin') NOT NULL,
      message VARCHAR(2000) NOT NULL,
      created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP,
      read_at TIMESTAMP NULL,
      INDEX chat_messages_visitor_id_id (visitor_id, id),
      CONSTRAINT chat_messages_conversation_fk
        FOREIGN KEY (visitor_id) REFERENCES chat_conversations(visitor_id)
        ON DELETE CASCADE
    ) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4
  `);
  await pool.query(`
    CREATE TABLE IF NOT EXISTS ebooks (
      id INT UNSIGNED NOT NULL AUTO_INCREMENT PRIMARY KEY,
      title VARCHAR(255) NOT NULL,
      author VARCHAR(255) NOT NULL DEFAULT '',
      description TEXT NOT NULL,
      original_name VARCHAR(255) NOT NULL,
      storage_name CHAR(36) NOT NULL UNIQUE,
      blob_path VARCHAR(512) NULL,
      file_size INT UNSIGNED NOT NULL,
      created_by INT UNSIGNED NOT NULL,
      created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
    ) ENGINE=InnoDB DEFAULT CHARSET=utf8mb4
  `);
  const [blobPathColumn] = await pool.query(
    "SHOW COLUMNS FROM ebooks LIKE 'blob_path'",
  );
  if (!blobPathColumn.length) {
    await pool.query(
      "ALTER TABLE ebooks ADD COLUMN blob_path VARCHAR(512) NULL",
    );
  }

  const [rows] = await pool.query(
    "SELECT payload FROM app_state WHERE id = 1",
  );
  if (!rows.length) {
    let initialData = null;
    try {
      initialData = ensureVideoCollection(
        JSON.parse(await fs.readFile(DATA_FILE, "utf8")),
      );
    } catch (error) {
      if (error.code !== "ENOENT") throw error;
    }
    if (
      initialData &&
      typeof initialData === "object" &&
      !Array.isArray(initialData) &&
      !Object.prototype.hasOwnProperty.call(initialData, "videos")
    ) {
      initialData.videos = [];
    }
    if (initialData && !isValidDatabase(initialData)) {
      throw new Error("The existing JSON database has an invalid format");
    }
    if (initialData) {
      await writeDatabase(initialData);
      console.log("Imported existing data/database.json into MySQL.");
    }
    await secureDemoAdmin();
    return;
  }

  const database = ensureVideoCollection(
    typeof rows[0].payload === "string"
      ? JSON.parse(rows[0].payload)
      : rows[0].payload,
  );
  const [users] = await pool.query("SELECT id FROM users LIMIT 1");
  if (!users.length && Array.isArray(database.users) && database.users.length) {
    if (!isValidDatabase(database)) {
      throw new Error("The existing MySQL app_state has an invalid format");
    }
    await writeDatabase(database);
    console.log("Migrated MySQL app_state users into the users table.");
  } else if (Array.isArray(database.users) && database.users.length) {
    delete database.users;
    await pool.execute("UPDATE app_state SET payload = ? WHERE id = 1", [
      JSON.stringify(database),
    ]);
  }
  await secureDemoAdmin();
}

app.get("/api/visitors/stats", async (req, res, next) => {
  try {
    const visitorId = getVisitorId(req, res);
    await pool.execute(
      `INSERT INTO visitor_registry (visitor_id) VALUES (?)
       ON DUPLICATE KEY UPDATE last_seen = CURRENT_TIMESTAMP`,
      [visitorId],
    );
    const [rows] = await pool.query(`
      SELECT
        COUNT(*) AS total,
        SUM(last_seen >= CURRENT_TIMESTAMP - INTERVAL 90 SECOND) AS online
      FROM visitor_registry
    `);
    res.set("Cache-Control", "no-store").json({
      online: Number(rows[0].online) || 0,
      total: Number(rows[0].total) || 0,
    });
  } catch (error) {
    next(error);
  }
});

app.get("/api/database", async (req, res, next) => {
  try {
    res.json(await readDatabase());
  } catch (error) {
    next(error);
  }
});

app.post("/api/auth/login", async (req, res, next) => {
  const email = String(req.body?.email || "").trim().toLowerCase();
  const password = req.body?.password;
  if (!email || typeof password !== "string") {
    return res.status(400).json({ error: "กรุณากรอกอีเมลและรหัสผ่าน" });
  }

  try {
    const [users] = await pool.execute(
      "SELECT id, name, email, role, password_hash FROM users WHERE email = ?",
      [email],
    );
    const user = users[0];
    if (!user) {
      return res.status(401).json({ error: "อีเมลหรือรหัสผ่านไม่ถูกต้อง" });
    }
    const verification = await verifyPassword(password, user.password_hash);
    if (!verification.valid) {
      return res.status(401).json({ error: "อีเมลหรือรหัสผ่านไม่ถูกต้อง" });
    }
    if (verification.needsUpgrade) {
      const passwordHash = await hashPassword(password);
      await pool.execute("UPDATE users SET password_hash = ? WHERE id = ?", [
        passwordHash,
        user.id,
      ]);
    }
    await createSession(user, res);
    res.json({ user: publicUser(user) });
  } catch (error) {
    next(error);
  }
});

app.post("/api/auth/register", async (req, res, next) => {
  const name = String(req.body?.name || "").trim();
  const email = String(req.body?.email || "").trim().toLowerCase();
  const password = req.body?.password;
  if (!name || name.length > 255) {
    return res.status(400).json({ error: "กรุณากรอกชื่อไม่เกิน 255 ตัวอักษร" });
  }
  if (!/^\S+@\S+\.\S+$/.test(email) || email.length > 320) {
    return res.status(400).json({ error: "รูปแบบอีเมลไม่ถูกต้อง" });
  }
  if (
    typeof password !== "string" ||
    password.length < 8 ||
    password.length > 1024
  ) {
    return res.status(400).json({ error: "รหัสผ่านต้องมี 8 ถึง 1,024 ตัวอักษร" });
  }

  try {
    const passwordHash = await hashPassword(password);
    const [result] = await pool.execute(
      `INSERT INTO users (name, email, password_hash, role)
       VALUES (?, ?, ?, 'student')`,
      [name, email, passwordHash],
    );
    const user = { id: result.insertId, name, email, role: "student" };
    await createSession(user, res);
    res.status(201).json({ user });
  } catch (error) {
    if (error.code === "ER_DUP_ENTRY") {
      return res.status(409).json({ error: "อีเมลนี้ถูกใช้สมัครแล้ว" });
    }
    next(error);
  }
});

app.post("/api/auth/forgot", async (req, res, next) => {
  if (!DEMO_PASSWORD_RESET) {
    return res.status(503).json({
      error: "ระบบรีเซ็ตรหัสผ่านยังไม่ได้ตั้งค่าการส่งอีเมล",
    });
  }

  const email = String(req.body?.email || "").trim().toLowerCase();
  if (!email) {
    return res.status(400).json({ error: "กรุณากรอกอีเมล" });
  }

  try {
    const [users] = await pool.execute(
      "SELECT id FROM users WHERE email = ?",
      [email],
    );
    const response = {
      sent: true,
      message: "หากอีเมลนี้มีในระบบ จะได้รับรหัสยืนยันการรีเซ็ต",
    };

    if (users.length) {
      const code = String(randomInt(100000, 1000000));
      passwordResetRequests.set(email, {
        userId: users[0].id,
        codeHash: createHash("sha256").update(code).digest("hex"),
        expiresAt: Date.now() + RESET_TTL_MS,
        attempts: 0,
      });
      response.resetCode = code;
    }

    res.json(response);
  } catch (error) {
    next(error);
  }
});

app.post("/api/auth/reset-password", async (req, res, next) => {
  const email = String(req.body?.email || "").trim().toLowerCase();
  const code = String(req.body?.code || "").trim();
  const password = req.body?.password;

  if (!email || !/^\d{6}$/.test(code)) {
    return res.status(400).json({ error: "กรุณากรอกอีเมลและรหัสยืนยัน 6 หลัก" });
  }
  if (
    typeof password !== "string" ||
    password.length < 8 ||
    password.length > 1024
  ) {
    return res.status(400).json({ error: "รหัสผ่านต้องมี 8 ถึง 1,024 ตัวอักษร" });
  }

  const request = passwordResetRequests.get(email);
  if (!request || request.expiresAt <= Date.now()) {
    if (request) passwordResetRequests.delete(email);
    return res.status(400).json({ error: "รหัสยืนยันไม่ถูกต้องหรือหมดอายุ" });
  }
  if (request.attempts >= 5) {
    passwordResetRequests.delete(email);
    return res.status(429).json({ error: "ยืนยันรหัสเกินจำนวนที่กำหนด กรุณาขอรหัสใหม่" });
  }

  const suppliedHash = createHash("sha256").update(code).digest();
  const storedHash = Buffer.from(request.codeHash, "hex");
  if (!timingSafeEqual(suppliedHash, storedHash)) {
    request.attempts += 1;
    return res.status(400).json({ error: "รหัสยืนยันไม่ถูกต้อง" });
  }

  try {
    const passwordHash = await hashPassword(password);
    await pool.execute(
      "UPDATE users SET password_hash = ? WHERE id = ?",
      [passwordHash, request.userId],
    );
    passwordResetRequests.delete(email);
    res.json({ reset: true });
  } catch (error) {
    next(error);
  }
});

app.get("/api/auth/session", optionalAuth, (req, res) => {
  res.json({ user: req.auth ? publicUser(req.auth) : null });
});

app.post("/api/auth/logout", async (req, res, next) => {
  try {
    const token = getSessionToken(req);
    if (token) {
      await pool.execute("DELETE FROM user_sessions WHERE token = ?", [token]);
    }
    res.setHeader(
      "Set-Cookie",
      `${SESSION_COOKIE}=; HttpOnly; Path=/; SameSite=Strict; Max-Age=0`,
    );
    res.status(204).end();
  } catch (error) {
    next(error);
  }
});

app.put("/api/auth/password", requireAuth, async (req, res, next) => {
  const password = req.body?.password;
  if (
    typeof password !== "string" ||
    password.length < 8 ||
    password.length > 1024
  ) {
    return res.status(400).json({ error: "รหัสผ่านต้องมี 8 ถึง 1,024 ตัวอักษร" });
  }
  try {
    const passwordHash = await hashPassword(password);
    await pool.execute("UPDATE users SET password_hash = ? WHERE id = ?", [
      passwordHash,
      req.auth.id,
    ]);
    res.json({ saved: true });
  } catch (error) {
    next(error);
  }
});

app.put("/api/database", optionalAuth, async (req, res, next) => {
  const database = ensureVideoCollection(req.body);
  if (!isValidDatabase(database)) {
    return res.status(400).json({ error: "รูปแบบฐานข้อมูลไม่ถูกต้อง" });
  }

  try {
    if (!req.auth) {
      const [rows] = await pool.query("SELECT id FROM app_state WHERE id = 1");
      if (rows.length) {
        return res.status(401).json({ error: "กรุณาเข้าสู่ระบบ" });
      }
      if (process.env.VERCEL) {
        const { email, password } = getInitialAdminConfig();
        database.users = [
          {
            id: 1,
            name: "ผู้ดูแลระบบ",
            email,
            h: await hashPassword(password),
            role: "admin",
          },
        ];
        database.me = 0;
      }
      await writeDatabase(database);
      return res.json({
        saved: true,
        users: database.users.map(publicUser),
      });
    }

    if (req.auth.role === "admin") {
      await writeDatabase(database);
    } else {
      const current = await readDatabase();
      const userPrefix = `${req.auth.id}:`;
      const progress = { ...current.prog };
      for (const key of Object.keys(progress)) {
        if (key.startsWith(userPrefix)) delete progress[key];
      }
      for (const [key, value] of Object.entries(database.prog)) {
        if (key.startsWith(userPrefix)) progress[key] = value;
      }
      const state = {
        ...current,
        me: 0,
        prog: progress,
        res: [
          ...current.res.filter((result) => result.u !== req.auth.id),
          ...database.res.filter((result) => result.u === req.auth.id),
        ],
        certs: [
          ...current.certs.filter((certificate) => certificate.u !== req.auth.id),
          ...database.certs.filter(
            (certificate) => certificate.u === req.auth.id,
          ),
        ],
      };
      await writeDatabase(state);
    }
    res.json({ saved: true });
  } catch (error) {
    next(error);
  }
});

app.get("/api/ebooks", async (req, res, next) => {
  try {
    const [ebooks] = await pool.query(
      `SELECT id, title, author, description, original_name, file_size, created_at
       FROM ebooks ORDER BY created_at DESC, id DESC`,
    );
    res.set(
      "X-Ebook-Storage-Mode",
      process.env.VERCEL ? "blob" : "local",
    );
    res.json(ebooks);
  } catch (error) {
    next(error);
  }
});

app.post("/api/ebooks/blob-upload", async (req, res, next) => {
  if (!process.env.VERCEL) {
    return res.status(404).json({ error: "ไม่พบเส้นทางอัปโหลดนี้" });
  }
  if (!process.env.BLOB_READ_WRITE_TOKEN) {
    return res.status(503).json({
      error: "กรุณาตั้งค่า BLOB_READ_WRITE_TOKEN ใน Vercel",
    });
  }

  try {
    const result = await handleUpload({
      body: req.body,
      request: req,
      onBeforeGenerateToken: async (pathname, clientPayload) => {
        const user = await getAuthenticatedUser(req);
        if (!user) {
          throw requestError(401, "กรุณาเข้าสู่ระบบ");
        }
        if (user.role !== "admin") {
          throw requestError(403, "ต้องเป็นผู้ดูแลระบบ");
        }

        const pathMatch = pathname.match(
          /^ebooks\/([0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})\.pdf$/i,
        );
        let metadata;
        try {
          metadata = JSON.parse(clientPayload || "");
        } catch {
          throw requestError(400, "ข้อมูล E-book ไม่ถูกต้อง");
        }
        if (!pathMatch) throw requestError(400, "ข้อมูล E-book ไม่ถูกต้อง");
        metadata = normalizeEbookMetadata(metadata);

        return {
          allowedContentTypes: ["application/pdf"],
          maximumSizeInBytes: MAX_EBOOK_SIZE,
          addRandomSuffix: false,
          allowOverwrite: false,
          tokenPayload: JSON.stringify({
            title: metadata.title.trim(),
            author: metadata.author,
            description: metadata.description,
            originalName: metadata.originalName,
            createdBy: user.id,
            storageName: pathMatch[1].toLowerCase(),
          }),
        };
      },
      onUploadCompleted: async ({ blob, tokenPayload }) => {
        let metadata;
        try {
          metadata = JSON.parse(tokenPayload || "");
        } catch {
          throw new Error("ข้อมูล E-book จาก Blob ไม่ถูกต้อง");
        }
        if (
          !metadata ||
          typeof metadata !== "object" ||
          blob.pathname !== `ebooks/${metadata.storageName}.pdf`
        ) {
          throw new Error("ข้อมูล E-book จาก Blob ไม่ถูกต้อง");
        }
        await saveBlobEbook(blob.pathname, metadata);
      },
    });
    res.json(result);
  } catch (error) {
    next(error);
  }
});

app.post(
  "/api/ebooks/blob-finalize",
  requireAdmin,
  async (req, res, next) => {
    try {
      const metadata = normalizeEbookMetadata(req.body?.metadata);
      await saveBlobEbook(req.body?.pathname, {
        ...metadata,
        createdBy: req.auth.id,
      });
      res.status(201).json({ saved: true });
    } catch (error) {
      next(error);
    }
  },
);

app.post(
  "/api/ebooks",
  requireAdmin,
  (req, res, next) => {
    if (process.env.VERCEL) {
      return res.status(501).json({
        error: "กรุณาอัปโหลดไฟล์ผ่าน Vercel Blob",
      });
    }
    next();
  },
  express.raw({ type: "application/pdf", limit: "20mb" }),
  async (req, res, next) => {
    const title = String(req.query.title || "").trim();
    const author = String(req.query.author || "").trim();
    const description = String(req.query.description || "").trim();
    const originalName = String(req.query.name || "")
      .split(/[\\/]/)
      .pop()
      .replace(/[\u0000-\u001f\u007f]/g, "")
      .slice(0, 255);
    if (
      !title ||
      title.length > 255 ||
      author.length > 255 ||
      description.length > 5000
    ) {
      return res.status(400).json({ error: "กรุณากรอกข้อมูล E-book ให้ถูกต้อง" });
    }
    if (!originalName.toLowerCase().endsWith(".pdf")) {
      return res.status(400).json({ error: "รองรับเฉพาะไฟล์ PDF" });
    }
    if (
      !Buffer.isBuffer(req.body) ||
      req.body.length < 5 ||
      req.body.subarray(0, 5).toString("ascii") !== "%PDF-"
    ) {
      return res.status(400).json({ error: "ไฟล์ไม่ใช่เอกสาร PDF ที่ถูกต้อง" });
    }

    const storageName = randomUUID();
    const filePath = path.join(EBOOK_DIR, `${storageName}.pdf`);
    try {
      await fs.mkdir(EBOOK_DIR, { recursive: true });
      await fs.writeFile(filePath, req.body, { flag: "wx" });
      try {
        const [result] = await pool.execute(
          `INSERT INTO ebooks
            (title, author, description, original_name, storage_name, file_size, created_by)
           VALUES (?, ?, ?, ?, ?, ?, ?)`,
          [
            title,
            author,
            description,
            originalName,
            storageName,
            req.body.length,
            req.auth.id,
          ],
        );
        res.status(201).json({
          id: result.insertId,
          title,
          author,
          description,
          original_name: originalName,
          file_size: req.body.length,
        });
      } catch (error) {
        await fs.unlink(filePath).catch((cleanupError) => {
          if (cleanupError.code !== "ENOENT") {
            console.error("Could not remove an unregistered E-book file.", cleanupError);
          }
        });
        throw error;
      }
    } catch (error) {
      next(error);
    }
  },
);

app.get("/api/ebooks/:id/file", requireAuth, async (req, res, next) => {
  const id = Number(req.params.id);
  if (!Number.isSafeInteger(id) || id < 1) {
    return res.status(400).json({ error: "รหัส E-book ไม่ถูกต้อง" });
  }

  try {
    const [ebooks] = await pool.execute(
      "SELECT id, title, original_name, storage_name, blob_path FROM ebooks WHERE id = ?",
      [id],
    );
    const ebook = ebooks[0];
    if (!ebook) return res.status(404).json({ error: "ไม่พบ E-book" });
    if (!/^[0-9a-f-]{36}$/i.test(ebook.storage_name)) {
      throw new Error("Invalid E-book storage name in the database");
    }

    if (ebook.blob_path) {
      if (!/^ebooks\/[0-9a-f-]{36}\.pdf$/i.test(ebook.blob_path)) {
        throw new Error("Invalid E-book Blob path in the database");
      }
      const validUntil = Date.now() + 5 * 60 * 1000;
      const signedToken = await issueSignedToken({
        pathname: ebook.blob_path,
        operations: ["get"],
        validUntil,
      });
      const { presignedUrl } = await presignUrl(signedToken, {
        operation: "get",
        pathname: ebook.blob_path,
        access: "private",
        validUntil,
      });
      return res.redirect(
        302,
        req.query.download === "1"
          ? getDownloadUrl(presignedUrl)
          : presignedUrl,
      );
    }

    const filename = `${id}.pdf`;
    const encodedName = encodeURIComponent(ebook.original_name);
    res.set({
      "Cache-Control": "private, no-store",
      "Content-Disposition": `${req.query.download === "1" ? "attachment" : "inline"}; filename="${filename}"; filename*=UTF-8''${encodedName}`,
      "Content-Type": "application/pdf",
      "X-Content-Type-Options": "nosniff",
    });
    res.sendFile(
      path.join(EBOOK_DIR, `${ebook.storage_name}.pdf`),
      (error) => {
        if (error) next(error);
      },
    );
  } catch (error) {
    next(error);
  }
});

app.delete("/api/ebooks/:id", requireAdmin, async (req, res, next) => {
  const id = Number(req.params.id);
  if (!Number.isSafeInteger(id) || id < 1) {
    return res.status(400).json({ error: "รหัส E-book ไม่ถูกต้อง" });
  }

  try {
    const [ebooks] = await pool.execute(
      "SELECT storage_name, blob_path FROM ebooks WHERE id = ?",
      [id],
    );
    if (!ebooks.length) return res.status(404).json({ error: "ไม่พบ E-book" });
    if (!/^[0-9a-f-]{36}$/i.test(ebooks[0].storage_name)) {
      throw new Error("Invalid E-book storage name in the database");
    }
    if (ebooks[0].blob_path) {
      if (!/^ebooks\/[0-9a-f-]{36}\.pdf$/i.test(ebooks[0].blob_path)) {
        throw new Error("Invalid E-book Blob path in the database");
      }
      await deleteBlob(ebooks[0].blob_path);
    } else {
      await fs.unlink(path.join(EBOOK_DIR, `${ebooks[0].storage_name}.pdf`))
        .catch((error) => {
          if (error.code !== "ENOENT") throw error;
        });
    }
    await pool.execute("DELETE FROM ebooks WHERE id = ?", [id]);
    res.json({ deleted: true });
  } catch (error) {
    next(error);
  }
});

app.get(["/", "/index.html"], (req, res) => {
  res.sendFile(path.join(__dirname, "index.html"));
});
app.get("/lernhub.html", (req, res) => {
  res.sendFile(path.join(__dirname, "lernhub.html"));
});
app.use("/css", express.static(path.join(__dirname, "css")));
app.use("/js", express.static(path.join(__dirname, "js")));
app.use("/images", express.static(path.join(__dirname, "images")));

app.use((error, req, res, next) => {
  console.error(error);
  if (res.headersSent) return next(error);
  const status =
    error.statusCode ||
    (error.type === "entity.too.large" ? 413 : 500);
  res.status(status).json({
    error:
      error.type === "entity.too.large"
        ? "ข้อมูลมีขนาดใหญ่เกินกำหนด"
        : status < 500
          ? error.message
          : "เกิดข้อผิดพลาดภายในเซิร์ฟเวอร์",
  });
});

async function start() {
  await initializeDatabase();
  app.listen(PORT, "127.0.0.1", () => {
    console.log(
      `Botany server is running at http://127.0.0.1:${PORT} using MySQL database "${MYSQL_DATABASE}".`,
    );
  });
}

if (require.main === module) {
  start().catch((error) => {
    console.error("Could not start the MySQL database server.", error);
    process.exitCode = 1;
  });
}

module.exports = { app, hashPassword, initializeDatabase, verifyPassword };
