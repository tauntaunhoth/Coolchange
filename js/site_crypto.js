/*
 * site_crypto.js — decrypt the published data in the browser
 * ==========================================================
 * Twin of site_crypto.py (scheme "cc1"; see that file for the design).
 * Uses only the browser's built-in Web Crypto API and DecompressionStream.
 *
 *   keys = await SiteCrypto.deriveKeys(password, saltB64, iterations)
 *   obj  = await SiteCrypto.decrypt(envelope, keys)   // throws on wrong password
 *
 * Keys can be exported (exportKeys) and kept in browser storage so the
 * viewer isn't asked again; the password itself is never stored.
 */
(function (global) {
  "use strict";
  const SCHEME = "cc1";
  const enc = new TextEncoder();
  const b64ToBytes = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
  const bytesToB64 = b => btoa(String.fromCharCode(...b));

  async function hmacKey(raw, usages) {
    return crypto.subtle.importKey("raw", raw, { name: "HMAC", hash: "SHA-256" }, false, usages);
  }

  async function deriveKeys(password, saltB64, iterations) {
    const base = await crypto.subtle.importKey("raw", enc.encode(password), "PBKDF2", false, ["deriveBits"]);
    const bits = new Uint8Array(await crypto.subtle.deriveBits(
      { name: "PBKDF2", hash: "SHA-256", salt: b64ToBytes(saltB64), iterations }, base, 512));
    return { salt: saltB64, iter: iterations, encRaw: bits.slice(0, 32), authRaw: bits.slice(32) };
  }

  function exportKeys(k) {
    return JSON.stringify({ salt: k.salt, iter: k.iter, enc: bytesToB64(k.encRaw), auth: bytesToB64(k.authRaw) });
  }
  function importKeys(s) {
    const o = JSON.parse(s);
    return { salt: o.salt, iter: o.iter, encRaw: b64ToBytes(o.enc), authRaw: b64ToBytes(o.auth) };
  }

  function isEncrypted(obj) { return !!obj && typeof obj === "object" && obj.enc === SCHEME; }

  async function decrypt(env, keys) {
    if (!isEncrypted(env)) return env;
    if (env.salt !== keys.salt) throw new Error("key is for a different salt");
    const nonce = b64ToBytes(env.nonce), ct = b64ToBytes(env.ct), tag = b64ToBytes(env.tag);
    // Check the tag first: a wrong password (or a damaged file) stops here.
    const authKey = await hmacKey(keys.authRaw, ["verify"]);
    const signed = new Uint8Array(enc.encode(SCHEME).length + nonce.length + ct.length);
    signed.set(enc.encode(SCHEME), 0); signed.set(nonce, 3); signed.set(ct, 3 + nonce.length);
    if (!(await crypto.subtle.verify("HMAC", authKey, tag, signed))) throw new Error("wrong password");
    // Keystream: HMAC(enc_key, nonce ‖ block counter) per 32-byte block.
    const encKey = await hmacKey(keys.encRaw, ["sign"]);
    const out = new Uint8Array(ct.length);
    const msg = new Uint8Array(nonce.length + 4);
    msg.set(nonce, 0);
    const blocks = Math.ceil(ct.length / 32);
    const jobs = [];
    for (let b = 0; b < blocks; b++) {
      const m = msg.slice();
      new DataView(m.buffer).setUint32(nonce.length, b, false);   // big-endian counter
      jobs.push(crypto.subtle.sign("HMAC", encKey, m).then(ks => {
        const k = new Uint8Array(ks), start = b * 32;
        for (let i = 0; i < 32 && start + i < ct.length; i++) out[start + i] = ct[start + i] ^ k[i];
      }));
    }
    await Promise.all(jobs);
    const text = await new Response(new Blob([out]).stream().pipeThrough(new DecompressionStream("gzip"))).text();
    return JSON.parse(text);
  }

  global.SiteCrypto = { deriveKeys, decrypt, isEncrypted, exportKeys, importKeys };
})(typeof window !== "undefined" ? window : this);
