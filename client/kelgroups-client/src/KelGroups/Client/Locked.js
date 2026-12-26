// The recipe of KelGroups.Locked, on Uint8Array.
import nacl from "tweetnacl";
import { ml_kem768 } from "@noble/post-quantum/ml-kem.js";

const text = new TextEncoder();
const join = (parts) => {
  const all = new Uint8Array(parts.reduce((n, b) => n + 4 + b.length, 0));
  let at = 0;
  for (const b of parts) {
    new DataView(all.buffer).setUint32(at, b.length);
    all.set(b, at + 4);
    at += 4 + b.length;
  }
  return all;
};
const derive = (label, parts) =>
  nacl.hash(join([text.encode(label), ...parts])).slice(0, 32);
const placed = (p) => join([text.encode(p.group), text.encode(p.head)]);
const plus = (a, b) => {
  const all = new Uint8Array(a.length + b.length);
  all.set(a);
  all.set(b, a.length);
  return all;
};
const noNonce = new Uint8Array(24);

// The ML-KEM keys of who signs with the key of this seed
const quantumPair = (seed) =>
  ml_kem768.keygen(
    plus(derive("kelgroups ml-kem d 1", [seed]), derive("kelgroups ml-kem z 1", [seed])),
  );

// The key to agree with of who signs with this Ed25519 key
const P = 2n ** 255n - 19n;
const mod = (n) => ((n % P) + P) % P;
const power = (b, e) => {
  let r = 1n;
  for (; e > 0n; e >>= 1n, b = mod(b * b)) if (e & 1n) r = mod(r * b);
  return r;
};
const montgomery = (signing) => {
  if (signing.length !== 32) return null;
  let y = 0n;
  for (let i = 31; i >= 0; i--)
    y = (y << 8n) + BigInt(i === 31 ? signing[i] & 127 : signing[i]);
  const below = mod(1n - y);
  if (below === 0n) return null;
  let u = mod((1n + y) * power(below, P - 2n));
  return Uint8Array.from({ length: 32 }, () => {
    const b = Number(u & 255n);
    u >>= 8n;
    return b;
  });
};
// What two keys agree on, unless one of them agrees with everybody
const agreed = (own, theirs) => {
  const shared = nacl.scalarMult(own, theirs);
  return shared.some((b) => b !== 0) ? shared : null;
};
// The key of a copy's box: what both locks give, all that is public in the
// copy, and where and for whom it was made
const copyKey = (p, who, byCurve, byKem, once, sent, curve, quantum) =>
  derive("kelgroups copy box 2", [
    byCurve,
    byKem,
    once,
    sent,
    curve,
    quantum,
    text.encode(p.group),
    text.encode(p.head),
    text.encode(who),
  ]);

// Whether this base64url text of 1184 bytes is an ML-KEM public key, by the
// check of FIPS 203: each of its 768 coefficients, of 12 bits, is below 3329
export const isQuantumKey = (written) => {
  const b = Uint8Array.from(
    atob(written.replaceAll("-", "+").replaceAll("_", "/")),
    (c) => c.charCodeAt(0),
  );
  if (b.length !== 1184) return false;
  for (let i = 0; i < 1152; i += 3) {
    const one = b[i] | ((b[i + 1] & 15) << 8);
    const two = (b[i + 1] >> 4) | (b[i + 2] << 4);
    if (one >= 3329 || two >= 3329) return false;
  }
  return true;
};

export const randomImpl = (n) => () => nacl.randomBytes(n);

export const fingerprintImpl = (p, k) =>
  derive("kelgroups key name 1", [k, placed(p)]);

export const quantumOfImpl = (seed) => quantumPair(seed).publicKey;

// The X25519 key made for all, what ML-KEM seals, and the box
export const copySize = 32 + 1088 + 48;

export const copyForImpl = (p, k, who, signing, quantum) => {
  const none = new Uint8Array(copySize);
  const curve = montgomery(signing);
  if (!curve || quantum.length !== 1184) return none;
  const own = derive("kelgroups key copy 2", [k, placed(p)]);
  const once = nacl.scalarMult.base(own);
  const byCurve = agreed(own, curve);
  if (!byCurve) return none;
  let kem;
  try {
    kem = ml_kem768.encapsulate(
      quantum,
      derive("kelgroups ml-kem coins 1", [k, placed(p), quantum]),
    );
  } catch {
    // What is no ML-KEM key: nothing is locked with it, by either lock
    return none;
  }
  const boxKey = copyKey(p, who, byCurve, kem.sharedSecret, once, kem.cipherText, curve, quantum);
  return plus(plus(once, kem.cipherText), nacl.secretbox(k, noNonce, boxKey));
};

export const openCopyImpl = (p, who, seed, copy) => {
  if (seed.length !== 32 || copy.length !== copySize) return null;
  const once = copy.slice(0, 32);
  const sent = copy.slice(32, 32 + 1088);
  const own = nacl.hash(seed).slice(0, 32);
  const byCurve = agreed(own, once);
  if (!byCurve) return null;
  const pair = quantumPair(seed);
  const byKem = ml_kem768.decapsulate(sent, pair.secretKey);
  const mine = nacl.scalarMult.base(own);
  const boxKey = copyKey(p, who, byCurve, byKem, once, sent, mine, pair.publicKey);
  return nacl.secretbox.open(copy.slice(32 + 1088), noNonce, boxKey);
};

const beforeKey = (p, k) => derive("kelgroups key before 1", [k, placed(p)]);

export const lockBeforeImpl = (p, k, before) =>
  nacl.secretbox(before, noNonce, beforeKey(p, k));

export const openBeforeImpl = (p, k, locked) => {
  const before = nacl.secretbox.open(locked, noNonce, beforeKey(p, k));
  return before && before.length === 32 ? before : null;
};

const contentKey = (p, k, who) =>
  derive("kelgroups content 1", [k, placed(p), text.encode(who)]);

export const lockContentImpl = (p, k, who, nonce, content) => {
  const bytes = text.encode(content);
  const padded = new Uint8Array(Math.ceil((bytes.length + 1) / 256) * 256);
  padded.set(bytes);
  padded[bytes.length] = 128;
  return plus(nonce, nacl.secretbox(padded, nonce, contentKey(p, k, who)));
};

export const openContentImpl = (p, k, who, locked) => {
  if (locked.length < 40) return null;
  const padded = nacl.secretbox.open(locked.slice(24), locked.slice(0, 24), contentKey(p, k, who));
  if (!padded || padded.length % 256 !== 0) return null;
  let end = padded.length - 1;
  while (end >= 0 && padded[end] === 0) end--;
  if (end < 0 || padded[end] !== 128 || padded.length - end > 256) return null;
  try {
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(padded.slice(0, end));
  } catch {
    return null;
  }
};
