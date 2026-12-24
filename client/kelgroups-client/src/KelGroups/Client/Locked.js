// The recipe of KelGroups.Locked, on Uint8Array.
import nacl from "tweetnacl";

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
const copyKey = (shared, once, theirs) =>
  derive("kelgroups copy box 1", [shared, once, theirs]);

export const randomImpl = (n) => () => nacl.randomBytes(n);

export const fingerprintImpl = (p, k) =>
  derive("kelgroups key name 1", [k, placed(p)]);

export const copyForImpl = (p, k, who, signing) => {
  const none = new Uint8Array(80);
  const theirs = montgomery(signing);
  if (!theirs) return none;
  const own = derive("kelgroups key copy 1", [k, placed(p), text.encode(who), signing]);
  const once = nacl.scalarMult.base(own);
  const shared = agreed(own, theirs);
  if (!shared) return none;
  return plus(once, nacl.secretbox(k, noNonce, copyKey(shared, once, theirs)));
};

export const openCopyImpl = (seed, copy) => {
  if (seed.length !== 32 || copy.length !== 80) return null;
  const once = copy.slice(0, 32);
  const own = nacl.hash(seed).slice(0, 32);
  const shared = agreed(own, once);
  return shared &&
    nacl.secretbox.open(copy.slice(32), noNonce, copyKey(shared, once, nacl.scalarMult.base(own)));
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
