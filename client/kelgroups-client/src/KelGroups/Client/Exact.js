// A strict JSON reader that keeps the source text of every value, and the
// writer of the server's canonical form. JavaScript's own JSON loses both:
// it rounds integers past 2^53 and lists integer-like keys first.

export const parseExactImpl = (left) => (right) => (text) => {
  let i = 0;
  const fail = (what) => {
    throw new Error(`${what} at ${i}`);
  };
  const ws = () => {
    while (i < text.length && " \t\n\r".includes(text[i])) i++;
  };
  const expect = (c) => {
    if (text[i] !== c) fail(`expected ${c}`);
    i++;
  };
  const string = () => {
    const start = i;
    expect('"');
    while (i < text.length) {
      if (text[i] === '"') {
        i++;
        return JSON.parse(text.slice(start, i));
      }
      i += text[i] === "\\" ? 2 : 1;
    }
    return fail("unterminated string");
  };
  const number = /-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/y;
  const items = (close, item) => {
    i++;
    ws();
    if (text[i] === close) {
      i++;
      return;
    }
    for (;;) {
      item();
      ws();
      if (text[i] === close) {
        i++;
        return;
      }
      expect(",");
    }
  };
  const value = () => {
    ws();
    const start = i;
    const node = (kind, v) => ({ kind, v, raw: text.slice(start, i) });
    const c = text[i];
    if (c === "{") {
      const members = new Map();
      items("}", () => {
        ws();
        const key = string();
        if (members.has(key)) fail("a key twice");
        ws();
        expect(":");
        members.set(key, value());
      });
      return node("object", Object.fromEntries(members));
    }
    if (c === "[") {
      const elements = [];
      items("]", () => elements.push(value()));
      return node("array", elements);
    }
    if (c === '"') {
      const v = string();
      return node("string", v);
    }
    for (const word of ["true", "false", "null"]) {
      if (text.startsWith(word, i)) {
        i += word.length;
        return node(word === "null" ? "null" : "boolean", word === "true");
      }
    }
    number.lastIndex = i;
    const m = number.exec(text);
    if (!m) return fail("unexpected character");
    i += m[0].length;
    return node("number", m[0]);
  };
  try {
    const top = value();
    ws();
    if (i !== text.length) fail("trailing characters");
    return right(top);
  } catch (e) {
    return left(e.message);
  }
};

export const exactRaw = (x) => x.raw;

export const exactStringImpl = (nothing) => (just) => (x) =>
  x.kind === "string" ? just(x.v) : nothing;

export const exactObjectImpl = (nothing) => (just) => (x) =>
  x.kind === "object" ? just(x.v) : nothing;

export const exactArrayImpl = (nothing) => (just) => (x) =>
  x.kind === "array" ? just(x.v) : nothing;

// The decimal digits of a number that is a whole, non-negative one.
export const exactDigitsImpl = (nothing) => (just) => (x) => {
  if (x.kind !== "number") return nothing;
  const m = /^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(x.v);
  const [, sign, whole, fraction = "", exponent = "0"] = m;
  let digits = whole + fraction;
  const shift = Number(exponent) - fraction.length;
  if (shift > 1024) return nothing;
  if (shift >= 0) digits += "0".repeat(shift);
  else {
    const cut = Math.max(digits.length + shift, 0);
    if (/[^0]/.test(digits.slice(cut))) return nothing;
    digits = digits.slice(0, cut);
  }
  digits = digits.replace(/^0+/, "") || "0";
  if (sign === "-" && digits !== "0") return nothing;
  return just(digits);
};

export const valueExact = (x) => JSON.parse(x.raw);

const codePoints = (s) => Array.from(s, (c) => c.codePointAt(0));

const byCodePoint = (a, b) => {
  const x = codePoints(a);
  const y = codePoints(b);
  for (let k = 0; k < Math.min(x.length, y.length); k++)
    if (x[k] !== y[k]) return x[k] - y[k];
  return x.length - y.length;
};

const short = { '"': '\\"', "\\": "\\\\", "\n": "\\n", "\r": "\\r", "\t": "\\t" };

const writeString = (s) =>
  '"' +
  s.replace(
    /["\\\u0000-\u001f]/g,
    (c) => short[c] ?? "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0"),
  ) +
  '"';

// Whole numbers in full; a fraction between 0.1 and 10^7 as it is, and any
// other one as d.ddde<exponent>.
const writeNumber = (n) => {
  if (!Number.isFinite(n)) return "null";
  if (Number.isInteger(n)) return BigInt(n).toString();
  const size = Math.abs(n);
  if (size >= 0.1 && size < 1e7) return String(n);
  const [mantissa, exponent] = n.toExponential().split("e");
  const point = mantissa.includes(".") ? mantissa : mantissa + ".0";
  return point + "e" + String(Number(exponent));
};

export const canonical = (json) => {
  if (json === null) return "null";
  if (typeof json === "boolean") return String(json);
  if (typeof json === "number") return writeNumber(json);
  if (typeof json === "bigint") return json.toString();
  if (typeof json === "string") return writeString(json);
  if (Array.isArray(json)) return "[" + json.map(canonical).join(",") + "]";
  return (
    "{" +
    Object.keys(json)
      .sort(byCodePoint)
      .map((k) => writeString(k) + ":" + canonical(json[k]))
      .join(",") +
    "}"
  );
};

// Only whole numbers, no longer than Python reads (4300 digits), and texts
// without a backspace or a form feed.
export const plain = (text) => {
  const bare = text.replace(/"(?:[^"\\]|\\.)*"/g, '""');
  const escapes = text.match(/\\(?:u[0-9a-f]{4}|.)/g) ?? [];
  return !/\d[.e]|\d{4301}/.test(bare) && !escapes.some((e) => e === "\\u0008" || e === "\\u000c");
};
