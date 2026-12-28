// The values both implementations of the recipe read, from the test folder
// of the server.
import { readFileSync } from "node:fs";
import { ml_kem768 } from "@noble/post-quantum/ml-kem.js";

const read = (name) =>
  JSON.parse(
    readFileSync(new URL(`../../../test/vectors/${name}`, import.meta.url), "utf8"),
  );
const bytes = (hex) => Uint8Array.from(Buffer.from(hex, "hex"));
const hex = (b) => Buffer.from(b).toString("hex");

// One entry per case of the published values of FIPS 203
export const mlKemImpl = () => {
  const file = read("ml-kem-768.json");
  const same = (name, c, got) => ({ label: `${name} ${c.tcId}`, got, want: true });
  return [
    ...file.keyGen.map((c) => {
      const made = ml_kem768.keygen(bytes(c.d + c.z));
      return same("keyGen", c, hex(made.publicKey) === c.ek);
    }),
    ...file.encapsulate.map((c) => {
      const made = ml_kem768.encapsulate(bytes(c.ek), bytes(c.m));
      return same("encapsulate", c, hex(made.cipherText) === c.c && hex(made.sharedSecret) === c.k);
    }),
    ...file.decapsulate.map((c) =>
      same("decapsulate", c, hex(ml_kem768.decapsulate(bytes(c.c), bytes(c.dk))) === c.k),
    ),
    ...file.encapsulationKeyCheck.map((c) => {
      let taken = true;
      try {
        ml_kem768.encapsulate(bytes(c.ek), new Uint8Array(32));
      } catch {
        taken = false;
      }
      return same("encapsulationKeyCheck", c, taken === c.valid);
    }),
  ];
};

export const keyChecksImpl = () =>
  read("ml-kem-768.json").encapsulationKeyCheck.map((c) => ({
    ek: bytes(c.ek),
    valid: c.valid,
  }));

export const copiesImpl = () =>
  read("copies.json").copies.map((c) => ({
    place: { group: c.group, head: c.head },
    member: c.member,
    key: bytes(c.key),
    seed: bytes(c.seed),
    signing: bytes(c.signing),
    quantum: bytes(c.quantum),
    copy: bytes(c.copy),
  }));

// A signed history and the actions it refuses, each event in its wire form.
export const refusalsImpl = () => {
  const file = read("refusals.json");
  const wire = (e) => JSON.stringify(e);
  return {
    group: file.group,
    events: [...file.inceptions, ...file.history].map(wire),
    cases: file.cases.map((c) => ({
      label: c.label,
      refused: c.refused,
      action: wire(c.action),
    })),
  };
};

export const base64Url = (b) => Buffer.from(b).toString("base64url");
