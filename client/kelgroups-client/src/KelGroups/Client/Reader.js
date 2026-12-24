export const hostOf = (base) => () =>
  new URL(base, globalThis.location && globalThis.location.href).host;
