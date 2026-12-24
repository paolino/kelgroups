const request = (url, opts, extra, onError, onSuccess) => {
  fetch(url, {
    method: opts.method,
    headers: { "Content-Type": "application/json", ...extra },
    body: opts.body === "" ? undefined : opts.body,
  })
    .then(async (r) => {
      const body = await r.text();
      onSuccess({ status: r.status, body })();
    })
    .catch((e) => {
      onError(e)();
    });
};

export const fetchImpl = (url) => (opts) => (onError) => (onSuccess) => () => {
  request(url, opts, {}, onError, onSuccess);
  return () => {};
};

export const fetchBearerImpl =
  (session) => (url) => (opts) => (onError) => (onSuccess) => () => {
    request(url, opts, { Authorization: `Bearer ${session}` }, onError, onSuccess);
    return () => {};
  };
