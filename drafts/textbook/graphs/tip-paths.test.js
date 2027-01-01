// Tests of the models in graphs/tip-paths.js.
const test = require("node:test"), assert = require("node:assert");
const { load, settings, near } = require("../lib/testing");
const { figures, ...model } = load("tip-paths.js");

test("the assumed flux meets the conditions of the statement and keeps its bound and its limit", () => {
  for (const { F, r } of settings(figures["flux-limit"])) {
    const f = model.flux(F), M = 1 - F, list = Array.from({ length: 1000 }, (_, i) => ((i + 1) / 1001) ** 3);
    assert.ok(r < model.OUTER, "inner circle");
    for (let i = 1; i < list.length; i++) assert.ok(f(list[i]) >= f(list[i - 1]), "does not increase towards the tip");
    assert.ok(f(list[list.length - 1]) - f(list[0]) <= M, "difference"); for (const q of list) assert.ok(f(q) >= model.bound(F), "bound");
    assert.ok(Math.abs(f(1e-14) - F) < 1e-6, "limit");
  }
});

test("the envelope does not increase, is nowhere below the stress and touches it", () => {
  for (const { h } of settings(figures["envelope-of-stress"])) {
    const f = model.largest(h), top = model.envelope(f, model.distances);
    top.forEach(([r, v], i) => { assert.ok(v >= f(r), "above"); if (i) assert.ok(v <= top[i - 1][1], "does not increase"); });
    for (let i = 0; i + 1 < top.length; i++) if (top[i][1] > top[i + 1][1]) near(top[i][1], f(top[i][0]), 1e-12, "smallest: a step is a value of the stress");
    if (h === 0) top.forEach(([r, v]) => near(v, f(r), 1e-12, "no peaks"));
  }
});

test("the integral of the assumed power over the disc is finite below the printed exponent only", () => {
  const ring = (n, k) => { const q = 2 - (n + 1) * model.POWER; return q === 0 ? Math.LN10 : (10 ** (-k * q) - 10 ** (-(k + 1) * q)) / q; }; // from 10^-(k+1) to 10^-k
  for (const n of [3, 4, 4.9]) assert.ok(ring(n, 50) < ring(n, 0), `finite for ${n}`);
  for (const n of [5, 5.1, 8]) assert.ok(ring(n, 50) >= ring(n, 0), `not finite for ${n}`);
  near(model.HIGHEST, 5, 1e-12, "highest exponent");
});
