// Tests of the models that the pages of the chapter calculate: node --test graphs/creep-band.test.js
const test = require("node:test"), assert = require("node:assert"), fs = require("fs"), path = require("path");
const range = (a, b, k = 1) => Array.from({ length: Math.floor((b - a) / k + 1e-9) + 1 }, (_, i) => a + i * k);
globalThis.Book = { figure() {}, num: String, ticks() {}, decades() {}, range, ...require("../lib/solve.js") };
const M = require("./creep-band.js");
const close = (a, b, tol, text) => assert.ok(Math.abs(a - b) <= tol * Math.max(1, Math.abs(b)), `${text ?? ""} ${a} and ${b}`);

test("the bound is exact for one bar under a steady stress and a band around a linear law", () => {
  const bar = M.structure([1], [[1]]), T = 2, times = range(0, 8).map((i) => (T * i) / 8);
  for (const F of [1.2, 1.5, 2]) for (const k of [(F - 1) / (F + 1), 0.7]) close(M.trialBound(bar, [1], [[1]], 0, k, 1, F, [F], times), 1 + F * T, 1e-6, `F ${F}, k ${k}`);
  for (const F of [1.2, 2]) close(M.trialBound(bar, [1], [[1]], 0, 0.6, 1, F, [F], times, { damage: true }), F * T, 1e-6);
});

test("the three fibres follow the closed solution for the exponent 1", () => {
  for (const k of [0, 0.5, 0.9]) {
    const c = M.creep(M.FREE, [1, 1, 1], (i, s) => (i === 2 ? k : 1) * s, [0, 0.5, 3]), x = (1 - k) / (5 + k);
    [0.5, 3].forEach((t, j) => close(c[j + 1][0], t + x * (t - (6 / (5 + k)) * (1 - Math.exp((-(5 + k) * t) / 6))), 1e-5));
  }
});

test("the fibres reach the stored steady state for every exponent", () => {
  const stored = JSON.parse(fs.readFileSync(path.join(__dirname, "../../../series/papers/part-7-bounding-creep-data/paper/results.json")))["three fibres"];
  for (const r of stored) {
    close((1 + M.steadyExtra(r.k, r.exponent)) ** r.exponent, r["creep rate over that of the fast run"], 1e-9);
    const c = M.creep(M.FREE, [1, 1, 1], (i, s) => (i === 2 ? r.k : 1) * M.power(s, r.exponent), [0, 40, 50]);
    close((c[2][0] - c[1][0]) / 10, r["creep rate over that of the fast run"], 1e-3, `n ${r.exponent}, k ${r.k}`);
  }
});

test("the curves of the page lie below their bounds at every position of the controls", () => {
  for (const F of [1, 1.05, 1.25, 1.5, 1.75, 2]) for (const T of [0.2, 1, 3]) for (const n of [1, 3, 5]) for (const damage of [false, true]) {
    const b = M.bounds(F, n, T, damage), lowest = Math.min(...b.chosen.map((p) => p[1]), ...b.plain.map((p) => p[1]));
    assert.ok(lowest >= (b.largest / b.middle) * (1 - 2e-5), `F ${F} T ${T} n ${n} damage ${damage}: ${lowest} and ${b.largest / b.middle}`);
  }
  for (const Z of [1, 2, 6]) for (const n of [2, 6, 10]) for (const x of M.spaced(1e-3, 1e5, 60)) assert.ok(M.energyBound(x, n, Z) >= M.relaxing(x, n, Z));
});

test("the two solutions bound the creep strain of every material of the page", () => {
  const times = range(0, 24).map((i) => 2 * (i / 24) ** 2);
  for (const F of [1, 2, 4]) for (const n of [1, 4, 8]) {
    const lo = M.barRun(F, n, (f) => 1 / f, times), hi = M.barRun(F, n, (f) => f, times);
    for (const f of Object.values(M.MATERIAL)) M.barRun(F, n, f, times).forEach((c, j) => c.forEach((x, i) => assert.ok(x >= lo[j][i] - 1e-5 && x <= hi[j][i] + 1e-5, `F ${F} n ${n}`)));
  }
});

test("the mean creep strain under a steady load lies below the bound from the uniform stress", () => {
  const times = [0, ...M.spaced(1e-4, 3, 30)];
  for (const s of [0, 0.9, 1.5]) for (const n of [1, 5, 8]) for (const F of [1, 3]) for (const f of [[F, F], [F, 1 / F], [1 / F, F], [1, 1]]) {
    const el = [1 + s, 1 - s], path = Book.solve((t, y) => { const r = M.PAIR.stress(el, y).map((x, i) => f[i] * M.power(x, n)); return [...r, ...r.map(Math.abs)]; }, [0, 0, 0, 0], times, { small: 1e-4 });
    path.forEach((y, i) => assert.ok((y[2] + y[3]) / 2 <= F * times[i] + (n * s * s) / 2 + 1e-5, `s ${s} n ${n} F ${F}`));
  }
});

test("the energy between two histories falls if the creep rate depends on the stress only", () => {
  for (const E of [1, 2, 3]) for (const n of [1, 3, 8]) {
    const { times, A, B } = M.pairOf(E, n, "stress"), e = times.map((t, i) => M.difference(E, t, B[i][0] - A[i][0]));
    e.slice(1).forEach((x, i) => assert.ok(x <= e[i] * (1 + 1e-6) + 1e-9));
    const s = M.pairOf(E, n, "strain"), d = s.times.map((t, i) => M.difference(E, t, s.B[i][0] - s.A[i][0]));
    assert.equal(d[0], 0);
    assert.ok(Math.max(...d) > 1e-4 && Math.max(...d) < 0.04, `E ${E} n ${n}: ${Math.max(...d)}`);
  }
});
