// Tests of the models that the pages of the chapter calculate: node --test graphs/creep-band.test.js
const test = require("node:test"), assert = require("node:assert");
const { solve } = require("../lib/solve"), { load, results, settings, near } = require("../lib/testing");
const M = load("creep-band.js"), range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i);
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
  for (const r of results(7)["three fibres"]) {
    near((1 + M.steadyExtra(r.k, r.exponent)) ** r.exponent, r["creep rate over that of the fast run"], 1e-9, `n ${r.exponent}, k ${r.k}`);
    const c = M.creep(M.FREE, [1, 1, 1], (i, s) => (i === 2 ? r.k : 1) * M.power(s, r.exponent), [0, 40, 50]);
    near((c[2][0] - c[1][0]) / 10, r["creep rate over that of the fast run"], 1e-3, `n ${r.exponent}, k ${r.k}`);
  }
});

test("the gap of the graph is the largest product over the whole band, also outside the axes", () => {
  const positions = settings(M.figures["band-gap"]).concat([[1.2, 0.7, 1.5, 3], [1.5, 2.5, 3, 1], [0.3, 2.5, 3, 1], [1.5, 2.5, 1.5, 1], [0.9, 0.4, 2.2, 2]].map(([s, r, F, n]) => ({ s, r, F, n })));
  for (const { s, r, F, n } of positions) {
    let most = 0; // on a lower curve the product is negative above the stress (F r)^(1/n) <= 7.5, so that a search up to 20 cannot cut it off
    for (const f of [1 / F, 1, F]) for (let i = 0; i <= 40000; i++) { const x = (20 * i) / 40000; most = Math.max(most, (s - x) * (f * x ** n - r)); }
    const [v, x, y] = M.widest(s, r, n, F);
    assert.ok(v >= most - 1e-9 - 1e-6 * most && v <= most * 1.001 + 1e-6, `s ${s} r ${r} F ${F} n ${n}: ${v} and ${most}`);
    near((s - x) * (y - r), v, 1e-9);
    assert.ok(y >= (x ** n / F) * (1 - 1e-9) && y <= F * x ** n * (1 + 1e-9), "the pair lies in the band");
  }
});

test("the curves of the page lie below their bounds at every position of the controls", () => {
  for (const { F, T, n, q } of [...settings(M.figures["band-factor"]), ...[1.05, 1.25, 1.75].flatMap((F) => settings(M.figures["band-factor"]).map((v) => ({ ...v, F })))]) {
    const damage = q === "damage", b = M.bounds(F, +n, T, damage), lowest = Math.min(...b.chosen.map((p) => p[1]), ...b.plain.map((p) => p[1]));
    assert.ok(lowest >= (b.largest / b.middle) * (1 - 2e-5), `F ${F} T ${T} n ${n} damage ${damage}: ${lowest} and ${b.largest / b.middle}`);
  }
  for (const { Z, n } of settings(M.figures["band-residual"])) for (const x of M.spaced(1e-3, 1e5, 60)) assert.ok(M.energyBound(x, n, Z) >= M.relaxing(x, n, Z));
});

test("the two solutions bound the creep strain of every material of the page", () => {
  const times = range(0, 24).map((i) => 2 * (i / 24) ** 2);
  for (const { F, n } of settings(M.figures["band-bars"])) {
    const lo = M.barRun(F, n, (f) => 1 / f, times), hi = M.barRun(F, n, (f) => f, times);
    for (const f of Object.values(M.MATERIAL)) M.barRun(F, n, f, times).forEach((c, j) => {
      c.forEach((x, i) => assert.ok(x >= lo[j][i] - 1e-5 && x <= hi[j][i] + 1e-5, `F ${F} n ${n}`));
      const s = M.THREE.stress(M.BARS, c)[0];
      assert.ok(s >= 0 && s <= 3, `the stress ${s} lies within the axis`);
    });
  }
});

test("the mean creep strain under a steady load lies below the bound from the uniform stress", () => {
  const times = [0, ...M.spaced(1e-4, 3, 30)];
  for (const { s, n, F } of settings(M.figures["band-steady"])) for (const f of [[F, F], [F, 1 / F], [1 / F, F], [1, 1]]) {
    const el = [1 + s, 1 - s], path = solve((t, y) => { const r = M.PAIR.stress(el, y).map((x, i) => f[i] * M.power(x, n)); return [...r, ...r.map(Math.abs)]; }, [0, 0, 0, 0], times, { small: 1e-4 });
    path.forEach((y, i) => assert.ok((y[2] + y[3]) / 2 <= F * times[i] + (n * s * s) / 2 + 1e-5, `s ${s} n ${n} F ${F}`));
  }
});

test("the stress of bar 1 leaves the range of the two stresses if the other bars lie at the other limit of the band", () => {
  const times = range(0, 48).map((i) => 2 * (i / 48) ** 2), stress = (F, n, f) => M.barRun(F, n, f, times).map((c) => M.THREE.stress(M.BARS, c)[0]);
  for (const F of [1.1, 1.5, 2, 4]) for (const n of [1, 2, 4, 8]) for (const m of ["first", "others"]) {
    const [lo, hi, s] = [stress(F, n, (f) => 1 / f), stress(F, n, (f) => f), stress(F, n, M.MATERIAL[m])];
    assert.ok(s.some((v, i) => v > Math.max(lo[i], hi[i]) + 1e-4 || v < Math.min(lo[i], hi[i]) - 1e-4), `F ${F} n ${n} ${m}`);
  }
});

test("the numbers of the text on the influence of the scatter", () => {
  // creep strain over the largest one, at the time x in units of Z tred: the stress has fallen by this share
  const share = (x, n) => M.relaxing(x, n, 1), ratio = (fallen, n) => { const x = ((1 - fallen) ** (1 - n) - 1) / (n - 1); near(share(x, n), fallen, 1e-9); return share(2 * x, n) / share(x / 2, n); };
  for (const [n, fallen, printed] of [[6, 1e-6, 4], [6, 0.2, 2.1], [6, 0.5, 1.3], [6, 0.7, 1.1], [2, 0.5, 2.0]]) assert.ok(Math.abs(ratio(fallen, n) - printed) < 0.05, `n ${n}, ${fallen}: ${ratio(fallen, n)}`);
  // two bars without a load: after complete relaxation the creep strains remove the misfit 2 in proportion to the creep rates
  const ends = (k1, k2) => M.creep(M.PAIR, [1, -1], (i, s) => (i ? k2 : k1) * s, [0, 60])[1];
  for (const [k1, k2, c1, c2] of [[2, 0.5, 1.6, -0.4], [2, 2, 1, -1]]) { const c = ends(k1, k2); close(c[0], c1, 1e-4); close(c[1], c2, 1e-4); }
});

test("the energy between two histories falls if the creep rate depends on the stress only", () => {
  for (const { E, n } of settings(M.figures["band-histories"])) {
    const { times, A, B } = M.pairOf(E, n, "stress"), e = times.map((t, i) => M.difference(E, t, B[i][0] - A[i][0]));
    e.slice(1).forEach((x, i) => assert.ok(x <= e[i] * (1 + 1e-6) + 1e-9));
    const s = M.pairOf(E, n, "strain"), d = s.times.map((t, i) => M.difference(E, t, s.B[i][0] - s.A[i][0]));
    assert.equal(d[0], 0);
    assert.ok(Math.max(...d) > 1e-4 && Math.max(...d) < 0.04, `E ${E} n ${n}: ${Math.max(...d)}`);
  }
});

test("every figure has a legend, values and a caption at the ends of its controls", () => {
  for (const [name, f] of Object.entries(M.figures)) for (const v of settings(f)) {
    const printed = JSON.stringify([f.legend(v), f.values?.(v), f.caption(v)]);
    assert.ok(!/NaN|undefined|Infinity|null/.test(printed), `${name} ${JSON.stringify(v)}: ${printed}`);
  }
});
