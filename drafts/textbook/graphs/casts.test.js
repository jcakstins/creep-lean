// Tests of the models that the pages of the chapter calculate: node --test graphs/casts.test.js
const test = require("node:test"), assert = require("node:assert");
const { solve } = require("../lib/solve"), { load, results, settings, near } = require("../lib/testing");
const C = load("casts.js"), R = results(9), NAME = { bar: "constant stress", tube: "tube wall", plate: "plate with a hole", held: "held bar" };
const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i), times = [0.01, 0.1, 1, 10];
const close = (a, b, tol, text) => assert.ok(Math.abs(a - b) <= tol, `${text ?? ""} ${a} and ${b}`);

test("the damage and the weight of life are those of the stored calculations", () => {
  for (const [key, name] of Object.entries(NAME)) {
    const c = R.components[name];
    c["relative times"].forEach((t, i) => {
      if (t < 0.009) return;
      near(C.damage[key](t), c.history[i], 2e-3, `${name}, damage at ${t}`);
      close(C.weight[key](t), c.weights[i], 2e-3, `${name}, weight at ${t}`);
    });
  }
});

test("the scatter of the casts follows from the damage curves and the measured ratios", () => {
  near(C.SD.life, R.casts["deviation of life"], 1e-4, "life");
  near(C.SD.ductility, R.casts["deviation of ductility"], 1e-4, "ductility");
  close(C.MEASURED, R.casts.correlation, 1e-4);
  near(C.leastWeight(C.MEASURED), R.casts["least scatter"]["weight of life"], 1e-3, "least weight");
  near(C.powerScatter(C.leastWeight(C.MEASURED), C.MEASURED), R.casts["least scatter"].deviation, 1e-3, "least scatter");
  for (const key of ["bar", "held"]) for (const r of R["scatter of casts"][NAME[key]]) {
    const found = C.deviation(C.DATA.casts.map(([k, v]) => Math.log(C.ofCast(C.damage[key], r["relative time"], k, k * v))));
    near(found, r.deviation, 2e-3, `${key} at ${r["relative time"]}`);
    near(C.powerScatter(r["weight of life"], C.MEASURED), r["from the weights"], 2e-3, key);
    assert.ok(found <= C.LIMIT);
  }
});

test("the relaxed stress is the solution of the equation of the held bar, and the damage its integral", () => {
  for (const { S, n, q } of settings(C.figures["casts-held"])) {
    const m = q * n, h = C.held(n, m), T = [0, 0.1, 1, 20], f = S ** -n;
    const path = solve((t, [s]) => [-f * s ** n, s ** m * S ** -m], [1, 0], T);
    path.slice(1).forEach(([s, d], i) => { near(h.stress(f * T[i + 1]), s, 1e-5, `stress n ${n}`); near(C.ofStrength(h.damage, T[i + 1], S, n, m), d, 1e-5, `damage n ${n} S ${S}`); });
  }
});

test("the damage of every cast lies in the range of Theorem 1, except where the damage rate rises", () => {
  for (const v of settings(C.figures["casts-scaling"])) {
    const { cast, low, high } = C.placed(v);
    if (v.c !== "rising") assert.ok(cast >= low * (1 - 1e-4) && cast <= high * (1 + 1e-4), JSON.stringify(v));
  }
  const { cast, high } = C.placed({ k: 0.5, y: 0.8, c: "rising" });
  assert.ok(cast > high);
});

test("a cast fails only outside the two limits of strength, and the sensitivity is the slope", () => {
  for (const { d, c, t } of settings(C.figures["casts-strength"])) for (const S of range(0, 80).map((i) => 0.7 + 0.01 * i)) {
    const D = (d * C.ofStrength(C.damage[c], +t, S)) / C.damage[c](+t);
    if (D >= 1) assert.ok(S <= C.WEAK(d) * (1 + 1e-4) || S >= C.STRONG(d) * (1 - 1e-4), `${c} ${t} ${d} ${S}`);
  }
  for (const c of ["bar", "held"]) for (const t of times) {
    const at = (S) => Math.log(C.ofStrength(C.damage[c], t, S)), e = 1e-4;
    close((at(Math.exp(e)) - at(Math.exp(-e))) / (2 * e), C.N * (1 - C.weight[c](t)) - C.M, 1e-5, c);
  }
});

test("an untested cast exceeds the limit no more often than its rank allows", () => {
  for (const { m, j, k } of settings(C.figures["casts-ranks"])) {
    const p = j / (m + 1), found = C.groups(m, j, k).filter((g) => g.above).length / C.GROUPS;
    assert.ok(found <= p + 3.5 * Math.sqrt((p * (1 - p)) / C.GROUPS), `${k}: ${found} and ${p}`);
  }
  assert.equal(C.needed((m) => 0.95 ** m, 0.05), 59);
  assert.equal(C.needed((m) => 1 / (m + 1), 0.05), 19);
});

test("the normal distribution and its inverse", () => {
  for (const [z, p] of [[0, 0.5], [1, 0.8413447], [-2, 0.0227501], [-3.5, 2.32629e-4]]) { near(C.PHI(z), p, 1e-5, `z ${z}`); close(C.inverse(p), z, 1e-4); }
});

test("the least favourable dependence reaches the lowest sum, and no dependence exceeds it", () => {
  for (const v of settings(C.figures["casts-pairing"])) {
    const { p } = C.worst(v), cells = range(0, 3999).map((i) => (i + 0.5) / 4000), share = (f) => cells.filter((u) => f(u) <= C.edge(u, v) + 1e-6).length / 4000;
    for (const kind of ["worst", "turned"]) close(share((u) => C.PAIR[kind](u, p)), p, 2e-3, `${kind} ${JSON.stringify(v)}`);
    for (const r of [-0.95, -0.5, 0, 0.5, 0.95]) assert.ok(C.linked(v, r) <= p + 1e-6, `${r} ${JSON.stringify(v)}`);
    assert.ok(share((u) => u) <= p + 2e-3);
  }
  for (const p of [0.01, 0.08, 0.4]) { close(C.rank((u) => C.PAIR.worst(u, p)), 1 - 6 * p * (1 - p), 2e-3); close(C.rank((u) => C.PAIR.turned(u, p)), 2 * p ** 3 - 1, 2e-3); }
});

test("the readings of a cast lie between the two limits if the mean damage rate does not increase, and not always otherwise", () => {
  let outside = 0;
  for (const v of settings(C.figures["casts-scaling"])) {
    const { cast, low, high } = C.placed(v);
    if (v.c === "rising") outside += cast > high * (1 + 1e-9) || cast < low * (1 - 1e-9);
    else assert.ok(cast >= low * (1 - 1e-6) && cast <= high * (1 + 1e-6), JSON.stringify(v));
  }
  assert.ok(outside > 0);
  for (const c of ["bar", "held", "tube", "plate"]) for (const x of C.spaced(0.01, 2.5, 60)) { const q = C.damage[c](x) / C.damage[c](1); assert.ok(q >= Math.min(1, x) * (1 - 1e-6) && q <= Math.max(1, x) * (1 + 1e-6), `${c} ${x}`); }
});

test("the weight of life is the slope of the damage in logarithmic coordinates", () => {
  for (const c of ["bar", "held", "tube", "plate"]) for (const t of C.spaced(0.02, 8, 12)) {
    const h = 1.12, slope = Math.log(C.damage[c](t * h) / C.damage[c](t / h)) / Math.log(h * h);
    close(slope, C.weight[c](t), 0.02, `${c} ${t}`);
  }
});

test("a strength displaces both laws along the stress axis, and one curve of life against creep rate remains", () => {
  for (const S of [0.75, 1, 1.3]) for (const x of [80, 200]) { near(C.LAW.rate(x / S) / C.LAW.rate(x), S ** -C.N, 1e-9); near(C.LAW.life(x / S) / C.LAW.life(x), S ** C.M, 1e-9); }
  const on = (S, f, rate) => { const x = S * 130 * (rate / C.LAW.rate(130)) ** (1 / C.N); near(C.LAW.rate(x / S), rate, 1e-9); return f * C.LAW.life(x / S); };
  for (const rate of [1e-6, 1e-3]) { near(on(0.85, 1, rate), on(1.2, 1, rate), 1e-9); assert.ok(on(0.85, 2.2, rate) > 2 * on(1.2, 0.5, rate)); }
  near(C.hours("tube", 1.3) / C.hours("tube", 1), 1.3 ** (1 - C.N), 1e-9);
});

test("the steps of the constructed population reach the best level from below", () => {
  for (const { m, c } of settings(C.figures["casts-staircase"])) {
    const p = C.alone(c, m), best = 1 / (m + 1);
    assert.ok(p <= best && p >= best - 1 / c, `${m} ${c}: ${p}`);
  }
  near(C.alone(2, 1), 0.25, 1e-9); near(C.alone(3, 2), 5 / 27, 1e-9);
  close(C.alone(20000, 19), 0.05, 1e-4);
});

test("no component of a cast lies above the factor of the cast", () => {
  for (const { k, y } of settings(C.figures["casts-components"])) for (const c of C.ROWS) {
    const q = C.ratio(c, k, y);
    assert.ok(q <= Math.max(1 / k, 1 / y) * (1 + 1e-6) && q >= Math.min(1 / k, 1 / y) * (1 - 1e-6) && q >= 0.25 && q <= 4, `${c} ${k} ${y}: ${q}`);
  }
  near(C.ratio("bar", 0.5, 1.3), 2, 1e-9);
});

test("the score is the width of the narrowest band that contains the law", () => {
  for (const [a, n] of [...C.LAWS, [0.5, 4], [2, 10], [1.2, 8.5]]) {
    const ratios = C.spaced(C.RANGE[0], C.RANGE[1], 200).map((x) => a * x ** (n - C.FORM)), need = Math.max(...ratios.map((r) => Math.max(r, 1 / r)));
    near(C.score([a, n]), need, 1e-9); assert.ok(need < 10, "inside the axes");
  }
  assert.ok(C.LAWS.every((l) => C.score(l) <= C.WIDTH));
});

test("every strain level bounds the probability of failure for every dependence", () => {
  for (const { c, x } of settings(C.figures["casts-tails"])) {
    const v = { c, ...C.SPREAD }, sum = C.risk(Math.log(x), v), { p } = C.worst(v);
    assert.ok(sum >= p - 1e-7, `${c} ${x}`);
    for (const r of [-0.99, -0.5, 0, 0.5, 0.99]) assert.ok(C.linked(v, r) <= sum + 1e-6, `${c} ${x} ${r}`);
  }
});

test("every figure has a legend, values and a caption at the ends of its controls", () => {
  for (const [name, f] of Object.entries(C.figures)) for (const v of settings(f)) {
    const printed = JSON.stringify([f.legend(v), f.values?.(v) ?? [], f.caption(v)]);
    assert.ok(!/NaN|undefined|Infinity|null/.test(printed), `${name} ${JSON.stringify(v)}: ${printed}`);
  }
});

test("the numbers that the pages state beside the tables hold", () => {
  const off = Object.values(R["scatter of casts"]).flat().map((r) => Math.abs(r["from the weights"] / r.deviation - 1));
  assert.ok(Math.max(...off) < 0.3 && Math.max(...off) > 0.28);
  const holds = R.tests.holds, place = holds.map((h) => [Math.min(h["ratio of lives"], h["ratio of ductilities"]), h["damage ratio"], Math.max(h["ratio of lives"], h["ratio of ductilities"])]);
  assert.deepEqual([holds.length, holds.filter((h) => h["damage ratio"] > 1).length, place.filter(([a, x, b]) => a <= x && x <= b).length, place.filter(([, x, b]) => x > b).length, holds.filter((h) => h.agrees).length], [9, 9, 5, 4, 9]);
  for (const h of holds) assert.equal(h["ratio of lives"] > 1 && h["ratio of ductilities"] < 1, h.cast !== "807", h.cast); // a governing life gives cast 796 the higher damage except against cast 807
  near(1 / holds.find((h) => h.cast === "807")["ratio of lives"], 3.1, 0.01);
  for (const h of holds) assert.equal(h.to === null, h["share without damage"] >= 0.025, `upper end, ${h.cast}`);
  near(holds.find((h) => h.cast === "807" && h.hold === 60)["share without damage"], 0.024, 0.02);
  near(R["drawn casts"]["excluded as too fast"], 3e-5, 0.1);
  const correlation = (p) => 1 - 6 * p * (1 - p); // of the dependence constructed in the proof of Theorem 1
  for (let p = 0; p <= 0.21; p += 0.01) assert.ok(correlation(p) > 0); assert.ok(correlation(0.285) < 0);
});

test("a completely relaxed bar compares the ductilities only if they do not depend on the stress", () => {
  const h = C.held(9.703, 7.555), last = 1 - 7.555 / 8.703, [k, y] = [8.99, 0.9], ratio = (t) => C.ofCast(h.damage, t, k, y) / h.damage(t);
  near(ratio(1e30), k ** -last * y ** (last - 1), 1e-3); assert.ok(ratio(1e30) < 0.83 && 1 / y > 1.1);
});
