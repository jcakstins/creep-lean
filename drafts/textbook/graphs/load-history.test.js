// The models of graphs/load-history.js against the stored results of the study, closed forms and the bounds that the graphs draw.
const test = require("node:test"), assert = require("node:assert");
const { load, results, settings, near } = require("../lib/testing");
const { graded, loads, speed, STEEL, D, Q, driving, master, worst, relaxed, dwellLoad, bound, growth, resistance, depthAfter, grown, sequence, history, rates, added, between, weight, share, curve, assess, critical, pass, arrested, length, figures } = load("load-history.js");
const study = results(6), powers = (a, b, k) => Array.from({ length: k + 1 }, (_, i) => 10 ** (a + ((b - a) * i) / k));

test("greatest growth load with Norton creep is that of the study", () => {
  for (const { n, ratio, value } of study.dwell.worst) {
    near(worst(n, Q), ratio, 1e-5, `ratio for ${n}`);
    near(master(worst(n, Q), n, Q), value, 1e-8, `value for ${n}`);
  }
});

test("computed dwells with primary and with secondary creep are those of the study", () => {
  for (const r of study.dwell.rows) {
    const d = { ...STEEL, s0: 300, Z: r.follow_up }, unit = (300 ** 2 / d.E) ** Q * r.hours ** (1 - Q), end = history(d, rates.norton(1), r.hours).at(-1), full = history(d, rates.primary(1), r.hours).at(-1);
    near(end[1] / 300, r.secondary_relaxed_to, 1e-4, `stress, ${JSON.stringify(r)}`);
    near(end[2] / unit, r.secondary, 1e-3, "growth load");
    near(dwellLoad(d, r.hours) / unit, r.secondary, 1e-4, "growth load, closed form"); // the accuracy of the stored solution
    near(full[1] / 300, r.full_relaxed_to, 2e-2, "stress with primary creep");
    near(full[2] / unit, r.full, 2e-2, "growth load with primary creep");
  }
});

test("no dwell passes a bound", () => {
  for (const { law, k, t, Z } of settings(figures["dwell-growth"])) {
    const T = length(t), d = { ...STEEL, s0: 300, Z }, rows = history(d, rates[law](10 ** k), T);
    near(rows.at(-1)[0], T, 1e-3, "end of the dwell");
    for (const [time, s, l] of rows.slice(1)) assert.ok(l <= bound(d, time) * (1 - (s / 300) ** 2) ** Q * (1 + 1e-4), `${law} ${k} ${t} ${Z} at ${time}: ${l}`);
  }
  for (const { n, q } of settings(figures["growth-relaxation"])) for (const x of powers(-5, -1e-4, 200)) assert.ok(master(x, n, q) <= Math.min(master(worst(n, q), n, q), ((1 - x * x) / 2) ** q) * (1 + 1e-9), `${n} ${q} ${x}`);
});

test("integration of the growth in time gives the depth at which the resistance is the growth load", () => {
  for (const { s, top, bulk } of settings(figures["two-histories"])) {
    const m = { length: driving(STEEL.n), layer: 0.15, top: top / 100, bulk: bulk / 100 }, power = STEEL.A * s ** (STEEL.n + 1), q = sequence([320, 280, 240]);
    for (const [t, a] of grown(() => power, 0.02, m, [0, 3000], 40)) near(a, depthAfter(t * power ** Q, 0.02, m), 1e-3, `steady, ${t}`);
    for (const [t, a] of grown(q.power, 0.02, m, q.stops)) near(a, depthAfter(q.load(Math.min(t, 3000 - 1e-9)), 0.02, m), 1e-3, `dwells, ${t}`);
  }
});

test("the order of the dwells changes nothing at the end, and the resistance is the integral of 1/g", () => {
  near(sequence([320, 280, 240]).load(3000 - 1e-9), sequence([240, 280, 320]).load(3000 - 1e-9), 1e-9, "growth load");
  const m = { length: driving(STEEL.n), layer: 0.15, top: 0.01, bulk: 0.21 }, k = 20000;
  let sum = 0;
  for (let i = 0; i < k; i++) sum += (0.5 - 0.02) / k / growth(0.02 + ((i + 0.5) * (0.5 - 0.02)) / k, m);
  near(sum, resistance(0.02, 0.5, m), 1e-3, "resistance");
});

test("example of the page: growth of a crack of 0.25 mm in one dwell of 1000 h", () => {
  const R = driving(8.2) * 0.25e-3, R0 = driving(1) * 0.25e-3, unit = (300 ** 2 / STEEL.E) ** Q * 1000 ** (1 - Q), { any_law_mm, norton_mm, transient_mm } = study.dwell.example, grow = (part) => (3 * unit * part) / 0.21;
  near(grow((R / 2) ** Q), any_law_mm, 1e-6, "any creep law");
  near(grow(R ** Q * master(worst(8.2, Q), 8.2, Q)), norton_mm, 1e-6, "Norton creep");
  near(grow(R0 ** Q / ((1 - Q) * 9.2 ** Q)), transient_mm, 1e-6, "transient");
});

test("the sum is never below the interpolation", () => {
  for (const { n, r } of settings(figures["transient-sum"])) for (const e of powers(-4, 1, 100)) assert.ok(between(r * e, n) <= added(r * e, n) * (1 + 1e-9), `${n} ${r} ${e}`);
});

test("weight of an edge crack: mean 1, share of the layer as in the study and below the bound", () => {
  near(share(1), 1, 2e-3, "whole crack");
  for (const { depth_over_layer: x, share: value } of study.fracture.layer_share) near(share(1 / x), value, 0.02, `share at ${x}`);
  for (const u of powers(-3, -0.01, 60)) assert.ok(share(u) <= u, `share at ${u}`);
  for (let x = 0; x < 0.999; x += 0.001) assert.ok(x < 0.79 ? weight(x) < 1 : x < 0.795 || weight(x) > 1, `passes its mean once, between 0.79 and 0.795: ${x}`);
});

test("assessment: a layer never raises the critical depth, and the curve falls", () => {
  near(curve(1), study.fracture.curve_at_yield, 1e-9, "curve at 1");
  for (let l = 0.01; l <= 1; l += 0.01) assert.ok(curve(l) < curve(l - 0.01));
  for (const { stress, wall, j, M } of settings(figures["assessment-diagram"])) {
    for (const extra of [0, (M - 1) * 0.2]) { const [l, k] = assess(0.2, { wall, stress, tough: j, extra }); assert.ok(l < 1.4 && k < 1.2, `the path begins outside the axes: ${stress} ${wall} ${j} ${M}`); }
    const d = { wall, stress, tough: j, extra: 0 }, own = critical(d, 0.2), far = critical({ ...d, extra: (M - 1) * 0.2 }, 0.2);
    assert.ok(Number.isNaN(own) || far <= own + 1e-9, `${far} ${own}`);
    assert.ok(assess(0.3 * wall, d).every(Number.isFinite));
  }
});

test("beyond the layer K is at most its value at the edge up to (M - 1)² layer depths", () => {
  for (let M = 2; M <= 4; M += 0.1) for (let x = 1; x <= (M - 1) ** 2; x += 0.01) assert.ok(pass(x, M) <= 1 + 1e-9, `${M} ${x}`);
  near(relaxed({ ...STEEL, s0: 300, Z: 3 }, 0), 1, 1e-12, "start of a dwell");
});

test("growth loads for a ductility that depends on the depth follow the closed form, the bound and the mean", () => {
  const m = { length: driving(STEEL.n), layer: 1, top: 0.21, bulk: 0.21 }, depths = Array.from({ length: 161 }, (_, i) => 0.02 * 25 ** (i / 160));
  loads(() => 0.21, depths).forEach((l, i) => near(l, resistance(0.02, depths[i], m), 1e-9, `growth load to ${depths[i]}`));
  const actual = loads(graded, depths), fine = loads(graded, Array.from({ length: 2001 }, (_, i) => 0.02 * 25 ** (i / 2000)));
  near(actual.at(-1), fine.at(-1), 1e-3, "growth load with a finer division");
  for (const { k } of settings(figures["unknown-ductility"])) loads((x) => k * graded(x), depths).forEach((l, i) => assert.ok(l <= actual[i] * (1 + 1e-12), "a lower ductility needs no larger growth load"));
  for (let i = 1; i < depths.length; i++) assert.ok(graded(depths[i]) >= graded(depths[i - 1]) && graded(depths[i]) > 0.0099 && graded(depths[i]) < 0.2101, "ductility between 1 and 21 %");
});

test("the separated curves keep their distance, and the area below the path of a dwell is the creep work", () => {
  for (const { s } of settings(figures.separation)) for (const x of [0.06, 0.25, 0.42]) {
    const m = { length: driving(STEEL.n), layer: 0.15, top: 0.01, bulk: 0.21 }, at = (k) => speed(STEEL.A * k ** (STEEL.n + 1) * driving(STEEL.n) * x * 1e-3, D, x < 0.15 ? 0.01 : 0.21);
    near(at(s), growth(x, m) * (STEEL.A * s ** (STEEL.n + 1)) ** Q, 1e-9, "growth law and its separated form");
    near(at(s) / at(220), (s / 220) ** ((STEEL.n + 1) * Q), 1e-9, "ratio of the speeds");
  }
  for (const { Z, x } of settings(figures["creep-work"])) near(((300 + 300 * x) / 2) * ((Z * 300 * (1 - x)) / STEEL.E), (Z * 300 ** 2 * (1 - x * x)) / (2 * STEEL.E), 1e-9, "trapezium and creep work");
});

test("the greatest growth load with Norton creep lies inside the range of the relaxation ratio at all settings", () => {
  for (const { n, q } of settings(figures["growth-relaxation"])) {
    const x = worst(n, q), all = powers(-12, -1e-6, 400), most = Math.max(...all.map((v) => master(v, n, q)));
    assert.ok(x > 1e-12 && x < 1 - 1e-6, `ratio ${x} for ${[n, q]}`);
    assert.ok(master(x, n, q) >= most * (1 - 1e-9) && most >= master(x, n, q) * (1 - 1e-2), "greatest value");
  }
});

test("equal areas: the growth load is finite and does not decrease at any time of the control, and the depth belongs to it", () => {
  const { controls: { t: time }, values } = figures["equal-areas"], at = (v) => values(v).map(([number]) => +number);
  for (const setting of settings({ ...figures["equal-areas"], controls: { ...figures["equal-areas"].controls, t: { min: 0 } } })) {
    const m = { length: driving(STEEL.n), layer: setting.layer, top: setting.top / 100, bulk: 0.21 };
    let [load, depth] = [0, 0.02];
    for (let t = time.min; t <= time.max; t += time.step) {
      const [l, x] = at({ ...setting, t });
      assert.ok(Number.isFinite(l) && Number.isFinite(x), `${JSON.stringify(setting)} at ${t}: ${l} ${x}`);
      assert.ok(l >= load && x >= depth, `no decrease, ${JSON.stringify(setting)} at ${t}`);
      assert.ok(resistance(0.02, Math.max(0.02, x - 0.0051), m) <= l + 0.0051 && resistance(0.02, x + 0.0051, m) >= l - 0.0051, `areas, ${JSON.stringify(setting)} at ${t}`);
      [load, depth] = [l, x];
    }
  }
  const first = { top: 1, layer: 0.15 };
  for (const [order, t, load] of [["falling", 1000, 0.6], ["falling", 2000, 1.06], ["rising", 1000, 0.3], ["rising", 2000, 0.75], ["falling", 3000, 1.35], ["rising", 3000, 1.35]]) assert.equal(at({ ...first, order, t })[0], load);
});

test("numbers of the page on the growth load: secondary creep alone, primary creep, and a dwell without an end", () => {
  const m = { length: 10.4, layer: 0.15, top: 0.01, bulk: 0.21 }, rate = rates.primary(1), s = 220, p = STEEL.A * s ** (STEEL.n + 1);
  for (const [depth, secondary, primary] of [[0.15, 310, 11], [0.3, 3060, 1000]]) {
    const load = resistance(0.02, depth, m), e = Array.from({ length: 4001 }, (_, i) => 1e-10 * 10 ** ((i * 8.5) / 4000));
    near(load / p ** Q, secondary, 5e-3, `secondary creep to ${depth}`);
    let [time, sum] = [e[0] / rate(s, e[0]), 0];
    for (let i = 1; i < e.length && sum < load; i++) { const middle = (e[i] + e[i - 1]) / 2, r = rate(s, middle); time += (e[i] - e[i - 1]) / r; sum += ((e[i] - e[i - 1]) / r) * (s * r) ** Q; }
    near(time, primary, 5e-2, `with primary creep to ${depth}`);
  }
  const longest = dwellLoad({ ...STEEL, s0: 300, Z: 1 }, 1e80);
  assert.ok(longest > 1.85 && longest < 1.86, `growth load of a dwell without an end: ${longest}`);
  near(resistance(0.02, 0.3, m), 2.08, 2e-3, "resistance to 0.30 mm");
  assert.ok(depthAfter(longest, 0.02, m) < 0.28, "depth after this dwell");
});

test("exercise: K of an edge crack under a stress that falls linearly and is compressive beyond the depth b is zero at 1.64 b", () => {
  const k = 200_000, moment = Array.from({ length: k }, (_, i) => Math.sin(((i + 0.5) * Math.PI) / 2 / k)).reduce((sum, x) => sum + weight(x) * Math.sqrt(1 - x * x) * x, 0) * (Math.PI / 2 / k);
  near(share(1) / moment, 1.64, 2e-3, "depth over b");
});

/** The lines that a figure draws, with their points, colour and width. */
function drawn(name, setting) {
  const lines = [], axes = new Proxy({}, { get: (_, kind) => kind === "line" ? (points, style) => lines.push({ points: [...points], ...style }) : () => 0 });
  figures[name].draw(setting, { width: 900, axes: () => axes });
  return lines;
}

test("arrest: an arrest is shown exactly if the bound falls below the arrest toughness, and K of an edge crack can stop a crack without it", () => {
  for (const { M, k } of [...settings(figures.arrest), { M: 4, k: 0.87 }, { M: 2.7, k: 0.97 }]) {
    const stop = arrested(M, k), depths = Array.from({ length: 9001 }, (_, i) => 1 + i / 1000);
    if (stop) assert.ok(pass(stop, M) < k, `${M} ${k}`);
    else assert.ok(depths.every((x) => pass(x, M) >= k - 1e-6), `${M} ${k}`);
    const kinds = figures.arrest.legend({ M, k }).filter(([, colour]) => colour === "violet").map(([kind]) => kind);
    assert.deepEqual([...kinds], ["thick", "open", ...(stop === 1 ? [] : ["dash"]), ...(stop ? ["dot"] : [])]);
    const thick = drawn("arrest", { M, k, b: 0.5 }).filter(({ colour, width }) => colour === "violet" && width === 7).flatMap(({ points }) => points.map(([x]) => x));
    near(Math.max(...thick), 1, 1e-9, "the solid line ends at the edge of the layer");
  }
  near(arrested(4, 0.87), 2.48, 1e-2, "arrest at the latest"); assert.equal(arrested(2.7, 0.9), undefined);
  assert.ok((Math.sqrt(1.07) * (1 + 1.7 * share(1 / 1.07))) / 2.7 < 0.9, "K of the edge crack at 1.07 layer depths");
});

test("assessment: numbers of the page", () => {
  const d = { wall: 40, stress: 100, tough: 50, extra: 0.34 }, hard = { wall: 40, stress: 170, tough: 30, extra: 0.34 };
  for (const [state, layer, bulk] of [[d, 17.6, 17.8], [hard, 2.5, 3.1]]) for (const [extra, value] of [[0.34, layer], [0, bulk]]) assert.equal(critical({ ...state, extra }, 0.2).toFixed(1), value.toFixed(1));
  const thin = { wall: 2, stress: 120, tough: 300, extra: 0.6 };
  assert.ok(critical(thin, 0.2) < 0.5 * critical({ ...thin, extra: 0 }, 0.2), "the force of the layer counts in a thin wall");
  const ratio = (a, extra) => assess(a, { ...d, extra })[1];
  assert.ok(ratio(0.34, 0.34) < ratio(0.25, 0.34) && ratio(0.34, 0.34) < ratio(0.45, 0.34), "least value near 0.34 mm");
  assert.ok(ratio(0.25, 0) < ratio(0.34, 0), "no such value without the layer");
  for (const extra of [0, 0.1, 0.2]) for (let a = 0.2; a < 31.9; a += 0.05) assert.ok(ratio(a + 0.05, extra) > ratio(a, extra), `a ratio M of at most 2: increase from the edge on, ${a}`);
});
