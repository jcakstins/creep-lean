// The models of graphs/exponent-ideas.js against closed forms, limits and the numbers of the pages.
const test = require("node:test"), assert = require("node:assert");
const { load, settings, near } = require("../lib/testing");
const m = load("exponent-ideas.js"), { figures } = m, { log, exp } = Math, R = 0.008314462618;
const slope = (f, x, h = 1e-5) => (log(f(x * exp(h))) - log(f(x * exp(-h)))) / (2 * h);
const area = (f, a, b, k = 20000) => { let s = 0; for (let i = 0; i < k; i++) s += f(a + ((b - a) * (i + 0.5)) / k); return (s * (b - a)) / k; };

test("every setting has a legend, values and a caption without an undefined number", () => {
  for (const [name, f] of Object.entries(figures)) for (const v of settings(f)) {
    const text = JSON.stringify([f.legend?.(v), f.values?.(v), f.caption(v)]);
    assert.doesNotMatch(text, /NaN|undefined|Infinity/, `${name} ${JSON.stringify(v)}`);
  }
});

test("exchange: c times the stress at the strength s is the rate at s/c times c cubed", () => {
  for (const shape of Object.keys(m.SHAPES)) for (const c of [1.2, 2, 3]) for (const x of [0.5, 0.9, 1.3, 4]) {
    const weak = m.cubic(shape, x, 1 / c), strong = m.cubic(shape, c * x, 1);
    weak ? near(strong, c ** 3 * weak, 1e-12, `${shape} at ${x}`) : assert.equal(strong, 0);
  }
});

test("sum rule along the line of the proof for the threshold law", () => {
  for (const { r } of settings(figures["sum-slopes"])) {
    const f = m.along(r), d = (g) => (g(1e-6) - g(-1e-6)) / 2e-6;
    near(d(f.stress), f.n, 1e-6, "n"); near(d(f.strength), f.q, 1e-6, "q"); near(f.n + f.q, 3, 1e-12, "sum");
  }
  near(m.along(2 / 3).n, 9, 1e-12, "n at 150 MPa with a threshold of 100 MPa");
});

test("two strengths lie between the lines of both", () => {
  for (const { b, d } of settings(figures["energy-steps"])) {
    const [n, Q] = m.reached(b, d);
    assert.ok(Q >= 280 + 4 * (n - 3) - 1e-9 && Q <= 280 + 30 * (n - 3) + 1e-9, `${b}, ${d}`);
  }
});

test("bypass: the barrier is the height of the path, and the example of the page", () => {
  for (const s of [10, 300, 850]) near(m.path(1, s / m.BYPASS.s) + 1, m.barrier(s) + 1, 1e-12, `barrier at ${s}`);
  const rate = (s) => s ** 3 * exp(-m.barrier(s) / m.BYPASS.RT);
  near(slope(rate, 300), 10.4, 5e-3, "exponent at 300 MPa");
  near(+figures["bypass-barrier"].values({ s: 300 })[2][0], slope(rate, 300), 5e-3, "printed exponent");
});

test("strength that decreases with the duration: solution of the two equations, and its exponent", () => {
  for (const { h } of settings(figures["duration-tests"])) {
    const s = m.slow(h);
    for (const x of [0.5, 0.8, 1.25]) { near(s.rate(x), s.held(x, s.strength(x)), 1e-12, "creep law"); near(s.strength(x), s.rate(x) ** h, 1e-12, "strength"); }
    near(slope(s.rate, 0.7), 10 / (1 + 7 * h), 1e-8, "exponent"); near(slope((x) => s.held(x, 0.9), 0.7), 10, 1e-8, "exponent at constant strength");
  }
});

test("distribution of strengths: same shape, and the power k + β of the area", () => {
  for (const b of [2, 4, 7]) for (const c of [1.1, 1.3]) {
    for (const s of [0.5, 3, 9]) near(m.share(b, c, c * s), c ** (b + 2) * m.share(b, 1, s), 1e-12, "shape");
    near(area((s) => m.share(b, c, s), 0, 80) / area((s) => m.share(b, 1, s), 0, 80), c ** (b + 3), 1e-6, "area");
  }
  near(area((s) => m.share(7, 1, s), 0, 80), 720, 1e-6, "example of the page");
});

test("exponents of the threshold stress and of thermal activation", () => {
  const [[, , , threshold, n1], [, , , heat, n2]] = m.FORMS;
  for (const x of [110, 150, 200, 400]) { near(slope(threshold, x), n1(x), 1e-6, `threshold at ${x}`); near(slope(heat, x), n2(x), 1e-6, `thermal activation at ${x}`); }
  near(n1(150), 9, 1e-12, "150 MPa"); near(n1(400), 4, 1e-12, "400 MPa"); near(n2(140), 10, 1e-3, "140 MPa"); near(n2(200), 13, 1e-3, "200 MPa");
});

test("strength with a constant θ, and θ of the modulus", () => {
  const theta = (f, T) => -R * T * slope(f, T);
  for (const T of [773, 873, 973]) { near(theta((t) => m.falls(30, t), T), 30, 1e-6, "θ"); near(theta((t) => m.modulus(t), T), m.modulusTheta(T), 1e-6, "θ of the modulus"); }
  near(m.modulusTheta(873), 5.8, 1e-2, "example of the page");
});

test("one curve for all temperatures with both creep laws", () => {
  for (const kind of Object.keys(m.MODELS)) for (const h of [0, 40, 60]) for (const T of [823, 923]) for (const x of [70, 115, 180]) {
    const [ratio, value] = m.reduced(kind, x, T, h);
    near(value, m.reduced(kind, 100 * ratio, 873.15, h)[1], 1e-9, `${kind}, θ = ${h}`);
  }
  const { m1, m2, Qf } = m.TWO; near(m.MODELS.two[1](40), Qf - m1 * 40, 1e-12, `Q′ for the exponents ${m1} and ${m2}`);
});

test("rapid change: B and C satisfy the equation with L on both sides", () => {
  for (const { h, q } of settings(figures["duration-solution"])) {
    const { B, C } = m.changed(h, q), d = log(1 + q / 100);
    near(B / d, 10, 1e-12, "n_i"); near(C / d, 10 / (1 + h), 1e-12, "n_m"); near(B - h * C, C, 1e-9, "solution"); assert.ok(C <= B);
  }
});

test("strength that follows the stress: first and last creep rate", () => {
  const d = log(1.25);
  for (const c of [0, 0.5, 1]) for (const late of [false, true]) {
    near(m.SLOWLY(0, c, late).rate / d, late ? 8 : 10, 1e-12, "n_i"); near(m.SLOWLY(60, c, late).rate / d, 3 + 7 * (1 - c), 1e-12, "n_m"); assert.equal(m.SLOWLY(-1, c, late).rate, 0);
  }
});

test("bound of the exponent: the measured slope is not below the slope at constant exposure", () => {
  const at = (m.steady - 5) / 3; assert.ok(at > 0 && at < m.HIGHER);
  near((m.exposed(at + 1e-6, 1) - m.exposed(at - 1e-6, 1)) / 2e-6, m.steady, 1e-6, "tangent");
  for (const { w } of settings(figures["exposure-chord"])) assert.ok(m.exposed(m.HIGHER, w) / m.HIGHER >= m.steady);
});

test("open questions: exponents, the table of the page and the limits of the graphs", () => {
  for (const f of Object.values(m.after)) { near(f(1), 1, 1e-12, "rate at the first stress"); near(slope(f, 1), 11, 1e-6, "exponent at the first stress"); }
  assert.equal(m.after.threshold(0.7), 0);
  const overcome = [0.6, 0.8, 0.9, 1].map((x) => m.ORDER.filter((s) => s <= x).length); assert.deepEqual(overcome, [0, 1, 2, 3]);
  near(slope(m.pair, 1), 5.5, 1e-6, "mean exponent at equal rates"); near(slope(m.extrapolated, 0.5), slope(m.pair, 2), 1e-6, "extrapolation"); near(m.extrapolated(2), m.pair(2), 1e-12, "tests");
  for (const x of [0.3, 0.6, 1.2]) assert.ok(m.pair(x) > m.extrapolated(x));
  near(m.dissolved(0.5, 78), 45, 1e-12, "example of the page"); assert.equal(m.dissolved(0, 78), 6);
});
