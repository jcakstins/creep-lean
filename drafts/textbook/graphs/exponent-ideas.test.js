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
  near(slope(m.pair, 1), 5.5, 1e-6, "mean exponent at equal rates"); near(slope(m.extrapolated, 0.5), slope(m.pair, 2), 1e-6, "extrapolation"); near(m.extrapolated(2), m.pair(2), 1e-12, "tests");
  for (const x of [0.3, 0.6, 1.2]) assert.ok(m.pair(x) > m.extrapolated(x));
  near(m.dissolved(0.5, 78), 45, 1e-12, "example of the page"); assert.equal(m.dissolved(0, 78), 6);
});

const range = (c) => Array.from({ length: Math.round((c.max - c.min) / c.step) + 1 }, (_, i) => c.min + i * c.step), text = (f, v) => JSON.stringify([f.legend(v), f.values(v), f.caption(v)]);

test("exponent 3 does not exclude a length and a strength: only their common change has no effect", () => {
  const rate = (s, l, k) => s ** 3 / (l * k) ** 2, f = figures["structure-gap"]; // σ³ (G b/(l s))², in units of its value at 1
  near(slope((s) => rate(s, 1, 1), 1), 3, 1e-8, "exponent"); near(rate(2, 1, 1), 8 * rate(1, 2, 0.5), 1e-12, "equation of the exchange");
  assert.equal(rate(1, 2, 0.5), 1); assert.equal(rate(1, 2, 1), 1 / 4); assert.equal(rate(1, 1, 0.5), 4);
  assert.match(f.caption({ n: 3 }), /twice the lengths together with half the strengths .* A single length or strength can still have an influence/);
  for (const n of range(f.controls.n)) if (n !== 3) assert.match(f.caption({ n }), /Under the conditions of the next statement/);
});

test("distributed strengths: the drawn part of overcome regions is that of the law at every stress, and never zero", () => {
  const { x } = figures["exponent-origins"].controls; near(m.SPREAD, 11 - 3, 1e-12, "exponent of the distribution");
  for (const s of range(x)) {
    const found = m.ORDER.filter((h) => h <= s + 1e-12).length, law = m.WEAK * m.after.spread(s) / s ** 3;
    assert.ok(found >= 1 && Math.abs(found - law) <= 0.5, `${found} regions at ${s}, by the law ${law}`);
  }
  for (const s of range(x)) assert.equal(figures["exponent-origins"].values({ x: s })[0][0] === "0", m.after.threshold(s) === 0, `law (a) at ${s}`);
});

test("glide under a vertical tension: a resolved shear stress on every plane, and a slip that makes the grain longer", () => {
  for (const d of m.LOOSE) {
    const [, , s, p] = d, a = (Math.PI * p) / 180, along = [Math.cos(a), Math.sin(a)], normal = [-Math.sin(a), Math.cos(a)], way = m.glide(d), forward = way[0] * along[0] + way[1] * along[1];
    near(along[1] * normal[1], m.shear(p), 1e-12, "shear stress"); assert.ok(Math.abs(m.shear(p)) > 0.4, `plane at ${p} degrees`);
    near(Math.abs(forward), 1, 1e-12, "glide in the plane"); assert.ok(s * forward * along[1] * normal[1] > 0, `slip of the dislocation at ${d}`); // the part above the plane moves along s · forward · along
  }
});

test("bowed dislocation: one radius in all drawings, held at particles only, and the same amount of particles", () => {
  for (const [kind, pins] of Object.entries(m.PINS)) {
    const here = kind === "coarse" ? m.COARSE : m.GRID.filter((_, i) => kind === "fine" || m.LEFT.has(i)), row = here.filter(([, v]) => v === 0.375).map(([u]) => u);
    assert.deepEqual([...pins].filter((p) => p > 0 && p < 1), row.sort(), kind); near(pins.at(-1) - 1, pins[1], 1e-12, "next cell"); near(pins[0], pins.at(-2) - 1, 1e-12, "cell before");
    for (let i = 0; i + 1 < pins.length; i++) {
      const u = (pins[i] + pins[i + 1]) / 2, e = 1e-3; if (u - e < 0 || u + e > 1) continue;
      near((m.bow(pins, u - e) - 2 * m.bow(pins, u) + m.bow(pins, u + e)) / e ** 2, -1 / m.BOW, 1e-3, `curvature, ${kind}`); assert.ok((pins[i + 1] - pins[i]) / 2 < m.BOW);
    }
    for (const u of row) near(m.bow(pins, u) + 1, 1, 1e-9, "held at the particle");
  }
  assert.equal(m.GRID.length * 5 ** 2, m.COARSE.length * 10 ** 2); assert.equal(m.LEFT.size, m.GRID.length / 2);
});

test("the words at the ends of the controls are those of the calculation", () => {
  const solution = figures["duration-solution"], tests = figures["duration-tests"], history = figures["change-history"], chord = figures["exposure-chord"];
  for (const v of settings(solution)) { const { B, C } = m.changed(v.h, v.q); assert.equal(/C is therefore lower than B/.test(solution.caption(v)), C < B, JSON.stringify(v)); assert.doesNotMatch(text(solution, v), /B to C:/); }
  for (const { h } of settings(tests)) assert.equal(/with a lower strength/.test(tests.caption({ h })), m.slow(h).strength(0.5) < 1, `η = ${h}`);
  for (const v of settings(history)) assert.equal(/\[\[:e7\]\]/.test(history.caption(v)), Math.abs(m.SLOWLY(0, v.c, v.r === "late").rate / log(1.25) - 10) < 1e-9, `source of B, ${JSON.stringify(v)}`);
  for (const { w } of settings(chord)) assert.equal(/longer exposure/.test(text(chord, { w })), w > 1, `w = ${w}`);
  for (const { x } of settings(figures["low-stress-rates"])) assert.ok(m.pair(x) > m.extrapolated(x), `underestimate at ${x}`);
  for (const { j } of settings(figures["line-energy"])) for (const r of [1e-4, 1e-3]) assert.ok(Math.abs(j / log(1 / r)) < 0.5 && 3 - j / log(1 / r) < 5, `j = ${j}`);
});

test("decrease of the strength of Grade 91 steel: all three product forms, each with its range and its test temperatures", () => {
  const f = figures["strength-decrease"], words = JSON.stringify(f.legend({ h: 30 }));
  for (const { name, from, to, value, low, high } of m.FOUND) { assert.ok(low < value && value < high && from < to); for (const t of [name, from, to, ...[value, low, high].map((x) => x.toFixed(1))]) assert.ok(words.includes(t), `${name}: ${t}`); }
  assert.equal(m.FOUND.length, 3); assert.match(f.caption({}), /the pipe .* evidence is weaker/);
});

test("a proposed origin is called possible, and what is not known is said", () => {
  assert.match(figures["exponent-origins"].caption({ x: 0.9 }), /possible origins.*is not known/); assert.match(figures["particle-origins"].caption({}), /possible origins.*Neither is established/);
  assert.match(figures["low-stress-origins"].caption({}), /open question/); assert.match(figures["low-stress-rates"].caption({ x: 0.6 }), /not known/);
});
