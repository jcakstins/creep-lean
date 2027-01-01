// The models of the pictures of the ideas in the part on the strength: closed forms, limits, and every figure at all its settings.
const test = require("node:test"), assert = require("node:assert/strict");
const { load, settings, near } = require("../lib/testing");
const M = load("strength-ideas.js"), { exp, log } = Math;
const slope = (f, t, h = 1e-4) => (f(t + h) - f(t - h)) / (2 * h);

/** Draws a figure on axes that only look at their numbers. */
function draw(figure, v, width) {
  const look = (what) => { for (const x of what.flat(3)) if (typeof x === "number") assert.ok(Number.isFinite(x), `a number of ${figure.alt} at ${JSON.stringify(v)}`); };
  const pen = { width, arrow: (...p) => look(p.slice(0, 4)), dot: (...p) => look(p.slice(0, 2)), text: () => {}, raw: () => {} };
  pen.axes = ({ x, y }) => {
    assert.ok(x.from < x.to && y.from !== y.to);
    return { X: (q) => (x.log ? log(q) : q), Y: (q) => (y.log ? log(q) : q), line: (p) => look(p), area: (p) => look(p), point: (...p) => look(p.slice(0, 2)), across: (p) => look([p]), up: (p) => look([p]), label: (...p) => look(p.slice(0, 2)), error: (...p) => look(p), curve: (f, { from = x.from, to = x.to } = {}) => look([from, (from + to) / 2, to].map((q) => f(q))) };
  };
  figure.draw(v, pen);
  for (const part of ["legend", "values", "caption"]) if (figure[part]) assert.doesNotMatch(JSON.stringify(figure[part](v)), /NaN|undefined|Infinity/);
}
for (const file of ["strength-ideas.js", "strength-evolution.js", "rupture-time-scale.js"]) test(`every figure of ${file} is drawn at all settings`, () => {
  for (const figure of Object.values(load(file).figures)) for (const v of settings(figure)) for (const width of [358, 820]) draw(figure, v, width);
});

test("after a change of the stress both hardening laws start at the strain reached, with the slope of their point", () => {
  for (const up of [true, false]) for (const at of [0.5, 2, 3.5]) {
    const c = M.changedStress(at, up), before = slope(c.before, at);
    near(c.strainLaw(at), c.before(at), 1e-12, "strain hardening"); near(c.timeLaw(at), c.before(at), 1e-12, "time hardening"); near(c.after(c.equal), c.reached, 1e-12, "equal strain");
    near(slope(c.strainLaw, at), slope(c.after, c.equal), 1e-6, "slope at equal strain"); near(slope(c.timeLaw, at), slope(c.after, at), 1e-6, "slope at equal time");
    near(slope(c.strainLaw, at) / before, 1.1 ** (up ? 10 : -10), 1e-6, "jump by strain hardening"); near(slope(c.timeLaw, at) / before, 1.1 ** (up ? 5 : -5), 1e-6, "jump by time hardening");
  }
});

test("the slope of the test is the term of the stress plus the slope of the creep test from the same state", () => {
  const lnRate = (t) => M.branch(t).y;
  for (const t of [0.2, 1.2, 3, 4.6]) {
    const b = M.branch(t);
    near(slope(lnRate, t, 0.01), b.stress + b.creep, 1e-3, `slope at ${t}`); near(slope(b.held, t), b.creep, 1e-6, `slope of the creep test at ${t}`); near(b.held(t), b.y, 1e-12, "common point");
  }
  // At constant stress, and for a stress in the form of a sine, the state has a closed form. The second is the sum of both.
  const w = Math.PI / 6, state = (t) => 2 * (1 - exp(-t)) - (0.6 / (1 + w * w)) * (Math.sin(w * t) - w * Math.cos(w * t) + w * exp(-t));
  for (const i of [100, 300, 600]) near(M.STATES[i], state(M.TIMES[i]), 1e-5, `state at ${M.TIMES[i]}`);
});

test("the strength moves the creep curve along lines of the slope k, and the rate at constant stress has the slope −(n − k)", () => {
  for (const s of [0.9, 1.1]) for (const stress of [0.8, 1, 1.2]) near(M.creepLaw(stress * s, s), s ** 3 * M.creepLaw(stress, 1), 1e-12, "moved curve");
  near(slope((x) => log(M.creepLaw(1, exp(x))), 0), -7, 1e-6, "slope to the strength"); near(slope((x) => log(M.creepLaw(exp(x), 1)), 0), 10, 1e-6, "slope to the stress");
  assert.equal(M.hardened(0), 0); near(M.hardened(50), 1.5, 1e-12, "last state");
});

test("the state follows its two equations, and rupture comes at the end of the life", () => {
  const speed = M.damage(1e-6) / 1e-6;
  for (const u of [0.5, 2, 4.5]) { near(slope(M.hardening, u), (1 - M.hardening(u)) / 1.5, 1e-6, "hardening"); near(slope(M.damage, u), speed / (1 - M.damage(u)) ** 3, 1e-4, "damage"); }
  near(M.damage(M.LIFE), M.LIMIT, 1e-12, "damage at rupture"); assert.ok(M.SLOWEST <= M.flow(0) && M.SLOWEST <= M.flow(M.LIFE));
  const products = (pair) => pair.map((creep, i) => M.ruptured(creep, M.PAIRS.one[i]).product), [a, b, c] = products(M.PAIRS.one), [d, e, f] = products(M.PAIRS.two);
  near(b, a, 1e-12, "one factor"); near(c, a, 1e-12, "one factor"); near(d, a, 1e-12, "first temperature"); near(e / d, 2 ** 0.5, 1e-12, "two factors"); near(f / d, 2, 1e-12, "two factors");
});

test("the example of separate ranges meets the relation in both of them and not at equal reduced stress", () => {
  const constant = (D, y) => { const [rate, life] = M.separate(D, y); return rate ** 0.5 * life; };
  for (const i of [0, 1, 2, 3, 4]) { near(constant(4, 1 + i / 4), 1, 1e-12, "D = 4"); near(constant(1, 3 + i / 4), 1, 1e-12, "D = 1"); near(constant(1, 1 + 0.75 * i) / constant(4, 1 + 0.75 * i), 2, 1e-12, "equal reduced stress"); }
});

test("a curved dependence gives a false coefficient only with a shift of the stresses", () => {
  const plane = M.leastSquares([[1, 1, 1, 1], [0, 1, 2, 5], [1, 0, 3, 1]], [5, 4, 15, 15]); [2, 2, 3].forEach((v, i) => near(plane[i], v, 1e-10, "plane"));
  for (const d of [0, 0.25, 0.5]) assert.ok(Math.abs(M.falsePlane(0, d).energy) < 1e-8, "no curvature"); for (const c of [0.5, 1.5]) assert.ok(Math.abs(M.falsePlane(c, 0).energy) < 1e-8, "no shift");
  near(M.falsePlane(1.5, 0.5).energy, 3 * M.falsePlane(0.5, 0.5).energy, 1e-9, "in proportion to the curvature"); assert.ok(M.falsePlane(1.5, 0.5).energy > 30);
});

test("with one state variable equal stress and creep rate give equal curves, with two they separate", () => {
  for (const k of [1, 2]) { const { before: [creep, relaxed], after: [one, two] } = M.specimens(k); near(creep.at(-1).rate, relaxed.at(-1).rate, 2e-3, "equal creep rates"); near(relaxed.at(-1).stress, 1, 1e-6, "equal stresses"); near(one[0].rate, two[0].rate, 2e-3, "start of the comparison"); }
  const ratio = (k, i) => M.specimens(k).after[1][i].rate / M.specimens(k).after[0][i].rate;
  for (const i of [50, 100, 300]) near(ratio(1, i), 1, 3e-3, "one variable"); assert.ok(ratio(2, 100) > 1.4 && ratio(2, 300) > 1);
});

test("the fit of a relaxation curve solves the equation of the relaxation and passes the creep rates of the page", () => {
  const { FITS, P92, fitted } = load("strength-evolution.js");
  for (const f of FITS) {
    near(fitted(f)(f.passes), f.stress, 1e-12, "stress"); for (const [t] of f.used) near(slope(fitted(f), t, 1e-3 * t), -f.rate * (fitted(f)(t) / f.stress) ** f.n, 1e-4, "rate of the stress");
    for (const [t, s] of f.used) { near(fitted(f)(t), s, 0.04, `${f.test} at ${t} h`); assert.ok(s >= f.stress / f.width && s <= f.stress * f.width); }
    const curve = P92.relaxation[f.test].map(([s, r]) => [log(s), log(r)]).sort((a, b) => a[0] - b[0]), x = log(f.stress), i = curve.findIndex(([s]) => s >= x), [[s1, r1], [s2, r2]] = [curve[i - 1], curve[i]];
    near(f.rate / f.modulus, exp(r1 + ((r2 - r1) * (x - s1)) / (s2 - s1)), 0.03, `creep rate of ${f.test}`);
  }
});

test("without the effect of the stress the tests scatter about a line with the slope of the regression", () => {
  const { warmth, withoutStress, figures, PRODUCTS } = load("rupture-time-scale.js"), data = require("../data/open-energies.json");
  const check = (set, known, low, high) => {
    const { q, tests } = withoutStress(set), fit = M.leastSquares([tests.map(() => 1), tests.map(([t]) => warmth(t))], tests.map(([, y]) => log(y)));
    near(q, known, 1e-3, "slope"); assert.ok(tests.every(([, y]) => y > low && y < high), "a test outside of the axes");
    near(fit[1], q, 1, "slope of the drawn points"); assert.ok(Math.abs(tests.reduce((sum, [t, y]) => sum + log(y) - q * warmth(t), 0)) / tests.length < 1e-3, "mean residual");
  };
  for (const [h] of figures["rupture-plane"].choices.h.options) check(data.points[h], data.heats.find((x) => x.name === h).difference[0], 0.004, 20);
  for (const [name] of PRODUCTS) check(data.pair[name], data.products.find((p) => p.name === name).difference[0], 0.01, 20);
});
