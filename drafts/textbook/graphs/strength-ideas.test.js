// The models of the pictures of the ideas in the part on the strength: closed forms, limits, and every figure at all its settings.
const test = require("node:test"), assert = require("node:assert/strict");
const { load, settings, near } = require("../lib/testing");
const M = load("strength-ideas.js"), { exp, log } = Math;
const slope = (f, t, h = 1e-4) => (f(t + h) - f(t - h)) / (2 * h);

const IDEAS = { "strength-evolution.js": ["relaxation-fit"], "rupture-time-scale.js": ["rupture-plane", "two-products"] };
const own = (file) => Object.entries(load(file).figures).filter(([name]) => file === "strength-ideas.js" || IDEAS[file].includes(name));
/** All positions of all controls, with every choice. */
const everywhere = ({ controls = {}, choices = {} }) => [...Object.entries(controls).map(([k, c]) => [k, Array.from({ length: Math.round((c.max - c.min) / c.step) + 1 }, (_, i) => +(c.min + i * c.step).toFixed(6))]), ...Object.entries(choices).map(([k, c]) => [k, c.options.map(([value]) => value)])]
  .reduce((all, [k, list]) => all.flatMap((v) => list.map((x) => ({ ...v, [k]: x }))), [{}]);

/** Draws a figure on axes in pixels that look at their numbers, and returns what was drawn. The book leaves out points outside of the axes, and only its caption counts them. */
function draw(figure, v, width) {
  const where = `${figure.alt} at ${JSON.stringify(v)}, ${width} px`, marks = [], height = typeof figure.height === "function" ? figure.height(width) : figure.height;
  const look = (what) => { for (const x of what.flat(3)) if (typeof x === "number") assert.ok(Number.isFinite(x), `a number of ${where}`); };
  const mark = (kind, colour, more) => marks.push({ kind, colour, ...more }), kind = ({ dash } = {}) => (dash ? "dash" : "line");
  const pen = { width, arrow: (x1, y1, x, y, { colour } = {}) => { look([x1, y1, x, y]); mark("arrow", colour, { x, y }); }, dot: (...p) => look(p.slice(0, 2)), text: () => {}, raw: () => {} };
  pen.axes = ({ box: [l, t, r, b] = [54, 34, width - 14, height - 50], x, y }) => {
    assert.ok(x.from < x.to && y.from !== y.to);
    const scale = (q, from, to) => (q.log ? (u) => from + (log(u / q.from) / log(q.to / q.from)) * (to - from) : (u) => from + ((u - q.from) / (q.to - q.from)) * (to - from)), X = scale(x, l, r), Y = scale(y, b, t);
    const holds = ([u, w]) => X(u) >= l - 0.01 && X(u) <= r + 0.01 && Y(w) >= Math.min(t, b) - 0.01 && Y(w) <= Math.max(t, b) + 0.01; // as the book does, a part of a line that is outside is not drawn
    const stroke = (p, s) => { if (p.some((q, i) => i && holds(q) && holds(p[i - 1]))) mark(kind(s), s?.colour); };
    const point = (u, w, { colour = "blue", open, size = 6 } = {}) => { look([u, w]); mark(open ? "open" : "dot", colour, { x: X(u), y: Y(w), size, inside: holds([u, w]) }); };
    return { X, Y, point, line: (p, s) => { look(p); stroke(p, s); }, area: (p, { colour } = {}) => { look(p); mark("area", colour); }, across: (p, { colour = "ink", dash = true } = {}) => { look([p]); mark(kind({ dash }), colour); }, up: (p, { colour = "ink", dash = true } = {}) => { look([p]); mark(kind({ dash }), colour); }, label: (...p) => look(p.slice(0, 2)), error: (...p) => look(p), curve: (f, s = {}) => { const { from = x.from, to = x.to } = s, path = Array.from({ length: 81 }, (_, i) => (x.log ? from * (to / from) ** (i / 80) : from + ((to - from) * i) / 80)).map((q) => [q, f(q)]); look(path); stroke(path, s); } };
  };
  figure.draw(v, pen);
  for (const part of ["legend", "values", "caption"]) if (figure[part]) assert.doesNotMatch(JSON.stringify(figure[part](v)), /NaN|undefined|Infinity/);
  return { marks, where };
}
for (const file of ["strength-ideas.js", "strength-evolution.js", "rupture-time-scale.js"]) test(`every figure of ${file} is drawn at all settings`, () => {
  for (const figure of Object.values(load(file).figures)) for (const v of settings(figure)) for (const width of [358, 820]) draw(figure, v, width);
});

const named = ([kind, colour], m) => (kind === m.kind || (kind === "thick" && m.kind === "line")) && (colour === m.colour || (colour === "soft" && m.colour !== "ink"));
test("the pictures of the ideas hide no point and no head of an arrow, and every mark has an entry in the legend and every entry a mark", () => {
  for (const file of ["strength-ideas.js", ...Object.keys(IDEAS)]) for (const [name, figure] of own(file)) for (const v of everywhere(figure)) for (const width of [358, 820]) {
    const { marks, where } = draw(figure, v, width), legend = figure.legend(v);
    for (const m of marks) {
      if (m.inside !== undefined) assert.ok(m.inside, `${name}: a ${m.colour} point outside of the axes of ${where}`);
      if (m.kind === "arrow") for (const p of marks) if (p.size) assert.ok(Math.hypot(p.x - m.x, p.y - m.y) >= p.size, `${name}: a ${p.colour} point covers the head of an arrow of ${where}`);
      // "soft" in the legend stands for a mark in the colours of its curves. Ink has no curve of its own.
      assert.ok(legend.some((entry) => named(entry, m)), `${name}: no ${m.kind} in ${m.colour} in the legend of ${where}`);
    }
    for (const entry of legend) assert.ok(marks.some((m) => named(entry, m)), `${name}: an entry "${entry[2]}" without a mark in ${where}`);
    for (const [value] of figure.values?.(v) ?? []) assert.doesNotMatch(value, /^[-−]0(\.0*)?( |$)/, `${name}: ${value} in ${where}`);
  }
});

test("the figures of measured values draw every point", () => {
  for (const [file, name] of [["strength-evolution.js", "relaxation-measured"], ["foundations.js", "monkman-grant"], ["exponent-data.js", "g91-scale"]]) {
    const figure = load(file).figures[name];
    for (const v of everywhere(figure)) { const { marks, where } = draw(figure, v, 820), points = marks.filter((m) => m.size); assert.ok(points.length && points.every((m) => m.inside), `${name}: a point outside of the axes of ${where}`); }
  }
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

test("a curved dependence gives a false coefficient whose sign depends on the stresses of the tests", () => {
  const plane = M.leastSquares([[1, 1, 1, 1], [0, 1, 2, 5], [1, 0, 3, 1]], [5, 4, 15, 15]); [2, 2, 3].forEach((v, i) => near(plane[i], v, 1e-10, "plane"));
  for (const m of M.MIDDLES) {
    assert.ok(Math.abs(M.falsePlane(0, m).energy) < 1e-8, "no curvature"); near(M.falsePlane(1.5, m).energy, 3 * M.falsePlane(0.5, m).energy, 1e-9, "in proportion to the curvature");
    const { tests } = M.falsePlane(1, m), middles = [550, 600, 650].map((c) => tests.filter((t) => t.c === c)).map((own) => own.reduce((sum, t) => sum + t.x, 0) / own.length); [0.5, m, -0.5].forEach((x, i) => assert.ok(Math.abs(middles[i] - x) < 1e-12, "the middles of the caption"));
  }
  // Equal steps, and the two sides of it: values of an independent program
  near(M.falsePlane(1.5, 0).energy, -16, 0.02, "equal steps"); near(M.falsePlane(1.5, -0.125).energy, 32.8, 0.01, "lower middle"); near(M.falsePlane(1.5, 0.125).energy, -45.8, 0.01, "higher middle");
});

test("with one state variable equal stress and creep rate give equal curves, with two they separate", () => {
  for (const k of [1, 2]) { const { before: [creep, relaxed], after: [one, two] } = M.specimens(k); near(creep.at(-1).rate, relaxed.at(-1).rate, 2e-3, "equal creep rates"); near(relaxed.at(-1).stress, 1, 1e-6, "equal stresses"); near(one[0].rate, two[0].rate, 2e-3, "start of the comparison"); }
  const ratio = (k, i) => M.specimens(k).after[1][i].rate / M.specimens(k).after[0][i].rate;
  for (const i of [50, 100, 300]) near(ratio(1, i), 1, 3e-3, "one variable"); assert.ok(ratio(2, 100) > 1.4 && ratio(2, 300) > 1);
  // The words of the caption: the variable of one specimen that approaches its value from above decreases, and its creep rate at first increases at constant stress
  const falls = (list, i) => list.every((p, j) => !j || p.state[i] < list[j - 1].state[i]), grows = (list, i) => list.every((p, j) => !j || p.state[i] > list[j - 1].state[i]);
  for (const list of [...M.specimens(1).before, ...M.specimens(1).after]) assert.ok(grows(list, 1), "one variable increases");
  const { before, after: [creep, relaxed] } = M.specimens(2); for (const list of [...before, creep, relaxed]) assert.ok(grows(list, 2), "the slow variable increases");
  assert.ok(falls(relaxed, 1) && grows(creep, 1), "the fast variable after the time zero"); assert.ok(relaxed[0].state[1] > creep[0].state[1] && relaxed[0].state[2] < creep[0].state[2], "different states");
  const rates = relaxed.map((p) => p.rate), top = rates.indexOf(Math.max(...rates)); near(rates[top] / rates[0], 1.22, 0.01, "increase of the creep rate"); near(relaxed[top].t, 4.9, 0.03, "its end");
  assert.ok(rates.every((v, i) => !i || (i <= top ? v > rates[i - 1] : v < rates[i - 1])), "the creep rate increases first and decreases later"); near(rates[200] / rates[0], 0.84, 0.01, "at 20 units of time"); near(rates[300] / rates[0], 0.69, 0.01, "at the end"); near(M.specimens(2).before[1][0].stress, 1.4, 1e-12, "first stress");
  for (const k of ["1", "2"]) for (const word of [`= ${M.STATE[k].quick} (`, `starts at 1.4`]) assert.ok(M.figures["equal-rate-test"].caption({ k }).includes(word), word);
});

test("the fit of a relaxation curve solves the equation of the relaxation and passes the creep rates of the page", () => {
  const { FITS, P92, fitted } = load("strength-evolution.js");
  for (const f of FITS) {
    near(fitted(f)(f.passes), f.stress, 1e-12, "stress"); for (const [t] of f.used) near(slope(fitted(f), t, 1e-3 * t), -f.rate * (fitted(f)(t) / f.stress) ** f.n, 1e-4, "rate of the stress");
    for (const [, s] of f.others) assert.ok(s < f.stress / f.width || s > f.stress * f.width, "a point that is left out for another reason than the caption says");
    for (const [t, s] of f.used) { near(fitted(f)(t), s, 0.04, `${f.test} at ${t} h`); assert.ok(s >= f.stress / f.width && s <= f.stress * f.width); }
    const curve = P92.relaxation[f.test].map(([s, r]) => [log(s), log(r)]).sort((a, b) => a[0] - b[0]), x = log(f.stress), i = curve.findIndex(([s]) => s >= x), [[s1, r1], [s2, r2]] = [curve[i - 1], curve[i]];
    near(f.rate / f.modulus, exp(r1 + ((r2 - r1) * (x - s1)) / (s2 - s1)), 0.03, `creep rate of ${f.test}`);
  }
});

test("the partial residuals have the slope of the regression, and the numbers beside them say what they hide", () => {
  const { warmth, withoutStress, scatter, SOURCES, figures, PRODUCTS } = load("rupture-time-scale.js"), data = require("../data/open-energies.json");
  const [head, ...rows] = require("fs").readFileSync(require("path").join(__dirname, "../../creep-data/creep-tests.csv"), "utf8").trim().split("\n").map((line) => line.split(",")), at = (row, name) => row[head.indexOf(name)];
  const check = (set, [known, error], report) => {
    const { q, tests } = withoutStress(set), one = tests.map(() => 1), z = tests.map(([t]) => warmth(t)), x = set.tests.map(([, s]) => log(s)), y = set.tests.map(([, , r, tr]) => log(r * tr));
    near(q, known, 1e-3, "slope"); near(M.leastSquares([one, z], tests.map(([, p]) => log(p)))[1], q, 1e-2, "slope of the drawn points"); assert.ok(Math.abs(tests.reduce((sum, [t, p]) => sum + log(p) - q * warmth(t), 0)) / tests.length < 1e-3, "mean residual");
    const spread = (columns) => { const fit = M.leastSquares(columns, y); return Math.sqrt(y.reduce((sum, v, i) => sum + (v - columns.reduce((a, c, k) => a + fit[k] * c[i], 0)) ** 2, 0) / (y.length - columns.length)); }, { r, regression, flat } = scatter(set);
    near(regression, spread([one, x, z]), 2e-3, "scatter about the regression"); near(flat, spread([one, x]), 1e-9, "scatter without an effect of the temperature");
    const centre = z.reduce((a, b) => a + b) / z.length, size = Math.sqrt(z.reduce((sum, v) => sum + (v - centre) ** 2, 0));
    near(regression / size / Math.sqrt(1 - r * r), error, 5e-3, "standard error from the scatter and the correlation"); assert.ok(r < -0.7, "the stress is lower at the higher temperature");
    assert.ok(Math.sqrt(tests.reduce((sum, [, p]) => sum + log(p) ** 2, 0) / tests.length) > 1.2 * flat, "distance of the drawn points from the line of slope zero");
    for (const [t, , , tr] of set.tests) assert.ok(rows.some((row) => at(row, "source") === report && Math.abs(at(row, "celsius") - t) < 1 && Math.abs(at(row, "rupture_h") / tr - 1) < 1e-3), `a test at ${t} °C of ${tr} h is not in ${report}`);
  };
  const reports = { "sikka-1977": "ornl-5285", "sikka-1980": "ornl-tm-7110", "asayama-2007": "doe-id14712-5", "klueh-1974": "conf-740606-9" };
  for (const [h] of figures["rupture-plane"].choices.h.options) check(data.points[h], data.heats.find((d) => d.name === h).difference, reports[SOURCES[h].match(/@([\w-]+)/)[1]]);
  for (const [name] of PRODUCTS) check(data.pair[name], data.products.find((p) => p.name === name).difference, "ornl-5285");
});
