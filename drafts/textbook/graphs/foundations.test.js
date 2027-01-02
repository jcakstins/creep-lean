// Tests of the models in graphs/foundations.js against closed forms and limits.
const test = require("node:test"), assert = require("node:assert");
const { load, settings, near } = require("../lib/testing");
const { figures, ...model } = load("foundations.js");
const slope = (f, x, h = 1e-5) => (Math.log(f(x * (1 + h))) - Math.log(f(x * (1 - h)))) / (Math.log(1 + h) - Math.log(1 - h));

test("the local exponent of the hyperbolic-sine law is its slope, and the exponent from two tests its mean", () => {
  for (const x of [0.5, 1, 1.6, 2.2]) near(model.curvedExponent(x), slope(model.curved, x), 1e-7, `exponent at ${x}`);
  for (const { q } of settings(figures["exponent-mean"])) {
    const N = 2000, sum = Array.from({ length: N }, (_, i) => model.curvedExponent(model.FIRST * q ** ((i + 0.5) / N))).reduce((a, b) => a + b) / N;
    near(model.chord(model.FIRST, model.FIRST * q), sum, 1e-6, `mean for ${q}`);
  }
});

test("the simulated exponents scatter as the error of the exponent says", () => {
  for (const { q, s } of settings(figures["exponent-error"])) {
    const all = model.slopes(q, s), mean = all.reduce((a, b) => a + b) / all.length, sd = Math.sqrt(all.reduce((a, b) => a + (b - mean) ** 2, 0) / (all.length - 1));
    near(sd, model.errorOf(q, s), 0.15, "standard deviation"); assert.ok(Math.abs(mean - model.TRUE) < 0.3 * model.errorOf(q, s), "mean");
  }
  near(model.errorOf(207 / 172, 0.33), 2.5, 0.02, "example of the page");
});

test("lines of equal stress have one stress", () => {
  for (const [x, y] of model.contour(0.4)) { const r = Math.hypot(x, y), stress = model.angular(Math.atan2(y, x)) / Math.sqrt(r); near(stress, 0.4 ** -0.5, 1e-9, "stress"); }
  near(model.angular(Math.PI / 2), 1.5 * Math.SQRT1_2, 1e-12, "angular function at 90 degrees");
});

test("creep rates in plane stress: tension, no change of volume, direction normal to the ellipse", () => {
  const tension = model.flow(model.onEllipse(0, 1)); [1, -0.5, -0.5].forEach((v, i) => near(tension[i], v, 1e-12, "tension"));
  for (let d = -90; d <= 180; d += 5) {
    const q = (d * Math.PI) / 180, [x, y] = model.onEllipse(q, 1.4), e = model.flow([x, y]), h = 1e-5, [a, b] = model.onEllipse(q + h, 1.4), [c, f] = model.onEllipse(q - h, 1.4);
    near(Math.sqrt(x * x - x * y + y * y), 1.4, 1e-12, "equivalent stress"); assert.ok(Math.abs(e[0] + e[1] + e[2]) < 1e-12, "volume");
    assert.ok(Math.abs(e[0] * (a - c) + e[1] * (b - f)) < 1e-8, "normal"); near(x * e[0] + y * e[1], 1.4, 1e-12, "product of stress and creep rate");
  }
});

test("the product on a circle is constant for the exponent of the stationary field only", () => {
  for (let k = 0.5; k < 1.51; k += 0.05) { const change = Math.abs(model.throughCircle(k)(0.25) - 1); assert.equal(change < 1e-9, Math.abs(k - 1) < 1e-9); near(model.throughCircle(k)(0.3), 0.3 * model.overCircle(k)(0.3), 1e-12, "product"); }
});

test("creep zone and transition time against the example of the page", () => {
  for (const t of [0.01, 0.3, 1, 10]) near(model.creepPart(t)(model.zone(t)), model.elasticPart(model.zone(t)), 1e-9, `equal strains at ${t} h`);
  near(model.STEEL.n, 11.27, 1e-3, "exponent"); near(model.STEEL.A, 5.0e-30, 0.02, "constant"); near(model.zone(1), 0.7, 0.05, "1 h"); near(model.zone(10), 1.1, 0.05, "10 h");
  assert.ok(model.creepPart(1)(0.5 * model.zone(1)) > model.elasticPart(0.5 * model.zone(1)) && model.creepPart(1)(2 * model.zone(1)) < model.elasticPart(2 * model.zone(1)), "creep strain is the larger one inside");
  for (const C of [1e-7, 2.6e-6, 3e-5]) near(model.amplitude(model.transition(C)), C, 1e-12, "transition"); near(model.transition(model.EXAMPLE), 48, 0.03, "example");
  assert.ok(10 ** model.LAST < model.transition(model.EXAMPLE) / 10, "all times of the creep zone are short against the transition time");
});

test("equivalent stress ahead of the tip of the elastic field, and the distance of equal strains with it", () => {
  for (const v of [0, 0.3, 0.5]) { assert.ok(Math.abs(model.equivalent(1, 1, 2 * v) - (1 - 2 * v)) < 1e-12, "plane strain"); } near(model.equivalent(1, 1, 0), 1, 1e-12, "plane stress");
  near(model.equivalent(...model.onEllipse(0.4, 1.3), 0), 1.3, 1e-12, "the same definition as in the graph of equal equivalent stress");
  // both laws with the equivalent stress, at the distance that the figure prints
  const r = model.zone(1) * model.strained ** 2, s = (model.strained * model.STEEL.K) / Math.sqrt((2 * Math.PI * r) / 1000);
  near(model.STEEL.A * s ** model.STEEL.n, s / model.STEEL.E, 1e-9, "equal strains"); near(model.strained ** 2, 0.16, 1e-9, "factor");
});
