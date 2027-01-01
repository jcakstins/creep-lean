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
