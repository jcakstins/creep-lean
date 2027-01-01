// Tests of the models in graphs/crack-tip-exponent.js.
const test = require("node:test"), assert = require("node:assert");
const { load, settings, near } = require("../lib/testing");

const model = load("crack-tip-exponent.js"), { figures, excess } = model;

test("the steps at constant state and at constant stress approach the path", () => {
  const { P, ni, nm, L0 } = model.STEPS, end = nm + excess(P, ni - nm, L0)(1);
  const error = (k) => Math.abs(model.staircase(k, P, ni, nm, L0).at(-1)[1] - end);
  for (const k of [2, 5, 20]) assert.ok(error(2 * k) < 0.65 * error(k), `${k} steps`);
  near(model.staircase(20000, P, ni, nm, L0).at(-1)[1], end, 1e-4, "many steps");
});

test("the example functions of the lemma: slope, sign, and the part that the condition excludes", () => {
  for (const { m } of settings(figures["lemma-sign"])) {
    const F = model.sample(m), slope = model.sampleSlope(m), u = Array.from({ length: 1001 }, (_, i) => i / 1000);
    for (const x of [0.1, 0.5, 0.9]) near((F(x + 1e-6) - F(x - 1e-6)) / 2e-6, slope(x), 1e-5, `slope at ${x}`);
    near(F(1), m, 1e-9, "value at the end");
    assert.equal(u.some((x) => F(x) < -1e-9 && slope(x) < 0), m < 0, `condition for ${m}`);
    if (m < 0) assert.ok(u.every((x) => x <= model.lastZero(m) + 1e-3 || F(x) < 0), "last point that is not negative");
  }
  assert.ok(Math.min(...Array.from({ length: 1001 }, (_, i) => model.sample(0.35)(i / 1000))) > 0, "first function");
});

test("Theorem A: the drawn paths meet its conditions and stay between its limits. They need not do so if the stress decreases", () => {
  const { S, slope, ni, end, paths } = model.CASE_A;
  for (const { N, L0, d } of settings(figures["theorem-a-range"])) {
    if (d === "up")
      for (const path of paths)
        for (const [x, y] of model.pathA(N, L0, ...path)) {
          assert.ok(y >= S(x) - 1e-5 && y <= L0 + N * x + 1e-5, `limits at ${x} for N = ${N}`);
          assert.ok(slope(x) <= ni(x, N, path[0]) && ni(x, N, path[0]) <= N + 1e-12, "condition on the exponent");
        }
    else {
      near((model.unloadA(N, L0)(-0.5 + 1e-6) - model.unloadA(N, L0)(-0.5 - 1e-6)) / 2e-6, ni(-0.5, N, 0), 1e-5, "exponent at constant state");
      assert.ok(model.unloadA(N, L0)(-1) > L0 - N, "the upper limit fails");
      assert.ok(model.unloadA(N, L0)(-1) < S(-1), "the lower limit fails");
    }
  }
  assert.ok(end > 0);
});

test("Theorem B: the example meets the condition on the hardening with its largest value and stays above the limit", () => {
  const { X, ni, nm } = model.CASE_B;
  for (const { G } of settings(figures["theorem-b-loss"])) {
    const P = model.groupB(G), L = excess(P, ni - nm, 0);
    near(P * L(X) * X, G, 1e-9, "hardening times creep strain");
    near(model.lowB(G)(X), ni * X - G, 1e-9, "limit at the end");
    for (let x = 0; x <= X; x += X / 50) assert.ok(model.pathB(G)(x) >= model.lowB(G)(x) - 1e-12 && model.pathB(G)(x) <= ni * x + 1e-12, `range at ${x}`);
  }
});

test("Theorem C: the drawn paths stay below the limit, and the one that starts at 0 below B", () => {
  for (const { a, B } of settings(figures["excess-decay"]))
    for (const path of model.PATHS_C(B, a))
      for (const [s, L] of model.pathC(...path)) {
        assert.ok(L <= model.limitC(B, a)(s) + 1e-5 && L >= -1e-5, `excess at ${s}`);
        if (path[1] === 0) assert.ok(L <= B + 1e-5, "start at 0");
      }
  near(model.limitC(0.5, 2)(Math.log(20)), 0.6, 1e-9, "strain that removes the excess");
});

test("Theorem D: creep strain per ln of the stress for a power law", () => {
  near(model.perStress(10, "grow")(1 / 16), 16 ** (1 / 9), 1e-9, "growing crack");
  near(model.perStress(10, "still")(1 / 16), 16 ** (-1 / 11), 1e-9, "stationary crack");
  // The creep rate r^(-np) integrated over the time of the step from r to r/2
  const step = (r, n, p) => { let sum = 0; for (let i = 0; i < 2000; i++) sum += (r * (1 - (i + 0.5) / 4000)) ** (-n * p) * (r / 4000); return sum; };
  for (const f of ["grow", "still"]) near(step(1 / 16, 7, model.FIELDS[f](7)) / step(1, 7, model.FIELDS[f](7)), model.perStress(7, f)(1 / 16), 1e-6, f);
});

test("the group in the two fields follows from its definition with the creep rate of the field", () => {
  for (const n of [4, 5, 12])
    for (const f of ["still", "grow"]) {
      const p = model.FIELDS[f](n), direct = (r) => (r ** (-n * p) * r) / p; // rate times r over p, at constant adaptation and speed
      near(model.groupAt[f](n)(1e-3), direct(1e-3) / direct(1), 1e-9, `${f} for n = ${n}`);
    }
});

test("the adaptation that the criterion needs, against the theorem with numbers", () => {
  near(model.needed(model.HIGH(5), 1)(150), 50000, 1e-12, "example of the page");
  for (const { d, w } of settings(figures["needed-adaptation"])) assert.ok(model.needed(model.HIGH(d), w)(300) > model.needed(model.LOW, w)(300), "order of the limits");
});

test("the sketch of the conjecture has the two powers and no jump", () => {
  for (const { q } of settings(figures["conjectured-field"])) {
    const f = model.conjecture(10 ** q, 10, 5), edge = 10 ** -q, slope = (x) => Math.log(f(x * 1.001) / f(x)) / Math.log(1.001);
    near(slope(edge * 2), -1 / 9, 1e-6, "outside"); near(slope(edge / 2), -1 / 4, 1e-6, "inside"); near(f(edge * 1.000001), f(edge), 1e-5, "joined");
    assert.ok((10 * f(1e-3)) / f(1e3) < model.HIGH(5) / model.LOW, "the stress of the sketch increases far less than the limits of the criterion need");
  }
});

test("the area of a step below the red line is the creep strain that is printed", () => {
  for (const { n, f } of settings(figures["equal-stress-steps"])) {
    const N = 4000, area = (from) => Array.from({ length: N }, (_, i) => model.perStress(n, f)(from * 2 ** -((i + 0.5) / N))).reduce((a, b) => a + b) / N;
    near(area(1 / 16) / area(1), model.perStress(n, f)(1 / 16), 1e-9, "ratio of the last and the first step");
  }
});
