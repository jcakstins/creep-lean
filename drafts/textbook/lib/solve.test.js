const test = require("node:test"), assert = require("node:assert");
const { solve } = require("./solve");
const near = (found, known, tol, what) => assert.ok(Math.abs(found - known) <= tol * Math.abs(known), `${what}: ${found} and not ${known}`);
const times = (end, k = 200) => Array.from({ length: k + 1 }, (_, i) => (end * i) / k);

test("a relaxing bar with Norton creep follows its closed form", () => {
  for (const [n, end] of [[3, 1e4], [8.2, 1e5], [12, 1e6]]) {
    const start = 300, rate = (s) => -1e-2 * (s / start) ** n, t = times(end);
    const found = solve((_, [s]) => [rate(s)], [start], t);
    t.forEach((v, i) => near(found[i][0], start * (1 + ((n - 1) * 1e-2 * v) / start) ** (-1 / (n - 1)), 1e-5, `n = ${n}, t = ${v}`));
  }
});

test("two bars with one strain keep the load", () => {
  const E = [150, 200], share = [0.8, 0.2], A = [1, 0.05], n = 5, creep = (s, i) => A[i] * 1e-5 * (s / 100) ** n * 1e3;
  const rates = (_, s) => { const c = s.map(creep), total = (share[0] * E[0] * c[0] + share[1] * E[1] * c[1]) / (share[0] * E[0] + share[1] * E[1]); return s.map((_, i) => E[i] * (total - c[i])); };
  const found = solve(rates, [90, 120], times(1e4));
  for (const s of found) near(share[0] * s[0] + share[1] * s[1], 96, 1e-9, "load");
  const [a, b] = found[found.length - 1]; near(creep(a, 0), creep(b, 1), 1e-3, "equal rates in the steady state");
});

test("a rate that depends on time, and a smaller tolerance gives a smaller error", () => {
  const error = (tol) => Math.abs(solve((t, [y]) => [y * Math.cos(t)], [1], [0, 1, 10], { tol })[2][0] - Math.exp(Math.sin(10)));
  assert.ok(error(1e-10) < error(1e-4) && error(1e-10) < 1e-8);
});

test("a solution that does not exist is an error and not a curve", () => {
  assert.throws(() => solve((_, [y]) => [y * y], [1], [0, 2]), /steps/);
});

test("a redraw is fast enough for a slider", () => {
  const run = () => solve((_, [s, e]) => [-1e-2 * (s / 300) ** 9, 1e-7 * (s / 300) ** 9 + 0 * e], [300, 0], times(1e5));
  for (let i = 0; i < 5; i++) run();
  const begin = performance.now(); for (let i = 0; i < 20; i++) run();
  assert.ok((performance.now() - begin) / 20 < 25, "more than 25 ms");
});
