// The models of layers.js against stored results and closed forms: node --test graphs/layers.test.js
const test = require("node:test"), assert = require("node:assert"), fs = require("fs"), path = require("path"), vm = require("vm");
const { solve } = require("../lib/solve");

/** Loads the graphs as a page does, without drawing them. */
function load() {
  const range = (a, b, k = 1) => Array.from({ length: Math.floor((b - a) / k + 1e-9) + 1 }, (_, i) => a + i * k), figures = {}, module = {};
  const Book = { solve, range, num: (v, d = 2) => (+v).toFixed(d), ticks: () => [], decades: () => [], figure: (name, f) => (figures[name] = f), data: (name) => JSON.parse(fs.readFileSync(path.join(__dirname, "../data", `${name}.json`), "utf8")) };
  vm.runInNewContext(fs.readFileSync(path.join(__dirname, "layers.js"), "utf8"), { Book, module });
  return { ...module.exports, figures };
}
const models = load(), ROOT = path.join(__dirname, "../../../series/papers");
const results = (part) => JSON.parse(fs.readFileSync(path.join(ROOT, fs.readdirSync(ROOT).find((f) => f.startsWith(`part-${part}-`)), "paper/results.json"), "utf8"));
const near = (found, known, tol, what) => assert.ok(Math.abs(found - known) <= tol * Math.abs(known), `${what}: ${found} and not ${known}`);
const ends = (c) => [c.min, c.max];

test("bulk and layer: allowance and creep strain of the stored study", () => {
  const two = results(2), E = two.published_tests.modulus_as_received, n = two.published_tests.fitted_exponent, mu = two.cases.modulus_ratio;
  for (const r of two.cases.rows) {
    const unit = r.load / E, t = [0, (40 * r.time_constant * r.steady_rate) / unit];
    const found = models.pair({ phi: r.layer_share, mu, rho: r.strength_ratio, n, tau: r.tensile_ratio }, t);
    near(found.allowance * unit, r.allowance, 1e-9, "allowance");
    near((found.states[1][3] - t[1]) * unit, r.layer_excess_strain, 1e-3, "creep strain beyond steady creep");
  }
});

test("bulk and layer: the limits hold at every corner of the controls", () => {
  const { tau, rho, phi, n } = models.figures["two-bar-creep"].controls;
  for (const a of [...ends(tau), 1, 2]) for (const b of [...ends(rho), 1.31, 2]) for (const c of ends(phi)) for (const d of ends(n)) {
    const t = models.early(3), r = models.pair({ phi: c, mu: 1.31, rho: b, n: d, tau: a }, t), sign = Math.sign(r.over[1]) || 1;
    r.states.forEach((s, i) => {
      const [bulk, layer] = [s[2] - t[i], s[3] - t[i]].map((v) => v * sign);
      assert.ok(layer > -1e-5 && layer < r.allowance + 1e-5 && bulk < 1e-5 && bulk > -r.allowance - 1e-5, `tau ${a} rho ${b} phi ${c} n ${d}`);
    });
  }
});

test("three bars: each stress stays within its limits and carries the load", () => {
  const { k } = models.figures["three-bars"].controls;
  for (let v = k.min; v <= k.max + 1e-9; v += k.step) {
    const r = models.three(v, models.early(4));
    for (const s of r.states) {
      near(0.6 * s[0] + 0.2 * s[1] + 0.2 * s[2], 1, 1e-9, "load");
      r.steady.forEach((y, i) => assert.ok(Math.abs(s[i] - y) <= r.allowance + 1e-6));
    }
  }
});
