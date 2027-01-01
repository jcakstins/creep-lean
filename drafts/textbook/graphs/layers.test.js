// The models of layers.js against stored results and closed forms, and the drawn limits at all ends of the controls.
const test = require("node:test"), assert = require("node:assert"), { load, results, settings, near } = require("../lib/testing");
const models = load("layers.js");
/** The settings of a figure, without repeats in the choices that do not change its model. */
const all = (name, only) => settings(models.figures[name]).filter((v) => Object.entries(only).every(([k, x]) => v[k] === x));

test("bulk and layer: allowance and creep strain of the stored study", () => {
  const two = results(2), E = two.published_tests.modulus_as_received, n = two.published_tests.fitted_exponent, mu = two.cases.modulus_ratio;
  for (const r of two.cases.rows) {
    const unit = r.load / E, t = [0, (40 * r.time_constant * r.steady_rate) / unit];
    const found = models.pair({ phi: r.layer_share, mu, rho: r.strength_ratio, n, tau: r.tensile_ratio }, t);
    near(found.allowance * unit, r.allowance, 1e-9, "allowance");
    near((found.states[1][3] - t[1]) * unit, r.layer_excess_strain, 1e-3, "creep strain beyond steady creep");
  }
});

test("bulk and layer: the creep strains stay in the drawn limits", () => {
  for (const v of all("two-bar-creep", { view: "strain", law: "stress" })) {
    const t = models.early(3), r = models.run(v), sign = Math.sign(r.over[1]) || 1;
    r.states.forEach((s, i) => {
      const [bulk, layer] = [s[2] - t[i], s[3] - t[i]].map((x) => x * sign);
      assert.ok(layer > -1e-5 && layer < r.allowance + 1e-5 && bulk < 1e-5 && bulk > -r.allowance - 1e-5, JSON.stringify(v));
    });
  }
});

test("three bars: each stress stays in the drawn limits, and together they carry the load", () => {
  for (const { k } of all("three-bars", {})) {
    const r = models.three(k, models.early(4));
    for (const s of r.states) {
      near(0.6 * s[0] + 0.2 * s[1] + 0.2 * s[2], 1, 1e-9, "load");
      r.steady.forEach((y, i) => assert.ok(Math.abs(s[i] - y) <= r.allowance + 1e-6));
    }
  }
});

test("graded layer: surface stress over that of the uniform layer, near the stored values of round bars", () => {
  const stored = results(3).uniform_layer_damage.rows.find((r) => r.condition.startsWith("High Mn, 3000")).surface_over_mean_strength, peak = results(2).published_tests.rows[0].hardness_ratio;
  ["linear", "exponential", "erfc"].forEach((shape, i) => {
    const f = models.profile(shape, peak);
    near(f(1), 1.2, 1e-5, "hardness at the depth of the layer");
    near(f(0) / models.meanOf(f), stored[i], 0.01, shape); // the round bar weights the surface by a few per cent more
  });
});

test("slices: the creep strain stays in the drawn limits about the strain of the specimen", () => {
  for (const v of all("slice-strain", {})) {
    const r = models.ahead(v, 10 ** v.k), gained = r.end[0] - 1 + r.end[r.N]; // strain of the section since loading, from the bulk
    r.lead.forEach((x, i) => {
      near(r.end[r.N + i] - gained, x, 1e-6, "creep strain less strain of the specimen");
      assert.ok(Math.abs(x - r.over[i]) <= r.allowance + 1e-6, JSON.stringify(v));
    });
  }
});

test("layer that forms under load: limits of stress, lag and creep strain at all ends of the controls", () => {
  for (const v of all("layer-sequence", { view: "stress", end: "3" })) {
    if (v.rho < 1) continue;
    const t = models.early(3), r = models.sequence(v, t), e = 1e-5;
    r.states.forEach(([y, c, gained, y2, c2, gained2], i) => {
      const text = JSON.stringify({ ...v, t: t[i], y, c, gained, y2, c2 }), m = r.modulus(t[i]);
      assert.ok(y >= 1 - e && y <= r.limit + e, text);
      assert.ok(gained - c >= (y - 1) / m - e && gained - c <= (r.limit - 1) / r.modulus(0) - (r.limit - y) / m + e, text);
      assert.ok(c <= gained + e && gained <= t[i] + e, text);
      assert.ok(y <= y2 + e && c2 - c <= r.limit * (1 - 1 / v.mu) + e, text);
      if (r.begin <= r.limit) assert.ok(c2 <= gained2 + e && gained2 <= t[i] + e, text);
    });
  }
});

test("thin layer: the stored solution of the study", () => {
  const stored = results(8)["thin layer"], x = stored["creep without a layer"];
  const r = models.sequence({ phi: 1e-7, mu: 205 / 157, rho: 22 ** (1 / 10.18), n: 10.18, form: 0 }, [0, ...x]);
  x.forEach((_, i) => near(r.states[i + 1][1], stored["formed under load"][i], 2e-3, "creep strain"));
});

test("layer that grows inwards: the surface carries the most and creeps the least", () => {
  for (const v of settings(models.figures["layer-front"])) {
    const y = models.front(v, [0, Math.max(v.t, 1e-9)])[1], n = models.areas.length, gained = y[n], s = y.slice(0, n);
    near(models.areas.reduce((a, p, i) => a + p * s[i], 0), 1, 1e-6, "load");
    assert.ok(Math.min(...s) >= 0 && Math.max(...s) <= s[0] + 1e-6 && s[0] >= 1 - 1e-6 && s[n - 1] <= 1 + 1e-6, JSON.stringify(v));
    assert.ok(gained - (s[0] - 1) <= gained + 1e-6 && gained <= v.t + 1e-5, JSON.stringify(v));
  }
});
