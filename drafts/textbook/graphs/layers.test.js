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

test("dwell with follow-up: the layer leads the mean by at most its elastic strain at the start", () => {
  for (const v of settings(models.figures["follow-up-slices"])) {
    const first = v.tau / models.steel.mu;
    for (const r of models.dwell(v, models.early(10))) {
      const phi = v.phi, stiff = 1 - phi + phi * models.steel.mu;
      near(((1 - phi) * r.bulk + phi * models.steel.mu * r.layer) / stiff, r.mean, 1e-6, "mean creep strain");
      assert.ok(r.layer - r.mean <= first + 1e-6 && r.bulk - r.mean <= 1 + 1e-6, JSON.stringify(v));
    }
  }
});

test("slice in a dwell: the stored ratios of the creep strains, and the closed form against the solver", () => {
  const five = results(5), law = { mu: five.stiffness_ratio, rho: five.strength_ratio, n: five.exponent };
  for (const row of five.one_dwell.rows) {
    const v = { ...law, tau: row.start_over_bulk };
    for (const { bulk_relaxed_to: b, creep_over_bulk } of row.ratios) {
      const c = models.crept((b ** (1 - v.n) - 1) / (v.n - 1), v);
      near(c.slice / c.bulk / creep_over_bulk, 1, 1e-6, `start ${row.start_over_bulk}, bulk ${b}`);
    }
    if (row.bulk_stress_at_rate_crossover) near((1 + (v.n - 1) * models.equalRates(v)) ** (1 / (1 - v.n)), row.bulk_stress_at_rate_crossover, 1e-6, "crossover");
  }
  const v = { Z: 1, tau: 2, rho: 1.35, phi: 0.1, mu: 1.3, n: 8 }, [, end] = models.dwell(v, [0, 3]);
  near(models.crept(3, v).slice, end.layer, 1e-6, "closed form");
});

test("slice in a dwell: the criterion at all ends of the controls", () => {
  for (const v of all("slice-dwell", { view: "ratio" })) {
    const found = Array.from({ length: 101 }, (_, i) => models.crept(10 ** (-4 + i / 10), v)).map((c) => c.slice - c.bulk), e = 1e-9;
    const what = models.verdict(v);
    if (what === "more") assert.ok(Math.min(...found) >= -e, JSON.stringify(v));
    if (what === "less") assert.ok(Math.max(...found) <= e, JSON.stringify(v));
  }
});

test("cycles: the start of the dwell falls to its limit, and the two strain ranges separate the creep strains", () => {
  const five = results(5);
  for (const range of [1, 2, 2.5, 3, 4, 6]) for (const y of [1, 1.5, 2, 2.73]) {
    const s = models.starts(y, range, models.steel, 20000), limit = models.settled(y, range, models.steel.mu);
    for (let k = 2; k < s.length; k++) assert.ok(s[k] <= s[k - 1] + 1e-12 || models.steel.mu * range > 2 * y);
    assert.ok(s[19999] >= limit - 1e-9 && s[19999] - limit < 0.6, `${range} ${y} ${s[19999]} ${limit}`); // near zero the fall is slow
    if (limit > 0.9) near(s[19999], limit, 1e-9, "limit");
  }
  const row = five.stiffness.rows.find((r) => r.ratio > 1.3 && r.ratio < 1.4), [lo, hi] = models.limits(five.surface_yield, { mu: row.ratio, rho: five.strength_ratio });
  near(lo, row.surface_behind_up_to, 1e-9, "first range");
  near(hi, row.surface_ahead_from, 1e-9, "second range");
  for (const v of settings(models.figures["range-map"])) for (const range of [1, 1.5, 2, 2.5, 3, 4, 5, 7]) {
    const what = models.region({ ...v, range }), tau = models.settled(v.y, range, v.mu), bulk = models.settled(1, range, 1);
    if (what === "at most") assert.ok(tau <= Math.min(v.mu, v.rho) * bulk + 1e-9, JSON.stringify({ ...v, range }));
    if (what === "at least") assert.ok(tau >= Math.max(v.mu, v.rho) * bulk - 1e-9, JSON.stringify({ ...v, range }));
  }
});

test("tube: the stored study, equilibrium, and the stress ratio within the layer", () => {
  const four = results(4), n = four.creep_exponent;
  for (const row of four.steady_state.rows) {
    const s = row.by_shape.linear, b = row.radius_ratio, rho = 2 * s.mean_strength_by_thickness - 1.2, longer = (rho - 1) / (rho - 1.2); // the stored depth is that of 1.2 times the bulk
    const v = { b, depth: (longer * row.carburised_depth) / (row.outer_radius - row.inner_radius), rho, n, shape: "graded" }, on = models.tube(v), off = models.tube({ ...v, rho: 1, shape: "uniform" });
    near(on.slower / s.rate_reduction, 1, 1e-4, "rate");
    near(on.at(b).mises / off.at(b).mises / s.surface_stress_over_plain, 1, 1e-3, "surface"); // the study has rings of a finite width
    near(on.at(1).mises / off.at(1).mises / s.bore_stress_over_plain, 1, 1e-4, "bore");
    near(on.at(1).h, s.bore_triaxiality, 1e-4, "triaxiality of the bore");
  }
  for (const v of all("tube-stress", { view: "mises" })) {
    const on = models.tube(v), r = on.m + 0.3 * (v.b - on.m), e = 1e-5, slope = (on.at(r + e).radial - on.at(r - e).radial) / (2 * e), s = on.at(r), c = Math.sqrt(3);
    near(slope * r, s.hoop - s.radial, 1e-5, "equilibrium");
    near(on.at(1).radial, -1, 1e-12, "bore");
    near(on.at(v.b).radial, 0, 1e-12, "surface");
    near(on.at(v.b).h, 1 / c, 1e-9, "free surface");
    const bound = 1 / c - (v.n / c) * (1 - (r / v.b) ** (2 / v.n));
    if (v.shape === "uniform" || v.rho === 1) near(s.h, bound, 1e-9, "uniform layer");
    else assert.ok(s.h < bound, JSON.stringify(v));
  }
});

test("tube: the published factors at the free surface, and their order against the triaxiality", () => {
  const four = results(4), stored = four.steady_state.surface_factor, h = 1 / Math.sqrt(3);
  const names = ["ductility depends on rate", "ductility does not depend on rate", "Cocks and Ashby", "Wen and Tu", "Manjoine, first form", "Manjoine, second form", "Rice and Tracey"];
  models.factors(four.creep_exponent).forEach(([, , , f], i) => {
    near(f(h), stored[names[i]], 1e-9, names[i]);
    if (i > 1) near(f(1 / 3), 1, 1e-9, `${names[i]}, uniaxial`); // that of Spindler also depends on the largest principal stress
  });
  for (const n of [1, 5, 12]) for (const [name, , , f] of models.factors(n)) for (let x = 0.34; x < 0.7; x += 0.02) assert.ok(f(x) > f(x + 0.02), name);
});

test("chapter: the history of the stress repeats the starts of the dwells, and the damage keeps the allowance of the bars", () => {
  const stresses = models.history(2.73, models.steel, 3), starts = models.starts(2.73, 3, models.steel, 3);
  [0, 1, 2].forEach((k) => near(stresses.find(([t]) => t >= k + 0.06 - 1e-9)[1], starts[k], 1e-9, `start ${k}`));
  for (const v of settings(models.figures["layer-summary"])) {
    const list = models.surfaceDamage(v, [0, 0.01, 0.1, 1, 3]), unit = (100 * v.load) / 157000, slower = (1 - v.phi + v.phi * v.rho) ** 10;
    const start = models.steel.mu / (1 - v.phi + v.phi * models.steel.mu), steady = v.rho / (1 - v.phi + v.phi * v.rho), Z = 1 + (v.phi * models.steel.mu) / (1 - v.phi);
    const allowance = ((Z * (start - steady)) / models.steel.mu) * unit; // negative if the layer gains stress
    for (const p of list) assert.ok(p.creep - p.x / slower <= Math.max(0, allowance) + 1e-6 && p.creep - p.x / slower >= Math.min(0, allowance) - 1e-6, JSON.stringify(v));
  }
});

test("pictures of the ideas: equal strains, order of cracking, and the curves against their bounds", () => {
  const e = 1e-6;
  for (const { t } of settings(models.figures["strain-parts"])) {
    const p = models.parts(t), sum = (list) => list.reduce((s, [v]) => s + v, 0);
    near(sum(p.columns[0]), p.total, 1e-6, "strain of the bulk");
    near(sum(p.columns[1]), p.total, 1e-6, "strain of the layer");
    near(0.8 * p.sigma[0] + 0.2 * p.sigma[1], 1, 1e-6, "load");
  }
  for (const v of settings(models.figures["crack-order"])) {
    const { latest, earliest } = models.order(v);
    assert.equal(latest <= earliest + e, v.di + 2 * v.a <= 1 + e);
  }
  for (const { rho, phi } of settings(models.figures["stress-drift"])) {
    const s = rho / (1 - phi + phi * rho), { bulk, layer } = models.drift;
    near(bulk(s, phi), layer(s, rho), 1e-9, "steady creep");
    for (let x = 0.5; x < 2.75; x += 0.05) {
      if (x < 1) assert.ok(bulk(x, phi) >= layer(x, 1), "below the mean stress");
      if (x > s + e) assert.ok(bulk(x, phi) <= layer(x, rho), "above the limit");
    }
  }
  for (const v of settings(models.figures["layer-lag"])) for (const p of models.lagging(v, models.early(1))) {
    const lag = p.gained - p.layer;
    assert.ok(lag >= p.low - 1e-5 && lag <= p.high + 1e-5 && p.layer <= p.gained + 1e-5 && p.gained <= p.t + 1e-5, JSON.stringify({ ...v, ...p }));
  }
  for (const w of settings(models.figures["rates-in-dwell"])) {
    const v = { ...w, mu: 1, n: 6 }, f = models.straight(v), meet = models.equalRates(v), d = 1e-4;
    near(f.bulk(meet), f.slice(meet), 1e-9, "equal rates");
    for (const t of [0.01, 0.5, 20]) {
      const [a, b] = [models.crept(t * (1 - d), v), models.crept(t * (1 + d), v)], rate = (k) => (b[k] - a[k]) / (2 * d * t);
      for (const k of ["bulk", "slice"]) near(f[k](t) ** (-v.n / (v.n - 1)), rate(k), 1e-4, `creep rate of the ${k}`);
    }
  }
  for (const { rho, n } of settings(models.figures["layer-ratio"])) {
    const v = { b: 1.25, depth: 0.5, rho, n, shape: "graded" }, on = models.tube(v);
    for (let x = 0; x < 1; x += 0.1) {
      const r = on.m + x * (v.b - on.m), s = on.at(r), gap = s.radial / s.mises - models.uniformRatio(r, v);
      assert.ok(rho >= 1 ? gap <= e : gap >= -e, JSON.stringify({ rho, n, x, gap }));
    }
  }
});

test("three bars: the largest stress of the middle bar lies within the time shown, or is that of steady creep", () => {
  for (let k = 1; k <= 3; k += 0.1) {
    const long = Array.from({ length: 200 }, (_, i) => 1e-6 * 1e9 ** (i / 199)), r = models.three(k, [0, ...long]), y = r.states.map((s) => s[1]), top = y.indexOf(Math.max(...y));
    assert.ok([0, 1].includes(top) || long[top - 1] < 4 || y[top] - r.steady[1] < 1e-3, `${k}: ${long[top - 1]}`);
  }
});

test("layer formed under load: it can creep more than the layer formed before the load, as the page says", () => {
  const first = { phi: 0.08, mu: 1.3, n: 10 }, creep = (v, t) => { const [, s] = models.sequence({ ...first, ...v }, [0, t]).states; assert.ok(s[0] <= s[3] + 1e-6, "order of the stresses"); return s[1] / s[4]; };
  near(creep({ rho: 2.5, form: 3 }, 3), 2.5, 0.05, "long time of formation");
  assert.ok(creep({ rho: 1.35, form: 0.5 }, 0.1) > 1 && creep({ rho: 1.35, form: 0.5 }, 3) < 1, "the values with which the graph opens");
});

test("dwell with follow-up: the largest lead over the mean does not depend on the points at which it is read", () => {
  const lead = (v, k) => Math.max(...models.dwell(v, models.early(10, k)).map((x) => x.layer - x.mean));
  for (const v of settings(models.figures["follow-up-slices"])) near(lead(v, 400), lead(v, 4000), 5e-3, JSON.stringify(v));
});

test("tube: below the surface the stress ratio depends on the strength of a graded layer and not on that of a uniform one", () => {
  const at = (shape, rho) => { const on = models.tube({ b: 1.25, depth: 0.5, rho, n: 10, shape }), s = on.at(on.m + 1e-9); return s.radial / s.mises; };
  near(at("uniform", 1), at("uniform", 2), 1e-6, "uniform layer");
  assert.ok(at("graded", 2) < at("graded", 1) - 0.05, "graded layer");
});
