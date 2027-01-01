// The models of graphs/dwell-damage.js against the stored results of the study, closed forms and the bounds that the graphs draw.
const test = require("node:test"), assert = require("node:assert");
const { load, results, settings, near } = require("../lib/testing");
const { STEEL, relaxed, master, worst, smooth, shelved, reference, bound, coefficient, dwell, hardening, held, models, length, figures } = load("dwell-damage.js");
const study = results(1), powers = (a, b, k) => Array.from({ length: k + 1 }, (_, i) => 10 ** (a + ((b - a) * i) / k));

test("master curve and its maximum are those of the study", () => {
  const { curve, exponents } = study.master_curve;
  curve.relaxation_ratio.forEach((x, i) => near(master(x, 8.2, 0.28, 0), curve.damage_over_reference[i], 1e-7, `curve at ${x}`));
  for (const r of exponents) {
    const q = [r.creep_exponent, r.rate_exponent, r.stress_exponent], x = worst(...q);
    near(x, r.worst_relaxation_ratio, 1e-7, `ratio for ${q}`);
    near(master(x, ...q), r.peak, 1e-7, `maximum for ${q}`);
  }
});

test("damage, bound and lower-shelf estimate of a Norton dwell are those of the study", () => {
  for (const r of study.master_curve.bound.rows.filter((r) => r.model === "Norton creep")) {
    const d = { ...STEEL, s0: r.start_stress, Z: r.follow_up };
    near(shelved(d, r.hours), r.mean_law_damage, 1e-5, `damage for ${JSON.stringify(r)}`);
    near(bound(d, r.hours, true), Math.min(r.bound, r.lower_shelf_estimate), 1e-7, "bound");
  }
});

test("integration of the dwell follows the closed form and keeps the creep strain", () => {
  for (const { Z, n, s0, sp, k } of settings(figures["relaxation-solution"])) {
    const d = { E: STEEL.E, Z, n, s0, sp, r300: 10 ** k }, times = [0, 1, 50, 500, 2000], all = dwell(d, times);
    times.forEach((t, i) => {
      const [s, e] = all[i];
      if (!sp) near(s, s0 * relaxed({ ...d, A: d.r300 / 300 ** n }, t), 1e-4, `stress at ${t}`);
      assert.ok(s >= sp * (1 - 1e-6) && s <= s0, "stress between the primary stress and the start");
      near(e + s0 / d.E, d.r300 * (sp / 300) ** n * t + (Z / d.E) * (s0 - s) + s0 / d.E, 1e-4, `creep strain at ${t}`);
    });
  }
});

test("no creep coefficient passes the drawn bound", () => {
  for (const name of ["damage-against-rate", "bound-length"])
    for (const v of settings(figures[name])) {
      const d = { ...STEEL, s0: v.s0, Z: v.Z, low: v.low ? v.low / 100 : STEEL.low };
      for (const h of v.t ? [length(v.t)] : [10, 1e3, 1e5])
        for (const k of powers(-4, 5, 90)) {
          const a = { ...d, A: k * d.A };
          assert.ok(smooth(a, h) <= bound(d, h, false) * (1 + 1e-9), `without shelves, ${JSON.stringify(v)}, ${k}`);
          assert.ok(shelved(a, h) <= bound(d, h, true) * (1 + 1e-9), `with shelves, ${JSON.stringify(v)}, ${k}`);
        }
    }
});

test("the curve stays below its maximum at all settings", () => {
  for (const { n, n1, m1 } of settings(figures["master-curve"])) {
    const most = master(worst(n, n1, m1), n, n1, m1);
    for (const x of powers(-6, -1e-4, 300)) assert.ok(master(x, n, n1, m1) <= most * (1 + 1e-9), `${n} ${n1} ${m1} at ${x}`);
  }
});

test("three models of the ductility agree for one cast, and each is worst where the graph says", () => {
  for (const { s0, t, F } of settings(figures["three-ductilities"])) {
    const h = length(t), all = models({ s0 }).map(([, m]) => m), at = (m, k) => smooth({ ...m, A: k * STEEL.A }, h);
    for (const m of all) near(at(m, 1), at(all[1], 1), 1e-9, "damage of the tested cast");
    const inner = Math.min(F, Math.max(1 / F, coefficient(all[1], worst(8.2, 0.28, 0), h) / STEEL.A));
    for (const k of powers(-Math.log10(F), Math.log10(F), 40)) [F, inner, 1 / F].forEach((w, i) => assert.ok(at(all[i], k) <= at(all[i], w) * (1 + 1e-9), `model ${i}, ${k}`));
  }
});

test("reference damage and master curve give the damage", () => {
  for (const s0 of [150, 400]) for (const k of [0.01, 1, 100]) { const d = { ...STEEL, s0, Z: 3, A: k * STEEL.A, m1: 1.5 }; near(reference(d, 1500) * master(relaxed(d, 1500), d.n, d.n1, d.m1), smooth(d, 1500), 1e-9, "damage"); }
});

test("held mean stress: the critical ratio is that of the study", () => {
  const critical = study.constraint.cases[0].critical_constraint, falls = (chi) => powers(-1.5, -0.01, 400).some((x, i, all) => i && held(x, 8.2, 0.28, 0, chi) > held(all[i - 1], 8.2, 0.28, 0, chi) * (1 + 1e-9));
  near(held(0.5, 8.2, 0.28, 0, 0), master(0.5, 8.2, 0.28, 0), 1e-6, "without a held stress");
  assert.ok(falls(critical - 0.005) && !falls(critical + 0.005), `not at ${critical}`);
});

test("the damage lies between the two limits of the follow-up factor", () => {
  for (const { n1, m1, s0 } of settings(figures["damage-wedge"])) {
    const at = (Z) => smooth({ ...STEEL, s0, n1, m1, B: 1, Z }, 1500), p = 8.2 * (1 - n1) + m1;
    for (let Z = 1.5; Z <= 10; Z += 0.5) {
      assert.ok(at(Z) <= Z * at(1) * (1 + 1e-9), "at most in proportion");
      assert.ok(p >= 0 ? at(Z) >= at(1) * (1 - 1e-9) : at(Z) < at(1), `direction for ${p}`);
    }
  }
});

test("strain hardening with a primary load: both damages are those of the study", () => {
  study.counterexample.follow_ups.forEach((Z, i) => near(hardening(Z, false).at(-1)[2], study.counterexample.damage[i], 2e-3, `damage for ${Z}`));
  for (let Z = 2; Z <= 20; Z++) assert.ok(hardening(Z, true).at(-1)[2] >= hardening(Z - 1, true).at(-1)[2], "constant ductility");
});
