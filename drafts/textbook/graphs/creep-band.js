// Graphs of [[creep-band]]: creep-band, two-solutions, trial-solution, yielding-and-residual-stress, changing-properties.
// The models have Young's modulus 1 and a mean stress of 1, and the unit of time is the redistribution time at that stress.
{
  const { num, ticks, decades, range } = Book, { abs, min, max, sqrt, log10, PI, sin, cos } = Math;
  const power = (x, n) => x < 0 ? -((-x) ** n) : x ** n;                                  // creep law of Norton with the sign of the stress
  const spaced = (from, to, k) => range(0, k).map(i => from * (to / from) ** (i / k));
  const sum = (v, f = x => x) => v.reduce((s, x, i) => s + f(x, i), 0);

  /** Two panels beside each other on a screen and one above the other on a phone. */
  /** Marks at a distance of 1, 2 or 5 times a power of ten, from zero. */
  const even = top => { const d = 10 ** Math.floor(Math.log10(top / 2.5)), step = d * [1, 2, 5, 10].find(m => top / (d * m) <= 5.01), k = Math.max(0, -Math.floor(Math.log10(step) + 1e-9)); return range(0, Math.floor(top / step + 1e-9)).map(i => [i * step, num(i * step, k)]); };
  const HIGH = w => w > 560 ? 372 : 660;
  const box = (g, i) => { const w = g.width, h = g.height; return w > 560 ? [i ? w / 2 + 52 : 54, 34, i ? w - 12 : w / 2 - 14, h - 50] : [54, i ? h / 2 + 34 : 34, w - 12, i ? h - 50 : h / 2 - 50]; };

  // ---------------------------------------------------------------- structures of fibres with one stress at each point
  /** Fibres with equal modulus 1. `share` are their shares of the area, `modes` the compatible strains, `load` the work of the load on each mode. */
  function structure(share, modes) {
    const N = share.length, K = modes.map(a => modes.map(b => sum(share, (f, i) => f * a[i] * b[i])));
    const det = K.length > 1 ? K[0][0] * K[1][1] - K[0][1] * K[1][0] : K[0][0];
    const inv = K.length > 1 ? [[K[1][1] / det, -K[0][1] / det], [-K[1][0] / det, K[0][0] / det]] : [[1 / det]];
    const strainOf = q => range(0, N - 1).map(i => sum(modes, (a, p) => a[i] * sum(q, (x, s) => inv[p][s] * x)));
    const R = range(0, N - 1).map(i => range(0, N - 1).map(j => share[j] * sum(modes, (a, p) => a[i] * sum(modes, (b, s) => inv[p][s] * b[j]))));
    /** Stresses for the elastic stresses `el` and the creep strains `c`. */
    const stress = (el, c) => el.map((s, i) => s + sum(R[i], (r, j) => r * c[j]) - c[i]);
    return { N, share, R, strainOf, stress };
  }
  /** Creep strains at the given times. `rate(i, stress, t)` is the creep rate of fibre i, `el` its stress without creep. */
  const creep = (S, el, rate, times, start = el.map(() => 0)) => Book.solve((t, c) => { const s = S.stress(el, c); return s.map((x, i) => rate(i, x, t)); }, start, times, { tol: 1e-7, small: 1e-4 });

  // ---------------------------------------------------------------- bound from a trial solution
  /** Largest value of (hat - x) (y - r) + cost |y| over the pairs of the band between x^n / F and F x^n. */
  function gap(hat, r, n, F, cost = 0) {
    let best = 0;
    for (const f of [F, 1 / F]) {
      const value = x => { const y = f * power(x, n); return (hat - x) * (y - r) + cost * abs(y); };
      const ends = [hat, power(r / f, 1 / n), 0], lo = min(...ends) - cost, hi = max(...ends) + cost, k = 8;
      let at = lo, top = -Infinity;
      for (let i = 0; i <= k; i++) { const x = lo + (hi - lo) * i / k, v = value(x); if (v > top) { top = v; at = x; } }
      let a = at - (hi - lo) / k, b = at + (hi - lo) / k;
      for (let i = 0; i < 14; i++) { const p = b - 0.618034 * (b - a), q = a + 0.618034 * (b - a); if (value(p) < value(q)) a = p; else b = q; }
      best = max(best, top, value((a + b) / 2));
    }
    return best;
  }
  /** Bound for fibre `at` at the end of `times`: of its strain (theorem for a displacement) or of its accumulated creep strain (theorem for the damage).
   * The trial creeps at the rate factor[i] (stress - shift)^n, and between two times at the constant mean rate, so that the trapezoidal rule is an upper bound. */
  function trialBound(S, q, modes, at, k, n, F, factor, times, { damage = false, shifted = true } = {}) {
    const unit = modes.map(a => a[at]), loaded = damage ? q : q.map((x, p) => x + k * unit[p]), el = S.strainOf(loaded), unitStress = S.strainOf(unit);
    const shift = unitStress.map((s, i) => !shifted ? 0 : damage ? (i === at ? k / S.share[i] : 0) : 2 * k * s);
    const c = creep(S, el, (i, s) => factor[i] * power(s - shift[i], n), times), stress = c.map(x => S.stress(el, x));
    let total = 0;
    for (let j = 1; j < times.length; j++) {
      const step = times[j] - times[j - 1];
      for (let i = 0; i < S.N; i++) {
        const r = (c[j][i] - c[j - 1][i]) / step, cost = damage && i === at ? k / S.share[i] : 0;
        total += S.share[i] * step * (gap(stress[j - 1][i], r, n, F, cost) + gap(stress[j][i], r, n, F, cost)) / 2;
      }
    }
    if (damage) return total / k;
    const end = c[c.length - 1];
    return el[at] + sum(S.R[at], (r, j) => r * end[j]) - k * unitStress[at] + total / k;
  }

  // ---------------------------------------------------------------- closed forms
  /** Creep strain of a region at fixed total length over its first elastic strain, with the follow-up Z, at the time x. */
  const relaxing = (x, n, Z) => n === 1 ? Z * (1 - Math.exp(-x / Z)) : Z * (1 - (1 + (n - 1) / Z * x) ** (-1 / (n - 1)));
  /** The least of Z/(2 S) + x S^n over S: the bound on the same creep strain from the stored energy. */
  const energyBound = (x, n, Z) => { const S = (Z / (2 * n * x)) ** (1 / (n + 1)); return Z / (2 * S) + x * S ** n; };

  // ================================================================ chapter page
  const PAIR = structure([0.5, 0.5], [[1, 1]]);
  Book.figure("band-cycle", {
    alt: "Stress and creep strain of the hotter-loaded bar of a component of two bars during start, hold and shut-down, for three creep rates of the band", height: HIGH,
    controls: {
      F: { label: "Scatter factor [[$bandfactor]] of the band", min: 1, max: 4, step: 0.1, value: 2 },
      s: { label: "Thermal stress at the start, over the stress from the load", min: 0, max: 1.5, step: 0.05, value: 0.8 },
      h: { label: "Duration of the hold, over [[$tred]]", min: 0.2, max: 4, step: 0.1, value: 2 } },
    draw({ F, s, h }, g) {
      const n = 5, r = 0.06 * h, times = [0, ...spaced(1e-4 * h, h, 60)];
      const run = f => creep(PAIR, [1 + s, 1 - s], (i, x) => f * power(x, n), times);
      const a = g.axes({ x: { from: -2 * r, to: h + 3 * r, ticks: [[0, "0"], [h, num(h, 1)]], label: "time, [[$t]]/[[$tred]]" }, y: { from: -1.6, to: 2.6, ticks: ticks(-1, 0, 1, 2), label: "(a) stress of bar 1" }, box: box(g, 0) });
      a.across(1, { colour: "ink" }); a.across(0, { colour: "soft", width: 1 });
      const runs = [[1 / F, "gold"], [1, "blue"], [F, "red"]].map(([f, c]) => [run(f), c]), top = Math.ceil(max(0.5, runs[2][0].at(-1)[0]) * 2.2) / 2;
      const b = g.axes({ x: { from: -2 * r, to: h + 3 * r, ticks: [[0, "0"], [h, num(h, 1)]], label: "time, [[$t]]/[[$tred]]" }, y: { from: 0, to: top, ticks: even(top), label: "(b) creep strain of bar 1" }, box: box(g, 1) });
      for (const [c, colour] of runs) {
        const stress = c.map(x => PAIR.stress([1 + s, 1 - s], x)[0]);
        a.line([[-r, 0], [0, 1 + s], ...times.map((t, i) => [t, stress[i]]), [h + r, stress.at(-1) - 1 - s], [h + 3 * r, stress.at(-1) - 1 - s]], { colour });
        b.line([[-r, 0], ...times.map((t, i) => [t, c[i][0]]), [h + 3 * r, c.at(-1)[0]]], { colour });
      }
      a.label(h * 0.97, 1, "from the load", { dy: 18, at: "end" });
    },
    legend: ({ F }) => [["line", "red", `highest creep rate, ${num(F, 1)} times the middle`], ["line", "blue", "middle creep rate"], ["line", "gold", `lowest creep rate, 1/${num(F, 1)} of the middle`], ["dash", "ink", "stress of the load alone"]],
    values: ({ F, s, h }) => {
      const at = f => creep(PAIR, [1 + s, 1 - s], (i, x) => f * power(x, 5), [0, h])[1], hi = at(F), lo = at(1 / F), stress = c => PAIR.stress([1 + s, 1 - s], c)[0];
      return [[num(hi[0] / lo[0], 2), "creep strain of bar 1 with the highest rate over that with the lowest"], [num(F * F, 2), "highest creep rate over the lowest at equal stress"], [num(stress(hi), 2), "stress at the end of the hold, highest rate"], [num(stress(hi) - 1 - s, 2), "residual stress after shut-down, highest rate"]];
    },
    caption: () => "Calculated on this page. Two equal bars between rigid plates carry a load. In operation bar 1 is cooler than bar 2 and is stretched by it. Load and temperatures are applied at the start and removed at the shut-down without yielding. During the hold both bars creep at the rate *f*·[[$norton]][[$sigma]]^{5} with *f* = 1/[[$bandfactor]], 1 or [[$bandfactor]]. Stresses are divided by the stress of the load, creep strains by the elastic strain at this stress, and times by the redistribution time [[$tred]] at this stress and the middle rate. Creep removes the thermal stress and not the stress of the load. After the shut-down the removed part remains as a residual stress of the opposite sign."
  });

  const PIPE = { hoop: "hoop strain at the corner at which the bores intersect", creep: "accumulated creep strain at the same corner", remote: "hoop strain of the pipe remote from the branch" };
  Book.figure("band-pipe", {
    alt: "Strains in a branched pipe for the middle of the band, the highest creep rate, the most adverse material found and two bounds", height: 250,
    choices: { q: { label: "Quantity", options: [["hoop", "hoop strain, corner"], ["creep", "creep strain, corner"], ["remote", "hoop strain, remote"]], value: "hoop" } },
    draw({ q }, g) {
      const rows = Book.data("creep-band").pipe[q], a = g.axes({ x: { from: 0.9, to: 3.3, ticks: ticks(1, 1.5, 2, 2.5, 3), label: "strain / strain of the middle creep rate" }, y: { from: 0, to: 2, label: " " }, box: [54, 14, g.width - 14, 200] });
      a.up(1, { colour: "soft" });
      rows.forEach((r, i) => {
        const y = 1.5 - i;
        g.text(8, a.Y(y) + 5, `${num(r.F, 1)}`, { bold: true });
        a.line([[r.fast, y], [r.steps, y]], { colour: "soft", width: 1.5 });
        a.point(r.fast, y, { colour: "red", size: 7, title: num(r.fast, 3) }); a.point(r.found, y, { colour: "gold", size: 7, title: num(r.found, 3) });
        g.raw(`<path d="M${a.X(r.bound).toFixed(1)} ${(a.Y(y) - 14).toFixed(1)}v28" stroke="var(--blue)" stroke-width="5"/><path d="M${a.X(r.steps).toFixed(1)} ${(a.Y(y) - 14).toFixed(1)}v28" stroke="var(--blue)" stroke-width="2" stroke-dasharray="4 3"/>`);
        a.point(1, y, { colour: "ink", size: 6, open: true });
      });
      g.text(8, 30, "[[$bandfactor]]");
    },
    legend: () => [["open", "ink", "middle creep rate"], ["dot", "red", "highest creep rate at all points"], ["dot", "gold", "most adverse material found in the band"], ["thick", "blue", "bound for every material in the band, trial solution improved by optimisation"], ["dash", "blue", "bound for every material in the band, trial solution in three steps"]],
    values: ({ q }) => Book.data("creep-band").pipe[q].map(r => [`${num(100 * (r.bound / r.found - 1), 1)} %`, `bound after optimisation above the most adverse material found, [[$bandfactor]] = ${num(r.F, 1)}`]),
    caption: ({ q }) => `Branched pipe of X20Cr13 steel at 500 °C and an internal pressure of 30 MPa after 5,000 hours, calculated with 5,556 finite elements of ten nodes: ${PIPE[q]}. At every point the creep rate lies between 1/[[$bandfactor]] and [[$bandfactor]] times [[$norton]] [[$mises]]^{[[$n]]} with [[$n]] = 7.82. Each bound follows from one trial solution and holds for the finite element model. The trial solution in three steps is described in [[trial-solution]]. At the corner the highest creep rate at all points does not give the largest strain. Data: results of the calculation in the folder of the theory, paper/pipe.json.`
  });

  // ================================================================ two solutions
  const THREE = structure([1 / 3, 1 / 3, 1 / 3], [[1, 1, 1]]), BARS = [1.7, 0.9, 0.4];
  const turns = [[0.61, 0.13, 0.84, 0.35, 0.97, 0.22, 0.55, 0.08], [0.2, 0.78, 0.41, 0.93, 0.05, 0.66, 0.3, 0.88], [0.9, 0.33, 0.1, 0.71, 0.48, 0.99, 0.17, 0.52]];
  const MATERIAL = {
    first: (F, i) => i ? F : 1 / F, others: (F, i) => i ? 1 / F : F,
    hardens: (F, i, t) => F ** (1 - 2 * min(1, t / 0.8)), random: (F, i, t) => F ** (2 * turns[i][min(7, Math.floor(t / 0.25))] - 1) };
  const barRun = (F, n, f, times) => { // the random material changes at fixed times, so that each piece is solved on its own
    let c = [0, 0, 0]; const out = [c];
    for (let j = 1; j < times.length; j++) { const t = (times[j] + times[j - 1]) / 2; c = creep(THREE, BARS, (i, s) => f(F, i, t) * power(s, n), [times[j - 1], times[j]], c)[1]; out.push(c); }
    return out;
  };
  Book.figure("band-bars", {
    alt: "Creep strain and stress of one of three parallel bars, for the slow solution, the fast solution and a material in the band", height: HIGH,
    controls: { F: { label: "Scatter factor [[$bandfactor]] of the band", min: 1, max: 4, step: 0.1, value: 2 }, n: { label: "Stress exponent [[$n]]", min: 1, max: 8, step: 1, value: 4 } },
    choices: { m: { label: "Material in the band", options: [["first", "bar 1 slow, others fast"], ["others", "bar 1 fast, others slow"], ["hardens", "fast at first, then slow"], ["random", "irregular"]], value: "first" } },
    draw({ F, n, m }, g) {
      const times = range(0, 48).map(i => 2 * (i / 48) ** 2), lo = barRun(F, n, f => 1 / f, times), hi = barRun(F, n, f => f, times), c = barRun(F, n, MATERIAL[m], times);
      const top = hi[48][0], up = top > 6 ? 10 : top > 4 ? 6 : 4;
      const a = g.axes({ x: { from: 0, to: 2, ticks: ticks(0, 0.5, 1, 1.5, 2), label: "time, [[$t]]/[[$tred]]" }, y: { from: 0, to: max(up, Math.ceil(top)), ticks: even(max(up, Math.ceil(top))), label: "(a) creep strain of bar 1" }, box: box(g, 0) });
      const P = k => times.map((t, i) => [t, k[i][0]]), stress = k => times.map((t, i) => [t, THREE.stress(BARS, k[i])[0]]);
      a.area([...P(lo), ...P(hi).reverse()], { colour: "blue" });
      a.line(P(lo), { colour: "gold" }); a.line(P(hi), { colour: "red" }); a.line(P(c), { colour: "ink", dash: true });
      const b = g.axes({ x: { from: 0, to: 2, ticks: ticks(0, 0.5, 1, 1.5, 2), label: "time, [[$t]]/[[$tred]]" }, y: { from: 0, to: 3, ticks: ticks(0, 1, 2, 3), label: "(b) stress of bar 1" }, box: box(g, 1) });
      b.line(stress(lo), { colour: "gold" }); b.line(stress(hi), { colour: "red" }); b.line(stress(c), { colour: "ink", dash: true });
    },
    legend: () => [["line", "gold", "slow solution: lowest creep rate in all bars"], ["line", "red", "fast solution: highest creep rate in all bars"], ["dash", "ink", "selected material in the band"], ["area", "blue", "range of Theorem 1"]],
    values: ({ F, n, m }) => { const times = range(0, 48).map(i => 2 * (i / 48) ** 2), at = f => barRun(F, n, f, times)[48], [lo, c, hi] = [at(f => 1 / f), at(MATERIAL[m]), at(f => f)]; return [[num(lo[0], 2), "creep strain at the end, slow solution"], [num(c[0], 2), "selected material"], [num(hi[0], 2), "fast solution"]]; },
    caption: () => "Calculated on this page. Three equal bars in parallel carry a steady load. Their stresses at the start are 1.7, 0.9 and 0.4 times the mean stress because of steady thermal strains. In each bar the creep rate lies between 1/[[$bandfactor]] and [[$bandfactor]] times [[$norton]] [[$sigma]]^{[[$n]]}. Stresses are divided by the mean stress, creep strains by the elastic strain at the mean stress. The creep strain of each material lies in the shaded range. Its stress can lie outside the stresses of the two solutions."
  });

  const FIBRES = structure([1 / 3, 1 / 3, 1 / 3], [[1, 1, 1], [1, 0, -1]]);
  const steadyExtra = (k, n) => { const q = (2 / (1 + k)) ** (1 / n); return (q - 1) / (1 + 2 * q); };
  Book.figure("band-fibres", {
    alt: "Creep strain of fibre 1 over that of the fast solution against time, and creep rate over the depth of the section in the steady state", height: HIGH,
    controls: { k: { label: "Creep rate of fibre 3 over that of fibres 1 and 2 at equal stress", min: 0, max: 1, step: 0.05, value: 0.5 }, n: { label: "Stress exponent [[$n]]", min: 1, max: 10, step: 1, value: 1 } },
    draw({ k, n }, g) {
      const times = [0, ...spaced(0.01, 30, 60)], c = creep(FIBRES, [1, 1, 1], (i, s) => (i === 2 ? k : 1) * power(s, n), times);
      const a = g.axes({ x: { from: 0.01, to: 30, log: true, ticks: [[0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"]], label: "time, [[$t]]/[[$tred]]" }, y: { from: 0.95, to: 1.3, ticks: ticks(1, 1.1, 1.2, 1.3), label: "(a) creep strain of fibre 1 / fast solution" }, box: box(g, 0) });
      const steady = (1 + steadyExtra(k, n)) ** n;
      a.across(1, { colour: "red", width: 2.5, dash: false }); a.across(steady, { colour: "ink" }); a.line(times.slice(1).map((t, i) => [t, c[i + 1][0] / t]), { colour: "blue" });
      const x = steadyExtra(k, n), rates = [(1 + x) ** n, (1 - 2 * x) ** n, k * (1 + x) ** n], stress = [1 + x, 1 - 2 * x, 1 + x];
      const b = g.axes({ x: { from: 0, to: 1.4, ticks: ticks(0, 0.5, 1), label: "steady state, over the fast solution" }, y: { from: -1.5, to: 1.5, ticks: [[1, "1"], [0, "2"], [-1, "3"]], label: "(b) fibre" }, box: box(g, 1) });
      b.up(1, { colour: "red", width: 2.5, dash: false }); b.line([[rates[0], 1], [rates[2], -1]], { colour: "blue" });
      rates.forEach((r, i) => b.point(r, 1 - i, { colour: "blue", size: 7 })); stress.forEach((s, i) => b.point(s, 1 - i, { colour: "gold", size: 7, open: true }));
    },
    legend: () => [["line", "red", "fast solution: all three fibres creep equally"], ["line", "blue", "material with a slow fibre 3: creep strain, creep rate"], ["open", "gold", "the same material: stress"], ["dash", "ink", "steady state by [[:steadyfibres]]"]],
    values: ({ k, n }) => { const x = steadyExtra(k, n); return [[`${num(100 * ((1 + x) ** n - 1), 1)} %`, "higher creep rate of fibre 1 in the steady state"], [num(1 + x, 3), "stress of fibres 1 and 3 over the mean stress"], [num(1 - 2 * x, 3), "stress of fibre 2 over the mean stress"]]; },
    caption: () => "Calculated on this page. Three equal fibres carry a steady tension. The section remains plane and can rotate. Fibres 1 and 2 creep at the rate [[$norton]] [[$sigma]]^{[[$n]]}, and fibre 3, which is made of a slower material, at a fraction of it. The slow fibre restrains its side, the section rotates, and fibre 1 creeps faster than in the solution with the highest creep rate at all points."
  });

  // ================================================================ trial solution
  const law = (x, f, n) => f * power(x, n);
  /** The gap and the pair of the band that gives it. On each curve the product is positive only between the trial stress and the stress at which the curve has the trial rate. */
  function widest(hat, r, n, F) {
    let best = [0, hat, r];
    for (const f of [F, 1 / F]) { const end = (r / f) ** (1 / n); for (let i = 0; i <= 2000; i++) { const x = hat + (end - hat) * i / 2000, y = law(x, f, n), v = (hat - x) * (y - r); if (v > best[0]) best = [v, x, y]; } }
    return best;
  }
  Book.figure("band-gap", {
    alt: "Band of creep rates in linear axes, a trial solution as a point, and the largest rectangle between the point and a pair of the band", height: 400,
    controls: { s: { label: "Stress of the trial solution", min: 0.3, max: 1.5, step: 0.01, value: 1.2 }, r: { label: "Creep rate of the trial solution", min: 0, max: 2.5, step: 0.02, value: 0.7 }, F: { label: "Scatter factor [[$bandfactor]] of the band", min: 1, max: 3, step: 0.05, value: 1.5 }, n: { label: "Stress exponent [[$n]]", min: 1, max: 6, step: 1, value: 3 } },
    draw({ s, r, F, n }, g) {
      const a = g.axes({ x: { from: 0, to: 1.6, ticks: ticks(0, 0.5, 1, 1.5), label: "stress" }, y: { from: 0, to: 3, ticks: ticks(0, 1, 2, 3), label: "creep rate" } });
      const clip = f => range(0, 200).map(i => 1.6 * i / 200).map(x => [x, min(3, law(x, f, n))]);
      a.area([...clip(F), ...clip(1 / F).reverse()], { colour: "blue" });
      a.curve(x => law(x, F, n), { colour: "red" }); a.curve(x => law(x, 1 / F, n), { colour: "gold" });
      const [v, x, y] = widest(s, r, n, F);
      if (v > 1e-6) { const q = min(y, 3), p = min(x, 1.6); a.area([[p, r], [s, r], [s, q], [p, q]], { colour: "violet", fade: 0.35 }); a.point(x, y, { colour: "violet", size: 7 }); }
      a.point(s, r, { colour: "ink", size: 8 });
      a.label(s, r, "trial", { dx: s > 1.3 ? -12 : 12, dy: 20, at: s > 1.3 ? "end" : "start", bold: true });
    },
    legend: () => [["line", "red", "upper curve [[$uppercurve]]"], ["line", "gold", "lower curve [[$lowercurve]]"], ["area", "blue", "band"], ["dot", "ink", "trial solution: its stress and creep rate"], ["full", "violet", "gap [[$gap]]: largest rectangle to a pair of the band"]],
    values: ({ s, r, F, n }) => { const [v, x, y] = widest(s, r, n, F); return [[num(v, 3), "gap [[$gap]]"], [`${num(x, 2)}, ${num(y, 2)}`, `stress and creep rate of the pair with the largest rectangle${x > 1.6 || y > 3 ? ". It lies outside the axes" : ""}`]]; },
    caption: () => "Calculated on this page for one stress. The band lies between 1/[[$bandfactor]] and [[$bandfactor]] times the curve *x*^{[[$n]]}, in arbitrary units of stress and creep rate. A pair of the band contributes only if it has a lower stress and a higher creep rate than the trial solution, or a higher stress and a lower creep rate. If the pair lies outside the axes, the rectangle is cut off at their edge. For [[$bandfactor]] = 1 and a trial solution on the curve the gap is zero."
  });

  const LOAD = [1, 0.2 * 2 / 3], MODES = [[1, 1, 1], [1, 0, -1]], FREE = structure([1 / 3, 1 / 3, 1 / 3], MODES), AT = 2;
  const COMBINATIONS = range(0, 7).map(b => [b & 1, b >> 1 & 1, b >> 2 & 1]);
  const KEPT = {};
  /** Strain or accumulated creep strain of fibre 3 in the eight materials with the highest or the lowest rate in each fibre. */
  function found(F, n, T, damage) {
    const key = [F, n, T, damage].join();
    if (KEPT.key === key) return KEPT.value;
    const el = FREE.strainOf(LOAD), value = f => { const c = creep(FREE, el, (i, s) => f[i] * power(s, n), [0, T])[1]; return damage ? c[AT] : el[AT] + sum(FREE.R[AT], (r, j) => r * c[j]); };
    const all = COMBINATIONS.map(b => b.map(x => x ? F : 1 / F)).map(f => [value(f), f]).sort((p, q) => q[0] - p[0]);
    KEPT.key = key;
    return KEPT.value = { middle: value([1, 1, 1]), fast: value([F, F, F]), largest: all[0][0], factor: all[0][1] };
  }
  const CURVES = {};
  function bounds(F, n, T, damage) {
    const key = [F, n, T, damage].join();
    if (CURVES.key === key) return CURVES.value;
    const f = found(F, n, T, damage), times = range(0, 8).map(i => T * (i / 8) ** 2), ks = spaced(0.02, 2, 28);
    const curve = (factor, shifted) => ks.map(k => [k, trialBound(FREE, LOAD, MODES, AT, k, n, F, factor, times, { damage, shifted }) / f.middle]);
    CURVES.key = key;
    return CURVES.value = { ...f, chosen: curve(damage ? [1, 1, 1] : f.factor, true), plain: curve([1, 1, 1], false) };
  }
  const least = curve => curve.reduce((b, p) => p[1] < b[1] ? p : b);
  Book.figure("band-factor", {
    alt: "Bound on the strain or the creep strain of fibre 3 against the chosen number k, for two trial solutions", height: 400,
    controls: { F: { label: "Scatter factor [[$bandfactor]] of the band", min: 1, max: 2, step: 0.05, value: 1.5 }, T: { label: "Time [[$finaltime]]/[[$tred]]", min: 0.2, max: 3, step: 0.1, value: 1 } },
    choices: { q: { label: "Quantity", options: [["strain", "strain of fibre 3"], ["damage", "damage of fibre 3"]], value: "strain" }, n: { label: "Stress exponent", options: [["1", "[[$n]] = 1"], ["3", "[[$n]] = 3"], ["5", "[[$n]] = 5"]], value: "5" } },
    draw({ F, T, q, n }, g) {
      const b = bounds(F, +n, T, q === "damage"), top = max(2, Math.ceil(2 * max(1.25 * b.largest / b.middle, 1.15 * least(b.chosen)[1])) / 2);
      const a = g.axes({ x: { from: 0.02, to: 2, log: true, ticks: ticks(0.02, 0.05, 0.1, 0.2, 0.5, 1, 2), label: "chosen number over the mean stress, [[$trialfactor]]/[[$sigma]]" }, y: { from: 0.8, to: top, ticks: range(1, top, 0.5).map(v => [v, num(v, 1)]), label: `${q === "damage" ? "damage" : "strain"} / middle creep rate` } });
      a.across(b.fast / b.middle, { colour: "red", width: 2 }); a.across(b.largest / b.middle, { colour: "gold", width: 2.5, dash: false });
      a.line(b.plain, { colour: "soft" }); a.line(b.chosen, { colour: "blue" });
      const p = least(b.chosen), m = least(b.plain); a.point(...p, { colour: "blue", size: 7 }); a.point(...m, { colour: "soft", size: 7 });
    },
    legend: ({ q }) => [["line", "blue", q === "damage" ? "bound, trial solution with the middle rate at a reduced stress" : "bound, trial solution with the rates of the most adverse material at a reduced stress"], ["line", "soft", "bound, trial solution with the middle creep rate"], ["line", "gold", "largest value of the eight materials"], ["dash", "red", "highest creep rate in all fibres"]],
    values: ({ F, T, q, n }) => { const b = bounds(F, +n, T, q === "damage"), p = least(b.chosen); return [[num(p[1], 2), "least bound"], [num(b.largest / b.middle, 2), "largest value of the eight materials"], [num(b.fast / b.middle, 2), "highest creep rate in all fibres"], [num(p[0], 2), "[[$trialfactor]]/[[$sigma]] of the least bound"]]; },
    caption: ({ q }) => `Calculated on this page. Section of three equal fibres under tension with a small bending moment, free to extend and to rotate. Without creep the stresses are 1.2, 1 and 0.8 times the mean stress. The creep rate of each fibre lies between 1/[[$bandfactor]] and [[$bandfactor]] times [[$norton]] [[$sigma]]^{[[$n]]}. ${q === "damage" ? "The damage of fibre 3, the least stressed, is bounded by Theorem 2." : "The strain of fibre 3, the least stressed, is bounded by Theorem 1."} All values are divided by that of the middle creep rate. The eight materials have the highest or the lowest creep rate in each fibre. Every [[$trialfactor]] and every trial solution gives a bound for all materials in the band.`
  });

  // ================================================================ yielding and residual stress
  Book.figure("band-flow", {
    alt: "Circle as the yield surface, a stress on it with the direction of plastic flow, and another stress inside it", height: w => min(w, 520) * 0.72,
    controls: { q: { label: "Size of the other stress over the size [[$yieldsize]] of the surface", min: 0, max: 1, step: 0.02, value: 0.8 }, a: { label: "Angle between the two stresses, degrees", min: -180, max: 180, step: 5, value: 50 } },
    draw({ q, a }, g) {
      const R = g.height * 0.38, x = g.width * 0.42, y = g.height * 0.5, at = 0.35, X = x + R * cos(at), Y = y - R * sin(at), u = x + q * R * cos(at + a * PI / 180), v = y - q * R * sin(at + a * PI / 180);
      const px = cos(at), py = -sin(at), tx = -py, ty = px, L = R * 1.15;
      g.raw(`<circle cx="${x}" cy="${y}" r="${R.toFixed(1)}" fill="var(--wash)" stroke="var(--ink)" stroke-width="2"/>`);
      g.raw(`<path d="M${(X - tx * L).toFixed(1)} ${(Y - ty * L).toFixed(1)}L${(X + tx * L).toFixed(1)} ${(Y + ty * L).toFixed(1)}" stroke="var(--soft)" stroke-width="1.5" stroke-dasharray="6 4"/>`);
      const d = (u - X) * px + (v - Y) * py; // component along the flow, never positive
      g.raw(`<path d="M${X.toFixed(1)} ${Y.toFixed(1)}L${(X + d * px).toFixed(1)} ${(Y + d * py).toFixed(1)}" stroke="var(--violet)" stroke-width="6"/>`);
      g.raw(`<path d="M${(X + d * px).toFixed(1)} ${(Y + d * py).toFixed(1)}L${u.toFixed(1)} ${v.toFixed(1)}" stroke="var(--violet)" stroke-width="1.5" stroke-dasharray="3 3"/>`);
      g.arrow(X, Y, X + px * 62, Y + py * 62, { colour: "red", width: 3 });
      g.dot(x, y, { colour: "soft", size: 3 }); g.dot(X, Y, { colour: "red", size: 7 }); g.dot(u, v, { colour: "blue", size: 7 });
      g.text(X + px * 62 + 6, Y + py * 62 - 4, g.width > 560 ? "plastic flow" : "flow"); g.text(X + 10, Y + 20, "[[$effectivestress]]"); g.text(x, y + R + 22, "yield surface", { at: "middle" });
    },
    legend: () => [["dot", "red", "effective stress of the material that flows"], ["arrow", "red", "direction of its plastic flow"], ["dot", "blue", "effective stress of the trial solution, inside the surface"], ["thick", "violet", "component of the difference along the flow"]],
    values: ({ q, a }) => [[num(q * cos(a * PI / 180) - 1, 2), "work of the difference of the two stresses on the plastic flow, over [[$yieldsize]] times the size of the flow"]],
    caption: () => "Plane of the stress deviators. The material flows outwards, perpendicular to the yield surface. All stresses inside the surface lie on the inner side of the tangent, so that the difference between such a stress and the stress of the material never does positive work on the flow."
  });

  Book.figure("band-steady", {
    alt: "Mean creep strain of two bars under a steady load against time, with the bound from a stress field in equilibrium", height: 400,
    controls: { s: { label: "Residual stress at the start over the mean stress", min: 0, max: 1.5, step: 0.05, value: 0.9 }, n: { label: "Stress exponent [[$n]]", min: 1, max: 8, step: 1, value: 5 }, F: { label: "Scatter factor [[$bandfactor]] of the band", min: 1, max: 3, step: 0.1, value: 1.5 } },
    draw({ s, n, F }, g) {
      const T = 3, times = [0, ...spaced(1e-4, T, 60)], top = Math.ceil(F * T + n * s * s / 2), k = top > 12 ? 5 : top > 6 ? 2 : 1;
      const a = g.axes({ x: { from: 0, to: T, ticks: ticks(0, 1, 2, 3), label: "time, [[$t]]/[[$tred]]" }, y: { from: 0, to: top, ticks: range(0, top, k).map(v => [v, v]), label: "mean creep strain of the two bars" } });
      const run = f => { const el = [1 + s, 1 - s]; return Book.solve((t, y) => { const q = PAIR.stress(el, y), r = q.map((x, i) => f[i] * power(x, n)); return [...r, ...r.map(abs)]; }, [0, 0, 0, 0], times, { small: 1e-4 }).map((y, i) => [times[i], (y[2] + y[3]) / 2]); };
      a.line([[0, n * s * s / 2], [T, F * T + n * s * s / 2]], { colour: "blue", width: 3 }); a.line([[0, 0], [T, F * T]], { colour: "soft", dash: true, width: 2 });
      a.line(run([F, F]), { colour: "red" }); a.line(run([F, 1 / F]), { colour: "gold" }); a.line(run([1, 1]), { colour: "ink" });
    },
    legend: () => [["line", "blue", "bound of [[:steadyuniform]]"], ["line", "red", "highest creep rate in both bars"], ["line", "gold", "highest rate in bar 1, lowest in bar 2"], ["line", "ink", "middle creep rate"], ["dash", "soft", "highest creep rate without the residual stress"]],
    values: ({ s, n, F }) => [[num(F * 3, 2), "contribution of the load at the time 3 [[$tred]]"], [num(n * s * s / 2, 2), "contribution of the initial state, at all times"]],
    caption: () => "Calculated on this page. Two equal bars in parallel carry a steady load. A residual stress is added in bar 1 and subtracted in bar 2. The creep rate has the direction of the stress and is at most [[$bandfactor]] [[$norton]] |[[$sigma]]|^{[[$n]]}. The bound uses the uniform stress of the load as the field in equilibrium. Creep strain is here the accumulated magnitude, also in a bar that is in compression at first. It is divided by the elastic strain at the mean stress. Its mean divided by the ductility is the mean damage."
  });

  Book.figure("band-residual", {
    alt: "Creep strain of a region under a self-equilibrated stress against time, for the lowest and the highest creep rate, with the bound from the stored energy and the creep under a dead load", height: 410,
    controls: { Z: { label: "Elastic follow-up [[$followup]]", min: 1, max: 6, step: 0.1, value: 2 }, n: { label: "Stress exponent [[$n]]", min: 2, max: 10, step: 1, value: 6 }, F: { label: "Scatter factor [[$bandfactor]] of the band", min: 1, max: 4, step: 0.1, value: 2 } },
    draw({ Z, n, F }, g) {
      const a = g.axes({ x: { from: 1e-2, to: 1e4, log: true, ticks: decades(-2, 4), label: "time, [[$t]]/[[$tred]]" }, y: { from: 0, to: 8, ticks: ticks(0, 2, 4, 6, 8), label: "creep strain / first elastic strain" } });
      a.across(Z, { colour: "ink" }); a.label(0.012, Z, "all of the stored stress relaxed", { dy: -7 });
      a.area([...spaced(1e-2, 1e4, 100).map(x => [x, relaxing(F * x, n, Z)]), ...spaced(1e-2, 1e4, 100).reverse().map(x => [x, relaxing(x / F, n, Z)])], { colour: "red" });
      a.curve(x => relaxing(F * x, n, Z), { colour: "red" }); a.curve(x => relaxing(x / F, n, Z), { colour: "gold" }); a.curve(x => energyBound(F * x, n, Z), { colour: "blue", width: 3 });
      a.curve(x => F * x, { colour: "soft", dash: true, width: 2, to: 8 / F }); a.curve(x => x / F, { colour: "soft", dash: true, width: 2, to: min(1e4, 8 * F) });
    },
    legend: () => [["line", "blue", "bound of Theorem 4 (b) for the highest creep rate"], ["line", "red", "highest creep rate, stress relaxes"], ["line", "gold", "lowest creep rate, stress relaxes"], ["dash", "soft", "the same two creep rates under a dead load"], ["dash", "ink", "limit [[$followup]] at complete relaxation"]],
    values: ({ Z, n, F }) => [[num(relaxing(F, n, Z) / relaxing(1 / F, n, Z), 2), "creep strain with the highest over that with the lowest rate at [[$t]] = [[$tred]]"], [num(relaxing(F * 100, n, Z) / relaxing(100 / F, n, Z), 2), "the same at 100 [[$tred]]"], [num(F * F, 2), "the same under a dead load"], [num(energyBound(F * 100, n, Z) / relaxing(F * 100, n, Z), 2), "bound over the creep strain at 100 [[$tred]]"]],
    caption: () => "Calculated on this page from [[:followupstrain]] and [[:energybound]]. A bar is held at its ends. A short region with a reduced section creeps at a rate between 1/[[$bandfactor]] and [[$bandfactor]] times [[$norton]] [[$sigma]]^{[[$n]]}, and the remainder of the bar stays elastic and stores energy. [[$followup]] is the creep strain of the region divided by the decrease of its elastic strain. The unit of time is the redistribution time at the initial stress of the region."
  });

  // ================================================================ changing properties
  Book.figure("band-forms", {
    alt: "Stress against strain of a bar that is strained, becomes stiffer at constant strain and is then unloaded", height: 380,
    controls: { E: { label: "Young's modulus after the change over that before", min: 1, max: 3, step: 0.05, value: 1.8 } },
    choices: { f: { label: "Form of the elastic law", options: [["total", "total form"], ["rate", "rate form"]], value: "total" } },
    draw({ E, f }, g) {
      const a = g.axes({ x: { from: 0, to: 1.25, ticks: [[0, "0"], [1, "1"]], label: "strain / largest strain" }, y: { from: 0, to: 3.2, ticks: ticks(0, 1, 2, 3), label: "stress / stress at the end of loading" } });
      if (f === "total") {
        a.area([[0, 0], [1, 1], [1, E]], { colour: "violet", fade: 0.3 }); a.line([[0, 0], [1, 1]], { colour: "blue" }); a.line([[1, 1], [1, E]], { colour: "gold", width: 4 }); a.line([[1, E], [0, 0]], { colour: "red" });
      } else {
        a.area([[0, 0], [1, 1], [1 - 1 / E, 0]], { colour: "gold", fade: 0.3 }); a.line([[0, 0], [1, 1]], { colour: "blue" }); a.line([[1, 1], [1 - 1 / E, 0]], { colour: "red" }); a.point(1, 1, { colour: "gold", size: 8 });
        a.point(1 - 1 / E, 0, { colour: "ink", size: 6 });
      }
      a.label(0.45, 0.45, "1", { dx: 8, dy: 16 }); a.label(1, f === "total" ? (1 + E) / 2 : 1, "2", { dx: 12, dy: 5 }); a.label(f === "total" ? 0.5 : 1 - 0.5 / E, f === "total" ? 0.5 * E : 0.5, "3", { dx: f === "total" ? -14 : 12, dy: f === "total" ? -8 : 14 });
    },
    legend: ({ f }) => [["line", "blue", "1: strain applied with the first modulus"], ["line", "gold", "2: modulus increases at constant strain"], ["line", "red", "3: unloading with the new modulus"], f === "total" ? ["area", "violet", "energy that the bar gives out without a source"] : ["area", "gold", "energy that remains in the bar or is dissipated"]],
    values: ({ E, f }) => f === "total" ? [[num(-(E - 1) / 2, 2), "work put into the bar over the cycle, in units of [[$E]] times the square of the strain"]] : [[num((1 - 1 / E) / 2, 2), "work put into the bar over the cycle, in the same units as for the total form"], [num(1 - 1 / E, 2), "strain that remains without stress"]],
    caption: () => "Bar whose modulus increases while it is strained. In the total form the stress is the present modulus times the whole elastic strain, and it increases with the modulus. In the rate form the present modulus relates only the changes of stress and strain, so that new stiffness forms without stress."
  });

  /** Two equal bars under a steady load. The modulus of bar 1 grows from 1 to E until the time 1. State: stress of bar 1 and the two creep strains. */
  function growing(E, n, hard, start, times) {
    const modulus = t => 1 + (E - 1) * min(1, t);
    const rate = (s, c) => power(s, n) / (1 + hard * max(0, c));
    return Book.solve((t, [s, a, b]) => { const p = rate(s, a), q = rate(2 - s, b); return [-(p - q) / (1 / modulus(t) + 1), p, q]; }, start, times, { small: 1e-3 });
  }
  const difference = (E, t, x) => x * x / 4 * (1 / (1 + (E - 1) * min(1, t)) + 1);
  const pairOf = (E, n, m) => { const times = [0, ...spaced(1e-3, 3, 70)], hard = m === "strain" ? 4 : 0; return { times, A: growing(E, n, hard, [1, 0, 0], times), B: growing(E, n, hard, m === "strain" ? [1, 1.5, 0] : [1.7, 0, 0], times) }; };
  Book.figure("band-histories", {
    alt: "Stress of bar 1 in two histories, and the elastic energy of their difference against time", height: HIGH,
    controls: { E: { label: "Young's modulus of bar 1 after the change over that before", min: 1, max: 3, step: 0.1, value: 2 }, n: { label: "Stress exponent [[$n]]", min: 1, max: 8, step: 1, value: 3 } },
    choices: { m: { label: "Creep rate", options: [["stress", "depends on the stress only"], ["strain", "depends on the creep strain too"]], value: "stress" } },
    draw({ E, n, m }, g) {
      const { times, A, B } = pairOf(E, n, m), a = g.axes({ x: { from: 0, to: 3, ticks: ticks(0, 1, 2, 3), label: "time, [[$t]]/[[$tred]]" }, y: { from: 0.6, to: 1.8, ticks: ticks(0.8, 1, 1.2, 1.4, 1.6, 1.8), label: "(a) stress of bar 1" }, box: box(g, 0) });
      a.line(times.map((t, i) => [t, A[i][0]]), { colour: "blue" }); a.line(times.map((t, i) => [t, B[i][0]]), { colour: "red" });
      const energy = times.map((t, i) => [t, difference(E, t, B[i][0] - A[i][0])]), top = m === "stress" ? 0.25 : 0.04;
      const b = g.axes({ x: { from: 0, to: 3, ticks: ticks(0, 1, 2, 3), label: "time, [[$t]]/[[$tred]]" }, y: { from: 0, to: top, ticks: even(top), label: "(b) elastic energy of the difference" }, box: box(g, 1) });
      b.line(energy, { colour: "violet" });
    },
    legend: ({ m }) => [["line", "blue", "first history: starts without residual stress"], ["line", "red", m === "stress" ? "second history: starts with a residual stress" : "second history: bar 1 has crept before"], ["line", "violet", "energy of the difference of the stresses"]],
    values: ({ E, n, m }) => { const { A, B, times } = pairOf(E, n, m), e = times.map((t, i) => difference(E, t, B[i][0] - A[i][0])); return [[num(e[0], 3), "energy of the difference at the start"], [num(max(...e), 3), "highest value"], [num(e[e.length - 1], 3), "at 3 [[$tred]]"]]; },
    caption: ({ m }) => `Calculated on this page. Two equal bars in parallel carry a steady load. Until the time [[$tred]] the modulus of bar 1 increases, in the rate form of the elastic law and equally in both histories. ${m === "stress" ? "The creep rate is [[$norton]] [[$sigma]]^{[[$n]]}. By Theorem 2 the energy of the difference never increases." : "The creep rate is [[$norton]] [[$sigma]]^{[[$n]]}/(1 + 4 [[$pointstrain]]), with the creep strain [[$pointstrain]] divided by the elastic strain at the mean stress. Bar 1 of the second history starts with [[$pointstrain]] = 1.5. Theorem 2 does not apply, and the energy of the difference increases at first."} Stresses are divided by the mean stress [[$sigma]], and energies by [[$sigma]]^{2}/[[$E]].`
  });

  if (typeof module !== "undefined") module.exports = { structure, creep, gap, trialBound, relaxing, energyBound, steadyExtra, power, spaced, found, bounds, widest, growing, difference, pairOf, PAIR, THREE, BARS, MATERIAL, barRun, FREE, LOAD, MODES };
}
