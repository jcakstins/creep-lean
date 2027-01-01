// Graphs on steel with a carburised layer. Data: data/layers.py. The models are tested in layers.test.js
{
  const num = Book.num, grid = (a, b, k) => Book.range(0, k).map(i => a + (b - a) * i / k), early = (end, k = 200) => grid(0, 1, k).map(v => end * v * v), last = list => list[list.length - 1];
  const line = (g, x1, y1, x2, y2, c = "ink", k = 1.5, dash = "") => g.raw(`<path d="M${x1.toFixed(1)} ${y1.toFixed(1)}L${x2.toFixed(1)} ${y2.toFixed(1)}" stroke="var(--${c})" stroke-width="${k}" fill="none"${dash ? ` stroke-dasharray="${dash}"` : ""}/>`);
  const box = (g, x, y, w, h, fill = "wash", fade = 1, k = 1.5) => g.raw(`<rect x="${x.toFixed(1)}" y="${y.toFixed(1)}" width="${w.toFixed(1)}" height="${h.toFixed(1)}" fill="var(--${fill})" fill-opacity="${fade}" stroke="var(--ink)" stroke-width="${k}"/>`);
  const up = (v, d = 2) => num(Math.ceil(v * 10 ** d - 1e-9) / 10 ** d, d), down = (v, d = 2) => num(Math.floor(v * 10 ** d + 1e-9) / 10 ** d, d);   // an upper limit is rounded up, a lower one down

  /** Bars in parallel under a constant mean stress of 1, Norton creep with one exponent. Moduli relative to the bulk, so that a strain of 1 is the
   * mean stress over the modulus of the bulk. Time is the creep strain of steady creep. States: the stresses, then the creep strains.
   * `primary` multiplies the creep rate of a bar at its creep strain. */
  function bars({ share, E, kappa, n, start }, times, primary = () => 1) {
    const sum = f => share.reduce((s, p, i) => s + p * f(i), 0), mean = sum(i => kappa[i]), stiff = sum(i => E[i]), steady = kappa.map(k => k / mean), N = share.length;
    const rates = (_, y) => { const r = steady.map((s, i) => Math.sign(y[i]) * Math.abs(y[i] / s) ** n * primary(y[N + i])), e = sum(i => E[i] * r[i]) / stiff; return [...r.map((v, i) => E[i] * (e - v)), ...r]; };
    const over = start.map((s, i) => (s - steady[i]) / E[i]);
    return { steady, over, allowance: Math.max(...over) - Math.min(...over), states: Book.solve(rates, [...start, ...share.map(() => 0)], times) };
  }
  /** Bulk and layer. `tau` is the stress of the layer over that of the bulk at the start. */
  const pair = ({ phi, mu, rho, n, tau }, times, primary) => { const b = 1 / (1 - phi + phi * tau); return bars({ share: [1 - phi, phi], E: [1, mu], kappa: [1, rho], n, start: [b, tau * b] }, times, primary); };

  // ---------- bars in parallel ----------
  Book.figure("bars-diagram", {
    alt: "Bulk and layer as two bars between rigid ends. Arrows show the stresses at the start and in steady creep", height: w => w < 640 ? 560 : 330,
    choices: { state: { label: "State", options: [["start", "Start, after elastic loading"], ["steady", "Steady creep"]], value: "start" } },
    controls: { phi: { label: "Area fraction of the layer [[$share]]_{L}", min: 0.05, max: 0.5, step: 0.01, value: 0.2 }, rho: { label: "Strength ratio [[$strengthratio]]", min: 1, max: 3, step: 0.05, value: 2 } },
    draw({ state, phi, rho }, g) {
      const w = g.width, narrow = w < 640, x0 = narrow ? (w - 220) / 2 : 60, top = 70, tall = 150, wide = 220, cut = x0 + wide * (1 - phi), now = state === "start" ? 1.31 : rho, b = 1 / (1 - phi + phi * now), y = [b, now * b];
      box(g, x0 - 12, top - 12, wide + 24, 12, "soft", 0.5); box(g, x0 - 12, top + tall, wide + 24, 12, "soft", 0.5); box(g, x0, top, wide * (1 - phi), tall, "blue", 0.25); box(g, cut, top, wide * phi, tall, "red", 0.3);
      const c = x0 + wide / 2; g.arrow(c, top - 16, c, top - 46, { width: 3 }); g.arrow(c, top + tall + 16, c, top + tall + 46, { width: 3 }); g.text(c + 10, top - 34, "mean stress [[$meanstress]]"); g.text(c + 10, top + tall + 42, "mean stress [[$meanstress]]");
      g.text(x0 + wide * (1 - phi) / 2, top + tall / 2, "bulk", { at: "middle" }); g.text(x0 + wide * (1 - phi) / 2, top + tall / 2 + 20, "[[$share]]_{B}, [[$E]]_{B}, [[$creeplaw]]_{B}", { at: "middle" }); g.text(x0 + wide + 18, top + tall / 2, "layer"); g.text(x0 + wide + 18, top + tall / 2 + 20, "[[$share]]_{L}, [[$E]]_{L}, [[$creeplaw]]_{L}"); line(g, x0 + wide + 14, top + tall / 2 - 4, cut + wide * phi / 2, top + tall / 2 - 14, "soft");
      const a = g.axes({ x: { from: 0, to: 1, label: "area fraction of the section" , ticks: Book.ticks(0, 0.5, 1) }, y: { from: 0, to: 3, ticks: Book.ticks(0, 1, 2, 3), label: "stress relative to [[$meanstress]]" }, box: narrow ? [54, 350, w - 14, 510] : [w - 380, 44, w - 14, 280] });
      a.area([[0, 0], [0, y[0]], [1 - phi, y[0]], [1 - phi, 0]], { colour: "blue" }); a.area([[1 - phi, 0], [1 - phi, y[1]], [1, y[1]], [1, 0]], { colour: "red" }); a.line([[0, y[0]], [1 - phi, y[0]]], { colour: "blue", width: 3 }); a.line([[1 - phi, y[1]], [1, y[1]]], { colour: "red", width: 3 }); a.across(1);
    },
    legend: ({ state }) => [["line", "blue", state === "start" ? "stress [[$sigma]]_{B} of the bulk" : "steady stress [[$steadystress]]_{B} of the bulk"], ["line", "red", state === "start" ? "stress [[$sigma]]_{L} of the layer" : "steady stress [[$steadystress]]_{L} of the layer"], ["dash", "ink", "mean stress [[$meanstress]], the sum of the two areas"]],
    values: ({ state, phi, rho }) => { const now = state === "start" ? 1.31 : rho, b = 1 / (1 - phi + phi * now); return [[num(b), "stress of the bulk over [[$meanstress]]"], [num(now * b), "stress of the layer over [[$meanstress]]"]]; },
    caption: () => "Calculation with elastic loading and with Theorem 1. The bars keep equal lengths. At the start the stresses are in the ratio of the moduli, here [[$E]]_{L}/[[$E]]_{B} = 1.31, and in steady creep in the ratio [[$strengthratio]] of the creep strengths. The load is the same in both states."
  });

  const hardens = c => 1 + 9 * Math.exp(-Math.max(c, 0) / 0.3), span = 3;
  const run = v => pair({ phi: v.phi, mu: 1.31, rho: v.rho, n: v.n, tau: v.tau }, early(span), v.law === "stress" ? undefined : hardens);
  Book.figure("two-bar-creep", {
    alt: "Creep strain and stress of bulk and layer against time, with the limits of Theorem 2", height: 430,
    choices: { view: { label: "View", options: [["strain", "Creep strains"], ["stress", "Stresses"]], value: "strain" }, law: { label: "Creep law", options: [["stress", "Rate depends on stress alone"], ["primary", "With primary creep: condition broken"]], value: "stress" } },
    controls: { tau: { label: "Stress of the layer over that of the bulk at the start", min: 0.5, max: 3, step: 0.05, value: 2.75 }, rho: { label: "Strength ratio [[$strengthratio]]", min: 0.8, max: 3, step: 0.05, value: 1.75 }, phi: { label: "Area fraction of the layer [[$share]]_{L}", min: 0.02, max: 0.5, step: 0.01, value: 0.08 }, n: { label: "Stress exponent [[$n]]", min: 3, max: 12, step: 0.5, value: 10 } },
    draw(v, g) {
      const t = early(span), r = run(v), stress = v.view === "stress", sheds = r.over[1] >= 0, a = g.axes({ x: { from: 0, to: span, ticks: Book.ticks(0, 1, 2, 3), label: "time [[$steadyrate]] [[$t]] [[$E]]_{B}/[[$meanstress]]" }, y: stress ? { from: 0, to: 3, ticks: Book.ticks(0, 1, 2, 3), label: "stress relative to [[$meanstress]]" } : { from: 0, to: 5, ticks: Book.ticks(0, 1, 2, 3, 4, 5), label: "creep strain over [[$meanstress]]/[[$E]]_{B}" } });
      const clip = p => p.map(([x, y]) => [x, Math.min(Math.max(y, 0), stress ? 3 : 5)]), ends = [0, span];
      if (stress) { a.across(r.steady[0], { colour: "blue" }); a.across(r.steady[1], { colour: "red" }); }
      else {
        const high = grid(0, span, 60).map(x => [x, x + r.allowance]), low = grid(0, span, 60).map(x => [x, x - r.allowance]), middle = ends.map(x => [x, x]);
        a.area(clip([...high, [span, span], [0, 0]]), { colour: sheds ? "red" : "blue" }); a.area(clip([...low, [span, span], [0, 0]]), { colour: sheds ? "blue" : "red" }); a.line(middle, { dash: true, width: 1.5 });
      }
      for (const [i, c] of [[0, "blue"], [1, "red"]]) a.line(r.states.map((s, k) => [t[k], s[(stress ? 0 : 2) + i]]), { colour: c, width: 3 });
    },
    legend: v => v.view === "stress" ? [["line", "blue", "stress [[$sigma]]_{B} of the bulk"], ["line", "red", "stress [[$sigma]]_{L} of the layer"], ["dash", "ink", "steady stresses [[$steadystress]]_{B} and [[$steadystress]]_{L} in the same colours"]]
      : [["line", "blue", "creep strain of the bulk"], ["line", "red", "creep strain of the layer"], ["dash", "ink", "steady creep, [[$steadyrate]] [[$t]]"], ["area", "ink", "limits of Theorem 2, in the colour of the bar: the width is the allowance [[$allowance]]"]],
    values: v => { const t = early(span), r = run(v), far = i => Math.max(...r.states.map((s, k) => Math.abs(s[2 + i] - t[k]))); return [[up(r.allowance), "allowance [[$allowance]] over [[$meanstress]]/[[$E]]_{B}"], [num(far(1)), "largest deviation of the layer from steady creep"], [num(far(0)), "largest deviation of the bulk from steady creep"]]; },
    caption: v => "Calculation: numerical solution of [[:balance]] to [[:law]] for two bars with [[$E]]_{L}/[[$E]]_{B} = 1.31 and the Norton law with one exponent. Time and creep strain are measured by the elastic strain of the bulk under the mean stress." + (v.law === "stress" ? " The lines stay in the areas of their colours." : " The creep rate is here 10 times the Norton rate at the start and falls with the creep strain of the bar. It no longer depends on stress alone, and Theorem 2 does not apply: the lines can leave their areas.")
  });

  const three = (middle, t) => bars({ share: [0.6, 0.2, 0.2], E: [1, 1, 1], kappa: [1, middle, 3], n: 10, start: [1, 1, 1] }, t);
  Book.figure("three-bars", {
    alt: "Stresses of three bars against time. The stress of the middle bar rises and falls again within its limits", height: 400,
    controls: { k: { label: "Creep strength of bar 2 relative to bar 1, [[$creepstrength]]_{2}/[[$creepstrength]]_{1}", min: 1, max: 3, step: 0.05, value: 1.5 } },
    draw({ k }, g) {
      const t = early(4), r = three(k, t), a = g.axes({ x: { from: 0, to: 4, ticks: Book.ticks(0, 1, 2, 3, 4), label: "time [[$steadyrate]] [[$t]] [[$E]]/[[$meanstress]]" }, y: { from: 0, to: 3, ticks: Book.ticks(0, 1, 2, 3), label: "stress relative to [[$meanstress]]" } }), s = r.steady[1], [lo, hi] = [Math.max(0, s - r.allowance), s + r.allowance];
      a.area([[0, lo], [0, hi], [4, hi], [4, lo]], { colour: "gold" }); ["blue", "gold", "red"].forEach((c, i) => { a.across(r.steady[i], { colour: c }); a.line(r.states.map((y, j) => [t[j], y[i]]), { colour: c, width: 3 }); });
    },
    legend: () => [["line", "blue", "stress [[$sigma]]_{1}, lowest creep strength"], ["line", "gold", "stress [[$sigma]]_{2}"], ["line", "red", "stress [[$sigma]]_{3}, highest creep strength"], ["dash", "ink", "steady stresses in the same colours"], ["area", "gold", "limits of Theorem 3 for [[$sigma]]_{2}"]],
    values: ({ k }) => { const r = three(k, early(4)), y = r.states.map(s => s[1]), far = Math.max(...y.map(v => Math.abs(v - r.steady[1]))); return [[num(Math.max(...y)), "largest stress [[$sigma]]_{2} over [[$meanstress]]"], [num(r.steady[1]), "steady stress [[$steadystress]]_{2} over [[$meanstress]]"], [num(far), "largest distance of [[$sigma]]_{2} from [[$steadystress]]_{2}"], [up(r.allowance), "its limit by Theorem 3, [[$E]][[$allowance]]/[[$meanstress]]"]]; },
    caption: () => "Calculation for three bars with the area fractions 0.6, 0.2 and 0.2, one modulus [[$E]], the Norton law with [[$n]] = 10 and [[$creepstrength]]_{3} = 3[[$creepstrength]]_{1}, loaded elastically. For the creep strength 1.5 of bar 2 its stress is equal to the mean stress at the start and in steady creep, and about 1.2 times as high in between."
  });

  if (typeof module !== "undefined") module.exports = { bars, pair, three, early };
}
