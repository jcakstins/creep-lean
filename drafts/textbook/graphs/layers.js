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
      const w = g.width, narrow = w < 640, x0 = narrow ? (w - 220) / 2 - 24 : 60, top = 70, tall = 150, wide = 220, cut = x0 + wide * (1 - phi), now = state === "start" ? 1.31 : rho, b = 1 / (1 - phi + phi * now), y = [b, now * b];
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

  const slow = Book.range(0, 160).map(i => 1e-3 * 4e3 ** (i / 160)), three = (middle, t) => bars({ share: [0.6, 0.2, 0.2], E: [1, 1, 1], kappa: [1, middle, 3], n: 10, start: [1, 1, 1] }, t);
  Book.figure("three-bars", {
    alt: "Stresses of three bars against time. The stress of the middle bar rises and falls again within its limits", height: 400,
    controls: { k: { label: "Creep strength of bar 2 relative to bar 1, [[$creepstrength]]_{2}/[[$creepstrength]]_{1}", min: 1, max: 3, step: 0.05, value: 1.5 } },
    draw({ k }, g) {
      const r = three(k, [0, ...slow]), a = g.axes({ x: { from: 1e-3, to: 4, log: true, ticks: [[0.001, "0.001"], [0.01, "0.01"], [0.1, "0.1"], [1, "1"]], label: "time [[$steadyrate]] [[$t]] [[$E]]/[[$meanstress]]" }, y: { from: 0, to: 3, ticks: Book.ticks(0, 1, 2, 3), label: "stress relative to [[$meanstress]]" } }), s = r.steady[1], [lo, hi] = [Math.max(0, s - r.allowance), Math.min(3, s + r.allowance)];
      a.area([[1e-3, lo], [1e-3, hi], [4, hi], [4, lo]], { colour: "gold" }); ["blue", "gold", "red"].forEach((c, i) => { a.across(r.steady[i], { colour: c }); a.line(r.states.slice(1).map((y, j) => [slow[j], y[i]]), { colour: c, width: 3 }); });
    },
    legend: () => [["line", "blue", "stress [[$sigma]]_{1}, lowest creep strength"], ["line", "gold", "stress [[$sigma]]_{2}"], ["line", "red", "stress [[$sigma]]_{3}, highest creep strength"], ["dash", "ink", "steady stresses in the same colours"], ["area", "gold", "limits of Theorem 3 for [[$sigma]]_{2}"]],
    values: ({ k }) => { const r = three(k, [0, ...slow]), y = r.states.map(s => s[1]), far = Math.max(...y.map(v => Math.abs(v - r.steady[1]))); return [[num(Math.max(...y)), "largest stress [[$sigma]]_{2} over [[$meanstress]]"], [num(r.steady[1]), "steady stress [[$steadystress]]_{2} over [[$meanstress]]"], [num(far), "largest distance of [[$sigma]]_{2} from [[$steadystress]]_{2}"], [up(r.allowance), "its limit by Theorem 3, [[$E]][[$allowance]]/[[$meanstress]]"]]; },
    caption: () => "Calculation for three bars with the area fractions 0.6, 0.2 and 0.2, one modulus [[$E]], the Norton law with [[$n]] = 10 and [[$creepstrength]]_{3} = 3[[$creepstrength]]_{1}, loaded elastically. The axis of time is logarithmic. For the creep strength 1.5 of bar 2 its stress is equal to the mean stress at the start and in steady creep, and about 1.2 times as high in between."
  });

  // ---------- layer with a gradient of hardness ----------
  const erfc = z => { const t = 1 / (1 + 0.3275911 * z); return t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429)))) * Math.exp(-z * z); };
  const root = (f, lo, hi) => { for (let i = 0; i < 60; i++) { const m = (lo + hi) / 2; f(m) > 0 === f(lo) > 0 ? lo = m : hi = m; } return (lo + hi) / 2; };
  /** Hardness over that of the bulk at the depth x, relative to the depth of the layer, where the hardness is 1.2 times that of the bulk. */
  const profile = (shape, peak) => { const rest = 0.2 / (peak - 1), z = shape === "erfc" ? root(v => erfc(v) - rest, 0, 6) : 0; return x => 1 + (peak - 1) * (shape === "linear" ? 1 - (1 - rest) * x : shape === "exponential" ? rest ** x : erfc(z * x)); };
  const meanOf = f => { let s = 0; for (let i = 0; i < 200; i++) s += f((i + 0.5) / 200); return s / 200; };
  const shapes = { label: "Shape of the profile", options: [["linear", "Linear"], ["erfc", "Error function"], ["exponential", "Exponential"]], value: "erfc" };
  Book.figure("graded-profile", {
    alt: "Stress and damage rate through the depth of a graded layer, relative to the uniform layer with the mean creep strength", height: w => w < 640 ? 690 : 360,
    choices: { shape: shapes },
    controls: { peak: { label: "Creep strength at the surface over that of the bulk", min: 1.3, max: 2.5, step: 0.05, value: 2.3 }, m: { label: "Stress exponent [[$ductilitystress]] of the ductility", min: 0, max: 6, step: 0.1, value: 4.3 } },
    draw({ shape, peak, m }, g) {
      const w = g.width, narrow = w < 640, f = profile(shape, peak), mean = meanOf(f), x = { from: 0, to: 1, ticks: Book.ticks(0, 0.5, 1), label: "depth over the depth of the layer" };
      const a = g.axes({ x, y: { from: 0, to: 1.8, ticks: Book.ticks(0, 0.5, 1, 1.5), label: "stress over that of the uniform layer" }, box: narrow ? [54, 34, w - 14, 290] : [54, 34, w / 2 - 20, 305] });
      a.across(1, { colour: "gold", dash: false, width: 3 }); a.curve(v => f(v) / mean, { colour: "red", width: 3 }); a.point(0, f(0) / mean, { colour: "red" });
      const top = Math.max(2, Math.ceil((f(0) / mean) ** m)), b = g.axes({ x, y: { from: 0, to: top, ticks: Book.range(0, top, top > 6 ? 2 : 1).map(v => [v, String(v)]), label: "damage rate over that of the uniform layer" }, box: narrow ? [54, 384, w - 14, 640] : [w / 2 + 48, 34, w - 14, 305] });
      b.across(1, { colour: "gold", dash: false, width: 3 }); b.curve(v => (f(v) / mean) ** m, { colour: "red", width: 3 }); b.point(0, (f(0) / mean) ** m, { colour: "red" });
    },
    legend: () => [["line", "red", "graded layer"], ["line", "gold", "uniform layer with the mean creep strength"], ["dot", "red", "surface"]],
    values: ({ shape, peak, m }) => { const f = profile(shape, peak), r = f(0) / meanOf(f); return [[num(r), "stress at the surface, graded over uniform layer"], [num(r ** m, 1), "damage rate at the surface, graded over uniform layer"]]; },
    caption: () => "Calculation with [[:ratio]] for a flat wall in steady creep. The creep strength is assumed in proportion to the hardness. It falls to 1.2 times that of the bulk at the depth of the layer, along the selected shape. One ductility law holds at every depth."
  });

  /** A bulk and a layer of eight slices, loaded elastically with one modulus. */
  const slices = ({ peak, n }, times) => { const f = profile("erfc", peak), N = 8, share = [0.92, ...Array(N).fill(0.08 / N)]; return bars({ share, E: Array(N + 1).fill(1), kappa: [1, ...Book.range(0, N - 1).map(i => f((i + 0.5) / N))], n, start: Array(N + 1).fill(1) }, times); };
  /** Creep strain of each part less the strain gained by the section, after the time `x`: by the equal strains it is the elastic strain that the part has shed. */
  const ahead = (v, x) => { const r = slices(v, [0, x]), N = r.steady.length; return { ...r, lead: r.steady.map((_, i) => 1 - r.states[1][i]), end: r.states[1], N }; };
  Book.figure("slice-strain", {
    alt: "Creep strain of each slice relative to the strain of the specimen, with the limits of Theorem 3", height: 400,
    controls: { k: { label: "Time [[$steadyrate]] [[$t]] [[$E]]/[[$meanstress]]", min: -4, max: 1, step: 0.1, value: -1, show: k => num(10 ** k, k < -3 ? 5 : k < -2 ? 4 : k < -1 ? 3 : 2) }, peak: { label: "Creep strength at the surface over that of the bulk", min: 1.3, max: 2.5, step: 0.05, value: 2.3 }, n: { label: "Stress exponent [[$n]]", min: 3, max: 12, step: 0.5, value: 10 } },
    draw({ k, peak, n }, g) {
      const r = ahead({ peak, n }, 10 ** k), a = g.axes({ x: { from: 0, to: 1.25, ticks: Book.ticks(0, 0.5, 1), label: "depth over the depth of the layer" }, y: { from: -3, to: 2, ticks: Book.ticks(-3, -2, -1, 0, 1, 2), label: "creep strain − specimen strain, over [[$meanstress]]/[[$E]]" } });
      const at = i => i ? [(i - 1) / 8, i / 8] : [1, 1.25], fit = v => Math.max(-3, Math.min(2, v)); a.across(0, { colour: "soft", dash: false });
      for (let i = 0; i < 9; i++) { const [p, q] = at(i), c = i ? "red" : "blue"; a.area([[p, fit(r.over[i] - r.allowance)], [p, fit(r.over[i] + r.allowance)], [q, fit(r.over[i] + r.allowance)], [q, fit(r.over[i] - r.allowance)]], { colour: c }); a.line([[p, r.over[i]], [q, r.over[i]]], { colour: c, dash: true, width: 1.5 }); a.line([[p, r.lead[i]], [q, r.lead[i]]], { colour: c, width: 4 }); }
      a.label(1.125, 2, "bulk", { at: "middle", dy: -8 }); a.label(0.5, 2, "layer", { at: "middle", dy: -8 });
    },
    legend: () => [["line", "red", "slices of the layer"], ["line", "blue", "bulk"], ["dash", "ink", "over-strain [[$overstrain]]_{i} at the start, in the same colours"], ["area", "ink", "limits of Theorem 3: [[$overstrain]]_{i} − [[$allowance]] to [[$overstrain]]_{i} + [[$allowance]]"]],
    values: v => { const r = ahead(v, 10 ** v.k); return [[up(r.allowance), "allowance [[$allowance]] over [[$meanstress]]/[[$E]]"], [num(Math.max(...r.lead.map(Math.abs))), "largest difference between slice and specimen"]]; },
    caption: () => "Calculation: numerical solution of the equations of the bars for a bulk with the area fraction 0.92 and a layer of eight equal slices, one modulus [[$E]], the Norton law with one exponent, loaded elastically. The creep strength is in proportion to a hardness that follows the error function. A positive value means that the slice has crept more than the specimen has stretched since loading."
  });

  const cracks = Book.data("layers-cracks"), byStress = { 200: "soft", 220: "blue", 240: "gold", 260: "red" };
  Book.figure("crack-depths", {
    alt: "Measured depths of cracks against creep strain in sectioned specimens with a carburised layer", height: 430,
    choices: { k: { label: "Cast and treatment", options: cracks.map((c, i) => [String(i), c.name]), value: "1" } },
    draw({ k }, g) {
      const c = cracks[+k], a = g.axes({ x: { from: 0, to: 1.7, ticks: Book.ticks(0, 0.5, 1, 1.5), label: "creep strain at the interruption in %" }, y: { from: 0, to: 420, ticks: Book.ticks(0, 100, 200, 300, 400), label: "depth of the cracks in µm" } });
      a.across(c.depth, { colour: "ink" });
      for (const [e, mean, spread, deepest, s, h] of c.tests) { const o = { colour: byStress[s], title: `${s} MPa, ${h} h` }; a.error(e, mean, spread, o); a.point(e, mean, o); a.point(e, deepest, { ...o, open: true, size: 5 }); }
    },
    legend: ({ k }) => [["dot", "ink", "mean depth, with the standard deviation in the specimen"], ["open", "ink", "deepest crack of the specimen"], ["dash", "ink", "depth of the layer"], ...[...new Set(cracks[+k].tests.map(t => t[4]))].sort().map(s => ["full", byStress[s], `${s} MPa`])],
    values: ({ k }) => { const c = cracks[+k]; return [[String(c.depth), "depth of the layer in µm, to 1.2 times the hardness of the bulk"], [String(c.tests.length), "tests"]]; },
    caption: () => "Measurements on Type 316H steel at 550 °C ([[@eaton-mckay-2022]]). Specimens of 7 mm diameter were carburised without load, crept, unloaded at the strain on the axis, and sectioned. The title of each point gives its stress and duration."
  });

  // ---------- layer that forms under load ----------
  const stairs = list => list.flatMap(([a, b, y]) => [[a, y], [b, y]]), fit = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  const shared = (phi, r) => r / (1 - phi + phi * r);   // stress of the layer over the mean stress, if it is r times that of the bulk
  Book.figure("load-sequences", {
    alt: "Two sequences. Left: carburisation, then load. Right: load, then carburisation. Below each the stress over the section after loading and in steady creep", height: w => w < 640 ? 900 : 470,
    draw(_, g) {
      const w = g.width, narrow = w < 640, phi = 0.2, one = (x0, y0, x1, before) => {
        const t = g.axes({ x: { from: 0, to: 10, ticks: [], label: "time" }, y: { from: 0, to: 1.3, ticks: [], label: before ? "carburised, then loaded" : "loaded, then carburised" }, box: [x0, y0 + 36, x1, y0 + 130] }), on = before ? 6 : 0.6, grown = before ? 0.6 : 1.6, span = before ? 4 : 7;
        t.line([[0, 0], [on, 0], [on, 1], [10, 1]], { colour: "ink", width: 2.5 }); t.line([[0, 0], [grown, 0], ...grid(0, 1, 30).map(v => [grown + span * v * v, 0.75 * v]), [10, 0.75]], { colour: "red", width: 2.5 });
        const start = before ? shared(phi, 1.31) : 1, end = shared(phi, 1.37), bulk = v => (1 - phi * v) / (1 - phi);
        const a = g.axes({ x: { from: 0, to: 1, ticks: [], label: "section, from the bulk to the surface" }, y: { from: 0.8, to: 1.5, ticks: Book.ticks(0.8, 1, 1.2, 1.4), label: "stress over [[$meanstress]]" }, box: [x0, y0 + 190, x1, y0 + 405] });
        a.area([[1 - phi, 0.8], [1 - phi, 1.5], [1, 1.5], [1, 0.8]], { colour: "red" }); a.label(1 - phi / 2, 1.5, "layer", { at: "middle", dy: 16 }); a.label((1 - phi) / 2, 1.5, "bulk", { at: "middle", dy: 16 });
        a.line(stairs([[0, 1 - phi, bulk(end)], [1 - phi, 1, end]]), { colour: "gold", width: 3 }); a.line(stairs([[0, 1 - phi, bulk(start)], [1 - phi, 1, start]]), { colour: "blue", width: 3, dash: true });
      };
      if (narrow) { one(54, 0, w - 14, true); one(54, 450, w - 14, false); } else { one(54, 0, w / 2 - 20, true); one(w / 2 + 48, 0, w - 14, false); }
    },
    legend: () => [["line", "ink", "load"], ["line", "red", "depth of the layer"], ["dash", "blue", "stress at the start of creep"], ["line", "gold", "stress in steady creep"]],
    caption: () => "Calculation of the stresses for a section that stays straight, with the area fraction 0.2 of the layer, larger than in practice, elastic loading, [[$E]]_{L}/[[$E]]_{B} = 1.31 and the strength ratio 1.37. The histories above are schematic. In both sequences the steady stress is the same. Only the stress at the start is different."
  });

  Book.figure("elastic-forms", {
    alt: "Stress against strain of an elastic bar whose modulus grows at constant strain, for two forms of the elastic law", height: 400,
    choices: { form: { label: "Elastic law", options: [["total", "Total form"], ["rate", "Rate form"]], value: "total" } },
    controls: { mu: { label: "Modulus after the growth over that before, [[$E]]′/[[$E]]", min: 1, max: 2, step: 0.05, value: 1.6 } },
    draw({ form, mu }, g) {
      const a = g.axes({ x: { from: 0, to: 1.25, ticks: Book.ticks(0, 0.5, 1), label: "strain over the largest strain *x*" }, y: { from: 0, to: 2.1, ticks: Book.ticks(0, 0.5, 1, 1.5, 2), label: "stress over [[$E]]*x*" } }), rest = 1 - 1 / mu, high = form === "total" ? mu : 1, back = form === "total" ? 0 : rest;
      a.area(form === "total" ? [[0, 0], [1, 1], [1, mu]] : [[0, 0], [1, 1], [rest, 0]], { colour: form === "total" ? "red" : "blue" });
      a.line([[0, 0], [1, 1]], { colour: "ink", width: 3 }); if (high > 1) a.line([[1, 1], [1, high]], { colour: "gold", width: 3 }); a.line([[1, high], [back, 0]], { colour: "blue", width: 3 }); a.point(1, 1, { colour: "gold" });
    },
    legend: ({ form }) => [["line", "ink", "loading with the modulus [[$E]]"], form === "total" ? ["line", "gold", "growth of the modulus at constant strain: the stress rises"] : ["dot", "gold", "growth of the modulus at constant strain: the stress stays"], ["line", "blue", "unloading with the modulus [[$E]]′"], form === "total" ? ["full", "red", "work that the bar gives out beyond the work put in"] : ["full", "blue", "work that stays in the bar"]],
    values: ({ form, mu }) => [[num(form === "total" ? -(mu - 1) / 2 : (1 - 1 / mu) / 2).replace("-", "−"), "net work put in, over [[$E]]*x*²"]],
    caption: ({ form }) => form === "total" ? "Calculation. In the total form the stress is the present modulus times the whole elastic strain. The cycle gives out work that no load has supplied (Theorem 1)." : "Calculation. In the rate form the new stiffness resists only later strain. The stress does not change when the modulus grows, and the net work of the cycle is not negative."
  });

  /** A layer that forms under load within the time `form`, and the same layer formed before the load. Mean stress 1, moduli relative to the bulk.
   * Time is the creep strain of the section without a layer. States: stress, creep strain and gained strain of the section, for the first and for the second. */
  const reduced = (rho, n, p) => rho ** (-n * p);
  function sequence({ phi, mu, rho, n, form }, times) {
    const flow = (y, p) => { const m = 1 + (mu - 1) * p, b = (1 - phi * y) / (1 - phi), r = reduced(rho, n, p) * y ** n, v = (b ** n - r) / (1 / m + phi / (1 - phi)); return [v, r, v / m + r]; };
    const begin = shared(phi, mu);
    return { begin, limit: shared(phi, rho), modulus: t => 1 + (mu - 1) * (form ? Math.min(1, t / form) : 1), states: Book.solve((t, y) => [...flow(y[0], form ? Math.min(1, t / form) : 1), ...flow(y[3], 1)], [1, 0, 0, begin, 0, 0], times) };
  }
  Book.figure("layer-sequence", {
    alt: "Stress and creep strain of a layer that forms under load and of a layer formed before the load, against time", height: 430,
    choices: { view: { label: "View", options: [["stress", "Stress of the layer"], ["strain", "Creep strain of the layer"]], value: "stress" }, end: { label: "End of the time axis", options: [["0.3", "Time up to 0.3"], ["3", "Time up to 3"]], value: "3" } },
    controls: { form: { label: "Time in which the layer forms, [[$creeplaw]]_{B}([[$meanstress]]) [[$t]] [[$E]]_{B}/[[$meanstress]]", min: 0, max: 3, step: 0.05, value: 0.5 }, rho: { label: "Strength ratio [[$strengthratio]] of the finished layer", min: 0.8, max: 2.5, step: 0.05, value: 1.35 }, mu: { label: "Ratio of the moduli [[$modulusratio]] of the finished layer", min: 1, max: 1.6, step: 0.05, value: 1.3 }, phi: { label: "Area fraction of the layer [[$share]]", min: 0.02, max: 0.5, step: 0.01, value: 0.08 }, n: { label: "Stress exponent [[$n]]", min: 3, max: 12, step: 0.5, value: 10 } },
    draw(v, g) {
      const end = +v.end, t = early(end), r = sequence(v, t), stress = v.view === "stress", top = stress ? Math.max(r.limit, r.begin) > 1.7 ? 2.5 : 1.75 : (v.rho < 1 ? 1.5 : 1.2) * end, lo = stress ? 0.5 : 0, holds = v.rho >= 1;
      const a = g.axes({ x: { from: 0, to: end, ticks: end < 1 ? Book.ticks(0, 0.1, 0.2, 0.3) : Book.ticks(0, 1, 2, 3), label: "time [[$creeplaw]]_{B}([[$meanstress]]) [[$t]] [[$E]]_{B}/[[$meanstress]]" }, y: stress ? { from: lo, to: top, ticks: Book.ticks(0.5, 1, 1.5, ...(top > 2 ? [2, 2.5] : [])), label: "stress of the layer over [[$meanstress]]" } : { from: 0, to: top, ticks: end < 1 ? Book.ticks(0, 0.1, 0.2, 0.3) : Book.ticks(0, 1, 2, 3), label: "creep strain over [[$meanstress]]/[[$E]]_{B}" } });
      const path = i => r.states.map((s, k) => [t[k], fit(s[i], lo, top)]);
      if (stress) { if (holds) a.area([[0, 1], [0, r.limit], [end, r.limit], [end, 1]], { colour: "red" }); a.across(1, { colour: "ink" }); }
      else { const more = r.limit * (1 - 1 / v.mu); if (holds) a.area([...path(1), ...r.states.map((s, k) => [t[k], fit(s[1] + more, 0, top)]).reverse()], { colour: "gold" }); a.line([[0, 0], [end, end]], { dash: true, width: 2 }); }
      a.line(path(stress ? 3 : 4), { colour: "gold", width: 3 }); a.line(path(stress ? 0 : 1), { colour: "red", width: 3 });
    },
    legend: v => [["line", "red", "layer that forms under load"], ["line", "gold", "layer formed before the load"], ["dash", "ink", v.view === "stress" ? "mean stress [[$meanstress]]" : "creep strain of the section without a layer"], ...(v.rho < 1 ? [] : [v.view === "stress" ? ["area", "red", "limits of Theorem 2 for the layer that forms under load"] : ["area", "gold", "limit of Theorem 4 for the layer formed before the load"]])],
    values: v => { const r = sequence(v, [0, +v.end]), e = last(r.states), less = e[2] - e[1]; return [[num(e[1], 3), "creep strain of the layer that forms under load, at the end, over [[$meanstress]]/[[$E]]_{B}"], [num(e[4], 3), "creep strain of the layer formed before the load"], [num(less, 3), "lag of the first behind the strain of the section"], ...(v.rho < 1 ? [] : [[up(r.limit * (1 - 1 / v.mu), 3), "limit of Theorem 4 for the difference of the two creep strains"]])]; },
    caption: v => "Calculation: numerical solution of [[:rate]] for a section that stays straight, with the Norton law and one exponent. Modulus and creep rate of the first layer change from those of the bulk to those of the finished layer in the given time. Time is measured by the creep strain of the section without a layer." + (v.rho < 1 ? " With [[$strengthratio]] < 1 the finished layer creeps faster than the bulk at equal stress. The conditions of Theorems 2 to 4 are broken: the stress of the layer falls below the mean stress, and the layer creeps more than the section without a layer." : shared(v.phi, v.mu) > shared(v.phi, v.rho) + 1e-9 ? " The layer formed before the load starts here above the steady stress. It can creep more than the section without a layer." : "")
  });

  /** A wall with a layer that grows from the surface: twelve fibres of a tenth of the depth of the layer, and the core. One modulus. Time as in `sequence`.
   * States: stress of each fibre from the surface to the core. By the equal strains the creep strain of a fibre is the gained strain + 1 - its stress. */
  const fibres = 12, thin = 0.25 / 3 / 10, areas = [...Array(fibres).fill(thin), 1 - fibres * thin], sumOf = f => areas.reduce((s, p, i) => s + p * f(i), 0);
  const progress = (i, t, form) => i === fibres ? 0 : fit((Math.sqrt(Math.min(1, form ? t / form : 1)) * 1.2 - (i + 0.5) / 10) / 0.2, 0, 1);
  function front({ rho, form, n = 10 }, times) {
    const rates = (t, y) => { const r = areas.map((_, i) => reduced(rho, n, progress(i, t, form)) * y[i] ** n), e = sumOf(i => r[i]); return [...r.map(v => e - v), e]; };
    return Book.solve(rates, [...areas.map(() => 1), 0], times);
  }
  Book.figure("layer-front", {
    alt: "Stress over the depth of a wall while a layer grows from the surface into the bulk", height: 400,
    controls: { t: { label: "Time [[$creeplaw]]_{c}([[$meanstress]]) [[$t]] [[$E]]/[[$meanstress]]", min: 0, max: 3, step: 0.05, value: 0.5 }, form: { label: "Time in which the layer reaches its depth", min: 0.1, max: 3, step: 0.1, value: 1 }, rho: { label: "Strength ratio [[$strengthratio]] of the finished layer", min: 1, max: 2.5, step: 0.05, value: 1.35 } },
    draw({ t, form, rho }, g) {
      const y = last(front({ rho, form }, [0, Math.max(t, 1e-9)])), top = rho > 1.7 ? 2.5 : 1.75, a = g.axes({ x: { from: 0, to: 1.5, ticks: Book.ticks(0, 0.5, 1), label: "depth over the final depth of the layer" }, y: { from: 0.5, to: top, ticks: Book.ticks(0.5, 1, 1.5, ...(top > 2 ? [2, 2.5] : [])), label: "stress over [[$meanstress]]" } });
      for (let i = 0; i < fibres; i++) { const p = progress(i, t, form); if (p > 0) a.area([[i / 10, 0.5], [i / 10, 0.5 + 0.3 * p], [(i + 1) / 10, 0.5 + 0.3 * p], [(i + 1) / 10, 0.5]], { colour: "gold" }); }
      a.across(1, { colour: "ink" }); a.line(stairs(areas.map((_, i) => [i / 10, i === fibres ? 1.5 : (i + 1) / 10, y[i]])), { colour: "red", width: 3 });
    },
    legend: () => [["line", "red", "stress of the fibres"], ["dash", "ink", "mean stress [[$meanstress]]"], ["area", "gold", "progress of carburisation, from none to complete at the height 0.8"]],
    values: ({ t, form, rho }) => { const y = last(front({ rho, form }, [0, Math.max(t, 1e-9)])), gained = y[fibres + 1]; return [[num(y[0]), "stress at the surface over [[$meanstress]]"], [num(gained - (y[0] - 1), 3), "creep strain at the surface over [[$meanstress]]/[[$E]]"], [num(gained, 3), "strain gained by the section"], [num(t, 3), "creep strain of the section without a layer"]]; },
    caption: () => "Calculation for a wall of 3 mm that stays straight, with a layer of 0.25 mm that grows with the square root of time. Norton law with [[$n]] = 10 for every fibre, one modulus. Within a front the creep rate changes from that of the bulk to that of the finished layer. Twelve fibres and the core, which extends beyond the graph."
  });

  // ---------- layer in cycles with relaxation dwells ----------
  const steel = { mu: 1.31, rho: 1.37, n: 9.8 };
  /** Bulk and layer in a dwell with the follow-up Z. Stresses over the stress of the bulk at the start, strains over its elastic strain. Time is the creep
   * strain of the bulk at its first rate. By the equal strains, creep strain = growth of the strain + elastic strain that the part has shed. */
  function dwell({ Z, tau, rho, phi, mu = steel.mu, n = steel.n }, times) {
    const stiff = 1 - phi + phi * mu, rates = (_, [b, l]) => { const rb = b ** n, rl = (Math.max(l, 0) / rho) ** n, mean = ((1 - phi) * rb + phi * mu * rl) / stiff * (1 - 1 / Z); return [mean - rb, mu * (mean - rl)]; };
    return Book.solve(rates, [1, tau], times).map(([b, l]) => { const drop = ((1 - phi) * (1 - b) + phi * (tau - l)) / stiff, more = (Z - 1) * drop; return { bulk: more + 1 - b, layer: more + (tau - l) / mu, mean: Z * drop }; });
  }
  Book.figure("follow-up-slices", {
    alt: "Creep strain of bulk and layer in a dwell with elastic follow-up, with the limit of Theorem 1 above the mean creep strain", height: 430,
    controls: { Z: { label: "Elastic follow-up [[$followup]]", min: 1, max: 10, step: 0.5, value: 3 }, tau: { label: "Stress of the layer over that of the bulk at the start", min: 0.5, max: 3, step: 0.05, value: 2.75 }, rho: { label: "Strength ratio [[$strengthratio]]", min: 0.8, max: 3, step: 0.05, value: 1.35 }, phi: { label: "Area fraction of the layer", min: 0.02, max: 0.5, step: 0.01, value: 0.08 } },
    draw(v, g) {
      const t = early(10), r = dwell(v, t), limit = v.tau / steel.mu, top = Math.max(2, Math.ceil(1.05 * (last(r).mean + limit))), a = g.axes({ x: { from: 0, to: 10, ticks: Book.ticks(0, 2, 4, 6, 8, 10), label: "time [[$creeplaw]]_{B}([[$sigma]]_{0,B}) [[$t]] [[$E]]_{B}/[[$sigma]]_{0,B}" }, y: { from: 0, to: top, ticks: Book.range(0, top).map(x => [x, String(x)]), label: "creep strain over [[$sigma]]_{0,B}/[[$E]]_{B}" } });
      const path = f => r.map((x, i) => [t[i], f(x)]); a.area([...path(x => x.mean), ...path(x => x.mean + limit).reverse()], { colour: "red" }); a.line(path(x => x.mean), { dash: true, width: 2 }); a.line(path(x => x.bulk), { colour: "blue", width: 3 }); a.line(path(x => x.layer), { colour: "red", width: 3 });
    },
    legend: () => [["line", "blue", "creep strain of the bulk"], ["line", "red", "creep strain of the layer"], ["dash", "ink", "mean creep strain of the section"], ["area", "red", "limit of Theorem 1 for the layer"]],
    values: v => { const r = dwell(v, [0, ...early(10, 60).slice(1)]), ahead = Math.max(...r.map(x => x.layer - x.mean)); return [[num(last(r).layer / last(r).bulk), "creep strain of the layer over that of the bulk, at the end"], [num(ahead), "largest lead of the layer over the mean"], [up(v.tau / steel.mu), "its limit, elastic strain of the layer at the start"]]; },
    caption: () => `Calculation: numerical solution of [[:follow]] and [[:compat]] for a bulk and a layer of one slice, with the Norton law, [[$n]] = ${steel.n} and [[$E]]_{L}/[[$E]]_{B} = ${steel.mu}. The index B belongs to the bulk. The mean is weighted by area and modulus.`
  });

  const relaxed = { bulk: (x, n) => (1 + (n - 1) * x) ** (1 / (1 - n)), slice: (x, { tau, mu, rho, n }) => (tau ** (1 - n) + (n - 1) * mu * rho ** -n * x) ** (1 / (1 - n)) };
  const crept = (x, v) => ({ bulk: 1 - relaxed.bulk(x, v.n), slice: (v.tau - relaxed.slice(x, v)) / v.mu });
  /** Time at which the creep rates of slice and bulk are equal. Below 0 or not finite: they are not equal at any time of the dwell. */
  const equalRates = ({ tau, mu, rho, n }) => (rho ** (n - 1) * tau ** (1 - n) - 1) / ((n - 1) * (1 - mu / rho));
  const verdict = ({ tau, mu, rho }) => tau >= Math.max(mu, rho) - 1e-9 ? "more" : tau <= Math.min(mu, rho) + 1e-9 ? "less" : "depends";
  const span10 = [-4, 6];
  Book.figure("slice-dwell", {
    alt: "Creep strain of a slice and of the bulk in a dwell at constant strain, against the length of the dwell", height: 430,
    choices: { view: { label: "View", options: [["ratio", "Slice over bulk"], ["strain", "Creep strains"]], value: "ratio" } },
    controls: { tau: { label: "Stress of the slice over that of the bulk at the start", min: 0.5, max: 3, step: 0.05, value: 1.2 }, mu: { label: "Ratio of the moduli [[$modulusratio]]", min: 0.8, max: 1.6, step: 0.05, value: 1 }, rho: { label: "Strength ratio [[$strengthratio]]", min: 0.8, max: 2.5, step: 0.05, value: 1.35 }, n: { label: "Stress exponent [[$n]]", min: 3, max: 12, step: 0.5, value: 10 } },
    draw(v, g) {
      const ratio = v.view === "ratio", x = { from: 10 ** span10[0], to: 10 ** span10[1], log: true, ticks: Book.decades(-4, 6).filter((_, i) => i % 2 === 0), label: "length of the dwell [[$creeplaw]]_{B}([[$sigma]]_{0,B}) [[$t]] [[$E]]_{B}/[[$sigma]]_{0,B}" }, end = v.tau / v.mu, top = Math.max(1.2, 1.1 * end), xs = Book.range(0, 200).map(i => 10 ** (span10[0] + (span10[1] - span10[0]) * i / 200)), meet = equalRates(v);
      const a = g.axes({ x, y: ratio ? { from: 1e-3, to: 1e3, log: true, ticks: Book.decades(-3, 3), label: "creep strain of the slice over that of the bulk" } : { from: 0, to: top, ticks: Book.ticks(0, 0.5, 1, ...(top > 1.6 ? [1.5] : []), ...(top > 2.1 ? [2] : []), ...(top > 3 ? [3] : [])), label: "creep strain over [[$sigma]]_{0,B}/[[$E]]_{B}" } });
      if (meet > x.from && meet < x.to) a.up(meet, { colour: "violet" });
      if (ratio) { a.across(1); a.across(end, { colour: "gold" }); a.line(xs.map(t => { const c = crept(t, v); return [t, fit(c.slice / c.bulk, 1e-3, 1e3)]; }), { colour: "red", width: 3 }); }
      else { a.across(1, { colour: "blue" }); a.across(end, { colour: "red" }); a.line(xs.map(t => [t, crept(t, v).bulk]), { colour: "blue", width: 3 }); a.line(xs.map(t => [t, crept(t, v).slice]), { colour: "red", width: 3 }); }
    },
    legend: v => [...(v.view === "ratio" ? [["line", "red", "ratio of the creep strains"], ["dash", "ink", "equal creep strains"], ["dash", "gold", "ratio of the elastic strains at the start"]] : [["line", "blue", "creep strain of the bulk"], ["line", "red", "creep strain of the slice"], ["dash", "ink", "elastic strains at the start, in the same colours"]]), ["dash", "violet", "time at which the creep rates are equal, if there is one"]],
    values: v => [[num(Math.min(v.mu, v.rho)), "up to this ratio of the start stresses the slice creeps at most as much as the bulk"], [num(Math.max(v.mu, v.rho)), "from this ratio on at least as much"], [{ more: "at least", less: "at most", depends: "depends" }[verdict(v)], verdict(v) === "depends" ? "on the length of the dwell, for the chosen ratio" : "the creep strain of the bulk in every dwell, for the chosen ratio"]],
    caption: () => "Calculation with the closed form of relaxation for the Norton law with one exponent, at constant strain. The index B belongs to the bulk. The axis of time is logarithmic, and so is that of the ratio."
  });

  /** One slice, elastic and perfectly plastic, in cycles at the strain range `range` (in yield strains of the bulk) with the dwell in which the bulk relaxes
   * from its yield stress to 0.7 of it. Yield stress `y` and stresses over the yield stress of the bulk. Starts of the first `count` dwells. */
  const held = n => (0.7 ** (1 - n) - 1) / (n - 1);
  const after = (s, { mu, rho, n }) => s > 0 ? relaxed.slice(held(n), { tau: s, mu, rho, n }) : s;
  const settled = (y, range, mu) => Math.max(0, Math.min(y, mu * range - y));
  function starts(y, range, law, count) { const R = law.mu * range, out = [Math.min(y, R)]; while (out.length < count) out.push(Math.min(y, Math.max(-y, after(last(out), law) - R) + R)); return out; }
  const bulkLaw = { mu: 1, rho: 1, n: steel.n };
  Book.figure("layer-cycle", {
    alt: "Stress against strain of the bulk and of a slice of the layer in one cycle with a dwell at the highest strain", height: 430,
    controls: { k: { label: "Cycle", min: 1, max: 30, step: 1, value: 1, show: k => String(k) }, range: { label: "Strain range over the yield strain of the bulk", min: 1, max: 7, step: 0.1, value: 3 }, y: { label: "Yield stress of the slice over that of the bulk", min: 1, max: 3, step: 0.05, value: 2.75 } },
    draw({ k, range, y }, g) {
      const a = g.axes({ x: { from: 0, to: 7.2, ticks: Book.ticks(0, 1, 2, 3, 4, 5, 6, 7), label: "strain over the yield strain of the bulk" }, y: { from: -3.1, to: 3.1, ticks: Book.ticks(-3, -2, -1, 0, 1, 2, 3), label: "stress over the yield stress of the bulk" } }); a.across(0, { colour: "soft", dash: false });
      for (const [yield_, law, c] of [[1, bulkLaw, "blue"], [y, steel, "red"]]) {
        const s = starts(yield_, range, law, k + 1), from = s[k - 1], end = after(from, law), turn = range - (end + yield_) / law.mu, low = Math.max(-yield_, end - law.mu * range), back = (yield_ - low) / law.mu;
        if (k === 1) a.line([[0, 0], [Math.min(range, yield_ / law.mu), Math.min(yield_, law.mu * range)], [range, from]], { colour: c, width: 1.5, dash: true });
        a.line([[range, end], ...(turn > 0 ? [[turn, -yield_]] : []), [0, low], ...(back < range ? [[back, yield_]] : []), [range, s[k]]], { colour: c, width: 2 }); a.line([[range, from], [range, end]], { colour: c, width: 5 }); a.point(range, from, { colour: c });
      }
    },
    legend: ({ k }) => [["line", "blue", "bulk"], ["line", "red", "slice of the layer"], ...(k === 1 ? [["dash", "ink", "first loading, in the same colours"]] : []), ["dot", "ink", "start of the dwell. The thick line below it is the relaxation"]],
    values: ({ k, range, y }) => { const s = starts(y, range, steel, k)[k - 1], b = starts(1, range, bulkLaw, k)[k - 1], c = (s - after(s, steel)) / steel.mu, d = b - after(b, bulkLaw); return [[num(s), "stress of the slice at the start of this dwell, over the yield stress of the bulk"], [num(settled(y, range, steel.mu)), "its limit after many cycles, Theorem 4"], [d > 1e-9 ? num(c / d) : "–", "creep strain of the slice over that of the bulk in this dwell"]]; },
    caption: () => `Calculation with elastic, perfectly plastic behaviour and Norton creep in the dwell: [[$modulusratio]] = ${steel.mu}, [[$strengthratio]] = ${steel.rho}, [[$n]] = ${steel.n}. The first loading starts without stress. The dwell has the length in which the bulk relaxes from its yield stress to 0.7 of it.`
  });

  const hard = [[1, "blue"], [1.5, "violet"], [2, "gold"], [2.73, "red"]];
  Book.figure("start-stress", {
    alt: "Stress at the start of the dwell against the number of the cycle for slices of four yield stresses", height: 430,
    controls: { range: { label: "Strain range over the yield strain of the bulk", min: 1, max: 7, step: 0.1, value: 3 } },
    draw({ range }, g) {
      const N = 10000, a = g.axes({ x: { from: 1, to: N, log: true, ticks: Book.decades(0, 4), label: "number of the cycle" }, y: { from: 0, to: 3, ticks: Book.ticks(0, 1, 2, 3), label: "start of dwell over yield stress of the bulk" } }), at = [...new Set(grid(0, 4, 120).map(v => Math.round(10 ** v)))];
      for (const [y, c] of hard) { const law = y === 1 ? bulkLaw : steel, s = starts(y, range, law, N); a.across(settled(y, range, law.mu), { colour: c }); a.line(at.map(k => [k, s[k - 1]]), { colour: c, width: 3 }); }
    },
    legend: () => [...hard.map(([y, c]) => ["line", c, y === 1 ? "bulk" : `slice with ${y} times the yield stress of the bulk`]), ["dash", "ink", "limits of Theorem 4, in the same colours"]],
    values: ({ range }) => hard.slice(1).map(([y]) => [num(settled(y, range, steel.mu)), `limit for the yield stress ${y}`]),
    caption: () => `Calculation as in the graph above, for 10 000 cycles. Stresses are divided by the yield stress of the bulk. All slices of the layer have [[$modulusratio]] = ${steel.mu} and [[$strengthratio]] = ${steel.rho}. The axis of the cycles is logarithmic.`
  });

  const limits = (y, { mu, rho }) => [(y + Math.min(mu, rho)) / mu, (y + Math.max(mu, rho)) / mu];
  const region = ({ range, y, mu, rho }) => { const [lo, hi] = limits(y, { mu, rho }), c = Math.min(mu, rho), C = Math.max(mu, rho); return y >= 2 * mu - c - 1e-9 && range <= lo + 1e-9 ? "at most" : y >= C - 1e-9 && range >= hi - 1e-9 ? "at least" : y > C && range > lo && range < hi ? "depends" : "open"; };
  Book.figure("range-map", {
    alt: "Regions of strain range and yield stress in which a slice creeps less or more per cycle than the bulk", height: 430,
    controls: { range: { label: "Strain range over the yield strain of the bulk", min: 1, max: 7, step: 0.05, value: 3 }, y: { label: "Yield stress of the slice over that of the bulk", min: 1, max: 3.5, step: 0.05, value: 2.75 }, mu: { label: "Ratio of the moduli [[$modulusratio]]", min: 1, max: 1.6, step: 0.05, value: 1.3 }, rho: { label: "Strength ratio [[$strengthratio]]", min: 1, max: 2, step: 0.05, value: 1.35 } },
    draw({ range, y, mu, rho }, g) {
      const a = g.axes({ x: { from: 1, to: 7, ticks: Book.ticks(1, 2, 3, 4, 5, 6, 7), label: "strain range over the yield strain of the bulk" }, y: { from: 1, to: 3.5, ticks: Book.ticks(1, 1.5, 2, 2.5, 3, 3.5), label: "yield stress of the slice over that of the bulk" } }), c = Math.min(mu, rho), C = Math.max(mu, rho), bottom = Math.max(1, 2 * mu - c), base = Math.max(1, C);
      const edge = (i, from) => grid(from, 3.5, 40).map(v => [fit(limits(v, { mu, rho })[i], 1, 7), v]);
      if (bottom < 3.5) { a.area([[1, bottom], ...edge(0, bottom), [1, 3.5]], { colour: "blue" }); a.line(edge(0, bottom), { colour: "blue", width: 3 }); } if (base < 3.5) { a.area([[7, base], ...edge(1, base), [7, 3.5]], { colour: "red" }); a.line(edge(1, base), { colour: "red", width: 3 }); }
      a.point(range, y, { colour: "ink" });
    },
    legend: () => [["area", "blue", "at most the creep strain of the bulk per cycle, for every length of the dwell"], ["area", "red", "at least that of the bulk, for every length of the dwell"], ["line", "blue", "first strain range"], ["line", "red", "second strain range"], ["dot", "ink", "chosen slice"]],
    values: v => { const [lo, hi] = limits(v.y, v), r = region(v); return [[down(lo), "first strain range of the chosen slice"], [up(hi), "second strain range"], [{ open: "no statement", depends: "depends" }[r] ?? r, { open: "of Theorem 5 for this slice and range", depends: "on the length of the dwell" }[r] ?? "the creep strain of the bulk per steady cycle"]]; },
    caption: () => "Calculation with [[:ranges]] for steady cycles at constant strain range. Between the two lines, above the lower end of the red one, the length of the dwell decides. In the rest of the region without colour the theorem makes no statement."
  });

  // ---------- layer at the surface of a tube ----------
  const root3 = Math.sqrt(3), power = (p, x, y) => Math.abs(p + 1) < 1e-9 ? Math.log(y / x) : (y ** (p + 1) - x ** (p + 1)) / (p + 1);   // integral of s^p from x to y
  /** Steady creep of a closed tube with the inner radius 1, the outer radius `b` and the inner pressure 1. The layer takes the part `depth` of the wall, its
   * strength relative to the bulk is `rho` at the surface and, if graded, falls in a straight line to that of the bulk at its depth. */
  function tube({ b, depth, rho, n, shape = "uniform" }) {
    const m = b - depth * (b - 1), e = -1 - 2 / n, slope = shape === "uniform" ? 0 : (rho - 1) / (b - m), base = rho - slope * b;
    const kappa = r => r < m ? 1 : base + slope * r, part = r => r <= m ? power(e, 1, r) : power(e, 1, m) + base * power(e, m, r) + slope * power(e + 1, m, r), W = part(b), plain = power(e, 1, b);
    const at = r => { const mises = root3 / 2 * kappa(r) * r ** (-2 / n) / W, radial = part(r) / W - 1, hoop = radial + 2 / root3 * mises; return { mises, radial, hoop, axial: (radial + hoop) / 2, h: 1 / root3 + radial / mises }; };
    return { m, W, plain, kappa, at, slower: (W / plain) ** n };
  }
  Book.figure("tube-section", {
    alt: "Cross-section of a tube under internal pressure with a layer at its outer surface, and the stresses on an element of the wall", height: w => w < 640 ? 620 : 340,
    draw(_, g) {
      const w = g.width, narrow = w < 640, cx = narrow ? w / 2 : 180, cy = 172, out = 140, mid = 124, bore = 86, ring = (r, fill, fade, k = 1.5) => g.raw(`<circle cx="${cx}" cy="${cy}" r="${r}" fill="var(--${fill})" fill-opacity="${fade}" stroke="var(--ink)" stroke-width="${k}"/>`);
      ring(out, "bg", 1); ring(out, "red", 0.3); ring(mid, "bg", 1, 1); ring(mid, "blue", 0.2, 1); ring(bore, "bg", 1);
      for (let i = 0; i < 12; i++) { const q = i * Math.PI / 6 + Math.PI / 12; g.arrow(cx + 56 * Math.cos(q), cy + 56 * Math.sin(q), cx + 82 * Math.cos(q), cy + 82 * Math.sin(q), { width: 1.5, head: 6 }); }
      g.text(cx, cy - 18, "pressure *P*", { at: "middle" }); g.arrow(cx, cy, cx + bore * Math.cos(2.7), cy + bore * Math.sin(2.7), { width: 1.2, head: 6 }); g.text(cx - 34, cy + 36, "*a*"); g.arrow(cx, cy, cx + out * Math.cos(0.42), cy + out * Math.sin(0.42), { width: 1.2, head: 6 }); g.text(cx + 30, cy + 34, "*b*");
      g.text(cx, cy + 110, "bulk", { at: "middle" }); g.text(cx + 104, cy - 124, "layer"); line(g, cx + 102, cy - 120, cx + 78, cy - 107, "soft");
      const ex = narrow ? w / 2 : w - 200, ey = narrow ? 480 : 172, k = 44; box(g, ex - k, ey - k, 2 * k, 2 * k, "blue", 0.2);
      g.arrow(ex - k, ey, ex - k - 46, ey, { width: 2.5 }); g.arrow(ex + k, ey, ex + k + 46, ey, { width: 2.5 }); g.text(ex + k + 50, ey + 5, "[[$sigma]]_{θ}"); g.arrow(ex, ey - k - 46, ex, ey - k, { width: 2.5 }); g.arrow(ex, ey + k + 46, ex, ey + k, { width: 2.5 }); g.text(ex + 10, ey - k - 26, "[[$sigma]]_{r}, compressive");
      g.raw(`<circle cx="${ex}" cy="${ey}" r="8" fill="none" stroke="var(--ink)" stroke-width="2"/><circle cx="${ex}" cy="${ey}" r="2.5" fill="var(--ink)"/>`); g.text(ex + 13, ey + 5, "[[$sigma]]_{z}");
    },
    legend: () => [["area", "blue", "bulk"], ["area", "red", "layer"], ["arrow", "ink", "pressure on the bore, and stresses on an element of the wall"], ["dot", "ink", "[[$sigma]]_{z}, stress along the axis, out of the plane"]],
    caption: () => "Schematic, not to scale. The circle is a section across the axis of a long tube with closed ends. The square is an element of its wall with the hoop stress, the radial stress and the axial stress. The radial direction points upwards."
  });

  const tubeShape = { label: "Layer", options: [["uniform", "Uniform layer"], ["graded", "Graded layer"]], value: "uniform" }, wallAt = b => grid(1, b, 240), place = (r, b) => (r - 1) / (b - 1);
  /** The same values on both sides of the edge of the layer, so that a jump is drawn as one. */
  const sides = ({ b, depth }) => { const m = b - depth * (b - 1), e = 1e-9; return [...wallAt(b).filter(r => Math.abs(r - m) > e), m - e, m + e].sort((x, y) => x - y); };
  Book.figure("tube-stress", {
    alt: "Steady stresses or triaxiality through the wall of a tube with a layer, and without one", height: 440,
    choices: { view: { label: "View", options: [["mises", "Equivalent stress"], ["three", "Three stresses"], ["h", "Triaxiality"]], value: "mises" }, shape: tubeShape },
    controls: { b: { label: "Outer over inner radius *b*/*a*", min: 1.05, max: 2, step: 0.05, value: 1.25 }, depth: { label: "Depth of the layer over the wall thickness", min: 0.02, max: 0.5, step: 0.02, value: 0.1 }, rho: { label: "Creep strength at the surface over that of the bulk", min: 1, max: 2.5, step: 0.05, value: 2 }, n: { label: "Stress exponent [[$n]]", min: 1, max: 12, step: 0.5, value: 10 } },
    draw(v, g) {
      const on = tube(v), off = tube({ ...v, rho: 1, shape: "uniform" }), rs = sides(v), all = rs.flatMap(r => [on.at(r), off.at(r)]), unit = 1 / off.at(v.b).mises;
      const keys = { mises: [["mises", "red"]], h: [["h", "red"]], three: [["hoop", "red"], ["axial", "violet"], ["radial", "blue"]] }[v.view], scale = v.view === "h" ? 1 : unit, high = Math.max(...all.flatMap(x => keys.map(([k]) => x[k] * scale))), low = Math.min(0, ...all.flatMap(x => keys.map(([k]) => x[k] * scale)));
      const top = v.view === "h" ? 0.8 : Math.ceil(2 * high + 0.1) / 2, bottom = low < 0 ? Math.floor(2 * low) / 2 : 0, a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.25, 0.5, 0.75, 1), label: "position in the wall, from bore to surface" }, y: { from: bottom, to: top, ticks: v.view === "h" ? Book.ticks(...[-1, -0.5, 0, 0.5].filter(x => x >= bottom)) : Book.range(Math.ceil(bottom), Math.floor(top), top - bottom > 6 ? 2 : 1).map(x => [x, String(x).replace("-", "−")]), label: v.view === "h" ? "triaxiality [[$triaxiality]]" : "stress over that of the plain surface" } });
      a.area([[1 - v.depth, bottom], [1 - v.depth, top], [1, top], [1, bottom]], { colour: "gold" }); if (bottom < 0) a.across(0, { colour: "soft", dash: false });
      if (v.view === "h") a.across(1 / root3, { colour: "ink" });
      for (const [k, c] of keys) { a.line(rs.map(r => [place(r, v.b), off.at(r)[k] * scale]), { colour: c, width: 2, dash: true }); a.line(rs.map(r => [place(r, v.b), on.at(r)[k] * scale]), { colour: c, width: 3 }); }
    },
    legend: ({ view }) => [...(view === "three" ? [["line", "red", "hoop stress"], ["line", "violet", "axial stress"], ["line", "blue", "radial stress"]] : [["line", "red", view === "h" ? "triaxiality" : "equivalent stress [[$mises]]"]]), ["dash", view === "three" ? "soft" : "red", view === "three" ? "the same tube without a layer, in the same colours" : "the same tube without a layer"], ...(view === "h" ? [["dash", "ink", "1/√3, value at the free surface"]] : []), ["area", "gold", "layer"]],
    values: v => { const on = tube(v), off = tube({ ...v, rho: 1, shape: "uniform" }); return [[num(on.at(v.b).mises / off.at(v.b).mises), "equivalent stress at the surface, with over without layer"], [num(on.at(1).mises / off.at(1).mises), "equivalent stress at the bore, with over without layer"], [num(1 / on.slower), "creep rate at every radius, with over without layer"], [num(on.at(v.b).h, 3), "triaxiality at the surface"]]; },
    caption: ({ shape }) => `Calculation with [[:steady]] and [[:radial]]. ${shape === "uniform" ? "The layer has one creep strength." : "The creep strength falls in a straight line from the surface to that of the bulk at the depth of the layer."} Stresses are divided by the equivalent stress at the outer surface of the tube without a layer.`
  });

  Book.figure("surface-time", {
    alt: "Time to a given damage at the surface of a tube with a layer over that without one, against the creep strength of the layer", height: 440,
    choices: { shape: tubeShape },
    controls: { f: { label: "Ductility without a layer over that of the layer *f*", min: 1, max: 5, step: 0.1, value: 3.5 }, depth: { label: "Depth of the layer over the wall thickness", min: 0.02, max: 0.5, step: 0.02, value: 0.1 }, b: { label: "Outer over inner radius *b*/*a*", min: 1.05, max: 2, step: 0.05, value: 1.25 }, n: { label: "Stress exponent [[$n]]", min: 1, max: 12, step: 0.5, value: 10 } },
    draw(v, g) {
      const a = g.axes({ x: { from: 1, to: 2.5, ticks: Book.ticks(1, 1.5, 2, 2.5), label: "creep strength at the surface over that of the bulk" }, y: { from: 0.1, to: 100, log: true, ticks: Book.decades(-1, 2), label: "ratio, with over without layer" } }), xs = grid(1, 2.5, 120), of = f => xs.map(rho => [rho, fit(f(tube({ ...v, rho }), tube({ ...v, rho: 1, shape: "uniform" })), 0.1, 100)]);
      a.across(1); a.line(of((on, off) => on.at(v.b).mises / off.at(v.b).mises), { colour: "gold", width: 2.5 }); a.line(of(on => on.slower), { colour: "blue", width: 2.5 }); a.line(of(on => on.slower / v.f), { colour: "red", width: 3 });
    },
    legend: () => [["line", "red", "time to a given damage at the surface"], ["line", "blue", "the same for equal ductilities"], ["line", "gold", "equivalent stress at the surface"], ["dash", "ink", "no effect of the layer"]],
    values: v => [1.37, 2].map(rho => [num(tube({ ...v, rho }).slower / v.f), `time ratio for a creep strength of ${rho} at the surface`]),
    caption: () => "Calculation with [[:time]] for the steady state. Values above 100 are drawn at 100. The vertical axis is logarithmic."
  });

  /** Published factors on the ductility against the triaxiality h, with the largest principal stress over the equivalent stress h + 1/√3. */
  const factors = n => { const k = (n - 0.5) / (n + 0.5), spindler = (p, q) => h => Math.exp(p * (1 - h - 1 / root3) + q * (0.5 - 1.5 * h)); return [
    ["Spindler, *p* = 2.38, *q* = 1.04", "blue", "line", spindler(2.38, 1.04)], ["Spindler, *p* = 0.15, *q* = 1.25", "blue", "dash", spindler(0.15, 1.25)], ["Cocks and Ashby", "red", "line", h => Math.sinh(2 * k / 3) / Math.sinh(2 * k * h)], ["Wen and Tu", "red", "dash", h => Math.exp(2 * k / 3 - 2 * k * h)],
    ["Manjoine, first form", "gold", "line", h => 1 / (3 * h)], ["Manjoine, second form", "gold", "dash", h => 2 ** (1 - 3 * h)], ["Rice and Tracey", "violet", "line", h => Math.exp(0.5 - 1.5 * h)]]; };
  Book.figure("ductility-factors", {
    alt: "Seven published factors on the creep ductility against the triaxiality, with the value at the free surface of a tube", height: 440,
    controls: { n: { label: "Stress exponent [[$n]]", min: 1, max: 12, step: 0.2, value: 9.8 }, h: { label: "Triaxiality [[$triaxiality]] in the wall", min: 0.34, max: 0.57, step: 0.01, value: 0.5 } },
    draw({ n, h }, g) {
      const a = g.axes({ x: { from: 1 / 3, to: 0.7, ticks: Book.ticks(0.4, 0.5, 0.6, 0.7), label: "triaxiality [[$triaxiality]]" }, y: { from: 0, to: 1.4, ticks: Book.ticks(0, 0.5, 1), label: "ductility over the uniaxial ductility" } });
      a.up(1 / root3); a.label(1 / root3, 1.4, "free surface", { dx: 6, dy: 16 }); a.up(h, { colour: "soft" }); for (const [, c, kind, f] of factors(n)) a.line(grid(1 / 3, 0.7, 120).map(x => [x, f(x)]), { colour: c, width: 2.5, dash: kind === "dash" });
    },
    legend: () => [...factors(10).map(([name, c, kind]) => [kind, c, name]), ["dash", "ink", "free surface of a tube, and the chosen triaxiality"]],
    values: ({ n, h }) => { const list = factors(n).map(([, , , f]) => [f(1 / root3), f(h)]), of = i => [Math.min(...list.map(x => x[i])), Math.max(...list.map(x => x[i]))].map(x => num(x)).join(" to "); return [[of(0), "the seven factors at the free surface"], [of(1), "the seven factors at the chosen triaxiality"]]; },
    caption: () => "Calculation with the published forms of the table below. The largest principal stress over the equivalent stress is [[$triaxiality]] + 1/√3, as in the wall of the tube. The curves are therefore not those for other stress states with the same triaxiality."
  });

  if (typeof module !== "undefined") module.exports = { bars, pair, run, three, early, profile, meanOf, slices, ahead, sequence, front, areas, steel, dwell, crept, equalRates, verdict, held, after, settled, starts, limits, region, tube, factors };
}
