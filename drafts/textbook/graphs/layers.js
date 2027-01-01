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
    controls: { phi: { label: "Area fraction of the layer [[$areafraction]]_{L}", min: 0.05, max: 0.5, step: 0.01, value: 0.2 }, rho: { label: "Strength ratio [[$strengthratio]]", min: 1, max: 3, step: 0.05, value: 2 } },
    draw({ state, phi, rho }, g) {
      const w = g.width, narrow = w < 640, x0 = narrow ? (w - 220) / 2 - 24 : 60, top = 70, tall = 150, wide = 220, cut = x0 + wide * (1 - phi), now = state === "start" ? 1.31 : rho, b = 1 / (1 - phi + phi * now), y = [b, now * b];
      box(g, x0 - 12, top - 12, wide + 24, 12, "soft", 0.5); box(g, x0 - 12, top + tall, wide + 24, 12, "soft", 0.5); box(g, x0, top, wide * (1 - phi), tall, "blue", 0.25); box(g, cut, top, wide * phi, tall, "red", 0.3);
      const c = x0 + wide / 2; g.arrow(c, top - 16, c, top - 46, { width: 3 }); g.arrow(c, top + tall + 16, c, top + tall + 46, { width: 3 }); g.text(c + 10, top - 34, "mean stress [[$meanstress]]"); g.text(c + 10, top + tall + 42, "mean stress [[$meanstress]]");
      g.text(x0 + wide * (1 - phi) / 2, top + tall / 2, "bulk", { at: "middle" }); g.text(x0 + wide * (1 - phi) / 2, top + tall / 2 + 20, "[[$areafraction]]_{B}, [[$E]]_{B}, [[$creeplaw]]_{B}", { at: "middle" }); g.text(x0 + wide + 18, top + tall / 2, "layer"); g.text(x0 + wide + 18, top + tall / 2 + 20, "[[$areafraction]]_{L}, [[$E]]_{L}, [[$creeplaw]]_{L}"); line(g, x0 + wide + 14, top + tall / 2 - 4, cut + wide * phi / 2, top + tall / 2 - 14, "soft");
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
    controls: { tau: { label: "Stress of the layer over that of the bulk at the start", min: 0.5, max: 3, step: 0.05, value: 2.75 }, rho: { label: "Strength ratio [[$strengthratio]]", min: 0.8, max: 3, step: 0.05, value: 1.75 }, phi: { label: "Area fraction of the layer [[$areafraction]]_{L}", min: 0.02, max: 0.5, step: 0.01, value: 0.08 }, n: { label: "Stress exponent [[$n]]", min: 3, max: 12, step: 0.5, value: 10 } },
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
    values: v => { const t = early(span), r = run(v), far = i => Math.max(...r.states.map((s, k) => Math.abs(s[2 + i] - t[k]))); return [[up(r.allowance), "allowance [[$allowance]] over [[$meanstress]]/[[$E]]_{B}"], [num(far(1)), "largest deviation of the layer from steady creep in the time shown"], [num(far(0)), "largest deviation of the bulk from steady creep in the time shown"]]; },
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
    values: ({ k }) => { const r = three(k, [0, ...slow]), y = r.states.map(s => s[1]), far = Math.max(...y.map(v => Math.abs(v - r.steady[1]))); return [[num(Math.max(...y)), "largest stress [[$sigma]]_{2} over [[$meanstress]] in the time shown"], [num(r.steady[1]), "steady stress [[$steadystress]]_{2} over [[$meanstress]]"], [num(far), "largest distance of [[$sigma]]_{2} from [[$steadystress]]_{2} in the time shown"], [up(r.allowance), "its limit by Theorem 3, [[$E]][[$allowance]]/[[$meanstress]]"]]; },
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
    values: v => { const r = ahead(v, 10 ** v.k); return [[up(r.allowance), "allowance [[$allowance]] over [[$meanstress]]/[[$E]]"], [num(Math.max(...r.lead.map(Math.abs))), "largest difference between slice and specimen at this time"]]; },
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
    caption: () => "Calculation of the stresses for a section that stays straight, with the area fraction 0.2 of the layer, larger than in practice, elastic loading, [[$E]]_{L}/[[$E]]_{B} = 1.31 and the strength ratio 1.37. The histories above are schematic. In both sequences the finished layer has the same steady stress. The stress at the start is different, and with it the way to the steady stress."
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
    controls: { form: { label: "Time in which the layer forms, [[$creeplaw]]_{B}([[$meanstress]]) [[$t]] [[$E]]_{B}/[[$meanstress]]", min: 0, max: 3, step: 0.05, value: 0.5 }, rho: { label: "Strength ratio [[$strengthratio]] of the finished layer", min: 0.8, max: 2.5, step: 0.05, value: 1.35 }, mu: { label: "Ratio of the moduli [[$modulusratio]] of the finished layer", min: 1, max: 1.6, step: 0.05, value: 1.3 }, phi: { label: "Area fraction of the layer [[$areafraction]]", min: 0.02, max: 0.5, step: 0.01, value: 0.08 }, n: { label: "Stress exponent [[$n]]", min: 3, max: 12, step: 0.5, value: 10 } },
    draw(v, g) {
      const end = +v.end, t = early(end), r = sequence(v, t), stress = v.view === "stress", top = stress ? Math.max(r.limit, r.begin) > 1.7 ? 2.5 : 1.75 : Math.max(1.2 * end, 1.05 * last(r.states)[1], 1.05 * last(r.states)[4]), step = [0.1, 0.2, 0.5, 1, 2, 5].find(s => top / s < 6), lo = stress ? 0.5 : 0, holds = v.rho >= 1;
      const a = g.axes({ x: { from: 0, to: end, ticks: end < 1 ? Book.ticks(0, 0.1, 0.2, 0.3) : Book.ticks(0, 1, 2, 3), label: "time [[$creeplaw]]_{B}([[$meanstress]]) [[$t]] [[$E]]_{B}/[[$meanstress]]" }, y: stress ? { from: lo, to: top, ticks: Book.ticks(0.5, 1, 1.5, ...(top > 2 ? [2, 2.5] : [])), label: "stress of the layer over [[$meanstress]]" } : { from: 0, to: top, ticks: Book.range(0, Math.floor(top / step)).map(i => [i * step, num(i * step, step < 1 ? 1 : 0)]), label: "creep strain over [[$meanstress]]/[[$E]]_{B}" } });
      const path = i => r.states.map((s, k) => [t[k], fit(s[i], lo, top)]);
      if (stress) { if (holds) a.area([[0, 1], [0, r.limit], [end, r.limit], [end, 1]], { colour: "red" }); a.across(1, { colour: "ink" }); }
      else { const more = r.limit * (1 - 1 / v.mu); if (holds) a.area([...path(1), ...r.states.map((s, k) => [t[k], fit(s[1] + more, 0, top)]).reverse()], { colour: "gold" }); a.line([[0, 0], [end, end]], { dash: true, width: 2 }); }
      a.line(path(stress ? 3 : 4), { colour: "gold", width: 3 }); a.line(path(stress ? 0 : 1), { colour: "red", width: 3 });
    },
    legend: v => [["line", "red", "layer that forms under load"], ["line", "gold", "layer formed before the load"], ["dash", "ink", v.view === "stress" ? "mean stress [[$meanstress]]" : "creep strain of the section without a layer"], ...(v.rho < 1 ? [] : [v.view === "stress" ? ["area", "red", "limits of Theorem 2 for the layer that forms under load"] : ["area", "gold", "limit of Theorem 4 for the layer formed before the load"]])],
    values: v => { const r = sequence(v, [0, +v.end]), e = last(r.states), less = e[2] - e[1]; return [[num(e[1], 3), "creep strain of the layer that forms under load, at the end, over [[$meanstress]]/[[$E]]_{B}"], [num(e[4], 3), "creep strain of the layer formed before the load"], [num(less, 3), "lag of the first behind the strain of the section"], ...(v.rho < 1 ? [] : [[up(r.limit * (1 - 1 / v.mu), 3), "limit of Theorem 4 for the difference of the two creep strains"]])]; },
    caption: v => "Calculation: numerical solution of [[:rate]] for a section that stays straight, with the Norton law and one exponent. Modulus and creep rate of the first layer change from those of the bulk to those of the finished layer in the given time. Time is measured by the creep strain of the section without a layer." + (v.rho < 1 ? " With [[$strengthratio]] < 1 the finished layer creeps faster than the bulk at equal stress. The conditions of Theorems 2 to 4 are broken: the stress of the layer that forms under load falls below the mean stress, and this layer creeps more than the section without a layer." : shared(v.phi, v.mu) > shared(v.phi, v.rho) + 1e-9 ? " The layer formed before the load starts here above the steady stress. It can creep more than the section without a layer." : "")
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
    values: v => { const r = dwell(v, early(10, 400)), ahead = Math.max(...r.map(x => x.layer - x.mean)); return [[num(last(r).layer / last(r).bulk), "creep strain of the layer over that of the bulk, at the end"], [num(ahead), "largest lead of the layer over the mean in the time shown"], [up(v.tau / steel.mu), "its limit, elastic strain of the layer at the start"]]; },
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
      if (ratio) { a.across(1); a.across(end, { colour: "gold" }); a.line(xs.map(t => { const c = crept(t, v); return [t, c.slice / c.bulk]; }).filter(([, r]) => r >= 1e-3 && r <= 1e3), { colour: "red", width: 3 }); }
      else { a.across(1, { colour: "blue" }); a.across(end, { colour: "red" }); a.line(xs.map(t => [t, crept(t, v).bulk]), { colour: "blue", width: 3 }); a.line(xs.map(t => [t, crept(t, v).slice]), { colour: "red", width: 3 }); }
    },
    legend: v => [...(v.view === "ratio" ? [["line", "red", "ratio of the creep strains"], ["dash", "ink", "equal creep strains"], ["dash", "gold", "ratio of the elastic strains at the start"]] : [["line", "blue", "creep strain of the bulk"], ["line", "red", "creep strain of the slice"], ["dash", "ink", "elastic strains at the start, in the same colours"]]), ["dash", "violet", "time at which the creep rates are equal, if there is one"]],
    values: v => [[num(Math.min(v.mu, v.rho)), "up to this ratio of the start stresses the slice creeps at most as much as the bulk"], [num(Math.max(v.mu, v.rho)), "from this ratio on at least as much"], [{ more: "at least", less: "at most", depends: "depends" }[verdict(v)], verdict(v) === "depends" ? "on the length of the dwell, for the chosen ratio" : "the creep strain of the bulk in every dwell, for the chosen ratio"]],
    caption: () => "Calculation with the closed form of relaxation for the Norton law with one exponent, at constant strain. The index B belongs to the bulk. The axis of time is logarithmic, and so is that of the ratio. A ratio outside the range of the axis is not drawn."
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
    caption: () => "Calculation with [[:ranges]] for steady cycles at constant strain range. For [[$n]] > 1 and a yield stress above the lower end of the red line, the length of the dwell decides between the first and the second strain range, also where the blue line is not drawn. In the rest of the region without colour the theorem makes no statement."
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

  // ---------- chapter ----------
  /** Stress of a part over three cycles of start, dwell and shut-down. Times in units of the cycle. */
  function history(y, law, range) {
    const out = [[0, 0]], n = law.n, hold = held(n), R = law.mu * range, ramp = 0.06, rest = 0.06, long = 1 - 2 * ramp - rest; let t = 0, s = 0;
    for (let k = 0; k < 3; k++) {
      for (const v of grid(0, 1, 20).slice(1)) out.push([t + ramp * v, Math.min(y, s + R * v)]); t += ramp; s = Math.min(y, s + R); const from = s;
      for (const v of grid(0, 1, 40).slice(1)) { s = relaxed.slice(hold * v, { tau: from, mu: law.mu, rho: law.rho, n }); out.push([t + long * v, s]); } t += long; const end = s;
      for (const v of grid(0, 1, 20).slice(1)) { s = Math.max(-y, end - R * v); out.push([t + ramp * v, s]); } t += ramp + rest; out.push([t, s]);
    }
    return out;
  }
  Book.figure("service-wall", {
    alt: "Left: wall with the gas at its outer surface and the hardness over the depth. Right: strain and stresses over three cycles of start, dwell and shut-down", height: w => w < 640 ? 890 : 455,
    draw(_, g) {
      const w = g.width, narrow = w < 640, x0 = 54, wide = narrow ? w - 68 : 250, top = 56, tall = 130, skin = wide * 0.24, hard = [x0, 236, x0 + wide, narrow ? 360 : 380];
      g.text(x0, top - 30, "hot gas with carbon dioxide outside"); box(g, x0, top, wide, tall, "blue", 0.2); box(g, x0, top, skin, tall, "red", 0.3);
      for (const y of [0.2, 0.5, 0.8]) g.arrow(x0 - 30, top + tall * y, x0 + skin * 0.6, top + tall * y, { width: 2, head: 7 }); g.text(x0 - 46, top - 8, "carbon"); g.text(x0 + skin + 10, top + 24, "layer to the left"); g.text(x0 + skin + (wide - skin) / 2, top + tall / 2 + 20, "bulk", { at: "middle" });
      const h = g.axes({ x: { from: 0, to: 1, ticks: [], label: "depth below the outer surface" }, y: { from: 0, to: 2.4, ticks: Book.ticks(0, 1, 2), label: "hardness over that of the bulk" }, box: hard }); h.area([[0, 0], [0, 2.4], [0.24, 2.4], [0.24, 0]], { colour: "red" }); h.line(grid(0, 1, 80).map(x => [x, 1 + 1.1 * Math.exp(-((x / 0.14) ** 1.4))]), { colour: "ink", width: 3 });
      const left = narrow ? 54 : 380, at = narrow ? 448 : 30, x = { from: 0, to: 3, ticks: [], label: "time: start, dwell, shut-down" }, ramp = 0.06, rest = 0.06;
      const e = g.axes({ x, y: { from: 0, to: 1.2, ticks: [], label: "strain of the section" }, box: [left, at + 6, w - 14, at + 76] }); e.line([0, 1, 2].flatMap(k => [[k, 0], [k + ramp, 1], [k + 1 - ramp - rest, 1], [k + 1 - rest, 0]]).concat([[3, 0]]), { colour: "ink", width: 2.5 });
      const a = g.axes({ x, y: { from: -3, to: 3, ticks: Book.ticks(-3, -2, -1, 0, 1, 2, 3), label: "stress over the yield stress of the bulk" }, box: [left, at + 158, w - 14, at + 375] }); a.across(0, { colour: "soft", dash: false }); a.line(history(1, bulkLaw, 3), { colour: "blue", width: 2.5 }); a.line(history(2.73, steel, 3), { colour: "red", width: 2.5 });
    },
    legend: () => [["area", "red", "layer"], ["area", "blue", "bulk"], ["line", "red", "stress at the surface of the layer"], ["line", "blue", "stress of the bulk"]],
    caption: () => `Drawing and profile of the hardness: schematic. Stresses: calculation for a section that is strained through 3 yield strains of the bulk in each cycle, with elastic, perfectly plastic behaviour and Norton creep in the dwell. The surface has 2.73 times the yield stress and ${steel.mu} times the modulus of the bulk, the strength ratio ${steel.rho} and [[$n]] = ${steel.n}. The bulk relaxes to 0.7 of its yield stress in each dwell. Starts and shut-downs are drawn longer than they are.`
  });

  /** Creep damage at the surface of a section with a layer under constant load after elastic loading, against the creep strain `x` of the same section without
   * a layer. Strains in per cent, ductility 2.6 % without a layer. */
  const plainDuctility = 2.6, surfaceDamage = ({ phi, rho, d, load, n = 10 }, xs) => { const unit = 100 * load / 157000, slower = (1 - phi + phi * rho) ** n, r = pair({ phi, mu: steel.mu, rho, n, tau: steel.mu }, xs.map(x => x / slower / unit)); return r.states.map((y, i) => ({ x: xs[i], layer: y[3] * unit / d, creep: y[3] * unit, plain: xs[i] / plainDuctility })); };
  const reach = list => { const i = list.findIndex(p => p.layer >= 1); if (i < 1) return null; const [a, b] = [list[i - 1], list[i]]; return a.x + (b.x - a.x) * (1 - a.layer) / (b.layer - a.layer); };
  Book.figure("layer-summary", {
    alt: "Creep damage at the surface with and without a layer, against the creep strain of the section without a layer", height: 430,
    controls: { phi: { label: "Area fraction of the layer [[$areafraction]]", min: 0.02, max: 0.5, step: 0.01, value: 0.08 }, rho: { label: "Strength ratio [[$strengthratio]]", min: 1, max: 2.5, step: 0.05, value: 1.35 }, d: { label: "Ductility of the layer in %", min: 0.25, max: 2.6, step: 0.05, value: 0.75 }, load: { label: "Mean stress [[$meanstress]] in MPa", min: 20, max: 130, step: 5, value: 100 } },
    draw(v, g) {
      const r = surfaceDamage(v, early(3, 120)), a = g.axes({ x: { from: 0, to: 3, ticks: Book.ticks(0, 1, 2, 3), label: "creep strain of the section without a layer in %" }, y: { from: 0, to: 1.2, ticks: Book.ticks(0, 0.5, 1), label: "creep damage at the surface" } });
      a.across(1); a.line(r.filter(p => p.plain <= 1.2).map(p => [p.x, p.plain]), { colour: "blue", width: 3 }); a.line(r.filter(p => p.layer <= 1.2).map(p => [p.x, p.layer]), { colour: "red", width: 3 });
    },
    legend: () => [["line", "red", "with a layer, formed before the load"], ["line", "blue", "without a layer"], ["dash", "ink", "ductility exhausted"]],
    values: v => { const x = reach(surfaceDamage(v, early(3, 120))); return [[x === null ? "> 3 %" : `${num(x)} %`, "creep strain of the section without a layer when the surface of the layer has reached a damage of one"], [`${num(plainDuctility, 1)} %`, "the same for the surface without a layer"], [num((1 - v.phi + v.phi * v.rho) ** 10), "factor by which the layer slows the steady creep of the section"]]; },
    caption: () => "Calculation for two parallel parts under constant load: Norton law with [[$n]] = 10, moduli of 157 and 205 GPa, elastic loading, constant ductilities, 2.6 % without a layer. The horizontal axis is a measure of time, because the section without a layer creeps at a constant rate."
  });

  // ---------- pictures of the ideas ----------
  Book.figure("strain-parts", {
    alt: "Bulk and layer as two columns of equal height. Each is the sum of mismatch strain, elastic strain and creep strain", height: 400,
    controls: { t: { label: "Time, as creep strain of steady creep over [[$meanstress]]/[[$E]]_{B}", min: 0, max: 3, step: 0.05, value: 0.5 } },
    draw({ t }, g) {
      const p = parts(t), a = g.axes({ x: { from: 0, to: 2, ticks: [[0.5, "bulk"], [1.5, "layer"]], label: "part of the section" }, y: { from: 0, to: 5, ticks: Book.ticks(0, 1, 2, 3, 4, 5), label: "strain over [[$meanstress]]/[[$E]]_{B}" } });
      p.columns.forEach((list, i) => { let y = 0; for (const [v, c, name] of list) { a.area([[i + 0.2, y], [i + 0.2, y + v], [i + 0.8, y + v], [i + 0.8, y]], { colour: c }); a.line([[i + 0.2, y], [i + 0.2, y + v], [i + 0.8, y + v], [i + 0.8, y], [i + 0.2, y]], { colour: c, width: 1.5 }); if (v > 0.25) a.label(i + 0.5, y + v / 2, name, { at: "middle", dy: 5 }); y += v; } });
      a.across(p.total);
    },
    legend: () => [["area", "gold", "mismatch strain *m*_{i}, here plastic strain of the loading"], ["area", "blue", "elastic strain [[$sigma]]_{i}/[[$E]]_{i}"], ["area", "red", "creep strain [[$strain]]_{i}"], ["dash", "ink", "total strain [[$varepsilon]], equal in both parts"]],
    values: ({ t }) => { const p = parts(t); return [[num(p.sigma[0]), "stress of the bulk over [[$meanstress]]"], [num(p.sigma[1]), "stress of the layer over [[$meanstress]]"], [num(p.total), "total strain of both over [[$meanstress]]/[[$E]]_{B}"]]; },
    caption: () => "Calculation with [[:balance]] to [[:law]] for an assumed section: area fraction 0.2 of the layer, strength ratio 1.37, ratio of the moduli 1.31, [[$n]] = 10. The bulk has yielded during the loading and the layer not, so that the layer starts at twice the stress of the bulk. After the loading no part yields. Both columns always have one height: the creep strain of the layer beyond that of the bulk is equal to the elastic strain that the layer has lost plus that which the bulk has gained."
  });
  /** Strains of a bulk that has yielded at loading and of a layer that has not, over the mean stress over the modulus of the bulk. */
  function parts(t) {
    const mu = steel.mu, y = last(pair({ phi: 0.2, mu, rho: steel.rho, n: 10, tau: 2 }, [0, Math.max(t, 1e-9)]).states), b = 1 / 1.2, plastic = 2 * b / mu - b;
    return { sigma: [y[0], y[1]], total: y[1] / mu + y[3], columns: [[[plastic, "gold", "plastic"], [y[0], "blue", "elastic"], [y[2], "red", "creep"]], [[0, "gold", ""], [y[1] / mu, "blue", "elastic"], [y[3], "red", "creep"]]] };
  }

  Book.figure("common-rate", {
    alt: "Creep rate against stress of bulk and layer. A horizontal line at the common rate meets the two curves at the two steady stresses", height: 420,
    controls: { rho: { label: "Strength ratio [[$strengthratio]]", min: 1, max: 2.5, step: 0.05, value: 1.8 }, phi: { label: "Area fraction of the layer [[$areafraction]]_{L}", min: 0.02, max: 0.9, step: 0.01, value: 0.2 } },
    draw({ rho, phi }, g) {
      const n = 5, b = 1 / (1 - phi + phi * rho), rate = b ** n, a = g.axes({ x: { from: 0, to: 2.5, ticks: Book.ticks(0, 0.5, 1, 1.5, 2, 2.5), label: "stress over the mean stress [[$meanstress]]" }, y: { from: 0, to: 1.5, ticks: Book.ticks(0, 0.5, 1, 1.5), label: "creep rate over that of the bulk at [[$meanstress]]" } });
      a.area([[0, 0], [0, 0.001], [1, 0.001], [1, 0]], { colour: "soft" }); a.line([[1, 0], [1, 1], [0, 1]], { colour: "soft", width: 1.5 }); a.line(grid(0, 1.5 ** (1 / n), 90).map(x => [x, x ** n]), { colour: "blue", width: 3 }); a.line(grid(0, Math.min(2.5, rho * 1.5 ** (1 / n)), 90).map(x => [x, (x / rho) ** n]), { colour: "red", width: 3 });
      a.across(rate); for (const [x, c] of [[b, "blue"], [rho * b, "red"]]) { a.line([[x, 0], [x, rate]], { colour: c, width: 1.5, dash: true }); a.point(x, rate, { colour: c }); }
    },
    legend: () => [["line", "blue", "creep law of the bulk"], ["line", "red", "creep law of the layer"], ["dash", "ink", "common creep rate [[$steadyrate]]"], ["dot", "blue", "steady stress [[$steadystress]]_{B}"], ["dot", "red", "steady stress [[$steadystress]]_{L}"], ["line", "soft", "bulk alone, under [[$meanstress]]"]],
    values: ({ rho, phi }) => { const b = 1 / (1 - phi + phi * rho); return [[num(b), "[[$steadystress]]_{B} over [[$meanstress]]"], [num(rho * b), "[[$steadystress]]_{L} over [[$meanstress]]"], [num((1 - phi) * b + phi * rho * b), "sum of area fraction times stress, over [[$meanstress]]"], [num(b ** 5), "common rate over that of the bulk alone"]]; },
    caption: () => "Calculation with [[:steady]] and [[:steadyrate]] for two parts and the assumed exponent [[$n]] = 5. Equal strain asks for one creep rate, which is a horizontal line. Equilibrium sets its height: the two stresses, weighted by the area fractions, have the mean [[$meanstress]]."
  });

  Book.figure("no-overtaking", {
    alt: "Two functions of time. The lower one may touch the upper one and cannot cross it, because it is not the faster one above it", height: 380,
    draw(_, g) {
      const v = t => 0.55 + 0.28 * Math.sin(1.1 * t) + 0.05 * t, u = t => v(t) - 0.03 * (t - 3) ** 2 * (1 + 0.2 * t), a = g.axes({ x: { from: 0, to: 6, ticks: [], label: "time [[$t]]" }, y: { from: 0, to: 1.5, ticks: [], label: "value of the functions" } }), ts = grid(0, 6, 120);
      a.area([...ts.map(t => [t, v(t)]), [6, 1.5], [0, 1.5]], { colour: "gold" }); a.line(ts.map(t => [t, v(t)]), { colour: "blue", width: 3 }); a.line(ts.map(t => [t, fit(u(t), 0, 1.5)]).filter(([t]) => u(t) > 0), { colour: "red", width: 3 });
      a.line(grid(3, 4.6, 30).map(t => [t, v(t) + 0.16 * (t - 3) ** 1.5]), { colour: "red", width: 2, dash: true }); a.point(3, v(3), { colour: "red" }); a.label(4.6, v(4.6) + 0.16 * 1.6 ** 1.5, "excluded", { at: "middle", dy: -8 }); a.label(0.15, 1.5, "here *u* must not be the faster one", { dy: 20 }); a.label(5.9, v(5.9), "*v*", { dy: -10, at: "middle" }); a.label(0.55, u(0.55), "*u*", { dx: 12, dy: 4 });
    },
    legend: () => [["line", "blue", "upper function *v*"], ["line", "red", "function *u*, which starts below it and may touch it"], ["dash", "red", "course above *v*: *u* would have to rise faster than *v* there"], ["area", "gold", "region *u* > *v*: only here *u* must not be the faster one"]],
    caption: () => "Sketch, not to scale, with two assumed functions. The condition of the lemma is needed only in the coloured region, where *u* is ahead. Outside of it *u* may rise as fast as it will. To move into the region, *u* would have to gain on *v* inside it."
  });

  Book.figure("mean-strength", {
    alt: "Creep strength of the slices of a layer as steps over the depth, with the uniform layer of the same area", height: 400,
    controls: { peak: { label: "Creep strength at the surface over that of the bulk", min: 1.3, max: 2.5, step: 0.05, value: 2.3 }, N: { label: "Number of slices", min: 2, max: 12, step: 1, value: 6, show: k => String(k) } },
    draw({ peak, N }, g) {
      const k = sliced(peak, N), mean = k.reduce((s, v) => s + v, 0) / N, a = g.axes({ x: { from: 0, to: 1.25, ticks: [[0, "surface"], [1, "depth of the layer"]], label: "depth" }, y: { from: 0, to: 2.5, ticks: Book.ticks(0, 1, 2), label: "strength or steady stress over the bulk" } });
      k.forEach((v, i) => a.area([[i / N, mean], [i / N, v], [(i + 1) / N, v], [(i + 1) / N, mean]], { colour: v > mean ? "red" : "blue" })); a.line(stairs(k.map((v, i) => [i / N, (i + 1) / N, v])), { colour: "red", width: 2.5 }); a.line([[1, last(k)], [1, 1], [1.25, 1]], { colour: "ink", width: 2.5 }); a.line([[0, mean], [1, mean]], { colour: "gold", width: 3 });
    },
    legend: () => [["line", "red", "slices of the layer"], ["line", "gold", "uniform layer with the mean creep strength"], ["line", "ink", "bulk"], ["area", "red", "load of the strong slices beyond that of the uniform layer"], ["area", "blue", "load by which the weak slices fall short of it. Both areas are equal"]],
    values: ({ peak, N }) => { const k = sliced(peak, N), mean = k.reduce((s, v) => s + v, 0) / N; return [[num(mean), "mean creep strength over that of the bulk"], [num(k[0] / mean), "stress of the slice at the surface over that of the uniform layer"]]; },
    caption: () => "Calculation with [[:mean]] and [[:slice]] for slices of equal thickness and an assumed profile, the error function. In steady creep with one exponent the steady stress of each part is in proportion to its creep strength, so that one vertical axis serves for both. The areas above and below the mean are equal. The load of the layer and with it the creep rate of the section therefore stay."
  });
  const sliced = (peak, N) => { const f = profile("erfc", peak); return Book.range(0, N - 1).map(i => f((i + 0.5) / N)); };

  /** Times, as steady creep strain over d_j, at which part i has reached its ductility at the latest and part j at the earliest. */
  const order = ({ di, a }) => ({ latest: di + a, earliest: 1 - a });
  Book.figure("crack-order", {
    alt: "Band around the line of steady creep that contains the creep strain of every part, with the ductilities of two parts as horizontal lines", height: 420,
    controls: { di: { label: "Ductility *d*_{i} over *d*_{j}", min: 0.3, max: 0.95, step: 0.05, value: 0.6 }, a: { label: "Allowance [[$allowance]] over *d*_{j}", min: 0, max: 0.3, step: 0.01, value: 0.1 } },
    draw({ di, a: w }, g) {
      const a = g.axes({ x: { from: 0, to: 1.4, ticks: Book.ticks(0, 0.5, 1), label: "steady creep strain [[$steadyrate]] [[$t]] over *d*_{j}" }, y: { from: 0, to: 1.4, ticks: Book.ticks(0, 0.5, 1), label: "creep strain over *d*_{j}" } }), { latest, earliest } = order({ di, a: w });
      a.area([[0, 0], [0, w], [1.4 - w, 1.4], [1.4, 1.4], [1.4, 1.4 - w], [w, 0]], { colour: "gold" }); a.line([[0, 0], [1.4, 1.4]], { colour: "ink", width: 1.5 }); a.across(1, { colour: "blue" }); a.across(di, { colour: "red" });
      for (const [x, y, c] of [[latest, di, "red"], [earliest, 1, "blue"]]) { a.line([[x, 0], [x, y]], { colour: c, width: 2 }); a.point(x, y, { colour: c }); }
    },
    legend: () => [["area", "gold", "range within which the creep strain of every part stays"], ["line", "ink", "steady creep"], ["dash", "blue", "ductility *d*_{j}"], ["dash", "red", "ductility *d*_{i}"], ["dot", "blue", "earliest time at which part *j* can reach *d*_{j}"], ["dot", "red", "latest time at which part *i* reaches *d*_{i}"]],
    values: v => { const { latest, earliest } = order(v); return [[num(latest), "latest time for part *i*, as steady creep strain"], [num(earliest), "earliest time for part *j*"], [latest <= earliest + 1e-9 ? "part *i* first" : "no statement", latest <= earliest + 1e-9 ? "condition [[:order]] is fulfilled" : "condition [[:order]] is not fulfilled"]]; },
    caption: () => "Calculation. The creep strain of every part stays within the allowance [[$allowance]] above and below the line of steady creep. If the red point lies to the left of the blue one or below it at the same time, part *i* has reached its ductility at the latest when part *j* reaches its own. The distance that is needed is twice the allowance, as in [[:order]]."
  });

  Book.figure("stress-drift", {
    alt: "Creep rates of bulk and layer against the stress of the layer. They drive the stress back between the mean stress and its upper limit", height: 430,
    controls: { rho: { label: "Strength ratio [[$strengthratio]] of the finished layer", min: 1, max: 2.5, step: 0.05, value: 1.6 }, phi: { label: "Area fraction of the layer [[$areafraction]]", min: 0.02, max: 0.5, step: 0.01, value: 0.15 } },
    draw({ rho, phi }, g) {
      const a = g.axes({ x: { from: 0.5, to: 2.75, ticks: Book.ticks(0.5, 1, 1.5, 2, 2.5), label: "stress of the layer over [[$meanstress]]" }, y: { from: 0, to: 2.5, ticks: Book.ticks(0, 1, 2), label: "strain rate over [[$creeplaw]]_{B}([[$meanstress]])" } }), s = shared(phi, rho), xs = grid(0.5, 2.75, 150), cut = f => xs.map(x => [x, fit(f(x), 0, 2.5)]), soft = x => drift.layer(x, 1), hard = x => drift.layer(x, rho);
      a.area([...cut(soft), ...cut(hard).reverse()], { colour: "red" }); a.area([[1, 0], [1, 2.5], [s, 2.5], [s, 0]], { colour: "gold" }); a.line(cut(soft).filter(([, y]) => y < 2.5), { colour: "red", width: 2, dash: true }); a.line(cut(hard).filter(([, y]) => y < 2.5), { colour: "red", width: 3 }); a.line(cut(x => drift.bulk(x, phi)).filter(([, y]) => y < 2.5), { colour: "blue", width: 3 });
      a.point(1, 1, { colour: "ink" }); a.point(s, hard(s), { colour: "ink" }); const arrow = (x0, x1) => g.arrow(a.X(x0), a.Y(0.14), a.X(x1), a.Y(0.14), { width: 3 }); arrow(0.62, 0.9); if (s < 2.35) arrow(Math.min(s + 0.38, 2.7), s + 0.08);
    },
    legend: () => [["line", "blue", "bulk beside the layer"], ["line", "red", "finished layer"], ["dash", "red", "layer before it has hardened"], ["area", "red", "layer during its formation"], ["area", "gold", "stresses between [[$meanstress]] and [[$sigma]]_{lim}"], ["arrow", "ink", "direction in which the stress of the layer changes outside of them"]],
    values: ({ rho, phi }) => [[num(shared(phi, rho)), "[[$sigma]]_{lim} over [[$meanstress]]"], [num(drift.bulk(shared(phi, rho), phi)), "strain rate there, over that of the section without a layer"]],
    caption: () => "Calculation with the Norton law, one exponent, assumed as [[$n]] = 5, and [[:steadylimit]]. By [[:rate]] the stress of the layer rises where the bulk is faster (blue above red) and falls where the layer is faster. Below [[$meanstress]] the bulk is always faster, above [[$sigma]]_{lim} the layer is. In the coloured strip the direction depends on how far the layer has hardened."
  });
  const drift = { bulk: (x, phi) => Math.max(0, (1 - phi * x) / (1 - phi)) ** 5, layer: (x, rho) => (x / rho) ** 5 };

  /** Strains of a section with a layer that forms under load: times, creep strain of the layer, gained strain and the limits [[:lag]] of their difference. */
  const lagging = ({ form, rho }, times) => { const v = { phi: 0.2, mu: 1.3, rho, n: 10, form }, r = sequence(v, times); return r.states.map((y, i) => { const m = r.modulus(times[i]); return { t: times[i], layer: y[1], gained: y[2], low: (y[0] - 1) / m, high: r.limit - 1 - (r.limit - y[0]) / m }; }); };
  Book.figure("layer-lag", {
    alt: "Creep strain of the section without a layer, strain gained by the section with a layer, and creep strain of the layer, which lags behind it", height: 430,
    controls: { form: { label: "Time in which the layer forms, [[$creeplaw]]_{B}([[$meanstress]]) [[$t]] [[$E]]_{B}/[[$meanstress]]", min: 0, max: 1, step: 0.05, value: 0.4 }, rho: { label: "Strength ratio [[$strengthratio]] of the finished layer", min: 1, max: 1.8, step: 0.05, value: 1.35 } },
    draw(v, g) {
      const r = lagging(v, early(1, 160)), a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.5, 1), label: "time [[$creeplaw]]_{B}([[$meanstress]]) [[$t]] [[$E]]_{B}/[[$meanstress]]" }, y: { from: 0, to: 1, ticks: Book.ticks(0, 0.5, 1), label: "strain since loading over [[$meanstress]]/[[$E]]_{B}" } });
      a.area([...r.map(p => [p.t, Math.max(0, p.gained - p.low)]), ...r.map(p => [p.t, Math.max(0, p.gained - p.high)]).reverse()], { colour: "red" }); a.line([[0, 0], [1, 1]], { dash: true, width: 2 }); a.line(r.map(p => [p.t, p.gained]), { colour: "blue", width: 3 }); a.line(r.map(p => [p.t, p.layer]), { colour: "red", width: 3 });
    },
    legend: () => [["dash", "ink", "creep strain of the section without a layer"], ["line", "blue", "strain gained by the section with the layer"], ["line", "red", "creep strain of the layer"], ["area", "red", "range that [[:lag]] leaves for the creep strain of the layer"]],
    values: v => { const e = last(lagging(v, early(1, 160))); return [[num(e.layer, 3), "creep strain of the layer at the end"], [num(e.gained, 3), "strain gained by the section"], [num(e.gained - e.layer, 3), "lag"], [`${down(e.low, 3)} to ${up(e.high, 3)}`, "limits of the lag at this time"]]; },
    caption: () => "Calculation: numerical solution of [[:rate]] for an assumed section with [[$areafraction]] = 0.2, larger than in practice, the modulus of the finished layer 1.3 times that of the bulk, and [[$n]] = 10. The three curves have the order of [[:plain]]. The distance of the two solid ones is an elastic strain and tends to a limit, while the creep strain grows on."
  });

  Book.figure("rates-in-dwell", {
    alt: "Left: creep rates of bulk and slice in a dwell, which cross. Right: a power of the creep rates, which is a straight line for both", height: w => w < 640 ? 760 : 400,
    controls: { tau: { label: "Stress of the slice over that of the bulk at the start", min: 0.7, max: 1.6, step: 0.05, value: 1.2 }, rho: { label: "Strength ratio [[$strengthratio]]", min: 1.05, max: 1.6, step: 0.05, value: 1.35 } },
    draw({ tau, rho }, g) {
      const n = 6, v = { tau, rho, mu: 1, n }, w = g.width, narrow = w < 640, meet = equalRates(v), line_ = straight(v), end = meet > 0.05 ? 2 * meet : 1, x = { from: 1e-3, to: 1e3, log: true, ticks: Book.decades(-3, 3), label: "time [[$creeplaw]]_{B}([[$sigma]]_{0,B}) [[$t]] [[$E]]_{B}/[[$sigma]]_{0,B}" }, xs = Book.range(0, 150).map(i => 10 ** (-3 + i / 25));
      const a = g.axes({ x, y: { from: 1e-5, to: 1e2, log: true, ticks: Book.decades(-5, 2).filter((_, i) => i % 2), label: "creep rate over the first rate of the bulk" }, box: narrow ? [58, 34, w - 14, 310] : [58, 34, w / 2 - 20, 340] }), rate = f => xs.map(t => [t, fit(f(t) ** (-n / (n - 1)), 1e-5, 1e2)]);
      if (meet > 1e-3 && meet < 1e3) a.up(meet, { colour: "violet" }); a.line(rate(line_.bulk), { colour: "blue", width: 3 }); a.line(rate(line_.slice), { colour: "red", width: 3 });
      const top = 1.15 * Math.max(line_.bulk(end), line_.slice(end)), b = g.axes({ x: { from: 0, to: end, ticks: [0, end / 2, end].map(t => [t, num(t, end < 10 ? 2 : 0)]), label: "the same time, not logarithmic" }, y: { from: 0, to: top, ticks: [0, top / 2].map(t => [t, num(t, top < 10 ? 1 : 0)]), label: "creep rate to the power −([[$n]] − 1)/[[$n]]" }, box: narrow ? [58, 404, w - 14, 690] : [w / 2 + 52, 34, w - 14, 340] });
      if (meet > 0.05) { b.up(meet, { colour: "violet" }); b.point(meet, line_.bulk(meet), { colour: "violet" }); } b.line([0, end].map(t => [t, line_.bulk(t)]), { colour: "blue", width: 3 }); b.line([0, end].map(t => [t, line_.slice(t)]), { colour: "red", width: 3 });
    },
    legend: () => [["line", "blue", "bulk"], ["line", "red", "slice"], ["dash", "violet", "[[$t]]_{r}, time of equal creep rates"]],
    values: v => { const w = { ...v, mu: 1, n: 6 }, meet = equalRates(w); return [[meet > 0 ? num(meet) : "none", "time of equal creep rates, in the unit of the axis"], meet > 0 ? [num(crept(meet, w).slice / crept(meet, w).bulk), "creep strain of the slice over that of the bulk at this time"] : ["at least as fast", "the slice creeps from the start"]]; },
    caption: () => "Calculation with the solution of [[:relax]] for the assumed values [[$n]] = 6 and [[$modulusratio]] = 1. In the second graph both lines are straight, and a lower line means a higher creep rate. The slice starts above the bulk if it is the slower one, rises less steeply by the factor [[$modulusratio]]/[[$strengthratio]], and so meets the line of the bulk once."
  });
  /** Creep rate over the first rate of the bulk, to the power -(n-1)/n, as a function of time: a straight line for each part. */
  const straight = ({ tau, rho, mu, n }) => ({ bulk: t => 1 + (n - 1) * t, slice: t => (rho / tau) ** (n - 1) + (n - 1) * mu / rho * t });

  Book.figure("layer-ratio", {
    alt: "Radial stress over equivalent stress within a layer at the surface of a tube, against the value for a uniform strength", height: 420,
    controls: { rho: { label: "Creep strength at the surface over that of the bulk", min: 0.5, max: 2.5, step: 0.05, value: 2 }, n: { label: "Stress exponent [[$n]]", min: 1, max: 12, step: 0.5, value: 10 } },
    draw({ rho, n }, g) {
      const v = { b: 1.25, depth: 0.5, rho, n, shape: "graded" }, on = tube(v), a = g.axes({ x: { from: 0, to: 1, ticks: [[0, "inner edge"], [1, "surface"]], label: "position in the layer" }, y: { from: -0.3, to: 0, ticks: [[0, "0"], [-0.1, "−0.1"], [-0.2, "−0.2"], [-0.3, "−0.3"]], label: "radial over equivalent stress" }, box: [54, 34, g.width - 34, 370] }), rs = grid(on.m, v.b, 120), at = r => (r - on.m) / (v.b - on.m);
      a.line(rs.map(r => [at(r), uniformRatio(r, v)]), { colour: "gold", width: 3 }); a.line(rs.map(r => [at(r), on.at(r).radial / on.at(r).mises]), { colour: "red", width: 3 }); a.point(1, 0, { colour: "ink" });
    },
    legend: () => [["line", "red", "graded layer"], ["line", "gold", "uniform strength from the radius to the surface, the right side of [[:within]]"], ["dot", "ink", "free surface"]],
    values: ({ rho, n }) => { const v = { b: 1.25, depth: 0.5, rho, n, shape: "graded" }, on = tube(v), s = on.at(on.m); return [[num(s.radial / s.mises, 3), "ratio at the inner edge of the layer"], [num(uniformRatio(on.m, v), 3), "the same for a uniform strength"], [rho >= 1 ? "fulfilled" : "not fulfilled", "condition that the strength does not fall towards the surface"]]; },
    caption: ({ rho }) => "Calculation with [[:steady]] and [[:radial]] for *b*/*a* = 1.25 and a layer that takes half of the wall, deeper than in practice. Its creep strength changes in a straight line from that of the bulk to that at the surface. The radial stress at a radius balances the stresses between it and the surface. If these are stronger, it is larger in size relative to the local equivalent stress." + (rho < 1 ? " Here the layer is weaker at the surface. The condition of the theorem is broken, and the red curve lies above the other." : "")
  });
  const uniformRatio = (r, { b, n }) => -n / root3 * (1 - (r / b) ** (2 / n));

  Book.figure("tube-growth", {
    alt: "Left: one half of the cross-section of a tube before creep and one half after it, with a ring of equal area. Right: creep strain through the wall over the hoop strain of the surface", height: w => w < 640 ? 690 : 350,
    controls: { b: { label: "Outer over inner radius *b*/*a*", min: 1.1, max: 2, step: 0.05, value: 1.5 }, x: { label: "Depth *x* over the wall thickness", min: 0, max: 1, step: 0.05, value: 0.3 } },
    draw({ b, x }, g) {
      const w = g.width, narrow = w < 640, cx = narrow ? w / 2 : 165, cy = 165, scale = 125 / b, grown = r => Math.sqrt(r * r + 0.2 * b * b), r = b - x * (b - 1);
      const half = (v, side) => `M${cx} ${cy - scale * v}A${scale * v} ${scale * v} 0 0 ${side} ${cx} ${cy + scale * v}`, back = (v, side) => `L${cx} ${cy + scale * v}A${scale * v} ${scale * v} 0 0 ${1 - side} ${cx} ${cy - scale * v}Z`;
      for (const [side, f] of [[0, v => v], [1, grown]]) {
        g.raw(`<path d="${half(f(b), side)}${back(f(r), side)}" fill="var(--gold)" fill-opacity="0.3"/>`);
        for (const [v, c] of [[1, "ink"], [b, "ink"], [r, "red"]]) g.raw(`<path d="${half(f(v), side)}" fill="none" stroke="var(--${c})" stroke-width="2.5"/>`);
      }
      g.raw(`<path d="M${cx} ${cy - 145}V${cy + 145}" stroke="var(--soft)" stroke-dasharray="5 4"/>`); g.text(cx - 8, cy + 5, "before", { at: "end" }); g.text(cx + 8, cy + 5, "after");
      const a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.5, 1), label: "depth *x* over the wall thickness" }, y: { from: 0, to: 5, ticks: Book.ticks(0, 1, 2, 3, 4, 5), label: "creep strain over [[$varepsilon]]_{θ}(*b*)" }, box: narrow ? [54, 390, w - 14, 630] : [380, 34, w - 14, 290] }), f = v => 2 / root3 * (b / (b - v * (b - 1))) ** 2;
      a.curve(f, { colour: "red", width: 3 }); a.up(x, { colour: "soft" }); a.point(x, f(x), { colour: "red" });
    },
    legend: () => [["line", "ink", "bore and outer surface, before creep and after it"], ["line", "red", "circle at the depth *x*, and equivalent creep strain in the graph"], ["area", "gold", "ring between this circle and the surface, with one area in both halves"], ["dot", "red", "chosen depth"]],
    values: ({ b, x }) => { const q = (b - x * (b - 1)) / b; return [[num(2 / root3 / q ** 2), "equivalent creep strain at the depth *x* over the hoop strain of the surface"], [num(root3 / 2 * q ** 2, 3), "factor of *F* times the ductility in [[:hoop]]"]]; },
    caption: () => "The drawing is a sketch, with a growth that is far larger than in practice. The graph is a calculation with [[:record]]. Creep keeps the area of every ring, because it keeps the volume and the tube does not become longer. An inner circle therefore grows by the larger part of its radius. The creep strength of the layer plays no role."
  });

  if (typeof module !== "undefined") module.exports = { bars, pair, run, three, early, profile, meanOf, slices, ahead, sequence, front, areas, steel, dwell, crept, equalRates, verdict, held, after, settled, starts, limits, region, tube, factors, history, surfaceDamage, reach, parts, order, drift, lagging, straight, uniformRatio };
}
