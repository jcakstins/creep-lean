// Graphs of [[foundations]]
{
  const { GAS, KELVIN } = Book.data("constants");
  const places = Book.range(0, 80).map(i => [(i * 0.754878 + 0.5) % 1, (i * 0.56984 + 0.5) % 1]);
  Book.figure("dislocation-box", {
    alt: "Crystal with moving dislocations whose number and velocity increase with stress", height: 300,
    controls: { q: { label: "Stress relative to the reference stress, [[$sigma]]/[[$sigma]]_{0}", min: 1, max: 3, step: 0.1, value: 1.5 } },
    draw({ q }, g) {
      const w = g.width, h = g.height;
      g.raw(`<rect x="26" y="34" width="${w - 52}" height="${h - 68}" fill="var(--wash)" stroke="var(--ink)"/>`);
      g.arrow(w / 2 - 20 * q, 18, w / 2 + 20 * q, 18, { colour: "red", width: 2.5 }); g.arrow(w / 2 + 20 * q, h - 14, w / 2 - 20 * q, h - 14, { colour: "red", width: 2.5 });
      g.text(w / 2 + 20 * q + 10, 23, `[[$sigma]] = ${Book.num(q, 1)} [[$sigma]]_{0}`);
      places.slice(0, Math.round(7 * q * q)).forEach(([x, y], i) => {
        const px = 62 + x * (w - 124), py = 62 + y * (h - 120), d = i % 2 ? -1 : 1;
        g.raw(`<path d="M${px - 7} ${py + 5}h14M${px} ${py + 5}v-13" transform="${d < 0 ? `rotate(180 ${px} ${py})` : ""}" stroke="var(--blue)" stroke-width="2.5"/>`);
        g.arrow(px + d * 10, py, px + d * (10 + 12 * q), py, { colour: "soft", width: 1.5, head: 5 });
      });
    },
    legend: () => [["tee", "blue", "dislocation, seen along its line. Number in proportion to the density [[$density]]"], ["arrow", "soft", "velocity [[$glide]]"], ["arrow", "red", "applied stress [[$sigma]]"]],
    values: ({ q }) => [[Book.num(q ** 2, 1), "density [[$density]]/[[$density]]_{0} = ([[$sigma]]/[[$sigma]]_{0})^{2}"], [Book.num(q, 1), "velocity [[$glide]]/[[$glide]]_{0} = [[$sigma]]/[[$sigma]]_{0}"], [Book.num(q ** 3, 1), "creep rate [[$rate]] / [[$rate]]_{0} = ([[$sigma]]/[[$sigma]]_{0})^{3}"]],
    caption: () => "Schematic. The index 0 denotes the values at the reference stress [[$sigma]]_{0}."
  });
  Book.figure("norton-slopes", {
    alt: "Creep rate against stress with logarithmic axes for the exponents 3, 5 and a selected one", height: 360,
    controls: { n: { label: "Stress exponent [[$n]]", min: 3, max: 20, step: 1, value: 10 } },
    draw({ n }, g) {
      const a = g.axes({ x: { from: 0.5, to: 2, log: true, ticks: Book.ticks(0.5, 0.7, 1, 1.4, 2), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 1e-4, to: 1e4, log: true, ticks: Book.decades(-4, 4, 2), label: "creep rate [[$rate]] / [[$rate]]([[$sigma]]_{0})" } });
      a.curve(x => x ** 3, { colour: "ink", dash: true }); a.curve(x => x ** 5, { colour: "gold" }); a.curve(x => x ** n, { colour: "blue", width: 3 }); a.point(1, 1, { colour: "ink" });
    },
    legend: ({ n }) => [["line", "blue", `selected exponent, [[$n]] = ${n}`], ["line", "gold", "[[$n]] = 5, upper value that models of glide and climb typically predict"], ["dash", "ink", "[[$n]] = 3, model on this page"], ["dot", "ink", "reference stress [[$sigma]]_{0}"]],
    values: ({ n }) => [[n < 14 ? Book.num(1.1 ** n, 1) : Book.num(1.1 ** n, 0), "factor on the creep rate for a stress that is higher by 10 %"]],
    caption: () => "Norton law [[$rate]] = [[$norton]] [[$sigma]]^{[[$n]]} with logarithmic axes. The exponent [[$n]] is the slope."
  });

  // 1 Foundations: the chapters as a diagram, and a pipe under internal pressure
  Book.figure("chapter-map", {
    alt: "Diagram of the chapters: crack tip fields lead to the chapters on cracks, creep law and dislocation creep lead to the chapters on the creep of steel", height: w => w < 600 ? 560 : 540,
    draw(v, g) {
      const w = g.width, small = w < 600, m = small ? 16 : 34, gap = small ? 22 : 60, bw = (w - 2 * m - gap) / 2, bh = small ? 66 : 62, step = small ? 106 : 102, top = 26;
      const X = [m, m + bw + gap], Y = k => top + k * step;
      const box = (c, k, slug, title, note, colour) => {
        g.raw(`<a href="${slug}.html"><rect x="${X[c]}" y="${Y(k)}" width="${bw}" height="${bh}" rx="3" fill="var(--wash)" stroke="var(--${colour})" stroke-width="2"/>`);
        const rows = small ? title : [title.join(" "), note];
        rows.forEach((t, i) => g.text(X[c] + (small ? 9 : 14), Y(k) + (small ? 25 : 26) + i * 21 + (small && rows.length === 1 ? 10 : 0), t, { bold: small || i === 0, halo: false, soft: !small && i > 0 }));
        g.raw("</a>");
      };
      const down = (c, k, s) => { const x = X[c] + bw / 2; g.arrow(x, Y(k) + bh + 3, x, Y(k + 1) - 3, { colour: "soft" }); g.text(x + 9, Y(k) + bh + (step - bh) / 2 + 5, s); };
      g.text(X[0], 15, "Cracks", { soft: true }); g.text(X[1], 15, "Creep law", { soft: true });
      box(0, 0, "crack-tip-fields", ["[[#crack-tip-fields]] Fields at a", "crack tip"], "elastic field, creep zone, [[$Cstar]]", "ink"); box(1, 0, "creep-curve", ["[[#creep-curve]], [[#dislocation-creep]] Creep law,", "dislocation creep"], "measured [[$n]] and [[$Q]], model with [[$n]] = 3", "ink");
      box(0, 1, "crack-life", ["[[#crack-life]] Guaranteed life", "with cracks"], "lower bound of the time for crack growth", "blue"); box(0, 2, "crack-tip-energy", ["[[#crack-tip-energy]] Energy at a", "growing crack tip"], "energy that arrives at the tip for [[$n]] ≥ 3", "blue");
      box(0, 3, "crack-tip-exponent", ["[[#crack-tip-exponent]] Exponent in the", "fracture zone"], "which [[$n]] applies at a crack tip", "blue"); box(1, 1, "heats", ["[[#heats]] Heats and", "composition"], "strength and exponent of single heats", "blue");
      box(1, 2, "stress-exponent", ["[[#stress-exponent]] Origin of the", "high exponent"], "why [[$n]] is larger than 3", "blue"); box(1, 3, "strength-evolution", ["[[#strength-evolution]] Change of", "strength"], "microstructure that depends on stress", "blue");
      box(1, 4, "rupture-time-scale", ["[[#rupture-time-scale]] Creep rate and", "rupture"], "temperature dependence of both", "blue"); box(0, 4, "open-questions", ["[[#open-questions]] Open questions", "[[#sources]] Sources"], "for all chapters", "ink");
      down(0, 0, "[[$Cstar]]"); down(0, 2, "field for [[$n]] > 3"); down(1, 0, "[[$n]], [[$tr]]"); down(1, 2, small ? "strength [[$strength]]" : "strength [[$strength]] not constant"); down(1, 3, "[[$Q]], [[$tr]]");
      const side = (c, s, at) => { const x = c ? X[1] + bw : X[0], d = c ? 1 : -1, e = x + d * (m - 5); g.raw(`<path d="M${x} ${Y(0) + bh / 2}H${e}V${Y(2) + bh / 2}H${x + d * 3}" fill="none" stroke="var(--soft)" stroke-width="2"/>`); g.arrow(e, Y(2) + bh / 2, x + d * 3, Y(2) + bh / 2, { colour: "soft", head: 7 }); g.text(e - d * 7, Y(1) + bh + (step - bh) / 2 + 5, s, { at }); };
      side(0, "[[$K]], [[$sigma]]([[$r]])", "start"); side(1, "[[$n]] = 3", "end"); g.arrow(X[1] - 3, Y(3) + bh / 2, X[0] + bw + 3, Y(3) + bh / 2, { colour: "soft" });
    },
    legend: () => [["area", "ink", "foundations and lists"], ["area", "blue", "chapters with results"], ["arrow", "soft", "quantity or result that is used in the next chapter"]],
    caption: () => "Diagram of the chapters. Each box opens the chapter. [[$Cstar]]: crack tip parameter of steady creep. [[$K]]: stress intensity factor. [[$sigma]]([[$r]]): stress at the distance [[$r]] from the crack tip. [[$n]]: stress exponent. [[$Q]]: apparent activation energy. [[$tr]]: time to rupture."
  });
  Book.figure("steam-pipe", {
    alt: "Upper half of a pipe under internal pressure with the hoop stress in the wall", height: 330,
    controls: { p: { label: "Internal pressure *p* in MPa", min: 5, max: 30, step: 1, value: 17 }, w: { label: "Wall thickness [[$wall]] in mm", min: 20, max: 60, step: 1, value: 40 } },
    draw({ p, w }, g) {
      const k = Math.min((g.width - 40) / 440, 0.95), cx = g.width / 2, cy = 232, ri = 150 * k, ro = (150 + w) * k, s = p * 300 / (2 * w), len = 14 + Math.min(s, 220) * 0.32;
      g.raw(`<path d="M${cx - ro} ${cy}A${ro} ${ro} 0 0 1 ${cx + ro} ${cy}H${cx + ri}A${ri} ${ri} 0 0 0 ${cx - ri} ${cy}Z" fill="var(--wash)" stroke="var(--ink)" stroke-width="1.5"/>`);
      for (const q of [20, 50, 80, 110, 140, 160]) if (q < 180) { const a = q * Math.PI / 180, c = Math.cos(a), n = -Math.sin(a), l = 10 + p; g.arrow(cx + c * (ri - l - 3), cy + n * (ri - l - 3), cx + c * (ri - 3), cy + n * (ri - 3), { colour: "blue", width: 1.8, head: 6 }); }
      for (const d of [-1, 1]) for (const f of [0.25, 0.75]) g.arrow(cx + d * (ri + f * (ro - ri)), cy + 2, cx + d * (ri + f * (ro - ri)), cy + 2 + len, { colour: "red", width: 2.5 });
      g.text(cx, cy - ri * 0.42, "*p*", { at: "middle" });
      g.arrow(cx - 20, cy - 12, cx - ri + 2, cy - 12, { colour: "soft", width: 1.2, head: 6 }); g.arrow(cx + 20, cy - 12, cx + ri - 2, cy - 12, { colour: "soft", width: 1.2, head: 6 }); g.text(cx, cy - 7, "*d*_{i}", { at: "middle" });
      g.text(cx - ri + 8, cy + 42, "[[$sigma]]_{h}"); g.text(cx + ri - 8, cy + 42, "[[$sigma]]_{h}", { at: "end" });
      const a = 128 * Math.PI / 180, c = Math.cos(a), n = -Math.sin(a); g.raw(`<path d="M${cx + c * ri} ${cy + n * ri}L${cx + c * (ri + 0.35 * (ro - ri))} ${cy + n * (ri + 0.35 * (ro - ri))}" stroke="var(--red)" stroke-width="4"/>`); g.text(cx + c * ri + 12, cy + n * ri + 26, "crack");
      g.text(cx + Math.cos(0.9) * ro + 4, cy - Math.sin(0.9) * ro - 6, `[[$wall]] = ${w} mm`);
    },
    legend: () => [["arrow", "blue", "internal pressure *p*"], ["arrow", "red", "mean hoop stress [[$sigma]]_{h} in the wall"], ["line", "red", "axial crack at the inner surface"]],
    values: ({ p, w }) => { const s = p * 300 / (2 * w); return [[`${Book.num(s, 1)} MPa`, "mean hoop stress [[$sigma]]_{h} = *p* *d*_{i}/(2[[$wall]])"], [Book.num((s / 63.75) ** 10, (s / 63.75) ** 10 < 10 ? 2 : 0), "creep rate relative to *p* = 17 MPa and [[$wall]] = 40 mm, if [[$rate]] = [[$norton]] [[$sigma]]^{10}"]]; },
    caption: () => "Upper half of a pipe, cut at the diameter. Calculation for an inner diameter *d*_{i} of 300 mm. The dimensions at the start are those of an assumed example in the draft on crack life (example.py)."
  });

  // 1.1 Creep curve, Norton law, temperature, life
  const unit = q => 0.01 * (1 - Math.exp(-q / 0.06)) + 0.03 * q + 0.06 * (Math.exp(6 * (q - 1)) - Math.exp(-6)), slope = q => 0.01 / 0.06 * Math.exp(-q / 0.06) + 0.03 + 0.36 * Math.exp(6 * (q - 1));
  const low = (Math.log(0.01 / 0.0036 / 2.16) + 6) / (1 / 0.06 + 6), least = slope(low), edge = (from, to) => { let [a, b] = [from, to]; for (let i = 0; i < 50; i++) { const c = (a + b) / 2; (slope(c) > 1.1 * least) === (slope(a) > 1.1 * least) ? a = c : b = c; } return (a + b) / 2; }, one = edge(0, low), two = edge(1, low);
  Book.figure("creep-curve", {
    alt: "Creep strain and creep rate against time with the three stages of creep", height: 560,
    controls: { s: { label: "Stress relative to the reference stress, [[$sigma]]/[[$sigma]]_{0}", min: 0.95, max: 1.2, step: 0.01, value: 1 }, n: { label: "Stress exponent [[$n]]", min: 3, max: 12, step: 1, value: 8 } },
    draw({ s, n }, g) {
      const L = s ** -n, w = g.width, x = { from: 0, to: 2, ticks: Book.ticks(0, 0.5, 1, 1.5, 2), label: "time [[$t]] / [[$t]]_{r,0}" };
      const a = g.axes({ x, y: { from: 0, to: 12, ticks: Book.ticks(0, 4, 8, 12), label: "creep strain [[$strain]] in %" }, box: [54, 34, w - 14, 262] });
      const b = g.axes({ x, y: { from: 0.3, to: 300, log: true, ticks: Book.decades(0, 2), label: "creep rate [[$rate]] / [[$rate]]_{min,0}" }, box: [54, 350, w - 14, 510] });
      for (const [u, v, colour] of [[0, one, "gold"], [one, two, "blue"], [two, 1, "red"]]) { const p = Book.range(0, 40).map(i => u + (v - u) * i / 40); a.area([[u * L, 0], ...p.map(q => [q * L, 100 * unit(q)]), [v * L, 0]], { colour, fade: 0.3 }); b.area([[u * L, 0.3], ...p.map(q => [q * L, slope(q) / least / L]), [v * L, 0.3]], { colour, fade: 0.3 }); }
      if (s !== 1) { a.curve(t => 100 * unit(t), { to: 1, dash: true, colour: "soft", width: 2 }); b.curve(t => slope(t) / least, { to: 1, dash: true, colour: "soft", width: 2 }); }
      a.line([[0, 100 * (unit(low) - low * least)], [L, 100 * (unit(low) + (1 - low) * least)]], { colour: "ink", width: 1.5 });
      a.curve(t => 100 * unit(t / L), { to: L, colour: "blue", width: 3 }); b.curve(t => slope(t / L) / least / L, { to: L, colour: "blue", width: 3 });
      a.point(low * L, 100 * unit(low), { colour: "ink" }); b.point(low * L, 1 / L, { colour: "ink" }); a.point(L, 100 * unit(1), { colour: "red", size: 7 }); b.point(L, slope(1) / least / L, { colour: "red", size: 7 });
      a.label(L, 100 * unit(1), "rupture, [[$tr]]", L > 1.6 ? { dx: -12, dy: -4, at: "end" } : { dx: 12, dy: 5 });
    },
    legend: ({ s }) => [["line", "blue", "creep at the stress [[$sigma]]"], ...(s === 1 ? [] : [["dash", "soft", "creep at the reference stress [[$sigma]]_{0}"]]), ["area", "gold", "primary creep: the rate decreases"], ["area", "blue", "secondary creep: the rate is within 10 % of its minimum"], ["area", "red", "tertiary creep: the rate increases"], ["line", "ink", "slope of the curve at the minimum creep rate"], ["dot", "ink", "minimum creep rate [[$minrate]]"], ["dot", "red", "rupture at the time [[$tr]]"]],
    values: ({ s, n }) => [[Book.num(s ** n, 2), "minimum creep rate [[$minrate]] / [[$rate]]_{min,0} = ([[$sigma]]/[[$sigma]]_{0})^{[[$n]]}"], [Book.num(s ** -n, 2), "time to rupture [[$tr]] / [[$t]]_{r,0} = ([[$sigma]]/[[$sigma]]_{0})^{−[[$n]]}"]],
    caption: () => "Schematic. The index 0 denotes the values at the reference stress [[$sigma]]_{0}. The curves at two stresses have the same strain at rupture and differ only in the scale of time, which is the Monkman-Grant relation with the exponent [[$mgexponent]] = 1."
  });
  Book.figure("measured-creep-curve", {
    alt: "Measured creep strain against time of a 2.25Cr-1Mo steel", height: 340, choices: { part: { label: "Range of time", options: [["all", "Whole test"], ["start", "First 1,200 h"]], value: "all" } },
    draw({ part }, g) {
      const d = Book.data("foundations").curve, all = part === "all", a = g.axes({ box: [54, 34, g.width - 28, g.height - 50], x: { from: 0, to: all ? 3000 : 1200, ticks: all ? [[0, "0"], [1000, "1,000"], [2000, "2,000"], [3000, "3,000"]] : [...Book.ticks(0, 200, 400, 600, 800), [1000, "1,000"], [1200, "1,200"]], label: "time [[$t]] in h" }, y: { from: 0, to: all ? 45 : 9, ticks: all ? Book.ticks(0, 10, 20, 30, 40) : Book.ticks(0, 2, 4, 6, 8), label: "creep strain [[$strain]] in %" } });
      const k = d.rate_percent_per_h, f = t => 2 + k * (t - d.t2_h); a.curve(f, { from: 0, to: all ? 2655 : 1200, colour: "ink", width: 1.5 }); a.up(d.tertiary_h, { colour: "red" });
      a.label(d.tertiary_h, all ? 24 : 1, "start of tertiary creep", all ? { dx: 8 } : { dx: -8, at: "end" });
      for (const [t, e] of [[d.t1_h, 1], [d.t2_h, 2], [d.t5_h, 5]]) a.point(t, e, { colour: "blue" });
      if (all) a.point(d.rupture_h, d.rupture_strain_percent, { colour: "red", size: 7 }), a.label(d.rupture_h, d.rupture_strain_percent, "rupture", { dx: -12, dy: 5, at: "end" });
    },
    legend: ({ part }) => [["dot", "blue", "measured times to 1, 2 and 5 % creep strain"], ...(part === "all" ? [["dot", "red", "rupture after 2,655 h with 38.9 % strain"]] : []), ["line", "ink", "line through the point at 2 % with the reported minimum creep rate [[$minrate]] = 0.0067 % per hour"], ["dash", "red", "reported start of tertiary creep, 1,050 h"]],
    caption: () => "Measurement on annealed 2.25Cr-1Mo steel, heat X6216, in helium at 538 °C and 138 MPa ([[@mccoy-1993]], Table 4). The source gives single times and not the whole curve."
  });
  const colours = { 482: "soft", 538: "gold", 593: "blue", 649: "red", 704: "violet", 760: "ink" }, heat = "Measurements on Type 304 steel, heat 796 ([[@sikka-1977]], Table A.5).";
  Book.figure("norton-data", {
    alt: "Measured minimum creep rate against stress of Type 304 steel at five temperatures with logarithmic axes", height: 430,
    choices: { t: { label: "Temperature", options: [["all", "All"], ["538", "538 °C"], ["593", "593 °C"], ["649", "649 °C"], ["704", "704 °C"], ["760", "760 °C"]], value: "all" } },
    draw({ t }, g) {
      const d = Book.data("foundations"), a = g.axes({ x: { from: 45, to: 400, log: true, ticks: Book.ticks(50, 100, 200, 400), label: "stress [[$sigma]] in MPa" }, y: { from: 1e-7, to: 1, log: true, ticks: Book.decades(-7, 0), label: "minimum creep rate [[$minrate]] in 1/h" } });
      const show = c => t === "all" || t === String(c), grey = "var(--line)";
      for (const pass of [false, true]) for (const [c, s, e] of d.tests) if (d.norton[c] && show(c) === pass) a.point(s, e, { colour: pass ? colours[c] : grey, size: 5 });
      for (const [c, f] of Object.entries(d.norton)) if (show(c)) a.curve(s => Math.exp(f.intercept) * s ** f.slope, { from: f.from, to: f.to, colour: colours[c] });
    },
    legend: ({ t }) => Object.entries(Book.data("foundations").norton).filter(([c]) => t === "all" || t === c).map(([c, f]) => ["dot", colours[c], `${c} °C, ${f.tests} tests`]).concat([["line", t === "all" ? "ink" : colours[t], "fitted Norton law [[$minrate]] = [[$norton]] [[$sigma]]^{[[$n]]}"]]),
    values: ({ t }) => Object.entries(Book.data("foundations").norton).filter(([c]) => t === "all" || t === c).map(([c, f]) => [`${Book.num(f.slope, 1)} ± ${Book.num(f.error, 1)}`, `exponent [[$n]] at ${c} °C, ${f.from} to ${f.to} MPa`]),
    caption: () => `${heat} Each line is a least-squares fit of ln [[$minrate]] against ln [[$sigma]] and ends at the lowest and the highest stress of the tests. ± is one standard error. Three tests at 482 °C are not shown.`
  });
  Book.figure("arrhenius", {
    alt: "Measured minimum creep rate at 172 MPa against the reciprocal temperature", height: 400,
    controls: { q: { label: "Apparent activation energy [[$Q]] of the line in kJ/mol", min: 200, max: 700, step: 10, value: 480 } },
    draw({ q }, g) {
      const d = Book.data("foundations"), p = d.tests.filter(t => t[1] === d.stress).map(t => [1000 / (t[0] + KELVIN), t[2], t[0]]), a = g.axes({ x: { from: 1, to: 1.26, ticks: [[1, "1.00"], [1.05, "1.05"], [1.1, "1.10"], [1.15, "1.15"], [1.2, "1.20"], [1.25, "1.25"]], label: "reciprocal temperature 1000/[[$T]] in 1/K" }, y: { from: 1e-7, to: 1, log: true, ticks: Book.decades(-7, 0), label: "minimum creep rate [[$minrate]] in 1/h" } });
      const mx = p.reduce((s, t) => s + t[0], 0) / p.length, my = p.reduce((s, t) => s + Math.log(t[1]), 0) / p.length;
      a.curve(x => Math.exp(my - q / 1000 / GAS * (x - mx)), { colour: "red" }); for (const [x, e, c] of p) a.point(x, e, { colour: colours[c] });
      for (const [c, [e]] of Object.entries(d.means)) a.label(1000 / (+c + KELVIN), e, `${c} °C`, { dx: 12, dy: -10 });
    },
    legend: () => [["dot", "gold", "538 °C, 1 test"], ["dot", "blue", "593 °C, 15 tests"], ["dot", "red", "649 °C, 5 tests"], ["dot", "violet", "704 °C, 1 test"], ["line", "red", "line with the slope −[[$Q]]/[[$R]] through the mean of the points"]],
    values: ({ q }) => { const d = Book.data("foundations"), p = d.tests.filter(t => t[1] === d.stress).map(t => [1000 / (t[0] + KELVIN), Math.log(t[2])]), mx = p.reduce((s, t) => s + t[0], 0) / p.length, my = p.reduce((s, t) => s + t[1], 0) / p.length, r = Math.sqrt(p.reduce((s, t) => s + (t[1] - my + q / 8.314462618 * (t[0] - mx)) ** 2, 0) / p.length); return [[`factor ${Book.num(Math.exp(r), 2)}`, "typical distance of the points from the line"], [`${Book.num(d.arrhenius.Q, 0)} ± ${Book.num(d.arrhenius.Q_error, 0)}`, "[[$Q]] in kJ/mol with the smallest distance (least squares, ± one standard error)"]]; },
    caption: () => `${heat} All 22 tests at the stress [[$sigma]] = 172 MPa that report a creep rate. [[$T]]: absolute temperature. [[$R]]: gas constant.`
  });
  Book.figure("monkman-grant", {
    alt: "Measured time to rupture against the minimum creep rate of Type 304 steel", height: 410,
    draw(v, g) {
      const d = Book.data("foundations"), p = d.tests.filter(t => t[3]), f = d.monkman, a = g.axes({ x: { from: 1e-7, to: 1, log: true, ticks: Book.decades(-7, 0), label: "minimum creep rate [[$minrate]] in 1/h" }, y: { from: 0.5, to: 1e5, log: true, ticks: Book.decades(0, 5), label: "time to rupture [[$tr]] in h" } });
      const mx = p.reduce((s, t) => s + Math.log(t[2]), 0) / p.length, my = f.intercept + f.slope * mx;
      for (const [c, , e, t] of p) a.point(e, t, { colour: colours[c], size: 5 });
      a.curve(e => Math.exp(my - Math.log(e) + mx), { dash: true, colour: "soft", width: 2 }); a.curve(e => Math.exp(f.intercept) * e ** f.slope, { from: 2e-7, to: 0.4, colour: "ink" });
    },
    legend: () => [...Object.entries(colours).map(([c, k]) => ["dot", k, `${c} °C`]), ["line", "ink", "fit [[$tr]] = [[$mgconstant]] ([[$minrate]])^{−[[$mgexponent]]} with [[$mgexponent]] = 0.73 ± 0.02"], ["dash", "soft", "[[$mgexponent]] = 1: constant product [[$minrate]] [[$tr]]"]],
    caption: () => `${heat} All 104 tests with a creep rate and a time to rupture, at 482 to 760 °C. [[$mgconstant]] and [[$mgexponent]]: constants of the relation, fitted to all temperatures together.`
  });
  Book.figure("local-exponent", {
    alt: "Local stress exponent of the hyperbolic-sine law against the product of alpha and stress", height: 360,
    controls: { k: { label: "Power *k* of the hyperbolic-sine law", min: 2, max: 8, step: 1, value: 5 } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 0, to: 4, ticks: Book.ticks(0, 1, 2, 3, 4), label: "product *α*[[$sigma]]" }, y: { from: 0, to: 32, ticks: Book.ticks(0, 10, 20, 30), label: "local stress exponent [[$n]]" } });
      a.area([[0.8, 0], [0.8, 32], [1.2, 32], [1.2, 0]], { colour: "gold" }); a.across(k, { colour: "ink" }); a.curve(x => k * x, { colour: "gold", dash: true, width: 2 }); a.curve(x => x < 1e-9 ? k : k * x / Math.tanh(x), { colour: "blue", width: 3 });
    },
    legend: ({ k }) => [["line", "blue", "hyperbolic-sine law, [[$n]] = *k* *α*[[$sigma]] coth(*α*[[$sigma]])"], ["dash", "ink", `power law, [[$n]] = *k* = ${k}`], ["dash", "gold", "exponential law, [[$n]] = *β*[[$sigma]] with *β* = *kα*"], ["area", "gold", "transition, *α*[[$sigma]] = 0.8 to 1.2"]],
    values: ({ k }) => [[Book.num(k * 0.8 / Math.tanh(0.8), 1), "[[$n]] at *α*[[$sigma]] = 0.8"], [Book.num(k * 1.2 / Math.tanh(1.2), 1), "[[$n]] at *α*[[$sigma]] = 1.2"]],
    caption: () => "Calculation. [[$sigma]]: stress. *α*, *k*: constants of the hyperbolic-sine law. *β*: constant of the exponential law."
  });
  Book.figure("life-error", {
    alt: "Error of the predicted life against the error of the stress", height: 370,
    controls: { q: { label: "Exponent *N* of the life", min: 2, max: 20, step: 0.1, value: 8.2 }, e: { label: "Error of the stress, *δ* in %", min: -20, max: 20, step: 1, value: 5 } },
    draw({ q, e }, g) {
      const a = g.axes({ x: { from: -20, to: 20, ticks: Book.ticks(-20, -10, 0, 10, 20), label: "error of the stress *δ* in %" }, y: { from: 0.02, to: 100, log: true, ticks: [[0.1, "0.1"], [1, "1"], [10, "10"], [100, "100"]], label: "life [[$tr]]([[$sigma]](1 + *δ*)) / [[$tr]]([[$sigma]])" } });
      const f = k => x => (1 + x / 100) ** -k; a.across(1, { colour: "soft" }); a.curve(f(3), { dash: true, colour: "ink", width: 2 }); a.curve(f(q), { colour: "blue", width: 3 }); a.point(e, f(q)(e), { colour: "red", size: 7 });
    },
    legend: ({ q }) => [["line", "blue", `selected exponent of the life, *N* = ${Book.num(q, 1)}`], ["dash", "ink", "*N* = 3"], ["dot", "red", "selected error of the stress"]],
    values: ({ q, e }) => { const r = (1 + e / 100) ** -q; return [[Book.num(r, 2), `life relative to the life without error, for *δ* = ${String(e).replace("-", "−")} %`]]; },
    caption: () => "Calculation with [[$tr]] proportional to [[$sigma]]^{−N}. *N* is the product of the stress exponent [[$n]] and the Monkman-Grant exponent [[$mgexponent]]. The value at the start, 8.2, is the product for Type 304 steel, heat 796, at 593 °C."
  });

  // 1.3 Crack tip
  const wedge = (g, x, y, left, open, colour = "ink") => g.raw(`<path d="M${left} ${y - open}L${x} ${y}L${left} ${y + open}" fill="var(--bg)" stroke="var(--${colour})" stroke-width="2"/>`);
  Book.figure("crack-tip-coordinates", {
    alt: "Crack tip with the coordinates r, theta, x and y, a stressed element, the creep zone and a path around the tip", height: 380,
    controls: { q: { label: "Angle [[$azimuth]] in degrees", min: 0, max: 175, step: 5, value: 50 } },
    draw({ q }, g) {
      const w = g.width, x0 = w * (w < 600 ? 0.44 : 0.42), y0 = 200, r = w < 600 ? 104 : 128, a = q * Math.PI / 180, px = x0 + r * Math.cos(a), py = y0 - r * Math.sin(a), h = a / 2, f = Math.cos(h) * (1 + Math.sin(h) * Math.sin(3 * h));
      g.raw(`<circle cx="${x0}" cy="${y0}" r="${r}" fill="none" stroke="var(--violet)" stroke-width="2" stroke-dasharray="6 4"/><circle cx="${x0}" cy="${y0}" r="${r * 0.5}" fill="var(--blue)" fill-opacity=".14" stroke="var(--blue)"/>`);
      wedge(g, x0, y0, 8, 9); g.arrow(x0, y0, w - 14, y0, { width: 1.3 }); g.arrow(x0, y0, x0, 22, { width: 1.3 }); g.text(w - 16, y0 + 20, "[[$ahead]]", { at: "end" }); g.text(x0 + 9, 28, "[[$across]]"); g.text(12, y0 + 30, "crack");
      g.arrow(x0, y0, px, py, { colour: "red", width: 2 }); const k = 30; if (q > 4) g.raw(`<path d="M${x0 + k} ${y0}A${k} ${k} 0 0 0 ${x0 + k * Math.cos(a)} ${y0 - k * Math.sin(a)}" fill="none" stroke="var(--red)" stroke-width="2"/>`);
      g.text(x0 + 42 * Math.cos(h), y0 - 42 * Math.sin(h) + (q < 20 ? 24 : 5), "[[$azimuth]]", { at: "middle" }); g.text(x0 + r * 0.72 * Math.cos(a) - 12 * Math.sin(a), y0 - r * 0.72 * Math.sin(a) - 12 * Math.cos(a), "[[$r]]", { at: "middle" });
      g.raw(`<rect x="${px - 9}" y="${py - 9}" width="18" height="18" fill="var(--bg)" stroke="var(--ink)" stroke-width="1.5"/>`); const l = 30 * f; if (l > 3) { g.arrow(px, py - 9, px, py - 11 - l, { colour: "ink", width: 2, head: 6 }); g.arrow(px, py + 9, px, py + 11 + l, { colour: "ink", width: 2, head: 6 }); } g.text(px + 13, py - 14 - l / 2, "[[$sigma]]_{yy}");
      g.text(x0 - r * 0.72, y0 + r + 24, "path *Γ*"); g.text(x0, y0 + r * 0.33 + 6, "creep zone", { at: "middle" });
    },
    legend: () => [["arrow", "red", "distance [[$r]] from the tip and angle [[$azimuth]]"], ["dash", "violet", "path *Γ* around the tip, here a circle"], ["area", "blue", "creep zone: the creep strain is larger than the elastic strain"], ["arrow", "ink", "stress [[$sigma]]_{yy} across the crack plane, from the elastic field"]],
    values: ({ q }) => { const h = q * Math.PI / 360, c = Math.cos(h), s = Math.sin(h), t = Math.sin(3 * h); return [[Book.num(c * (1 + s * t), 2), "[[$sigma]]_{yy} √(2π[[$r]]) / [[$K]]"], [Book.num(c * (1 - s * t), 2), "[[$sigma]]_{xx} √(2π[[$r]]) / [[$K]]"], [Book.num(c * s * Math.cos(3 * h), 2), "[[$sigma]]_{xy} √(2π[[$r]]) / [[$K]]"]]; },
    caption: () => "Schematic of the crack tip. The values are those of the elastic field of equation [[:e1]] at the angle [[$azimuth]]. [[$K]]: stress intensity factor. [[$sigma]]_{xx}, [[$sigma]]_{yy}, [[$sigma]]_{xy}: stress components."
  });
  Book.figure("creep-power-area", {
    alt: "Load against creep displacement rate for two crack lengths, with the area between the curves", height: 360,
    controls: { n: { label: "Stress exponent [[$n]]", min: 1, max: 10, step: 1, value: 5 } },
    draw({ n }, g) {
      const a = g.axes({ x: { from: 0, to: 1.5, ticks: Book.ticks(0, 0.5, 1, 1.5), label: "creep displacement rate *u̇* / *u̇*_{1}" }, y: { from: 0, to: 1.15, ticks: Book.ticks(0, 0.5, 1), label: "load [[$load]] / [[$load]]_{1}" } }), p = Book.range(0, 60).map(i => i / 60);
      a.area([[0, 0], ...p.map(q => [q ** n, q]), [0, 1]], { colour: "blue", fade: 0.14 }); a.area([...p.map(q => [q ** n, q]), ...p.map(q => [1.3 * q ** n, q]).reverse()], { colour: "red", fade: 0.35 });
      a.line(p.map(q => [q ** n, q]), { colour: "blue" }); a.line(p.map(q => [1.3 * q ** n, q]), { colour: "red" }); a.across(1, { colour: "soft" }); a.point(1, 1, { colour: "blue" }); a.point(1.3, 1, { colour: "red" }); a.label(0.06, 1, "constant load [[$load]]_{1}", { dy: -9 });
    },
    legend: () => [["line", "blue", "steady creep with the crack length [[$cracklength]]"], ["line", "red", "steady creep with the crack length [[$cracklength]] + d[[$cracklength]]"], ["area", "blue", "creep power *[[$creeppower]]* at the crack length [[$cracklength]]"], ["area", "red", "increase d*[[$creeppower]]* = [[$Cstar]] *B* d[[$cracklength]]"]],
    values: ({ n }) => [[Book.num(1 / (n + 1), 2), "*[[$creeppower]]* / ([[$load]]_{1} *u̇*_{1}) = 1/([[$n]] + 1)"]],
    caption: () => "Calculation for *u̇* proportional to [[$load]]^{[[$n]]}. The increase of the displacement rate by 30 % for the longer crack is assumed. *B*: thickness. *u̇*_{1}: displacement rate at the load [[$load]]_{1} and the crack length [[$cracklength]]."
  });
  Book.figure("singularity-exponents", {
    alt: "Exponent p of the stress near the crack tip against the stress exponent n", height: 400,
    draw(v, g) {
      const a = g.axes({ x: { from: 1, to: 11, ticks: Book.ticks(1, 3, 5, 7, 9, 11), label: "stress exponent [[$n]]" }, y: { from: 0, to: 0.7, ticks: Book.ticks(0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7), label: "exponent [[$fieldpower]] in [[$sigma]] ∝ [[$r]]^{−[[$fieldpower]]}" } });
      a.up(3, { colour: "soft" }); a.curve(() => 0.5, { to: 3, colour: "ink" }); a.curve(() => 0.5, { from: 3, colour: "ink", dash: true, width: 1.5 }); a.curve(n => 1 / (n + 1), { colour: "blue" }); a.curve(n => 1 / (n - 1), { from: 3, colour: "red" });
      for (const [mode, n, , , p] of Book.data("foundations").tip) a.point(n, p, { colour: mode === "shear" ? "violet" : "gold", open: mode === "shear", size: 5 }); a.label(3, 0.66, "[[$n]] = 3", { dx: 8 });
    },
    legend: () => [["line", "ink", "elastic field, [[$fieldpower]] = 1/2. Dashed: not the field at a growing tip"], ["line", "blue", "HRR field of a stationary crack, [[$fieldpower]] = 1/([[$n]] + 1)"], ["line", "red", "Hui-Riedel field of a growing crack, [[$fieldpower]] = 1/([[$n]] − 1), for [[$n]] > 3"], ["open", "violet", "computed for a growing crack in anti-plane shear"], ["dot", "gold", "computed for a growing crack in the opening mode, plane strain"]],
    caption: () => "The lines are the exponents of the field laws on this page. That of the elastic field is an assumption, the other two are proved under the conditions of the text. The points are numerical solutions of [[crack-tip-energy]] (tip_numbers.py and opening_mode.py): mean exponent of the largest stress between the distances 10⁻⁵ and 10⁻³ from the tip, in units in which [[$K]], the modulus, [[$norton]] and the speed are 1. At [[$n]] = 3 and 4 the exponent still changes with the distance."
  });
  Book.figure("moving-tip", {
    alt: "Crack tip that passes below a material point, and the stress at the point against the position of the tip", height: 480,
    controls: { s: { label: "Position of the tip relative to the point, ([[$cracklength]] − [[$ahead]]_{P})/*h*", min: -4, max: 3, step: 0.1, value: -2 } },
    draw({ s }, g) {
      const w = g.width, k = (w - 68) / 8, X = u => 54 + (u + 4.5) * k, y0 = 168, h = Math.min(k * 1.25, 84), px = X(0), tx = X(s), py = y0 - h;
      g.raw(`<path d="M${X(-4.5)} ${y0}H${w - 14}" stroke="var(--line)"/>`); wedge(g, tx, y0, X(-4.5), 7); g.arrow(tx + 6, y0 + 26, tx + 50, y0 + 26, { colour: "blue" }); g.text(tx + 2, y0 + 48, "speed [[$speed]]");
      g.raw(`<path d="M${tx} ${y0}L${px} ${py}" stroke="var(--red)" stroke-width="2"/><path d="M${px} ${py}V${y0}" stroke="var(--soft)" stroke-dasharray="4 3"/>`); g.dot(px, py, { colour: "red", size: 7 }); g.text(px + 12, py - 8, "point [[$load]]"); g.text(px + 7, y0 - h / 2 + 5, "*h*");
      if (Math.abs(s) > 0.7) g.text((tx + px) / 2 + (s < 0 ? -8 : 8), (y0 + py) / 2 - 6, "[[$r]]", { at: s < 0 ? "end" : "start" });
      const a = g.axes({ x: { from: -4.5, to: 3.5, ticks: Book.ticks(-4, -2, 0, 2), label: "position of the tip ([[$cracklength]] − [[$ahead]]_{P})/*h*" }, y: { from: 0.5, to: 1.05, ticks: Book.ticks(0.6, 0.8, 1), label: "stress at [[$load]], [[$sigma]]/[[$sigma]]([[$r]] = *h*)" }, box: [54, 292, w - 14, 430] }), f = u => (u * u + 1) ** -0.125;
      a.curve(f, { colour: "red" }); a.point(s, f(s), { colour: "red", size: 7 });
    },
    legend: () => [["dot", "red", "material point [[$load]], which does not move"], ["line", "red", "distance [[$r]] from the tip (above) and stress at [[$load]] (below)"], ["arrow", "blue", "growth of the crack with the speed [[$speed]]"]],
    values: ({ s }) => [[Book.num(Math.sqrt(s * s + 1), 2), "distance [[$r]]/*h*"], [Book.num((s * s + 1) ** -0.125, 2), "stress [[$sigma]]/[[$sigma]]([[$r]] = *h*)"]],
    caption: () => "Schematic for [[$sigma]] ∝ [[$r]]^{−[[$fieldpower]]} with [[$fieldpower]] = 1/4, which is the Hui-Riedel exponent for [[$n]] = 5. The dependence on the angle is left out. [[$cracklength]]: crack length. [[$ahead]]_{P}, *h*: coordinates of the point [[$load]] along and across the crack plane."
  });
  Book.figure("three-fields", {
    alt: "Stress against distance from the crack tip for the elastic field, the HRR field and the Hui-Riedel field", height: 430,
    controls: { n: { label: "Stress exponent [[$n]]", min: 4, max: 12, step: 1, value: 6 }, v: { label: "Crack speed [[$speed]]/[[$speed]]_{0}", min: 0.3, max: 3, step: 0.1, value: 1 } },
    draw({ n, v }, g) {
      const r2 = 0.01 * v ** ((n + 1) / 2), B = r2 ** (1 / (n - 1) - 1 / (n + 1)), K = x => x ** -0.5, H = x => x ** (-1 / (n + 1)), R = x => B * x ** (-1 / (n - 1));
      const a = g.axes({ x: { from: 1e-6, to: 1e2, log: true, ticks: Book.decades(-6, 2, 2), label: "distance from the tip [[$r]] / [[$r]]_{1}" }, y: { from: 0.05, to: 1000, log: true, ticks: [[0.1, "0.1"], [1, "1"], [10, "10"], [100, "100"], [1000, "1000"]], label: "stress [[$sigma]] / [[$sigma]]([[$r]]_{1})" } });
      a.curve(x => Math.min(K(x), Math.max(H(x), R(x))), { colour: "ink", width: 11, fade: 0.2 }); a.curve(K, { colour: "ink", width: 2 }); a.curve(H, { colour: "blue" }); a.curve(R, { colour: "red" });
      a.up(1, { colour: "soft" }); a.label(1, 560, "[[$r]]_{1}", { dx: 7 }); if (r2 < 1) { if (r2 > 1e-6) { a.up(r2, { colour: "soft" }); a.label(r2, 560, "[[$r]]_{2}", { dx: -7, at: "end" }); a.point(r2, H(r2), { colour: "red", size: 5 }); } a.point(1, 1, { colour: "blue", size: 5 }); }
    },
    legend: ({ n }) => [["line", "ink", "elastic field, [[$sigma]] ∝ [[$r]]^{−1/2}"], ["line", "blue", `HRR field, [[$sigma]] ∝ [[$r]]^{−1/([[$n]] + 1)} = [[$r]]^{−1/${n + 1}}`], ["line", "red", `Hui-Riedel field, [[$sigma]] ∝ [[$r]]^{−1/([[$n]] − 1)} = [[$r]]^{−1/${n - 1}}`], ["thick", "soft", "field that applies at each distance"]],
    values: ({ n, v }) => { const r2 = v ** ((n + 1) / 2); return [[r2 < 0.1 ? r2.toPrecision(2) : r2 < 100 ? Book.num(r2, 1) : Book.num(r2, 0), "distance [[$r]]_{2} relative to its value at [[$speed]]_{0}, ([[$speed]]/[[$speed]]_{0})^{([[$n]] + 1)/2}"], [0.01 * r2 < 1 ? "yes" : "no", "HRR field between [[$r]]_{2} and [[$r]]_{1}"]]; },
    caption: () => "Calculation with the exponents only. The angular functions are left out, and at the speed [[$speed]]_{0} the distance [[$r]]_{2} is assumed to be [[$r]]_{1}/100. [[$r]]_{1}: boundary of the creep zone, where the elastic and the HRR field have equal stress. [[$r]]_{2}: distance at which the HRR field and the Hui-Riedel field have equal stress."
  });

  // 1.4 Proof and evidence
  Book.figure("evidence-chain", {
    alt: "Chain from the steel to a number for a component and back, with the check that belongs to each step", height: 500,
    choices: { k: { label: "Kind of check", options: [["lean", "Lean"], ["review", "Review"], ["numbers", "Calculation"], ["data", "Measurement"]], value: "lean" } },
    draw({ k }, g) {
      const w = g.width, small = w < 600, x = 14, bw = Math.min(w - 52, 620), bh = 42, step = 110, boxes = ["Steel in a component", "Assumptions: equations and conditions", "Statement in Lean", "Statement in the text", "Number for a component or a test"];
      const links = [["data", "Do the equations describe the steel?"], ["lean", "Does the conclusion follow?"], ["review", small ? "Does the text say the same?" : "Does the text say the same, with every condition?"], ["numbers", "Is the number right for this case?"]];
      boxes.forEach((t, i) => { g.raw(`<rect x="${x}" y="${10 + i * step}" width="${bw}" height="${bh}" rx="3" fill="var(--wash)" stroke="var(--ink)" stroke-width="1.5"/>`); g.text(x + 14, 36 + i * step, t, { bold: true, halo: false }); });
      links.forEach(([c, t], i) => { const on = c === k, y = 10 + i * step + bh; g.arrow(x + 30, y + 4, x + 30, y + step - bh - 4, { colour: on ? "blue" : "soft", width: on ? 5 : 1.8, head: on ? 13 : 8 }); g.text(x + 52, y + (step - bh) / 2 + 5, t, { bold: on, soft: !on }); });
      const on = k === "data", e = x + bw + 20; g.raw(`<path d="M${x + bw} ${31 + 4 * step}H${e}V31H${x + bw + 4}" fill="none" stroke="var(--${on ? "blue" : "soft"})" stroke-width="${on ? 5 : 1.8}"/>`); g.arrow(e, 31, x + bw + 3, 31, { colour: on ? "blue" : "soft", width: on ? 5 : 1.8, head: on ? 13 : 8 });
      g.text(x + bw + 10, 10 + 3 * step + bh + 46, small ? "" : "Does a test agree?", { at: "end", bold: on, soft: !on });
    },
    legend: ({ k }) => [["thick", "blue", { lean: "checked by Lean: the conclusion follows from the assumptions", review: "checked by a reviewer who has not seen how the result was obtained", numbers: "checked by programs that are compared with exact solutions", data: "checked by measurements, with a criterion that was fixed before" }[k]], ["arrow", "soft", "not checked by it"], ["line", "soft", "return to the steel: does a test agree with the number?"]],
    caption: () => "Diagram of the steps between a steel and a number that an engineer uses. Each kind of check covers one step or two."
  });
  Book.figure("stronger-heat", {
    alt: "Stress exponent of two heats against stress, for an exponent that increases and one that decreases with stress", height: 390,
    choices: { law: { label: "Creep law", options: [["up", "Exponent increases with stress"], ["down", "Exponent decreases with stress"]], value: "up" } },
    controls: { S: { label: "Strength ratio [[$strengthfactor]] of heat B to heat A", min: 1, max: 1.6, step: 0.05, value: 1.3 } },
    draw({ law, S }, g) {
      const up = law === "up", a = g.axes({ x: { from: 0, to: 10, ticks: Book.ticks(0, 2, 4, 6, 8, 10), label: "stress [[$sigma]]/[[$strength]]" }, y: { from: 0, to: 16, ticks: Book.ticks(0, 5, 10, 15), label: "stress exponent [[$n]]" } });
      const f = up ? x => x : x => x > 2 ? 3 * x / (x - 2) : 99, h = x => f(x / S), q = 7; a.curve(f, { colour: "blue", width: 3, points: 400 }); a.curve(h, { colour: "red", width: 3, points: 400 }); a.up(q, { colour: "soft" }); a.point(q, f(q), { colour: "blue", size: 7 }); a.point(q, h(q), { colour: "red", size: 7 });
      a.label(q, f(q), "A", up ? { dx: -11, dy: -6, at: "end" } : { dx: 11, dy: 18 }); a.label(q, h(q), "B", { dx: 11, dy: up ? 20 : -6 });
    },
    legend: ({ law }) => [["line", "blue", law === "up" ? "heat A, exponential law: [[$n]] = [[$sigma]]/[[$strength]]" : "heat A, threshold law: [[$n]] = 3[[$sigma]]/([[$sigma]] − 2[[$strength]])"], ["line", "red", "heat B with the strength [[$strengthfactor]] [[$strength]]: the curve of heat A at the stress [[$sigma]]/[[$strengthfactor]]"], ["dash", "soft", "equal stress [[$sigma]] = 7[[$strength]]"]],
    values: ({ law, S }) => { const f = law === "up" ? x => x : x => 3 * x / (x - 2), a = f(7), b = f(7 / S); return [[Book.num(a, 1), "exponent of heat A at [[$sigma]] = 7[[$strength]]"], [Book.num(b, 1), "exponent of heat B at [[$sigma]] = 7[[$strength]]"], [b <= a + 1e-9 ? "holds" : "fails", "conclusion: the stronger heat B has the smaller or the same exponent"]]; },
    caption: () => "Calculation. [[$strength]]: characteristic strength of heat A. In the first law the exponent increases with stress and the theorem applies. In the second law creep starts at the threshold stress 2[[$strength]], the exponent decreases with stress, the condition of the theorem fails, and so does its conclusion for [[$strengthfactor]] > 1."
  });


  // --- [[creep-curve]]: the exponent as a slope, its mean over a range and its error ---------------------------------
  /** Hyperbolic-sine law with the rate 1 at the stress 1, and its local exponent. */
  const SINH = { alpha: 1.2, k: 5 }, curved = x => (Math.sinh(SINH.alpha * x) / Math.sinh(SINH.alpha)) ** SINH.k, curvedExponent = x => SINH.k * SINH.alpha * x / Math.tanh(SINH.alpha * x);
  Book.figure("exponent-slope", {
    alt: "Creep rate against stress with logarithmic axes: a straight line with one slope and a curved line whose slope depends on the stress", height: 430,
    controls: { q: { label: "Stress at which the slope is read, [[$sigma]]/[[$sigma]]_{0}", min: 0.6, max: 1.4, step: 0.05, value: 1 }, n: { label: "Exponent [[$n]] of the Norton law", min: 3, max: 10, step: 1, value: 5 } },
    draw({ q, n }, g) {
      const a = g.axes({ box: [54, 34, g.width - 34, g.height - 50], x: { from: 0.45, to: 2.2, log: true, ticks: Book.ticks(0.5, 0.7, 1, 1.4, 2), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 1e-6, to: 1e4, log: true, ticks: Book.decades(-6, 4, 2), label: "creep rate [[$minrate]], relative to a constant rate" } }), norton = x => 0.002 * x ** n, step = 1.25;
      a.up(q, { colour: "soft" }); a.curve(norton, { colour: "blue" }); a.curve(curved, { colour: "red" });
      for (const [f, m, colour] of [[norton, n, "blue"], [curved, curvedExponent(q), "red"]]) {
        const line = x => f(q) * (x / q) ** m; if (colour === "red") a.curve(line, { from: q / 1.3, to: q * 1.35, colour: "ink", width: 1.5 });
        a.area([[q, f(q)], [q * step, f(q)], [q * step, line(q * step)]], { colour, fade: 0.25 }); a.line([[q, f(q)], [q * step, f(q)], [q * step, line(q * step)]], { colour: "ink", width: 1.5 }); a.point(q, f(q), { colour });
        a.label(q * step ** 0.5, f(q), "d ln [[$sigma]]", { at: "middle", dy: 18 }); a.label(q * step, line(q * step ** 0.5), "d ln [[$minrate]]", { dx: 7, dy: 5 });
      }
    },
    legend: ({ n }) => [["line", "blue", `Norton law, equation [[:e2]], with [[$n]] = ${n}: the slope is [[$n]] at every stress`], ["line", "red", "creep law with a curved line: the slope depends on the stress"], ["area", "soft", "triangle of the slope: [[$n]] = d ln [[$minrate]] / d ln [[$sigma]], equation [[:e3]]"], ["line", "ink", "tangent at the selected stress"]],
    values: ({ q, n }) => [[Book.num(n, 1), `exponent of the Norton law at [[$sigma]] = ${Book.num(q, 2)} [[$sigma]]_{0}`], [Book.num(curvedExponent(q), 1), "exponent of the other law at this stress"]],
    caption: () => `Calculation. [[$sigma]]_{0}: any reference stress. The curved line is the hyperbolic-sine law of equation [[:e12]] with the assumed values *k* = ${SINH.k} and *α*[[$sigma]]_{0} = ${SINH.alpha}. The constant factors of the two lines are chosen for the picture.`
  });
  /** Slope of the line through the points of the curved law at the stresses p and q. */
  const chord = (p, q) => Math.log(curved(q) / curved(p)) / Math.log(q / p), FIRST = 0.7;
  Book.figure("exponent-mean", {
    alt: "Above: two tests on a curved line and the straight line through them. Below: the exponent against the stress with its mean value", height: 560,
    controls: { q: { label: "Stress of the second test, [[$sigma]]_{2}/[[$sigma]]_{1}", min: 1.3, max: 3, step: 0.1, value: 2.4 } },
    draw({ q }, g) {
      const w = g.width, p = FIRST, r = p * q, m = chord(p, r), x = { from: 0.6, to: 2.3, log: true, label: "stress [[$sigma]] / [[$sigma]]_{1}", ticks: [1, 1.5, 2, 3].map(v => [v * p, String(v)]) };
      const a = g.axes({ x, y: { from: 1e-2, to: 1e4, log: true, ticks: Book.decades(-2, 4, 2), label: "creep rate [[$minrate]], relative to a constant rate" }, box: [54, 34, w - 14, 230] }), b = g.axes({ x, y: { from: 0, to: 16, ticks: Book.ticks(0, 5, 10, 15), label: "exponent [[$n]]" }, box: [54, 322, w - 14, 510] });
      for (const v of [p, r]) { a.up(v, { colour: "soft" }); b.up(v, { colour: "soft" }); }
      a.curve(curved, { colour: "red" }); a.line([[p, curved(p)], [r, curved(r)]], { colour: "ink" }); a.point(p, curved(p), { colour: "ink" }); a.point(r, curved(r), { colour: "ink" });
      a.label(p, curved(p), "test 1", { dx: 9, dy: 18 }); a.label(r, curved(r), "test 2", { dx: -9, dy: -11, at: "end" });
      const range = Book.range(0, 80).map(i => p * q ** (i / 80)), low = range.filter(v => curvedExponent(v) <= m), high = range.filter(v => curvedExponent(v) > m);
      b.area([[low[0], m], ...low.map(v => [v, curvedExponent(v)]), [low[low.length - 1], m]], { colour: "blue", fade: 0.35 }); b.area([[high[0], m], ...high.map(v => [v, curvedExponent(v)]), [r, m]], { colour: "gold", fade: 0.4 });
      b.curve(curvedExponent, { colour: "red" }); b.line([[p, m], [r, m]], { colour: "ink" });
    },
    legend: () => [["line", "red", "creep law (above) and its exponent [[$n]]([[$sigma]]) (below)"], ["line", "ink", "straight line through the two tests (above) and its slope, equation [[:e4]] (below)"], ["area", "blue", "exponent below the slope of the straight line"], ["area", "gold", "exponent above it. Both areas are equal"]],
    values: ({ q }) => [[Book.num(chord(FIRST, FIRST * q), 1), "exponent from the two tests, equation [[:e4]]"], [`${Book.num(curvedExponent(FIRST), 1)} and ${Book.num(curvedExponent(FIRST * q), 1)}`, "exponent at [[$sigma]]_{1} and at [[$sigma]]_{2}"]],
    caption: () => `Calculation for the hyperbolic-sine law of equation [[:e12]] with the assumed values *k* = ${SINH.k} and *α*[[$sigma]]_{1} = ${Book.num(SINH.alpha * FIRST, 2)}. The horizontal axis is logarithmic, so that the areas are integrals over ln [[$sigma]].`
  });
  /** Pairs of errors of ln of the creep rate for repeated pairs of tests, standard normal, always the same numbers. */
  const pairs = Book.range(1, 40).map(i => [(i * 0.754878 + 0.5) % 1, (i * 0.56984 + 0.5) % 1]).map(([u, v]) => [Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v), Math.sqrt(-2 * Math.log(u)) * Math.sin(2 * Math.PI * v)]);
  const TRUE = 10, errorOf = (q, s) => Math.SQRT2 * s / Math.log(q), slopes = (q, s) => pairs.map(([x, y]) => TRUE + s * (y - x) / Math.log(q));
  Book.figure("exponent-error", {
    alt: "Lines through forty simulated pairs of tests at two stresses. The closer the stresses, the wider the lines spread", height: 430,
    controls: { q: { label: "Ratio of the two stresses, [[$sigma]]_{2}/[[$sigma]]_{1}", min: 1.1, max: 3, step: 0.05, value: 1.2 }, s: { label: "Scatter *s*_{r} of ln [[$minrate]]", min: 0.1, max: 0.6, step: 0.01, value: 0.33 } },
    draw({ q, s }, g) {
      const a = g.axes({ x: { from: 0.8, to: 3.3, log: true, ticks: Book.ticks(1, 1.5, 2, 3), label: "stress [[$sigma]] / [[$sigma]]_{1}" }, y: { from: 1e-2, to: 1e7, log: true, ticks: Book.decades(-2, 7), label: "creep rate [[$minrate]] / that of the law at [[$sigma]]_{1}" } });
      pairs.forEach(([x], i) => a.curve(v => Math.exp(s * x) * v ** slopes(q, s)[i], { colour: "blue", width: 1, fade: 0.45, points: 60 })); a.curve(v => v ** TRUE, { colour: "ink", width: 3 });
      for (const [x, y] of pairs) { a.point(1, Math.exp(s * x), { colour: "red", size: 3 }); a.point(q, q ** TRUE * Math.exp(s * y), { colour: "red", size: 3 }); }
    },
    legend: () => [["line", "ink", `creep law from which the tests are simulated, [[$n]] = ${TRUE}`], ["dot", "red", "simulated tests: 40 at each stress"], ["line", "blue", "line through one pair of tests. Its slope is the exponent of equation [[:e4]]"]],
    values: ({ q, s }) => [[Book.num(errorOf(q, s), 1), "standard deviation Δ[[$n]] of the exponent, equation [[:e5]]"], [`${Book.num(Math.min(...slopes(q, s)), 1)} to ${Book.num(Math.max(...slopes(q, s)), 1)}`, "smallest and largest of the 40 exponents"]],
    caption: () => `Simulated example. The logarithms of the creep rates have errors with the standard deviation *s*_{r}. The pairs of errors are a fixed sequence that is spread evenly over two independent normal distributions, and not random numbers. The exponent ${TRUE} is assumed. Equation [[:e5]] does not need a normal distribution.`
  });

  // --- [[dislocation-creep]]: the three relations and their exponents ------------------------------------------------
  const tee = (x, y, colour = "blue", k = 1) => `<path d="M${(x - 7 * k).toFixed(1)} ${(y + 5 * k).toFixed(1)}h${14 * k}m${-7 * k} 0v${-13 * k}" fill="none" stroke="var(--${colour})" stroke-width="2.5"/>`;
  Book.figure("three-relations", {
    alt: "Three sketches: a dislocation that shifts a part of a crystal by the Burgers vector, an array of dislocations at a mean distance, and a dislocation line with the force and the velocity", height: w => w < 760 ? 630 : 224,
    draw(v, g) {
      const small = g.width < 760, pw = small ? g.width : g.width / 3, at = i => small ? [(pw - 250) / 2, 210 * i] : [i * pw + (pw - 250) / 2, 0], title = (i, t) => g.text(at(i)[0], at(i)[1] + 18, t, { bold: true });
      // (1) lattice planes above the slip plane are displaced by b where the dislocation has passed
      { const [l, t] = at(0), b = 17, N = 13, x0 = l + 6, y = t + 118, d = x0 + 6.6 * b, up = i => x0 + i * b + b * (0.5 - Math.atan((i * b + x0 + b / 2 - d) / 9) / Math.PI);
        title(0, "Equation [[:e1]]"); let planes = ""; for (let i = 0; i <= N; i++) planes += `M${(x0 + i * b).toFixed(1)} ${y}V${y + 62}M${up(i).toFixed(1)} ${y}V${y - 62}`;
        g.raw(`<path d="${planes}" stroke="var(--soft)" stroke-width="1.2" fill="none"/><path d="M${x0} ${y}h${N * b}" stroke="var(--line)" stroke-width="1.5"/><path d="M${x0} ${y}H${d}" stroke="var(--blue)" stroke-width="5" stroke-opacity=".35"/>` + tee(d, y - 4, "blue", 1.3));
        g.arrow(d + 14, y - 12, d + 54, y - 12, { colour: "ink", width: 2 }); g.text(d + 60, y - 7, "[[$glide]]"); g.raw(`<path d="M${x0} ${y - 2}V${y - 78}M${up(0).toFixed(1)} ${y - 64}V${y - 78}" stroke="var(--ink)"/>`); g.text(x0 + b + 6, y - 70, "[[$burgers]]"); }
      // (2) array with the mean distance L
      { const [l, t] = at(1); title(1, "Equation [[:e2]]"); g.raw(`<rect x="${l}" y="${t + 50}" width="240" height="130" fill="var(--wash)" stroke="var(--ink)"/>`);
        g.arrow(l + 90, t + 40, l + 150, t + 40, { colour: "red", width: 2.5 }); g.arrow(l + 150, t + 190, l + 90, t + 190, { colour: "red", width: 2.5 }); g.text(l + 158, t + 45, "[[$sigma]]");
        const X = i => l + 36 + 56 * i, Y = j => t + 76 + 40 * j; for (let i = 0; i < 4; i++) for (let j = 0; j < 3; j++) g.raw((i + j) % 2 ? `<g transform="rotate(180 ${X(i)} ${Y(j)})">${tee(X(i), Y(j))}</g>` : tee(X(i), Y(j)));
        g.arrow(X(1) + 28, Y(1), X(1) + 10, Y(1), { colour: "ink", width: 1.3, head: 5 }); g.arrow(X(1) + 28, Y(1), X(2) - 10, Y(1), { colour: "ink", width: 1.3, head: 5 }); g.text(X(1) + 28, Y(1) + 17, "*L*", { at: "middle" }); }
      // (3) line on its slip plane, seen obliquely
      { const [l, t] = at(2), P = (u, q) => [l + 10 + 170 * u + 60 * q, t + 172 - 104 * q], path = p => "M" + p.map(q => q.map(x => x.toFixed(1)).join(" ")).join("L"); title(2, "Equation [[:e3]]");
        g.raw(`<path d="${path([P(0, 0), P(1, 0), P(1, 1), P(0, 1)])}Z" fill="var(--wash)" stroke="var(--ink)"/><path d="${path([P(0.28, 0), P(0.28, 1)])}" stroke="var(--blue)" stroke-width="4"/>`);
        for (const q of [0.15, 0.5, 0.85]) { const [x, y] = P(0.28, q); g.arrow(x + 4, y, x + 36, y, { colour: "red", width: 2 }); } g.text(P(0.28, 0.85)[0] + 42, P(0, 0.85)[1] + 5, "[[$sigma]] [[$burgers]]"); const [x, y] = P(0.62, 0.34); g.arrow(x, y, x + 46, y, { colour: "ink", width: 2 }); g.text(x + 52, y + 5, "[[$glide]]"); }
    },
    legend: () => [["tee", "blue", "dislocation, seen along its line"], ["thick", "blue", "dislocation line on its slip plane, equation [[:e3]]"], ["area", "blue", "part of the slip plane that the dislocation has swept, equation [[:e1]]: here the upper side is displaced by [[$burgers]]"], ["line", "soft", "planes of atoms"], ["arrow", "ink", "velocity [[$glide]]. The thin double arrow is the mean distance *L* = 1/√[[$density]]"], ["arrow", "red", "shear stress [[$sigma]] in the slip plane, and the force [[$sigma]] [[$burgers]] per unit of length of the dislocation"]],
    caption: () => "Sketches, not to scale. Equation [[:e1]]: each dislocation that moves displaces a part of the crystal by the Burgers vector [[$burgers]]. Equation [[:e2]]: the stress sets the mean distance *L* of the dislocations, and so their density. Equation [[:e3]]: the force on a dislocation sets its velocity. The factor for the orientation of the slip plane to the applied stress is left out. The sketch shows glide. The constant mobility in equation [[:e3]] is an assumption, which does not hold for glide that is limited by obstacles."
  });
  Book.figure("cubic-slopes", {
    alt: "Density, velocity and creep rate against stress with logarithmic axes. The slopes 2 and m add up to the slope of the creep rate", height: 430,
    controls: { m: { label: "Power [[$velocitypower]] of the stress in the velocity", min: 1, max: 3, step: 0.5, value: 1 }, q: { label: "Stress [[$sigma]]/[[$sigma]]_{0}", min: 1.5, max: 3.5, step: 0.1, value: 3 } },
    draw({ m, q }, g) {
      const a = g.axes({ x: { from: 1, to: 4, log: true, ticks: Book.ticks(1, 1.5, 2, 3, 4), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 1, to: 1000, log: true, ticks: Book.decades(0, 3), label: "value / value at [[$sigma]]_{0}" } }), x = a.X(q);
      a.curve(s => s ** 2, { colour: "gold" }); a.curve(s => s ** m, { colour: "violet", dash: m === 2 }); a.curve(s => s ** (2 + m), { colour: "blue", width: 3 });
      g.arrow(x, a.Y(1), x, a.Y(q ** 2), { colour: "gold", width: 3.5, head: 9 }); g.arrow(x, a.Y(q ** 2), x, Math.min(a.Y(q ** (2 + m)) + 7, a.Y(q ** 2) - 3), { colour: "violet", width: 3.5, head: 9 }); a.point(q, q ** (2 + m), { colour: "blue" });
    },
    legend: ({ m }) => [["line", "gold", "density [[$density]], slope 2, from equation [[:e2]]"], [m === 2 ? "dash" : "line", "violet", `velocity [[$glide]], slope [[$velocitypower]] = ${m}${m === 1 ? ", equation [[:e3]]" : ""}`], ["line", "blue", `creep rate [[$rate]] = [[$density]] [[$burgers]] [[$glide]], slope 2 + [[$velocitypower]] = ${2 + m}`], ["arrow", "gold", "part of the density"], ["arrow", "violet", "part of the velocity, added to it"]],
    values: ({ m, q }) => [[Book.num(q ** 2, 1), "factor on the density"], [Book.num(q ** m, 1), "factor on the velocity"], [Book.num(q ** (2 + m), 1), "factor on the creep rate, their product"]],
    caption: () => "Calculation. [[$sigma]]_{0}: any reference stress. In logarithmic axes a product is a sum of distances, so that the slopes add up. [[$velocitypower]] = 1 is the law of equation [[:e3]] and gives [[$n]] = 3. The other values belong to the exercise, in which the velocity is proportional to [[$sigma]]^{[[$velocitypower]]}."
  });

  // --- [[crack-tip-fields]] --------------------------------------------------------------------------------------------
  const angular = q => Math.cos(q / 2) * (1 + Math.sin(q / 2) * Math.sin(3 * q / 2)); // f_yy of [[crack-tip-fields:e1]]
  /** Line of equal stress across the crack plane that crosses the line ahead of the tip at the distance r. Points as [x, y]. */
  const contour = r => Book.range(-178, 178, 2).map(d => d * Math.PI / 180).map(q => { const k = r * angular(q) ** 2; return [k * Math.cos(q), k * Math.sin(q)]; });
  const split = (g, h) => g.width < 600 ? { small: true, w: g.width, right: [54, h + 34, g.width - 14, g.height - 50] } : { small: false, w: g.width * 0.45, right: [g.width * 0.45 + 62, 34, g.width - 14, g.height - 50] };
  const body = (g, w, h) => g.raw(`<rect x="2" y="6" width="${w - 4}" height="${h - 12}" fill="var(--wash)" stroke="var(--line)"/>`);
  Book.figure("elastic-contours", {
    alt: "Lines of equal stress around a crack tip, and the product of stress and strain at one distance as the area of a rectangle", height: w => w < 600 ? 700 : 390,
    controls: { r: { label: "Distance from the tip [[$r]]/[[$r]]_{1}", min: 0.15, max: 1, step: 0.05, value: 0.25 } },
    draw({ r }, g) {
      const H = 330, { w, right } = split(g, H), x0 = w * 0.4, y0 = H / 2, unit = Math.min(94, w * 0.43), path = k => "M" + contour(k).map(([x, y]) => `${(x0 + x * unit).toFixed(1)} ${(y0 - y * unit).toFixed(1)}`).join("L");
      body(g, w, H); g.raw(`<path d="${path(1)}" fill="none" stroke="var(--blue)" stroke-width="2.5"/><path d="${path(r)}" fill="var(--red)" fill-opacity=".12" stroke="var(--red)" stroke-width="2.5"/>`); wedge(g, x0, y0, 2, 9); g.text(8, y0 + 28, "crack");
      g.raw(`<path d="M${x0} ${y0}H${w - 8}" stroke="var(--soft)" stroke-dasharray="3 4"/>`); g.dot(x0 + unit, y0, { colour: "blue" }); g.dot(x0 + r * unit, y0, { colour: "red" }); g.text(x0 + unit + 9, y0 - 8, "[[$r]]_{1}");
      const k = r ** -0.5, a = g.axes({ box: right, x: { from: 0, to: 2.8, ticks: Book.ticks(0, 1, 2), label: "elastic strain / its value at [[$r]]_{1}" }, y: { from: 0, to: 2.8, ticks: Book.ticks(0, 1, 2), label: "stress / its value at [[$r]]_{1}" } }), box = (s, colour, fade) => a.area([[0, 0], [s, 0], [s, s], [0, s]], { colour, fade });
      box(k, "red", 0.16); box(1, "blue", 0.35); a.curve(x => x, { colour: "ink", width: 1.5 }); a.point(1, 1, { colour: "blue" }); a.point(k, k, { colour: "red" });
    },
    legend: () => [["line", "blue", "line of equal stress [[$sigma]]_{yy} through the point at [[$r]]_{1} ahead of the tip"], ["line", "red", "line of equal stress [[$sigma]]_{yy} through the point at [[$r]] ahead of the tip. The stress [[$sigma]]_{yy} is higher inside of it"], ["area", "blue", "graph: product of stress and strain at [[$r]]_{1}"], ["area", "red", "graph: the same product at [[$r]], the whole square"], ["line", "ink", "elastic law: strain in proportion to the stress"]],
    values: ({ r }) => [[Book.num(r ** -0.5, 2), "[[$sigma]]_{yy}([[$r]])/[[$sigma]]_{yy}([[$r]]_{1}) = ([[$r]]_{1}/[[$r]])^{1/2}"], [Book.num(1 / r, 2), "ratio of the products of stress and strain, [[$r]]_{1}/[[$r]]"]],
    caption: () => "Calculation from equation [[:e1]]. [[$r]]_{1}: any reference distance that is small against the length of the crack and the size of the body. All lines of equal stress [[$sigma]]_{yy} have the same form. Lines of the equivalent stress have another form. The graph shows a stress component and the strain component that belongs to it at a fixed angle. Both increase in the same proportion."
  });

  /** Plane stress with the principal stresses at the angle q of their plane and the equivalent stress of von Mises s. */
  const onEllipse = (q, s) => { const c = Math.cos(q), d = Math.sin(q), k = s / Math.sqrt(c * c - c * d + d * d); return [k * c, k * d]; };
  /** Creep rates along x, y and z by [[crack-tip-fields:e2]], divided by the rate in tension at the same equivalent stress. */
  const flow = ([x, y]) => { const s = Math.sqrt(x * x - x * y + y * y), mean = (x + y) / 3; return [x, y, 0].map(v => 1.5 * (v - mean) / s); };
  Book.figure("stress-ellipse", {
    alt: "Two ellipses of equal equivalent stress in plane stress with the direction of the creep rate, and a stressed element that deforms", height: w => w < 600 ? 590 : 410,
    controls: { q: { label: "State of stress: angle in the graph in degrees", min: -90, max: 180, step: 5, value: 25 }, c: { label: "Factor *λ* on all stresses", min: 1, max: 1.5, step: 0.05, value: 1.4 } },
    draw({ q, c }, g) {
      const small = g.width < 600, side = small ? Math.min(g.width - 100, 290) : 312, a = g.axes({ box: [54, 34, 54 + side, 34 + side], x: { from: -1.8, to: 1.8, ticks: Book.ticks(-1, 0, 1), label: "[[$sigma]]_{xx} / equivalent stress of the blue line" }, y: { from: -1.8, to: 1.8, ticks: Book.ticks(-1, 0, 1), label: "[[$sigma]]_{yy} / equivalent stress of the blue line" } });
      const ring = s => Book.range(0, 120).map(i => onEllipse(2 * Math.PI * i / 120, s)), t = q * Math.PI / 180, p = onEllipse(t, 1), r = onEllipse(t, c), e = flow(p), len = Math.hypot(e[0], e[1]);
      a.across(0, { colour: "soft", dash: false, width: 1 }); a.up(0, { colour: "soft", dash: false, width: 1 }); a.line([[0, 0], r], { colour: "soft", dash: true, width: 1.5 }); a.line(ring(1), { colour: "blue" }); a.line(ring(c), { colour: "red" });
      for (const s of [p, r]) { const X = a.X(s[0]), Y = a.Y(s[1]); if (s === r || c > 1.25) g.arrow(X, Y, X + 38 * e[0] / len, Y - 38 * e[1] / len, { colour: "ink", width: 2 }); } a.point(...p, { colour: "blue" }); a.point(...r, { colour: "red" });
      // element with its stresses, and its outline after creep
      const cx = small ? g.width / 2 : (54 + side + g.width) / 2, cy = small ? 500 : 190, h = 34, long = 26, W = h * (1 + 0.45 * e[0]), T = h * (1 + 0.45 * e[1]);
      g.raw(`<rect x="${cx - h}" y="${cy - h}" width="${2 * h}" height="${2 * h}" fill="var(--wash)" stroke="var(--ink)" stroke-width="1.5"/><rect x="${(cx - W).toFixed(1)}" y="${(cy - T).toFixed(1)}" width="${(2 * W).toFixed(1)}" height="${(2 * T).toFixed(1)}" fill="none" stroke="var(--blue)" stroke-width="2" stroke-dasharray="6 4"/>`);
      const pull = (dx, dy, s) => { const k = long * Math.abs(s), o = 52, [n, f] = s > 0 ? [o, o + k] : [o + k, o]; if (k > 3) g.arrow(cx + dx * n, cy + dy * n, cx + dx * f, cy + dy * f, { colour: "red", width: 2.5 }); };
      for (const d of [-1, 1]) { pull(d, 0, r[0]); pull(0, d, r[1]); } g.text(cx + 54, cy - 14, "[[$sigma]]_{xx}"); g.text(cx + 12, cy - 60, "[[$sigma]]_{yy}");
    },
    legend: () => [["line", "blue", "states with the same equivalent stress of von Mises"], ["line", "red", "states with *λ* times this equivalent stress"], ["arrow", "ink", "direction of the creep rate ([[$rate]]_{xx}, [[$rate]]_{yy}), not its size"], ["arrow", "red", "stresses on an element of the material"], ["dash", "blue", "form of the element after creep, exaggerated. Its size does not show the factor *λ*^{[[$n]]}"]],
    values: ({ q, c }) => { const e = flow(onEllipse(q * Math.PI / 180, 1)); return [[e.map(v => Book.num(Math.abs(v) < 0.005 ? 0 : v, 2)).join(", "), "creep rates along [[$ahead]], [[$across]] and *z*, divided by the rate in tension at the equivalent stress of the blue line, for the blue state"], [Book.num(c ** 5, 1), "factor *λ*^{[[$n]]} on the creep rates of the red state against the blue one, for [[$n]] = 5"]]; },
    caption: () => "Calculation from equation [[:e2]] for plane stress without shear, [[$sigma]]_{zz} = [[$sigma]]_{xy} = 0, and the assumed exponent [[$n]] = 5. At an angle of 0 the element is in tension along [[$ahead]]. The factor *λ* changes the size of the creep rates and not their ratio."
  });

  /** Integral over the angle on a circle and its product with the radius, relative to r = 1. k is (n + 1) times the power of the stress. */
  const overCircle = k => r => r ** -k, throughCircle = k => r => r ** (1 - k);
  Book.figure("circle-integral", {
    alt: "Two circles around a crack tip, and the path length, the integral over the angle and their product against the radius", height: w => w < 600 ? 640 : 420,
    controls: { k: { label: "Power [[$fieldpower]] of the stress, as a multiple of 1/([[$n]] + 1)", min: 0.5, max: 1.5, step: 0.05, value: 1 } },
    draw({ k }, g) {
      const H = 220, { w, right, small } = split(g, H), x0 = w * 0.5, y0 = small ? H / 2 : 170, R = 82, part = 0.25, thick = 3; body(g, w, small ? H : 340);
      for (const [q, colour] of [[1, "blue"], [part, "red"]]) g.raw(`<circle cx="${x0}" cy="${y0}" r="${R * q}" fill="none" stroke="var(--${colour})" stroke-opacity=".6" stroke-width="${(thick * overCircle(k)(q)).toFixed(1)}"/>`); wedge(g, x0, y0, 2, 7);
      g.text(x0 + R * 0.72 + 8, y0 - R * 0.72 - 4, "[[$r]]_{1}"); g.text(x0 + 24, y0 - 36, "[[$r]]_{1}/4"); g.text(8, y0 + 26, "crack");
      const a = g.axes({ box: right, x: { from: 0.01, to: 1, log: true, ticks: [[0.01, "0.01"], [0.1, "0.1"], [1, "1"]], label: "radius [[$r]] / [[$r]]_{1}" }, y: { from: 0.01, to: 1000, log: true, ticks: Book.decades(-2, 3), label: "value / value at [[$r]]_{1}" } });
      a.curve(r => r, { colour: "soft", width: 2 }); a.curve(overCircle(k), { colour: "gold" }); for (const q of [0.7, 1.3]) a.curve(throughCircle(q), { colour: "soft", width: 1.3, dash: true }); a.curve(throughCircle(k), { colour: Math.abs(k - 1) < 1e-9 ? "blue" : "red", width: 3.5 });
      a.point(1, 1, { colour: "blue" }); a.point(part, throughCircle(k)(part), { colour: "red" });
    },
    legend: ({ k }) => [["line", "soft", "length of the circle, in proportion to [[$r]]"], ["line", "gold", "integral over the angle *F*([[$r]]) ∝ [[$r]]^{−([[$n]]+1)[[$fieldpower]]}"], ["line", Math.abs(k - 1) < 1e-9 ? "blue" : "red", "product [[$r]] *F*([[$r]]), equation [[:e8]]. At a stationary tip in steady creep it is [[$Cstar]] on every small circle"], ["dash", "soft", "the same product for 0.7 and 1.3 times the power 1/([[$n]] + 1)"], ["thick", "blue", "circle [[$r]]_{1}, from the lower to the upper face of the crack. The width of both circles is proportional to *F*"], ["thick", "red", "circle [[$r]]_{1}/4"]],
    values: ({ k }) => [[`${Book.num(k, 2)}/([[$n]] + 1)`, "power [[$fieldpower]] of the stress"], [Math.abs(k - 1) < 1e-9 ? "equal" : Book.num(throughCircle(k)(0.25), 2), Math.abs(k - 1) < 1e-9 ? "[[$r]] *F* on both circles, as it has to be at a stationary tip in steady creep" : "[[$r]] *F* on the small circle divided by that on the large one: excluded at a stationary tip in steady creep"]],
    caption: () => "Calculation with the order of *F* from the statement above, which depends on the product ([[$n]] + 1)[[$fieldpower]] only. At a stationary tip in steady creep [[$Cstar]] has the same value on both circles and is not zero. A circle with a quarter of the radius has a quarter of the length, so that *F* must be four times as large. This is the case for [[$fieldpower]] = 1/([[$n]] + 1) only. At a growing tip these conditions do not hold."
  });

  /** Strains ahead of a crack at the distance r in mm after t hours, and the distance at which they are equal, [[crack-tip-fields:e12]]. */
  const STEEL = (() => { const f = Book.data("foundations").norton["593"]; return { n: f.slope, A: Math.exp(f.intercept), E: 150000, K: 15, top: f.to }; })();
  const elasticStress = r => STEEL.K / Math.sqrt(2 * Math.PI * r / 1000), elasticPart = r => elasticStress(r) / STEEL.E, creepPart = t => r => STEEL.A * elasticStress(r) ** STEEL.n * t;
  const zone = t => 1000 * STEEL.K ** 2 / (2 * Math.PI) * (STEEL.E * STEEL.A * t) ** (2 / (STEEL.n - 1)), LAST = 0.5, TIMES = [0.01, 0.1, 1], hours = v => v < 1 ? String(+v.toPrecision(2)) : v < 1000 ? Book.num(v, v < 10 ? 1 : 0) : Math.round(v).toLocaleString("en-GB");
  /** Equivalent stress of von Mises of three normal stresses. Ahead of the tip, where the elastic field has two equal stresses, it is taken in plane strain. */
  const equivalent = (x, y, z) => Math.sqrt(((x - y) ** 2 + (y - z) ** 2 + (z - x) ** 2) / 2), POISSON = 0.3, strained = equivalent(1, 1, 2 * POISSON);
  Book.figure("creep-zone-growth", {
    alt: "Crack tip with a creep zone that grows with time, and the elastic strain and the creep strain against the distance from the tip", height: w => w < 600 ? 660 : 420,
    controls: { e: { label: "Time after loading [[$t]] in h (logarithmic)", min: -2, max: LAST, step: 0.1, value: 0, show: v => hours(10 ** v) } },
    draw({ e }, g) {
      const t = 10 ** e, H = 236, { w, right, small } = split(g, H), x0 = w * 0.44, y0 = small ? H / 2 : 170, unit = 92; body(g, w, small ? H : 340);
      g.raw(`<circle cx="${x0}" cy="${y0}" r="${(unit * zone(t)).toFixed(1)}" fill="var(--blue)" fill-opacity=".22" stroke="var(--blue)" stroke-width="2"/>`); for (const k of TIMES) g.raw(`<circle cx="${x0}" cy="${y0}" r="${(unit * zone(k)).toFixed(1)}" fill="none" stroke="var(--soft)" stroke-dasharray="3 4"/>`);
      wedge(g, x0, y0, 2, 7); g.text(8, y0 + 26, "crack"); const s = (small ? H : 340) - 22; g.raw(`<path d="M${w - 16 - unit} ${s}h${unit}m0 -4v8m${-unit} -8v8" stroke="var(--ink)" fill="none"/>`); g.text(w - 16 - unit / 2, s - 8, "1 mm", { at: "middle" }); g.dot(x0 + unit * zone(t), y0, { colour: "blue" });
      const a = g.axes({ box: right, x: { from: 0.1, to: 5, log: true, ticks: Book.ticks(0.1, 0.2, 0.5, 1, 2, 5), label: "distance ahead of the tip [[$r]] in mm" }, y: { from: 1e-4, to: 1, log: true, ticks: Book.decades(-4, 0), label: "strain" } });
      a.area([[0.1, 1e-4], [0.1, 1], [zone(t), 1], [zone(t), 1e-4]], { colour: "blue", fade: 0.14 }); for (const k of TIMES) a.curve(creepPart(k), { colour: "soft", width: 1.3, dash: true, points: 400 });
      a.curve(elasticPart, { colour: "ink" }); a.curve(creepPart(t), { colour: "red", width: 3, points: 600 }); a.point(zone(t), elasticPart(zone(t)), { colour: "blue" }); a.label(zone(t), elasticPart(zone(t)), "[[$r]]_{c}", { dx: 9, dy: -8 });
    },
    legend: () => [["line", "ink", "elastic strain [[$sigma]]/[[$E]] of a bar in tension under the stress [[$sigma]]_{yy} ahead of the tip"], ["line", "red", "creep strain [[$norton]] [[$sigma]]^{[[$n]]} [[$t]] of this bar"], ["dot", "blue", "distance [[$r]]_{c} at which both are equal, equation [[:e12]]"], ["area", "blue", "estimated creep zone: the creep strain of this bar is larger than its elastic strain"], ["dash", "soft", "after 0.01, 0.1 and 1 h"]],
    values: ({ e }) => [[`${Book.num(zone(10 ** e), 2)} mm`, "distance [[$r]]_{c}, equation [[:e12]]"], [`${Book.num(zone(10 ** e) * strained ** 2, 2)} mm`, `the same estimate ahead of the tip with the equivalent stress in plane strain, Poisson's ratio [[$nu]] = ${POISSON}`], [Book.num(10 ** (2 / (STEEL.n - 1)), 2), "factor on [[$r]]_{c} for ten times the time, 10^{2/([[$n]] − 1)}"]],
    caption: () => `Calculation for the values of the example below: [[$n]] = ${Book.num(STEEL.n, 2)}, [[$K]] = ${STEEL.K} MPa√m and [[$E]] = 150,000 MPa. The redistribution of the stress is left out, as in the text. Equation [[:e12]] inserts the stress [[$sigma]]_{yy} ahead of the tip in the laws of uniaxial tension. In plane stress the equivalent stress of the elastic field equals [[$sigma]]_{yy} on this line. In plane strain it is ${Book.num(strained, 1)} [[$sigma]]_{yy} for [[$nu]] = ${POISSON}, and the same estimate gives ${Book.num(strained ** 2, 2)} [[$r]]_{c} on this line. The circle is an estimate of the size and not the form of the zone. The longest time is ${Book.num(100 * 10 ** LAST / transition(EXAMPLE), 0)} % of the transition time of the example. At distances below ${Book.num(1000 * (STEEL.K / STEEL.top) ** 2 / (2 * Math.PI), 1)} mm the stress is higher than in the tests from which [[$norton]] and [[$n]] are taken.`
  });
  /** Amplitude of [[crack-tip-fields:e13]] in MJ/(m² h) at the time t in h, and the time of [[crack-tip-fields:e14]], for plane stress. */
  const amplitude = t => STEEL.K ** 2 / ((STEEL.n + 1) * STEEL.E * t), transition = C => STEEL.K ** 2 / ((STEEL.n + 1) * STEEL.E * C), EXAMPLE = 2.6e-6, tenth = v => { const [m, e] = v.toExponential(1).split("e"); return `${m}·10^{${e.replace("-", "−").replace("+", "")}}`; };
  const INITIAL = -5.6;
  Book.figure("transition-time", {
    alt: "Formula for the amplitude of the crack tip field after loading against time, and the constant value of steady creep", height: 410,
    controls: { c: { label: "Steady value [[$Cstar]] in MJ/(m² h) (logarithmic)", min: -7, max: -4.5, step: 0.1, value: INITIAL, show: v => tenth(10 ** v) } },
    draw({ c }, g) {
      const C = 10 ** c, T = transition(C), a = g.axes({ box: [54, 34, g.width - 28, g.height - 50], x: { from: 0.1, to: 1e4, log: true, ticks: [[0.1, "0.1"], [1, "1"], [10, "10"], [100, "100"], [1000, "1,000"], [1e4, "10,000"]], label: "time after loading [[$t]] in h" }, y: { from: 1e-8, to: 1e-2, log: true, ticks: Book.decades(-8, -2), label: "amplitude [[$Ct]] in MJ/(m² h)" } });
      a.area([[T / 5, 1e-8], [T / 5, 1e-2], [Math.min(T * 5, 1e4), 1e-2], [Math.min(T * 5, 1e4), 1e-8]], { colour: "gold", fade: 0.16 }); a.up(T, { colour: "soft" });
      a.curve(amplitude, { to: T / 5, colour: "red", width: 3 }); a.curve(amplitude, { from: T / 5, colour: "red", width: 1.8, dash: true }); a.across(C, { colour: "blue", dash: false, width: 2.5 }); a.point(T, C, { colour: "ink" }); a.label(T, 2.2e-8, "[[$t]]_{T}", { dx: 7 });
    },
    legend: () => [["line", "red", "formula [[:e13]], an approximation for times that are short against [[$t]]_{T}"], ["dash", "red", "continuation of the formula, which does not describe the field"], ["line", "blue", "steady value [[$Cstar]], which the amplitude approaches at long times"], ["dot", "ink", "transition time [[$t]]_{T}, equation [[:e14]]"], ["area", "gold", "times near [[$t]]_{T}, drawn from [[$t]]_{T}/5 to 5 [[$t]]_{T}: neither line holds"]],
    values: ({ c }) => [[`${hours(transition(10 ** c))} h`, "transition time [[$t]]_{T}"], [tenth(amplitude(1)), "formula [[:e13]] after 1 h, in MJ/(m² h)"]],
    caption: () => `Calculation for [[$n]] = ${Book.num(STEEL.n, 2)}, [[$K]] = ${STEEL.K} MPa√m and [[$E]]′ = [[$E]] = 150,000 MPa (plane stress). The initial setting of [[$Cstar]], ${tenth(10 ** INITIAL)}, is close to the value of the example below, ${tenth(EXAMPLE)}. The limits of the gold range are chosen for the picture. The amplitude between the two lines is not calculated here.`
  });

  if (typeof module !== "undefined") module.exports = { curved, curvedExponent, chord, FIRST, errorOf, slopes, TRUE, angular, contour, onEllipse, flow, overCircle, throughCircle, STEEL, elasticPart, creepPart, zone, equivalent, strained, LAST, EXAMPLE, amplitude, transition };
}
