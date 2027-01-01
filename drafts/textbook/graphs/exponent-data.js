// Graphs of sections [[#exponent-data]] and [[#rapid-changes]]. Data: data/exponent-strength-extract.py
{
  const G91 = Book.data("exponent-data-grade91"), AUS = Book.data("exponent-data-austenitic"), SUM = Book.data("exponent-data-summary"), CHG = Book.data("exponent-data-changes");
  const { GAS, KELVIN: K } = Book.data("constants"), { num, decades, ticks, range } = Book;
  const tone = { 538: "violet", 550: "violet", 575: "blue", 593: "blue", 600: "ink", 625: "gold", 649: "gold", 650: "red", 675: "red", 760: "red" };
  const round = (v, d = 2) => num(+v, d);
  const sci = v => { const [a, b] = (+v).toExponential(1).split("e"); return `${a}·10^{${b.replace("-", "−").replace("+", "")}}`; };
  // least squares by the normal equations of scaled columns: coefficients and sum of squares
  function squares(columns, y) {
    const n = columns.length, m = columns.map((a, i) => [...columns.map(b => a.reduce((s, v, k) => s + v * b[k], 0)), a.reduce((s, v, k) => s + v * y[k], 0)]);
    for (let i = 0; i < n; i++) {
      let p = i; for (let j = i; j < n; j++) if (Math.abs(m[j][i]) > Math.abs(m[p][i])) p = j;
      [m[i], m[p]] = [m[p], m[i]];
      for (let j = 0; j < n; j++) if (j !== i) { const f = m[j][i] / m[i][i]; for (let k = i; k <= n; k++) m[j][k] -= f * m[i][k]; }
    }
    const c = m.map((r, i) => r[n] / r[i]);
    return [c, y.reduce((s, v, k) => s + (v - c.reduce((t, q, i) => t + q * columns[i][k], 0)) ** 2, 0)];
  }

  const PRODUCTS = { label: "Product of Grade 91 steel", options: [["tube", "tubes"], ["plate", "plates"], ["pipe", "pipe"]] };
  const WORDS = { tube: "tubes, several heats", plate: "plates, several heats", pipe: "pipe, one heat" };
  const OWN = { i: "(i) constant [[$n]] and [[$Q]]", ii: "(ii) strength proportional to [[$G]]", iii: "(iii) strength with free [[$strengthdrop]]", v: "(v) strength that decreases with the duration" };
  Book.figure("g91-rates", {
    alt: "Minimum creep rate of Grade 91 steel against stress at several temperatures, with fitted lines", height: 440,
    choices: { p: PRODUCTS, d: { label: "Description of the creep rate", options: [["iii", "(iii) free θ"], ["ii", "(ii) θ = θ_{G}"], ["i", "(i) constant [[$n]], [[$Q]]"], ["v", "(v) duration"]] } },
    draw({ p, d }, g) {
      const o = G91[p], a = g.axes({ x: { from: 36, to: 260, log: true, ticks: ticks(40, 60, 100, 150, 250), label: "stress [[$sigma]], MPa" }, y: { from: 1e-8, to: 1e-2, log: true, ticks: decades(-8, -2), label: "minimum creep rate [[$minrate]], 1/h" } });
      for (const [t, q] of Object.entries(o.points)) {
        a.line(o.lines[d][t], { colour: tone[t], width: 2 });
        q.forEach(([s, r]) => a.point(s, r, { colour: tone[t], size: 4.5, title: `${t} °C, ${s} MPa: ${r} 1/h` }));
        const e = o.lines[d][t][0]; a.label(e[0], Math.min(e[1], q[0][1]), `${t} °C`, { dy: 18, dx: g.width < 560 ? 6 : 0, at: g.width < 560 ? "start" : "middle", colour: tone[t] });
      }
    },
    legend: ({ p, d }) => [...Object.keys(G91[p].points).map(t => ["dot", tone[t], `measured at ${t} °C`]), ["line", "soft", `lines: description ${OWN[d]}, fitted to all points together`]],
    values: ({ p, d }) => {
      const o = G91[p], k = { i: 0, ii: 1, iii: 2 }[d];
      return [[d === "v" ? num(o.newer, 0) : round(o.scores[k] - o.scores[2], 0), "AICc of this description minus that of (iii)"], d === "i" ? [`${num(o.n, 1)} and ${num(o.Q, 0)}`, "[[$n]] and [[$Q]] in kJ/mol of description (i)"] : [`${num(o.theta, 0)} (${num(o.range[0], 0)} to ${num(o.range[1], 0)})`, "θ of description (iii) with its 95 % range, kJ/mol"]];
    },
    caption: ({ p }) => `Measured values of Grade 91 ${WORDS[p]}, read from Fig. 15 of [[@kimura-2025()]] with an error of about 3 %. The lines are calculated and end at the lowest and the highest stress tested at each temperature.`
  });

  const flat = p => Object.entries(G91[p].points).flatMap(([t, q]) => q.map(([s, r]) => [+t + K, s, r, t]));
  function scaled(p, theta) { // description (iii) with a given theta
    const d = flat(p), mid = d.reduce((s, v) => s + v[0], 0) / d.length, mean = d.reduce((s, v) => s + Math.log(v[1]), 0) / d.length, e = d.map(v => (1 / v[0] - 1 / mid) / GAS);
    const u = d.map((v, i) => Math.log(v[1]) - mean - theta * e[i]), y = d.map(v => Math.log(v[2]));
    const [c, rest] = squares([e.map(v => 100 * v), ...range(0, G91[p].degree).map(k => u.map(v => v ** k))], y);
    return { mid, rms: Math.sqrt(rest / d.length), points: d.map((v, i) => [Math.exp(u[i] + mean), Math.exp(y[i] - 100 * c[0] * e[i]), v[3]]), line: x => Math.exp(c.slice(1).reduce((s, q, k) => s + q * (Math.log(x) - mean) ** k, 0)), Q: -100 * c[0] };
  }
  Book.figure("g91-scale", {
    alt: "Creep rates of several temperatures on one curve after scaling of the stress with a strength", height: 420,
    controls: { h: { label: "Temperature dependence of the strength, θ in kJ/mol", min: 0, max: 90, step: 1, value: 6 } }, choices: { p: PRODUCTS },
    draw({ p, h }, g) {
      const o = scaled(p, h), x = o.points.map(q => q[0]), lo = Math.min(...x), hi = Math.max(...x), a = g.axes({ x: { from: 25, to: 400, log: true, ticks: ticks(30, 50, 100, 200, 400), label: "reduced stress [[$sigma]] [[$strength]]([[$T]]_{m}) / [[$strength]]([[$T]]), MPa" }, y: { from: 5e-10, to: 1e-1, log: true, ticks: decades(-9, -1, 2), label: "[[$minrate]] exp[([[$Q]]′/[[$R]])(1/[[$T]] − 1/[[$T]]_{m})], 1/h" } });
      a.curve(o.line, { colour: "soft", from: lo, to: hi, width: 2 });
      for (const [u, v, t] of o.points) a.point(u, v, { colour: tone[t], size: 4.5, title: `${t} °C` });
    },
    legend: ({ p }) => [...Object.keys(G91[p].points).map(t => ["dot", tone[t], `tests at ${t} °C`]), ["line", "soft", "common curve *Φ*, fitted for the selected θ"]],
    values: ({ p, h }) => { const o = scaled(p, h), b = scaled(p, G91[p].theta); return [[num(o.rms, 3), "root mean square deviation of ln [[$minrate]] from the curve"], [num(b.rms, 3), `smallest deviation, at θ = ${num(G91[p].theta, 0)} kJ/mol`], [num(o.Q, 0), "fitted [[$Q]]′, kJ/mol"]]; },
    caption: ({ p }) => `Calculated from the measured values of Grade 91 ${WORDS[p]}. [[$strength]]([[$T]]) is the strength, [[$T]]_{m} = ${num(scaled(p, 6).mid, 0)} K the mean temperature of the tests, and [[$Q]]′ is fitted again for every θ. The elastic modulus has θ_{G} = ${num(G91[p].modulus, 1)} kJ/mol. If one strength describes the tests, the points of all temperatures lie on one curve at its θ.`
  });

  const THETA = SUM.theta.filter(r => r[5] !== null).map(r => [r[0].replace("Grade 91, ", "Grade 91 ").replace("316H, heat HEDL2990, ref. 16", "316H, heat HEDL2990") + `, ${r[1]} to ${r[2]} °C`, ...r.slice(4)]);
  Book.figure("theta-ranges", {
    alt: "Ranges of the temperature dependence of a strength for Grade 91 and Type 316H steel", height: 60 + 50 * THETA.length,
    draw(v, g) {
      const a = g.axes({ x: { from: -20, to: 80, ticks: ticks(-20, 0, 20, 40, 60, 80), label: "temperature dependence θ, kJ/mol" }, y: { from: 0, to: THETA.length, label: "material and range of temperature" }, box: [14, 34, g.width - 14, 10 + 50 * THETA.length] });
      THETA.forEach(([n, t, lo, hi, m], i) => {
        const y = THETA.length - i - 0.68, c = i < 3 ? "blue" : "gold";
        a.line([[lo, y], [hi, y]], { colour: c, width: 4 }).point(t, y, { colour: c }); a.line([[m, y - 0.22], [m, y + 0.22]], { colour: "red", width: 3 }); a.label(-19, y, n, { dy: -13, soft: true });
      });
    },
    legend: () => [["dot", "blue", "θ of Grade 91 steel, with the 95 % range as a line"], ["dot", "gold", "θ of Type 316H steel, with the 95 % range"], ["tee", "red", "θ_{G} of the shear modulus at the mean temperature of the tests"]],
    caption: () => "Calculated from measured minimum creep rates with description (iii). Four other evaluations of austenitic steels give no bounded range and are not drawn: 316H heats 55320, USS 373 and C, and alloy A709."
  });

  Book.figure("two-ranges", {
    alt: "Exponent and activation energy of seven materials in a lower and a higher range of stress", height: 400,
    choices: { k: { label: "Material", options: SUM.ranges.map((r, i) => [String(i), r[0].replace(", NIMS", "").replace(", Kloc", "").replace(", Cao", "")]), value: "3" } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 0, to: 16, ticks: ticks(0, 3, 5, 10, 15), label: "stress exponent [[$n]]" }, y: { from: 0, to: 800, ticks: ticks(0, 200, 400, 600, 800), label: "activation energy [[$Q]], kJ/mol" } });
      const draw = (r, c, w) => { a.line([[r[1], r[2]], [r[3], r[4]]], { colour: c, width: w }).point(r[1], r[2], { colour: c, open: true, size: w * 1.7 }).point(r[3], r[4], { colour: c, size: w * 1.9 }); };
      SUM.ranges.forEach((r, i) => i === +k || draw(r, "soft", 1.5));
      const r = SUM.ranges[+k]; if (r[5]) a.line([[r[1], r[2]], [r[3], r[2] + r[5] * (r[3] - r[1])]], { colour: "red", dash: true }); draw(r, "blue", 3);
    },
    legend: ({ k }) => [["open", "blue", "selected material, lower range of stress"], ["dot", "blue", "selected material, higher range of stress"], ...(SUM.ranges[+k][5] ? [["dash", "red", "slope θ_{G}, prediction for one strength proportional to the modulus"]] : []), ["line", "soft", "other materials"]],
    values: ({ k }) => { const r = SUM.ranges[+k]; return [[num((r[4] - r[2]) / (r[3] - r[1]), 0), "Δ[[$Q]]/Δ[[$n]] = ([[$Q]]_{2} − [[$Q]]_{1})/([[$n]]_{2} − [[$n]]_{1}), kJ/mol"], [r[5] ? num(r[5], 0) : "−", r[5] ? "θ_{G} of the modulus, kJ/mol" : "θ_{G} is not evaluated for this alloy"]]; },
    caption: () => "Published values of [[$n]] and [[$Q]] for a lower and a higher range of stress of the same material (compare.py). For Grade 91 they are calculated at 600 °C and at 70 and 160 MPa from the fits of [[@kimura-2025()]]. Standard errors are not given by the sources."
  });

  const HEATS = { label: "Heat of Type 316H steel", options: [["HEDL2990", "heat HEDL2990"], ["C", "heat C"]] };
  Book.figure("h316-rates", {
    alt: "Minimum creep rate of two heats of Type 316H steel against stress", height: 420, choices: { h: HEATS },
    draw({ h }, g) {
      const o = AUS.heats[h], a = g.axes({ x: { from: 55, to: 480, log: true, ticks: ticks(60, 100, 200, 300, 450), label: "stress [[$sigma]], MPa" }, y: { from: 1e-7, to: 1, log: true, ticks: decades(-7, 0), label: "minimum creep rate [[$minrate]], 1/h" } });
      for (const [t, q] of Object.entries(o.points)) {
        const l = o.lines[t]; if (l) { a.line(l.slice(0, 2), { colour: tone[t], width: 2 }); a.label(l[0][0], Math.min(l[0][1], q[0][1]), `${t} °C`, { dy: 19, dx: g.width < 560 ? 4 : 0, at: g.width < 560 ? "start" : "middle", colour: tone[t] }); }
        q.forEach(([s, r]) => a.point(s, r, { colour: tone[t], size: 4.5, title: `${t} °C, ${s} MPa: ${r} 1/h` }));
      }
    },
    legend: ({ h }) => [...Object.entries(AUS.heats[h].lines).map(([t, l]) => ["dot", tone[t], `measured at ${t} °C. Line: power law with [[$n]] = ${num(l[2][0], 1)} ± ${num(l[2][1], 1)}`])],
    caption: ({ h }) => `Measured values, ${h === "C" ? "reference 39 of the data set. Its rates are read in 1/s, which is assumed (see the text)" : "reference 16 of the data set (ORNL)"}. The lines are fitted to the tests at one temperature and end at the lowest and the highest stress tested. ± denotes one standard error.`
  });

  Book.figure("h316-line", {
    alt: "Activation energy against exponent of Type 316H steel, with the line predicted for one strength", height: 420,
    controls: { q: { label: "Activation energy of the rate-controlling process, [[$QD]] in kJ/mol", min: 250, max: 500, step: 2, value: 280 }, h: { label: "Temperature dependence of the strength, θ in kJ/mol", min: 0, max: 60, step: 1, value: 31 } },
    draw({ q, h }, g) {
      const a = g.axes({ x: { from: 3, to: 12.5, ticks: ticks(3, 5, 7, 9, 11), label: "stress exponent [[$n]]" }, y: { from: 200, to: 700, ticks: ticks(200, 300, 400, 500, 600, 700), label: "activation energy [[$Q]], kJ/mol" } });
      a.curve(n => q + h * (n - 3), { colour: "red", width: 3 }); a.point(3, q, { colour: "red", size: 5 });
      for (const r of AUS.pairs) { const c = r[0].startsWith("316H") ? "blue" : "gold"; a.error(r[5], r[7], r[8], { colour: c }); a.line([[r[5] - r[6], r[7]], [r[5] + r[6], r[7]]], { colour: c, width: 2 }); a.point(r[5], r[7], { colour: c, title: `${r[0]}, ${Math.round(r[1])} and ${Math.round(r[2])} °C` }); }
    },
    legend: () => [["dot", "blue", "Type 316H, two heats, pairs of temperatures from 538 to 650 °C"], ["dot", "gold", "alloy A709, 650 to 700 °C"], ["error", "ink", "one standard error of [[$n]] and [[$Q]]"], ["line", "red", "prediction [[$Q]] = [[$QD]] + θ ([[$n]] − 3)"]],
    values: ({ q, h }) => { const d = AUS.pairs.filter(r => r[0].startsWith("316H")).map(r => r[7] - q - h * (r[5] - 3)), m = Math.max(...d.map(Math.abs)); return [[num(m, 0), "largest distance of the four points of Type 316H from the line, kJ/mol"], [num(Math.max(...AUS.pairs.slice(0, 4).map(r => r[8])), 0), "largest standard error of [[$Q]] of these points, kJ/mol"]]; },
    caption: () => "Points: [[$n]] and [[$Q]] in the range of stress common to two neighbouring temperatures (compare.py). Line: one strength and [[$baseexponent]] = 3. Two settings to compare: [[$QD]] = 280 with θ = 31 kJ/mol, and [[$QD]] = 464 with θ = 4 kJ/mol, the value of the modulus."
  });

  const CAST = { 414: "ink", 796: "blue", 807: "red", 845: "gold" };
  Book.figure("casts-304", {
    alt: "Minimum creep rate of four casts of Type 304 steel at 593 °C against stress", height: 400,
    draw(v, g) {
      const a = g.axes({ x: { from: 60, to: 270, log: true, ticks: ticks(70, 100, 150, 200, 250), label: "stress [[$sigma]], MPa" }, y: { from: 1e-9, to: 1e-1, log: true, ticks: decades(-9, -1, 2), label: "minimum creep rate [[$minrate]], 1/h" } });
      for (const [c, q] of Object.entries(AUS.casts)) { a.line(q, { colour: CAST[c], width: 2 }); q.forEach(([s, r]) => a.point(s, r, { colour: CAST[c], size: 5, title: `cast ${c}, ${Math.round(s)} MPa` })); }
    },
    legend: () => Object.entries(AUS.casts).map(([c, q]) => ["dot", CAST[c], `cast ${c}: [[$n]] = ${q.slice(1).map((p, i) => num(Math.log(p[1] / q[i][1]) / Math.log(p[0] / q[i][0]), 1)).join(", ")} between neighbouring stresses`]),
    caption: () => "Measured values of four casts of Type 304 steel as received at 593 °C, the mean of the tests at each stress. The lines connect neighbouring stresses. Their slopes are the exponents given in the legend. The negative value is within the scatter of the tests."
  });

  // --- [[rapid-changes]] -----------------------------------------------------------------------------------
  Book.figure("change-paths", {
    alt: "Creep rate after a rapid change of stress at constant microstructure and after adaptation of the microstructure", height: 400,
    controls: { b: { label: "Sensitivity to the ratio of stress and strength, β", min: 1, max: 12, step: 0.5, value: 7 }, g: { label: "Response of the strength: γ (or η of Theorem 13)", min: 0, max: 1, step: 0.05, value: 0.5 } },
    choices: { w: { label: "Law of the strength", options: [["14", "strength follows [[$sigma]]/[[$strength]]([[$T]])"], ["13", "strength decreases with duration"]] } },
    draw({ b, g: c, w }, g) {
      const ni = 3 + b, n = w === "14" ? 3 + b * (1 - c) : (3 + b) / (1 + b * c), q = 1.25, a = g.axes({ x: { from: 0.75, to: 1.5, log: true, ticks: ticks(0.8, 1, 1.25, 1.5), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 0.05, to: 50, log: true, ticks: decades(-1, 1), label: "creep rate [[$rate]] / [[$rate]]([[$sigma]]_{0})" } });
      a.curve(x => x ** n, { colour: "red", width: 3 }).curve(x => x ** ni, { colour: "blue", width: 3 });
      if (w === "14" && ni - n > 0.6) g.arrow(a.X(q), a.Y(q ** ni) + 9, a.X(q), a.Y(q ** n) - 8, { colour: "ink" });
      a.point(1, 1, { colour: "ink" }).point(q, q ** ni, { colour: "blue" }).point(q, q ** n, { colour: "red" });
      a.label(1, 1, g.width < 560 ? "before" : "state before the change", { dx: -8, dy: -14, at: "end" }); a.label(q, q ** ni, "B", { dx: -12, dy: -8, at: "end", bold: true }); a.label(q, q ** n, "C", { dx: 11, dy: 16, bold: true });
    },
    legend: ({ b, g: c, w }) => [["line", "blue", "constant microstructure, slope [[$rapidexponent]]"], ["line", "red", "minimum creep rate, slope [[$minexponent]]"], ["dot", "blue", "B: after the change, the microstructure is still that of [[$sigma]]_{0}"], ["dot", "red", w === "14" ? "C: the microstructure has adapted to the new stress" : "C: minimum creep rate of a separate test at the higher stress"], ...(w === "14" && b * c > 0.6 ? [["arrow", "ink", "further creep: the strength adapts to the new stress"]] : [])],
    values: ({ b, g: c, w }) => { const ni = 3 + b, n = w === "14" ? 3 + b * (1 - c) : (3 + b) / (1 + b * c); return [[num(ni, 1), "[[$rapidexponent]] = [[$baseexponent]] + β, at constant microstructure"], [num(n, 1), w === "14" ? "[[$minexponent]] = [[$baseexponent]] + β(1 − γ)" : "[[$minexponent]] = ([[$baseexponent]] + β)/(1 + βη)"], [num(1.25 ** (ni - n), 1), "ratio of the creep rates at B and C"]]; },
    caption: ({ g: c, w }) => "Calculated with [[$baseexponent]] = 3 from Theorem 13 or 14. The stress is increased from [[$sigma]]_{0} to 1.25 [[$sigma]]_{0}. The index i denotes constant microstructure, m the minimum creep rate. For γ = 0 or η = 0 the microstructure does not change and both lines coincide. The figure extends the local slopes to finite changes." + (w === "14" || !c ? "" : " In this law the strength only decreases with time. The specimen at B is already weaker than a second specimen at the minimum creep rate C, and further creep does not bring it to C.")
  });

  Book.figure("increment-slopes", {
    alt: "Lowest creep rate of a T91 tube against stress, with the slope after increments of stress at each point", height: 420,
    choices: { t: { label: "Temperature", options: [["665", "665 °C"], ["700", "700 °C"]] } },
    draw({ t }, g) {
      const a = g.axes({ x: { from: 33, to: 125, log: true, ticks: ticks(35, 50, 70, 100), label: "stress [[$sigma]], MPa" }, y: { from: 1e-7, to: 1e-2, log: true, ticks: decades(-7, -2), label: "creep rate [[$rate]], 1/h" } }), o = CHG.lowest[t];
      a.line(o.line, { colour: "red", width: 3 });
      for (const [s, r, n, e] of CHG.specimens[t]) { const k = 1.14, seg = m => [[s / k, r * k ** -m], [s * k, r * k ** m]]; a.area([...seg(n * (1 - e)), ...seg(n * (1 + e)).reverse()], { colour: "blue", fade: 0.14 }); a.line(seg(n), { colour: "blue", width: 2.5 }); a.point(s, r, { colour: "ink", title: `${s} MPa: ${r} 1/h` }); a.label(s, r, num(n, 1), g.width < 560 && s < 65 ? { dx: -10, dy: -8, at: "end", colour: "blue" } : { dx: 12, dy: 16, colour: "blue" }); }
    },
    legend: ({ t }) => [["dot", "ink", "lowest creep rate of one specimen"], ["line", "blue", "slope [[$rapidexponent]] after increments of stress, mean over all strains, with the value"], ["area", "blue", "slopes within one standard error of [[$rapidexponent]]"], ["line", "red", `line through the lowest creep rates, slope [[$minexponent]] = ${num(CHG.lowest[t].nm[0], 1)}`]],
    values: ({ t }) => { const o = CHG.lowest[t]; return [[`${num(o.ni[0], 1)} ± ${num(o.ni[1], 1)}`, "[[$rapidexponent]], geometric mean of the specimens"], [`${num(o.nm[0], 1)} ± ${num(o.nm[1], 1)}`, "[[$minexponent]], exponent of the lowest creep rate"], [num(o.apart, 1), "difference in standard errors"]]; },
    caption: () => "T91 tube of [[@hayakawa-2003()]]. The values of [[$rapidexponent]] and the creep rates are calculated from internal stresses, dislocation densities and mobilities read from Figs. 5, 7 and 8 of the source. The blue lines show a slope and not a range of measurement: the increments were 1 to 10 % of the stress."
  });

  Book.figure("increment-strains", {
    alt: "Exponent after an increment of stress against creep strain", height: 360,
    choices: { t: { label: "Temperature", options: [["665", "665 °C"], ["700", "700 °C"], ["640", "640 °C"]] } },
    draw({ t }, g) {
      const a = g.axes({ x: { from: 0, to: 7.5, ticks: ticks(0, 1, 2, 3, 4, 5, 6, 7), label: "creep strain [[$strain]] at the increment, %" }, y: { from: 0, to: 30, ticks: ticks(0, 5, 10, 15, 20, 25, 30), label: "exponent after the increment, [[$rapidexponent]]" } });
      if (CHG.lowest[t]) a.across(CHG.lowest[t].nm[0], { colour: "red" });
      CHG.specimens[t].forEach(([s, , n, , q], i) => { const c = ["blue", "ink", "gold"][i]; a.line(q, { colour: c, width: 1.2, fade: 0.5 }); q.forEach(p => a.point(...p, { colour: c, size: 5, title: `${s} MPa` })); });
    },
    legend: ({ t }) => [...CHG.specimens[t].map(([s, , n], i) => ["dot", ["blue", "ink", "gold"][i], `specimen at ${s} MPa, geometric mean ${num(n, 1)}`]), ...(CHG.lowest[t] ? [["dash", "red", `[[$minexponent]] = ${num(CHG.lowest[t].nm[0], 1)}, exponent of the lowest creep rate`]] : [])],
    caption: ({ t }) => `Each point is [[$rapidexponent]] = 1/(1 − [[$sigma]]_{int}/[[$sigma]]) from one internal stress [[$sigma]]_{int} read from Fig. 7 of [[@hayakawa-2003()]]. Measured at ${t} °C.${t === "640" ? " At 640 °C only one stress was tested, so that [[$minexponent]] is not known." : ""}`
  });

  const KINDS = [["a", "5,000 h"], ["b", "25,000 h at 593 °C"], ["c", "25,000 h at 649 °C"]];
  Book.figure("exposure-ratio", {
    alt: "Minimum creep rate after exposure without stress divided by that without exposure", height: 420,
    choices: { k: { label: "Duration and temperature of the exposure", options: KINDS } },
    draw({ k }, g) {
      const x = k === "a" ? { from: 460, to: 670, ticks: ticks(482, 538, 593, 649), label: "temperature of the exposure [[$T]]_{a}, °C" } : k === "b" ? { from: 100, to: 170, ticks: ticks(110, 124, 145, 159), label: "stress of the creep test [[$sigma]], MPa" } : { from: 70, to: 110, ticks: ticks(76, 90, 103), label: "stress of the creep test [[$sigma]], MPa" };
      const a = g.axes({ x, y: { from: 0.5, to: 2000, log: true, ticks: [[0.5, "0.5"], [1, "1"], [10, "10"], [100, "100"], [1000, "1000"]], label: "ratio of the creep rates [[$rate]]_{a} / [[$rate]]_{0}" } });
      a.across(1, { colour: "ink", dash: true });
      const rows = CHG.ratios.filter(r => r[2] === (k === "a" ? 5000 : 25000) && (k === "a" ? r[4] < 160 : r[1] === (k === "b" ? 593 : 649))), step = (x.to - x.from) / g.width;
      for (const r of rows) {
        const u = k === "a" ? r[1] : r[4], d = r[0] === "30176" ? 8 : 0;
        if (!d) [[9, "gold"], [10, "violet"]].forEach(([i, c], j) => r[i] && a.line([[u + (16 + 9 * j) * step, r[i][1]], [u + (16 + 9 * j) * step, r[i][0]]], { colour: c, width: 6 }));
        if (r[6] !== r[5]) a.line([[u + d * step, r[5]], [u + d * step, r[6]]], { colour: d ? "red" : "blue", width: 2 }).point(u + d * step, r[6], { colour: d ? "red" : "blue", open: r[8] });
        a.point(u + d * step, r[5], { colour: d ? "red" : "blue", open: r[8], title: `heat ${r[0]}: ${r[5]}` });
      }
    },
    legend: ({ k }) => [["dot", "blue", "measured, heat 30394"], ...(k === "a" ? [] : [["dot", "red", "measured, heat 30176"]]), ...(k === "b" ? [["open", "blue", "upper bound of the measured ratio"]] : []), ["thick", "gold", "calculated with description (v), constants of the pipe, *C* from 2.3 to 0.65 %"], ["thick", "violet", "the same with the constants of the tubes"], ["dash", "ink", "ratio 1: no effect of the exposure"]],
    caption: ({ k }) => (k === "a" ? "Heat 30394 of Grade 91 steel, exposed for 5,000 h without stress and then tested at 593 °C and 159 MPa." : k === "b" ? "Exposure for 25,000 h without stress at 593 °C and creep tests at 593 °C." : "Exposure for 25,000 h without stress at 649 °C and creep tests at 649 °C. Two points joined by a line: two published rates of the same test.") + " Index a: after exposure, 0: without. Measured values from [[@distefano-1986()]] and [[@brinkman-1987()]]. Each ratio consists of single tests. After 25,000 h one of the two rates is interpolated between two stresses. *C* is the product of the minimum creep rate and the time to the minimum."
  });

  Book.figure("exposure-proof", {
    alt: "Graphical solution for the creep rate after a previous exposure", height: 380,
    controls: { t: { label: "Previous exposure *t*_{a}, relative to the duration of the test without exposure", min: 0, max: 5, step: 0.1, value: 1.5 } },
    draw({ t }, g) {
      const f = (L, e) => Math.log(e + Math.exp(-L)), root = e => { let lo = -3, hi = 4; for (let i = 0; i < 60; i++) { const m = (lo + hi) / 2; f(m, e) > m ? lo = m : hi = m; } return lo; }, r = root(t);
      const a = g.axes({ x: { from: -1, to: 2.5, ticks: ticks(-1, 0, 1, 2), label: "assumed value of *L* = ln [[$rate]]" }, y: { from: -1, to: 2.5, ticks: ticks(-1, 0, 1, 2), label: "value *g*(*t*_{a} + *τ*(*L*)) that follows" } });
      a.line([[-1, -1], [2.5, 2.5]], { colour: "ink", width: 1.5 }); a.curve(L => f(L, 0), { colour: "soft", width: 2.5 }).curve(L => f(L, t), { colour: "blue", width: 3 });
      a.line([[0, -1], [0, 0]], { colour: "soft", dash: true, width: 1.5 }).line([[r, -1], [r, r]], { colour: "blue", dash: true, width: 1.5 });
      a.point(0, 0, { colour: "soft" }).point(r, r, { colour: "blue" }); a.label(0, -0.9, "*L*_{0}", { dx: -8, at: "end" }); if (r > 0.25) a.label(r, -0.9, "*L*_{a}", { dx: 8 });
    },
    legend: () => [["line", "soft", "*g*(*τ*(*L*)), without exposure"], ["line", "blue", "*g*(*t*_{a} + *τ*(*L*)), with the previous exposure *t*_{a}"], ["line", "ink", "both values equal"], ["dot", "blue", "creep rate after the exposure, *L*_{a}"]],
    values: ({ t }) => [[num((t + Math.sqrt(t * t + 4)) / 2, 2), "creep rate relative to that without exposure, exp(*L*_{a} − *L*_{0})"]],
    caption: () => "Calculated for *g*(*w*) = ln *w* and *τ*(*L*) = exp(−*L*), the functions of the example in Lean, in units of the test without exposure. Neither curve rises with *L*, and the previous exposure moves the curve upwards. The intersection with the diagonal therefore moves to a higher creep rate."
  });
}
