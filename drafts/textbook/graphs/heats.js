// Graphs of [[heats]]
{
  const G = Book.data("heats"), { num, ticks, decades } = Book;
  const law = x => 1e-5 * (Math.exp(x / 28) - 1) + 4e-8 * x * x;                       // a curve whose exponent increases with stress
  const slope = (f, x) => (Math.log(f(x * 1.001)) - Math.log(f(x / 1.001))) / (2 * Math.log(1.001));
  const root = (f, y, lo = 20, hi = 900) => { for (let i = 0; i < 60; i++) { const m = Math.sqrt(lo * hi); f(m) < y ? lo = m : hi = m; } return lo; };

  Book.figure("two-factors", {
    alt: "Creep rate of two heats against stress, displaced upwards or sideways", height: 380,
    choices: { kind: { label: "Kind of factor", options: [["S", "Factor on strength [[$strengthfactor]]"], ["K", "Factor on time [[$timefactor]]"]], value: "S" } },
    controls: { k: { label: "Value of the factor", min: 1, max: 1.8, step: 0.05, value: 1.4, show: (v, s) => s.kind === "S" ? `[[$strengthfactor]] = ${num(v)}` : `[[$timefactor]] = ${num(v ** -6, 3)}` } },
    draw({ kind, k }, g) {
      const B = kind === "S" ? x => law(x / k) : x => law(x) * k ** -6, a = g.axes({ x: { from: 70, to: 400, log: true, ticks: ticks(70, 100, 150, 200, 300, 400), label: "stress [[$sigma]], MPa" }, y: { from: 1e-6, to: 1, log: true, ticks: decades(-6, 0, 2), label: "minimum creep rate [[$minrate]], 1/h" } });
      a.curve(law, { colour: "blue" }); a.curve(B, { colour: "red" });
      const tangent = (f, x, c) => { const n = slope(f, x), y = f(x); a.line([x / 1.28, x * 1.28].map(u => [u, y * (u / x) ** n]), { colour: c, dash: true, width: 1.5 }); a.point(x, y, { colour: c }); a.label(x, y, `[[$n]] = ${num(n, 1)}`, { dx: c === "blue" ? -12 : 12, dy: c === "blue" ? -8 : 18, at: c === "blue" ? "end" : "start" }); };
      const y = 1e-3, xA = root(law, y), xB = kind === "S" ? root(B, y) : xA; tangent(law, xA, "blue"); tangent(B, xB, "red");
      if (k > 1) a.line([[xA, law(xA)], [xB, B(xB)]], { colour: "ink", width: 1.5 });
    },
    legend: ({ kind }) => [["line", "blue", "heat A"], ["line", "red", `heat B, ${kind === "S" ? "stress higher by the factor [[$strengthfactor]] for equal rate" : "rate changed by the factor [[$timefactor]] at equal stress"}`], ["dash", "ink", "slope of the curve at the point, the stress exponent [[$n]]"], ["dot", "ink", `points compared: equal ${kind === "S" ? "creep rate" : "stress"}`]],
    caption: () => "Calculation for an example law, [[$minrate]] = 10^{−5}(e^{[[$sigma]]/28 MPa} − 1) + 4·10^{−8}([[$sigma]]/MPa)^{2} per hour for heat A. It is not fitted to a steel."
  });

  Book.figure("ratio-and-exponent", {
    alt: "Rupture stress of two heats against life and their ratio", height: 360,
    controls: { a: { label: "Exponent of heat A, [[$n]]_{A}", min: 3, max: 16, step: 0.5, value: 6 }, b: { label: "Exponent of heat B, [[$n]]_{B}", min: 3, max: 16, step: 0.5, value: 10 } },
    draw({ a: nA, b: nB }, g) {
      const a = g.axes({ x: { from: 1e2, to: 1e5, log: true, ticks: decades(2, 5), label: "time to rupture [[$tr]], h" }, y: { from: 20, to: 400, log: true, ticks: ticks(20, 50, 100, 200, 400), label: "rupture stress [[$sigma]]_{r}, MPa" } });
      const A = t => 200 * (t / 1e2) ** (-1 / nA), B = t => 260 * (t / 1e2) ** (-1 / nB); a.curve(A, { colour: "blue" }); a.curve(B, { colour: "red" });
      for (const t of [1e2, 1e5]) a.line([[t, A(t)], [t, B(t)]], { colour: "ink", width: 2, dash: true });
    },
    legend: () => [["line", "blue", "heat A"], ["line", "red", "heat B"], ["dash", "ink", "compared stresses at equal life"]],
    values: ({ a, b }) => { const r = t => 1.3 * (t / 1e2) ** (1 / a - 1 / b); return [[num(r(1e2)), "ratio [[$sigma]]_{r,B}/[[$sigma]]_{r,A} at 100 h"], [num(r(1e5)), "the same ratio at 100,000 h"], [num(1 / a - 1 / b, 3), "1/[[$n]]_{A} − 1/[[$n]]_{B}: change of ln([[$sigma]]_{r,B}/[[$sigma]]_{r,A}) for each unit of ln [[$tr]]"]]; },
    caption: () => "Calculation with constant exponents. The rupture stresses at 100 h are set to 200 and 260 MPa."
  });

  const bypass = (S, x) => (x / S) ** 12 + 1e-3 * (x / 100) ** 2;
  Book.figure("no-change", {
    alt: "Two heats without any change of the material whose stress ratio depends on the creep rate", height: 360,
    controls: { S: { label: "Strength of heat B, *S*_{B}, MPa", min: 150, max: 260, step: 5, value: 200 }, y: { label: "Creep rate of the comparison", min: -3.5, max: 2, step: 0.1, value: -2, show: v => `10^{${num(v, 1)}}` } },
    draw({ S, y }, g) {
      const a = g.axes({ x: { from: 40, to: 400, log: true, ticks: ticks(40, 60, 100, 150, 200, 300, 400), label: "stress [[$sigma]], MPa" }, y: { from: 1e-4, to: 1e3, log: true, ticks: decades(-4, 3), label: "creep rate [[$rate]], relative units" } });
      a.curve(x => bypass(150, x), { colour: "blue" }); a.curve(x => bypass(S, x), { colour: "red" }); a.curve(x => 1e-3 * (x / 100) ** 2, { colour: "gold", dash: true, width: 2 });
      const r = 10 ** y, p = root(x => bypass(150, x), r), q = root(x => bypass(S, x), r); a.line([[p, r], [q, r]], { colour: "ink", width: 2 }); a.point(p, r, { colour: "blue" }); a.point(q, r, { colour: "red" });
    },
    legend: () => [["line", "blue", "heat A, strength 150 MPa"], ["line", "red", "heat B, strength *S*_{B}"], ["dash", "gold", "second mechanism, equal in both heats"], ["dot", "ink", "stresses for equal creep rate"]],
    values: ({ S, y }) => { const r = 10 ** y, A = x => bypass(150, x), B = x => bypass(S, x), p = root(A, r), q = root(B, r); return [[num(q / p), "ratio of the stresses for equal rate"], [num(slope(A, p), 1), "exponent [[$n]]_{A} at this rate"], [num(slope(B, q), 1), "exponent [[$n]]_{B} at this rate"]]; },
    caption: () => "Calculation with [[$rate]] = ([[$sigma]]/*S*)^{12} + 10^{−3}([[$sigma]]/100 MPa)^{2}. Nothing in the material changes with time, and yet the ratio of the stresses depends on the rate if *S*_{B} differs from 150 MPa."
  });
}
{
  const G = Book.data("heats"), { num, ticks, decades } = Book, names = [["9Cr, life", "9Cr steels"], ["12Cr, life", "12Cr steels"], ["2.25Cr, life", "2.25Cr steels"], ["304 at 593 °C, rate", "Type 304 steel"]];
  const isRate = g => g.includes("rate"), sub = { strength: "strength", stress: "exponent at equal stress", life: "exponent at equal life" };

  Book.figure("exponents-of-heats", {
    alt: "Stress exponent of each heat against stress or life", height: 410,
    choices: { group: { label: "Group of steels", options: names, value: "9Cr, life" }, axis: { label: "Horizontal axis", options: [["0", "against stress [[$sigma]]"], ["2", "against life [[$tr]] or 1/[[$minrate]]"]], value: "0" } },
    draw({ group, axis }, g) {
      const c = G[group].curves, i = +axis, all = c.heats.flatMap(h => h[i]), lo = Math.min(...all) * 0.9, hi = Math.max(...all) * 1.1, rate = isRate(group);
      const a = g.axes({ x: { from: lo, to: hi, log: true, ticks: i ? decades(Math.ceil(Math.log10(lo)), Math.floor(Math.log10(hi))) : ticks(...[20, 30, 50, 100, 200, 300, 500].filter(v => v > lo && v < hi)), label: i ? (rate ? "1 / minimum creep rate [[$minrate]], h/%" : "time to rupture [[$tr]], h") : "stress [[$sigma]], MPa" }, y: { from: 1.5, to: 45, log: true, ticks: ticks(2, 3, 5, 10, 20, 40), label: rate ? "exponent [[$n]] = ∂ ln [[$minrate]] / ∂ ln [[$sigma]]" : "exponent [[$n]] = −∂ ln [[$tr]] / ∂ ln [[$sigma]]" } });
      const s = G[group].values.strength.length; c.heats.forEach(h => a.line(h[i].map((x, k) => [x, h[1][k]]), { colour: "blue", width: 2, fade: 0.55 })); a.across(3, { colour: "ink" });
    },
    legend: () => [["line", "blue", "one heat, within the range of its own tests"], ["dash", "ink", "[[$n]] = 3, natural creep law"]],
    caption: ({ group }) => `${names.find(n => n[0] === group)[1]} at ${Math.round(G[group].curves.celsius)} °C, ${G[group].curves.heats.length} heats. Slope of the regression for each heat. Parts below [[$n]] = 1.5, where the fitted polynomial is not reliable, are not drawn.`
  });

  Book.figure("left-out", {
    alt: "Estimated against predicted strength or exponent of compositions left out of the regression on composition", height: 400,
    choices: { group: { label: "Group of steels", options: names, value: "9Cr, life" }, what: { label: "Quantity", options: [["strength", "Strength, ln [[$heatstrength]]_{h}"], ["stress", "Exponent at equal stress, [[$heatexponent]]_{h}"], ["life", "Exponent at equal life, [[$heatexponent]]_{h}"]], value: "strength" } },
    draw({ group, what }, g) {
      const v = G[group].values[sub[what]], all = v.flatMap(r => [r[0], r[2]]), lo = Math.min(...all) - 0.05, hi = Math.max(...all) + 0.05, k = hi - lo > 1.2 ? 0.4 : hi - lo > 0.5 ? 0.2 : 0.1, t = Book.range(Math.ceil(lo / k) * k, hi, k).map(x => [x, num(x, 1)]), q = what === "strength" ? "ln [[$heatstrength]]_{h}" : "[[$heatexponent]]_{h}";
      const a = g.axes({ x: { from: lo, to: hi, ticks: t, label: `${q}, predicted from all parameters` }, y: { from: lo, to: hi, ticks: t, label: `${q}, estimated from the tests of the heat` } });
      a.line([[lo, lo], [hi, hi]], { dash: true, width: 1.5 }); v.forEach(r => a.error(r[2], r[0], r[1]).point(r[2], r[0], { size: 5 }));
    },
    legend: () => [["dot", "blue", "one composition, left out of the regression on composition"], ["error", "blue", "± one standard error, where larger than the point"], ["dash", "ink", "predicted value = estimated value"]],
    values: ({ group, what }) => { const p = G[group].predicted[sub[what]], u = G[group].grades[sub[what]]; return [[num(p), "predicted fraction of the mean squared departure, from all parameters"], ...(u ? [[num(u[0]), "from the mean of the other heats of the grade"], [num(u[1]), "from all parameters, whole grade left out. The departure is that from the mean of the other grades"]] : [])]; },
    caption: ({ group }) => `${names.find(n => n[0] === group)[1]}, ${G[group].values.strength.length} compositions. The parameters are composition${isRate(group) ? ", grain size and tensile strength at 593 °C" : " and heat treatment"}. The departure is that from the mean of the other compositions. A fraction of 1 is an exact prediction. 0 or less: no better than this mean. The tests of the composition remain in the fit of the creep curves.`
  });

  const LEVELS = [ // forms of the bars: number of the mark, form, words
    [2, "full", "increase, established"], [1, "area", "increase, criteria met in at least one variant, not established"], [0, "box", "increase, criteria met in no variant"]];
  Book.figure("associations", {
    alt: "Change of strength and exponent for an increase of single parameters", height: w => w < 560 ? 590 : 390,
    choices: { group: { label: "Group of steels", options: names, value: "304 at 593 °C, rate" }, set: { label: "Comparison", options: [["within", "Within the grades"], ["all", "Between all compositions"]], value: "within" } },
    draw({ group, set }, g) {
      const s = (set === "all" && G[group].all) || G[group].within, keys = Object.keys(s).sort((a, b) => s[b].strength[0] - s[a].strength[0]), q = Object.values(sub), pc = (v, x) => 100 * (x === "strength" ? Math.expm1(v) : v), w = g.width, narrow = w < 560, left = narrow ? 0 : 190, part = (w - left) / 3, row = Math.min(100, (g.height - (narrow ? 64 : 56)) / keys.length);
      const top = Math.max(20, ...keys.flatMap(k => q.map(x => Math.abs(pc(s[k][x][0], x))))), scale = (part / 2 - 34) / top, head = ["strength [[$heatstrength]]", "[[$n]], equal stress", isRate(group) ? "[[$n]], equal rate" : "[[$n]], equal life"];
      head.forEach((t, i) => { const x = left + part * (i + 0.5); g.text(x, 16, t, { at: "middle", bold: true }); g.raw(`<path d="M${x} 26V${34 + keys.length * row}" stroke="var(--line)"/>`); });
      keys.forEach((k, j) => { const y = 50 + j * row + (narrow ? 14 : 0); g.text(narrow ? 0 : left - 8, narrow ? y - 16 : y + 5, k, { at: narrow ? "start" : "end" });
        q.forEach((n, i) => { const [v, , l] = s[k][n], p = pc(v, n), x = left + part * (i + 0.5), d = Math.abs(p) * scale, c = `var(--${p < 0 ? "red" : "blue"})`; g.raw(`<rect x="${p < 0 ? x - d : x}" y="${y - 8}" width="${Math.max(d, 0.5)}" height="16" fill="${l ? c : "none"}" fill-opacity="${l === 2 ? 1 : 0.35}" stroke="${c}" stroke-width="1.5"/>`); g.text(p < 0 ? x - d - 4 : x + d + 4, y + 5, `${Math.round(p) > 0 ? "+" : ""}${Math.round(p) ? num(p, 0) : "0"} %`, { at: p < 0 ? "end" : "start", soft: true }); }); });
    },
    legend: ({ group, set }) => (set === "all" && G[group].all ? [["area", "blue", "increase, t value above the limit of the permutation between all compositions in every variant"], ["box", "blue", "increase, t value not above it in every variant"]] : LEVELS.map(([, form, text]) => [form, "blue", text])).concat([["full", "red", "decrease, with the same forms"]]),
    caption: ({ group, set }) => `Change for an increase of the parameter by one standard deviation${set === "all" && G[group].all ? " of the group. This comparison describes the data and is not a test of a single parameter, because the compositions of one grade resemble each other." : `${G[group].all ? " within the grades" : set === "all" ? ". This group is one grade, so that the two comparisons are the same" : ""}. Shown are the parameters that meet the criteria for at least one quantity in at least one variant of the evaluation. The criteria are [[$pvalue]] ≤ 0.05 and an error of prediction that is smaller by at least 5 %. An association is established if [[$pvalue]] ≤ 0.05/15 in every variant.`}`
  });

  Book.figure("heats-argument", {
    alt: "Line of argument from the comparison of exponents to the quantities that differ between heats", height: w => w < 560 ? 560 : 350,
    draw(v, g) {
      const w = g.width, narrow = w < 560, box = (x, y, bw, lines, c = "ink") => { g.raw(`<rect x="${x}" y="${y}" width="${bw}" height="${20 + 20 * lines.length}" fill="var(--bg)" stroke="var(--${c})" stroke-width="2"/>`); lines.forEach((t, i) => g.text(x + bw / 2, y + 24 + 20 * i, t, { at: "middle", halo: false, bold: !i })); };
      if (narrow) {
        box(20, 10, w - 40, ["Two heats, same temperature", "compare the exponents [[$n]]"]); g.arrow(w / 2, 70, w / 2, 100); box(20, 100, w - 40, ["Equal at equal stress", "one factor on time [[$timefactor]]"], "blue"); g.arrow(w / 2, 160, w / 2, 190); g.text(w / 2 + 10, 180, "if not", { soft: true });
        box(20, 190, w - 40, ["Equal at equal life", "one factor on strength [[$strengthfactor]]"], "blue"); g.arrow(w / 2, 250, w / 2, 280); g.text(w / 2 + 10, 270, "if not", { soft: true }); box(20, 280, w - 40, ["Different in both comparisons", "neither factor alone"], "red"); g.arrow(w / 2, 340, w / 2, 370);
        box(20, 370, w - 40, ["Candidates, not distinguished", "both factors together", "strength decreasing with time", "second mechanism", "threshold stress or damage"], "gold");
      } else {
        const b = (w - 60) / 3; box(w / 2 - 150, 10, 300, ["Two heats, same temperature", "compare the exponents [[$n]]"]);
        [[0, ["Equal at equal stress", "one factor on time [[$timefactor]]"], "blue"], [1, ["Equal at equal life", "one factor on strength [[$strengthfactor]]"], "blue"], [2, ["Different in both", "neither factor alone"], "red"]].forEach(([i, t, c]) => { const x = 10 + i * (b + 20); g.arrow(w / 2 + (i - 1) * 90, 70, x + b / 2, 118); box(x, 120, b, t, c); });
        const x = 10 + 2 * (b + 20); g.arrow(x + b / 2, 180, x + b / 2, 208); box(x - 20, 210, b + 20, ["Candidates, not distinguished", "both factors together", "strength decreasing with time", "second mechanism", "threshold stress or damage"], "gold");
      }
    },
    legend: () => [["area", "blue", "one factor is sufficient, proved in [[two-heats]]"], ["area", "red", "found for the lives of 2.25Cr, 9Cr and 12Cr steels and the creep rates of Type 304, under the assumptions named in [[regression]]"], ["area", "gold", "open question"]],
    caption: () => "Line of argument of the chapter. If both heats have the same constant exponent, both factors describe the same difference. In the 2.25Cr, 9Cr and 12Cr groups a test also rejects both factors together, under the same assumptions."
  });
}
{
  const G = Book.data("heats"), { num, ticks, decades } = Book;
  const P = u => -(9 * u + 2.5 * u * u), nP = u => 9 + 5 * u;                          // ln of the life and exponent of the average heat
  Book.figure("heat-constants", {
    alt: "Life of the average heat and of a heat with its own strength and exponent against stress", height: 400,
    controls: { m: { label: "Factor on strength, [[$strengthconstant]]", min: -0.3, max: 0.3, step: 0.02, value: 0.16 }, d: { label: "Departure of the exponent, [[$heatexponent]]", min: -0.3, max: 0.3, step: 0.02, value: 0.2 }, y: { label: "Stress of the average heat [[$sigma]]/[[$sigma]]_{0} at the life compared", min: 0.6, max: 1.5, step: 0.02, value: 0.8 } },
    draw({ m, d, y }, g) {
      const a = g.axes({ x: { from: 0.4, to: 2.2, log: true, ticks: ticks(0.5, 0.7, 1, 1.5, 2), label: "stress [[$sigma]]/[[$sigma]]_{0} (logarithmic)" }, y: { from: 1e-4, to: 1e3, log: true, ticks: decades(-4, 3), label: "life [[$tr]]/[[$averagelife]] (logarithmic)" } });
      const A = s => Math.exp(P(Math.log(s))), B = s => Math.exp(P((1 + d) * (Math.log(s) - m))), t = A(y), s = Math.exp(m + Math.log(y) / (1 + d));
      a.curve(A, { colour: "blue" }); a.curve(B, { colour: "red" }); a.line([[y, t], [s, t]], { colour: "ink", width: 2 }); a.line([[y, t], [y, B(y)]], { colour: "ink", width: 1.5, dash: true });
      a.point(y, t, { colour: "blue" }); a.point(s, t, { colour: "red" }); a.point(y, B(y), { colour: "red", open: true });
    },
    legend: () => [["line", "blue", "average heat, [[$strengthconstant]] = [[$heatexponent]] = 0"], ["line", "red", "heat with the constants [[$strengthconstant]] and [[$heatexponent]]"], ["line", "ink", "equal life, points compared: full"], ["dash", "ink", "equal stress, point compared: open"]],
    values: ({ m, d, y }) => { const u = Math.log(y), n = nP(u), e = (1 + d) * nP((1 + d) * (u - m)); return [[num(Math.exp(m - u * d / (1 + d))), "strength at this life, equation [[:e4]]"], [`${num(n, 1)} and ${num((1 + d) * n, 1)}`, "[[$n]] of the average heat and of the heat at equal life"], [`${num(n, 1)} and ${num(e, 1)}`, "the same at equal stress"]]; },
    caption: () => "Calculation with the example curve [[$commoncurve]]([[$reducedstress]]) = −9[[$reducedstress]] − 2.5[[$reducedstress]]^{2} and [[$timeconstant]] = [[$energyconstant]] = 0. It is not fitted to a steel."
  });

  const groups = [["2.25Cr, life", "2.25Cr"], ["9Cr, life", "9Cr"], ["12Cr, life", "12Cr"], ["304 at 593 °C, rate", "Type 304"]];
  const DESCRIPTIONS = [["factor on strength", "one factor on strength", "[[$strengthconstant]] and [[$energyconstant]]"], ["factor on time", "one factor on time", "[[$timeconstant]] and [[$energyconstant]]"], ["both factors", "both factors", "[[$timeconstant]], [[$strengthconstant]] and [[$energyconstant]]"]];
  Book.figure("exponent-tests", {
    alt: "Observed test quantity of four groups of steels and the limit from simulations", height: 340,
    choices: { description: { label: "Description without [[$heatexponent]]", options: DESCRIPTIONS.map(([k, t]) => [k, t]), value: "both factors" } },
    draw({ description }, g) {
      const all = groups.flatMap(([k]) => Object.values(G[k].tests).flat(2)).filter(v => v > 0), from = 0.8 * Math.min(...all), to = 1.5 * Math.max(...all); // the same axis for all descriptions
      const a = g.axes({ x: { from, to, log: true, ticks: ticks(...[1, 2, 5, 10, 20, 50, 100, 200, 500, 1000].filter(v => v > from && v < to)), label: "test quantity [[$exponenttest]] (no dimension)" }, y: { from: 4.6, to: 0.6, ticks: groups.map((q, i) => [i + 1, q[1]]), label: "group of steels" }, box: [74, 34, g.width - 14, 290] });
      const row = ([r, l], y, colour) => { // value of the data with its number, and its limit
        a.line([[l, y], [r, y]], { colour: "soft", width: 1.5 }); a.point(l, y, { colour: colour === "blue" ? "gold" : colour, open: true });
        a.point(r, y, { colour }); a.label(r, y, num(r, 0), { dx: r < l ? -10 : 10, dy: 5, at: r < l ? "end" : "start" }); if (r < l) a.label(l, y, num(l, 0), { dx: 10, dy: 5 });
      };
      groups.forEach(([k], i) => G[k].tests[description].forEach((x, j) => row(x, i + 1 + 0.35 * j, j ? "red" : "blue")));
    },
    legend: () => [["dot", "blue", "value of the data, with its number"], ["open", "gold", "limit at 1 % from data simulated with [[$heatexponent]] = 0 for all heats"], ["dot", "red", "value of the data with a common curve of one degree more"], ["open", "red", "its limit"]],
    caption: ({ description }) => `Least squares with free constants for each heat: ${DESCRIPTIONS.find(([k]) => k === description)[2]}, without and with [[$heatexponent]]. [[$energyconstant]] is left out for Type 304, which was tested at one temperature. Data: lives of 2.25Cr, 9Cr and 12Cr steels, minimum creep rates of Type 304 steel at 593 °C.`
  });

  Book.figure("power", {
    alt: "Power of the exact test against the standard deviation of the exponents of the heats", height: 360,
    choices: { group: { label: "Group of steels", options: groups, value: "12Cr, life" } },
    draw({ group }, g) {
      const spreads = G[group].power["heat and temperature"]["both factors"].map(([x]) => x), a = g.axes({ x: { from: 0, to: Math.max(...spreads), ticks: ticks(...spreads), label: "standard deviation of the exponents, %" }, y: { from: 0, to: 100, ticks: ticks(0, 25, 50, 75, 100), label: "simulated groups rejected, %" } });
      a.across(50, { colour: "soft" });
      for (const [unit, kinds] of Object.entries(G[group].power)) for (const [f, c] of [["factor on strength", "blue"], ["factor on time", "red"], ["both factors", "gold"]]) {
        const p = kinds[f], free = unit !== "heat" && "heat" in G[group].power;
        a.line(p, { colour: c, width: 2, dash: free }); p.forEach(([x, y]) => a.point(x, y, { colour: c, open: free, size: 5 }));
      }
    },
    legend: ({ group }) => [["line", "blue", "one factor on strength for each heat"], ["line", "red", "one factor on time for each heat"], ["line", "gold", "both factors"], ...("heat" in G[group].power ? [["open", "ink", "open points, dashed lines: a value of each factor for each temperature. Full: one value for all temperatures"]] : []), ["dash", "soft", "50 %, below which the test is said to give no information"]],
    caption: () => `Calculation: fraction of ${G.settings.groups} simulated groups in which the exact test rejects the description at [[$pvalue]] ≤ 0.01. The stresses, temperatures and heats are those of the data, and the scatter is that about a separate curve for each heat, or for each heat and temperature. The exponent of a heat is (1 + [[$heatexponent]]) times that of the average heat at equal reduced stress. 1 + [[$heatexponent]] has a log-normal distribution with the mean 1 and the standard deviation on the axis.`
  });

  // simulated example of the permutation test: 20 compositions, one parameter, fixed sequence of random numbers
  const random = seed => () => { seed = (seed + 0x6D2B79F5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const normal = r => Math.sqrt(-2 * Math.log(1 - r())) * Math.cos(2 * Math.PI * r());
  const tValue = (c, v) => { const n = c.length, mean = a => a.reduce((s, x) => s + x, 0) / n, mc = mean(c), mv = mean(v); let cc = 0, cv = 0, vv = 0; for (let i = 0; i < n; i++) { cc += (c[i] - mc) ** 2; cv += (c[i] - mc) * (v[i] - mv); vv += (v[i] - mv) ** 2; } const b = cv / cc; return b / Math.sqrt((vv - b * cv) / (n - 2) / cc); };
  Book.figure("permutations", {
    alt: "Distribution of the t value after random permutations and the observed t value", height: 360,
    controls: { b: { label: "True effect per standard deviation, in units of the scatter", min: 0, max: 1.5, step: 0.1, value: 0.8 }, s: { label: "Number of the simulated set", min: 1, max: 20, step: 1, value: 1, show: v => v } },
    compute({ b, s }) { const r = random(100 + s), c = Array.from({ length: 20 }, () => normal(r)), v = c.map(x => b * x + normal(r)), t = Math.abs(tValue(c, v)), w = v.slice(), all = []; for (let k = 0; k < 999; k++) { for (let i = w.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [w[i], w[j]] = [w[j], w[i]]; } all.push(Math.abs(tValue(c, w))); } return { t, all }; },
    draw(v, g) {
      const { t, all } = this.compute(v), bins = Array(40).fill(0); all.forEach(x => { bins[Math.min(39, Math.floor(x * 4))]++; }); const top = 240;
      const a = g.axes({ x: { from: 0, to: 10, ticks: ticks(0, 2, 4, 6, 8, 10), label: "size of the t value, |[[$tvalue]]| (no dimension)" }, y: { from: 0, to: top, ticks: ticks(0, 50, 100, 150, 200), label: "number of permutations" } });
      bins.forEach((n, i) => { if (n) g.raw(`<rect x="${a.X(i / 4) + 1}" y="${a.Y(Math.min(n, top))}" width="${a.X(0.25) - a.X(0) - 2}" height="${a.bottom - a.Y(Math.min(n, top))}" fill="var(--${(i + 1) / 4 > t ? "red" : "blue"})" fill-opacity="0.45"/>`); });
      a.line([[t, 0], [t, top]], { colour: "ink", width: 2 });
    },
    legend: () => [["area", "blue", "|[[$tvalue]]| after a permutation, smaller than observed"], ["area", "red", "not smaller than observed (to the width of a bar)"], ["line", "ink", "|[[$tvalue]]| of the data as observed"]],
    values(v) { const { t, all } = this.compute(v), n = all.filter(x => x >= t).length; return [[num(t), "|[[$tvalue]]| of the data"], [n, "of 999 permutations are not smaller"], [num((n + 1) / 1000, 3), "[[$pvalue]], equation [[:e6]]"]]; },
    caption: () => "Simulation with 20 compositions and one parameter, normally distributed values and 999 permutations. These are no data of steels. With the effect 0, a set has [[$pvalue]] ≤ 0.05 with a probability of at most 5 %."
  });
}
