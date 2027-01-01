// Graphs of the chapter on the stress exponent at a crack tip
{
  // L: logarithm of the rate over the adapted rate; X: logarithm of the stress over that at the start
  const ratio = v => v < 1 ? Book.num(v, v < 0.1 ? 3 : 2) : Book.num(v, v < 10 ? 1 : 0), excess = (P, d, L0) => X => L0 * Math.exp(-P * X) + d / P * (1 - Math.exp(-P * X));
  const CONTROL = { P: { label: "Group [[$group]], adaptation per unit of ln [[$sigma]]", min: -2, max: 2, step: 0.1, value: 0.5, show: v => ratio(10 ** v) }, ni: { label: "Exponent at constant state [[$rapidexponent]]", min: 6, max: 16, step: 1, value: 10 }, nm: { label: "Exponent of the minimum creep rate [[$minexponent]]", min: 3, max: 6, step: 1, value: 5 } };
  Book.figure("exponent-regimes", {
    alt: "Mean stress exponent along the path of a material point against the group Pi, between the exponent at constant state and that of the minimum creep rate", height: 400,
    controls: { ni: CONTROL.ni, nm: CONTROL.nm, q: { label: "Increase of the stress along the path, [[$sigma]]_{1}/[[$sigma]]_{0}", min: 1.2, max: 5, step: 0.1, value: 2 } },
    draw({ ni, nm, q }, g) {
      const X = Math.log(q), high = 10 * (ni - nm), a = g.axes({ x: { from: 0.01, to: 1000, log: true, ticks: g.width < 600 ? [[0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"], [100, "100"], [1000, "1,000"]] : [[0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"], [100, "100"], [1000, "1,000"]], label: "group [[$group]] = [[$adaptation]] [[$rate]] [[$r]] / ([[$fieldpower]] [[$speed]])" }, y: { from: 0, to: 18, ticks: Book.ticks(0, 3, 6, 9, 12, 15, 18), label: "mean exponent ln([[$rate]]_{1}/[[$rate]]_{0}) / ln([[$sigma]]_{1}/[[$sigma]]_{0})" } });
      a.area([[0.01, 0], [0.01, 18], [0.1, 18], [0.1, 0]], { colour: "red", fade: 0.1 }); a.area([[high, 0], [high, 18], [1000, 18], [1000, 0]], { colour: "blue", fade: 0.1 });
      a.across(ni, { colour: "red" }); a.across(nm, { colour: "blue" }); a.curve(P => nm + (ni - nm) * (1 - Math.exp(-P * X)) / (P * X), { colour: "ink", width: 3 });
      a.label(0.0115, ni + 0.6, "[[$rapidexponent]]"); a.label(900, nm - 1.1, "[[$minexponent]]", { at: "end" });
    },
    legend: ({ ni, nm }) => [["line", "ink", "mean exponent for linear adaptation, equation [[adaptation-group:e4]] of [[adaptation-group]], start in the adapted state"], ["dash", "red", `exponent at constant state, [[$rapidexponent]] = ${ni}`], ["dash", "blue", `exponent of the minimum creep rate, [[$minexponent]] = ${nm}`], ["area", "red", "[[$group]] below 0.1"], ["area", "blue", `[[$group]] above 10 ([[$rapidexponent]] − [[$minexponent]]) = ${10 * (ni - nm)}`]],
    values: ({ ni, nm, q }) => [0.1, 1, 10].map(P => [Book.num(nm + (ni - nm) * (1 - Math.exp(-P * Math.log(q))) / (P * Math.log(q)), 1), `mean exponent for [[$group]] = ${P}`]),
    caption: () => "Calculation with invented exponents and a constant [[$group]]. No crack in a steel has been evaluated. [[$adaptation]]: adaptation per unit of creep strain. [[$rate]]: creep rate at the distance [[$r]] from the tip. [[$speed]]: speed of the crack tip. [[$fieldpower]]: power of the stress field [[$sigma]] ∝ [[$r]]^{−[[$fieldpower]]}. Index 0: start of the path, index 1: end."
  });
  Book.figure("crack-path", {
    alt: "A crack tip that moves to the right towards a material point, and the stress on the point against its distance from the tip", height: 430,
    controls: { r: { label: "Distance of the material point from the tip, [[$r]]/[[$r]]_{0}", min: 0.05, max: 1, step: 0.01, value: 0.4 } },
    choices: { f: { label: "Field", options: [["grow", "Growing crack, p = 1/(n − 1)"], ["still", "Stationary crack, p = 1/(n + 1)"]], value: "grow" } },
    draw({ r, f }, g) {
      const w = g.width, left = w < 600 ? 92 : 190, p = f === "grow" ? 1 / 9 : 1 / 11, a = g.axes({ x: { from: 0, to: 1.1, ticks: [[0, "0"], [0.5, "0.5"], [1, "1"]], label: "distance from the crack tip [[$r]] / [[$r]]_{0}" }, y: { from: 0.8, to: 2, ticks: [[1, "1.0"], [1.5, "1.5"], [2, "2.0"]], label: "stress [[$sigma]] / [[$sigma]]_{0}" }, box: [left, 34, w - 14, 220] });
      a.curve(x => x ** -p, { from: 0.0022, points: 600, colour: "red" }); a.point(r, r ** -p, { colour: "blue", size: 7 });
      const y = 345, t = a.X(0), x = a.X(r); g.raw(`<rect x="4" y="290" width="${w - 8}" height="110" fill="var(--wash)" stroke="var(--line)"/><path d="M4 ${y - 9}L${t} ${y}L4 ${y + 9}Z" fill="var(--bg)" stroke="var(--ink)" stroke-width="1.5"/>`);
      g.raw(`<path d="M${x.toFixed(1)} ${(a.Y(r ** -p) + 10).toFixed(1)}V222M${x.toFixed(1)} 272V${y - 8}" stroke="var(--soft)" stroke-dasharray="3 4"/>`);
      g.arrow(t + 4, y - 32, t + 44, y - 32, { colour: "ink", width: 2 }); g.text(t + 50, y - 27, "[[$speed]]"); g.dot(x, y, { colour: "blue", size: 7 });
      g.arrow(t + (x - t) / 2, y + 26, t + 2, y + 26, { colour: "soft", width: 1.3, head: 6 }); g.arrow(t + (x - t) / 2, y + 26, x - 2, y + 26, { colour: "soft", width: 1.3, head: 6 }); g.text(t + (x - t) / 2, y + 46, "[[$r]]", { at: "middle" });
      g.text(10, 306, "crack");
    },
    legend: () => [["dot", "blue", "material point, at the same distance [[$r]] in both parts"], ["line", "red", "stress ahead of the tip, [[$sigma]] ∝ [[$r]]^{−[[$fieldpower]]} with [[$n]] = 10"], ["arrow", "ink", "speed [[$speed]] of the crack tip"]],
    values: ({ r, f }) => { const p = f === "grow" ? 1 / 9 : 1 / 11; return [[Book.num(r ** -p, 2), "stress [[$sigma]]/[[$sigma]]_{0}"], [Book.num(-p * Math.log(r), 2), "increase of ln [[$sigma]] since [[$r]]_{0}"], [Book.num(10 * -p * Math.log(r), 1), "increase of ln [[$rate]] since [[$r]]_{0} if the exponent is 10"]]; },
    caption: () => "Diagram and calculation. Above: stress on the line ahead of the tip. Below: body with the crack. The distance [[$r]]_{0} is any reference distance inside the field. The distance [[$r]] of the material point decreases at the rate [[$speed]] while the tip approaches."
  });
  Book.figure("exponent-path", {
    alt: "Creep rate against stress along the path of a material point, between the line of the adapted rate and the line at constant state", height: 440, controls: { ...CONTROL, L0: { label: "Excess at the start [[$excess]]_{0}", min: 0, max: 2, step: 0.1, value: 0 } },
    draw({ P, ni, nm, L0 }, g) {
      const k = 10 ** P, d = ni - nm, L = excess(k, d, L0), top = 2 * Math.ceil((ni * Math.log10(3) + L0 * Math.LOG10E) / 2), a = g.axes({ x: { from: 1, to: 3, log: true, ticks: Book.ticks(1, 1.5, 2, 2.5, 3), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 1, to: 10 ** top, log: true, ticks: Book.decades(0, top, 2), label: "creep rate [[$rate]] / [[$rate]]_{a}([[$sigma]]_{0})" } });
      const s = Book.range(0, 80).map(i => 3 ** (i / 80)), cap = v => Math.min(v, 10 ** top);
      a.area([...s.map(q => [q, q ** nm]), ...s.slice().reverse().map(q => [q, cap(Math.exp(L0) * q ** ni)])], { colour: "gold", fade: 0.18 });
      a.curve(q => q ** nm, { colour: "blue", dash: true }); a.curve(q => Math.exp(L0) * q ** ni, { colour: "red", dash: true }); a.curve(q => q ** nm * Math.exp(L(Math.log(q))), { colour: "ink", width: 3 }); a.point(1, Math.exp(L0), { colour: "ink" });
    },
    legend: ({ ni, nm }) => [["line", "ink", "creep rate along the path, equation [[:e3]] of [[adaptation-group]]"], ["dash", "blue", `adapted rate [[$rate]]_{a}([[$sigma]]), exponent [[$minexponent]] = ${nm}`], ["dash", "red", `constant state, exponent [[$rapidexponent]] = ${ni}`], ["area", "gold", "range that Theorem A of [[path-theorems]] permits"], ["dot", "ink", "start of the path"]],
    values: ({ P, ni, nm, L0 }) => { const k = 10 ** P, d = ni - nm, L = excess(k, d, L0)(Math.log(3)); return [[Book.num(ni - k * L, 1), "exponent d ln [[$rate]] / d ln [[$sigma]] at [[$sigma]] = 3 [[$sigma]]_{0}"], [Book.num(L, 2), "excess [[$excess]] at [[$sigma]] = 3 [[$sigma]]_{0}"], [Book.num(Math.max(L0, d / k), 2), "upper limit of [[$excess]] in Theorem C"]]; },
    caption: () => "Calculation for the law of linear adaptation, equation [[:e2]] of [[adaptation-group]], with a constant group [[$group]] and invented exponents. [[$rate]]_{a}: adapted creep rate. [[$excess]]: logarithm of the creep rate divided by the adapted rate at the same stress."
  });
  const late = (P, d, k, L0) => { const out = [[0, L0]]; let L = L0, z = L0; for (let i = 1; i <= 800; i++) { const e = 0.0025, f = (u, v) => [d - P * v, k * (u - v)], [a, b] = f(L, z), [c, q] = f(L + a * e / 2, z + b * e / 2); L += c * e; z += q * e; out.push([i * e, L]); } return out; };
  Book.figure("exponent-overshoot", {
    alt: "Excess of the creep rate against the logarithm of the stress for a law that satisfies Theorem A and for a law with delay that violates its conditions", height: 380,
    controls: { k: { label: "Rate *k* of the delayed variable per unit of ln [[$sigma]]", min: 1, max: 40, step: 1, value: 3 } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 0, to: 2, ticks: [[0, "0"], [0.5, "0.5"], [1, "1.0"], [1.5, "1.5"], [2, "2.0"]], label: "ln([[$sigma]]/[[$sigma]]_{0}) along the path" }, y: { from: -1.5, to: 2, ticks: Book.ticks(-1, 0, 1, 2), label: "excess [[$excess]] = ln([[$rate]]/[[$rate]]_{a})" } });
      a.area([[0, 0], [2, 0], [2, -1.5], [0, -1.5]], { colour: "red", fade: 0.1 }); a.across(0, { colour: "blue" }); a.curve(excess(8, 2, 2), { colour: "ink" }); a.line(late(8, 2, k, 2), { colour: "red" });
    },
    legend: () => [["line", "ink", "linear adaptation: all conditions of Theorem A hold"], ["line", "red", "adaptation through a second variable with delay"], ["dash", "blue", "adapted rate, [[$excess]] = 0"], ["area", "red", "creep rate below the adapted rate, which Theorem A excludes under its conditions"]],
    values: ({ k }) => [[Book.num(Math.min(...late(8, 2, k, 2).map(q => q[1])), 2), "lowest excess [[$excess]] of the law with delay"]],
    caption: () => "Calculation with invented values: [[$rapidexponent]] − [[$minexponent]] = 2, [[$group]] = 8, [[$excess]]_{0} = 2. With a slow second variable the creep rate falls below the adapted rate while creep still hardens the material. The condition of Theorem A on creep below the adapted rate then fails, and so does its lower bound."
  });

  // --- The chapter page: two exponents, two fields --------------------------------------------------------------
  const FIELDS = { grow: n => 1 / (n - 1), still: n => 1 / (n + 1) }, FIELD = { label: "Field", options: [["grow", "Growing crack"], ["still", "Stationary crack"]], value: "grow" };
  const fraction = k => [2 ** -k, k ? `1/${2 ** k}` : "1"];
  Book.figure("field-by-exponent", {
    alt: "Stress against the distance from the tip for the field with the exponent at constant state and for that with the exponent of the minimum creep rate", height: 400,
    controls: { ni: CONTROL.ni, nm: { ...CONTROL.nm, min: 4 } }, choices: { f: FIELD },
    draw({ ni, nm, f }, g) {
      const a = g.axes({ x: { from: 1e-4, to: 1, log: true, ticks: Book.decades(-4, 0), label: "distance from the tip [[$r]] / [[$r]]_{0}" }, y: { from: 0.9, to: 30, log: true, ticks: Book.ticks(1, 2, 5, 10, 20), label: "stress [[$sigma]] / [[$sigma]]_{0}" } });
      const of = n => r => r ** -FIELDS[f](n), r = Book.range(0, 40).map(i => 10 ** (-4 + i / 10));
      a.area([...r.map(x => [x, of(ni)(x)]), ...r.reverse().map(x => [x, of(nm)(x)])], { colour: "gold" }); a.curve(of(nm), { colour: "blue" }); a.curve(of(ni), { colour: "red" }); a.point(1, 1, { colour: "ink" });
    },
    legend: ({ ni, nm, f }) => [["line", "blue", `field for [[$n]] = [[$minexponent]] = ${nm}, power [[$fieldpower]] = 1/${f === "grow" ? nm - 1 : nm + 1}`], ["line", "red", `field for [[$n]] = [[$rapidexponent]] = ${ni}, power [[$fieldpower]] = 1/${f === "grow" ? ni - 1 : ni + 1}`], ["area", "gold", "difference that results from the choice of the exponent, for equal stress at [[$r]]_{0}"], ["dot", "ink", "equal stress [[$sigma]]_{0} at the reference distance [[$r]]_{0}"]],
    values: ({ ni, nm, f }) => [[Book.num(1000 ** FIELDS[f](nm), 1), "[[$sigma]]/[[$sigma]]_{0} at [[$r]] = [[$r]]_{0}/1,000 for [[$minexponent]]"], [Book.num(1000 ** FIELDS[f](ni), 1), "[[$sigma]]/[[$sigma]]_{0} at [[$r]] = [[$r]]_{0}/1,000 for [[$rapidexponent]]"]],
    caption: () => "Calculation with the powers of equation [[:e2]] and invented exponents. Each line is the field of a material that has this one exponent at all stresses. The two fields are set equal at [[$r]]_{0}. The field of a material in which the exponent changes along the path is not known."
  });

  // --- [[path-theorems]] ------------------------------------------------------------------------------------------
  /** Corners of a path in k steps: the stress rises at constant state, then creep at constant stress reduces the excess. */
  const staircase = (k, P, ni, nm, L0) => {
    const out = [[0, L0]]; let L = L0;
    for (let i = 1; i <= k; i++) { L += (ni - nm) / k; out.push([i / k, nm * i / k + L]); L *= Math.exp(-P / k); out.push([i / k, nm * i / k + L]); }
    return out;
  };
  const STEPS = { P: 3, ni: 10, nm: 5, L0: 0.5 };
  Book.figure("path-steps", {
    alt: "Path of a material point in the plane of the logarithms of stress and creep rate, divided into steps at constant state and steps at constant stress", height: 430,
    controls: { k: { label: "Number of steps", min: 2, max: 40, step: 1, value: 4 } },
    draw({ k }, g) {
      const { P, ni, nm, L0 } = STEPS, path = x => nm * x + excess(P, ni - nm, L0)(x), corner = staircase(k, P, ni, nm, L0);
      const a = g.axes({ x: { from: 0, to: 1.2, ticks: Book.ticks(0, 0.5, 1), label: "[[$logstress]] = ln([[$sigma]]/[[$sigma]]_{0})" }, y: { from: 0, to: 9, ticks: Book.ticks(0, 2, 4, 6, 8), label: "[[$lograte]], logarithm of the creep rate" } });
      a.curve(x => nm * x, { to: 1.03, colour: "blue", dash: true }); a.curve(path, { to: 1, colour: "ink", width: 6, fade: 0.35 });
      for (let i = 0; i < k; i++) { a.line(corner.slice(2 * i, 2 * i + 2), { colour: "red", width: 2.5 }); a.line(corner.slice(2 * i + 1, 2 * i + 3), { colour: "violet", width: 2.5 }); }
      a.point(0, L0, { colour: "ink" });
      if (k <= 5) { const [p, q] = corner.slice(2, 4); a.label((p[0] + q[0]) / 2, (p[1] + q[1]) / 2, "[[$rapidexponent]] d[[$logstress]]", { dx: -8, dy: -4, at: "end" }); a.label(...q, "[[$creepchange]] d[[$t]]", { dx: -4, dy: -9, at: "middle" }); }
      const x = a.X(1.07), low = a.Y(nm), high = a.Y(path(1)), mid = (low + high) / 2;
      g.raw(`<path d="M${a.X(1) + 3} ${high}H${x + 5}M${a.X(1) + 3} ${low}H${x + 5}" stroke="var(--soft)"/>`); g.arrow(x, mid, x, high + 1, { colour: "ink", width: 1.5, head: 6 }); g.arrow(x, mid, x, low - 1, { colour: "ink", width: 1.5, head: 6 }); g.text(x + 8, mid + 5, "[[$excess]]");
      a.label(0.62, nm * 0.62, "*S*([[$logstress]])", { dx: 12, dy: 16 });
    },
    legend: () => [["line", "red", "the stress increases at constant state: first term of equation [[:e1]], slope [[$rapidexponent]]"], ["line", "violet", "creep at constant stress changes the state: second term of equation [[:e1]], here [[$creepchange]] < 0"], ["thick", "soft", "path on which both occur at the same time"], ["dash", "blue", "adapted rate *S*([[$logstress]])"], ["dot", "ink", "start of the path"], ["arrow", "ink", "excess [[$excess]] = [[$lograte]] − *S*([[$logstress]]) at the end of the path"]],
    values: ({ k }) => { const { P, ni, nm, L0 } = STEPS; return [[Book.num(staircase(k, P, ni, nm, L0).pop()[1] - nm, 2), "excess [[$excess]] at the end of the steps"], [Book.num(excess(P, ni - nm, L0)(1), 2), "excess [[$excess]] at the end of the path"]]; },
    caption: ({ k }) => `Calculation for linear adaptation, a law that [[adaptation-group]] defines, with invented values: [[$rapidexponent]] = ${STEPS.ni}, exponent of the adapted rate ${STEPS.nm}, adaptation group ${STEPS.P}. With ${k} steps each period of creep multiplies the excess by e^{−${STEPS.P}/${k}}, and the stress increases it between these periods. The reference rate is the adapted rate at [[$sigma]]_{0}. With more steps the corners approach the path.`
  });

  /** Function of the lemma with the value m at the end of the interval, and its slope. u is measured in units of the interval. */
  const WAVE = 3 * Math.PI, sample = m => u => m + (0.7 - m) * (1 - u) + 0.28 * Math.sin(WAVE * u), sampleSlope = m => u => m - 0.7 + 0.28 * WAVE * Math.cos(WAVE * u);
  const lastZero = m => { const u = Book.range(0, 2000).map(i => i / 2000).filter(x => sample(m)(x) >= 0); return u[u.length - 1]; };
  Book.figure("lemma-sign", {
    alt: "Two functions that start above zero. One of them falls below zero, and its slope is negative there, which the condition of the lemma excludes", height: 390,
    controls: { m: { label: "Value of the second function at the end, *F*([[$t]])", min: -0.6, max: 0.6, step: 0.05, value: -0.4 } },
    draw({ m }, g) {
      const a = g.axes({ x: { from: 0, to: 1.06, ticks: [[0, "0"], [0.5, "0.5"], [1, "1"]], label: "*u* / [[$t]]" }, y: { from: -0.85, to: 1.1, ticks: [[-0.5, "−0.5"], [0, "0"], [0.5, "0.5"], [1, "1"]], label: "function *F*(*u*)" } });
      a.area([[0, 0], [1.06, 0], [1.06, -0.85], [0, -0.85]], { colour: "red", fade: 0.1 }); a.across(0, { colour: "ink", dash: false, width: 1.2 });
      for (const x of Book.range(0, 4).map(i => 0.05 + 0.13 * i)) g.arrow(a.X(x), a.Y(-0.68), a.X(x) + 20, a.Y(-0.68) - 11, { colour: "soft", width: 1.6, head: 6 });
      a.label(0.03, -0.5, "here the lemma requires *F*′ ≥ 0");
      a.curve(sample(0.35), { to: 1, colour: "blue" });
      const u = Book.range(0, 300).map(i => i / 300), f = sample(m), wrong = x => f(x) < 0 && sampleSlope(m)(x) < 0;
      a.line(u.map(x => [x, f(x)]), { colour: "ink" });
      let run = []; for (const x of [...u, 2]) { if (x <= 1 && wrong(x)) run.push([x, f(x)]); else { a.line(run, { colour: "red", width: 5 }); run = []; } }
      a.point(0, 0.7, { colour: "ink" }); a.point(1, f(1), { colour: m < 0 ? "red" : "ink" });
      if (m < 0) { const z = lastZero(m); a.point(z, 0, { colour: "ink", open: true }); a.label(z, 0, "*u*_{1}", { dx: -9, dy: 19, at: "end" }); }
    },
    legend: ({ m }) => [["line", "blue", "first function: it satisfies the condition and is not negative"], ["line", "ink", "second function"], ...(m < 0 ? [["thick", "red", "part that violates the condition: *F* < 0 and *F*′ < 0"], ["open", "ink", "*u*_{1}, last point with *F* ≥ 0"]] : []), ["area", "red", "region *F* < 0. Only here does the condition on the slope apply"], ["arrow", "soft", "slopes that the condition permits in this region"]],
    values: ({ m }) => [[m < 0 ? "violated" : "satisfied", "condition *F*′ ≥ 0 at every *u* with *F* < 0, second function"], [Book.num(m, 2), "value of the second function at the end"]],
    caption: () => "Calculation for two example functions. Above zero the slope may have any sign. A function that ends below zero has a last point *u*_{1} at which it is not negative. Behind this point it is negative and has to decrease at some point, which the condition excludes."
  });

  /** Case of Theorem A: logarithm of the adapted rate, exponent at constant state between 6.5 and N, and paths with different adaptation. */
  const CASE_A = { S: x => 4 * x + 0.8 * x * x, slope: x => 4 + 1.6 * x, ni: (x, N, phase) => 6.5 + (N - 6.5) * (1 + Math.sin(7 * x + phase)) / 2, end: 1.2, paths: [[0, 0.4], [2, 2], [4, 8], [1, 30]] };
  const pathA = (N, L0, phase, P) => { const x = Book.range(0, 60).map(i => CASE_A.end * i / 60), L = Book.solve((s, [v]) => [CASE_A.ni(s, N, phase) - CASE_A.slope(s) - P * v], [L0], x, { tol: 1e-5 }); return x.map((s, i) => [s, CASE_A.S(s) + L[i][0]]); };
  /** The stress decreases at constant state: integral of the exponent from 0 to x < 0. */
  const unloadA = (N, L0) => x => L0 + 6.5 * x + (N - 6.5) / 2 * (x - (Math.cos(7 * x) - 1) / 7);
  Book.figure("theorem-a-range", {
    alt: "Region between the adapted rate and the line with the highest exponent at constant state, with four paths that stay in it", height: 440,
    controls: { N: { label: "Highest exponent at constant state *N*", min: 7, max: 12, step: 0.5, value: 10 }, L0: { label: "Excess at the start [[$excess]](0)", min: 0, max: 2, step: 0.1, value: 0.6 } },
    choices: { d: { label: "Stress on the path", options: [["up", "Stress increases"], ["down", "Stress decreases"]], value: "up" } },
    draw({ N, L0, d }, g) {
      const up = d === "up", { S, end, paths } = CASE_A, x0 = up ? 0 : -1, x1 = up ? end : 0, y0 = up ? 0 : -13, y1 = up ? 17 : 3;
      const a = g.axes({ x: { from: x0, to: x1, ticks: up ? Book.ticks(0, 0.5, 1) : Book.ticks(-1, -0.5, 0), label: "[[$logstress]] = ln([[$sigma]]/[[$sigma]]_{0})" }, y: { from: y0, to: y1, ticks: up ? Book.ticks(0, 5, 10, 15) : Book.ticks(-10, -5, 0), label: "[[$lograte]], logarithm of the creep rate" } }), high = x => L0 + N * x;
      if (up) { const x = Book.range(0, 40).map(i => end * i / 40); a.area([...x.map(s => [s, S(s)]), ...x.reverse().map(s => [s, high(s)])], { colour: "gold" }); for (const [phase, P] of paths) a.line(pathA(N, L0, phase, P), { colour: "ink", width: 2 }); }
      else a.curve(unloadA(N, L0), { colour: "ink", width: 2 });
      a.curve(S, { colour: "blue", dash: true }); a.curve(high, { colour: "red", dash: true }); a.point(0, L0, { colour: "ink" });
      if (up) { a.label(1.17, 1.2, "excluded: [[$rate]] < [[$rate]]_{a}([[$sigma]])", { at: "end" }); a.label(0.03, 14.6, "excluded: above the upper limit"); } else a.point(-1, unloadA(N, L0)(-1), { colour: "red" });
    },
    legend: ({ N, d }) => [["line", "ink", d === "up" ? "four paths that satisfy the conditions of the theorem: different exponents [[$rapidexponent]]([[$t]]) and a different adaptation" : "path at constant state, [[$creepchange]] = 0, on which the stress decreases"], ["dash", "blue", "lower limit of the theorem: adapted rate, [[$lograte]] = *S*([[$logstress]])"], ["dash", "red", `upper limit of the theorem: start with the exponent *N* = ${N}`], ...(d === "up" ? [["area", "gold", "range that the theorem permits under its conditions"]] : [["dot", "red", "end of the path"]]), ["dot", "ink", "start of the path"]],
    values: ({ N, L0, d }) => { if (d === "up") { const q = CASE_A.paths.map(p => pathA(N, L0, ...p).pop()[1]), x = CASE_A.end; return [[Book.num(CASE_A.S(x), 1), `lower limit of [[$lograte]] at [[$logstress]] = ${x}`], [`${Book.num(Math.min(...q), 1)} to ${Book.num(Math.max(...q), 1)}`, "[[$lograte]] at the end of the four paths"], [Book.num(L0 + N * x, 1), "upper limit"]]; } const y = unloadA(N, L0)(-1); return [[y < CASE_A.S(-1) ? "fails" : "holds", "lower limit at the end of the path"], [y > L0 - N ? "fails" : "holds", "upper limit at the end of the path"]]; },
    caption: ({ d }) => "Calculation with invented values. The reference rate is the adapted rate at the start. " + (d === "up" ? "The exponent of the adapted rate increases from 4 to 5.9 along the path, and [[$rapidexponent]] varies between 6.5 and *N*. Creep reduces a positive excess [[$excess]] in proportion to it, slowly in the upper paths and rapidly in the lower ones." : "The stress decreases, so that a condition of Theorem A fails. The theorem makes no statement here. The case shows that its limits need not hold.")
  });

  /** Theorem B for linear adaptation from the adapted state: G is the product of hardening and creep strain at the end of a path on which
   * ln of the stress increases by X. The hardening is the adaptation times the largest excess, which gives the group P. */
  const CASE_B = { X: 0.7, ni: 10, nm: 5 }, groupB = G => -Math.log(1 - G / (CASE_B.X * (CASE_B.ni - CASE_B.nm))) / CASE_B.X;
  const pathB = G => x => CASE_B.nm * x + excess(groupB(G), CASE_B.ni - CASE_B.nm, 0)(x), lowB = G => x => (CASE_B.ni - G / CASE_B.X) * x;
  Book.figure("theorem-b-loss", {
    alt: "Creep rate along a path, below the line at constant state by at most the product of hardening and creep strain", height: 430,
    controls: { G: { label: "Product [[$hardening]] ([[$strain]] − [[$strain]](0)) at the end of the path", min: 0.05, max: 3, step: 0.05, value: 1.5 } },
    draw({ G }, g) {
      const { X, ni } = CASE_B, a = g.axes({ x: { from: 0, to: 0.8, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8), label: "ln([[$sigma]]/[[$sigma]]_{0})" }, y: { from: 0, to: 8, ticks: Book.ticks(0, 2, 4, 6, 8), label: "ln([[$rate]]/[[$rate]](0))" } });
      a.area([[0, 0], [X, lowB(G)(X)], [X, 0]], { colour: "red", fade: 0.1 });
      a.curve(x => ni * x, { to: X, colour: "red", dash: true }); a.curve(lowB(G), { to: X, colour: "blue" }); a.curve(pathB(G), { to: X, colour: "ink", width: 3 }); a.point(0, 0, { colour: "ink" });
      const x = a.X(X) + 12, high = a.Y(ni * X), low = a.Y(lowB(G)(X)); g.raw(`<path d="M${a.X(X)} ${high}h17M${a.X(X)} ${low}h17" stroke="var(--soft)"/>`);
      if (low - high > 14) { g.arrow(x, (high + low) / 2, x, low - 1, { colour: "ink", width: 1.5, head: 6 }); g.arrow(x, (high + low) / 2, x, high + 1, { colour: "ink", width: 1.5, head: 6 }); }
      g.text(x - 2, high - 10, "[[$hardening]] ([[$strain]] − [[$strain]](0))", { at: "middle" }); a.label(0.68, 0.7, "excluded by Theorem B", { at: "end" });
    },
    legend: () => [["dash", "red", "the same increase of the stress at constant state, exponent [[$n]]_{1} = 10"], ["line", "blue", "lower limit of Theorem B, equation [[:e5]]"], ["line", "ink", "example of a path"], ["area", "red", "creep rates that Theorem B excludes under its conditions"], ["arrow", "ink", "distance of the two straight lines at the end of the path"]],
    values: ({ G }) => [[Book.num(Math.exp(-G), 2), "lower limit divided by the rate at constant state, last factor of equation [[:e5]]"], [Book.num(Math.exp(pathB(G)(CASE_B.X) - CASE_B.ni * CASE_B.X), 2), "the same ratio for the example"]],
    caption: () => "Calculation for linear adaptation, a law that [[adaptation-group]] defines, with a start in the adapted state and invented values: [[$rapidexponent]] = [[$n]]_{1} = 10, exponent of the adapted rate 5. The creep strain is assumed to increase in proportion to ln [[$sigma]]. If the product is much smaller than 1, the two straight lines nearly coincide."
  });

  Book.figure("excess-balance", {
    alt: "Largest increase of the excess by the stress and smallest decrease by creep against the excess. The lines cross at the limit B", height: 390,
    controls: { k: { label: "Ratio [[$stressgain]]/[[$adaptation]]", min: 0.02, max: 0.4, step: 0.02, value: 0.2 }, d: { label: "Difference of the exponents [[$exponentgap]]", min: 1, max: 6, step: 0.5, value: 5 } },
    draw({ k, d }, g) {
      const B = d * k, top = 3, a = g.axes({ x: { from: 0, to: top, ticks: Book.ticks(0, 1, 2, 3), label: "excess [[$excess]]" }, y: { from: 0, to: top, ticks: Book.ticks(0, 1, 2, 3), label: "change of [[$excess]] per creep strain, divided by [[$adaptation]]" } });
      a.area([[B, B], [top, top], [top, B]], { colour: "violet", fade: 0.14 }); a.up(B, { colour: "soft" }); a.across(B, { colour: "red", dash: false, width: 2.5 }); a.curve(x => x, { colour: "violet" }); a.point(B, B, { colour: "ink" });
      for (const part of a.X(top) - a.X(B) > 150 ? [0.5, 0.7, 0.9] : [0.72]) { const x = B + (top - B) * part, p = a.X(x), y = a.Y((B + x) / 2); g.arrow(p + 12, y, p - 12, y, { colour: "violet", width: 2, head: 7 }); }
      a.label(B, top, "[[$excesslimit]]", { dx: 8, dy: 12 });
    },
    legend: () => [["line", "red", "largest increase by the stress, [[$exponentgap]] [[$stressgain]], divided by [[$adaptation]]"], ["line", "violet", "smallest decrease by creep, [[$adaptation]] [[$excess]], divided by [[$adaptation]]"], ["dot", "ink", "both are equal at [[$excess]] = [[$excesslimit]] = [[$exponentgap]] [[$stressgain]]/[[$adaptation]]"], ["area", "violet", "surplus of the decrease above [[$excesslimit]]"], ["arrow", "violet", "above [[$excesslimit]] the excess decreases while the creep strain increases"]],
    values: ({ k, d }) => [[Book.num(d * k, 2), "limit [[$excesslimit]] = [[$exponentgap]] [[$stressgain]]/[[$adaptation]]"], [Book.num(Math.exp(d * k), 2), "factor e^{[[$excesslimit]]} on the adapted rate"]],
    caption: () => "Calculation of the two terms in steps 3 and 4 of the proof, for [[$excesslimit]] = [[$exponentgap]] [[$stressgain]]/[[$adaptation]]. This is the smallest limit that the theorem permits if the excess at the start is not larger. Below [[$excesslimit]] the excess may increase or decrease. Above [[$excesslimit]] the decrease by creep is the larger term, so that an excess that starts below [[$excesslimit]] does not pass this value."
  });

  /** Case of Theorem C: excess against s, the adaptation times the creep strain, with an increase by the stress between 0 and B. */
  const pathC = (B, start, rate, phase) => { const s = Book.range(0, 90).map(i => i / 15), L = Book.solve((x, [v]) => [B * (1 + Math.sin(2 * x + phase)) / 2 - rate * v], [start], s, { tol: 1e-5 }); return s.map((x, i) => [x, L[i][0]]); };
  const limitC = (B, a) => s => B + a * Math.exp(-s), PATHS_C = (B, a) => [[B, B + a, 1.4, 0], [B, B + a / 2, 1, 2], [B, 0, 1, 1]];
  Book.figure("excess-decay", {
    alt: "Excess against the creep strain: a limit that decreases exponentially to B, and three paths below it", height: 400,
    controls: { a: { label: "Part *a* of the excess at the start above [[$excesslimit]]", min: 0, max: 3, step: 0.1, value: 2 }, B: { label: "Limit [[$excesslimit]]", min: 0.1, max: 1, step: 0.1, value: 0.5 } },
    draw({ a: part, B }, g) {
      const a = g.axes({ x: { from: 0, to: 6, ticks: Book.ticks(0, 1, 2, 3, 4, 5, 6), label: "[[$adaptation]] ([[$strain]] − [[$strain]](0))" }, y: { from: 0, to: 4.2, ticks: Book.ticks(0, 1, 2, 3, 4), label: "excess [[$excess]]" } }), f = limitC(B, part), s = Book.range(0, 60).map(i => i / 10);
      a.area([[0, 0], ...s.map(x => [x, f(x)]), [6, 0]], { colour: "gold" }); for (const p of PATHS_C(B, part)) a.line(pathC(...p), { colour: "ink", width: 2 });
      a.across(B, { colour: "blue" }); a.curve(f, { colour: "red", width: 3 }); a.label(5.95, B, "[[$excesslimit]]", { at: "end", dy: -8 });
      if (part > 0.1) { const x = Math.log(part / 0.1); a.point(x, B + 0.1, { colour: "red" }); a.label(x, B + 0.1, "*δ* = 0.1", { dx: 4, dy: -14 }); }
    },
    legend: ({ a }) => [["line", "red", "limit of the excess, equation [[:e7]]"], ["dash", "blue", "[[$excesslimit]], limit of Theorem C"], ["line", "ink", "three paths that satisfy the conditions, with different starts"], ["area", "gold", "range below the limit"], ...(a > 0.1 ? [["dot", "red", "from here on the limit exceeds [[$excesslimit]] by at most *δ* = 0.1"]] : [])],
    values: ({ a, B }) => [[a > 0.1 ? Book.num(Math.log(a / 0.1), 1) : "0", "[[$adaptation]] ([[$strain]] − [[$strain]](0)) that reduces *a* to *δ* = 0.1, ln(*a*/*δ*)"], [Book.num(limitC(B, a)(2), 2), "limit of the excess at [[$adaptation]] ([[$strain]] − [[$strain]](0)) = 2"]],
    caption: () => "Calculation with invented values. On the three paths the stress increases the excess by 0 to [[$excesslimit]] per unit of the horizontal axis, and creep removes at least the part that the condition requires. The path that starts at 0 stays below [[$excesslimit]], as Theorem C states. The range has no lower limit by this theorem. On the drawn paths the conditions of Theorem A hold as well, so that the excess is not negative."
  });

  /** Theorem D with a power law for the creep rate: creep strain per unit of ln of the stress, relative to r = 1. It is a power of r, so that
   * the creep strains of the steps from r to r/2 have the same ratio. */
  const perStress = (n, f) => r => r ** (1 - n * FIELDS[f](n));
  Book.figure("equal-stress-steps", {
    alt: "Material ahead of a crack tip divided at half, a quarter and smaller parts of the distance, and the creep strain per unit of ln stress in each step", height: 500,
    controls: { n: { label: "Stress exponent [[$n]]", min: 5, max: 12, step: 1, value: 10 } }, choices: { f: FIELD },
    draw({ n, f }, g) {
      const w = g.width, left = 54, right = w - 14, tip = left + (w < 600 ? 30 : 90), y = 66, K = 5, place = k => tip + (right - 16 - tip) * 2 ** -k;
      const a = g.axes({ box: [left, 220, right, 450], x: { from: 2 ** -K, to: 1, log: true, ticks: Book.range(0, K).map(fraction), label: "distance [[$r]] / [[$r]]_{0}, each step to half of it" }, y: { from: 0, to: 2.5, ticks: Book.ticks(0, 1, 2), label: "time, creep strain per ln [[$sigma]] / those at [[$r]]_{0}" } });
      g.raw(`<rect x="4" y="14" width="${w - 8}" height="98" fill="var(--wash)" stroke="var(--line)"/><path d="M4 ${y - 8}L${tip} ${y}L4 ${y + 8}Z" fill="var(--bg)" stroke="var(--ink)" stroke-width="1.5"/>`);
      g.text(10, 32, "crack"); g.arrow(tip + 4, y - 24, tip + 40, y - 24, { colour: "ink", width: 2 }); g.text(tip + 46, y - 19, "[[$speed]]");
      for (let k = 0; k <= K; k++) g.raw(`<path d="M${place(k).toFixed(1)} ${y}V112L${a.X(2 ** -k).toFixed(1)} 180M${a.X(2 ** -k).toFixed(1)} 212V${a.bottom}" fill="none" stroke="var(--soft)" stroke-width="1" stroke-dasharray="3 4"/>`);
      g.raw(`<path d="M${tip} ${y}H${place(0)}" stroke="var(--soft)"/>`); for (let k = 1; k <= K; k++) g.raw(`<circle cx="${place(k).toFixed(1)}" cy="${y}" r="3.5" fill="none" stroke="var(--blue)" stroke-width="1.5"/>`); g.dot(place(0), y, { colour: "blue", size: 7 });
      const q = perStress(n, f), r = Book.range(0, 60).map(i => 2 ** (-K * i / 60)); a.area([[2 ** -K, 0], ...r.slice().reverse().map(x => [x, q(x)]), [1, 0]], { colour: "red", fade: 0.14 });
      a.curve(x => x, { colour: "ink" }); a.curve(q, { colour: "red", width: 3 });
    },
    legend: () => [["dot", "blue", "material point at [[$r]]_{0}, and its later places at [[$r]]_{0}/2, [[$r]]_{0}/4 and so on, seen from the tip"], ["line", "ink", "time per unit of ln [[$sigma]], [[$r]]/([[$fieldpower]] [[$speed]])"], ["line", "red", "creep strain per unit of ln [[$sigma]], [[$rate]] [[$r]]/([[$fieldpower]] [[$speed]])"], ["area", "red", "creep strain of a step: whole area below the red line, between two neighbouring dashed lines"], ["dash", "soft", "distances [[$r]]_{0}, [[$r]]_{0}/2, [[$r]]_{0}/4 and so on, in both parts"]],
    values: ({ n, f }) => [[Book.num(FIELDS[f](n) * Math.LN2, 3), "increase of ln [[$sigma]] in each step, [[$fieldpower]] ln 2"], ["1/16", "time of the last step divided by that of the first"], [Book.num(perStress(n, f)(1 / 16), 2), "creep strain of the last step divided by that of the first"]],
    caption: ({ f }) => `Calculation with equation [[:e8]] and [[$fieldpower]] = 1/([[$n]] ${f === "grow" ? "−" : "+"} 1), for a creep rate that is assumed to be proportional to [[$sigma]]^{[[$n]]} with one exponent [[$n]]. The choice of the field sets the power [[$fieldpower]] only, and the tip moves in both cases. Above: body, in a frame that moves with the tip. Below: the same distances with a logarithmic axis. Equal widths are equal increases of ln [[$sigma]]. At a constant speed [[$speed]] the time of a step halves each time. The creep rate increases, so that the creep strain of a step changes much less.`
  });

  // --- [[adaptation-group]] ---------------------------------------------------------------------------------------
  /** The group at the distance r from the tip, relative to r = 1: by [[adaptation-group:e6]] in proportion to 1/stress, by [[adaptation-group:e7]] to the stress. */
  const groupAt = { still: n => r => r ** FIELDS.still(n), grow: n => r => r ** -FIELDS.grow(n) }, LOW = 0.1, HIGH = d => 10 * d;
  Book.figure("group-in-fields", {
    alt: "Group against the distance from the tip in the field of a stationary crack and in the zone at the tip of a growing crack", height: 430,
    controls: { P: { label: "Group [[$group]] at the reference distance [[$r]]_{0}", min: -1.5, max: 2.5, step: 0.1, value: 0, show: v => ratio(10 ** v) }, n: { label: "Stress exponent [[$n]] of the field", min: 4, max: 12, step: 1, value: 5 } },
    draw({ P, n }, g) {
      const a = g.axes({ x: { from: 1e-4, to: 1, log: true, ticks: Book.decades(-4, 0), label: "distance from the tip [[$r]] / [[$r]]_{0}" }, y: { from: 1e-3, to: 1e4, log: true, ticks: Book.decades(-3, 4), label: "group [[$group]]" } }), k = 10 ** P;
      const band = (low, high, colour) => a.area([[1e-4, low], [1e-4, high], [1, high], [1, low]], { colour, fade: 0.12 }); band(1e-3, LOW, "red"); band(HIGH(5), 1e4, "blue");
      a.curve(r => k * groupAt.still(n)(r), { colour: "ink" }); a.curve(r => k * groupAt.grow(n)(r), { colour: "violet" }); a.point(1, k, { colour: "ink" });
      a.label(0.8, 3000, "criterion: [[$minexponent]]", { at: "end" }); a.label(0.8, 0.0022, "criterion: [[$rapidexponent]]", { at: "end" }); a.label(0.8, P > 0.6 && P < 2.3 ? 0.3 : 20, "no exponent", { at: "end" });
    },
    legend: ({ n }) => [["line", "ink", `field of a stationary crack, equation [[:e6]]: [[$group]] ∝ [[$r]]^{1/${n + 1}}`], ["line", "violet", `zone at the tip of a growing crack, equation [[:e7]]: [[$group]] ∝ [[$sigma]] ∝ [[$r]]^{−1/${n - 1}}`], ["area", "blue", `[[$group]] above 10 ([[$rapidexponent]] − [[$minexponent]]) = ${HIGH(5)}`], ["area", "red", "[[$group]] below 0.1"], ["dot", "ink", "value at the reference distance"]],
    values: ({ P, n }) => [[ratio(10 ** P * groupAt.still(n)(1e-3)), "[[$group]] at [[$r]] = [[$r]]_{0}/1,000, stationary crack"], [ratio(10 ** P * groupAt.grow(n)(1e-3)), "[[$group]] at [[$r]] = [[$r]]_{0}/1,000, growing crack"]],
    caption: () => "Calculation with constant [[$adaptation]], [[$Cstar]], [[$speed]] and [[$rateratio]], a power law with one exponent [[$n]], and the assumed difference [[$rapidexponent]] − [[$minexponent]] = 5. Each line is a field of its own. Both are given the same value at [[$r]]_{0} for comparison. The shaded ranges are those of the criterion below. A row of the criterion applies only if the whole path lies in its range and the further conditions of the row hold: linear adaptation, a start near or in the adapted state, and for [[$rapidexponent]] an increase of ln [[$sigma]] by at most 1."
  });

  // --- [[open-tip-exponent]] ---------------------------------------------------------------------------------------
  /** Adaptation that gives the group P at a stress in the zone of equal strain rates, [[adaptation-group:e7]]. Stresses in MPa. */
  const MODULUS = 150000, needed = (P, w) => stress => P * MODULUS / (w * stress), power = v => { const [m, e] = v.toExponential(1).split("e"); return `${m}·10^{${e.replace("+", "").replace("-", "−")}}`; };
  Book.figure("needed-adaptation", {
    alt: "Adaptation against stress with the ranges in which the criterion supports one or the other exponent", height: 430,
    controls: { d: { label: "Difference [[$rapidexponent]] − [[$minexponent]]", min: 1, max: 7, step: 0.5, value: 5 }, w: { label: "Ratio of creep rate and elastic strain rate [[$rateratio]]", min: 0.3, max: 3, step: 0.1, value: 1 } },
    draw({ d, w }, g) {
      const a = g.axes({ box: [54, 34, g.width - 24, g.height - 50], x: { from: 50, to: 1000, log: true, ticks: [...Book.ticks(50, 100, 200, 500), [1000, "1,000"]], label: "stress [[$sigma]] in MPa" }, y: { from: 1, to: 1e7, log: true, ticks: Book.decades(0, 7), label: "adaptation [[$adaptation]] per unit of creep strain" } }), high = needed(HIGH(d), w), low = needed(LOW, w);
      a.area([[50, high(50)], [50, 1e7], [1000, 1e7], [1000, high(1000)]], { colour: "blue", fade: 0.12 }); a.area([[50, 1], [50, low(50)], [1000, low(1000)], [1000, 1]], { colour: "red", fade: 0.12 });
      a.curve(high, { colour: "blue" }); a.curve(low, { colour: "red" }); a.point(150, high(150), { colour: "blue" });
      a.label(58, 2.2e6, "criterion: [[$minexponent]]"); a.label(58, 2.6, "criterion: [[$rapidexponent]]"); a.label(58, 2000, "no exponent");
    },
    legend: ({ d }) => [["line", "blue", `limit of equation [[:e1]]: [[$group]] = 10 ([[$rapidexponent]] − [[$minexponent]]) = ${HIGH(d)}`], ["line", "red", "[[$group]] = 0.1"], ["area", "blue", "range of the criterion for [[$minexponent]]"], ["area", "red", "range of the criterion for [[$rapidexponent]]"], ["dot", "blue", "limit at 150 MPa"]],
    values: ({ d, w }) => [[power(needed(HIGH(d), w)(150)), "limit of [[$adaptation]] for [[$minexponent]] at 150 MPa"], [power(1 / needed(HIGH(d), w)(150)), "creep strain 1/[[$adaptation]] that belongs to it"], [Book.num(needed(LOW, w)(150), 0), "limit of [[$adaptation]] for [[$rapidexponent]] at 150 MPa"]],
    caption: () => "Calculation with [[$group]] = [[$rateratio]] [[$adaptation]] [[$sigma]]/[[$E]] and the assumed modulus [[$E]] = 150,000 MPa, for linear adaptation. The criterion and its further conditions are those of [[adaptation-group]]. It needs the range at every stress of the path. The value of [[$adaptation]] for a steel at these stresses is not known and not shown."
  });
  /** Two power laws that meet at the distance x = 1/q, with the stress 1 at x = 1000. */
  const conjecture = (q, ni, nm) => x => { const edge = 1 / q, outer = r => (r / 1000) ** (-1 / (ni - 1)); return x > edge ? outer(x) : outer(edge) * (x / edge) ** (-1 / (nm - 1)); };
  const NI = 10, NM = 5;
  Book.figure("conjectured-field", {
    alt: "Sketch, not to scale: stress against distance with the conjectured power of the minimum exponent close to the tip, joined to an assumed outer field with the power of the exponent at constant state", height: 420,
    controls: { q: { label: "Size of a grain divided by the radius of the inner field", min: -2, max: 2, step: 0.1, value: -1, show: v => ratio(10 ** v) } },
    draw({ q }, g) {
      const a = g.axes({ x: { from: 1e-3, to: 1e3, log: true, ticks: Book.decades(-3, 3), label: "distance [[$r]] / size of a grain" }, y: { from: 0.8, to: 60, log: true, ticks: Book.ticks(1, 2, 5, 10, 20, 50), label: "stress [[$sigma]], relative to that at the right end" } }), f = conjecture(10 ** q, NI, NM), edge = 10 ** -q;
      a.area([[1e-3, 0.8], [1e-3, 60], [1, 60], [1, 0.8]], { colour: "soft", fade: 0.14 }); a.area([[edge / 3, 0.8], [edge / 3, 60], [edge * 3, 60], [edge * 3, 0.8]].map(([x, y]) => [Math.min(1e3, Math.max(1e-3, x)), y]), { colour: "gold", fade: 0.16 });
      a.curve(f, { from: 1e-3, to: edge, colour: "blue", width: 3 }); a.curve(f, { from: edge, to: 1e3, colour: "red", width: 3 }); a.label(1.4e-3, 1, "smaller than a grain"); a.label(850, 47, "sketch, not to scale", { at: "end" });
    },
    legend: () => [["line", "blue", "inner field, power 1/([[$minexponent]] − 1): the material is adapted"], ["line", "red", "outer field, power 1/([[$rapidexponent]] − 1): constant microstructure"], ["area", "gold", "joint of the two lines. The form, the place and the width of the transition are not known and are not drawn to scale"], ["area", "soft", "distances smaller than a grain, at which the theory of a uniform material does not apply"]],
    values: ({ q }) => [[q >= 0 ? "no" : "yes", "inner field at distances larger than a grain, in this sketch"]],
    caption: () => `Sketch of the conjecture, not to scale. The conjecture is not proved, and the field has not been calculated. Assumed: [[$rapidexponent]] = ${NI}, [[$minexponent]] = ${NM}. The conjecture concerns the inner field only. The outer field is an additional assumption, for a small group at large distances. The two lines are joined at one distance for simplicity. This distance is not known. In the zone of equal strain rates the group increases in proportion to the stress, by equation [[adaptation-group:e7]] of [[adaptation-group]] with constant [[$rateratio]] and [[$adaptation]]. Between the two limits of the criterion, ${LOW} and 10 ([[$rapidexponent]] − [[$minexponent]]) = ${HIGH(NI - NM)}, the stress would have to increase by a factor of ${Book.num(HIGH(NI - NM) / LOW, 0)}, which is far more than in this sketch.`
  });

  if (typeof module !== "undefined") module.exports = { excess, FIELDS, staircase, STEPS, sample, sampleSlope, lastZero, CASE_A, pathA, unloadA, CASE_B, groupB, pathB, lowB, pathC, limitC, PATHS_C, perStress, groupAt, needed, HIGH, LOW, conjecture };
}
