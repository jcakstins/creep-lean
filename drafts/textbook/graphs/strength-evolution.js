// Graphs of [[strength-evolution]]. Data: data/exponent-strength-extract.py
{
  const P92 = Book.data("strength-p92"), RLX = Book.data("strength-relaxation"), CRS = Book.data("strength-crossings");
  const { GAS } = Book.data("constants"), { num, decades, ticks, range } = Book, TEST = { "EFU-1": "blue", "EFU-2": "gold", "EFU-3": "violet", "EFU-4": "red" };
  const sci = v => { const [a, b] = (+v).toExponential(1).split("e"); return `${a}·10^{${b.replace("-", "−").replace("+", "")}}`; };
  const small = g => g.width < 560;
  const at = (q, s) => { for (let i = 1; i < q.length; i++) { const [a, b] = [q[i - 1], q[i]]; if ((a[0] - s) * (b[0] - s) <= 0 && a[0] !== b[0]) { const f = Math.log(s / a[0]) / Math.log(b[0] / a[0]); return a[1] * (b[1] / a[1]) ** f; } } return null; }; // value of a curve at the stress s

  Book.figure("p92-rate-stress", {
    alt: "Creep rate of a P92 pipe at 650 °C against stress in four relaxation tests and in creep tests", height: 440,
    controls: { s: { label: "Stress at which the rates are compared, [[$sigma]] in MPa", min: 45, max: 100, step: 5, value: 60 } },
    draw({ s }, g) {
      const a = g.axes({ x: { from: 35, to: 130, log: true, ticks: ticks(40, 60, 80, 100, 120), label: "stress [[$sigma]], MPa" }, y: { from: 1e-7, to: 1e-2, log: true, ticks: decades(-7, -2), label: "creep rate [[$rate]], 1/h" } });
      a.up(s, { colour: "soft" });
      for (const [k, q] of Object.entries(P92.relaxation)) { a.line(q, { colour: TEST[k], width: 2.5 }); const y = at(q, s); if (y) a.point(s, y, { colour: TEST[k], title: `${k}: ${y.toExponential(1)} 1/h` }); }
      for (const [x, y] of P92.minimum.filter(p => p[0] <= 120)) a.point(x, y, { colour: "ink", open: x < 120 });
    },
    legend: () => [...Object.keys(TEST).map(k => ["line", TEST[k], `relaxation test ${k}`]), ["open", "ink", "lowest rate of a creep test that was interrupted"], ["dot", "ink", "minimum creep rate of a completed creep test"]],
    values: ({ s }) => { const v = Object.values(P92.relaxation).map(q => at(q, s)).filter(Boolean); return [[sci(Math.min(...v)), "lowest rate of the relaxation tests at this stress, 1/h"], [sci(Math.max(...v)), "highest rate at the same stress, 1/h"], [num(Math.max(...v) / Math.min(...v), 0), "ratio of the two"]]; },
    caption: () => "P92 pipe at 650 °C. Relaxation tests: creep rates calculated from the decrease of the stress, which was read from Fig. 4 of [[@khayatzadeh-2017()]], and the stiffness of the test. Creep tests: Table 2 of the source. The relaxation tests start at different stresses, and time increases from right to left along each line. EFU is the designation of the specimens in the source."
  });

  // --- [[state-equation]] -----------------------------------------------------------------------------------
  const E0 = 170000, rel = t => 150 * (1 + 9 * E0 * 1e-6 * 1.5 ** 10 * t / 150) ** (-1 / 9);
  Book.figure("relaxation-strain", {
    alt: "Clamped bar and the change of elastic strain into creep strain during relaxation", height: 470,
    controls: { e: { label: "Time [[$t]] since the start of the relaxation, h (logarithmic)", min: -1, max: 4, step: 0.1, value: 1.5, show: v => 10 ** v < 10 ? num(10 ** v, 1) : num(10 ** v, 0) } },
    draw({ e }, g) {
      const t = 10 ** e, s = rel(t), w = g.width, l = 54, r = w - 14, f = s / 150, full = 150 / E0 * 100;
      g.raw(`<rect x="${l}" y="30" width="${(f * (r - l)).toFixed(1)}" height="30" fill="var(--blue)" fill-opacity=".3" stroke="var(--blue)"/><rect x="${(l + f * (r - l)).toFixed(1)}" y="30" width="${((1 - f) * (r - l)).toFixed(1)}" height="30" fill="var(--red)" fill-opacity=".3" stroke="var(--red)"/>`);
      g.raw(`<path d="M${l} 18V72M${r} 18V72" stroke="var(--ink)" stroke-width="5"/>`);
      g.text(l + 10, 50, "elastic [[$sigma]]/[[$E]]", { colour: "blue" }); if (f < 0.72) g.text(r - 10, 50, "creep [[$strain]]", { at: "end", colour: "red" });
      g.text(l, 92, "total strain is constant", { soft: true });
      const a = g.axes({ box: [l, 150, r, 420], x: { from: 0.1, to: 1e4, log: true, ticks: decades(-1, 4), label: "time [[$t]], h" }, y: { from: 0, to: 0.1, ticks: [[0, "0"], [0.02, "0.02"], [0.04, "0.04"], [0.06, "0.06"], [0.08, "0.08"], [0.1, "0.10"]], label: "strain [[$varepsilon]], %" } });
      const p = range(0, 120).map(i => 10 ** (-1 + 5 * i / 120)).map(x => [x, rel(x) / E0 * 100]);
      a.area([[0.1, 0], ...p, [1e4, 0]], { colour: "blue", fade: 0.25 }); a.area([...p, [1e4, full], [0.1, full]], { colour: "red", fade: 0.25 });
      a.line(p, { colour: "blue", width: 3 }); a.across(full, { colour: "ink", dash: false, width: 2 }); a.up(t, { colour: "ink" }); a.point(t, s / E0 * 100, { colour: "blue" });
    },
    legend: () => [["area", "blue", "elastic strain [[$sigma]]/[[$E]]"], ["area", "red", "creep strain [[$strain]] since the start"], ["line", "ink", "total strain, constant"]],
    values: ({ e }) => { const s = rel(10 ** e), v = 1e-6 * (s / 100) ** 10; return [[num(s, 0), "stress [[$sigma]], MPa"], [sci(v), "creep rate [[$rate]], 1/h"], [sci(-E0 * v), "rate of change of the stress d[[$sigma]]/d[[$t]] = −[[$E]] [[$rate]], MPa/h"]]; },
    caption: () => "Calculated for a bar with [[$E]] = 170,000 MPa, an initial stress of 150 MPa and [[$rate]] = 10^{−6} ([[$sigma]]/100 MPa)^{10} 1/h, without a change of the microstructure. Upper part: the bar between fixed ends. Lower part: shares of the strain."
  });

  Book.figure("relaxation-slope", {
    alt: "Creep rate against stress during relaxation compared with the line of constant microstructure", height: 410,
    controls: { b: { label: "Change of the creep rate with strain in creep, *b*", min: -1500, max: 1500, step: 100, value: -600 }, z: { label: "Elastic follow-up [[$followup]]", min: 1, max: 3, step: 0.1, value: 1 } },
    draw({ b, z }, g) {
      const a = g.axes({ x: { from: 0.5, to: 1.05, log: true, ticks: ticks(0.5, 0.6, 0.7, 0.8, 0.9, 1), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 1e-4, to: 3, log: true, ticks: decades(-4, 0), label: "creep rate [[$rate]] / [[$rate]]_{0}" } }), c = 120 * z / 150000;
      a.curve(x => x ** 10, { colour: "ink", dash: true, width: 2, to: 1 }); a.curve(x => x ** 10 * Math.exp(b * c * (1 - x)), { colour: "blue", width: 3, to: 1 }); a.point(1, 1, { colour: "ink" });
      a.label(1, 1, "start", { dx: -8, dy: -10, at: "end" });
    },
    legend: () => [["line", "blue", "relaxation, slope [[$relaxexponent]]"], ["dash", "ink", "microstructure of the start, slope [[$rapidexponent]] = 10"]],
    values: ({ b, z }) => [[num(10 - z * 120 / 150000 * b, 1), "[[$relaxexponent]] at the start, equation [[:e6]]"], ["10", "[[$rapidexponent]]"], [num(100 * (Math.exp(b * 1e-3) - 1), 0) + " %", "change of the creep rate in creep per 0.1 % strain"]],
    caption: () => "Calculated for a creep rate that changes by the factor exp(*b* [[$strain]]) with the creep strain, [[$sigma]]_{0} = 120 MPa and [[$E]] = 150,000 MPa. Index 0: start. For *b* < 0 (hardening) the rate falls faster than at constant microstructure. Follow-up means that the surrounding structure adds elastic strain, and replaces [[$E]] by [[$E]]/[[$followup]]."
  });

  Book.figure("one-direction", {
    alt: "Creep rate against time at constant stress for one and for two state variables", height: 390,
    controls: { x: { label: "Initial value of the state variable, [[$state]](0)", min: 0, max: 2, step: 0.1, value: 0 } },
    choices: { k: { label: "Number of state variables", options: [["1", "one state variable"], ["2", "two state variables"]] } },
    draw({ x, k }, g) {
      const a = g.axes({ x: { from: 0, to: 6, ticks: ticks(0, 1, 2, 3, 4, 5, 6), label: "time [[$t]] / [[$t]]_{0}" }, y: { from: 0.01, to: 10, log: true, ticks: decades(-2, 1), label: "creep rate [[$rate]] / @_{0}" } });
      const c = k === "2" ? 0.25 : 0, f = t => Math.exp(-2 * (1 + (x - 1) * Math.exp(-t)) + c * t);
      a.curve(t => Math.exp(-2 * (1 + (x - 1) * Math.exp(-t))), { colour: "blue", width: 3 });
      if (c) { a.curve(f, { colour: "red", width: 3 }); if (x < 1 - c / 2) { const m = Math.log(2 * (1 - x) / c); if (m < 6) { a.point(m, f(m), { colour: "red" }); a.label(m, f(m), "minimum", { dy: 24, at: "middle", colour: "red" }); } } }
    },
    legend: ({ k }) => [["line", "blue", "one variable [[$state]]: rises, falls or stays constant"], ...(k === "2" ? [["line", "red", "the same with a second variable *Y* that increases steadily"]] : [])],
    values: ({ x, k }) => [[x < 1 ? "falls" : x > 1 ? "rises" : "constant", "creep rate with one variable"], ...(k === "2" ? [[x < 0.875 && Math.log(8 * (1 - x)) < 6 ? "falls, then rises" : "rises", "creep rate with two variables"]] : [])],
    caption: () => "Calculated at constant stress and temperature for d[[$state]]/d[[$t]] = (1 − [[$state]])/[[$t]]_{0} and [[$rate]] = @_{0} exp(−2[[$state]]), and for two variables with the additional factor exp(*Y*), d*Y*/d[[$t]] = 0.25/[[$t]]_{0}. [[$t]]_{0} and @_{0} are constants. [[$state]] approaches 1 from one side and does not turn."
  });

  Book.figure("stress-increase", {
    alt: "Creep rate after an increase of stress and the bound for a strength that has not decreased", height: 400,
    controls: { n: { label: "Largest stress exponent *N*", min: 3, max: 15, step: 1, value: 10 }, d: { label: "Change of the strength, %", min: -10, max: 10, step: 1, value: -3 }, u: { label: "Increase of the stress, %", min: 1, max: 25, step: 1, value: 10 } },
    draw({ n, d, u }, g) {
      const a = g.axes({ x: { from: 1, to: 1.3, log: true, ticks: ticks(1, 1.05, 1.1, 1.15, 1.2, 1.25, 1.3), label: "stress [[$sigma]] / [[$sigma]]_{1}" }, y: { from: 0.1, to: 100, log: true, ticks: decades(-1, 2), label: "creep rate [[$rate]] / [[$rate]]_{1}" } });
      const q = 1 + u / 100, y = (q / (1 + d / 100)) ** n, p = range(0, 60).map(i => [1.3 ** (i / 60), Math.min(100, 1.3 ** (n * i / 60))]);
      a.area([...p, [1.3, 0.1], [1, 0.1]], { colour: "blue", fade: 0.14 }); a.line(p, { colour: "blue", width: 3 }); a.point(1, 1, { colour: "ink" }); a.point(q, Math.min(99, y), { colour: d < 0 ? "red" : "ink", size: 7 });
    },
    legend: ({ d }) => [["line", "blue", "bound: *N* times the increase of ln [[$sigma]]"], ["area", "blue", "possible if the strength has not decreased"], ["dot", "ink", "state before the increase, index 1"], ["dot", d < 0 ? "red" : "ink", "state after the increase"]],
    values: ({ n, d, u }) => { const q = 1 + u / 100, y = (q / (1 + d / 100)) ** n; return [[num(y, 1), "ratio of the creep rates"], [num(q ** n, 1), "largest ratio without a decrease of the strength"], [d < 0 ? "above the bound" : "within the bound", "position of the state after the increase"]]; },
    caption: () => "Calculated for [[$rate]] proportional to ([[$sigma]]/[[$strength]])^{N} at constant temperature, where [[$strength]] is the strength. In this law the exponent is *N* at every stress. A point above the line shows that the strength has decreased, if the conditions of the theorem hold."
  });

  const soft = (() => { const o = []; let x = 0, e = 0; for (let i = 0; i <= 3000; i++) { o.push([i / 200, e]); x = 1 - Math.exp(-i / 200); e += Math.exp(-2 * x) / 200; } return o; })();
  Book.figure("common-factor", {
    alt: "Creep curves with three values of the common factor D against time and against D times t", height: 390,
    choices: { k: { label: "Horizontal axis", options: [["t", "against [[$t]]"], ["d", "against [[$commonfactor]] [[$t]]"]] } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 0.01, to: 10, log: true, ticks: decades(-2, 1), label: k === "t" ? "time [[$t]], unit [[$t]]_{0}" : "product [[$commonfactor]] [[$t]], unit [[$t]]_{0}" }, y: { from: 0.01, to: 3, log: true, ticks: decades(-2, 0), label: "creep strain [[$strain]] / [[$varepsilon]]_{0}" } });
      for (const [D, c, w] of [[1, "blue", 7], [3, "gold", 4], [10, "red", 1.8]]) a.line(soft.slice(1).map(([t, e]) => [k === "t" ? t / D : t, e]), { colour: c, width: k === "t" ? 3 : w });
    },
    legend: () => [["line", "blue", "[[$commonfactor]] = 1"], ["line", "gold", "[[$commonfactor]] = 3"], ["line", "red", "[[$commonfactor]] = 10"]],
    caption: ({ k }) => `Calculated for d[[$state]]/d[[$t]] = [[$commonfactor]] (1 − [[$state]])/[[$t]]_{0} and [[$rate]] = [[$commonfactor]] ([[$varepsilon]]_{0}/[[$t]]_{0}) exp(−2[[$state]]), with [[$state]](0) = 0. [[$t]]_{0} and [[$varepsilon]]_{0} are constants. ${k === "t" ? "A larger [[$commonfactor]] moves the curve to shorter times by the factor 1/[[$commonfactor]]." : "Against [[$commonfactor]] [[$t]] the three curves coincide. They are drawn with different widths."}`
  });

  // --- [[equal-state]] -----------------------------------------------------------------------------------
  // creep rate A s^10 exp(Y - X): X = 3 (1 - exp(-30 e)) hardens with the creep strain e in %, Y = r t recovers with time; s = stress / initial stress, elastic strain 0.1 %
  const A = 0.01, X = (e, k = 30) => 3 * (1 - Math.exp(-k * e)), dX = (e, k = 30) => 3 * k * Math.exp(-k * e);
  function history(s, r, relax, last, k = 30) { // [time, stress, creep rate, creep strain]
    let t = 0, e = 0; const q = [], s0 = s, v = (e, t) => A * (relax ? s0 - 10 * e : s0) ** 10 * Math.exp(r * t - X(e, k));
    for (let i = 0; i < 20000 && t < last; i++) { const a = v(e, t), d = Math.min(1e-4 / a, 0.02 * t + 0.01), b = v(e + a * d / 2, t + d / 2); q.push([t, relax ? s0 - 10 * e : s0, a, e]); e += b * d; t += d; }
    return q;
  }
  const between = (q, n, v) => { // point of a history at which its column n has the value v, by interpolation of the logarithms
    const i = q.findIndex(p => p[n] <= v); if (i < 1) return null;
    const [a, b] = [q[i - 1], q[i]], f = Math.log(v / a[n]) / Math.log(b[n] / a[n]); return a.map((x, k) => k === n ? v : x > 0 && b[k] > 0 ? x * (b[k] / x) ** f : x + f * (b[k] - x));
  };
  const meet = r => { // first point of the creep test that has the creep rate of the relaxation test at the same stress
    const R = history(1, r, true, 2e4), C = history(0.6, r, false, 2e4), P = between(R, 1, 0.6), S = between(C, 2, P[2]);
    return { R, C, P, S, nr: 10 + 0.06 * dX(P[3]) - 0.06 * r / P[2], method: 10 + 0.06 * (dX(P[3]) - dX(S[3])) };
  };
  const MEET = { 1: meet(0), 2: meet(9e-5) };
  Book.figure("equal-point", {
    alt: "Stress and creep rate against time in a relaxation test and a creep test that pass the same stress and creep rate", height: w => w < 560 ? 660 : 380,
    choices: { k: { label: "State", options: [["1", "one state variable"], ["2", "two state variables"]] } },
    draw({ k }, g) {
      const m = MEET[k], w = g.width, thin = small(g), b1 = thin ? [54, 34, w - 14, 270] : [54, 34, w / 2 - 20, 330], b2 = thin ? [54, 374, w - 14, 610] : [w / 2 + 60, 34, w - 14, 330];
      const x = { from: 10, to: 1e4, log: true, ticks: decades(1, 4), label: "time [[$t]], h" }, P = m.P, S = m.S;
      const a = g.axes({ box: b1, x, y: { from: 0, to: 1, ticks: ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "stress [[$sigma]] / [[$sigma]]_{0}" } }), c = g.axes({ box: b2, x, y: { from: 1e-7, to: 1e-2, log: true, ticks: decades(-7, -2), label: "creep rate [[$rate]], %/h" } });
      for (const [ax, n] of [[a, 1], [c, 2]]) {
        ax.line(m.R.map(q => [q[0], q[n]]), { colour: "blue", width: 3 }); ax.line(m.C.map(q => [q[0], q[n]]), { colour: "red", width: 3 });
        ax.line([[P[0], P[n]], [S[0], P[n]]], { colour: "ink", dash: true, width: 1.5 }); ax.point(P[0], P[n], { colour: "blue" }); ax.point(S[0], S[n], { colour: "red" });
        ax.label(P[0], P[n], "[[$t]]", { dx: -4, dy: 24, at: "end", bold: true }); ax.label(S[0], S[n], "[[$t]]_{c}", { dy: -13, at: "middle", bold: true });
      }
    },
    legend: () => [["line", "blue", "relaxation test, passes the point at the time [[$t]]"], ["line", "red", "creep test, passes it at the time [[$t]]_{c}"], ["dash", "ink", "same stress and same creep rate"]],
    values: ({ k }) => { const m = MEET[k]; return [[num(m.nr, 1), "[[$relaxexponent]] of the relaxation test at [[$t]]"], [num(m.method, 1), "[[$rapidexponent]] from Theorem 8"], ["10.0", "true [[$rapidexponent]] of the law"]]; },
    caption: ({ k }) => `Calculated. The creep rate is proportional to [[$sigma]]^{10} exp(−[[$state]]${k === "2" ? " + *Y*" : ""}), where [[$state]] increases with the creep strain${k === "2" ? " and *Y* increases with time. The two tests have the same creep rate, but different values of [[$state]] and *Y*, and the method gives a wrong exponent." : ". At the two marked times both tests have the same [[$state]]."}`
  });

  const PAIR = { 1: [history(1, 0, true, 3e4, 20), history(0.8, 0, true, 3e4, 20)], 2: [history(1, 5e-4, true, 3e4, 20), history(0.8, 5e-4, true, 3e4, 20)] };
  Book.figure("crossing-model", {
    alt: "Creep rate against stress of two relaxation tests with one and with two state variables", height: 410,
    choices: { k: { label: "State", options: [["2", "two state variables"], ["1", "one state variable"]] } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 0.3, to: 1, log: true, ticks: ticks(0.3, 0.4, 0.5, 0.6, 0.8, 1), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 1e-8, to: 1e-2, log: true, ticks: decades(-8, -2), label: "creep rate [[$rate]], %/h" } }), [p, q] = PAIR[k];
      a.line(p.map(v => [v[1], v[2]]), { colour: "blue", width: 3 }); a.line(q.map(v => [v[1], v[2]]), { colour: "gold", width: 3 });
      const c = crossing(k); if (c) a.point(c[0], c[1], { colour: "ink", size: 7 });
    },
    legend: ({ k }) => [["line", "blue", "initial stress [[$sigma]]_{0}"], ["line", "gold", "initial stress 0.8 [[$sigma]]_{0}"], ...(k === "2" ? [["dot", "ink", "same stress and same creep rate, different slopes [[$relaxexponent]]"]] : [])],
    values: ({ k }) => { const c = crossing(k); return c ? [[num(c[2], 1), "[[$relaxexponent]] at the intersection, initial stress [[$sigma]]_{0}"], [num(c[3], 1), "[[$relaxexponent]] at the intersection, initial stress 0.8 [[$sigma]]_{0}"]] : [["none", "intersection of the two curves"]]; },
    caption: ({ k }) => `Calculated with the laws of the previous figure and other constants. ${k === "1" ? "One variable: the test with the lower initial stress has less creep strain at each stress, and its rate stays higher. The curves do not cross." : "Two variables: the curves cross with different slopes. By Theorem 9 this is not possible with one variable whose values all have different creep rates."}`
  });
  function crossing(k) {
    const [p, q] = PAIR[k], r = k === "2" ? 5e-4 : 0, f = (h, s) => { const i = h.findIndex(v => v[1] <= s); return i < 1 ? null : h[i]; };
    for (let s = 0.78; s > 0.32; s -= 0.001) { const a = f(p, s), b = f(q, s); if (a && b && b[2] <= a[2]) { const n = v => 10 + s * 0.1 * (dX(v[3], 20) - r / v[2]); return [s, a[2], n(a), n(b)]; } } return null;
  }

  Book.figure("two-temperatures", {
    alt: "Relaxation tests at 500 and 550 °C and the effect of a different initial strength on the activation energy", height: 410,
    controls: { d: { label: "Logarithm of the ratio of the strengths, ln([[$strength]]_{1}/[[$strength]]_{2})", min: -0.1, max: 0.1, step: 0.01, value: 0.05 } },
    draw({ d }, g) {
      const a = g.axes({ x: { from: 80, to: 220, log: true, ticks: ticks(80, 100, 120, 150, 200), label: "stress [[$sigma]], MPa" }, y: { from: 1e-10, to: 1e-2, log: true, ticks: decades(-10, -2, 2), label: "creep rate [[$rate]], 1/h" } });
      const hot = s => 1e-6 * (s / 100) ** 10, cold = s => hot(s) * Math.exp(-500 / GAS * (1 / 773.15 - 1 / 823.15)), k = Math.exp(-10 * d);
      a.curve(hot, { colour: "red", width: 3 }); a.curve(cold, { colour: "ink", dash: true, width: 2 }); a.curve(s => cold(s) * k, { colour: "blue", width: 3 });
      g.arrow(a.X(120), a.Y(hot(120)) + 4, a.X(120), a.Y(cold(120) * k) - 4, { colour: "soft", width: 1.5 });
    },
    legend: () => [["line", "red", "relaxation at 550 °C"], ["line", "blue", "relaxation at 500 °C, specimen with the other strength"], ["dash", "ink", "relaxation at 500 °C in the same state"], ["arrow", "soft", "difference from which [[$relaxenergy]] is calculated"]],
    values: ({ d }) => [[num(500 + GAS * 10 * d / (1 / 773.15 - 1 / 823.15), 0), "[[$relaxenergy]] from the two tests, kJ/mol"], ["500", "true [[$rapidenergy]], kJ/mol"]],
    caption: () => "Calculated with [[$rapidexponent]] = 10 and [[$rapidenergy]] = 500 kJ/mol, without a change of the state during the tests. [[$strength]]_{1} and [[$strength]]_{2} are the strengths of the specimens at 500 and 550 °C. ln([[$strength]]_{1}/[[$strength]]_{2}) = 0.05, a difference of about 5 %, changes [[$relaxenergy]] by 53 kJ/mol."
  });

  // --- [[relaxation-data]] -----------------------------------------------------------------------------------
  const SETS = { a: [["EFU-1", "blue"], ["EFU-2", "gold"], ["EFU-3", "violet"], ["EFU-4", "red"]], b: [["JAEA 550 0.1", "blue"], ["JAEA 550 0.2", "gold"], ["JAEA 550 0.3", "violet"], ["JAEA 550 0.4535", "red"]], c: [["JAEA 500 0.15", "blue"], ["JAEA 500 0.2", "gold"], ["JAEA 500 0.3", "violet"]] };
  Book.figure("relaxation-measured", {
    alt: "Measured stress against time in relaxation tests on P92 and Grade 91 steel", height: 420,
    choices: { k: { label: "Steel and temperature", options: [["a", "P92, 650 °C"], ["b", "Grade 91, 550 °C"], ["c", "Grade 91, 500 °C"]] } },
    draw({ k }, g) {
      const top = k === "a" ? 150 : 300, a = g.axes({ x: { from: 5e-4, to: 3000, log: true, ticks: decades(-3, 3), label: "time [[$t]], h" }, y: { from: 0, to: top, ticks: ticks(...range(0, top, top / 6)), label: "stress [[$sigma]], MPa" } });
      for (const [n, c] of SETS[k]) { const q = RLX[n][4]; a.line(q, { colour: c, width: 1.3, fade: 0.55 }); q.forEach(p => a.point(...p, { colour: c, size: 4 })); }
    },
    legend: ({ k }) => SETS[k].map(([n, c]) => ["dot", c, k === "a" ? `${n}, elastic follow-up [[$followup]] = ${num(RLX[n][3], 2)}` : `total strain ${RLX[n][2]} %`]),
    caption: ({ k }) => k === "a" ? "Measured on a P92 pipe, read from Fig. 4 of [[@khayatzadeh-2017()]]. [[$followup]] is the ratio of the creep strain to the decrease of the elastic strain. [[$followup]] = 1: constant total strain. The lines connect the points." : "Measured on Grade 91 steel at constant total strain, read from the relaxation curves of [[@asayama-2007()]]. The lines connect the points."
  });

  const FITS = Book.data("strength-fit");
  /** Stress in the relaxation that passes f.stress at the time f.passes with the rate f.rate and the exponent f.n. */
  const fitted = f => t => f.stress * (1 + (f.n - 1) * f.rate / f.stress * (t - f.passes)) ** (1 / (1 - f.n));
  Book.figure("relaxation-fit", {
    alt: "Fit of a measured relaxation curve near one stress, and the creep rate against stress with the slope of the fit", height: w => w < 560 ? 820 : 430,
    choices: { k: { label: "Test and stress", options: FITS.map((f, i) => [String(i), `${f.test}, ${f.stress} MPa`]) } },
    draw({ k }, g) {
      const f = FITS[k], w = g.width, thin = small(g), b1 = thin ? [54, 34, w - 14, 360] : [54, 34, w / 2 - 26, 380], b2 = thin ? [54, 444, w - 14, 770] : [w / 2 + 54, 34, w - 14, 380];
      const lo = f.stress / f.width, hi = f.stress * f.width, last = Math.max(...f.used.map(p => p[0])), first = Math.min(...f.used.map(p => p[0]));
      const a = g.axes({ box: b1, x: { from: 5e-4, to: 1000, log: true, ticks: decades(-3, 3), label: "time [[$t]], h" }, y: { from: 20, to: 140, ticks: ticks(20, 40, 60, 80, 100, 120, 140), label: "stress [[$sigma]], MPa" } });
      a.area([[5e-4, lo], [1000, lo], [1000, hi], [5e-4, hi]], { colour: "blue", fade: 0.1 }); a.across(f.stress, { colour: "soft" });
      f.others.forEach(p => a.point(...p, { colour: "soft", open: true, size: 3.5 })); a.curve(fitted(f), { colour: "red", width: 3, from: first, to: last }); f.used.forEach(p => a.point(...p, { colour: "blue", size: 4 })); a.point(f.passes, f.stress, { colour: "red", size: 7 });
      const c = g.axes({ box: b2, x: { from: 38, to: 125, log: true, ticks: ticks(40, 50, 60, 80, 100, 120), label: "stress [[$sigma]], MPa" }, y: { from: 1e-7, to: 1e-2, log: true, ticks: decades(-7, -2), label: "creep rate [[$rate]], 1/h" } });
      c.area([[lo, 1e-7], [hi, 1e-7], [hi, 1e-2], [lo, 1e-2]], { colour: "blue", fade: 0.1 }); c.line(P92.relaxation[f.test], { colour: "ink", width: 1.5 }); c.line([lo, hi].map(s => [s, f.rate / f.modulus * (s / f.stress) ** f.n]), { colour: "red", width: 3 }); c.point(f.stress, f.rate / f.modulus, { colour: "red", size: 7 });
    },
    legend: () => [["dot", "blue", "measured points that the fit uses"], ["open", "soft", "measured points outside of the factor 1.3, not used"], ["area", "blue", "stresses within the factor 1.3"], ["line", "red", "solution of equation [[:e2]]. In the right graph its slope is [[$relaxexponent]]"], ["dot", "red", "stress at which [[$relaxexponent]] is determined"], ["dash", "soft", "the same stress"], ["line", "ink", "creep rates from such fits at all stresses"]],
    values: ({ k }) => { const f = FITS[k]; return [[`${num(f.n, 1)} ± ${num(f.error, 1)}`, "[[$relaxexponent]], slope of the red line"], [num(f.rate, 2), `−d[[$sigma]]/d[[$t]] at ${f.stress} MPa, MPa/h`], [sci(f.rate / f.modulus), "creep rate [[$rate]] by equation [[:e1]], 1/h"]]; },
    caption: () => "P92 pipe at 650 °C, calculated from the measured relaxation curves, read from Fig. 4 of [[@khayatzadeh-2017()]]. Left: the record of the stress and the solution of equation [[:e2]] that describes the points near one stress. Right: the same solution as a creep rate, with equation [[:e1]] and the stiffness [[$E]]/[[$followup]] of the test. The exponent changes along the curve, so that it is given with its stress."
  });

  const span = ([a, b], d) => { const [x, y] = [num(a, d), num(b, d)]; return x === y ? x : `${x} to ${y}`; };
  Book.figure("crossing-measured", {
    alt: "Rate of decrease of stress against stress in two relaxation tests on Grade 91 steel at 550 °C", height: 430,
    choices: { k: { label: "Total strains of the two tests", options: [["0", "0.1 % and 0.2 %"], ["1", "0.3 % and 0.4535 %"], ["2", "0.2 % and 0.4535 %"]] } },
    draw({ k }, g) {
      const c = CRS.pairs[k], all = c.tests.flatMap(p => p[1]), lo = Math.min(...all.map(p => p[0])), hi = Math.max(...all.map(p => p[0])), y = all.map(p => p[1]), d0 = Math.floor(Math.log10(Math.min(...y))), d1 = Math.ceil(Math.log10(Math.max(...y))), s = c.middle;
      const a = g.axes({ x: { from: lo * 0.96, to: hi * 1.04, log: true, ticks: ticks(...[70, 80, 100, 120, 140, 160, 200].filter(v => v > lo * 0.96 && v < hi * 1.04)), label: "stress [[$sigma]], MPa" }, y: { from: 10 ** d0, to: 10 ** d1, log: true, ticks: decades(d0, d1), label: "rate of decrease of stress −d[[$sigma]]/d[[$t]], MPa/h" } });
      c.tests.forEach(([, q, r, n], i) => { const col = i ? "gold" : "blue"; q.forEach(p => a.point(...p, { colour: col, size: 4 })); a.line([Math.max(s / 1.15, lo * 0.97), s * 1.15].map(x => [x, r * (x / s) ** n]), { colour: col, width: 3 }); });
      if (c.crossing) a.point(s, c.tests[0][2], { colour: "ink", size: 7 });
    },
    legend: ({ k }) => [...CRS.pairs[k].tests.map((q, i) => ["dot", i ? "gold" : "blue", `total strain ${q[0]} %. Line: slope [[$relaxexponent]] = ${num(q[3], 1)} at ${num(CRS.pairs[k].middle, 0)} MPa`]), ...(CRS.pairs[k].crossing ? [["dot", "ink", "same stress and same rate"]] : [])],
    values: ({ k }) => { const c = CRS.pairs[k]; return [[c.crossing ? span(c.stress, 0) : num(c.middle, 0), c.crossing ? "stress at the common point, MPa" : "stress of the comparison, MPa"], [span(c.n[0], 1), `[[$relaxexponent]], total strain ${c.tests[0][0]} %`], [span(c.n[1], 1), `[[$relaxexponent]], total strain ${c.tests[1][0]} %`], ...(c.crossing ? [[span(c.apart, 1), "difference of the two slopes in standard errors"]] : [[span(c.ratio, 2), "ratio of the rates, 0.4535 % to 0.2 %"]])]; },
    caption: ({ k }) => { const c = CRS.pairs[k], h = i => span(c.hours[i], c.hours[i][1] < 10 ? 1 : 0).replace(/\b(\d)(\d{3})\b/g, "$1,$2"); return `Grade 91 steel, 550 °C, calculated from the curves of [[@asayama-2007()]]. The tests reach this stress after ${h(0)} h and ${h(1)} h. The ranges are those of evaluations with points after ${num(c.start, c.start < 1 ? 1 : 0)} h and within a factor of 1.15 to 1.5 of the stress.${c.crossing ? "" : " The common points of these curves depend on the evaluation."}`; }
  });

  const MARK = P92.states.map((s, i) => [String(i), `${s.test}, ${s.stress} MPa`]);
  Book.figure("p92-states", {
    alt: "Intersection of a relaxation test and a creep test on P92 in the diagram of creep rate against stress", height: 430,
    choices: { k: { label: "Intersection", options: MARK } },
    draw({ k }, g) {
      const s = P92.states[k], q = P92.relaxation[s.test], c = P92.creep[s.stress], f = m => [s.stress / 1.35, s.stress * 1.35].map(x => [x, s.rate * (x / s.stress) ** m]);
      const a = g.axes({ x: { from: 38, to: 125, log: true, ticks: ticks(40, 60, 80, 100, 120), label: "stress [[$sigma]], MPa" }, y: { from: 1e-7, to: 1e-2, log: true, ticks: decades(-7, -2), label: "creep rate [[$rate]], 1/h" } });
      a.area([[s.stress / 1.35, 1 / (1.35 ** (s.ni - s.error))], [s.stress * 1.35, 1.35 ** (s.ni - s.error)], [s.stress * 1.35, 1.35 ** (s.ni + s.error)], [s.stress / 1.35, 1 / 1.35 ** (s.ni + s.error)]].map(([x, y]) => [x, y * s.rate]), { colour: "gold", fade: 0.3 });
      a.line(q, { colour: "blue", width: 2.5 }); a.line([[s.stress, c[0]], [s.stress, c[1]]], { colour: "red", width: 4 }); a.line(f(s.ni), { colour: "ink", dash: true, width: 2 }); a.point(s.stress, s.rate, { colour: "ink", size: 7 });
    },
    legend: ({ k }) => [["line", "blue", `relaxation test ${P92.states[k].test}`], ["line", "red", "creep test at constant load, from its first rates to the lowest rate"], ["dot", "ink", "same stress and same creep rate"], ["dash", "ink", "slope [[$rapidexponent]] from Theorem 8"], ["area", "gold", "one standard error of [[$rapidexponent]]"]],
    values: ({ k }) => { const s = P92.states[k]; return [[num(s.nr, 1), "[[$relaxexponent]] of the relaxation test"], [`${num(s.ni, 1)} ± ${num(s.error, 1)}`, "[[$rapidexponent]] from Theorem 8"], [`${num(s.hours[0], 0)} and ${num(s.hours[1], 0)}`, "time in the relaxation test and in the creep test, h"]]; },
    caption: () => "P92 pipe at 650 °C, calculated from the measured curves of [[@khayatzadeh-2017()]]. [[$rapidexponent]] holds only if the state has one variable with a different creep rate for each value, which is not verified for this steel."
  });

  Book.figure("p92-minimum-rates", {
    alt: "Minimum creep rates of P92 at 650 °C against stress from several sources", height: 430,
    draw(v, g) {
      const a = g.axes({ x: { from: 35, to: 190, log: true, ticks: ticks(40, 60, 80, 100, 120, 170), label: "stress [[$sigma]], MPa" }, y: { from: 1e-7, to: 1e-2, log: true, ticks: decades(-7, -2), label: "lowest creep rate [[$rate]], 1/h" } });
      const c = { 23: "blue", 35: "gold", 41: "violet" };
      for (const [k, q] of Object.entries(P92.others)) q.forEach(p => a.point(...p, { colour: c[k] || "soft", size: c[k] ? 6 : 4, title: `reference ${k}` }));
      for (const [x, y] of P92.minimum) a.point(x, y, { colour: "red", open: x < 120, size: 7 });
    },
    legend: () => [["open", "red", "pipe of the relaxation tests, creep test interrupted"], ["dot", "red", "the same pipe, test completed (rupture after 807 h and 7.2 h)"], ["dot", "blue", "reference 23 of the source"], ["dot", "gold", "reference 35 of the source"], ["dot", "violet", "reference 41 of the source"], ["dot", "soft", "references 13 and 22 of the source"]],
    caption: () => "P92 at 650 °C. Table 2 and minimum creep rates collected by [[@khayatzadeh-2017()]]. The values of interrupted tests are the lowest rates reached. The minimum may be lower."
  });

  Book.figure("predicted-stress", {
    alt: "Measured and predicted stress after 100 h of relaxation in four tests on P92", height: 380,
    draw(v, g) {
      const q = P92.predicted, a = g.axes({ x: { from: 0.5, to: 4.5, ticks: q.map((p, i) => [i + 1, p[0]]), label: "relaxation test" }, y: { from: 0, to: 80, ticks: ticks(0, 20, 40, 60, 80), label: "stress after 100 h, [[$sigma]], MPa" } });
      q.forEach(([, m, s, t], i) => { a.line([[i + 1, Math.min(m, s, t)], [i + 1, Math.max(m, s, t)]], { colour: "soft", width: 1.2 }); a.point(i + 1, t, { colour: "gold" }); a.point(i + 1, s, { colour: "blue" }); a.point(i + 1, m, { colour: "ink", size: 7 }); });
    },
    legend: () => [["dot", "ink", "measured"], ["dot", "blue", "calculated with strain hardening"], ["dot", "gold", "calculated with time hardening"]],
    values: () => P92.predicted.map(([n, m, s]) => [`${s > m ? "+" : "−"}${num(Math.abs(100 * (s / m - 1)), 0)} %`, `${n}: strain hardening minus measured`]),
    caption: () => "P92 pipe at 650 °C, read from Fig. 11 of [[@khayatzadeh-2017()]]. Strain hardening: the creep rate depends on the stress and the creep strain. Time hardening: it depends on the stress and the time. The sign of the deviation differs between the tests."
  });
  if (typeof module !== "undefined") module.exports = { FITS, P92, fitted };
}
