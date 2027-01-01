// Pictures of the ideas behind the statements of [[stress-exponent]] and of the open questions on the creep law
{
  const { num, decades, ticks, range } = Book, { GAS: RG, KELVIN } = Book.data("constants"), { log, exp, sinh, cosh, sqrt, max, min } = Math;
  const count = v => v < 9.95 ? num(v, 1) : v < 1e4 ? num(v, 0).replace(/\B(?=(\d{3})+$)/g, ",") : (e => `${num(v / 10 ** e, 1)} · 10^{${e}}`)(Math.floor(Math.log10(v)));
  const tiny = v => v >= 0.01 ? num(v, 2) : (e => `${num(v / 10 ** e, 1)} · 10^{−${-e}}`)(Math.floor(Math.log10(v) + 1e-9));
  const NARROW = 600;
  /** Boxes of k graphs: beside each other on a screen, below each other on a phone. `h` is the height of one of them with its labels. */
  const boxes = (g, k, h) => range(0, k - 1).map(i => { if (g.width < NARROW) return [54, 34 + i * h, g.width - 14, (i + 1) * h - 50]; const w = (g.width - 30 * (k - 1)) / k; return [54 + i * (w + 30), 34, i * (w + 30) + w - 16, h - 50]; });
  const tall = (k, h) => w => w < NARROW ? k * h : h;
  /** A tangent in a graph with two logarithmic axes: a power law through a point, over the factor `q` on both sides. */
  const tangent = (a, x, y, n, q, s) => a.line(range(-10, 10).map(i => [x * q ** (i / 10), y * q ** (n * i / 10)]), s);

  // ---------------------------------------------------------------- [[stress-exponent]]: necessary condition
  const apart = n => Math.abs(n - 3) >= 3; // A and C are far enough from each other for an arrow between them
  Book.figure("structure-gap", {
    alt: "Creep rate against stress for a material and for one with other lengths and strengths, and the line of slope 3 that links them", height: 420,
    controls: { n: { label: "Stress exponent [[$n]] of the material between [[$sigma]]_{0} and 2[[$sigma]]_{0}", min: 1, max: 12, step: 0.5, value: 10 } },
    draw({ n }, g) {
      const a = g.axes({ x: { from: 0.6, to: 3, log: true, ticks: ticks(0.7, 1, 1.5, 2, 3), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 1e-3, to: 1e6, log: true, ticks: decades(-3, 6, 3), label: "creep rate [[$rate]] / [[$rate]]([[$sigma]]_{0})" } }), f = 2 ** (n - 3);
      a.curve(x => x ** n, { colour: "blue", width: 3 }); a.curve(x => f * x ** n, { colour: "gold", width: 3, dash: n === 3 });
      if (apart(n)) g.arrow(a.X(1), a.Y(1) + (n > 3 ? -8 : 8), a.X(1), a.Y(f) + (n > 3 ? 9 : -9), { colour: "ink" });
      g.arrow(a.X(1) + 8, a.Y(f) - 8 * (a.Y(f) - a.Y(f * 8)) / (a.X(2) - a.X(1)), a.X(2) - 8, a.Y(f * 8) + 8 * (a.Y(f) - a.Y(f * 8)) / (a.X(2) - a.X(1)), { colour: "red" });
      a.point(1, 1, { colour: "blue" }).point(2, 2 ** n, { colour: "blue" }).point(1, f, { colour: "gold" });
      a.label(1, 1, n === 3 ? "A, C" : "A", { dx: n > 3 ? 11 : -11, dy: n > 3 ? 18 : -9, at: n > 3 ? "start" : "end", bold: true }); a.label(2, 2 ** n, "B", { dx: 11, dy: 17, bold: true }); if (n !== 3) a.label(1, f, "C", { dx: -11, dy: n > 3 ? -8 : 18, at: "end", bold: true });
    },
    legend: ({ n }) => [["line", "blue", `material considered, exponent ${num(n, 1)}. A: stress [[$sigma]]_{0}, B: stress 2[[$sigma]]_{0}`], ["line", "gold", "material with all lengths doubled and all strengths halved, C at [[$sigma]]_{0}"], ["arrow", "red", "equation [[scaling-law:e6]] of [[scaling-law]]: from C to B the creep rate increases by 2^{3}, slope 3"], ...(apart(n) ? [["arrow", "ink", "effect of the other lengths and strengths at the same stress"]] : [])],
    values: ({ n }) => [[count(2 ** n), "creep rate at B / creep rate at A, 2^{[[$n]]}"], ["8", "creep rate at B / creep rate at C, 2^{3}"], [n === 3 ? "1" : 2 ** (n - 3) < 0.1 ? tiny(2 ** (n - 3)) : num(2 ** (n - 3), 2 ** (n - 3) < 10 ? 2 : 0), "creep rate at C / creep rate at A, 2^{[[$n]]−3}"]],
    caption: ({ n }) => `Calculation for [[$velocitypower]] = 1 and the scale factor 2. The power law of the material is an assumed example. [[$sigma]]_{0}: a reference stress. ${n === 3 ? "For [[$n]] = 3 both lines coincide: twice the lengths together with half the strengths do not change the creep rate. A single length or strength can still have an influence, if the contributions compensate each other." : "B is reached from C with the slope 3, and from A with the slope [[$n]]. These slopes differ, so that A and C cannot coincide. Under the conditions of the next statement the creep rate then depends on a length or a strength."}`
  });

  // ---------------------------------------------------------------- [[scaling-law]]: exchange
  const SHAPES = { // creep rate divided by the cube of the stress, as a function of stress / strength
    smooth: y => 0.01 + 0.99 * y ** 8 / (1 + y ** 8), threshold: y => y > 1 ? (1 - 1 / y) ** 3 : 0, none: () => 1
  };
  const MARKS = { smooth: [0.42, 0.62, 0.8, 1, 1.4], threshold: [1.12, 1.4, 2, 3.2, 5.5], none: [0.65, 2.25, 7.8] }; // stress / strength at the marked points, without a strength stress / σ_0
  const cubic = (shape, x, s) => x ** 3 * SHAPES[shape](x / s);
  Book.figure("scaling-exchange", {
    alt: "Creep rate curves of two materials whose strengths differ by the factor c, shifted onto each other along lines of slope 3, or of one material without a strength", height: 430,
    controls: { c: { label: "Scale factor [[$scale]]", min: 1.2, max: 3, step: 0.1, value: 2 } },
    choices: { f: { label: "Example of a creep law", options: [["smooth", "transition at the strength"], ["threshold", "threshold stress"], ["none", "no strength"]], value: "smooth" } },
    draw({ c, f }, g) {
      const a = g.axes({ x: { from: 0.2, to: 8, log: true, ticks: ticks(0.2, 0.5, 1, 2, 5), label: f === "none" ? "stress [[$sigma]]/[[$sigma]]_{0}" : "stress [[$sigma]]/[[$strength]]" }, y: { from: 1e-5, to: 1e3, log: true, ticks: decades(-5, 3, 2), label: f === "none" ? "creep rate, relative to its value at [[$sigma]]_{0}" : "creep rate, relative to [[$rate]] ∝ [[$sigma]]^{3} at [[$sigma]] = [[$strength]]" } });
      a.curve(x => cubic(f, x, 1 / c) || NaN, { colour: "gold", width: 3, points: 600 }); a.curve(x => cubic(f, x, 1) || NaN, { colour: "blue", width: 3, points: 600, dash: f === "none" });
      for (const u of MARKS[f]) { const x = u / c, y = cubic(f, x, 1 / c); if (x < 0.2 || y < 1e-5) continue; const p = [a.X(x), a.Y(y)], q = [a.X(c * x), a.Y(c ** 3 * y)], d = Math.hypot(q[0] - p[0], q[1] - p[1]); g.arrow(...p, q[0] - 7 * (q[0] - p[0]) / d, q[1] - 7 * (q[1] - p[1]) / d, { colour: "red", width: 1.8, head: 7 }); g.dot(...p, { colour: "gold", size: 5 }); g.dot(...q, { colour: "blue", size: 5 }); }
    },
    legend: ({ f }) => [f === "none" ? ["dash", "blue", "creep rate without a strength, [[$rate]] ∝ [[$sigma]]^{3}"] : ["line", "blue", "material with the strength [[$strength]]"], ["line", "gold", f === "none" ? "the same material: no strength that could be lower" : "material with the strength [[$strength]]/[[$scale]]"], ["arrow", "red", "stress multiplied by [[$scale]], creep rate by [[$scale]]^{[[$velocitypower]]+2} = [[$scale]]^{3}: equation [[:e6]]. Gold dots are shifted to blue dots"]],
    values: ({ c }) => [[num(c ** 3, 1), "factor [[$scale]]^{3} on the creep rate along each arrow"]],
    caption: ({ f }) => `Calculation with [[$velocitypower]] = 1 and ${{ smooth: "[[$rate]] ∝ [[$sigma]]^{3} [0.01 + 0.99 *y*^{8}/(1 + *y*^{8})]", threshold: "[[$rate]] ∝ [[$sigma]]^{3} (1 − 1/*y*)^{3} for *y* > 1", none: "[[$rate]] ∝ [[$sigma]]^{3}" }[f]}${f === "none" ? ". [[$sigma]]_{0}: a reference stress" : ", *y* = [[$sigma]]/[[$strength]], an assumed example with one strength and no length"}. All arrows have the slope 3 and the same length. ${f === "none" ? "Without a strength the curve is shifted into itself. Only a straight line of slope 3 permits this for every [[$scale]], which is the next statement." : "The shift moves the whole curve of the weaker material onto that of the stronger one."}`
  });

  // ---------------------------------------------------------------- [[sum-rule]]
  const bar = (g, a, i, from, to, colour, wide = 0.6) => g.raw(`<rect x="${a.X(i - wide / 2).toFixed(1)}" width="${(a.X(wide) - a.X(0)).toFixed(1)}" y="${a.Y(max(from, to)).toFixed(1)}" height="${max(1.5, Math.abs(a.Y(from) - a.Y(to))).toFixed(1)}" fill="var(--${colour})"/>`);
  Book.figure("sum-terms", {
    alt: "The stress exponent as the sum of the value without lengths and strengths and of the contributions of one length and one strength", height: 380,
    controls: { p: { label: "Sensitivity to a length, [[$lengtheffect]]", min: -2, max: 8, step: 0.5, value: 2 }, q: { label: "Sensitivity to a strength, [[$strengtheffect]]", min: -8, max: 2, step: 0.5, value: -5 } },
    draw({ p, q }, g) {
      const a = g.axes({ x: { from: 0, to: 4, label: "terms of equation [[:e3]]" }, y: { from: -2, to: 20, ticks: ticks(0, 3, 5, 10, 15, 20), label: "sum of the terms up to this one" } }), steps = [[3, "ink", "[[$velocitypower]] + 2"], [p, "blue", "+ [[$lengtheffect]]"], [-q, "violet", "− [[$strengtheffect]]"]];
      a.line([[0, 0], [4, 0]], { colour: "soft", width: 1 }); a.across(3, { colour: "ink" }); let s = 0;
      steps.forEach(([v, c, t], i) => { bar(g, a, i + 0.5, s, s + v, c); s += v; a.line([[i + 0.8, s], [i + 1.2, s]], { colour: "soft", width: 1.5 }); const h = max(s, s - v); a.label(i + 0.5, Math.abs(h - 3) < 0.5 ? 3 : h, (v >= 0 && i ? "+" : "") + num(v, i ? 1 : 0), { at: "middle", dy: -9 }); a.label(i + 0.5, -2, t, { at: "middle", dy: 20 }); });
      bar(g, a, 3.5, 0, s, "gold"); a.label(3.5, max(s, 0), num(s, 1), { at: "middle", dy: -9, bold: true }); a.label(3.5, -2, "[[$n]]", { at: "middle", dy: 20 });
    },
    legend: () => [["full", "ink", "[[$velocitypower]] + 2 = 3, for a velocity proportional to the force ([[$velocitypower]] = 1)"], ["full", "blue", "contribution of the length. Positive if a greater length increases the creep rate"], ["full", "violet", "contribution of the strength. Positive if a higher strength reduces the creep rate"], ["full", "gold", "stress exponent [[$n]]"], ["dash", "ink", "value 3 without an influence of a length or a strength"]],
    values: ({ p, q }) => [[num(3 + p - q, 1), "[[$n]] = 3 + [[$lengtheffect]] − [[$strengtheffect]]"], [`${num(3 + p - q, 1)} ${q < 0 ? "−" : "+"} ${num(Math.abs(q), 1)} ${p < 0 ? "+" : "−"} ${num(Math.abs(p), 1)} = 3`, "balance [[$n]] + [[$strengtheffect]] − [[$lengtheffect]], equation [[:e2]]"]],
    caption: () => "Equation [[:e3]] for one length and one strength. The bar of each term starts at the sum of the terms before it. The bar of [[$n]] starts at 0. Two of the three sensitivities can be chosen. The third follows. An exponent above 3 needs a length that accelerates creep when it increases, or a strength that slows creep when it increases."
  });

  const along = r => ({ stress: u => 3 * log((exp(u) - r) / (1 - r)), strength: u => 3 * log((1 - r * exp(u)) / (1 - r)), both: u => 3 * u, n: 3 / (1 - r), q: -3 * r / (1 - r) });
  Book.figure("sum-slopes", {
    alt: "Logarithm of the creep rate if the stress alone, the strength alone or both change, with the slopes at the starting point", height: 420,
    controls: { r: { label: "Ratio of threshold stress and stress, [[$strength]]/[[$sigma]]", min: 0.1, max: 0.8, step: 0.05, value: 0.5 } },
    draw({ r }, g) {
      const f = along(r), a = g.axes({ x: { from: -0.5, to: 0.5, ticks: ticks(-0.4, -0.2, 0, 0.2, 0.4), label: "logarithm of the scale factor, *u* = ln [[$scale]]" }, y: { from: -4, to: 4, ticks: ticks(-4, -2, 0, 2, 4), label: "change of ln [[$rate]]" } });
      a.line([[0, -4], [0, 4]], { colour: "soft", width: 1 }).line([[-0.5, 0], [0.5, 0]], { colour: "soft", width: 1 });
      a.curve(u => f.n * u, { colour: "blue", dash: true, width: 1.5, points: 400 }); a.curve(u => f.q * u, { colour: "gold", dash: true, width: 1.5, points: 400 });
      a.curve(f.stress, { colour: "blue", width: 3, points: 800 }); a.curve(f.strength, { colour: "gold", width: 3, points: 800 }); a.curve(f.both, { colour: "red", width: 3 }); a.point(0, 0, { colour: "ink" });
    },
    legend: () => [["line", "blue", "only the stress is multiplied by [[$scale]]"], ["line", "gold", "only the strength is multiplied by [[$scale]]"], ["line", "red", "both are multiplied by [[$scale]]: straight line with the slope [[$velocitypower]] + 2 = 3, equation [[:e5]]"], ["dash", "blue", "tangent at *u* = 0, slope [[$n]]"], ["dash", "gold", "tangent at *u* = 0, slope [[$strengtheffect]]"], ["dot", "ink", "state considered, *u* = 0"]],
    values: ({ r }) => { const { n, q } = along(r); return [[num(n, 1), "slope of the blue curve at *u* = 0, [[$n]]"], [num(q, 1), "slope of the gold curve at *u* = 0, [[$strengtheffect]]"], [num(n + q, 0), "slope of the red line, [[$n]] + [[$strengtheffect]]"]]; },
    caption: () => "Steps 3 and 4 of the proof for the threshold law [[$rate]] ∝ ([[$sigma]] − [[$strength]])^{3}, which has one strength and no length. The two single changes give curves, and the common change gives a straight line. At *u* = 0 the slope of the straight line is the sum of the two other slopes. Creep stops where the stress has decreased to the threshold or the threshold has increased to the stress. There ln [[$rate]] tends to minus infinity. The curves are drawn down to a change of −4."
  });

  const CASES = [["No length and no strength", []], ["Fixed density of sources: [[$rate]] ∝ [[$sigma]]^{4.5} [[$l]]^{1.5}", [[1.5, "blue", "[[$lengtheffect]] = 1.5"]]], ["Threshold stress at two thirds of the stress", [[6, "violet", "−[[$strengtheffect]] = 6"]]], ["Particles: [[$rate]] ∝ [[$sigma]]^{3} ([[$sigma]] [[$l]])^{7}", [[7, "blue", "[[$lengtheffect]] = 7"]]]];
  Book.figure("sum-examples", {
    alt: "Stress exponent of the three examples as a bar made of the value 3 and the contribution of a length or a strength", height: 300,
    draw(_, g) {
      const a = g.axes({ x: { from: 0, to: 10.8, ticks: ticks(0, 3, 5, 10), label: "stress exponent [[$n]]" }, y: { from: 0, to: 4, label: "creep law" }, box: [8, 34, g.width - 14, 250] });
      CASES.forEach(([name, parts], i) => {
        const y = 4 - i - 0.72, h = 22; let s = 0;
        a.label(0, y, name, { dx: 4, dy: -16 });
        for (const [v, c, t] of [[3, "ink", "3"], ...parts]) { g.raw(`<rect x="${(a.X(s) + 1).toFixed(1)}" y="${(a.Y(y) - h / 2).toFixed(1)}" width="${(a.X(v) - a.X(0) - 2).toFixed(1)}" height="${h}" fill="var(--${c})"/>`); a.label(s + v / 2, y, t, { dy: 5, at: "middle", halo: false, colour: "bg" }); s += v; }
        a.label(s, y, `[[$n]] = ${num(s, s % 1 ? 1 : 0)}`, { dx: s > 9.5 ? 0 : 8, dy: s > 9.5 ? -16 : 5, at: s > 9.5 ? "end" : "start", bold: true });
      });
    },
    legend: () => [["full", "ink", "[[$velocitypower]] + 2 = 3"], ["full", "blue", "contribution of a length, [[$lengtheffect]]"], ["full", "violet", "contribution of a strength, −[[$strengtheffect]]"]],
    caption: () => "Equation [[:e3]] for the three examples below. Distance of the sources: [[$lengtheffect]] = 1.5. Threshold stress: [[$sigma]] = 150 MPa and [[$strength]] = 100 MPa, so that [[$strengtheffect]] = −6. Spacing of particles: [[$lengtheffect]] = 7. [[$l]] is the distance of the sources in the second row and the spacing of the particles in the last."
  });

  // ---------------------------------------------------------------- [[temperature-test]]
  const START = [3, 280], THETA = [30, 4];
  const reached = (b1, b2) => [START[0] + b1 + b2, START[1] + b1 * THETA[0] + b2 * THETA[1]];
  Book.figure("energy-steps", {
    alt: "Plane of stress exponent and activation energy with one arrow for the contribution of each strength", height: 420,
    controls: { b: { label: "Sensitivity to the first strength, [[$ratioeffect]]_{1}", min: 0, max: 7, step: 0.5, value: 5 }, d: { label: "Sensitivity to the second strength, [[$ratioeffect]]_{2}", min: 0, max: 7, step: 0.5, value: 3 } },
    draw({ b, d }, g) {
      const a = g.axes({ x: { from: 2, to: 17.5, ticks: ticks(3, 5, 10, 15), label: "stress exponent [[$n]]" }, y: { from: 200, to: 720, ticks: ticks(200, 300, 400, 500, 600, 700), label: "apparent activation energy [[$Q]], kJ/mol" } }), line = (t, n) => START[1] + t * (n - 3), end = reached(b, d), mid = reached(b, 0);
      a.area([START, [17.5, line(30, 17.5)], [17.5, line(4, 17.5)]], { colour: "soft", fade: 0.14 });
      const go = (p, q, c) => Math.hypot(a.X(q[0]) - a.X(p[0]), a.Y(q[1]) - a.Y(p[1])) > 4 && g.arrow(a.X(p[0]), a.Y(p[1]), a.X(q[0]), a.Y(q[1]), { colour: c, width: 3, head: 10 });
      go(START, mid, "blue"); go(mid, end, "gold"); if (b && d) a.line([START, end], { colour: "red", dash: true, width: 2 });
      a.point(...START, { colour: "ink", open: true }); a.point(...end, { colour: "red", size: 7 });
      a.label(...START, "[[$baseexponent]], [[$QD]]", { dx: -6, dy: 24 }); if (end[0] > 3) a.label(...end, "[[$n]], [[$Q]]", { dy: -14, at: "middle" });
    },
    legend: ({ b, d }) => [["open", "ink", "no influence of a strength: [[$n]] = [[$baseexponent]] = 3, [[$Q]] = [[$QD]] = 280 kJ/mol"], ...(b ? [["arrow", "blue", "first strength: [[$ratioeffect]]_{1} to the right, [[$ratioeffect]]_{1}[[$strengthdrop]]_{1} upwards, [[$strengthdrop]]_{1} = 30 kJ/mol"]] : []), ...(d ? [["arrow", "gold", "second strength: [[$ratioeffect]]_{2} to the right, [[$ratioeffect]]_{2}[[$strengthdrop]]_{2} upwards, [[$strengthdrop]]_{2} = 4 kJ/mol"]] : []), ...(b && d ? [["dash", "red", "line from the state without an influence of a strength to that of the creep rate. Its slope is the mean slope ([[$Q]] − [[$QD]])/([[$n]] − [[$baseexponent]])"]] : []), ["dot", "red", "exponent and activation energy of the creep rate"], ["area", "soft", "states that two strengths with these [[$strengthdrop]]_{j} and [[$ratioeffect]]_{j} ≥ 0 can reach"]],
    values: ({ b, d }) => { const [n, Q] = reached(b, d); return [[num(n, 1), "[[$n]] = [[$baseexponent]] + [[$ratioeffect]]_{1} + [[$ratioeffect]]_{2}"], [num(Q, 0) + " kJ/mol", "[[$Q]] = [[$QD]] + [[$ratioeffect]]_{1}[[$strengthdrop]]_{1} + [[$ratioeffect]]_{2}[[$strengthdrop]]_{2}"], [n > 3 ? num((Q - 280) / (n - 3), 1) + " kJ/mol" : "−", "mean slope, ([[$Q]] − [[$QD]])/([[$n]] − [[$baseexponent]])"]]; },
    caption: () => "Calculation with equation [[:e5]] for two strengths. The values of [[$baseexponent]], [[$QD]] and [[$strengthdrop]]_{j} are an assumed example. The slope of each arrow is the temperature dependence [[$strengthdrop]]_{j} of its strength, and its length to the right is the sensitivity [[$ratioeffect]]_{j}. A single strength moves the state along one line. The next two sections treat this line and the region between two lines."
  });

  const BYPASS = { s: 850, work: 155, RT: RG * (621 + KELVIN) };
  const barrier = x => BYPASS.work * (1 - x / BYPASS.s), path = (x, r) => BYPASS.work * (min(max(x, 0), 1) - r * x);
  const arrowed = s => s / BYPASS.s < 0.93; // the barrier is high enough for an arrow
  Book.figure("bypass-barrier", {
    alt: "Free energy of a dislocation on its path over an obstacle at several stresses, and the factor in the creep rate that follows", height: tall(2, 330),
    controls: { s: { label: "Stress [[$sigma]] in MPa", min: 10, max: 850, step: 10, value: 300 } },
    draw({ s }, g) {
      const [l, r] = boxes(g, 2, 330), ratio = s / BYPASS.s, a = g.axes({ x: { from: -0.6, to: 1.7, ticks: [[0, "0"], [1, "1"]], label: "path / width of the obstacle" }, y: { from: -125, to: 175, ticks: ticks(-100, 0, 100), label: "free energy, kJ/mol" }, box: l });
      a.area([[0, -125], [0, 175], [1, 175], [1, -125]], { colour: "soft", fade: 0.12 }); a.label(0.5, -125, "obstacle", { at: "middle", dy: -9, soft: true });
      const draw = (k, s) => a.line([-0.6, 0, 1, 1.7].map(x => [x, path(x, k)]), s);
      draw(0, { colour: "ink", dash: true, width: 1.5 }); draw(1, { colour: "gold", width: 1.8 }); draw(ratio, { colour: "blue", width: 3 });
      if (arrowed(s)) { a.line([[0, 0], [1, 0]], { colour: "red", width: 1, dash: "3 3" }); g.arrow(a.X(1), a.Y(0), a.X(1), a.Y(barrier(s)) + 2, { colour: "red", width: 2.5 }); a.label(1, barrier(s) / 2, "Δ[[$G]]", { dx: 8, dy: 5 }); }
      const b = g.axes({ x: { from: 0, to: 850, ticks: ticks(0, 200, 400, 600, 850), label: "stress [[$sigma]], MPa" }, y: { from: 1e-10, to: 3, log: true, ticks: decades(-9, 0, 3), label: "factor exp(−Δ[[$G]]/([[$R]][[$T]]))" }, box: r });
      b.curve(x => exp(-barrier(x) / BYPASS.RT), { colour: "blue", width: 3 }); b.point(s, exp(-barrier(s) / BYPASS.RT), { colour: "red", size: 7 });
    },
    legend: ({ s }) => [["line", "blue", "first graph: free energy at the selected stress. Second graph: factor in the creep rate, equation [[:e8]]"], ...(arrowed(s) ? [["arrow", "red", "activation free energy Δ[[$G]] that thermal activation has to supply, from the value at the start of the obstacle (dotted line)"]] : []), ["dash", "ink", "no stress: Δ[[$G]] = 155 kJ/mol"], ["line", "gold", "stress equal to the obstacle strength *ŝ* = 850 MPa: no barrier"], ["area", "soft", "obstacle"], ["dot", "red", "selected stress"]],
    values: ({ s }) => [[num(barrier(s), 0) + " kJ/mol", "Δ[[$G]] at the selected stress"], [tiny(exp(-barrier(s) / BYPASS.RT)), "factor exp(−Δ[[$G]]/([[$R]][[$T]]))"], [num(3 + BYPASS.work * s / BYPASS.s / BYPASS.RT, 1), "stress exponent [[$n]] for [[$baseexponent]] = 3, step 2"]],
    caption: () => "Calculation for the example below: Δ[[$G]] = 155 kJ/mol · (1 − [[$sigma]]/*ŝ*) with *ŝ* = 850 MPa at 621 °C. The path in the first graph belongs to an assumed obstacle with a constant resistance over its width, which gives this form of Δ[[$G]]. The work of the stress inclines the curve and lowers the barrier. A small decrease of Δ[[$G]] increases the creep rate by a large factor, and the exponent is above [[$baseexponent]] although the strength of the obstacle does not change."
  });

  const TESTS = [1.25, 1, 0.8, 0.64, 0.5], TONES = ["violet", "ink", "blue", "gold", "red"];
  const slow = (eta, k = 3, b = 7) => { const n = (k + b) / (1 + b * eta); return { n, rate: x => x ** n, strength: x => x ** (n * eta), held: (x, s) => x ** k * (x / s) ** b }; };
  Book.figure("duration-tests", {
    alt: "Strength at the minimum creep rate of tests of different duration, and the creep rates of the same tests with lines of constant strength", height: tall(2, 360),
    controls: { h: { label: "Sensitivity of the strength to the duration, [[$durationeffect]]", min: 0, max: 0.3, step: 0.01, value: 0.14 } },
    draw({ h }, g) {
      const m = slow(h), [l, r] = boxes(g, 2, 360), a = g.axes({ x: { from: 0.05, to: 2e3, log: true, ticks: decades(-1, 3), label: "duration of the test, relative" }, y: { from: 0.4, to: 1.5, log: true, ticks: ticks(0.4, 0.6, 0.8, 1, 1.4), label: "strength [[$strength]] / [[$strength]]([[$sigma]]_{0})" }, box: l });
      a.line(TESTS.map(x => [1 / m.rate(x), m.strength(x)]), { colour: "soft", width: 3.5 }); TESTS.forEach((x, i) => a.point(1 / m.rate(x), m.strength(x), { colour: TONES[i], title: `stress ${x} σ₀` }));
      const b = g.axes({ x: { from: 0.42, to: 1.5, log: true, ticks: ticks(0.5, 0.64, 0.8, 1, 1.25), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 3e-4, to: 30, log: true, ticks: decades(-3, 1), label: "minimum creep rate, relative" }, box: r });
      b.curve(x => m.held(x, 1), { colour: "ink", dash: true, width: 2 }); b.line([...TESTS].map(x => [x, m.rate(x)]), { colour: "soft", width: 3.5 });
      TESTS.forEach((x, i) => { tangent(b, x, m.rate(x), 10, 1.1, { colour: TONES[i], width: 2 }); b.point(x, m.rate(x), { colour: TONES[i] }); });
    },
    legend: ({ h }) => [...TESTS.map((x, i) => ["dot", TONES[i], `test at ${x === 1 ? "" : `${x} `}[[$sigma]]_{0}`]), ["line", "ink", "short lines in the colours of the tests: constant strength of this test, slope [[$rapidexponent]] = 10"], ["line", "soft", `line through all tests. First graph: strength at the minimum creep rate. Second graph: minimum creep rate, slope [[$n]] = ${num(slow(h).n, 1)}`], ["dash", "ink", "creep rate for the strength of the test at [[$sigma]]_{0} at all stresses"]],
    values: ({ h }) => [[num(slow(h).n, 1), "apparent exponent [[$n]] = [[$rapidexponent]]/(1 + [[$ratioeffect]][[$durationeffect]])"], [num(2 ** (10 - slow(h).n), 1), "creep rate at 0.5 [[$sigma]]_{0} / value for a constant strength"]],
    caption: ({ h }) => `Calculation with equation [[:e11]] at one temperature for [[$baseexponent]] = 3, a constant [[$ratioeffect]] = 7 and an assumed linear function [[$durationlaw]] with the slope [[$durationeffect]]. The duration is proportional to the reciprocal of the minimum creep rate. [[$sigma]]_{0}: a reference stress. ${h ? "A test at low stress is long and reaches its minimum creep rate with a lower strength. Its creep rate lies on another line of constant strength, and the line through the tests is less steep than these." : "For [[$durationeffect]] = 0 the strength does not depend on the duration, and all tests lie on one line of constant strength."}`
  });

  // ---------------------------------------------------------------- [[forms-of-law]]
  const share = (b, x, s) => s ** (b - 1) * x ** 3 * exp(-s / x); // contribution of the strength s to the creep rate at the stress x
  Book.figure("spread-integral", {
    alt: "Contributions of regions of different strength to the creep rate at two stresses", height: 400,
    controls: { c: { label: "Ratio of the two stresses, [[$sigma]]_{2}/[[$sigma]]_{1}", min: 1, max: 1.3, step: 0.01, value: 1.2 }, b: { label: "Exponent [[$spread]] of the distribution", min: 2, max: 7, step: 1, value: 4 } },
    draw({ c, b }, g) {
      const top = share(b, 1, b - 1), high = c ** (b + 2), to = 2.2 * b + 6, a = g.axes({ x: { from: 0, to, ticks: ticks(...range(0, to, 5)), label: "strength of a region *s*/[[$sigma]]_{1}" }, y: { from: 0, to: 1.12 * max(high, 1.5), ticks: ticks(...range(0, high, high > 4 ? 2 : 1)), label: "contribution to the creep rate, relative" } });
      const curve = x => range(0, 240).map(i => to * i / 240).map(s => [s, share(b, x, s) / top]), fill = (x, colour) => { const p = curve(x); a.area([[0, 0], ...p, [to, 0]], { colour, fade: 0.2 }); a.line(p, { colour, width: 2.5 }); };
      fill(c, "red"); fill(1, "blue"); a.curve(s => 0.9 * (s / (b - 1)) ** (b - 1), { colour: "ink", dash: true, width: 1.5, points: 400 });
      if (c > 1.03) g.arrow(a.X(b - 1), a.Y(1), a.X(c * (b - 1)), a.Y(high) + 6, { colour: "ink", width: 1.8 }); a.point(b - 1, 1, { colour: "blue", size: 5 }).point(c * (b - 1), high, { colour: "red", size: 5 });
    },
    legend: ({ c }) => [["area", "blue", "stress [[$sigma]]_{1}. The area is the creep rate"], ["area", "red", "stress [[$sigma]]_{2}: wider by [[$sigma]]_{2}/[[$sigma]]_{1}, higher by ([[$sigma]]_{2}/[[$sigma]]_{1})^{[[$baseexponent]]+[[$spread]]−1}"], ["dash", "ink", "density of the regions, in proportion to *s*^{[[$spread]]−1} (own scale)"], c > 1.03 ? ["arrow", "ink", "displacement of the maximum. Dots: the two maxima"] : ["dot", "red", c > 1 ? "dots: the two maxima" : "dots: the two maxima, here at the same place"]],
    values: ({ c, b }) => [[num(c ** (b + 3), 2), "ratio of the two areas, ([[$sigma]]_{2}/[[$sigma]]_{1})^{[[$baseexponent]]+[[$spread]]}"], [num(3 + b, 0), "stress exponent [[$baseexponent]] + [[$spread]] at every stress"]],
    caption: () => "Calculation of the integrand of equation [[:e2]] for *φ*(*y*) = exp(−*y*) and [[$baseexponent]] = 3, relative to its maximum at [[$sigma]]_{1}. At a higher stress every region creeps faster, and the largest contribution comes from stronger regions. Since the distribution contains no strength that could serve as a scale, the curve keeps its shape, which is the substitution of step 1. The distribution without an upper limit is an assumption."
  });

  const FORMS = [["threshold", "threshold stress 100 MPa", "red", x => max(x - 100, 0) ** 3 / 1e6, x => 3 * x / (x - 100)], ["heat", "thermal activation, 20 MPa", "gold", x => (x / 200) ** 3 * sinh(x / 20) / sinh(10), x => 3 + x / 20 * cosh(x / 20) / sinh(x / 20)]];
  Book.figure("form-tangents", {
    alt: "Creep rate against stress for a threshold stress and for thermal activation, with the tangents at two stresses", height: tall(2, 370),
    controls: { s: { label: "Lower stress [[$sigma]]_{1} in MPa, with [[$sigma]]_{2} = 2[[$sigma]]_{1}", min: 110, max: 200, step: 5, value: 150 } },
    draw({ s }, g) {
      boxes(g, 2, 370).forEach((box, i) => {
        const [, name, colour, rate, n] = FORMS[i], a = g.axes({ x: { from: 95, to: 480, log: true, ticks: ticks(100, 150, 200, 300, 400), label: "stress [[$sigma]], MPa" }, y: { from: 1e-4, to: 1e6, log: true, ticks: decades(-4, 6, 2), label: `[[$rate]], ${name}` }, box });
        a.curve(x => rate(x) || NaN, { colour, width: 3, points: 400 });
        [s, 2 * s].forEach((x, k) => { tangent(a, x, rate(x), n(x), k ? 1.25 : 1.2, { colour: "blue", width: 2.5 }); a.point(x, rate(x), { colour: "blue" }); a.label(x, rate(x), `[[$n]] = ${num(n(x), 1)}`, k ? (i ? { dx: -13, dy: -2, at: "end" } : { dy: -16, at: "middle" }) : { dx: 13, dy: 14 }); });
      });
    },
    legend: () => [["line", "red", "threshold: [[$rate]] ∝ ([[$sigma]] − *s*)^{3} with *s* = 100 MPa"], ["line", "gold", "thermal activation: [[$rate]] ∝ [[$sigma]]^{3} sinh([[$sigma]]/*s*) with *s* = 20 MPa"], ["line", "blue", "tangents at [[$sigma]]_{1} and [[$sigma]]_{2}, with the slope [[$n]]"]],
    values: ({ s }) => FORMS.map(([, , , , n], i) => [`${num(n(s), 1)} → ${num(n(2 * s), 1)}`, `exponent from [[$sigma]]_{1} to [[$sigma]]_{2}, ${i ? "thermal activation: increases" : "threshold stress: decreases"}`]),
    caption: () => "Calculation with equations [[:e7]] and [[:e8]] for [[$baseexponent]] = 3 and the numbers of the example below. The creep rate is relative to its value at 200 MPa. At the threshold the creep rate vanishes, and with logarithmic axes the curve approaches a vertical line. Far above the threshold the slope tends to 3. With thermal activation the slope increases without bound."
  });

  // ---------------------------------------------------------------- [[exponent-data]]
  const FOUND = [["tubes", "Grade 91, tube", "gold"], ["plates", "Grade 91, plate", "violet"], ["pipe", "Grade 91, pipe", "red"]].map(([name, row, colour]) => { // table of the page: temperatures of the tests, and temperature dependence of the strength with its 95 % range
    const [, from, to, , value, low, high] = Book.data("exponent-data-summary").theta.find(r => r[0] === row); return { name, colour, from, to, value, low, high };
  });
  const ABS = c => c + KELVIN, MID = ABS(600), falls = (theta, T, from = ABS(500)) => exp(theta / RG * (1 / T - 1 / from)); // strength with a constant temperature dependence, relative to its value at `from`
  const modulus = (T, c = 1.09, TM = 1810) => 1 - c * (T - 300) / TM, modulusTheta = (T, c = 1.09, TM = 1810) => RG * T * T * c / TM / modulus(T, c, TM);
  Book.figure("strength-decrease", {
    alt: "Decrease of a strength with temperature for several values of theta, compared with the shear modulus", height: 400,
    controls: { h: { label: "Temperature dependence [[$strengthdrop]] of the strength in kJ/mol", min: 0, max: 60, step: 1, value: 30 } },
    draw({ h }, g) {
      const a = g.axes({ x: { from: 500, to: 700, ticks: ticks(500, 550, 600, 650, 700), label: "temperature, °C" }, y: { from: 0, to: 1.1, ticks: ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "strength / strength at 500 °C" } });
      for (const { colour, from, to, value } of FOUND) { const f = c => falls(value, ABS(c)); a.curve(f, { colour, width: 1.2 }); a.curve(f, { colour, width: 5, from, to }); }
      a.curve(c => modulus(ABS(c)) / modulus(ABS(500)), { colour: "ink", dash: true, width: 2 }); a.curve(c => falls(h, ABS(c)), { colour: "blue", width: 3 }); a.point(600, falls(h, MID), { colour: "blue" });
    },
    legend: ({ h }) => [["line", "blue", `strength with the constant [[$strengthdrop]] = ${h} kJ/mol, equation [[:e1]]. Dot: 600 °C`], ["dash", "ink", "shear modulus, equation [[:e4]] with *c* = 1.09, and every strength proportional to it"], ...FOUND.map(({ name, colour, from, to, value, low, high }) => ["line", colour, `Grade 91 steel, ${name}: ${num(value, 1)} kJ/mol found below, 95 % range ${num(low, 1)} to ${num(high, 1)} kJ/mol, tests at ${name === "plates" ? `${from} and ${to}` : `${from} to ${to}`} °C`])],
    values: ({ h }) => [[num(100 * h / (RG * MID * MID), 2) + " %", "decrease of the strength per kelvin at 600 °C"], [num(100 * (1 - falls(h, ABS(700))), 0) + " %", "decrease of the strength from 500 to 700 °C"], [num(100 * (1 - modulus(ABS(700)) / modulus(ABS(500))), 0) + " %", "decrease of the shear modulus from 500 to 700 °C"]],
    caption: () => "Meaning of the number [[$strengthdrop]]. The blue curve is the integral of equation [[:e1]] for a constant [[$strengthdrop]]. A strength that is proportional to the shear modulus decreases little between the temperatures of the tests. For the tubes and plates of Grade 91 steel, the description with one strength that depends on temperature only gives a much larger decrease. For the pipe the decrease is smaller, and the evidence is weaker. Thick lines: temperatures of the tests. Thin lines: the same [[$strengthdrop]] outside these temperatures."
  });

  const HEATS = [[550, "blue"], [600, "ink"], [650, "red"]], LOADS = [70, 90, 115, 145, 180];
  const TWO = { m1: 5, m2: 12, Qf: 300 }, one = (x, T, th) => { const s = 100 * falls(th, T, MID); return (x / 100) ** 3 * exp(4 * (x / s - 1) - 280 / RG * (1 / T - 1 / MID)); };
  const parallel = (x, T, th) => { const { m1, m2, Qf } = TWO, D = Q => exp(-Q / RG * (1 / T - 1 / MID)); return (D(Qf) * (x / 100) ** m1 + D(Qf + (m2 - m1) * th) * (x / 100) ** m2) / 2; };
  const MODELS = { one: [one, th => 280 - 3 * th], two: [parallel, th => TWO.Qf - TWO.m1 * th] };
  const reduced = (kind, x, T, th) => [x / (100 * falls(th, T, MID)), MODELS[kind][0](x, T, th) * exp(MODELS[kind][1](th) / RG * (1 / T - 1 / MID))];
  Book.figure("reduced-curve", {
    alt: "Creep rates at three temperatures against the stress, and the same rates on one curve after the reduction with the strength", height: tall(2, 380),
    controls: { h: { label: "Temperature dependence [[$strengthdrop]] of the strength in kJ/mol", min: 0, max: 60, step: 1, value: 40 } },
    choices: { f: { label: "Creep law", options: [["one", "one strength"], ["two", "two parallel power laws"]], value: "one" } },
    draw({ h, f }, g) {
      const [l, r] = boxes(g, 2, 380), rate = MODELS[f][0], a = g.axes({ x: { from: 60, to: 210, log: true, ticks: ticks(70, 100, 150, 200), label: "stress [[$sigma]], MPa" }, y: { from: 1e-4, to: 1e6, log: true, ticks: decades(-4, 6, 2), label: "creep rate [[$rate]], relative" }, box: l });
      for (const [c, colour] of HEATS) { a.curve(x => rate(x, ABS(c), h), { colour, width: 2.5 }); LOADS.forEach(x => a.point(x, rate(x, ABS(c), h), { colour, size: 5 })); }
      const b = g.axes({ x: { from: 0.35, to: 4.5, log: true, ticks: ticks(0.5, 1, 2, 4), label: "stress / strength, [[$sigma]]/[[$strength]]([[$T]])" }, y: { from: 1e-4, to: 1e7, log: true, ticks: decades(-4, 6, 2), label: "[[$rate]] exp[[[$Q]]′/([[$R]][[$T]])], relative" }, box: r });
      b.curve(x => reduced(f, 100 * x, MID, h)[1], { colour: "soft", width: 6 }); for (const [c, colour] of HEATS) LOADS.forEach(x => b.point(...reduced(f, x, ABS(c), h), { colour, size: 5 }));
    },
    legend: () => [["line", "blue", "550 °C. Dots: five stresses"], ["line", "ink", "600 °C"], ["line", "red", "650 °C"], ["thick", "soft", "second graph: common curve, the function exp Φ"]],
    values: ({ h, f }) => [[num(MODELS[f][1](h), 0) + " kJ/mol", f === "one" ? "[[$Q]]′ = [[$QD]] − [[$baseexponent]] [[$strengthdrop]]" : "[[$Q]]′ = [[$Q]]_{f} − *m*_{1} [[$strengthdrop]]"], [[550, 650].map(c => num(100 * falls(h, ABS(c), MID), 0)).join(" and ") + " MPa", "strength [[$strength]] at 550 and 650 °C, 100 MPa at 600 °C"]],
    caption: ({ f }) => `Calculation with ${f === "one" ? "equation [[:e7]] for the assumed function [[$form]] ∝ exp(4[[$sigma]]/[[$strength]]), [[$baseexponent]] = 3 and [[$QD]] = 280 kJ/mol" : "two power laws with the assumed values *m*_{1} = 5, *m*_{2} = 12 and [[$Q]]_{f} = 300 kJ/mol. [[$Q]]_{g} follows from [[$strengthdrop]] by equation [[:e9]]"}. No test results are shown. The stress is divided by the strength at its temperature, and the creep rate by the remaining temperature dependence. All points then lie on one curve. This is so for both laws. That the points lie on one curve therefore does not show which of them applies, if the function Φ is not known.`
  });

  // ---------------------------------------------------------------- [[rapid-changes]]
  const changed = (h, q) => { const B = 10 * log(1 + q / 100); return { B, C: B / (1 + h) }; }; // logarithms of the creep rates after an increase of the stress by q %, relative to A, for the product h
  Book.figure("duration-solution", {
    alt: "Graphical solution of the equation that contains the creep rate on both sides, before and after an increase of the stress", height: 420,
    controls: { h: { label: "Product [[$ratioeffect]][[$durationeffect]]", min: 0, max: 3, step: 0.1, value: 1 }, q: { label: "Increase of the stress in %", min: 5, max: 30, step: 1, value: 20 } },
    draw({ h, q }, g) {
      const { B, C } = changed(h, q), a = g.axes({ x: { from: -0.5, to: 3, ticks: ticks(0, 1, 2, 3), label: "value of *L* inserted in the strength, minus *L*_{0}" }, y: { from: -1, to: 3, ticks: ticks(-1, 0, 1, 2, 3), label: "right side of equation [[:e3]], minus *L*_{0}" } });
      a.line([[-0.5, -0.5], [3, 3]], { colour: "ink", width: 1.5 }); a.curve(x => -h * x, { colour: "soft", width: 2.5 }); a.curve(x => B - h * x, { colour: "blue", width: 3 });
      if (B > 0.35) g.arrow(a.X(0), a.Y(0) - 8, a.X(0), a.Y(B) + 9, { colour: "gold", width: 2.5 });
      a.line([[0, 0], [C, 0], [C, C]], { colour: "red", dash: true, width: 2 });
      a.point(0, 0, { colour: "ink" }).point(0, B, { colour: "gold" }).point(C, C, { colour: "red" });
      a.label(0, 0, "A", { dy: 24, at: "middle", bold: true }); a.label(0, B, "B", { dx: 11, dy: -9, bold: true }); a.label(C, C, "C", { dx: 3, dy: -13, at: "middle", bold: true });
    },
    legend: () => [["line", "ink", "both sides equal: solutions of equation [[:e3]]"], ["line", "soft", "right side before the increase, slope −[[$ratioeffect]][[$durationeffect]]. A: minimum creep rate *L*_{0}"], ["line", "blue", "right side at the higher stress"], ["arrow", "gold", "A to B: rapid change in one specimen, which keeps the strength of A. Height [[$rapidexponent]] Δ[[$logstress]]"], ["dash", "red", "A and C: comparison of the minimum creep rates of two specimens, each tested at one stress. Height of C: [[$minexponent]] Δ[[$logstress]]"]],
    values: ({ h, q }) => { const { B, C } = changed(h, q); return [["10", "[[$rapidexponent]] = [[$baseexponent]] + [[$ratioeffect]]"], [num(10 / (1 + h), 1), "[[$minexponent]] = [[$rapidexponent]]/(1 + [[$ratioeffect]][[$durationeffect]])"], [num(exp(B - C), 2), "creep rate at B / creep rate at C"]]; },
    caption: ({ h }) => `Calculation with equation [[:e3]] at one temperature for [[$baseexponent]] + [[$ratioeffect]] = 10 and linear functions *F* and [[$durationlaw]], an assumed example. *L* = ln [[$minrate]], and Δ[[$logstress]] is the increase of ln [[$sigma]]. ${h ? "For [[$ratioeffect]][[$durationeffect]] > 0 a separate test at the higher stress is faster and leaves less time for the decrease of the strength. Its minimum creep rate C is therefore lower than B. The specimen at B does not reach C by further creep: its strength has already decreased, and in this law it does not increase again." : "For [[$ratioeffect]][[$durationeffect]] = 0 the duration has no influence on the creep rate. A separate test at the higher stress then has the creep rate of B."}`
  });

  const SLOWLY = (x, c, late) => { // logarithms of strength and creep rate at the time x after the stress has increased by 25 %, time in units of the adaptation time
    const d = log(1.25), on = x >= 0 ? 1 : 0, part = on * (1 - exp(-max(x, 0))), s = c * d * part;
    return { stress: on * d, strength: s, rate: (late ? on * d + 2 * d * part : 3 * on * d) + 7 * (on * d - s) };
  };
  Book.figure("change-history", {
    alt: "Stress, strength and creep rate against time for a rapid increase of the stress in a creep test", height: 560,
    controls: { c: { label: "Part of the change of the stress that the strength follows, *γ*", min: 0, max: 1, step: 0.05, value: 0.5 } },
    choices: { r: { label: "Density of the mobile dislocations", options: [["now", "density follows the stress at once"], ["late", "density follows with a delay"]], value: "now" } },
    draw({ c, r }, g) {
      const late = r === "late", T = { from: -1.5, to: 5 }, times = [...range(0, 29).map(i => -1.5 + i * 0.05), -1e-9, 0, ...range(1, 200).map(i => i * 0.025)], f = times.map(x => [x, SLOWLY(x, c, late)]), wide = g.width >= NARROW, right = g.width - (wide ? 120 : 62);
      const strip = (top, h, y, label) => g.axes({ x: { ...T, ticks: ticks(-1, 0, 1, 2, 3, 4), label }, y, box: [54, top, right, top + h] });
      const a = strip(34, 62, { from: 0.9, to: 1.35, ticks: ticks(1, 1.25), label: "stress [[$sigma]]/[[$sigma]]_{0}" }, " "), b = strip(164, 62, { from: 0.9, to: 1.35, ticks: ticks(1, 1.25), label: "strength / strength before the change" }, " ");
      a.line(f.map(([x, v]) => [x, exp(v.stress)]), { colour: "ink", width: 2.5 }); b.line(f.map(([x, v]) => [x, exp(v.strength)]), { colour: "gold", width: 2.5 });
      const m = strip(294, 210, { from: 0.7, to: 12, log: true, ticks: ticks(1, 2, 5, 10), label: "creep rate [[$rate]] / [[$rate]]_{0}" }, "time after the change / adaptation time"), B = exp(SLOWLY(0, c, late).rate), C = 1.25 ** (3 + 7 * (1 - c));
      m.line([[0, C], [5, C]], { colour: "red", dash: true, width: 1.5 }); m.line([[0, B], [5, B]], { colour: "blue", dash: true, width: 1.5 }); m.line(f.map(([x, v]) => [x, exp(v.rate)]), { colour: "ink", width: 3 });
      m.point(0, B, { colour: "blue" }); m.point(5, C, { colour: "red" }); const near = Math.abs(log(B / C)) < 0.24, t = wide ? ["B, exponent [[$rapidexponent]]", "C, exponent [[$minexponent]]"] : ["B, [[$rapidexponent]]", "C, [[$minexponent]]"];
      m.label(5, B, t[0], { dx: 10, dy: near ? (B >= C ? -6 : 17) : 5 }); m.label(5, C, t[1], { dx: 10, dy: near ? (B >= C ? 17 : -6) : 5 });
    },
    legend: ({ c }) => [["line", "ink", "stress, and creep rate that follows from it"], ["line", "gold", c ? "strength, which adapts with a delay" : "strength, which keeps its value for *γ* = 0"], ["dash", "blue", "B (dot): creep rate directly after the change, exponent [[$rapidexponent]]"], ["dash", "red", "C (dot): minimum creep rate at the higher stress, exponent [[$minexponent]]"]],
    values: ({ c, r }) => [[r === "late" ? "8" : "10", r === "late" ? "[[$rapidexponent]] = 1 + [[$ratioeffect]], constant density and strength" : "[[$rapidexponent]] = [[$baseexponent]] + [[$ratioeffect]], constant strength"], [num(3 + 7 * (1 - c), 1), "[[$minexponent]] = [[$baseexponent]] + [[$ratioeffect]] (1 − *γ*)"], [num(1.25 ** ((r === "late" ? 8 : 10) - 3 - 7 * (1 - c)), 2), "creep rate at B / creep rate at C"]],
    caption: ({ c, r }) => `Calculation with equations ${r === "late" ? "[[:e5]] and [[:e6]] for C, and with the statement on constant density and strength in this section for B," : "[[:e5]] to [[:e7]]"} for [[$baseexponent]] = 3, [[$ratioeffect]] = 7 and an increase of the stress from [[$sigma]]_{0} to 1.25 [[$sigma]]_{0}. *F* and *g* are linear, an assumed example, so that the exponents of a small change also hold for this one. ${r === "late" ? "Both statements are proved." : "The theorem gives B and C."} ${!c && r === "now" ? "For *γ* = 0 both are equal, and the creep rate stays at B." : "The exponential approach between B and C is an assumption."} ${r === "late" ? "Here the density also keeps its value during the change and then adapts with the same adaptation time as the strength. Only the velocity responds at once." : "A test with separate specimens at both stresses measures C, and a rapid change measures B."}`
  });

  const exposed = (x, e) => 5 * x + 1.5 * x * x + 0.5 * log(e), HIGHER = log(1.78), steady = exposed(HIGHER, 1) / HIGHER; // logarithm of the creep rate at the exposure e w_1, and its mean slope at w_1
  Book.figure("exposure-chord", {
    alt: "Creep rates of two tests with different exposure, and the slope at constant exposure", height: 400,
    controls: { w: { label: "Exposure of the second test / exposure of the first, *w*_{2}/*w*_{1}", min: 1, max: 20, step: 1, value: 5 } },
    draw({ w }, g) {
      const N = exposed, x2 = HIGHER, a = g.axes({ x: { from: -0.12, to: 0.72, ticks: [], label: "logarithm of the stress, [[$logstress]]" }, y: { from: -1, to: 6, ticks: ticks(0, 2, 4, 6), label: "*N*([[$logstress]], *w*) − *L*_{1}" } });
      a.curve(x => N(x, 1), { colour: "blue", width: 3 }); a.curve(x => N(x, w), { colour: "gold", width: 2.5 }); 
      a.line([[0, 0], [x2, N(x2, w)]], { colour: "red", width: 2.5 }); a.line([[0, 0], [x2, N(x2, 1)]], { colour: "ink", dash: true, width: 1.5 });
      const at = (steady - 5) / 3, tip = e => [at + e, N(at, 1) + steady * e]; a.line([tip(-0.09), tip(0.09)], { colour: "violet", width: 4 }); a.point(at, N(at, 1), { colour: "violet", size: 5 });
      a.point(0, 0, { colour: "red" }).point(x2, N(x2, w), { colour: "red" }); if (w > 1) a.point(x2, N(x2, 1), { colour: "ink", open: true });
      a.label(0, 0, "*L*_{1}", { dx: 9, dy: 18 }); a.label(x2, N(x2, w), "*L*_{2}", { dx: -2, dy: -13, at: "middle" }); a.label(0, -1, "[[$logstress]]_{1}", { at: "middle", dy: 20 }); a.label(x2, -1, "[[$logstress]]_{2}", { at: "middle", dy: 20 });
    },
    legend: ({ w }) => [["dot", "red", "the two measured creep rates: *L*_{1} after the exposure *w*_{1}, *L*_{2} after *w*_{2}"], ["line", "blue", "creep rate at the exposure *w*_{1}"], ["line", "gold", w > 1 ? "creep rate at the longer exposure *w*_{2}" : "creep rate at the exposure *w*_{2} = *w*_{1}"], ...(w > 1 ? [["open", "ink", "creep rate at [[$logstress]]_{2} and *w*_{1}, not measured. It is not above *L*_{2}"]] : []), ["line", "red", "measured slope, right side of equation [[:e8]]"], ["dash", "ink", "chord between the two stresses at the exposure *w*_{1}"], ["line", "violet", "tangent to the blue curve that is parallel to this chord (mean value theorem). Dot: point of contact"]],
    values: ({ w }) => [[num(exposed(HIGHER, w) / HIGHER, 1), "measured slope between the two tests"], [num(steady, 1), "exponent at the exposure *w*_{1}, slope of the violet tangent"]],
    caption: ({ w }) => `Calculation for the assumed function *N* = 5[[$logstress]] + 1.5[[$logstress]]^{2} + 0.5 ln(*w*/*w*_{1}), with [[$logstress]] = 0 at the lower stress and a ratio of the stresses of 1.78. ${w > 1 ? "The longer exposure of the test at the higher stress raises *L*_{2} and steepens the measured slope. The slope is therefore an upper bound of the exponent at constant exposure at one stress between the two." : "For equal exposures the measured slope is equal to the exponent at constant exposure at one stress between the two."}`
  });

  // ---------------------------------------------------------------- open questions
  const SPREAD = 8, WEAK = 40, TOP = 1.1, REGIONS = Math.floor(WEAK * TOP ** SPREAD + 0.5); // regions whose strength is below the stress s: WEAK s^8, as in law (b). Drawn up to the strength TOP
  const ORDER = range(0, REGIONS - 1).map(i => [Math.sin(91.7 * (i + 1)) * 1e4 % 1, ((i + 0.5) / WEAK) ** (1 / SPREAD)]).sort(([a], [b]) => a - b).map(([, h]) => h), THRESHOLD = 8 / 11; // in an arbitrary order
  const after = { threshold: (x, n = 11) => max((x - (1 - 3 / n)) / (3 / n), 0) ** 3, spread: (x, n = 11) => x ** n, bypass: (x, n = 11) => x ** 3 * exp((n - 3) * (x - 1)) };
  Book.figure("exponent-origins", {
    alt: "Three possible origins of a high exponent: a threshold stress, a wide distribution of strengths, and thermally activated bypass", height: tall(3, 262),
    controls: { x: { label: "Stress after the change, [[$sigma]]/[[$sigma]]_{0}", min: 0.6, max: 1, step: 0.05, value: 0.9 } },
    draw({ x }, g) {
      const names = ["(a) threshold stress", "(b) distributed strengths", "(c) thermal bypass"];
      boxes(g, 3, 262).forEach((box, k) => {
        const a = g.axes({ x: { from: 0, to: 10, ticks: [], label: "position in the glide plane" }, y: { from: 0, to: 1.75, ticks: [[0, "0"], [1, "1"]], label: names[k] }, box }), post = (i, h, c, fade) => g.raw(`<rect x="${a.X(i + 0.22).toFixed(1)}" width="${(a.X(0.56) - a.X(0)).toFixed(1)}" y="${a.Y(h).toFixed(1)}" height="${(a.Y(0) - a.Y(h)).toFixed(1)}" fill="var(--${c})" fill-opacity="${fade}"/>`);
        if (k === 0) { a.area([[0, 0], [0, THRESHOLD], [10, THRESHOLD], [10, 0]], { colour: "soft", fade: 0.35 }); if (x > THRESHOLD) a.area([[0, THRESHOLD], [0, x], [10, x], [10, THRESHOLD]], { colour: "blue", fade: 0.9 }); a.label(5, 0.3, "[[$sigma]]_{th}", { at: "middle" }); }
        if (k === 1) { const w = 10 / REGIONS; a.area([[0, 0], ...ORDER.flatMap((h, i) => h > x ? [[i * w, h], [(i + 1) * w, h]] : [[i * w, 0], [(i + 1) * w, 0]]), [10, 0]], { colour: "soft", fade: 0.45 }); ORDER.forEach((h, i) => h <= x && a.area([[i * w, 0], [i * w, h], [(i + 1) * w, h], [(i + 1) * w, 0]], { colour: "blue", fade: 0.9 })); }
        if (k === 2) { for (const i of [1, 4, 7]) { post(i + 0.5, 1.45, "soft", 0.45); g.raw(`<path d="M${a.X(i + 0.4).toFixed(1)} ${a.Y(x).toFixed(1)}C${a.X(i + 0.5).toFixed(1)} ${a.Y(1.87).toFixed(1)} ${a.X(i + 1.5).toFixed(1)} ${a.Y(1.87).toFixed(1)} ${a.X(i + 1.6).toFixed(1)} ${a.Y(x).toFixed(1)}" fill="none" stroke="var(--blue)" stroke-width="2"/>`); g.arrow(a.X(i + 1.56), a.Y(x) - 8, a.X(i + 1.6), a.Y(x) - 1, { colour: "blue", width: 2, head: 7 }); } }
        a.line([[0, x], [10, x]], { colour: "red", width: 2.5 });
      });
    },
    legend: ({ x }) => [["line", "red", "stress [[$sigma]]"], ["area", "soft", "resistance against glide. (a): equal everywhere. (b): different from place to place. (c): equal obstacles above the stress"], ["full", "blue", `${x > THRESHOLD ? "(a): excess over the threshold, which drives creep." : "(a): absent, because the stress is below the threshold."} (b): regions that the stress overcomes`], ["arrow", "blue", "(c): passage over an obstacle with thermal activation"]],
    values: ({ x }) => [[x > THRESHOLD ? tiny(after.threshold(x)) : "0", "(a) creep rate relative to that at [[$sigma]]_{0}"], [tiny(after.spread(x)), "(b) the same"], [tiny(after.bypass(x)), "(c) the same"], [tiny(x ** SPREAD), "(b) number of regions that are overcome, relative to that at [[$sigma]]_{0}"]],
    caption: () => `Sketch of three possible origins, not to scale. Which of them applies to Grade 91 steel is not known. Vertical axes: stress and resistance, relative to [[$sigma]]_{0}. The creep rates are calculated from equation [[:e1]] with [[$baseexponent]] = 3 and the exponent 11 at [[$sigma]]_{0}. If the stress decreases, creep stops in (a) at the threshold stress [[$sigma]]_{th} = ${num(THRESHOLD, 2)} [[$sigma]]_{0}. In (b) the number of regions that are overcome decreases with the eighth power of the stress, and creep does not stop. The drawing contains ${REGIONS} regions with this distribution, up to the strength ${num(TOP, 1)} [[$sigma]]_{0}. In (c) a passage becomes less frequent, because the barrier is higher. The power distribution of the strengths in (b) is an assumption.`
  });

  const THREE = ["boundary", "inside", "primary"];
  const LOOSE = [[-34, -34, 1, 45], [14, -46, -1, -45], [46, 2, 1, -45], [-4, -8, -1, 45], [-44, 14, 1, -45], [26, 30, -1, 45], [-18, 42, 1, 45]]; // dislocations: place, sign, and angle of the glide plane to the horizontal in degrees
  /** Shear stress on a glide plane at the angle p under a vertical tension of 1, and the direction in which a dislocation of the sign s glides: [x, y] with y upwards. */
  const shear = p => Math.sin(Math.PI * p / 90) / 2, glide = ([, , s, p]) => [Math.cos, Math.sin].map(f => s * Math.sign(shear(p)) * f(Math.PI * p / 180));
  const arrow = (g, d, c, tip) => { g.raw(`<path d="${d}" fill="none" stroke="var(--${c})" stroke-width="2"/>`); g.arrow(...tip, { colour: c, width: 2, head: 7 }); };
  Book.figure("low-stress-origins", {
    alt: "Three possible mechanisms of a creep rate proportional to the stress: diffusion, dislocations at constant density, and primary creep", height: tall(3, 250),
    draw(_, g) {
      const small = g.width < NARROW, w = small ? g.width : g.width / 3;
      THREE.forEach((kind, k) => {
        const cx = small ? w / 2 : w * (k + 0.5), cy = (small ? 250 * k : 0) + 142, R = 74, hex = range(0, 5).map(i => [cx + R * Math.cos(Math.PI * i / 3), cy + R * 0.95 * Math.sin(Math.PI * i / 3)]), title = ["Diffusion", "Dislocations, constant density", "Primary creep"][k];
        g.text(cx, cy - 122, title, { at: "middle", bold: true });
        if (kind === "primary") {
          const a = g.axes({ x: { from: 0, to: 10, ticks: [], label: "time [[$t]]" }, y: { from: 0, to: 1, ticks: [], label: "creep rate [[$rate]]" }, box: [cx - 84, cy - 66, cx + 90, cy + 66] });
          a.curve(t => 0.9 * (1 + 4 * t) ** (-2 / 3), { colour: "blue", width: 3 }); a.point(7.5, 0.9 * 31 ** (-2 / 3), { colour: "red" }); a.label(7.5, 0.9 * 31 ** (-2 / 3), "end of the test", { at: "middle", dy: -14 }); return;
        }
        g.raw(`<path d="M${hex.map(p => p.map(v => v.toFixed(1)).join(" ")).join("L")}Z" fill="var(--wash)" stroke="var(--ink)" stroke-width="2"/>`);
        for (const s of [-1, 1]) g.arrow(cx, cy + s * (R * 0.82 + 8), cx, cy + s * (R * 0.82 + 34), { colour: "red", width: 3 });
        if (kind === "boundary") for (const s of [-1, 1]) for (const v of [-1, 1]) {
          arrow(g, `M${cx + s * 65} ${cy + v * 15}Q${cx + s * 20} ${cy + v * 16} ${cx + s * 15} ${cy + v * 50}`, "blue", [cx + s * 15.6, cy + v * 46, cx + s * 14, cy + v * 58]); // from a lateral boundary to one under tension
          g.arrow(cx + s * (R + 7), cy + v * 12, cx + s * (R * 0.5 + 15), cy + v * (R * 0.82 - 4), { colour: "gold", width: 2, head: 7 });
        }
        else LOOSE.forEach(d => { const [x, y, s, p] = d, X = cx + x, Y = cy + y, [u, v] = glide(d); g.raw(`<path d="M${X - 7} ${Y + 5}h14M${X} ${Y + 5}v-13" transform="rotate(${(s < 0 ? 180 : 0) - p} ${X} ${Y})" stroke="var(--blue)" stroke-width="2.5" fill="none"/>`); g.arrow(X + 10 * u, Y - 10 * v, X + 25 * u, Y - 25 * v, { colour: "soft", width: 1.8, head: 5 }); });
      });
    },
    legend: () => [["arrow", "red", "stress on the grain"], ["arrow", "blue", "diffusion of atoms through the grain, from the lateral boundaries to those under tension"], ["arrow", "gold", "diffusion of atoms along the grain boundaries, to the same places"], ["tee", "blue", "dislocations whose number does not change with the stress"], ["arrow", "soft", "glide of the dislocations, on planes inclined to the direction of the tension"], ["line", "blue", "primary creep: the rate still decreases when the test ends (red dot)"]],
    caption: () => "Sketches of the three explanations, not to scale. Diffusion: the grain becomes longer, and a larger grain creeps more slowly. Dislocations at constant density: the velocity is proportional to the stress, and the size of the grains has no influence. Primary creep: the rate at the end of the test is no minimum creep rate. Which of them applies to ferritic steels is the open question."
  });

  const pair = (x, n = 10) => x + x ** n, extrapolated = (x, n = 10, at = 2) => pair(at, n) * (x / at) ** ((at + n * at ** n) / pair(at, n));
  const wide = x => pair(x) / extrapolated(x) > 1.6; // the two creep rates are far enough from each other for an arrow
  Book.figure("low-stress-rates", {
    alt: "Creep rate against stress for two parallel mechanisms, with the extrapolation from tests at high stress", height: 420,
    controls: { x: { label: "Stress in service / stress of equal rates, [[$sigma]]/[[$sigma]]_{×}", min: 0.3, max: 1.2, step: 0.05, value: 0.6 } },
    draw({ x }, g) {
      const a = g.axes({ x: { from: 0.25, to: 3, log: true, ticks: ticks(0.3, 0.5, 1, 1.5, 2, 3), label: "stress [[$sigma]] / [[$sigma]]_{×}" }, y: { from: 1e-6, to: 1e5, log: true, ticks: decades(-6, 4, 2), label: "creep rate [[$rate]], relative" } });
      a.area([[1.5, 1e-6], [1.5, 1e5], [2.6, 1e5], [2.6, 1e-6]], { colour: "soft", fade: 0.14 }); a.label(1.98, 1e-6, "tests", { at: "middle", dy: -10, soft: true });
      a.curve(v => v, { colour: "gold", width: 1.8 }); a.curve(v => extrapolated(v), { colour: "red", dash: true, width: 2 }); a.curve(v => pair(v), { colour: "blue", width: 3.5 });
      if (wide(x)) g.arrow(a.X(x), a.Y(extrapolated(x)) - 7, a.X(x), a.Y(pair(x)) + 8, { colour: "ink" }); a.point(x, extrapolated(x), { colour: "red" }); a.point(x, pair(x), { colour: "blue" });
    },
    legend: ({ x }) => [["line", "blue", "sum of two parallel mechanisms with the exponents 1 and 10"], ["line", "gold", "mechanism with the exponent 1 alone"], ["dash", "red", "power law with the exponent at 2[[$sigma]]_{×}, extrapolated"], ["area", "soft", "range of stress of the tests"], ["dot", "blue", "creep rate at the stress in service"], ["dot", "red", "creep rate at this stress from the extrapolation"], ...(wide(x) ? [["arrow", "ink", "difference between extrapolation and creep rate"]] : [])],
    values: ({ x }) => [[num((x + 10 * x ** 10) / pair(x), 1), "stress exponent [[$n]] at the stress in service"], [count(pair(x) / extrapolated(x)), "creep rate / extrapolated creep rate"]],
    caption: () => "Calculation for two parallel power laws with assumed exponents 1 and 10. [[$sigma]]_{×}: stress at which their rates are equal. If a mechanism of steady creep with the exponent 1 acts in parallel, the extrapolation from high stress underestimates the creep rate at low stress. Whether it does so in ferritic steels, and at which stress, is not known."
  });

  const dissolved = (w, H) => 6 + H / 2 * w / (1 - w);
  Book.figure("particle-theta", {
    alt: "Temperature dependence of a strength against the dissolved part of the particles", height: 400,
    controls: { H: { label: "Heat of solution *H* in kJ/mol", min: 20, max: 200, step: 2, value: 78 } },
    draw({ H }, g) {
      const a = g.axes({ x: { from: 0, to: 0.9, ticks: ticks(0, 0.2, 0.4, 0.6, 0.8), label: "dissolved part of the particles, *w*/*f*_{0}" }, y: { from: 0, to: 100, ticks: ticks(0, 20, 40, 60, 80, 100), label: "temperature dependence [[$strengthdrop]], kJ/mol" } }), x = v => (v - 6) / (v - 6 + H / 2);
      a.area([[0, 40], [0, 55], [0.9, 55], [0.9, 40]], { colour: "gold", fade: 0.22 }); a.across(6, { colour: "ink" }); a.curve(w => dissolved(w, H), { colour: "blue", width: 3, points: 400 }); a.curve(w => dissolved(w, H), { colour: "red", width: 4, from: x(40), to: x(55) });
      for (const v of [40, 55]) { a.line([[x(v), 0], [x(v), v]], { colour: "red", width: 1.5, dash: true }); a.point(x(v), v, { colour: "red" }); }
    },
    legend: ({ H }) => [["line", "blue", `equation [[:e2]] with *H* = ${H} kJ/mol`], ["area", "gold", "values of 40 to 55 kJ/mol, the first of the two conditions for support"], ["dash", "ink", "[[$modulusdrop]] = 6 kJ/mol: no particle dissolves"], ["line", "red", "part of the curve in this range"], ["dash", "red", "limits of the dissolved part for this range (dots)"]],
    values: ({ H }) => { const x = v => (v - 6) / (v - 6 + H / 2); return [[`${num(100 * x(40), 0)} to ${num(100 * x(55), 0)} %`, "of the particles dissolved for [[$strengthdrop]] = 40 to 55 kJ/mol"], [num(dissolved(0.5, H), 0) + " kJ/mol", "[[$strengthdrop]] if half of the particles are dissolved"]]; },
    caption: () => "Calculation with equation [[:e2]] for [[$modulusdrop]] = 6 kJ/mol. *w*: dissolved volume fraction at the temperature considered, *f*_{0}: volume fraction if nothing is dissolved. The strength law is a proposal. *H* and *w* of the particles in Grade 91 steel have to be taken from an equilibrium calculation, which has not been made here."
  });

  const GRID = range(0, 15).map(i => [(i % 4 + 0.5) / 4, (Math.floor(i / 4) + 0.5) / 4]), LEFT = new Set([0, 2, 5, 7, 8, 10, 13, 15]);
  const PINS = { fine: [-0.125, 0.125, 0.375, 0.625, 0.875, 1.125], dissolved: [-0.125, 0.375, 0.875, 1.375], coarse: [-0.25, 0.25, 0.75, 1.25] }; // particles of the row that holds the dislocation, the outer ones beside the cell, as parts of its side
  const COARSE = [[0.25, 0.375], [0.75, 0.375], [0.22, 0.83], [0.71, 0.83]], BOW = 0.31; // radius of curvature of the dislocation: one stress, one radius
  const bow = (pins, u) => { const i = pins.findIndex((p, k) => u <= pins[k + 1]), h = (pins[i + 1] - pins[i]) / 2; return sqrt(BOW ** 2 - (u - pins[i] - h) ** 2) - sqrt(BOW ** 2 - h ** 2); }; // distance of the line from the row of particles
  const held = (g, x, y, w, pins) => g.raw(`<path d="M${[...range(0, 100).map(i => i / 100), ...pins.filter(p => p > 0 && p < 1)].sort((a, b) => a - b).map(u => `${(x + u * w).toFixed(1)} ${(y - w * bow(pins, u)).toFixed(1)}`).join("L")}" fill="none" stroke="var(--red)" stroke-width="2.5" stroke-linejoin="round"/>`);
  Book.figure("particle-origins", {
    alt: "Two possible origins of a strength that decreases: particles that dissolve at a higher temperature, and particles that coarsen during a longer test", height: w => w < NARROW ? 486 : 268,
    draw(_, g) {
      const small = g.width < NARROW, a = small ? min((g.width - 62) / 2, 150) : min((g.width - 170) / 4, 160), gap = small ? 58 : 46, block = 2 * a + gap;
      const row = 0.375, particle = (x, y, u, v, r, gone) => g.raw(`<circle cx="${(x + u * a).toFixed(1)}" cy="${(y + v * a).toFixed(1)}" r="${r}" ${gone ? `fill="none" stroke="var(--soft)" stroke-dasharray="2 2"` : `fill="var(--blue)"`}/>`);
      const fine = (x, y, gone) => { held(g, x, y + a * row, a, gone ? PINS.dissolved : PINS.fine); GRID.forEach(([u, v], i) => particle(x, y, u, v, 5, gone && !LEFT.has(i))); };
      const coarse = (x, y) => { held(g, x, y + a * row, a, PINS.coarse); COARSE.forEach(([u, v]) => particle(x, y, u, v, 10)); };
      [["Dissolution", "low temperature", "high temperature", x => x], ["Coarsening", "short test", "long test"]].forEach(([title, from, to], k) => {
        const x = small ? (g.width - block) / 2 : k ? g.width - block - 4 : 4, y = (small ? k * 246 : 0) + 44, x2 = x + a + gap;
        g.text(x + block / 2, y - 26, title, { at: "middle", bold: true }); for (const u of [x, x2]) g.raw(`<rect x="${u}" y="${y}" width="${a}" height="${a}" fill="var(--wash)" stroke="var(--ink)"/>`);
        fine(x, y, false); k ? coarse(x2, y) : fine(x2, y, true); g.arrow(x + a + 8, y + a / 2, x2 - 8, y + a / 2, { colour: "ink" });
        g.text(x + a / 2, y + a + 20, from, { at: "middle" }); g.text(x2 + a / 2, y + a + 20, to, { at: "middle" });
      });
    },
    legend: () => [["dot", "blue", "particle"], ["open", "soft", "particle that has dissolved"], ["line", "red", "dislocation, held at the particles and bowed between them, at the same stress in all drawings"], ["arrow", "ink", "change with the temperature, or with the duration of the test"]],
    caption: () => "Sketch of two possible origins of a low strength in slow tests at high temperature, not to scale. Neither is established for Grade 91 steel. Dissolution: the volume fraction decreases with the temperature at a constant radius of the particles. With the proposed law of the strength, [[$strengthdrop]] is then above [[$modulusdrop]], equation [[:e2]]. Coarsening: the volume fraction is constant, and fewer and larger particles remain after a longer time. The strength before softening can then be proportional to the modulus. In both cases the spacing increases. At the same stress the dislocation has the same radius of curvature, and a longer segment is closer to the semicircle at which it passes the particles. If a change of the temperature is too rapid for dissolution and for coarsening, both give a [[$strengthdrop]] equal to [[$modulusdrop]], and the test does not separate them. It separates both from a strength that decreases faster than the modulus at constant microstructure. The volume fraction distinguishes the two: it decreases in the first case and is constant in the second."
  });

  Book.figure("line-shapes", {
    alt: "Straight parallel dislocations in a plane model and curved dislocations in three dimensions", height: w => w < NARROW ? 556 : 292,
    draw(_, g) {
      const small = g.width < NARROW, a = 176, dx = 62, dy = -40, P = (x0, y0) => (x, y, z) => [x0 + x * a + z * dx, y0 - y * a + z * dy]; // cube in oblique projection
      const path = (p, points, colour, width, dash) => g.raw(`<path d="M${points.map(q => p(...q).map(v => v.toFixed(1)).join(" ")).join("L")}" fill="none" stroke="var(--${colour})" stroke-width="${width}"${dash ? ` stroke-dasharray="${dash}"` : ""} stroke-linejoin="round"/>`);
      const smooth = (p, f, colour) => path(p, range(0, 60).map(i => f(i / 60)), colour, 2.8);
      ["Model of parallel dislocations", "Dislocations in three dimensions"].forEach((title, k) => {
        const x0 = small ? (g.width - a - dx) / 2 : (k + 0.5) * g.width / 2 - (a + dx) / 2, y0 = (small ? 278 * k : 0) + 256, p = P(x0, y0), { sin, cos, PI } = Math;
        g.text(x0 + (a + dx) / 2, y0 - 234, title, { at: "middle", bold: true });
        for (const q of [[[0, 0, 0], [0, 0, 1], [1, 0, 1]], [[0, 0, 1], [0, 1, 1]]]) path(p, q, "soft", 1, "3 4");
        if (!k) [[0.14, 0.82, 1], [0.5, 0.9, -1], [0.82, 0.7, 1], [0.34, 0.54, -1], [0.66, 0.42, 1], [0.12, 0.3, 1], [0.46, 0.16, -1], [0.86, 0.14, -1]].forEach(([x, y, s]) => { path(p, [[x, y, 0], [x, y, 1]], "blue", 2.8); const [X, Y] = p(x, y, 0); g.raw(`<path d="M${X - 7} ${Y + 5 * s}h14M${X} ${Y + 5 * s}v${-12 * s}" stroke="var(--blue)" stroke-width="2.4" fill="none"/>`); });
        else {
          smooth(p, t => [0.15 + 0.5 * sin(PI * t) * 0.5, 0.82, t], "blue"); smooth(p, t => [t, 0.3 + 0.16 * sin(2 * PI * t), 0.25], "blue"); smooth(p, t => [0.72 - 0.34 * sin(PI * t), 0.1, t], "blue"); smooth(p, t => [1, 0.55, 0].map((v, i) => [1 - 0.55 * sin(PI * t) * 0.9, 0.62, t][i]), "blue");
          smooth(p, t => [0.6 + 0.24 * cos(2 * PI * t), 0.84, 0.5 + 0.36 * sin(2 * PI * t)], "gold");
        }
        path(p, [[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0], [0, 0, 0]], "ink", 1.5); path(p, [[0, 1, 0], [0, 1, 1], [1, 1, 1], [1, 1, 0]], "ink", 1.5); path(p, [[1, 0, 0], [1, 0, 1], [1, 1, 1]], "ink", 1.5);
      });
    },
    legend: () => [["line", "blue", "dislocation line. In the model of parallel dislocations all lines are straight and perpendicular to the plane of the calculation"], ["line", "gold", "closed loop, which is only possible in three dimensions"], ["tee", "blue", "end of an edge dislocation on the front face. Turned by 180°: opposite sign"], ["line", "ink", "edges of the part of the crystal that is drawn"], ["dash", "soft", "hidden edges"]],
    caption: () => "Sketch, not to scale. A straight dislocation keeps its length while it moves. A curved one can change its length, and the line energy then acts on its motion. The line energy per unit length contains the logarithm of a large length. If the length is proportional to [[$G]]/[[$sigma]], the creep rate can contain a power of this logarithm, and equation [[:e1]] follows. The theorem for the exponent [[$velocitypower]] + 2 covers only the first case. Whether the second has a steady creep rate with an exponent near 3 is the open question."
  });

  Book.figure("line-energy", {
    alt: "Stress exponent with the logarithmic correction against the ratio of stress and shear modulus", height: 380,
    controls: { j: { label: "Power of the logarithm in the creep rate, *j*", min: -2, max: 3, step: 0.5, value: 1 } },
    draw({ j }, g) {
      const a = g.axes({ x: { from: 1e-5, to: 1e-2, log: true, ticks: decades(-5, -2), label: "stress / shear modulus, [[$sigma]]/[[$G]]" }, y: { from: 2, to: 4, ticks: ticks(2, 2.5, 3, 3.5, 4), label: "stress exponent [[$n]]" } });
      a.area([[1e-4, 2], [1e-4, 4], [1e-3, 4], [1e-3, 2]], { colour: "soft", fade: 0.14 }); a.across(3, { colour: "ink" }); a.curve(x => 3 - j / log(1 / x), { colour: "blue", width: 3 }); a.point(1e-3, 3 - j / log(1000), { colour: "blue" });
    },
    legend: ({ j }) => [["line", "blue", `equation [[:e1]] with [[$n]]_{0} = 3 and *j* = ${num(j, 1)}`], ["dash", "ink", "[[$n]]_{0} = 3, exponent without the logarithm"], ["area", "soft", "range of stress of the proposed simulation"], ["dot", "blue", "[[$sigma]] = [[$G]]/1000"]],
    values: ({ j }) => [[num(3 - j / log(1000), 2), "exponent [[$n]] at [[$sigma]] = [[$G]]/1000"], [num(3 - j / log(10000), 2), "exponent [[$n]] at [[$sigma]] = [[$G]]/10,000"]],
    caption: () => "Calculation with equation [[:e1]]. For the values of *j* shown, the logarithm of the line energy changes the exponent by less than 0.5 in the range of the proposed simulation, and the change varies slowly with the stress. With these values of *j* it does not explain exponents of 5 to 12. Equation [[:e1]] assumes that the large length in the logarithm is proportional to [[$G]]/[[$sigma]]. The value of *j* is not known."
  });

  if (typeof module !== "undefined") module.exports = { apart, arrowed, wide, WEAK, SPREAD, THRESHOLD, LOOSE, shear, glide, GRID, LEFT, COARSE, PINS, BOW, bow, changed, exposed, HIGHER, steady, ORDER, FOUND, falls, modulus, modulusTheta, MODELS, reduced, TWO, SHAPES, cubic, along, reached, START, THETA, BYPASS, barrier, path, slow, share, FORMS, SLOWLY, after, pair, extrapolated, dissolved };
}
