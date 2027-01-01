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
  Book.figure("structure-gap", {
    alt: "Creep rate against stress for a material and for one with other lengths and strengths, and the line of slope 3 that links them", height: 420,
    controls: { n: { label: "Stress exponent [[$n]] of the material between [[$sigma]]_{0} and 2[[$sigma]]_{0}", min: 1, max: 12, step: 0.5, value: 10 } },
    draw({ n }, g) {
      const a = g.axes({ x: { from: 0.6, to: 3, log: true, ticks: ticks(0.7, 1, 1.5, 2, 3), label: "stress [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 1e-3, to: 1e6, log: true, ticks: decades(-3, 6, 3), label: "creep rate [[$rate]] / [[$rate]]([[$sigma]]_{0})" } }), f = 2 ** (n - 3);
      a.curve(x => x ** n, { colour: "blue", width: 3 }); a.curve(x => f * x ** n, { colour: "gold", width: 3, dash: n === 3 });
      if (Math.abs(a.Y(1) - a.Y(f)) > 30) g.arrow(a.X(1), a.Y(1) + (n > 3 ? -8 : 8), a.X(1), a.Y(f) + (n > 3 ? 9 : -9), { colour: "ink" });
      g.arrow(a.X(1) + 8, a.Y(f) - 8 * (a.Y(f) - a.Y(f * 8)) / (a.X(2) - a.X(1)), a.X(2) - 8, a.Y(f * 8) + 8 * (a.Y(f) - a.Y(f * 8)) / (a.X(2) - a.X(1)), { colour: "red" });
      a.point(1, 1, { colour: "blue" }).point(2, 2 ** n, { colour: "blue" }).point(1, f, { colour: "gold" });
      a.label(1, 1, "A", { dx: n > 3 ? 11 : -11, dy: n > 3 ? 18 : -9, at: n > 3 ? "start" : "end", bold: true }); a.label(2, 2 ** n, "B", { dx: 11, dy: 17, bold: true }); if (n !== 3) a.label(1, f, "C", { dx: -11, dy: n > 3 ? -8 : 18, at: "end", bold: true });
    },
    legend: ({ n }) => [["line", "blue", `material considered, exponent ${num(n, 1)}. A: stress [[$sigma]]_{0}, B: stress 2[[$sigma]]_{0}`], ["line", "gold", "material with all lengths doubled and all strengths halved, C at [[$sigma]]_{0}"], ["arrow", "red", "equation [[scaling-law:e6]] of [[scaling-law]]: from C to B the creep rate increases by 2^{3}, slope 3"], ["arrow", "ink", "effect of the lengths and strengths at the same stress"]],
    values: ({ n }) => [[count(2 ** n), "creep rate at B / creep rate at A, 2^{[[$n]]}"], ["8", "creep rate at B / creep rate at C, 2^{3}"], [n === 3 ? "1" : 2 ** (n - 3) < 0.1 ? tiny(2 ** (n - 3)) : num(2 ** (n - 3), 2 ** (n - 3) < 10 ? 2 : 0), "creep rate at C / creep rate at A, 2^{[[$n]]−3}"]],
    caption: ({ n }) => `Calculation for [[$velocitypower]] = 1 and the scale factor 2. The power law of the material is an assumed example. [[$sigma]]_{0}: a reference stress. ${n === 3 ? "For [[$n]] = 3 both lines coincide: the creep rate does not change with the lengths and strengths." : "B is reached from C with the slope 3, and from A with the slope [[$n]]. If these slopes differ, A and C cannot coincide: the creep rate depends on a length or a strength."}`
  });

  // ---------------------------------------------------------------- [[scaling-law]]: exchange
  const SHAPES = { // creep rate divided by the cube of the stress, as a function of stress / strength
    smooth: y => 0.01 + 0.99 * y ** 8 / (1 + y ** 8), threshold: y => y > 1 ? (1 - 1 / y) ** 3 : 0, none: () => 1
  };
  const MARKS = { smooth: [0.42, 0.62, 0.8, 1, 1.4], threshold: [1.12, 1.4, 2, 3.2, 5.5], none: [0.45, 0.9, 1.8, 3.6] }; // stress / strength at the marked points
  const cubic = (shape, x, s) => x ** 3 * SHAPES[shape](x / s);
  Book.figure("scaling-exchange", {
    alt: "Creep rate curves of two materials whose strengths differ by the factor c, shifted onto each other along lines of slope 3", height: 430,
    controls: { c: { label: "Scale factor [[$scale]]", min: 1.2, max: 3, step: 0.1, value: 2 } },
    choices: { f: { label: "Example of a creep law", options: [["smooth", "transition at the strength"], ["threshold", "threshold stress"], ["none", "no strength"]], value: "smooth" } },
    draw({ c, f }, g) {
      const a = g.axes({ x: { from: 0.2, to: 8, log: true, ticks: ticks(0.2, 0.5, 1, 2, 5), label: "stress [[$sigma]]/[[$strength]]" }, y: { from: 1e-5, to: 1e3, log: true, ticks: decades(-5, 3, 2), label: "creep rate, relative to [[$rate]] ∝ [[$sigma]]^{3} at [[$sigma]] = [[$strength]]" } });
      a.curve(x => cubic(f, x, 1 / c) || NaN, { colour: "gold", width: 3, points: 600 }); a.curve(x => cubic(f, x, 1) || NaN, { colour: "blue", width: 3, points: 600, dash: f === "none" });
      for (const u of MARKS[f]) { const x = u / c, y = cubic(f, x, 1 / c); if (x < 0.2 || y < 1e-5) continue; const p = [a.X(x), a.Y(y)], q = [a.X(c * x), a.Y(c ** 3 * y)], d = Math.hypot(q[0] - p[0], q[1] - p[1]); g.arrow(...p, q[0] - 7 * (q[0] - p[0]) / d, q[1] - 7 * (q[1] - p[1]) / d, { colour: "red", width: 1.8, head: 7 }); g.dot(...p, { colour: "gold", size: 5 }); g.dot(...q, { colour: "blue", size: 5 }); }
    },
    legend: ({ f }) => [["line", "blue", f === "none" ? "creep rate without a strength, [[$rate]] ∝ [[$sigma]]^{3}" : "material with the strength [[$strength]]"], ["line", "gold", f === "none" ? "the same material: no strength that could be lower" : "material with the strength [[$strength]]/[[$scale]]"], ["arrow", "red", "stress multiplied by [[$scale]], creep rate by [[$scale]]^{[[$velocitypower]]+2} = [[$scale]]^{3}: equation [[:e6]]"]],
    values: ({ c }) => [[num(c ** 3, 1), "factor [[$scale]]^{3} on the creep rate along each arrow"]],
    caption: ({ f }) => `Calculation with [[$velocitypower]] = 1 and ${{ smooth: "[[$rate]] ∝ [[$sigma]]^{3} [0.01 + 0.99 *y*^{8}/(1 + *y*^{8})]", threshold: "[[$rate]] ∝ [[$sigma]]^{3} (1 − 1/*y*)^{3} for *y* > 1", none: "[[$rate]] ∝ [[$sigma]]^{3}" }[f]}${f === "none" ? "" : ", *y* = [[$sigma]]/[[$strength]], an assumed example with one strength and no length"}. All arrows have the slope 3 and the same length. ${f === "none" ? "Without a strength the curve is shifted into itself. Only a straight line of slope 3 permits this for every [[$scale]], which is the next statement." : "The shift moves the whole curve of the weaker material onto that of the stronger one."}`
  });

  // ---------------------------------------------------------------- [[sum-rule]]
  const bar = (g, a, i, from, to, colour, wide = 0.6) => g.raw(`<rect x="${a.X(i - wide / 2).toFixed(1)}" width="${(a.X(wide) - a.X(0)).toFixed(1)}" y="${a.Y(max(from, to)).toFixed(1)}" height="${max(1.5, Math.abs(a.Y(from) - a.Y(to))).toFixed(1)}" fill="var(--${colour})"/>`);
  const along = r => ({ stress: u => 3 * log((exp(u) - r) / (1 - r)), strength: u => 3 * log((1 - r * exp(u)) / (1 - r)), both: u => 3 * u, n: 3 / (1 - r), q: -3 * r / (1 - r) });
  const CASES = [["No length and no strength", []], ["Fixed density of sources: [[$rate]] ∝ [[$sigma]]^{4.5} [[$l]]^{1.5}", [[1.5, "blue", "[[$lengtheffect]] = 1.5"]]], ["Threshold stress at two thirds of the stress", [[6, "violet", "−[[$strengtheffect]] = 6"]]], ["Particles: [[$rate]] ∝ [[$sigma]]^{3} ([[$sigma]] [[$l]])^{7}", [[7, "blue", "[[$lengtheffect]] = 7"]]]];
  // ---------------------------------------------------------------- [[temperature-test]]
  const START = [3, 280], THETA = [30, 4];
  const reached = (b1, b2) => [START[0] + b1 + b2, START[1] + b1 * THETA[0] + b2 * THETA[1]];
  const BYPASS = { s: 850, work: 155, RT: RG * (621 + KELVIN) };
  const barrier = x => BYPASS.work * (1 - x / BYPASS.s), path = (x, r) => BYPASS.work * (min(max(x, 0), 1) - r * x);
  const TESTS = [1.25, 1, 0.8, 0.64, 0.5], TONES = ["violet", "ink", "blue", "gold", "red"];
  const slow = (eta, k = 3, b = 7) => { const n = (k + b) / (1 + b * eta); return { n, rate: x => x ** n, strength: x => x ** (n * eta), held: (x, s) => x ** k * (x / s) ** b }; };
  // ---------------------------------------------------------------- [[forms-of-law]]
  const share = (b, x, s) => s ** (b - 1) * x ** 3 * exp(-s / x); // contribution of the strength s to the creep rate at the stress x
  const FORMS = [["threshold", "threshold stress 100 MPa", "red", x => max(x - 100, 0) ** 3 / 1e6, x => 3 * x / (x - 100)], ["heat", "thermal activation, 20 MPa", "gold", x => (x / 200) ** 3 * sinh(x / 20) / sinh(10), x => 3 + x / 20 * cosh(x / 20) / sinh(x / 20)]];
  // ---------------------------------------------------------------- [[exponent-data]]
  const FOUND = ["Grade 91, plate", "Grade 91, tube"].map(name => Book.data("exponent-data-summary").theta.find(row => row[0] === name)[4]); // temperature dependence of the strength, table of the page
  const ABS = c => c + KELVIN, MID = ABS(600), falls = (theta, T, from = ABS(500)) => exp(theta / RG * (1 / T - 1 / from)); // strength with a constant temperature dependence, relative to its value at `from`
  const modulus = (T, c = 1.09, TM = 1810) => 1 - c * (T - 300) / TM, modulusTheta = (T, c = 1.09, TM = 1810) => RG * T * T * c / TM / modulus(T, c, TM);
  const HEATS = [[550, "blue"], [600, "ink"], [650, "red"]], LOADS = [70, 90, 115, 145, 180];
  const TWO = { m1: 5, m2: 12, Qf: 300 }, one = (x, T, th) => { const s = 100 * falls(th, T, MID); return (x / 100) ** 3 * exp(4 * (x / s - 1) - 280 / RG * (1 / T - 1 / MID)); };
  const parallel = (x, T, th) => { const { m1, m2, Qf } = TWO, D = Q => exp(-Q / RG * (1 / T - 1 / MID)); return (D(Qf) * (x / 100) ** m1 + D(Qf + (m2 - m1) * th) * (x / 100) ** m2) / 2; };
  const MODELS = { one: [one, th => 280 - 3 * th], two: [parallel, th => TWO.Qf - TWO.m1 * th] };
  const reduced = (kind, x, T, th) => [x / (100 * falls(th, T, MID)), MODELS[kind][0](x, T, th) * exp(MODELS[kind][1](th) / RG * (1 / T - 1 / MID))];
  // ---------------------------------------------------------------- [[rapid-changes]]
  const changed = (h, q) => { const B = 10 * log(1 + q / 100); return { B, C: B / (1 + h) }; }; // logarithms of the creep rates after an increase of the stress by q %, relative to A, for the product h
  const SLOWLY = (x, c, late) => { // logarithms of strength and creep rate at the time x after the stress has increased by 25 %, time in units of the adaptation time
    const d = log(1.25), on = x >= 0 ? 1 : 0, part = on * (1 - exp(-max(x, 0))), s = c * d * part;
    return { stress: on * d, strength: s, rate: (late ? on * d + 2 * d * part : 3 * on * d) + 7 * (on * d - s) };
  };
  const exposed = (x, e) => 5 * x + 1.5 * x * x + 0.5 * log(e), HIGHER = log(1.78), steady = exposed(HIGHER, 1) / HIGHER; // logarithm of the creep rate at the exposure e w_1, and its mean slope at w_1
  // ---------------------------------------------------------------- open questions
  const ORDER = [1.17, 0.89, 1.41, 1.02, 1.33, 0.75, 1.25, 0.96, 1.49, 1.09], after = { threshold: (x, n = 11) => max((x - (1 - 3 / n)) / (3 / n), 0) ** 3, spread: (x, n = 11) => x ** n, bypass: (x, n = 11) => x ** 3 * exp((n - 3) * (x - 1)) };
  const THREE = ["boundary", "inside", "primary"];
  const arrow = (g, d, c, tip) => { g.raw(`<path d="${d}" fill="none" stroke="var(--${c})" stroke-width="2"/>`); g.arrow(...tip, { colour: c, width: 2, head: 7 }); };
  const pair = (x, n = 10) => x + x ** n, extrapolated = (x, n = 10, at = 2) => pair(at, n) * (x / at) ** ((at + n * at ** n) / pair(at, n));
  const dissolved = (w, H) => 6 + H / 2 * w / (1 - w);
  const GRID = range(0, 15).map(i => [(i % 4 + 0.5) / 4, (Math.floor(i / 4) + 0.5) / 4]), LEFT = new Set([0, 2, 5, 7, 8, 10, 13, 15]);
  const held = (g, x, y, w, pins, r) => { // a dislocation that is held at its pins and bows out between them
    const all = [0, ...pins, 1].map(p => x + p * w), out = all.slice(1).map((b, i) => { const k = b - all[i], R = k / 2 * 1.25; return `A${R.toFixed(1)} ${R.toFixed(1)} 0 0 0 ${b.toFixed(1)} ${y}`; });
    g.raw(`<path d="M${all[0].toFixed(1)} ${y}${out.join("")}" fill="none" stroke="var(--red)" stroke-width="2.5"/>`); pins.forEach(p => g.raw(`<circle cx="${(x + p * w).toFixed(1)}" cy="${y}" r="${r}" fill="var(--blue)"/>`));
  };
  if (typeof module !== "undefined") module.exports = { changed, exposed, HIGHER, steady, ORDER, FOUND, falls, modulus, modulusTheta, MODELS, reduced, TWO, SHAPES, cubic, along, reached, START, THETA, BYPASS, barrier, path, slow, share, FORMS, SLOWLY, after, pair, extrapolated, dissolved };
}
