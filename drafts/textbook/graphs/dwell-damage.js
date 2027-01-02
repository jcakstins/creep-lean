// Graphs on the creep damage of a relaxation dwell. Measured and stored values: data/dwell-damage.py
{
  const num = Book.num;
  const line = (g, x1, y1, x2, y2, c = "ink", k = 1.5, dash = "") => g.raw(`<path d="M${x1.toFixed(1)} ${y1.toFixed(1)}L${x2.toFixed(1)} ${y2.toFixed(1)}" stroke="var(--${c})" stroke-width="${k}" fill="none"${dash ? ` stroke-dasharray="${dash}"` : ""}/>`);
  const box = (g, x, y, w, h, fill = "wash", stroke = "ink", k = 1.5) => g.raw(`<rect x="${x.toFixed(1)}" y="${y.toFixed(1)}" width="${w.toFixed(1)}" height="${h.toFixed(1)}" fill="var(--${fill})" stroke="var(--${stroke})" stroke-width="${k}"/>`);
  const grid = (a, b, k) => Book.range(0, k).map(i => a + (b - a) * i / k);
  const logGrid = (a, b, k) => grid(Math.log(a), Math.log(b), k).map(Math.exp);
  /** An upper bound is rounded up. */
  const upper = (v, d = 2) => num(Math.ceil(v * 10 ** d - 1e-9) / 10 ** d, d);
  /** About four marks from 0 to `top`. */
  const marks = (top, k = 4) => { const unit = 10 ** Math.floor(Math.log10(top / k)), step = [1, 2, 5, 10].map(m => m * unit).find(s => top / s <= k + 1); return Book.ticks(...Book.range(0, Math.floor(top / step + 1e-9)).map(i => +(i * step).toPrecision(6))); };
  /** Two digits of 10^v: the number that is printed is the one that is used. */
  const length = v => +(10 ** v).toPrecision(2), hours = v => `${length(v)} h`;

  // ---------- models ----------
  // Mean data of Type 316H at 550 °C (series/papers/part-1-elastic-follow-up). Units: MPa and h. E is the modulus of a multiaxial stress.
  const STEEL = { n: 8.2, A: 5.28e-26, E: 3 * 160000 / 2.6, n1: 0.28, m1: 0, low: 0.023, high: 0.4, B: 0.023 / 1.08e-5 ** 0.28 };
  /** Integral of s^(mu-1) from x to 1. */
  const area = (x, mu) => Math.abs(mu) < 1e-9 ? -Math.log(x) : (1 - x ** mu) / mu;
  /** Stress at the time t over the stress s0 at the start: Norton creep, constant follow-up factor, no primary load. */
  const relaxed = ({ A, n, E, Z, s0 }, t) => (1 + (n - 1) * E * A * s0 ** (n - 1) * t / Z) ** (-1 / (n - 1));
  const master = (x, n, n1, m1) => ((x ** (1 - n) - 1) / (n - 1)) ** -n1 * area(x, 1 + m1 - n * n1);
  /** The only zero of x^mu (1 - x^(n-1)) - n1 (n-1) area(x) between 0 and 1, for n > 1, 0 < n1 < 1, m1 >= 0. */
  const worst = (n, n1, m1) => {
    const mu = 1 + m1 - n * n1, over = x => x ** mu * (1 - x ** (n - 1)) > n1 * (n - 1) * area(x, mu);
    let a = -60, b = -1e-6; for (let i = 0; i < 60; i++) { const c = (a + b) / 2; over(Math.exp(c)) ? b = c : a = c; }
    return Math.exp((a + b) / 2);
  };
  /** Damage for a power law of the ductility without shelves. */
  const smooth = ({ A, n, E, Z, s0, B, n1, m1 }, t) => { const mu = 1 + m1 - n * n1; return Z * s0 ** mu / (E * B * A ** n1) * area(relaxed({ A, n, E, Z, s0 }, t), mu); };
  /** Damage with constant shelves: the integral over stress in its parts on and between the shelves. */
  const shelved = (d, t) => {
    const { A, n, E, Z, s0, B, n1, m1, low, high } = d, r = n * n1 - m1, k = B * A ** n1, end = s0 * relaxed(d, t), cuts = [low, high].map(e => r ? (e / k) ** (1 / r) : 0).filter(s => s > end && s < s0).sort((a, b) => a - b), at = [end, ...cuts, s0];
    return Z / E * at.slice(1).reduce((sum, b, i) => { const a = at[i], e = k * Math.sqrt(a * b) ** r; return sum + (e <= low ? (b - a) / low : e >= high ? (b - a) / high : b ** (1 - r) / k * area(a / b, 1 - r)); }, 0);
  };
  const reference = ({ E, Z, s0, B, n1, m1 }, t) => Z * s0 / E / (B * (Z * s0 / (E * t)) ** n1 * s0 ** -m1);
  /** The bound for every creep coefficient, without shelves and with them. */
  const bound = (d, t, shelves) => { const most = master(worst(d.n, d.n1, d.m1), d.n, d.n1, d.m1) * reference(d, t); return shelves ? Math.min(d.Z * d.s0 / (d.E * d.low), most + d.Z * d.s0 / (d.E * d.high)) : most; };
  /** The creep coefficient that relaxes the stress to x s0 in the time t. */
  const coefficient = ({ n, E, Z, s0 }, x, t) => (x ** (1 - n) - 1) * Z / ((n - 1) * E * s0 ** (n - 1) * t);
  /** Stress and creep strain at given times by integration of the two rates, for the creep rate r300 (s/300)^n. */
  const dwell = ({ r300, n, E, Z, s0, sp = 0 }, times) => { const f = s => r300 * (Math.max(s, 0) / 300) ** n; return Book.solve((_, [s]) => [-E / Z * (f(s) - f(sp)), f(s)], [s0, 0], times, { tol: 1e-6, small: 1e-9 }); };
  /** Dwell with the creep rate s²/e, the primary stress 1, E = 100 and s0 = 201. The variable u with dt = e du removes the infinite
   * rate at the start. State: stress, time, damage. Ductility: the creep rate, kept between 1 and 100, or the constant 20. */
  const hardening = (Z, constant, end = 240) => {
    const eta = 100 / Z, s0 = 201, u = [0, ...logGrid(1e-4, 22, 120)], strain = (v, s) => v + (s0 - s) / eta;
    const rates = (v, [s]) => { const r = s * s / Math.max(strain(v, s), 1e-12), f = constant ? 20 : Math.min(100, Math.max(1, r)); return [-eta * (s * s - 1), strain(v, s), s * s / f]; };
    const all = Book.solve(rates, [s0, 0, 0], u, { tol: 1e-5, small: 1e-5 }), k = all.findIndex(y => y[1] >= end), [a, b] = [all[k - 1], all[k]], w = (end - a[1]) / (b[1] - a[1]);
    return [...all.slice(0, k), a.map((v, i) => v + w * (b[i] - v))];
  };
  /** Master curve with a held mean stress, by Simpson's rule in ln s. */
  const held = (x, n, n1, m1, chi, k = 120) => {
    const mu = 1 + m1 - n * n1, h = -Math.log(x) / k, f = i => { const s = x * Math.exp(h * i); return s ** mu * Math.exp(chi * (1 / s - 1)); };
    let sum = f(0) + f(k); for (let i = 1; i < k; i++) sum += f(i) * (i % 2 ? 4 : 2);
    return ((x ** (1 - n) - 1) / (n - 1)) ** -n1 * sum * h / 3;
  };
  /** Three models of the ductility that give the same damage for the creep coefficient STEEL.A. */
  const models = ({ s0, Z = 3 }) => { const r = STEEL.n * STEEL.n1; return [["blue", 0, -r], ["violet", STEEL.n1, 0], ["red", 1, STEEL.n - r]].map(([c, n1, m1]) => [c, { ...STEEL, s0, Z, n1, m1, B: STEEL.B * STEEL.A ** (STEEL.n1 - n1) }]); };
  /** Norton creep with a primary stress: times (h) and stresses on the way from the start to the excess exp(−far) of the stress over the primary one.
   * With v = ln of the falling excess the time is an integral without a singularity. */
  const approach = ({ A, n, E, Z, s0, sp }, far = 9, k = 400) => {
    const f = v => { const e = (s0 - sp) * Math.exp(-v); return Z * e / (E * A * ((sp + e) ** n - sp ** n)); }, h = far / k, out = [[0, s0]]; let t = 0;
    for (let i = 0; i < k; i++) { t += h / 6 * (f(i * h) + 4 * f((i + 0.5) * h) + f((i + 1) * h)); out.push([t, sp + (s0 - sp) * Math.exp(-(i + 1) * h)]); }
    return out;
  };
  /** Three dwells that differ in stress, follow-up factor and creep coefficient. */
  const DWELLS = [["blue", { s0: 300, Z: 3, k: 1 }], ["red", { s0: 200, Z: 1, k: 10 }], ["violet", { s0: 350, Z: 5, k: 0.3 }]].map(([c, { s0, Z, k }]) => [c, { ...STEEL, s0, Z, A: k * STEEL.A }]);
  /** Creep coefficients relative to the mean among which the greatest damage is searched. The greatest one lies inside at all settings. */
  const COEFFICIENTS = logGrid(1e-4, 1e8, 120);
  /** The creep coefficient of the greatest damage relative to the mean, in words of the table of values. */
  const peak = (d, h) => { const k = coefficient(d, worst(d.n, d.n1, d.m1), h) / STEEL.A; return k > 1e3 ? "over 1000" : k < 1e-3 ? "below 0.001" : `${+k.toPrecision(2)}`; };
  const few = v => v < 0.001 ? "below 0.001" : num(v, 3);
  /** Stress and damage of a dwell from 300 MPa with a follow-up factor and a ductility that are functions of the time and of the creep rate. */
  const varied = (factor, ductility, times) => Book.solve((t, [s]) => { const r = STEEL.A * s ** STEEL.n; return [-STEEL.E / factor(t) * r, r / ductility(r)]; }, [300, 0], times, { tol: 1e-7, small: 1e-9 });
  const FACTORS = [["blue", () => 3], ["violet", () => 20], ["red", t => 6 + 2 * Math.sin(t / 100)]], DUCTILITIES = { square: r => Math.min(0.4, Math.max(0.023, 0.023 * (r / 1e-6) ** 2)), power: r => 0.023 * (r / 1.08e-5) ** 0.28 };
  if (typeof module !== "undefined") module.exports = { varied, FACTORS, DUCTILITIES, COEFFICIENTS, peak, approach, DWELLS, STEEL, area, relaxed, master, worst, smooth, shelved, reference, bound, coefficient, dwell, hardening, held, models, length };

  const stressControl = { label: "Stress at the start [[$startstress]] in MPa", min: 150, max: 400, step: 10, value: 300 }, lengthControl = { label: "Length of the dwell [[$dwelltime]]", min: 1, max: 5, step: 0.05, value: 3.2, show: hours }, followControl = { label: "Follow-up factor [[$followup]]", min: 1, max: 10, step: 0.5, value: 3 };

  const pair = w => w < 640 ? 660 : 390, left = g => g.width < 640 ? [54, 34, g.width - 14, 280] : [54, 34, g.width * 0.5 - 14, 340], right = g => g.width < 640 ? [54, 368, g.width - 14, 610] : [g.width * 0.5 + 52, 34, g.width - 14, 340];

  // ---------- chapter page ----------
  Book.figure("dwell-cycle", {
    alt: "Temperature and stress at one point of a component during two cycles of service, and the path of stress and strain", height: w => w < 640 ? 770 : 430,
    draw(_, g) {
      const w = g.width, narrow = w < 640, right = narrow ? w - 14 : w * 0.56;
      const x = { from: 0, to: 20, label: "time [[$t]]" }, top = g.axes({ x, y: { from: 0, to: 1.15, label: "temperature" }, box: [54, 42, right, 150] }), low = g.axes({ x, y: { from: -1, to: 1.25, label: "stress [[$sigma]]" }, box: [54, 236, right, 384] });
      const relax = t => (1 + 2.2 * t) ** -0.25, warm = [], stress = [];
      for (const s of [0, 10]) { warm.push([s, 0.08], [s + 1, 1], [s + 8, 1], [s + 9, 0.08]); stress.push([s, s ? -0.45 : 0], [s + 1, 1], ...grid(0, 7, 30).map(t => [s + 1 + t, relax(t)]), [s + 9, -0.45]); }
      warm.push([20, 0.08]); stress.push([20, -0.45]);
      for (const [a, from, to] of [[top, 0, 1.15], [low, -1, 1.25]]) for (const s of [0, 10]) a.area([[s + 1, from], [s + 8, from], [s + 8, to], [s + 1, to]], { colour: "gold", fade: 0.13 });
      low.line([[0, 0], [20, 0]], { colour: "soft", width: 1 }); top.line(warm, { colour: "red" }); low.line(stress, { colour: "blue" });
      top.label(4.5, 0.55, "hold", { at: "middle" }); top.label(4.5, 0.55, "[[$dwelltime]]", { at: "middle", dy: 22 });
      low.label(1, 1, "[[$startstress]]", { dx: 8, dy: -4 }); low.label(8, relax(7), "[[$finalstress]]", { dx: -4, dy: -10, at: "end" });
      const b = g.axes({ x: { from: -0.25, to: 1.35, label: "strain [[$varepsilon]]" }, y: { from: -1, to: 1.25, label: "stress [[$sigma]]" }, box: narrow ? [54, 480, w - 14, 718] : [w * 0.56 + 66, 42, w - 14, 384] });
      const A = [0.55, 1], B = [1.05, relax(7)], C = [0.2, -0.45];
      b.line([[-0.25, 0], [1.35, 0]], { colour: "soft", width: 1 });
      b.line([B, [0.55, -0.28], [0.36, -0.41], C], { colour: "ink", width: 2 }); b.line([C, [0.38, 0.7], [0.45, 0.9], A], { colour: "ink", width: 2, dash: true }); b.line([A, B], { colour: "blue", width: 3.5 });
      for (const [p, s, dx, dy, at] of [[A, "1", -8, -8, "end"], [B, "2", 9, 6, "start"], [C, "3", -8, 16, "end"]]) { b.point(...p, { colour: "red", size: 5 }); b.label(...p, s, { dx, dy, at }); }
      b.label(0.8, 0.79, "hold", { dx: 6, dy: -12, colour: "blue" });
    },
    legend: () => [["line", "red", "temperature"], ["line", "blue", "stress [[$sigma]] at the point considered"], ["area", "gold", "hold at high temperature, of the length [[$dwelltime]]"], ["line", "ink", "shut-down, from point 2 to point 3"], ["dash", "ink", "start-up, from point 3 to point 1"], ["dot", "red", "1 start of the hold, 2 end of the hold, 3 after the shut-down"], ["line", "soft", "zero stress"]],
    caption: () => "Schematic, not to scale: two equal cycles at one point of a component. In the hold the stress decreases from [[$startstress]] to [[$finalstress]] by creep while the strain increases. The axes have no units because only the order of the events matters."
  });

  Book.figure("ductility-regimes", {
    alt: "Creep ductility against creep rate with a lower and an upper shelf, and the part that one dwell passes", height: 410,
    controls: { n1: { label: "Rate exponent of the ductility [[$ductilityrate]]", min: 0, max: 0.9, step: 0.02, value: 0.28 }, m1: { label: "Stress exponent of the ductility [[$ductilitystress]]", min: 0, max: 4, step: 0.5, value: 0 }, s0: { ...stressControl, value: 400 } },
    draw({ n1, m1, s0 }, g) {
      const a = g.axes({ x: { from: 1e-10, to: 1e-2, log: true, ticks: Book.decades(-10, -2, g.width < 640 ? 2 : 1), label: "creep rate [[$rate]] in 1/h" }, y: { from: 0.01, to: 1, log: true, ticks: [[0.01, "0.01"], [0.1, "0.1"], [1, "1"]], label: "ductility [[$ductility]]" } });
      const B = STEEL.low / 1.08e-5 ** n1 * 300 ** m1, e = (r, s) => Math.min(STEEL.high, Math.max(STEEL.low, B * r ** n1 * s ** -m1)), rate = s => STEEL.A * s ** STEEL.n, end = s0 * relaxed({ ...STEEL, Z: 3, s0 }, 1500);
      a.across(STEEL.low, { colour: "soft", width: 1 }); a.across(STEEL.high, { colour: "soft", width: 1 });
      a.curve(r => e(r, s0), { colour: "blue", width: 3 });
      a.line(logGrid(end, s0, 60).map(s => [rate(s), e(rate(s), s)]), { colour: "red", width: 7, fade: 0.55 });
      a.point(rate(s0), e(rate(s0), s0), { colour: "red" }); a.point(rate(end), e(rate(end), end), { colour: "red", open: true });
      a.label(1e-10, STEEL.low, "lower shelf [[$lowershelf]]", { dx: 8, dy: 20 }); a.label(1e-10, STEEL.high, "upper shelf [[$uppershelf]]", { dx: 8, dy: -8 });
    },
    legend: ({ s0 }) => [["line", "blue", `ductility [[$ductility]] at the constant stress ${s0} MPa`], ["thick", "red", "states that the dwell passes"], ["dot", "red", "start of the dwell"], ["open", "red", "end of the dwell"]],
    caption: ({ n1, m1 }) => `Calculation with [[$ductility]] = [[$ductilityfactor]] ([[$rate]])^{${num(n1)}}${m1 ? ` [[$sigma]]^{−${num(m1, 1)}}` : ""} between the shelves 0.023 and 0.40. The factor [[$ductilityfactor]] is chosen for the ductility 0.023 at 1.08 × 10^{−5} per hour${m1 ? " and 300 MPa" : ""}. The shelves, the exponent 0.28 and the ductility at this creep rate were read from a published plot for Type 316H steel at 525 to 575 °C ([[@bradford-2014]]) and are not assessment data. Dwell: Norton creep with [[$n]] = 8.2 and the mean creep coefficient of Type 316H steel at 550 °C, [[$followup]] = 3, 1500 h, no primary load, modulus 184.6 GPa.`
  });

  Book.figure("damage-against-rate", {
    alt: "Damage of one dwell against the creep coefficient, with its maximum and the bound that holds for every creep coefficient", height: w => w < 640 ? 400 : 430,
    choices: { shelf: { label: "Ductility", options: [["no", "Power law without shelves"], ["yes", "With shelves"]], value: "no" } },
    controls: { s0: stressControl, t: lengthControl, Z: followControl },
    draw({ s0, t, Z, shelf }, g) {
      const d = { ...STEEL, s0, Z }, h = length(t), shelves = shelf === "yes", limit = bound(d, h, shelves), flat = Z * s0 / (d.E * d.low), f = shelves ? shelved : smooth, top = 1.15 * (shelves ? flat : limit);
      const a = g.axes({ x: { from: 1e-3, to: 1e3, log: true, ticks: Book.decades(-3, 3), label: "creep coefficient [[$norton]]/[[$meannorton]]" }, y: { from: 0, to: top, ticks: marks(top), label: "damage of the dwell [[$dwelldamage]]" } });
      a.area([[0.17, 0], [6, 0], [6, top], [0.17, top]], { colour: "gold", fade: 0.13 });
      a.curve(k => f({ ...d, A: k * STEEL.A }, h), { colour: "blue", width: 3 });
      if (shelves) a.across(flat, { colour: "gold", dash: "2 4", width: 2.5 }); a.across(limit, { colour: "red", width: 2.5 });
      const x = worst(d.n, d.n1, d.m1), k = coefficient(d, x, h) / STEEL.A;
      if (!shelves && k > 1e-3 && k < 1e3) { a.line([[k, 0], [k, limit]], { colour: "violet", dash: true, width: 1.5 }); a.point(k, limit, { colour: "violet" }); a.label(k, 0, "[[$finalstress]] = [[$worstratio]] [[$startstress]]", { dx: k > 1 ? -8 : 8, dy: -10, at: k > 1 ? "end" : "start" }); }
      a.point(1, f(d, h), { colour: "ink", size: 5 });
    },
    legend: ({ s0, t, Z, shelf }) => { const d = { ...STEEL, s0, Z }, k = coefficient(d, worst(d.n, d.n1, d.m1), length(t)) / STEEL.A; return [["line", "blue", "damage [[$dwelldamage]] of the dwell"], ["dash", "red", shelf === "no" ? "bound [[$mastermaximum]] [[$refdamage]], for every creep coefficient" : "bound for every creep coefficient"], ...(shelf === "no" ? (k > 1e-3 && k < 1e3 ? [["dot", "violet", "creep coefficient that gives the greatest damage"]] : []) : [["dash", "gold", "lower-shelf estimate [[$followup]] [[$startstress]]/([[$E]] [[$lowershelf]])"]]), ["dot", "ink", "mean creep coefficient [[$meannorton]]"], ["area", "gold", "0.17 to 6 times the mean: two standard deviations of published creep rates"]]; },
    values({ s0, t, Z, shelf }) { const d = { ...STEEL, s0, Z }, h = length(t), shelves = shelf === "yes"; return [[num(s0 * relaxed(d, h), 0), "MPa, stress [[$finalstress]] at the end, mean creep coefficient"], [few((shelves ? shelved : smooth)(d, h)), "damage with the mean creep coefficient"], [upper(bound(d, h, shelves), 3), "bound, rounded up"], ...(shelves ? [] : [[peak(d, h), "creep coefficient of the greatest damage, relative to the mean"]])]; },
    caption: ({ shelf }) => `The page calculates the damage from the closed form of the relaxation and the integral of the reciprocal ductility over the stress. Norton creep with [[$n]] = 8.2, no primary load, ductility with [[$ductilityrate]] = 0.28 and [[$ductilitystress]] = 0${shelf === "yes" ? ", shelves 0.023 and 0.40" : ""}, modulus 184.6 GPa for a multiaxial stress, an assumed value. Published mean creep law of Type 316H steel at 550 °C ([[@coules-2020]]). ${shelf === "yes" ? "The exponent of the ductility, the shelves and the value 0.023 at 1.08 × 10^{−5} per hour were" : "The exponent of the ductility and the value 0.023 at 1.08 × 10^{−5} per hour were"} read from a plot for 525 to 575 °C ([[@bradford-2014]]). ${shelf === "yes" ? "" : "The absence of shelves is an assumption. "}No assessment data.`
  });

  // ---------- relaxation with elastic follow-up ----------
  Book.figure("follow-up-model", {
    alt: "A creeping bar in series with an elastic bar between fixed ends, and the path of stress and strain during the dwell", height: w => w < 640 ? 640 : 380,
    controls: { Z: { label: "Follow-up factor [[$followup]]", min: 1, max: 8, step: 0.1, value: 3 }, x: { label: "Present stress [[$sigma]]/[[$startstress]]", min: 0.3, max: 1, step: 0.01, value: 0.55 } },
    draw({ Z, x }, g) {
      const w = g.width, narrow = w < 640, left = 30, wide = narrow ? w - 60 : w * 0.44 - 40, y = narrow ? 104 : 160, one = wide * 0.3, move = (Z - 1) * (1 - x) * wide * 0.022, thin = Math.min(40, 32 / Math.sqrt(Math.max(Z - 1, 0.01)));
      for (const s of [left, left + wide]) { line(g, s, y - 50, s, y + 50, "ink", 3); for (let k = -44; k <= 44; k += 11) line(g, s, y + k, s + (s === left ? -9 : 9), y + k + 9, "soft", 1); }
      box(g, left, y - 22, one + move, 44, "wash", "red", 2); box(g, left + one + move, y - thin, wide - one - move, 2 * thin, "bg", "blue", 2);
      g.text(left + (one + move) / 2, y + 5, "creeps", { at: "middle", halo: false }); g.text(left + one + move + (wide - one - move) / 2, y + 5, "elastic", { at: "middle", halo: false });
      line(g, left + one, y + 62, left + one, y - 62, "soft", 1, "4 3"); g.text(left + one, y + 80, "joint at the start", { at: "middle", soft: true }); g.text(left, y - 74, "region"); g.text(left + wide, y - 74, "surroundings", { at: "end" });
      const a = g.axes({ x: { from: 0, to: 6, ticks: Book.ticks(0, 1, 2, 3, 4, 5, 6), label: "strain [[$E]] [[$varepsilon]]/[[$startstress]]" }, y: { from: 0, to: 1.1, ticks: Book.ticks(0, 0.5, 1), label: "stress [[$sigma]]/[[$startstress]]" }, box: narrow ? [54, 260, w - 14, 590] : [w * 0.44 + 62, 40, w - 14, 330] });
      const e = s => 1 + (Z - 1) * (1 - s), stop = Math.max(0, 1 - 5 / Math.max(Z - 1, 1e-9));
      a.line([[1, 1], [1, 0]], { colour: "soft", dash: true, width: 1.5 }); a.line([[1, 1], [e(stop), stop]], { colour: "blue", dash: true, width: 1.5 }); a.line([[0, 0], [1, 1]], { colour: "ink", width: 2 });
      a.line([[x, x], [e(x), x]], { colour: "red", width: 5 }); a.line([[x, x - 0.07], [1, x - 0.07]], { colour: "gold", width: 5 }); a.line([[1, 1], [e(x), x]], { colour: "blue", width: 3.5 }); a.point(e(x), x, { colour: "blue" });
    },
    legend: () => [["line", "ink", "elastic loading to [[$startstress]]"], ["line", "blue", "path during the dwell"], ["dot", "blue", "present state"], ["dash", "blue", "rest of the path"], ["thick", "red", "creep strain [[$strain]] = [[$followup]] ([[$startstress]] − [[$sigma]])/[[$E]]"], ["thick", "gold", "decrease of the elastic strain, ([[$startstress]] − [[$sigma]])/[[$E]]"], ["dash", "soft", "relaxation at constant strain, [[$followup]] = 1"]],
    values: ({ Z, x }) => [[num(Z * (1 - x), 2), "creep strain [[$strain]], in units of [[$startstress]]/[[$E]]"], [num((Z - 1) * (1 - x), 2), "increase of the strain [[$varepsilon]], in the same unit"]],
    caption: () => "Exact relation for a constant follow-up factor. In the drawing the two bars are between fixed ends. The movement of the joint is enlarged, and a larger [[$followup]] is drawn as a thinner elastic bar. Strains are divided by the elastic strain [[$startstress]]/[[$E]] at the start."
  });

  Book.figure("dwells-in-order", {
    alt: "Stress during three dwells that start from different stresses: the curves approach each other and do not cross", height: 420,
    controls: { Z: followControl },
    draw({ Z }, g) {
      const T = 1000, t = grid(0, 1, 90).map(u => T * u ** 3), a = g.axes({ x: { from: 0, to: T, ticks: Book.ticks(0, 250, 500, 750, 1000), label: "time [[$t]] in h" }, y: { from: 0, to: 400, ticks: Book.ticks(0, 100, 200, 300, 400), label: "stress [[$sigma]] in MPa" } });
      for (const v of grid(60, 900, 7)) for (const s of [100, 150, 200, 250, 300, 350]) { const slope = -STEEL.E / Z * STEEL.A * s ** STEEL.n, dx = a.X(1) - a.X(0), dy = (a.Y(0) - a.Y(1)) * slope, k = 15 / Math.hypot(dx, dy); line(g, a.X(v) - k * dx, a.Y(s) + k * dy, a.X(v) + k * dx, a.Y(s) - k * dy, "soft", 1.3); }
      for (const [s0, c] of [[375, "red"], [300, "blue"], [225, "violet"]]) a.line(t.map(v => [v, s0 * relaxed({ ...STEEL, Z, s0 }, v)]), { colour: c, width: 3 });
    },
    legend: () => [["line", "red", "dwell from 375 MPa"], ["line", "blue", "dwell from 300 MPa"], ["line", "violet", "dwell from 225 MPa"], ["line", "soft", "slope −([[$E]]/[[$followup]]) [[$creeplaw]]([[$sigma]]) that the equation gives at each stress"]],
    caption: () => "The slope depends on the stress only. It is steeper at a higher stress and zero at zero stress. A higher curve therefore falls at least as fast as a lower one, so that the curves approach each other, do not cross and stay above zero. Calculation for Norton creep with [[$n]] = 8.2 and the mean creep coefficient of Type 316H steel at 550 °C, constant follow-up factor, no primary load, modulus 184.6 GPa."
  });

  Book.figure("variable-factor", {
    alt: "Stress and damage of three dwells, two with constant follow-up factors and one with a factor between them that varies", height: pair,
    choices: { law: { label: "Ductility", options: [["square", "Increases with the square of the creep rate, between shelves"], ["power", "Increases with the power 0.28 of the creep rate"]], value: "square" } },
    draw({ law }, g) {
      const t = grid(0, 1, 120).map(u => 1500 * u ** 2), all = FACTORS.map(([c, f]) => [c, varied(f, DUCTILITIES[law], t)]), top = 1.12 * Math.max(...all.map(([, y]) => y.at(-1)[1])), x = { from: 0, to: 1500, ticks: Book.ticks(0, 500, 1000, 1500), label: "time [[$t]] in h" };
      const a = g.axes({ x, y: { from: 150, to: 320, ticks: Book.ticks(150, 200, 250, 300), label: "stress [[$sigma]] in MPa" }, box: left(g) }), b = g.axes({ x, y: { from: 0, to: top, ticks: marks(top), label: "damage since the start of the dwell" }, box: right(g) });
      for (const [c, y] of all) { a.line(t.map((v, i) => [v, y[i][0]]), { colour: c, width: 3 }); b.line(t.map((v, i) => [v, y[i][1]]), { colour: c, width: 3 }); }
    },
    legend: () => [["line", "blue", "[[$followup]] = 3"], ["line", "violet", "[[$followup]] = 20"], ["line", "red", "[[$followup]] = 6 + 2 sin([[$t]]/100 h), which stays between 3 and 20"]],
    values: ({ law }) => FACTORS.map(([, f], i) => [num(varied(f, DUCTILITIES[law], [0, 1500])[1][1], 4), `damage for ${["[[$followup]] = 3", "[[$followup]] = 20", "the variable factor"][i]}`]),
    caption: ({ law }) => `The stress for the variable factor lies between the other two at every time. ${law === "square" ? "Below the stress at the start the damage rate is greatest at 224 MPa. The dwell with the factor 20 does not reach this stress, and the dwell with the factor 3 passes it early. The dwell with the variable factor stays near it for the longest time, and its damage is above both others. The ductility is assumed for the example: 0.023 at 10^{−6} per hour and below, and at most 0.40." : "The damage rate does not decrease with the stress, and the damage also lies between the other two. The ductility is a power law with 0.023 at 1.08 × 10^{−5} per hour, a value read from a published plot, as is the exponent. The absence of shelves is an assumption."} Integration in the page: 300 MPa at the start, mean Norton creep of Type 316H steel at 550 °C, modulus 184.6 GPa, no primary stress.`
  });

  Book.figure("primary-excess", {
    alt: "Creep rate against stress with the part that belongs to the primary stress, and the stress during a long dwell that approaches the primary stress", height: pair,
    controls: { sp: { label: "Primary stress [[$primarystress]] in MPa", min: 20, max: 260, step: 10, value: 220 }, Z: followControl },
    draw({ sp, Z }, g) {
      const f = s => 1e6 * STEEL.A * s ** STEEL.n, d = { ...STEEL, Z, s0: 300, sp }, a = g.axes({ x: { from: 0, to: 320, ticks: Book.ticks(0, 100, 200, 300), label: "stress [[$sigma]] in MPa" }, y: { from: 0, to: 12, ticks: Book.ticks(0, 2, 4, 6, 8, 10), label: "creep rate [[$creeplaw]]([[$sigma]]) in 10^{−6}/h" }, box: left(g) }), b = g.axes({ x: { from: 1, to: 1e7, log: true, ticks: Book.decades(0, 7), label: "time [[$t]] in h" }, y: { from: 0, to: 320, ticks: Book.ticks(0, 100, 200, 300), label: "stress [[$sigma]] in MPa" }, box: right(g) }), s = grid(sp, 300, 60);
      a.area([[sp, f(sp)], ...s.map(v => [v, f(v)]), [300, f(sp)]], { colour: "blue", fade: 0.3 }); a.area([[0, 0], [0, f(sp)], [300, f(sp)], [300, 0]], { colour: "gold", fade: 0.3 }); a.line([[0, f(sp)], [300, f(sp)]], { colour: "gold", dash: true }); a.curve(f, { from: 0, to: 300, colour: "blue", width: 3 }); a.point(sp, f(sp), { colour: "gold" });
      b.across(sp, { colour: "gold" }); b.line(logGrid(1, 1e7, 120).map(t => [t, 300 * relaxed(d, t)]), { colour: "soft", dash: true }); const all = approach(d), i = all.findIndex(p => p[0] >= 1), [p, q] = [all[i - 1], all[i]], y = all.filter(p => p[0] >= 1 && p[0] <= 1e7); b.line([[1, p[1] + (1 - p[0]) / (q[0] - p[0]) * (q[1] - p[1])], ...y, [1e7, y.at(-1)[1]]], { colour: "blue", width: 3 });
    },
    legend: () => [["line", "blue", "creep law, and stress with the primary stress"], ["area", "blue", "excess [[$creeplaw]]([[$sigma]]) − [[$creeplaw]]([[$primarystress]]), which relaxes the stress"], ["area", "gold", "creep rate of the primary stress alone, which does not relax it"], ["dash", "gold", "primary stress [[$primarystress]], and its creep rate [[$creeplaw]]([[$primarystress]])"], ["dot", "gold", "point of the primary stress on the creep law"], ["dash", "soft", "the same dwell without a primary stress"]],
    caption: () => "The excess is zero at the primary stress, as the creep law itself is at zero stress. The stress therefore approaches [[$primarystress]] and does not fall below it. At a low primary stress this takes longer than the time shown. Calculation for Norton creep with [[$n]] = 8.2 and the mean creep coefficient of Type 316H steel at 550 °C ([[@coules-2020]]), constant follow-up factor, [[$startstress]] = 300 MPa, modulus 184.6 GPa."
  });

  Book.figure("relaxation-solution", {
    alt: "Stress and creep strain during a dwell, calculated in the page for a chosen follow-up factor, exponent and primary stress", height: w => w < 640 ? 640 : 380,
    controls: { Z: followControl, n: { label: "Stress exponent [[$n]]", min: 2, max: 14, step: 0.2, value: 8.2 }, s0: stressControl, sp: { label: "Primary stress [[$primarystress]] in MPa", min: 0, max: 150, step: 10, value: 0 }, k: { label: "Creep rate at 300 MPa in 1/h", min: -7, max: -3, step: 0.1, value: -5, show: v => `${num(10 ** (v - Math.floor(v + 1e-9)), 1)} × 10^{−${-Math.floor(v + 1e-9)}}` } },
    draw({ Z, n, s0, sp, k }, g) {
      const w = g.width, narrow = w < 640, d = { E: STEEL.E, Z, n, s0, sp, r300: 10 ** k }, t = [0, ...logGrid(0.05, 2000, 90)], y = dwell(d, t), one = dwell({ ...d, Z: 1 }, t), forward = d.r300 * (sp / 300) ** n, x = { from: 0, to: 2000, ticks: Book.ticks(0, 500, 1000, 1500, 2000), label: "time [[$t]] in h" };
      const a = g.axes({ x, y: { from: 0, to: 420, ticks: Book.ticks(0, 100, 200, 300, 400), label: "stress [[$sigma]] in MPa" }, box: narrow ? [54, 34, w - 14, 270] : [54, 34, w * 0.5 - 14, 330] });
      a.line(t.map((v, i) => [v, one[i][0]]), { colour: "soft", dash: true, width: 1.5 }); if (sp) a.across(sp, { colour: "gold" }); a.line(t.map((v, i) => [v, y[i][0]]), { colour: "blue", width: 3 });
      if (!sp) for (const v of [50, 200, 500, 1000, 1500]) a.point(v, s0 * relaxed({ A: d.r300 / 300 ** n, n, E: d.E, Z, s0 }, v), { colour: "red", open: true, size: 5 });
      const top = Math.max(1100 * y.at(-1)[1], 1e-3), b = g.axes({ x, y: { from: 0, to: top, ticks: marks(top), label: "creep strain [[$strain]] in 10^{−3}" }, box: narrow ? [54, 354, w - 14, 590] : [w * 0.5 + 52, 34, w - 14, 330] });
      if (sp) b.area([[0, 0], [2000, 2e6 * forward], [2000, 0]], { colour: "gold" }); b.line(t.map((v, i) => [v, 1000 * y[i][1]]), { colour: "blue", width: 3 });
      for (const i of [60, 70, 78, 84, 88]) b.point(t[i], 1000 * (forward * t[i] + Z / d.E * (s0 - y[i][0])), { colour: "red", open: true, size: 5 });
    },
    legend: ({ sp }) => [["line", "blue", "integration of the two rates in the page"], ["open", "red", sp ? "creep strain from the stress, by the theorem" : "closed form of the stress, and creep strain from the stress"], ["dash", "soft", sp ? "the same dwell with [[$followup]] = 1" : "the same dwell at constant total strain, [[$followup]] = 1"], ...(sp ? [["dash", "gold", "primary stress [[$primarystress]]"], ["area", "gold", "creep strain of the primary stress alone"]] : [])],
    values({ Z, n, s0, sp, k }) { const [s, e] = dwell({ E: STEEL.E, Z, n, s0, sp, r300: 10 ** k }, [0, 1500])[1]; return [[num(s, 1), "MPa, stress after 1500 h"], [num(1000 * e, 2), "× 10^{−3}, creep strain after 1500 h"]]; },
    caption: () => "The page integrates d[[$sigma]]/d[[$t]] = −([[$E]]/[[$followup]])([[$creeplaw]]([[$sigma]]) − [[$creeplaw]]([[$primarystress]])) and d[[$strain]]/d[[$t]] = [[$creeplaw]]([[$sigma]]) by the method of Runge and Kutta, with Norton creep, a constant follow-up factor and the modulus 184.6 GPa. The constants of the creep law are those of the controls."
  });

  const tests = Book.data("dwell-damage-tests");
  Book.figure("relaxation-tests", {
    alt: "Calculated against measured stress at the end of 18 relaxation tests on Type 316H steel", height: 440,
    choices: { law: { label: "Creep law", options: [["full", "Primary and secondary creep"], ["norton", "Secondary creep only"]], value: "full" } },
    draw({ law }, g) {
      const axis = label => ({ from: 80, to: 280, ticks: Book.ticks(100, 150, 200, 250), label }), a = g.axes({ x: axis("measured stress at the end in MPa"), y: axis("calculated stress at the end in MPa") });
      a.area([[80, 80], [80, 96], [264, 280], [280, 280], [280, 264], [96, 80]], { colour: "gold", fade: 0.16 }); a.line([[80, 80], [280, 280]], { colour: "ink", width: 1.5 });
      for (const r of tests) a.point(r.measured, r[law], { colour: r.Z === 1 ? "blue" : "red", open: r.Z > 1, title: `${r.T} °C, start ${r.start} MPa, ${r.hours} h, follow-up factor ${r.Z}` });
    },
    legend: () => [["dot", "blue", "test with the follow-up factor 1"], ["open", "red", "test with a measured follow-up factor of 1.2 to 23"], ["line", "ink", "equal values"], ["area", "gold", "difference of at most 16 MPa"]],
    values({ law }) { const d = tests.map(r => Math.abs(r.measured - r[law])); return [[`${d.filter(v => v <= 16).length} of ${tests.length}`, "tests within 16 MPa"], [num(Math.max(...d), 0), "MPa, largest difference"]]; },
    caption: ({ law }) => `Measured: 18 tests on Type 316H steel at 475 to 550 °C and 17 to 34 900 h ([[@wang-2016]], [[@wang-2018]]). Calculated with ${law === "full" ? "published mean primary and secondary creep" : "the secondary creep of the same published law alone"} ([[@coules-2020]]) and the modulus 160 GPa. No value was fitted to the tests. Stored results.`
  });

  // ---------- maximum of the damage ----------
  Book.figure("stress-integral", {
    alt: "Reciprocal ductility against stress. The damage is the area between the stress at the end and at the start of the dwell", height: 410,
    controls: { k: { label: "Creep coefficient relative to the mean [[$norton]]/[[$meannorton]]", min: -2, max: 2, step: 0.05, value: 0, show: v => num(10 ** v, 2) }, s0: stressControl, Z: followControl },
    draw({ k, s0, Z }, g) {
      const mean = { ...STEEL, s0, Z }, d = { ...mean, A: mean.A * 10 ** k }, inverse = q => s => 1 / (q.B * (q.A * s ** q.n) ** q.n1), end = s0 * relaxed(d, 1500), end0 = s0 * relaxed(mean, 1500), top = 150, cut = v => Math.min(v, top), q = inverse(d), q0 = inverse(mean);
      const a = g.axes({ x: { from: 0, to: 420, ticks: Book.ticks(0, 100, 200, 300, 400), label: "stress [[$sigma]] in MPa" }, y: { from: 0, to: top, ticks: Book.ticks(0, 50, 100, 150), label: "reciprocal ductility 1/[[$ductility]]" } });
      a.area([[end, 0], ...grid(end, s0, 120).map(v => [v, cut(q(v))]), [s0, 0]], { colour: "blue", fade: 0.3 }); a.curve(q0, { colour: "soft", dash: true, from: 20, width: 1.5 }); a.curve(q, { colour: "blue", width: 3, from: 20 });
      a.line([[end0, 0], [end0, cut(q0(end0))]], { colour: "soft", dash: true, width: 1.5 }); a.label(end, 0, "[[$finalstress]]", { dx: -6, dy: -10, at: "end" }); a.label(s0, 0, "[[$startstress]]", { dx: 6, dy: -10 });
    },
    legend: () => [["line", "blue", "1/[[$ductility]] as a function of the stress in the dwell"], ["area", "blue", "area. Multiplied by [[$followup]]/[[$E]] it is the damage [[$dwelldamage]]"], ["dash", "soft", "the same for the mean creep coefficient, with the stress at its end"]],
    values({ k, s0, Z }) { const mean = { ...STEEL, s0, Z }, d = { ...mean, A: mean.A * 10 ** k }; return [[num(smooth(d, 1500), 3), "damage [[$dwelldamage]] of the dwell"], [num(smooth(mean, 1500), 3), "with the mean creep coefficient"], [num(relaxed(d, 1500), 2), `relaxation ratio [[$relaxationratio]]. The damage is greatest at [[$worstratio]] = ${num(worst(d.n, d.n1, 0), 2)}`]]; },
    caption: () => "Calculation with the closed form: Norton creep with [[$n]] = 8.2, 1500 h, no primary load, constant follow-up factor, [[$ductilityrate]] = 0.28, [[$ductilitystress]] = 0, modulus 184.6 GPa. The mean creep coefficient is that of Type 316H steel at 550 °C. The ductility is a power law with 0.023 at 1.08 × 10^{−5} per hour, a value read from a published plot. The absence of shelves is an assumption. A higher creep coefficient widens the area to the left and lowers its upper edge. The graph is cut at 150. The damage below it is calculated from the whole area."
  });

  Book.figure("one-curve", {
    alt: "Damage of three different dwells against their length, and the same damage relative to the reference damage against the relaxation ratio, where all lie on one curve", height: pair,
    controls: { t: { label: "Length of the dwells [[$dwelltime]]", min: 1, max: 5, step: 0.05, value: 3, show: hours } },
    draw({ t }, g) {
      const T = length(t), top = 1.1 * Math.max(...DWELLS.map(([, d]) => smooth(d, 1e5))), a = g.axes({ x: { from: 10, to: 1e5, log: true, ticks: Book.decades(1, 5), label: "length of the dwell [[$dwelltime]] in h" }, y: { from: 0, to: top, ticks: marks(top), label: "damage of the dwell [[$dwelldamage]]" }, box: left(g) }), b = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "relaxation ratio [[$relaxationratio]]" }, y: { from: 0, to: 0.5, ticks: Book.ticks(0, 0.1, 0.2, 0.3, 0.4, 0.5), label: "[[$dwelldamage]]/[[$refdamage]]" }, box: right(g) });
      b.line([...logGrid(1e-3, 0.03, 30), ...grid(0.035, 0.9995, 150)].map(x => [x, master(x, STEEL.n, STEEL.n1, STEEL.m1)]), { colour: "ink", width: 2 }); a.up(T, { colour: "soft" });
      for (const [c, d] of DWELLS) { a.curve(v => smooth(d, v), { colour: c, width: 3 }); a.point(T, smooth(d, T), { colour: c }); b.point(relaxed(d, T), smooth(d, T) / reference(d, T), { colour: c }); }
    },
    legend: () => [["line", "blue", "300 MPa, [[$followup]] = 3, mean creep coefficient"], ["line", "red", "200 MPa, [[$followup]] = 1, ten times the mean"], ["line", "violet", "350 MPa, [[$followup]] = 5, 0.3 times the mean"], ["line", "ink", "master curve [[$mastercurve]]"], ["dot", "soft", "in the colour of each dwell: values at the chosen length of the dwell"], ["dash", "soft", "chosen length of the dwell"]],
    caption: () => "The damage against the length of the dwell is calculated by integration over the stress. Against the relaxation ratio the same three values, each divided by the reference damage of its dwell, lie on one curve, which contains only the exponents. Calculation for Norton creep with [[$n]] = 8.2 and a constant follow-up factor, no primary load, [[$ductilityrate]] = 0.28, [[$ductilitystress]] = 0, modulus 184.6 GPa. The mean creep coefficient is that of Type 316H steel at 550 °C. The ductility is a power law with 0.023 at 1.08 × 10^{−5} per hour, a value read from a published plot. The absence of shelves is an assumption."
  });

  Book.figure("master-curve", {
    alt: "Master curve of the dwell damage against the relaxation ratio with its maximum", height: 430,
    controls: { n: { label: "Stress exponent [[$n]]", min: 2, max: 15, step: 0.2, value: 8.2 }, n1: { label: "Rate exponent of the ductility [[$ductilityrate]]", min: 0.02, max: 0.98, step: 0.02, value: 0.28 }, m1: { label: "Stress exponent of the ductility [[$ductilitystress]]", min: 0, max: 5, step: 0.1, value: 0 } },
    draw({ n, n1, m1 }, g) {
      const x = worst(n, n1, m1), most = master(x, n, n1, m1), a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "relaxation ratio [[$relaxationratio]] = [[$finalstress]]/[[$startstress]]" }, y: { from: 0, to: 1.1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "[[$dwelldamage]]/[[$refdamage]]" } });
      a.curve(v => 1 - v, { colour: "soft", dash: true, width: 1.5 }); a.line([[x, 0], [x, most]], { colour: "violet", dash: true, width: 1.5 }); a.across(most, { colour: "red", width: 2 });
      a.line([...logGrid(1e-4, 0.03, 40), ...grid(0.035, 0.9995, 200)].map(v => [v, master(v, n, n1, m1)]), { colour: "blue", width: 3 }); a.point(x, most, { colour: "violet" });
      a.label(x, 0, "[[$worstratio]]", { dx: x > 0.9 ? -7 : 7, dy: -10, at: x > 0.9 ? "end" : "start" }); a.label(x < 0.5 ? 1 : 0, most, "[[$mastermaximum]]", { dx: x < 0.5 ? -4 : 8, dy: most > 0.95 ? 18 : -8, at: x < 0.5 ? "end" : "start" });
    },
    legend: () => [["line", "blue", "master curve [[$mastercurve]]. A higher creep coefficient moves the state to the left"], ["dot", "violet", "maximum [[$mastermaximum]] at [[$worstratio]]"], ["dash", "red", "bound [[$mastermaximum]]"], ["dash", "soft", "constant ductility, 1 − [[$relaxationratio]]"]],
    values: ({ n, n1, m1 }) => { const x = worst(n, n1, m1); return [[x < 0.001 ? "below 0.001" : num(x, 3), "[[$worstratio]], relaxation ratio of the greatest damage"], [upper(master(x, n, n1, m1), 3), "[[$mastermaximum]], rounded up"]]; },
    caption: () => "Calculation with the closed form of the theorem: Norton creep with [[$n]] > 1, constant follow-up factor, no primary load, power law of the ductility without shelves."
  });

  Book.figure("bound-length", {
    alt: "Two bounds of the dwell damage against the length of the dwell, and the greatest computed damage", height: 430,
    controls: { s0: stressControl, Z: followControl, low: { label: "Lower shelf of the ductility [[$lowershelf]] in %", min: 0.5, max: 4, step: 0.1, value: 2.3 } },
    draw({ s0, Z, low }, g) {
      const d = { ...STEEL, s0, Z, low: low / 100 }, flat = Z * s0 / (d.E * d.low), top = 1.45 * flat, t = logGrid(10, 1e5, 60), k = COEFFICIENTS;
      const a = g.axes({ x: { from: 10, to: 1e5, log: true, ticks: Book.decades(1, 5), label: "length of the dwell [[$dwelltime]] in h" }, y: { from: 0, to: top, ticks: marks(top), label: "damage of the dwell [[$dwelldamage]]" } });
      a.line(t.map(v => [v, shelved(d, v)]), { colour: "blue", width: 1.5, dash: true }); a.line(t.map(v => [v, Math.max(...k.map(c => shelved({ ...d, A: c * d.A }, v)))]), { colour: "blue", width: 3 });
      a.across(flat, { colour: "gold", dash: false, width: 2.5 }); a.line(t.map(v => [v, bound(d, v, false) + Z * s0 / (d.E * d.high)]), { colour: "red", width: 2.5 });
    },
    legend: () => [["line", "gold", "lower-shelf estimate [[$followup]] [[$startstress]]/([[$E]] [[$lowershelf]])"], ["line", "red", "[[$mastermaximum]] [[$refdamage]] + [[$followup]] [[$startstress]]/([[$E]] [[$uppershelf]])"], ["line", "blue", "greatest damage of 121 creep coefficients from 10^{−4} to 10^{8} times the mean"], ["dash", "blue", "damage with the mean creep coefficient"]],
    values({ s0, Z, low }) { const d = { ...STEEL, s0, Z, low: low / 100 }, most = master(worst(d.n, d.n1, 0), d.n, d.n1, 0), need = most / (1 - d.low / d.high) * d.low, t = Z * s0 / d.E / (need / d.B) ** (1 / d.n1); return [[t > 1e6 ? "over 10^{6} h" : `${+t.toPrecision(2)} h`, "length of the dwell up to which the red bound is the smaller one"]]; },
    caption: () => "Calculation in the page for a ductility with constant shelves: Norton creep with [[$n]] = 8.2, no primary load, [[$ductilityrate]] = 0.28, [[$ductilitystress]] = 0, [[$uppershelf]] = 0.40, modulus 184.6 GPa, mean creep coefficient of Type 316H steel at 550 °C. The power law of the ductility gives 0.023 at 1.08 × 10^{−5} per hour, a value read from a published plot, and does not change with the selected shelf. A lower shelf other than 0.023 is an assumption. The bound of the theorem is the smaller one of the red and the gold line."
  });

  // ---------- conservative creep law ----------
  Book.figure("sensitivity-terms", {
    alt: "The two terms of the derivative of the damage with respect to the creep coefficient. They are equal where the damage is greatest", height: w => w < 640 ? 640 : 380,
    controls: { n1: { label: "Rate exponent of the ductility [[$ductilityrate]]", min: 0, max: 1, step: 0.02, value: 0.28 }, s0: stressControl, t: lengthControl },
    draw({ n1, s0, t }, g) {
      const w = g.width, narrow = w < 640, h = length(t), d = { ...STEEL, s0, Z: 3, n1, B: STEEL.low / 1.08e-5 ** n1 }, k = logGrid(1e-3, 1e3, 120), at = c => ({ ...d, A: c * d.A }), damage = k.map(c => smooth(at(c), h)), gain = k.map(c => { const e = at(c), r = e.A * (s0 * relaxed(e, h)) ** e.n; return h * r / (e.B * r ** n1); }), loss = damage.map(v => n1 * v);
      const top1 = 1.1 * Math.max(...damage), top2 = 1.1 * Math.max(...gain, ...loss), x = { from: 1e-3, to: 1e3, log: true, ticks: Book.decades(-3, 3), label: "creep coefficient [[$norton]]/[[$meannorton]]" };
      const a = g.axes({ x, y: { from: 0, to: top1, ticks: marks(top1), label: "damage [[$dwelldamage]]" }, box: narrow ? [54, 34, w - 14, 270] : [54, 34, w * 0.5 - 14, 330] }), b = g.axes({ x, y: { from: 0, to: top2, ticks: marks(top2), label: "gain and loss" }, box: narrow ? [54, 354, w - 14, 590] : [w * 0.5 + 52, 34, w - 14, 330] });
      a.line(k.map((c, i) => [c, damage[i]]), { colour: "blue", width: 3 }); b.line(k.map((c, i) => [c, gain[i]]), { colour: "red", width: 3 }); b.line(k.map((c, i) => [c, loss[i]]), { colour: "gold", width: 3 });
      const c = n1 > 0 && n1 < 1 ? coefficient(d, worst(d.n, n1, 0), h) / d.A : 0;
      if (c > 1e-3 && c < 1e3) { for (const q of [a, b]) q.up(c, { colour: "violet" }); a.point(c, smooth(at(c), h), { colour: "violet" }); b.point(c, n1 * smooth(at(c), h), { colour: "violet" }); }
    },
    legend: ({ n1, s0, t }) => { const d = { ...STEEL, s0, Z: 3, n1, B: STEEL.low / 1.08e-5 ** n1 }, c = n1 > 0 && n1 < 1 ? coefficient(d, worst(d.n, n1, 0), length(t)) / d.A : 0; return [["line", "blue", "damage [[$dwelldamage]]"], ["line", "red", "gain: [[$dwelltime]] times the damage rate at the end of the dwell"], ["line", "gold", "loss: [[$ductilityrate]] [[$dwelldamage]]"], ...(c > 1e-3 && c < 1e3 ? [["dot", "violet", "equal terms: greatest damage"]] : [])]; },
    values({ n1, s0, t }) { return [[n1 > 0 && n1 < 1 ? peak({ ...STEEL, s0, Z: 3, n1 }, length(t)) : "none", "creep coefficient of the greatest damage, relative to the mean"]]; },
    caption: () => "Calculation with the closed form: Norton creep with [[$n]] = 8.2, [[$followup]] = 3, no primary load, power law of the ductility without shelves with [[$ductilitystress]] = 0. For [[$ductilityrate]] = 1 the gain is equal to the loss and to the damage, which does not depend on the creep coefficient. The line of the loss then covers that of the gain. Modulus 184.6 GPa, mean creep coefficient of Type 316H steel at 550 °C. For each [[$ductilityrate]] the factor [[$ductilityfactor]] is chosen for the ductility 0.023 at 1.08 × 10^{−5} per hour, a value read from a published plot. The absence of shelves and the exponents other than 0.28 are assumptions."
  });

  Book.figure("three-ductilities", {
    alt: "Damage of a dwell against the creep coefficient for three models of the ductility that agree for one cast", height: w => w < 640 ? 410 : 430,
    controls: { s0: stressControl, t: lengthControl, F: { label: "Scatter of the creep coefficient: factor on each side", min: 1.5, max: 20, step: 0.5, value: 5 } },
    draw({ s0, t, F }, g) {
      const h = length(t), all = models({ s0 }), at = (m, k) => smooth({ ...m, A: k * STEEL.A }, h), top = 1.12 * Math.max(...all.flatMap(([, m]) => logGrid(1 / F, F, 20).map(k => at(m, k))));
      const a = g.axes({ x: { from: 0.02, to: 50, log: true, ticks: [[0.1, "0.1"], [1, "1"], [10, "10"]], label: "creep coefficient [[$norton]]/[[$meannorton]]" }, y: { from: 0, to: top, ticks: marks(top), label: "damage of the dwell [[$dwelldamage]]" } });
      a.area([[1 / F, 0], [F, 0], [F, top], [1 / F, top]], { colour: "gold", fade: 0.15 });
      for (const [c, m] of all) { const inner = c === "violet" ? Math.min(F, Math.max(1 / F, coefficient(m, worst(m.n, m.n1, m.m1), h) / STEEL.A)) : c === "blue" ? F : 1 / F; a.line(logGrid(0.02, 50, 160).map(k => [k, at(m, k)]), { colour: c, width: 3 }); a.point(inner, at(m, inner), { colour: c }); }
      a.point(1, at(all[1][1], 1), { colour: "ink", size: 5 });
    },
    legend: () => [["line", "blue", "ductility as a function of the stress, [[$ductilityrate]] = 0"], ["line", "violet", "ductility as a function of the creep rate, [[$ductilityrate]] = 0.28"], ["line", "red", "damage rate as a function of the stress, [[$ductilityrate]] = 1"], ["dot", "soft", "in the colour of each model: greatest damage within the scatter"], ["area", "gold", "scatter of the creep coefficient"], ["dot", "ink", "tested cast, [[$norton]] = [[$meannorton]]"]],
    caption: () => "Calculation with the closed form: Norton creep with [[$n]] = 8.2, [[$followup]] = 3, no primary load, modulus 184.6 GPa. The creep coefficient of the tested cast is the mean of Type 316H steel at 550 °C, and its ductility is 0.023 at 1.08 × 10^{−5} per hour, a value read from a published plot. The absence of shelves and the exponents other than [[$ductilityrate]] = 0.28 with [[$ductilitystress]] = 0 are assumptions. The three models have the same [[$damagepower]] = −1.296 and, for the tested cast, the same ductility at each stress, so that they give the same damage for every dwell of the tested cast. Their stress exponents [[$ductilitystress]] are −2.296, 0 and 5.904."
  });

  Book.figure("one-cast", {
    alt: "Ductility against stress from three models: one line for the cast that was tested, three lines for another cast", height: 430,
    controls: { k: { label: "Creep coefficient of the second cast relative to the first", min: -1, max: 1, step: 0.05, value: 0.7, show: v => num(10 ** v, 2) } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 150, to: 400, log: true, ticks: Book.ticks(150, 200, 250, 300, 400), label: "stress [[$sigma]] in MPa" }, y: { from: 1e-4, to: 1, log: true, ticks: Book.decades(-4, 0), label: "ductility [[$ductility]]" } }), ductility = (m, A, s) => m.B * (A * s ** m.n) ** m.n1 * s ** -m.m1;
      const all = models({ s0: 300 }); a.curve(s => ductility(all[0][1], STEEL.A, s), { colour: "gold", width: 9 }); all.forEach(([c, m], i) => a.curve(s => ductility(m, 10 ** k * STEEL.A, s), { colour: c, width: 2.5, dash: i === 1 && Math.abs(k) < 0.01 }));
    },
    legend: () => [["thick", "gold", "first cast: the three models give one line"], ["line", "blue", "second cast, ductility that depends on the stress only"], ["line", "violet", "second cast, ductility that depends on the creep rate only, [[$ductilityrate]] = 0.28"], ["line", "red", "second cast, damage rate that depends on the stress only, [[$ductilityrate]] = 1"]],
    caption: () => "Calculation for Norton creep with [[$n]] = 8.2. The constants of the three models are chosen so that they agree for the mean creep coefficient of Type 316H steel at 550 °C. Tests on this cast alone cannot separate them. For a cast with another creep coefficient each model moves the line by another distance. The ductility of the first cast is a power law with 0.023 at 1.08 × 10^{−5} per hour, a value read from a published plot. The absence of shelves and the exponents other than [[$ductilityrate]] = 0.28 are assumptions. Below the ductility 0.023 and above 0.40 the lines do not describe the steel."
  });

  Book.figure("held-stress", {
    alt: "Damage divided by the reference damage against the relaxation ratio if a part of the mean stress does not relax", height: 420,
    controls: { chi: { label: "Held ratio [[$heldratio]]", min: 0, max: 0.8, step: 0.01, value: 0.1 } },
    draw({ chi }, g) {
      const { n, n1 } = STEEL, a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "relaxation ratio [[$relaxationratio]] = [[$finalstress]]/[[$startstress]]" }, y: { from: 0, to: 2, ticks: Book.ticks(0, 0.5, 1, 1.5, 2), label: "[[$dwelldamage]]/[[$refdamage]]" } }), x = [...logGrid(0.02, 0.15, 90), ...grid(0.16, 0.999, 90)];
      a.line(x.map(v => [v, master(v, n, n1, 0)]), { colour: "soft", dash: true, width: 2 }); a.across(master(worst(n, n1, 0), n, n1, 0), { colour: "red" }); a.line(x.map(v => [v, held(v, n, n1, 0, chi)]), { colour: "blue", width: 3 });
    },
    legend: () => [["line", "blue", "with the held ratio [[$heldratio]]. A higher creep coefficient moves the state to the left"], ["dash", "soft", "without a held mean stress, [[$heldratio]] = 0"], ["dash", "red", "maximum [[$mastermaximum]] for [[$heldratio]] = 0"]],
    values: ({ chi }) => [[chi > 0 ? "no" : "yes", "the damage has a bound for every creep coefficient"], [chi >= 0.72 ? "no, proved" : chi >= 0.2 ? "no, computed" : "yes", "a higher creep coefficient can reduce the damage"]],
    caption: () => "Integral over the stress by Simpson's rule in the page: Norton creep with [[$n]] = 8.2, no primary load, [[$ductilityrate]] = 0.28, [[$ductilitystress]] = 0, constant follow-up factor. The ductility is a power law, and the absence of shelves is an assumption. The multiaxial factor of the ductility is exponential, and the reference damage contains its value at the start of the dwell. From [[$heldratio]] = 0.72 on, a theorem excludes a reduction. The critical value 0.198 for these exponents is computed."
  });

  // ---------- effect of the follow-up factor ----------
  Book.figure("two-dwells", {
    alt: "Stress and creep strain of two dwells with different follow-up factors against time", height: pair,
    controls: { Z: { label: "Larger factor [[$followup]]_{2}, with [[$followup]]_{1} = 1", min: 1.5, max: 10, step: 0.5, value: 3 } },
    draw({ Z }, g) {
      const d = { ...STEEL, s0: 300 }, t = grid(0, 1, 80).map(u => 2000 * u ** 3), of = z => t.map(v => 300 * relaxed({ ...d, Z: z }, v)), strain = (z, s) => 1000 * z * (300 - s) / STEEL.E, [one, two] = [of(1), of(Z)], x = { from: 0, to: 2000, ticks: Book.ticks(0, 500, 1000, 1500, 2000), label: "time [[$t]] in h" }, top = 1.15 * strain(Z, two.at(-1));
      const a = g.axes({ x, y: { from: 0, to: 320, ticks: Book.ticks(0, 100, 200, 300), label: "stress [[$sigma]] in MPa" }, box: left(g) }), b = g.axes({ x, y: { from: 0, to: top, ticks: marks(top), label: "creep strain [[$strain]] in 10^{−3}" }, box: right(g) });
      a.area([...t.map((v, i) => [v, one[i]]), ...t.map((v, i) => [v, two[i]]).reverse()], { colour: "red" }); a.line(t.map((v, i) => [v, one[i]]), { colour: "blue", width: 3 }); a.line(t.map((v, i) => [v, two[i]]), { colour: "red", width: 3 });
      b.line(t.map((v, i) => [v, strain(1, one[i])]), { colour: "blue", width: 3 }); b.line(t.map((v, i) => [v, strain(Z, two[i])]), { colour: "red", width: 3 });
    },
    legend: ({ Z }) => [["line", "blue", "[[$followup]]_{1} = 1, constant total strain"], ["line", "red", `[[$followup]]_{2} = ${Z}`], ["area", "red", "stress of the second dwell in excess of the first"]],
    caption: () => "Both dwells start at 300 MPa. The one with the larger factor relaxes more slowly. Its stress is at every time at least as high, so that its creep rate is too, and it accumulates more creep strain. Closed form for Norton creep with [[$n]] = 8.2 and the mean creep coefficient of Type 316H steel at 550 °C, modulus 184.6 GPa, no primary stress."
  });

  Book.figure("rate-direction", {
    alt: "Damage rate against stress on logarithmic scales for a chosen ductility exponent, with the stresses of two dwells at the same time", height: 430,
    controls: { n1: { label: "Exponent of the creep rate in the ductility [[$ductilityrate]]", min: 0, max: 1.4, step: 0.02, value: 0.28 } },
    draw({ n1 }, g) {
      const power = STEEL.n * (1 - n1), a = g.axes({ x: { from: 0.4, to: 1, log: true, ticks: Book.ticks(0.4, 0.5, 0.6, 0.8, 1), label: "stress over stress at the start [[$sigma]]/[[$startstress]]" }, y: { from: 1e-4, to: 1e2, log: true, ticks: Book.decades(-4, 2), label: "damage rate [[$damagerate]], relative to the start" } });
      a.across(1, { colour: "soft" }); a.curve(x => x ** power, { colour: power > 1e-9 ? "blue" : power < -1e-9 ? "red" : "ink", width: 3 });
      for (const [Z, open] of [[1, true], [5, false]]) { const x = relaxed({ ...STEEL, s0: 300, Z }, 1000); a.line([[x, 1e-4], [x, x ** power]], { colour: "violet", dash: true, width: 1.5 }); a.point(x, x ** power, { colour: "violet", open }); }
    },
    legend: ({ n1 }) => { const p = STEEL.n * (1 - n1); return [["line", p > 1e-9 ? "blue" : p < -1e-9 ? "red" : "ink", p > 1e-9 ? "damage rate that rises with the stress" : p < -1e-9 ? "damage rate that falls with the stress" : "damage rate that does not depend on the stress"], ["open", "violet", "dwell with [[$followup]] = 1 after 1000 h"], ["dot", "violet", "dwell with [[$followup]] = 5 after 1000 h, at a higher stress"], ["dash", "soft", "damage rate at the start"]]; },
    values({ n1 }) { const d = { ...STEEL, s0: 300, n1 }; return [[num(STEEL.n * (1 - n1), 1), "exponent [[$damagerateexponent]]"], [num(smooth({ ...d, Z: 5 }, 1000) / smooth({ ...d, Z: 1 }, 1000), 2), "damage for [[$followup]] = 5 over that for [[$followup]] = 1, dwells of 1000 h"]]; },
    caption: () => "The slope of the line is the exponent [[$damagerateexponent]] = [[$n]] (1 − [[$ductilityrate]]) + [[$ductilitystress]]. If it is positive, the dwell at the higher stress has the higher damage rate. If it is negative, it has the lower one. If it is zero, the two rates are equal. Calculation with the closed form for Norton creep with [[$n]] = 8.2 and the mean creep coefficient of Type 316H steel at 550 °C, modulus 184.6 GPa, [[$startstress]] = 300 MPa, [[$ductilitystress]] = 0, no shelves, no primary stress. The exponent [[$ductilityrate]] is varied as an assumption."
  });

  Book.figure("damage-wedge", {
    alt: "Damage of a dwell against the follow-up factor between two limits", height: 420,
    controls: { n1: { label: "Rate exponent of the ductility [[$ductilityrate]]", min: 0, max: 2, step: 0.05, value: 0.3 }, m1: { label: "Stress exponent of the ductility [[$ductilitystress]]", min: 0, max: 4, step: 0.5, value: 0 }, s0: stressControl },
    draw({ n1, m1, s0 }, g) {
      const d = { ...STEEL, s0, n1, m1, B: 1 }, one = smooth({ ...d, Z: 1 }, 1500), at = Z => smooth({ ...d, Z }, 1500) / one, top = Math.max(2.5, 1.15 * at(10)), turn = Math.min(10, top);
      const a = g.axes({ x: { from: 1, to: 10, ticks: Book.ticks(1, 2, 4, 6, 8, 10), label: "follow-up factor [[$followup]]" }, y: { from: 0, to: top, ticks: marks(top), label: "damage, relative to [[$followup]] = 1" } });
      a.area([[1, 1], [turn, turn], ...(turn < 10 ? [[10, top]] : []), [10, 1]], { colour: "gold", fade: 0.16 }); a.line([[1, 1], [turn, turn]], { colour: "gold", width: 2 }); a.across(1, { colour: "gold", dash: false, width: 2 }); a.curve(at, { colour: "blue", width: 3 });
    },
    legend: ({ n1, m1 }) => [["line", "blue", "damage [[$dwelldamage]] of a dwell of 1500 h"], ["line", "gold", "limits: no change, and increase in proportion to [[$followup]]"], ["area", "gold", 8.2 * (1 - n1) + m1 >= -1e-9 ? "region that the two theorems allow" : "region between the limits. The lower limit is not valid here"]],
    values: ({ n1, m1 }) => { const p = 8.2 * (1 - n1) + m1; return [[num(Math.abs(p) < 1e-9 ? 0 : p, 2), "[[$damagerateexponent]], stress exponent of the damage rate"], [p >= -1e-9 ? "no" : "yes", "a larger [[$followup]] reduces the damage"]]; },
    caption: () => "Calculation with the closed form: Norton creep with [[$n]] = 8.2 and the mean creep coefficient of Type 316H steel at 550 °C, no primary load, modulus 184.6 GPa. The ductility is assumed as a power law without shelves. Every curve is divided by its own value at [[$followup]] = 1."
  });

  const stored = {}, damages = constant => stored[constant] ||= [1, 1.5, 2, 3, 4, 6, 8, 10, 14, 20].map(Z => [Z, hardening(Z, constant).at(-1)[2]]);
  Book.figure("hardening-primary", {
    alt: "A case in which a larger follow-up factor gives less damage: strain hardening, a primary load and a ductility that depends on the creep rate", height: w => w < 640 ? 660 : 390,
    choices: { ductility: { label: "Ductility", options: [["rate", "Depends on the creep rate"], ["constant", "Constant"]], value: "rate" } },
    controls: { Z: { label: "Follow-up factor [[$followup]] of the second dwell", min: 2, max: 20, step: 1, value: 10 } },
    draw({ ductility, Z }, g) {
      const w = g.width, narrow = w < 640, c = ductility === "constant", one = hardening(1, c), two = hardening(Z, c), rows = damages(c), top = 1.15 * Math.max(...rows.map(r => r[1]), two.at(-1)[2]), y = { from: 0, to: top, ticks: marks(top) };
      const a = g.axes({ x: { from: 0.01, to: 240, log: true, ticks: [[0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"], [100, "100"]], label: "time [[$t]]" }, y: { ...y, label: "damage since the start" }, box: narrow ? [54, 34, w - 14, 280] : [54, 34, w * 0.5 - 14, 340] });
      for (const [all, colour] of [[one, "red"], [two, "blue"]]) a.line(all.map(s => [s[1], s[2]]), { colour, width: 3 });
      const b = g.axes({ x: { from: 1, to: 20, ticks: Book.ticks(1, 5, 10, 15, 20), label: "follow-up factor [[$followup]]" }, y: { ...y, label: "damage of the dwell" }, box: narrow ? [54, 368, w - 14, 610] : [w * 0.5 + 52, 34, w - 14, 340] });
      b.line(rows, { colour: "ink", width: 2 }); b.point(1, one.at(-1)[2], { colour: "red" }); b.point(Z, two.at(-1)[2], { colour: "blue" });
    },
    legend: ({ Z }) => [["line", "red", "dwell with [[$followup]] = 1"], ["line", "blue", `dwell with [[$followup]] = ${Z}`], ["line", "ink", "damage at the end, from ten values of [[$followup]]"], ["dot", "soft", "in the colour of each dwell: its damage at the end"]],
    values({ ductility, Z }) { const c = ductility === "constant"; return [[num(hardening(1, c).at(-1)[2], 1), "damage for [[$followup]] = 1"], [num(hardening(Z, c).at(-1)[2], 1), `damage for [[$followup]] = ${Z}`]]; },
    caption: ({ ductility }) => `The page integrates the stress, the time and the damage for the creep rate [[$sigma]]²/[[$strain]] with [[$E]] = 100, [[$startstress]] = 201, [[$primarystress]] = 1 and the length of the dwell 240, all without units. ${ductility === "rate" ? "The ductility is the creep rate, kept between 1 and 100. This is the case of the theorem." : "The ductility is the constant 20."} The numbers are chosen to make the effect large. They do not describe a steel.`
  });
}
