// Graphs of [[casts]]: casts, damage-of-a-cast, single-strength, untested-casts, unknown-dependence.
// The damage of the components and the ratios of the casts are in data/casts.json. Times are divided by the redistribution time.
{
  const { num, ticks, range } = Book, { abs, min, max, sqrt, log, log10, exp, floor } = Math;
  const N = 9.70335, M = 7.55519, LAW = { rate: x => 1.06345e-26 * x ** N, life: x => 7.24031e19 * x ** -M };   // mean laws of the steel, 1/h and h for a stress in MPa
  const DATA = Book.data("casts"), FIRST = DATA.times[0], LAST = DATA.times.at(-1);
  const NAMES = { bar: "constant stress", tube: "bore of a tube", plate: "edge of a hole", held: "constant length" }, COLOUR = { bar: "ink", tube: "blue", plate: "red", held: "gold" };
  const spaced = (from, to, k) => range(0, k).map(i => from * (to / from) ** (i / k));
  const mean = (v, f = x => x) => v.reduce((s, x, i) => s + f(x, i), 0) / v.length;
  const deviation = v => { const m = mean(v); return sqrt(mean(v, x => (x - m) ** 2)); };

  /** Two panels beside each other on a screen and one above the other on a phone. */
  const HIGH = w => w > 560 ? 372 : 660;
  const box = (g, i) => { const w = g.width, h = g.height; return w > 560 ? [i ? w / 2 + 52 : 54, 34, i ? w - 12 : w / 2 - 14, h - 50] : [54, i ? h / 2 + 34 : 34, w - 12, i ? h - 50 : h / 2 - 50]; };
  const even = (top, from = 0) => { const d = 10 ** floor(log10(top / 2.5)), step = d * [1, 2, 5, 10].find(m => top / (d * m) <= 5.01), k = max(0, -floor(log10(step) + 1e-9)); return range(0, floor(top / step + 1e-9)).map(i => i * step).filter(v => v >= from).map(v => [v, num(v, k)]); };
  const TIMES = [[0.001, "0.001"], [0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"], [100, "10²"], [1000, "10³"]];

  // ---------------------------------------------------------------- damage of a component made of the reference material
  /** Value at the time t of a stored curve, along straight lines in logarithmic coordinates. Not a number outside the stored times. */
  function stored(values, t) {
    const x = log10(t / FIRST) / log10(LAST / FIRST) * (values.length - 1);
    if (x < -1e-9 || x > values.length - 1 + 1e-9) return NaN;
    const i = min(values.length - 2, max(0, floor(x)));
    return values[i] * (values[i + 1] / values[i]) ** (x - i);
  }
  /** Bar held at constant length after loading: relaxed stress, damage and weight of life, with the stress at the start as unit and as reference stress. */
  const held = (n = N, m = M) => { const p = 1 - m / (n - 1), x = t => 1 + (n - 1) * t; return { stress: t => x(t) ** (-1 / (n - 1)), damage: t => (x(t) ** p - 1) / (p * (n - 1)), weight: t => p * (1 - 1 / x(t)) / (1 - x(t) ** -p) }; };
  const HELD = held(), unit = DATA.curves.held.damage[DATA.times.indexOf(1)] / HELD.damage(1);
  const damage = {
    bar: t => DATA.curves.bar.damage[DATA.times.indexOf(1)] * t, held: t => unit * HELD.damage(t),
    tube: t => stored(DATA.curves.tube.damage, t), plate: t => stored(DATA.curves.plate.damage, t), rising: t => t ** 2 };
  const stress = { bar: () => 1, held: HELD.stress, tube: t => stored(DATA.curves.tube.stress, t) / DATA.curves.tube.stress[0], plate: t => stored(DATA.curves.plate.stress, t) / DATA.curves.plate.stress[0], rising: t => (0.05 + t) ** (1 / M) };
  const weight = { bar: () => 1, held: HELD.weight, tube: t => stored(DATA.curves.tube.weight, t), plate: t => stored(DATA.curves.plate.weight, t), rising: () => 2 };
  /** Damage at the time T of a cast with the life ratio k and the ductility ratio y. */
  const ofCast = (D, T, k, y) => D(y / k * T) / y;
  const ofStrength = (D, T, S, n = N, m = M) => ofCast(D, T, S ** m, S ** (m - n));

  const LOGS = DATA.casts.map(([life, rate]) => [log(life), log(life * rate)]), lives = LOGS.map(c => c[0]), ductilities = LOGS.map(c => c[1]);
  const SD = { life: deviation(lives), ductility: deviation(ductilities) };
  const MEASURED = mean(LOGS, c => (c[0] - mean(lives)) * (c[1] - mean(ductilities))) / SD.life / SD.ductility;
  /** Standard deviation of the logarithm of a damage that grows as the power w of time. */
  const powerScatter = (w, r) => sqrt(max(0, (w * SD.life) ** 2 + ((1 - w) * SD.ductility) ** 2 + 2 * w * (1 - w) * r * SD.life * SD.ductility));
  const leastWeight = r => { const c = r * SD.life * SD.ductility; return (SD.ductility ** 2 - c) / (SD.life ** 2 + SD.ductility ** 2 - 2 * c); };
  const LIMIT = sqrt(SD.life ** 2 + SD.ductility ** 2);

  // ================================================================ chapter
  Book.figure("casts-scatter", {
    alt: "Weight of life or stress in four components against time, and standard deviation of the logarithm of the damage of 18 casts", height: HIGH,
    choices: { q: { label: "Quantity in the left graph", options: [["weight", "weight of life"], ["stress", "stress"]], value: "weight" } },
    draw({ q }, g) {
      const x = { from: 0.01, to: 10, log: true, ticks: TIMES.slice(1, 5), label: "time, [[$t]]/[[$tred]]" }, top = q === "weight" ? 1.1 : 2.5;
      const a = g.axes({ x, y: { from: 0, to: top, ticks: q === "weight" ? ticks(0, 0.5, 1) : ticks(0, 0.5, 1, 1.5, 2, 2.5), label: q === "weight" ? "(a) weight of life [[$lifeweight]]" : "(a) stress / [[$refstress]]" }, box: box(g, 0) });
      const b = g.axes({ x, y: { from: 0, to: 1.3, ticks: ticks(0, 0.5, 1), label: "(b) standard deviation of ln(damage)" }, box: box(g, 1) });
      for (const k of Object.keys(NAMES)) { const c = DATA.curves[k], at = v => DATA.times.map((t, i) => [t, v[i]]).filter(p => p[0] > 0.0099); a.line(at(c[q]), { colour: COLOUR[k] }); b.line(at(c.scatter), { colour: COLOUR[k] }); }
      b.across(LIMIT, { colour: "violet" });
    },
    legend: () => [...Object.keys(NAMES).map(k => ["line", COLOUR[k], NAMES[k]]), ["dash", "violet", "upper limit from the tests, [[:variance]]"]],
    values: () => { const i = DATA.times.indexOf(1); return Object.keys(NAMES).map(k => [num(DATA.curves[k].scatter[i], 2), `standard deviation at [[$tred]], ${NAMES[k]}`]); },
    caption: ({ q }) => `Calculated for four components of Type 304 steel at 593 °C and 18 casts with the measured ratios of life and ductility of [[@mcafee-1980]]. (a) ${q === "weight" ? "Damage rate divided by the mean damage rate, in the reference material." : "Equivalent stress at the point considered divided by the reference stress, in the reference material. The bar at constant length carries no load, and its stress at the start is used instead."} (b) Scatter of the damage between the 18 casts at the same time. The elastic modulus is assumed to be 150 GPa, the material does not yield, and the mean laws are extrapolated below 69 MPa.`
  });

  // ================================================================ damage of a cast
  const SHOWN = { bar: "bar, constant stress", tube: "bore of a tube", plate: "edge of a hole", held: "bar, constant length", rising: "rising damage rate" };
  const placed = ({ k, y, c }) => { const D = damage[c], s = y / k, all = D(1); return { D: t => D(t) / all, s, read: D(s) / all, cast: D(s) / all / y, low: min(1 / k, 1 / y), high: max(1 / k, 1 / y) }; };
  const TWO = { k: { label: "Life ratio [[$liferatio]] of the cast", min: 0.4, max: 3, step: 0.05, value: 0.5 }, y: { label: "Ductility ratio [[$ductilityratio]] of the cast", min: 0.5, max: 2, step: 0.05, value: 1.3 } };
  Book.figure("casts-ratios", {
    alt: "Creep strain against time in a creep test for the reference material and for a cast with another life and another ductility", height: 340, controls: TWO,
    draw({ k, y }, g) {
      const a = g.axes({ x: { from: 0, to: 1.12 * max(1, k), ticks: even(1.12 * max(1, k)), label: "time / [[$referencelife]]" }, y: { from: 0, to: 1.15 * max(1, y), ticks: even(1.15 * max(1, y)), label: "creep strain / ([[$referencerate]] [[$referencelife]])" } });
      a.line([[1, 0], [1, 1], [0, 1]], { colour: "blue", dash: true, width: 1.2 }); a.line([[k, 0], [k, y], [0, y]], { colour: "red", dash: true, width: 1.2 });
      a.line([[0, 0], [1, 1]], { colour: "blue" }); a.line([[0, 0], [k, y]], { colour: "red" }); a.point(1, 1, { colour: "blue", size: 7 }); a.point(k, y, { colour: "red", size: 7 });
    },
    legend: () => [["line", "blue", "reference material"], ["line", "red", "cast"], ["dot", "ink", "rupture: the life and the ductility of each material are read at the dashed lines"]],
    values: ({ k, y }) => [[num(y / k, 2), "creep rate of the cast over that of the reference material, [[$ductilityratio]]/[[$liferatio]]"]],
    caption: () => "Calculated on this page with [[:ratios]]. Creep test at one constant stress, at the minimum creep rate. Primary and tertiary creep are left out. The slope of a line is the creep rate, and its end is rupture. The cast is described by the two coordinates of its end."
  });

  Book.figure("casts-scaling", {
    alt: "Stress history of a component made of the reference material and of a cast, and the damage of the cast read from the damage curve of the reference material", height: HIGH, controls: TWO,
    choices: { c: { label: "Component", options: Object.entries(SHOWN), value: "held" } },
    draw(v, g) {
      const { y, c } = v, { D, s, read, cast } = placed(v), far = max(1.6, 1.15 * s), up = 1.12 * max(1, read, cast), times = spaced(0.0011, far, 120), x = { from: 0, to: far, ticks: even(far), label: "time / time considered" };
      const high = c === "rising" ? 1.6 : 1.1, h = g.axes({ x, y: { from: 0, to: high, ticks: ticks(0, 0.5, 1), label: "(a) stress at the point, relative" }, box: box(g, 0) });
      h.line(times.map(t => [t, stress[c](t)]), { colour: "blue" }); h.line(times.map(t => [t, stress[c](s * t)]), { colour: "red" });
      const level = stress[c](s); h.line([[1, level], [s, level]], { colour: "soft", dash: true }); h.point(s, level, { colour: "red", size: 7, open: true }); h.point(1, level, { colour: "red", size: 7 });
      const a = g.axes({ x, y: { from: 0, to: up, ticks: even(up), label: "(b) damage / reference damage" }, box: box(g, 1) });
      a.line([[0, 0], ...times.map(t => [t, D(t)])], { colour: "blue" });
      a.line([[s, 0], [s, read], [1, read], [1, 0]], { colour: "soft", dash: true });
      a.point(1, 1, { colour: "blue", size: 7 }); a.point(s, read, { colour: "red", size: 7, open: true }); a.point(1, cast, { colour: "red", size: 7 });
      if (abs(a.Y(cast) - a.Y(read)) > 24) g.arrow(a.X(1), a.Y(read), a.X(1), a.Y(cast) + (cast > read ? 9 : -9), { colour: "red" });
    },
    legend: () => [["line", "blue", "component made of the reference material"], ["line", "red", "component made of the cast"], ["open", "red", "state of the reference material at the time [[$ductilityratio]][[$finaltime]]/[[$liferatio]]"], ["dot", "red", "state of the cast at the time [[$finaltime]]. In (b) the damage read is divided by [[$ductilityratio]]"]],
    values: v => { const p = placed(v); return [[num(p.s, 2), "time at which the reference solution is read, over the time considered"], [num(p.read, 2), "damage read there, over the damage at the time considered"], [num(p.cast, 2), "the same divided by [[$ductilityratio]]: damage of the cast over that of the reference material"]]; },
    caption: ({ c }) => c === "rising" ? "Schematic: damage that grows as the square of the time, under a stress that rises. The scaling holds here too." : `Calculated on this page with [[:cast]] (${SHOWN[c]}). The time considered is ${"[[$tred]]"}. (a) Stress at the point over its value at the start of the stored calculation. The cast passes through the same states as the reference material, but at other times. (b) Damage over that of the reference material at the time considered.${c === "tube" || c === "plate" ? " The curve of the cast in (a) is shown where it is read within the times of the stored calculation." : ""}`
  });

  Book.figure("casts-mean", {
    alt: "Two damage curves with the chord from the origin: under relaxation its slope decreases with time, at an increasing damage rate it increases", height: HIGH,
    controls: { t: { label: "Time, over the end of the graph", min: 0.1, max: 1, step: 0.05, value: 0.7 } },
    draw({ t }, g) {
      const kind = [["(a) damage, stress relaxes", x => damage.plate(x) / damage.plate(1)], ["(b) damage, stress rises", x => x * x]];
      kind.forEach(([label, D], i) => {
        const a = g.axes({ x: { from: 0, to: 1, ticks: ticks(0, 0.5, 1), label: "time" }, y: { from: 0, to: 1.1, ticks: ticks(0, 0.5, 1), label }, box: box(g, i) });
        a.line([[0, 0], [t / 2, D(t / 2)]], { colour: "gold" }); a.line([[0, 0], [t, D(t)]], { colour: "red" });
        a.line([[0, 0], ...spaced(0.0011, 1, 120).map(x => [x, D(x)])], { colour: "blue" }); a.point(t / 2, D(t / 2), { colour: "gold", size: 6 }); a.point(t, D(t), { colour: "red", size: 7 });
      });
    },
    legend: () => [["line", "blue", "damage [[$referencedamage]]"], ["line", "gold", "mean damage rate up to half the time: slope of the chord"], ["line", "red", "mean damage rate up to the time: slope of the chord"]],
    values: ({ t }) => [[num(damage.plate(t) / damage.plate(t / 2) / 2, 2), "mean damage rate at the time over that at half the time, (a)"], ["2.00", "the same for (b)"]],
    caption: () => "(a) Edge of a hole in a plate under tension, calculated for Type 304 steel, up to [[$tred]]. The stress decreases, and every later chord is less steep. The condition of the theorems is fulfilled. (b) Schematic: damage as the square of the time. The chord becomes steeper, and the theorems on two casts do not apply."
  });

  Book.figure("casts-two", {
    alt: "Damage curve of the reference material between a horizontal line and a straight line through the origin, on which the second cast is read", height: 360,
    controls: { s: { label: "Creep rate of the second cast over that of the first", min: 0.2, max: 2.5, step: 0.05, value: 1.8 } },
    choices: { c: { label: "Component", options: Object.entries(SHOWN), value: "tube" } },
    draw({ s, c }, g) {
      const D = x => damage[c](x) / damage[c](1), a = g.axes({ x: { from: 0, to: 2.6, ticks: ticks(0, 0.5, 1, 1.5, 2, 2.5), label: "time / time at which the first cast is read" }, y: { from: 0, to: 2.6, ticks: ticks(0, 0.5, 1, 1.5, 2, 2.5), label: "damage / damage read for the first cast" } });
      a.area([[0, 0], [0, 1], [2.6, 1], [2.6, 2.6]], { colour: "gold" });
      a.line([[0, 1], [2.6, 1]], { colour: "gold", width: 1.5 }); a.line([[0, 0], [2.6, 2.6]], { colour: "gold", width: 1.5 });
      a.line([[0, 0], ...spaced(0.0011, 2.6, 160).map(x => [x, D(x)])], { colour: "blue" });
      a.line([[s, 0], [s, max(1, s)]], { colour: "soft", dash: true }); a.point(1, 1, { colour: "blue", size: 7 }); a.point(s, D(s), { colour: "red", size: 7 });
    },
    legend: () => [["line", "blue", "damage of the reference material"], ["dot", "blue", "reading for the first cast"], ["dot", "red", "reading for the second cast"], ["area", "gold", "region between a constant damage and a damage in proportion to the time"]],
    values: ({ s, c }) => { const q = damage[c](s) / damage[c](1); return [[num(q, 2), "damage read for the second cast over that for the first"], [`${num(min(1, s), 2)} to ${num(max(1, s), 2)}`, c === "rising" ? "range for a mean damage rate that does not increase. It does not apply here" : "range by the two conditions"]]; },
    caption: ({ c }) => `${c === "rising" ? "Schematic: damage as the square of the time. The mean damage rate increases, and the curve leaves the shaded region." : `Calculated on this page (${SHOWN[c]}), with the first cast read at [[$tred]].`} A curve that does not decrease and whose mean slope does not increase must stay in the shaded region. The damage of each cast is its reading divided by its ductility ratio. This turns the two edges of the region into the two limits of [[:between]].`
  });

  Book.figure("casts-tangent", {
    alt: "Damage against time in logarithmic coordinates with the tangent whose slope is the weight of life", height: 370,
    controls: { u: { label: "Time, common logarithm of [[$t]]/[[$tred]]", min: -2, max: 1, step: 0.1, value: -0.5 } },
    choices: { c: { label: "Component", options: Object.entries(SHOWN).slice(0, 4), value: "held" } },
    draw({ u, c }, g) {
      const t = 10 ** u, D = x => damage[c](x) / damage[c](1), w = weight[c](t), a = g.axes({ x: { from: 0.01, to: 10, log: true, ticks: TIMES.slice(1, 5), label: "time, [[$t]]/[[$tred]]" }, y: { from: 0.01, to: 30, log: true, ticks: TIMES.slice(1, 5), label: "damage / damage at [[$tred]]" } });
      const through = (q, s) => a.line(spaced(0.01, 10, 300).map(x => [x, D(t) * (x / t) ** q]), s);
      through(0, { colour: "gold", dash: true, width: 1.5 }); through(1, { colour: "violet", dash: true, width: 1.5 }); a.line(spaced(0.01, 10, 120).map(x => [x, D(x)]), { colour: "blue" });
      a.line(spaced(max(0.01, t / 6), min(10, t * 6), 40).map(x => [x, D(t) * (x / t) ** w]), { colour: "red" }); a.point(t, D(t), { colour: "red", size: 7 });
    },
    legend: () => [["line", "blue", "damage of the reference material"], ["line", "red", "tangent. Its slope is the weight of life [[$lifeweight]]"], ["dash", "violet", "slope 1: constant damage rate since the start, the life governs"], ["dash", "gold", "slope 0: damage has ceased, the ductility governs"]],
    values: ({ u, c }) => { const w = weight[c](10 ** u); return [[num(w, 2), "weight of life [[$lifeweight]]"], [num(1 - w, 2), "weight of ductility 1 − [[$lifeweight]]"], [num(10 ** u, 2), "time over [[$tred]]"]]; },
    caption: ({ c }) => `Calculated for Type 304 steel at 593 °C (${SHOWN[c]}) with [[:weight]]. Both axes are logarithmic. A cast with a slightly higher creep rate is read slightly further to the right on the curve. How much its damage increases depends on the slope.`
  });

  Book.figure("casts-variance", {
    alt: "Standard deviation of the logarithm of the damage against the weight of life, for a power of time and for the casts in four components", height: 340,
    controls: { r: { label: "Correlation of ln [[$liferatio]] and ln [[$ductilityratio]]", min: -1, max: 1, step: 0.05, value: -0.55 } },
    draw({ r }, g) {
      const a = g.axes({ x: { from: 0, to: 1.05, ticks: ticks(0, 0.25, 0.5, 0.75, 1), label: "weight of life [[$lifeweight]]" }, y: { from: 0, to: 1.3, ticks: ticks(0, 0.2, 0.4, 0.6, 0.8, 1, 1.2), label: "standard deviation of ln(damage)" } });
      a.across(LIMIT, { colour: "violet" }); a.curve(w => powerScatter(w, r), { colour: "ink", from: 0, to: 1 });
      for (const k of Object.keys(NAMES)) [0.1, 1, 10].forEach(t => { const i = DATA.times.indexOf(t); a.point(DATA.curves[k].weight[i], DATA.curves[k].scatter[i], { colour: COLOUR[k], size: 6, title: `${NAMES[k]}, ${t} redistribution times` }); });
    },
    legend: () => [["line", "ink", "damage as a power of time, [[:power]]"], ["dash", "violet", "upper limit, [[:variance]]"], ...Object.keys(NAMES).map(k => ["dot", COLOUR[k], NAMES[k]])],
    values: ({ r }) => { const w = leastWeight(r); return [[num(w, 2).replace("-", "−"), `weight of life with the least scatter${w < 0 ? ", outside the range 0 to 1, which a damage that does not decrease cannot reach" : ""}`], [num(powerScatter(w, r), 2), "standard deviation at this weight"], [num(powerScatter(1, r), 2), "standard deviation of ln [[$liferatio]], from the tests"], [num(SD.ductility, 2), "standard deviation of ln [[$ductilityratio]], from the tests"]]; },
    caption: () => `Line: the standard deviations of ln [[$liferatio]] and ln [[$ductilityratio]] are those of 18 casts of Type 304 steel at 593 °C ([[@mcafee-1980]]), with the selected correlation. The measured correlation is ${num(MEASURED, 2).replace("-", "−")}. Points: damage of these casts in four components at 0.1, 1 and 10 times [[$tred]], with the measured pairs. The points belong to the measured correlation only.`
  });

  /** Redistribution time in hours of a component at a multiple of its load. */
  const hours = (c, level) => DATA.curves[c].hours * level ** (1 - N);
  Book.figure("casts-times", {
    alt: "Weight of life in a tube at two pressures against the time in hours and against the time divided by the redistribution time", height: HIGH,
    controls: { q: { label: "Load over that of the table", min: 0.7, max: 1.4, step: 0.05, value: 1.3 } }, choices: { c: { label: "Component", options: [["tube", "bore of a tube"], ["plate", "edge of a hole"]], value: "tube" } },
    draw({ q, c }, g) {
      const t = spaced(FIRST, LAST, 120), y = i => ({ from: 0, to: 1.05, ticks: ticks(0, 0.5, 1), label: `(${"ab"[i]}) weight of life [[$lifeweight]]` }), at = f => t.map(x => [x * f, weight[c](x)]);
      const a = g.axes({ x: { from: 1, to: 1e5, log: true, ticks: [[1, "1"], [100, "100"], [1e4, "10,000"]], label: "time, h" }, y: y(0), box: box(g, 0) });
      a.line(at(hours(c, 1)), { colour: "blue" }); a.line(at(hours(c, q)), { colour: "red" });
      const b = g.axes({ x: { from: 0.001, to: 10, log: true, ticks: TIMES.slice(0, 5), label: "time, [[$t]]/[[$tred]]" }, y: y(1), box: box(g, 1) });
      b.line(at(1), { colour: "blue" }); b.line(at(1), { colour: "red", dash: true });
    },
    legend: () => [["line", "blue", "load of the table below"], ["line", "red", "changed load"], ["dash", "red", "changed load in (b), on the same curve"]],
    values: ({ q, c }) => { const h = x => x >= 1e4 ? `${(Math.round(x / 1000) * 1000).toLocaleString("en-GB")} h` : x >= 1000 ? `${Math.round(x / 100) * 100} h` : `${num(x, 0)} h`; return [[h(hours(c, 1)), "redistribution time at the load of the table"], [h(hours(c, q)), "redistribution time at the changed load"]]; },
    caption: ({ c }) => `Calculated for Type 304 steel at 593 °C (${SHOWN[c]}). The redistribution time is proportional to the power 1 − [[$n]] of the load, with [[$n]] = 9.703. By Proposition 4 the weight of life is one curve if the time is divided by [[$tred]], and so is the scatter of given casts. Below 69 MPa the creep law is extrapolated.`
  });

  // ================================================================ one strength
  const POWERS = Book.decades, SIGMA = { from: 60, to: 300, log: true, ticks: [[60, "60"], [100, "100"], [200, "200"], [300, "300"]], label: "stress [[$sigma]], MPa" };
  Book.figure("casts-shift", {
    alt: "Creep rate and life against stress for the reference material and for a cast, whose lines are displaced along the stress axis", height: HIGH,
    controls: { S: { label: "Strength [[$caststrength]] of the cast", min: 0.75, max: 1.3, step: 0.01, value: 1.2 } },
    draw({ S }, g) {
      const pair = [["rate", "(a) creep rate, 1/h", [-9, 0], 1e-9, 1], ["life", "(b) life, h", [1, 7], 10, 1e7]], x0 = 130;
      pair.forEach(([k, label, [lo, hi], from, to], i) => {
        const a = g.axes({ x: SIGMA, y: { from, to, log: true, ticks: POWERS(lo, hi, k === "rate" ? 3 : 2), label }, box: box(g, i) }), f = LAW[k];
        a.curve(f, { colour: "blue" }); a.curve(x => f(x / S), { colour: "red" });
        a.point(x0, f(x0), { colour: "blue", size: 7 }); a.point(x0 * S, f(x0), { colour: "red", size: 7 });
        if (abs(a.X(x0 * S) - a.X(x0)) > 22) g.arrow(a.X(x0) + (S > 1 ? 8 : -8), a.Y(f(x0)), a.X(x0 * S) - (S > 1 ? 8 : -8), a.Y(f(x0)), { colour: "red" });
        a.line([[x0, f(x0)], [x0, f(x0 / S)]], { colour: "gold", width: 4 });
      });
    },
    legend: () => [["line", "blue", "reference material"], ["line", "red", "cast: the same lines at [[$caststrength]] times the stress"], ["thick", "gold", "difference at equal stress: the factors on creep rate and life"]],
    values: ({ S }) => [[num(S ** -N, 2), "creep rate of the cast over that of the reference material"], [num(S ** M, 2), "life ratio [[$liferatio]]"], [num(S ** (M - N), 2), "ductility ratio [[$ductilityratio]]"]],
    caption: () => "Calculated with the mean laws of Type 304 steel at 593 °C ([[@mcafee-1980]]) and [[:ratios]]. Both axes are logarithmic. One factor on the stress displaces both lines by the same distance. As the lines are steep, a small difference in strength is a large difference in creep rate and life at equal stress."
  });

  const THREE = { one: [[0.85, 1], [1, 1], [1.2, 1]], two: [[0.85, 2.2], [1, 1], [1.2, 0.5]] }, TINT = ["gold", "blue", "red"];
  Book.figure("casts-curve", {
    alt: "Life against stress and life against creep rate for three casts: with one strength for each cast the second graph has a single line", height: HIGH,
    choices: { k: { label: "Casts", options: [["one", "one strength each"], ["two", "a second property"]], value: "one" } },
    draw({ k }, g) {
      const y = i => ({ from: 10, to: 1e6, log: true, ticks: POWERS(1, 6, 1), label: `(${"ab"[i]}) life, h` }), a = g.axes({ x: SIGMA, y: y(0), box: box(g, 0) }), b = g.axes({ x: { from: 1e-7, to: 0.1, log: true, ticks: POWERS(-7, -1, 2), label: "creep rate, 1/h" }, y: y(1), box: box(g, 1) });
      THREE[k].forEach(([S, f], i) => {
        const v = x => LAW.rate(x / S), L = x => f * LAW.life(x / S), all = spaced(60, 300, 60), test = [110, 150, 200];
        a.line(all.map(x => [x, L(x)]), { colour: TINT[i] }); b.line(all.map(x => [v(x), L(x)]), { colour: TINT[i], dash: k === "one" && i ? "10 12" : false });
        test.forEach(x => { a.point(x, L(x), { colour: TINT[i], size: 6 }); b.point(v(x), L(x), { colour: TINT[i], size: 6 }); });
      });
    },
    legend: () => [["line", "gold", "weak cast, [[$caststrength]] = 0.85"], ["line", "blue", "reference material"], ["line", "red", "strong cast, [[$caststrength]] = 1.2"], ["dot", "ink", "tests at 110, 150 and 200 MPa"]],
    caption: ({ k }) => `Calculated with the mean laws of Type 304 steel at 593 °C. ${k === "one" ? "Each cast has one strength. In (a) the lines are displaced, and in (b) the points of all casts lie on the one line [[:mg]]." : "The life of each cast has an additional assumed factor, 2.2 for the weak and 0.5 for the strong one. The points in (b) no longer lie on one line, and no strength describes both creep rate and life."}`
  });

  Book.figure("casts-tests", {
    alt: "Life ratio or ductility ratio of 18 casts against their creep rate ratio, with the line for one strength", height: 360,
    choices: { q: { label: "Ratio", options: [["life", "life"], ["ductility", "ductility"]], value: "life" } },
    draw({ q }, g) {
      const life = q === "life", slope = life ? -M / N : 1 - M / N;
      const a = g.axes({ x: { from: 0.03, to: 10, log: true, ticks: [[0.1, "0.1"], [1, "1"], [10, "10"]], label: "creep rate ratio of the cast" }, y: { from: life ? 0.15 : 0.1, to: life ? 20 : 10, log: true, ticks: [[0.1, "0.1"], [1, "1"], [10, "10"]].slice(life ? 1 : 0), label: life ? "life ratio [[$liferatio]]" : "ductility ratio [[$ductilityratio]]" } });
      a.curve(v => v ** slope, { colour: "blue" });
      DATA.casts.forEach(([k, v]) => a.point(v, life ? k : k * v, { colour: "red", size: 6, title: `${num(v, 2)}, ${num(life ? k : k * v, 2)}` }));
    },
    legend: () => [["dot", "red", "cast, from all its tests"], ["line", "blue", "one strength for each cast"]],
    values: ({ q }) => { const rate = DATA.casts.map(c => log(c[1])), other = q === "life" ? lives : ductilities, s = deviation(other) / deviation(rate); return [[num(s, 3), `standard deviation of the ${q}, over that of the creep rate`], [num(q === "life" ? M / N : 1 - M / N, 3), "the same for one strength"], [num(deviation(other), 2), `standard deviation of the logarithm of the ${q} ratio`]]; },
    caption: ({ q }) => `Casts of Type 304 steel at 593 °C. Each point is one of 18 casts, described by a factor on the mean life and a factor on the mean creep rate from [[@mcafee-1980]]. One further cast is left out because one of its factors is misprinted in the source. The line is the creep rate ratio to the power ${q === "life" ? "−[[$ruptureexponent]]/[[$n]]" : "1 − [[$ruptureexponent]]/[[$n]]"}, with the exponents of the mean laws, [[$n]] = 9.703 and [[$ruptureexponent]] = 7.555. It is not fitted to the points.`
  });

  const slope = w => N * (1 - w) - M;                                                       // sensitivity of the damage to strength
  Book.figure("casts-sensitivity", {
    alt: "Sensitivity of the damage to the strength of the cast against the weight of life, with the positions of four components", height: 380,
    controls: { u: { label: "Time, common logarithm of [[$t]]/[[$tred]]", min: -2, max: 1, step: 0.1, value: 0 } },
    draw({ u }, g) {
      const t = 10 ** u, a = g.axes({ x: { from: 0, to: 1.05, ticks: ticks(0, 0.25, 0.5, 0.75, 1), label: "weight of life [[$lifeweight]]" }, y: { from: -9, to: 9, ticks: [[-7.5, "−7.5"], [-5, "−5"], [-2.5, "−2.5"], [0, "0"], [2.5, "2.5"], [5, "5"], [7.5, "7.5"]], label: "change of ln(damage) with ln [[$caststrength]]" } });
      a.area([[0, 0], [0, slope(0)], [1 - M / N, 0]], { colour: "gold" }); a.area([[1 - M / N, 0], [1, 0], [1, slope(1)]], { colour: "blue" });
      a.across(0, { colour: "soft", dash: false, width: 1.5 }); a.across(M, { colour: "violet" }); a.across(-M, { colour: "violet" }); a.line([[0, slope(0)], [1, slope(1)]], { colour: "ink" });
      const last = 1 - M / (N - 1); a.point(last, slope(last), { colour: "gold", size: 7, open: true });
      for (const k of Object.keys(NAMES)) { const w = weight[k](t); a.point(w, slope(w), { colour: COLOUR[k], size: 7, title: NAMES[k] }); }
    },
    legend: () => [["line", "ink", "sensitivity by [[:sensitivity]]"], ["area", "gold", "a slightly stronger cast has more damage"], ["area", "blue", "a slightly weaker cast has more damage"], ["dash", "violet", "limits for a mean damage rate that does not increase, [[:highest]]"], ...Object.keys(NAMES).map(k => ["dot", COLOUR[k], NAMES[k]]), ["open", "gold", "final value of the bar at constant length"]],
    values: ({ u }) => Object.keys(NAMES).map(k => [num(slope(weight[k](10 ** u)), 1).replace("-", "−"), `sensitivity, ${NAMES[k]}`]),
    caption: () => "Calculated for the exponents [[$n]] = 9.703 and [[$ruptureexponent]] = 7.555 of Type 304 steel at 593 °C. The points are the four components made of the reference material at the selected time. For a damage that is a power of time, the distance of the line from zero is the standard deviation of ln(damage) over that of ln [[$caststrength]], [[:single]]. The line crosses zero at [[$lifeweight]] = 0.22."
  });

  const WEAK = d => d ** (1 / M), STRONG = d => d ** (-1 / (N - M));
  Book.figure("casts-strength", {
    alt: "Damage of a cast against its strength, for four components, with the limits for weak and strong casts", height: 380,
    controls: { d: { label: "Damage of the reference material", min: 0.1, max: 0.95, step: 0.05, value: 0.4 } },
    choices: { c: { label: "Component", options: Object.entries(SHOWN).slice(0, 4), value: "held" }, t: { label: "Time", options: [["0.1", "0.1 [[$tred]]"], ["1", "1 [[$tred]]"], ["10", "10 [[$tred]]"]], value: "1" } },
    draw({ d, c, t }, g) {
      const D = damage[c], a = g.axes({ x: { from: 0.7, to: 1.5, ticks: ticks(0.8, 1, 1.2, 1.4), label: "strength [[$caststrength]] of the cast" }, y: { from: 0.05, to: 20, log: true, ticks: [[0.1, "0.1"], [1, "1"], [10, "10"]], label: "damage of the cast" } });
      const S = range(0, 160).map(i => 0.7 + 0.005 * i), inside = p => p.filter(q => q[1] >= 0.05 && q[1] <= 20);
      const low = s => max(0.05, d * min(s ** -M, s ** (N - M))), high = s => min(20, d * max(s ** -M, s ** (N - M)));
      a.area([...S.map(s => [s, high(s)]), ...S.slice().reverse().map(s => [s, low(s)])], { colour: "blue" });
      a.across(1, { colour: "red" });
      for (const x of [WEAK(d), STRONG(d)]) if (x > 0.7 && x < 1.5) a.up(x, { colour: "gold" });
      a.line(inside(S.map(s => [s, d * ofStrength(D, +t, s) / D(+t)]).filter(p => p[1] === p[1])), { colour: "ink" });
      a.point(1, d, { colour: "ink", size: 7 });
    },
    legend: () => [["line", "ink", "damage of the cast"], ["area", "blue", "range of Theorem 1 in [[damage-of-a-cast]]"], ["dash", "red", "failure"], ["dash", "gold", "limits of strength, [[:limits]]"]],
    values: ({ d, c, t }) => { const w = weight[c](+t); return [[num(w, 2), "weight of life at this time, reference material"], [num(N * (1 - w) - M, 1).replace("-", "−"), "sensitivity to strength at [[$caststrength]] = 1"], [num(WEAK(d), 2), "lower limit of strength"], [num(STRONG(d), 2), "upper limit of strength"]]; },
    caption: ({ c, t }) => `Calculated on this page from the damage curve of the reference material (${SHOWN[c]}, ${t} times the redistribution time), with the exponents [[$n]] = 9.703 and [[$ruptureexponent]] = 7.555 of Type 304 steel at 593 °C. The level of the damage is selected freely, as by a change of the load at a fixed ratio of the time to [[$tred]]. ${c === "tube" || c === "plate" ? "The curve ends where a cast would be read outside the times of the stored calculation." : ""}`
  });

  Book.figure("casts-held", {
    alt: "Stress of a bar held at constant length for the reference material and one cast, and the damage of the cast over that of the reference material", height: HIGH,
    controls: { S: { label: "Strength [[$caststrength]] of the cast", min: 0.8, max: 1.25, step: 0.01, value: 0.85 }, n: { label: "Stress exponent [[$n]] of the creep rate", min: 5, max: 12, step: 0.1, value: 9.7 }, q: { label: "Ratio [[$ruptureexponent]]/[[$n]] of the exponents", min: 0.5, max: 0.79, step: 0.01, value: 0.78 } },
    draw({ S, n, q }, g) {
      const h = held(n, q * n), T = spaced(1e-3, 1e3, 120), x = { from: 1e-3, to: 1e3, log: true, ticks: [TIMES[0], TIMES[2], TIMES[4], TIMES[6]], label: "time, [[$t]]/[[$tred]]" };
      const a = g.axes({ x, y: { from: 0, to: 1.1, ticks: ticks(0, 0.5, 1), label: "(a) stress / stress at the start" }, box: box(g, 0) });
      a.line(T.map(t => [t, h.stress(t)]), { colour: "blue" }); a.line(T.map(t => [t, h.stress(S ** -n * t)]), { colour: "red" });
      const r = T.map(t => ofStrength(h.damage, t, S, n, q * n) / h.damage(t)), test = S ** (-q * n), all = [test, 1, ...r];
      const from = min(...all) < 0.1 ? 0.01 : min(...all) < 0.5 ? 0.1 : 0.5, to = max(...all) > 10 ? 20 : max(...all) > 2 ? 10 : 2;
      const b = g.axes({ x, y: { from, to, log: true, ticks: [[0.01, "0.01"], [0.1, "0.1"], [0.5, "0.5"], [1, "1"], [2, "2"], [5, "5"], [10, "10"], [20, "20"]].filter(p => p[0] >= from && p[0] <= to), label: "(b) damage / reference damage" }, box: box(g, 1) });
      b.across(1, { colour: "soft", width: 1.5 }); b.across(test, { colour: "gold" }); b.line(T.map((t, i) => [t, r[i]]), { colour: "red" });
    },
    legend: () => [["line", "blue", "reference material"], ["line", "red", "cast held at constant length"], ["dash", "gold", "the same cast in the creep test at constant stress"]],
    values: ({ S, n, q }) => { const m = q * n, h = held(n, m); return [[num(S ** -m, 2), "damage ratio in the creep test"], [num(ofStrength(h.damage, 1000, S, n, m) / h.damage(1000), 2), "damage ratio of the held bar at 1000 [[$tred]]"], [num(1 - m / (n - 1), 2), "final weight of life"], [num(m / (n - 1), 2), `final sensitivity to strength, against −${num(m, 1)} in the creep test`]]; },
    caption: () => "Calculated on this page with [[:relaxed]] and [[:cast]]. Two bars are loaded to the same stress and then held at constant length. One consists of the reference material, the other of a cast of the selected strength. [[$tred]] is the redistribution time of the reference material at the stress at the start."
  });

  // ================================================================ untested casts
  /** Random numbers between 0 and 1 that are the same at every visit. */
  const random = seed => () => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  const bell = next => sqrt(-2 * log(1 - next())) * Math.cos(2 * Math.PI * next());
  const POPULATION = {
    normal: next => exp(0.45 * bell(next)),
    two: next => exp(0.2 * bell(next)) * (next() < 0.5 ? 0.6 : 1.8),
    rare: next => exp(0.2 * bell(next)) * (next() < 0.04 ? 8 : 1),
    steps: next => [0.5, 1, 2, 4][floor(4 * next())] };
  const GROUPS = 1000;
  /** For each group of m + 1 casts of a population: the scores, with the untested cast last, and whether it exceeds the j-th highest of the others. */
  function groups(m, j, kind) {
    const next = random(1009 * m + 7), draw = POPULATION[kind];
    return range(1, GROUPS).map(() => { const s = range(0, m).map(() => draw(next)), line = s.slice(0, m).sort((a, b) => b - a)[j - 1]; return { s, line, above: s[m] > line }; });
  }
  Book.figure("casts-ranks", {
    alt: "Scores of the tested casts and of the untested cast in one group, and the share of groups in which the untested cast exceeds the limit", height: HIGH,
    controls: { m: { label: "Number of tested casts", min: 3, max: 40, step: 1, value: 19 }, j: { label: "Limit: place of the tested score, from the highest", min: 1, max: 3, step: 1, value: 1 }, w: { label: "Group shown", min: 1, max: GROUPS, step: 1, value: 1 } },
    choices: { k: { label: "Population", options: [["normal", "lognormal"], ["two", "two groups of casts"], ["rare", "few casts far above"], ["steps", "four scores"]], value: "normal" } },
    draw({ m, j, w, k }, g) {
      const all = groups(m, j, k), { s, line, above } = all[w - 1], next = random(5);
      const a = g.axes({ x: { from: 0.2, to: 20, log: true, ticks: [[0.5, "0.5"], [1, "1"], [2, "2"], [5, "5"], [10, "10"]], label: "score of the cast" }, y: { from: 0, to: 2, ticks: [[1.5, "tested"], [0.5, "new"]], label: "(a) one group" }, box: box(g, 0) });
      a.up(line, { colour: "gold" });
      s.slice(0, m).forEach(v => a.point(v, 1.3 + 0.4 * next(), { colour: "blue", size: 6, open: true })); a.point(s[m], 0.5, { colour: above ? "red" : "blue", size: 8 });
      let count = 0; const share = all.map((e, i) => [i + 1, (count += e.above) / (i + 1)]), bound = j / (m + 1), top = bound > 0.35 ? 1 : bound > 0.12 ? 0.5 : 0.2;
      const b = g.axes({ x: { from: 1, to: GROUPS, log: true, ticks: [[1, "1"], [10, "10"], [100, "10²"], [1000, "10³"]], label: "number of groups drawn" }, y: { from: 0, to: top, ticks: even(top), label: "(b) share of exceedances" }, box: box(g, 1) });
      b.across(bound, { colour: "gold" }); b.line(share.map(p => [p[0], min(p[1], top)]), { colour: "ink" });
      if (share[w - 1][1] <= top) b.point(w, share[w - 1][1], { colour: "ink", size: 7 });
    },
    legend: () => [["open", "blue", "tested casts"], ["dot", "red", "untested cast above the limit"], ["dot", "blue", "untested cast at or below the limit"], ["dash", "gold", "limit, and highest probability of an exceedance by [[:rank]]"], ["line", "ink", "share of the groups up to this number"]],
    values: ({ m, j, k }) => [[`${num(100 * j / (m + 1), 1)} %`, "highest probability of an exceedance"], [`${num(100 * mean(groups(m, j, k), e => +e.above), 1)} %`, `share of the ${GROUPS} groups drawn`]],
    caption: ({ k }) => `Random numbers drawn on this page, from a population with ${{ normal: "a lognormal distribution", two: "two groups of casts", rare: "4 % of the casts far above the others", steps: "only four different scores. Equal scores are frequent, and an exceedance is less frequent than the limit" }[k]}. In each group the first casts are tested and give the limit, and the last one is new. The share fluctuates from sample to sample. The bound concerns the probability.`
  });

  const needed = (test, limit) => range(1, 2000).find(m => test(m) <= limit * (1 + 1e-12));
  Book.figure("casts-number", {
    alt: "Probability of an exceedance against the number of tested casts, for one further cast, for several, and for a share of the population", height: 380,
    controls: { p: { label: "Number of untested casts", min: 1, max: 20, step: 1, value: 5 }, e: { label: "Share of the population (%)", min: 1, max: 20, step: 1, value: 5 } },
    draw({ p, e }, g) {
      const a = g.axes({ x: { from: 1, to: 1000, log: true, ticks: [[1, "1"], [10, "10"], [100, "10²"], [1000, "10³"]], label: "number of tested casts" }, y: { from: 0.001, to: 1, log: true, ticks: [[0.001, "0.001"], [0.01, "0.01"], [0.1, "0.1"], [1, "1"]], label: "highest probability" } });
      const m = spaced(1, 1000, 200);
      a.across(0.05, { colour: "soft", width: 1.5 }); a.line(m.map(x => [x, 1 / (x + 1)]), { colour: "blue" }); a.line(m.map(x => [x, p / (x + p)]), { colour: "gold" });
      a.line(m.map(x => [x, (1 - e / 100) ** x]).filter(q => q[1] >= 0.001), { colour: "red" });
    },
    legend: ({ p, e }) => [["line", "blue", "one untested cast above all tested ones"], ["line", "gold", `at least one of ${p} untested casts above all tested ones`], ["line", "red", `more than ${e} % of the population above all tested casts`], ["dash", "soft", "5 %"]],
    values: ({ p, e }) => [["19", "tested casts for 5 %, one untested cast"], [`${needed(m => p / (m + p), 0.05)}`, `tested casts for 5 %, ${p} untested casts`], [`${needed(m => (1 - e / 100) ** m, 0.05)}`, `tested casts for 95 % confidence that at most ${e} % of the population lie above`]],
    caption: () => "Calculated with [[:rank]], [[:several]] and [[:share]], for the highest of the tested scores. The curves are drawn through the values at whole numbers of casts."
  });

  /** Probability that the next cast has the single highest of m + 1 scores, which are drawn independently from `count` equally likely scores. */
  const alone = (count, m) => mean(range(0, count - 1), i => (i / count) ** m);
  Book.figure("casts-staircase", {
    alt: "Probability that all tested scores are lower than the score of the next cast, as steps below a power curve", height: 380,
    controls: { m: { label: "Number of tested casts", min: 1, max: 30, step: 1, value: 4 }, c: { label: "Number *N* of scores in the population", min: 2, max: 60, step: 1, value: 12 } },
    draw({ m, c }, g) {
      const a = g.axes({ x: { from: 0, to: 1, ticks: ticks(0, 0.5, 1), label: "share of the population with a lower score" }, y: { from: 0, to: 1, ticks: ticks(0, 0.5, 1), label: "probability that all tested scores are lower" } });
      for (const i of range(0, c - 1)) { const h = (i / c) ** m; if (h > 1e-4) a.area([[i / c, 0], [i / c, h], [(i + 1) / c, h], [(i + 1) / c, 0]], { colour: "blue" }); }
      a.line(range(0, c - 1).flatMap(i => [[i / c, (i / c) ** m], [(i + 1) / c, (i / c) ** m]]), { colour: "blue" }); a.curve(x => x ** m, { colour: "ink" });
    },
    legend: ({ m }) => [["area", "blue", "one step for each score that the next cast can have. The area of all steps is the probability that the next cast lies above all tested ones"], ["line", "ink", `power ${m} of the share. The area below it is ${num(1 / (m + 1), 3)}`]],
    values: ({ m, c }) => [[`${num(100 * alone(c, m), 1)} %`, "area of the steps. In these cases the next cast also exceeds the limit"], [`${num(100 / (m + 1), 1)} %`, "area below the curve, 1/(*m* + 1)"], [`${num(100 * max(0, 1 / (m + 1) - 1 / c), 1)} %`, "lower limit from the proof, at least 0"]],
    caption: () => "Calculated on this page from the sum in the proof of Proposition 3, for the population that the proof constructs. All scores are equally likely, and each is higher than any limit that the rule sets for lower scores. The more scores the population has, the closer the steps are to the curve. The area of the steps is lower than that below the curve by at most 1/*N*."
  });

  const LIMITS = { f: { label: "Highest scatter factor of the tested casts", min: 1, max: 3, step: 0.05, value: 1.8 } };
  const ROWS = ["bar", "tube", "plate", "held"];
  const ratio = (c, k, y) => ofCast(damage[c], 1, k, y) / damage[c](1);
  Book.figure("casts-components", {
    alt: "Damage of four components of one untested cast over that of the reference material, with the scatter factor of the cast and the limit from the tests", height: 300,
    controls: { ...LIMITS, k: { ...TWO.k, label: "Life ratio [[$liferatio]] of the untested cast" }, y: { ...TWO.y, label: "Ductility ratio [[$ductilityratio]] of the untested cast" } },
    draw({ f, k, y }, g) {
      const a = g.axes({ x: { from: 0.03, to: 4, log: true, ticks: [[0.1, "0.1"], [0.25, "0.25"], [0.5, "0.5"], [1, "1"], [2, "2"], [4, "4"]], label: "damage / damage of the reference material" }, y: { from: 0, to: 4, ticks: [], label: "component" }, box: [24, 34, g.width - 14, g.height - 46] });
      const own = max(1 / k, 1 / y), low = min(1 / k, 1 / y);
      a.area([[low, 0], [low, 4], [own, 4], [own, 0]], { colour: "blue" }); a.up(own, { colour: "ink", width: 2 }); a.up(f, { colour: "gold", width: 2.5 });
      ROWS.forEach((c, i) => { const q = ratio(c, k, y), Y = 3.5 - i; a.line([[0.03, Y], [4, Y]], { colour: "soft", width: 0.6 }); a.label(0.0305, Y, SHOWN[c], { dy: -6 }); a.point(q, Y, { colour: q > f ? "red" : "blue", size: 8 }); });
    },
    legend: () => [["dot", "blue", "component of the untested cast, at or below the limit"], ["dot", "red", "component above the limit"], ["dash", "gold", "limit: highest factor of the tested casts"], ["dash", "ink", "factor [[$scatterfactor]] of the untested cast"], ["area", "blue", "range between 1/[[$liferatio]] and 1/[[$ductilityratio]]"]],
    values: ({ f, k, y }) => [[num(max(1 / k, 1 / y), 2), "factor [[$scatterfactor]] of the untested cast"], [String(ROWS.filter(c => ratio(c, k, y) > f).length), "of four components above the limit"]],
    caption: () => "Calculated on this page for the four components of [[^damage-of-a-cast]] after one redistribution time. No component has a higher ratio than the factor of its cast. A component can lie above the limit only if this factor does, and the tests limit the probability of this one event. The factors are selected freely."
  });

  // laws of assumed casts: creep rate at the middle stress over that of the reference law, and stress exponent
  const FORM = 7, RANGE = [0.6, 1.5], LAWS = [[1.5, 6.4], [0.8, 8.1], [1.1, 7.6], [0.7, 6.5], [1.3, 7.2]];
  const score = ([a, n]) => max(...RANGE.map(x => exp(abs(log(a) + (n - FORM) * log(x)))));
  const WIDTH = max(...LAWS.map(score));
  Book.figure("casts-band", {
    alt: "Creep rate over that of the reference law against stress for tested casts and a new cast, with the narrowest band around all tested laws", height: 380,
    controls: { a: { label: "Creep rate of the new cast at the middle stress", min: 0.5, max: 2, step: 0.05, value: 1.2 }, n: { label: "Stress exponent of the new cast", min: 4, max: 10, step: 0.1, value: 9.3 } },
    draw({ a: q, n }, g) {
      const a = g.axes({ x: { from: RANGE[0], to: RANGE[1], log: true, ticks: [[0.6, "0.6"], [0.8, "0.8"], [1, "1"], [1.2, "1.2"], [1.5, "1.5"]], label: "stress / middle stress" }, y: { from: 0.1, to: 10, log: true, ticks: [[0.1, "0.1"], [0.2, "0.2"], [0.5, "0.5"], [1, "1"], [2, "2"], [5, "5"], [10, "10"]], label: "creep rate / reference law" } });
      const own = score([q, n]), strip = (z, o) => a.area([[RANGE[0], 1 / z], [RANGE[0], z], [RANGE[1], z], [RANGE[1], 1 / z]], o), law = ([b, e]) => RANGE.map(x => [x, b * x ** (e - FORM)]);
      strip(WIDTH, { colour: "gold" }); a.across(1, { colour: "soft" }); for (const z of [own, 1 / own]) a.across(z, { colour: "ink" });
      for (const l of LAWS) a.line(law(l), { colour: "blue", width: 1.5 }); a.line(law([q, n]), { colour: own > WIDTH ? "red" : "ink", width: 3 });
    },
    legend: () => [["line", "blue", "tested casts"], ["area", "gold", "band with the highest score of the tested casts"], ["thick", "red", "new cast that leaves this band. In black if it stays in the band"], ["dash", "ink", "limits of the narrowest band that contains the new cast"]],
    values: ({ a: q, n }) => [[num(WIDTH, 2), "highest score of the tested casts"], [num(score([q, n]), 2), "score of the new cast"]],
    caption: () => "Calculated on this page for assumed power laws with different exponents. The reference law has the exponent 7. Here the band of width *z* contains all creep rates between 1/*z* and *z* times the reference law, and the score of a cast is the width of the narrowest band that contains its law in the stress range shown. The bands are chosen before the tests. The damage rate, for which a band has limits as well, is not shown."
  });

  // ================================================================ unknown dependence
  const PHI = z => { // share of a standard normal quantity below z
    const x = abs(z) / Math.SQRT2, t = 1 / (1 + 0.5 * x);
    const e = t * exp(-x * x - 1.26551223 + t * (1.00002368 + t * (0.37409196 + t * (0.09678418 + t * (-0.18628806 + t * (0.27886807 + t * (-1.13520398 + t * (1.48851587 + t * (-0.82215223 + t * 0.17087277)))))))));
    return z > 0 ? 1 - e / 2 : e / 2;
  };
  const inverse = u => { let a = -9, b = 9; for (let i = 0; i < 50; i++) { const c = (a + b) / 2; if (PHI(c) < u) a = c; else b = c; } return (a + b) / 2; };
  /** Creep strain with the median `c` and ductility with the median 1, both lognormal. The strain level is given by its logarithm. */
  const above = (x, c, A) => PHI((log(c) - x) / A), below = (x, B) => PHI(x / B), risk = (x, { c, A, B }) => above(x, c, A) + below(x, B);
  function worst(v) {
    const reach = 5 * max(v.A, v.B), x = range(0, 400).map(i => min(0, log(v.c)) - reach + i * (abs(log(v.c)) + 2 * reach) / 400);
    let i = 0; x.forEach((t, j) => { if (risk(t, v) < risk(x[i], v)) i = j; });
    let [a, b] = [x[max(0, i - 1)], x[min(400, i + 1)]];
    for (let k = 0; k < 60; k++) { const l = (2 * a + b) / 3, r = (a + 2 * b) / 3; if (risk(l, v) < risk(r, v)) b = r; else a = l; }
    return { level: (a + b) / 2, p: min(1, risk((a + b) / 2, v)) };
  }
  const linked = ({ c, A, B }, r) => PHI(log(c) / sqrt(A * A + B * B - 2 * r * A * B));
  /** Place of the ductility of the cast whose creep strain has the place u, for three dependences. */
  const PAIR = { equal: u => u, worst: (u, p) => u < 1 - p ? u + p : u + p - 1, turned: (u, p) => u < 1 - p ? 1 - u : u + p - 1 };
  const edge = (u, { c, A, B }) => PHI((log(c) + A * inverse(u)) / B);                        // the cast fails if the place of its ductility is at most this
  const rank = f => 12 * mean(range(0, 3999), i => { const u = (i + 0.5) / 4000; return u * f(u); }) - 3;
  const STRAINS = { c: { label: "Median creep strain over median ductility", min: 0.2, max: 1.5, step: 0.05, value: 0.35 }, A: { label: "Standard deviation of ln(creep strain)", min: 0.3, max: 1.2, step: 0.05, value: 0.6 }, B: { label: "Standard deviation of ln(ductility)", min: 0.3, max: 1.2, step: 0.05, value: 0.4 } };
  const sharePairs = (v, d) => { const p = worst(v).p; return d === "apart" ? linked(v, 0) : d === "equal" ? (abs(v.A - v.B) < 1e-9 ? +(v.c >= 1) : PHI(log(v.c) / abs(v.A - v.B))) : p; };
  const smart = v => v <= 0 ? "0" : v < 5e-5 ? "< 0.01 %" : `${num(100 * v, v < 0.0995 ? 2 : 1)} %`;
  const SPREAD = { A: 0.5, B: 0.35 };
  const hump = (x, m, s) => exp(-((x - m) ** 2) / (2 * s * s)) / s;
  Book.figure("casts-tails", {
    alt: "Distributions of creep strain and ductility on one axis, with the two shares on the wrong side of a strain level", height: 400,
    controls: { c: { ...STRAINS.c, max: 1, value: 0.3 }, x: { label: "Strain level *ξ* over the median ductility", min: 0.1, max: 2, step: 0.01, value: 0.6 } },
    draw({ c, x }, g) {
      const v = { c, ...SPREAD }, from = 0.02, to = 5, q = spaced(from, to, 240), top = 1.18 * hump(0, 0, SPREAD.B);
      const a = g.axes({ x: { from, to, log: true, ticks: [[0.02, "0.02"], [0.05, "0.05"], [0.1, "0.1"], [0.2, "0.2"], [0.5, "0.5"], [1, "1"], [2, "2"], [5, "5"]], label: "strain / median ductility" }, y: { from: 0, to: top, ticks: [], label: "frequency" } });
      const strain = t => hump(log(t), log(c), v.A), limit = t => hump(log(t), 0, v.B), part = (f, t) => [[t[0], 0], ...t.map(u => [u, f(u)]), [t.at(-1), 0]];
      a.area(part(strain, spaced(x, to, 120)), { colour: "gold" }); a.area(part(limit, spaced(from, x, 120)), { colour: "violet" });
      a.line(q.map(t => [t, strain(t)]), { colour: "gold" }); a.line(q.map(t => [t, limit(t)]), { colour: "violet" }); a.up(x, { colour: "ink", width: 2 });
    },
    legend: () => [["line", "gold", "creep strain of the casts at the time [[$finaltime]]"], ["line", "violet", "ductility of the casts"], ["area", "gold", "creep strain above the level"], ["area", "violet", "ductility at or below the level"], ["dash", "ink", "strain level *ξ*"]],
    values: ({ c, x }) => { const v = { c, ...SPREAD }, l = log(x); return [[smart(above(l, c, v.A)), "creep strain above the level"], [smart(below(l, v.B)), "ductility at or below the level"], [smart(min(1, risk(l, v))), "sum, at most 100 %: a bound on the probability of failure"], [smart(worst(v).p), "lowest sum of all levels, [[$worstprobability]]"]]; },
    caption: () => `Calculated on this page for lognormal distributions with the assumed standard deviations ${SPREAD.A} and ${SPREAD.B} of the logarithms. A cast with a creep strain at or below the level and a ductility above it does not fail. Every cast that fails therefore belongs to at least one of the two shaded shares, whatever the dependence. Each level gives a bound, and the lowest one is [[:worst]].`
  });

  Book.figure("casts-pairing", {
    alt: "Pairs of creep strain and ductility by their places in the order of the casts, and the two probabilities whose sum bounds the failure probability", height: HIGH, controls: STRAINS,
    choices: { d: { label: "Dependence", options: [["worst", "least favourable"], ["turned", "least favourable, lower correlation"], ["apart", "independent"], ["equal", "equal order"]], value: "worst" } },
    draw(v, g) {
      const { level, p } = worst(v), a = g.axes({ x: { from: 0, to: 1, ticks: ticks(0, 0.5, 1), label: "place in the order of creep strain" }, y: { from: 0, to: 1, ticks: ticks(0, 0.5, 1), label: "(a) place in the order of ductility" }, box: box(g, 0) });
      const u = range(1, 199).map(i => i / 200), rim = u.map(x => [x, edge(x, v)]);
      a.area([[0, 0], ...rim, [1, 1], [1, 0]], { colour: "red" });
      if (v.d === "apart") { const next = random(3); for (let i = 0; i < 250; i++) { const [x, y] = [next(), next()]; a.point(x, y, { colour: y <= edge(x, v) ? "red" : "blue", size: 3.5 }); } }
      else if (v.d === "equal") a.line([[0, 0], [1, 1]], { colour: "blue" });
      else { if (p < 1) a.line(v.d === "worst" ? [[0, p], [1 - p, 1]] : [[0, 1], [1 - p, p]], { colour: "blue" }); a.line([[1 - p, 0], [1, p]], { colour: "red", width: 3.5 }); }
      const reach = 2.8 * max(v.A, v.B), from = min(0, log(v.c)) - reach, to = max(0, log(v.c)) + reach, x = range(0, 160).map(i => from + i * (to - from) / 160);
      const b = g.axes({ x: { from: exp(from), to: exp(to), log: true, ticks: [[0.001, "0.001"], [0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"], [100, "100"]].filter(q => log(q[0]) >= from && log(q[0]) <= to), label: "strain level / median ductility" }, y: { from: 0, to: 1.5, ticks: ticks(0, 0.5, 1, 1.5), label: "(b) probability" }, box: box(g, 1) });
      b.line(x.map(q => [exp(q), above(q, v.c, v.A)]), { colour: "gold" }); b.line(x.map(q => [exp(q), below(q, v.B)]), { colour: "violet" }); b.line(x.map(q => [exp(q), risk(q, v)]).filter(q => q[1] <= 1.5), { colour: "ink" });
      b.across(p, { colour: "red" }); if (level > from && level < to) b.point(exp(level), risk(level, v), { colour: "red", size: 7 });
    },
    legend: ({ d }) => [["area", "red", "region of failure: creep strain reaches the ductility"], [d === "apart" ? "dot" : "line", "blue", "casts that do not fail"], [d === "apart" ? "dot" : "line", "red", "casts that fail"], ["line", "gold", "creep strain above the level"], ["line", "violet", "ductility at or below the level"], ["line", "ink", "sum of the two"], ["dash", "red", "lowest sum, at most 1: [[$worstprobability]]"]],
    values: v => { const p = worst(v).p; return [[smart(p), "[[$worstprobability]], highest probability of failure"], [smart(sharePairs(v, v.d)), "probability of failure with the selected dependence"], ...(v.d === "apart" ? [["0", "rank correlation"]] : [[num(v.d === "equal" ? 1 : rank(u => PAIR[v.d](u, p)), 2).replace("-", "−"), "rank correlation"]])]; },
    caption: () => "Calculated on this page for a lognormal creep strain and a lognormal ductility. (a) Each cast is a point. Its coordinates are the shares of the casts with a lower creep strain and with a lower ductility. In the least favourable dependence the casts with the highest creep strains have the lowest ductilities. (b) The two terms of [[:worst]] and their sum against the strain level."
  });

  Book.figure("casts-union", {
    alt: "Places of the untested cast in two groups of casts, with one column and one row in which a score lies above all tested ones", height: w => min(460, max(340, 0.62 * w)),
    controls: { m: { label: "Casts tested for the creep rate", min: 1, max: 40, step: 1, value: 9 }, d: { label: "Casts tested for the ductility", min: 1, max: 40, step: 1, value: 14 } },
    draw({ m, d }, g) {
      const a = g.axes({ x: { from: 0, to: 1, ticks: [[0, "low"], [1, "high"]], label: "place by the score in creep rate" }, y: { from: 0, to: 1, ticks: [[0, "low"], [1, "high"]], label: "place by the score in ductility" } , box: [54, 34, g.width - 20, g.height - 50] });
      const p = 1 / (m + 1), q = 1 / (d + 1);
      a.area([[1 - p, 0], [1 - p, 1], [1, 1], [1, 0]], { colour: "red" }); a.area([[0, 1 - q], [0, 1], [1, 1], [1, 1 - q]], { colour: "gold" });
      for (const i of range(0, m + 1)) a.line([[i * p, 0], [i * p, 1]], { colour: "soft", width: 0.6 }); for (const i of range(0, d + 1)) a.line([[0, i * q], [1, i * q]], { colour: "soft", width: 0.6 });
    },
    legend: ({ m, d }) => [["area", "red", `score in creep rate above all ${m} tested ones: one column of ${m + 1}`], ["area", "gold", `score in ductility above all ${d} tested ones: one row of ${d + 1}`]],
    values: ({ m, d }) => [[`${num(100 / (m + 1), 1)} %`, "highest probability of the column"], [`${num(100 / (d + 1), 1)} %`, "highest probability of the row"], [`${num(100 * min(1, 1 / (m + 1) + 1 / (d + 1)), 1)} %`, "limit of [[:sum]] for the highest scores"]],
    caption: () => "Diagram of the proof. The untested cast has one place among the casts of the first group and one among those of the second. Each column and each row is equally likely if all scores are different. How the probability is distributed within a column or a row depends on the unknown dependence, and so does the part that belongs to both. The sum counts this part twice and holds for every dependence."
  });

  Book.figure("casts-correlation", {
    alt: "Probability of failure of a lognormal model against the correlation, and the interval of rank correlations that are compatible with the highest probability", height: HIGH, controls: STRAINS,
    draw(v, g) {
      const { p } = worst(v), low = linked(v, 0.98), from = p < 1e-3 || low < 1e-3 ? 1e-5 : 1e-3;
      const marks = Book.decades(-5, 0).filter(q => q[0] >= from * 0.99);
      const a = g.axes({ x: { from: -1, to: 1, ticks: [[-1, "−1"], [0, "0"], [1, "1"]], label: "correlation of the logarithms" }, y: { from, to: 1, log: true, ticks: marks, label: "(a) probability of failure" }, box: box(g, 0) });
      a.line(range(-98, 98).map(i => [i / 100, linked(v, i / 100)]).filter(q => q[1] >= from), { colour: "blue" }); if (p >= from) a.across(p, { colour: "red" });
      if (linked(v, 0) >= from) a.point(0, linked(v, 0), { colour: "gold", size: 7 });
      const P = spaced(1e-3, 1, 120), b = g.axes({ x: { from: 1e-3, to: 1, log: true, ticks: [[1e-3, "0.001"], [0.01, "0.01"], [0.1, "0.1"], [1, "1"]], label: "[[$worstprobability]]" }, y: { from: -1, to: 1, ticks: [[-1, "−1"], [-0.5, "−0.5"], [0, "0"], [0.5, "0.5"], [1, "1"]], label: "(b) rank correlation" }, box: box(g, 1) });
      const hi = q => 1 - 6 * q * (1 - q), lo = q => 2 * q ** 3 - 1;
      b.area([...P.map(q => [q, hi(q)]), ...P.slice().reverse().map(q => [q, lo(q)])], { colour: "red" });
      b.across(0.75, { colour: "ink" }); b.across(0.55, { colour: "gold" });
      if (p >= 1e-3) b.line([[p, lo(p)], [p, hi(p)]], { colour: "red", width: 3.5 });
    },
    legend: () => [["line", "blue", "lognormal model, [[:lognormal]]"], ["dot", "gold", "independent creep strain and ductility"], ["dash", "red", "[[$worstprobability]], for any dependence"], ["area", "red", "rank correlations compatible with [[$worstprobability]], [[:interval]]"], ["dash", "ink", "18 casts of Type 304 steel, 0.75"], ["dash", "gold", "mean of 25 sets, Type 316H steel, 0.55"]],
    values: v => { const { p } = worst(v); return [[smart(p), "[[$worstprobability]]"], [smart(linked(v, 0)), "independent"], [smart(linked(v, 0.8)), "lognormal, correlation 0.8"], [`${num(2 * p ** 3 - 1, 2)} to ${num(1 - 6 * p * (1 - p), 2)}`.replaceAll("-", "−"), "rank correlations compatible with [[$worstprobability]]"]]; },
    caption: () => "Calculated on this page. (a) Creep strain and ductility are jointly lognormal with the selected medians and standard deviations. (b) For every rank correlation in the shaded interval some dependence has the probability of failure [[$worstprobability]]. Outside the interval the proposition makes no statement. The correlation for Type 316H steel was reported in [[@zentuti-2018]] for the average creep rate and the ductility."
  });

  if (typeof module !== "undefined") module.exports = { DATA, SD, MEASURED, LIMIT, N, M, damage, weight, ofCast, ofStrength, held, stored, deviation, powerScatter, leastWeight, WEAK, STRONG, groups, GROUPS, needed, PHI, inverse, worst, linked, PAIR, edge, rank, risk, spaced, placed, alone, ratio, ROWS, score, LAWS, RANGE, FORM, WIDTH, SPREAD, above, below, sharePairs, TWO, stress, hours, LAW, THREE, SHOWN };
}
