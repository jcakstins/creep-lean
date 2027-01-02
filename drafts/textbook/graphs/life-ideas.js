// Pictures of the ideas behind the guaranteed life of a body with cracks: chapter on crack life and the page open-life.
// Data: data/life-ideas-extract.py
{
  const num = Book.num, Q = 0.85; // Q: exponent of the growth law where a graph has no control for it
  const grid = (from, to, parts) => Book.range(0, parts).map((i) => from + ((to - from) * i) / parts);
  const total = (values) => values.reduce((sum, v) => sum + v, 0);
  const small = (g) => g.width < 640;
  const ink = (name) => `var(--${name})`;

  /** Two places for graphs or sketches: side by side on a screen, one below the other on a phone. `first` is the height of the first there. */
  const two = (g, { top = 40, bottom = 330, first = 290, second = 640, left = 54, gap = 48, share = 0.5 } = {}) =>
    small(g)
      ? [[left, top, g.width - 14, first], [54, first + 100, g.width - 14, second]]
      : [[left, top, g.width * share - 20, bottom], [g.width * share + gap, top, g.width - 14, bottom]];

  const path = (g, d, { colour = "ink", width = 1.5, dash = "", fill = "none", fade = 1 } = {}) =>
    g.raw(`<path d="${d}" fill="${fill === "none" ? fill : ink(fill)}" fill-opacity="${fade}" stroke="${colour === "none" ? colour : ink(colour)}" stroke-width="${width}"${dash ? ` stroke-dasharray="${dash}"` : ""}/>`);
  const points = (list) => list.map(([x, y]) => `${x.toFixed(1)} ${y.toFixed(1)}`).join("L");
  const shape = (g, list, style) => path(g, `M${points(list)}Z`, style);
  const line = (g, x1, y1, x2, y2, style) => path(g, `M${points([[x1, y1], [x2, y2]])}`, style);
  const rect = (g, x, y, w, h, style) => shape(g, [[x, y], [x + w, y], [x + w, y + h], [x, y + h]], style);

  /** Dimension line with its letter: along x at the height y, or along y at the place x. */
  function measure(g, [x1, y1], [x2, y2], text, side = 1) {
    const flat = y1 === y2;
    line(g, x1, y1, x2, y2, { colour: "soft" });
    for (const [x, y] of [[x1, y1], [x2, y2]]) flat ? line(g, x, y - 6, x, y + 6, { colour: "soft" }) : line(g, x - 6, y, x + 6, y, { colour: "soft" });
    flat ? g.text((x1 + x2) / 2, y1 + (side > 0 ? 20 : -9), text, { at: "middle" }) : g.text(x1 + 10 * side, (y1 + y2) / 2 + 5, text, { at: side > 0 ? "start" : "end" });
  }

  // ---------- two cracks in a plate ----------
  const DATA = Book.data("life-ideas"), INTACT = 1 / 4; // creep power of the plate without cracks: stress 1, rate 1 and volume 1, n = 3
  const pairs = (tips) => tips.filter((_, i) => i % 2 === 0).map((from, i) => [from, tips[2 * i + 1]]);
  /** All computed arrangements by grown area: their creep powers in rising order, and the cracks with the lowest and with the highest one. */
  const WAYS = DATA.arrangements.map(({ area, states }) => {
    const cracks = ([, ...tips]) => pairs(tips.map((v) => v / 100));
    return { area, powers: states.map(([power]) => power), lowest: cracks(states[0]), highest: cracks(states.at(-1)) };
  });
  const START = WAYS[0].lowest, wayAt = (area) => WAYS.find((v) => Math.abs(v.area - area) < 1e-6);
  /** The plate with its cracks. The part that was not cracked at the start is red. */
  function plate(g, x, y, size, cracks) {
    rect(g, x, y, size, size, { fill: "wash" });
    for (const f of [0.2, 0.5, 0.8]) g.arrow(x + f * size, y - 3, x + f * size, y - 22, { width: 1.5, head: 6 }).arrow(x + f * size, y + size + 3, x + f * size, y + size + 22, { width: 1.5, head: 6 });
    for (const [a, b] of cracks) line(g, x + a * size, y + size / 2, x + b * size, y + size / 2, { colour: "red", width: 6 });
    for (const [a, b] of START) line(g, x + a * size, y + size / 2, x + b * size, y + size / 2, { width: 6 });
  }
  /** State of the computed growth with the largest grown area up to `area`, and the parts of the rise. */
  function stateAt(area) {
    const d = DATA.growth, i = Math.max(0, d.area.findLastIndex((v) => v <= area + 1e-9)), start = d.power[0], ups = d.power[i] - start;
    return { i, area: d.area[i], cracks: pairs(d.tips[i]), power: d.power[i] / start, released: d.released[i] / start, jumps: d.jumps[i] / start, parts: [d.released[i], d.jumps[i], ups - d.released[i] - d.jumps[i]].map((v) => (ups > 0 ? v / ups : 0)) };
  }
  Book.figure("power-balance", {
    alt: "Plate with two cracks at the start and after growth, and the creep power against the grown area with the part that the crack tips release",
    height: (w) => (w < 640 ? 620 : 390),
    controls: { area: { label: "Grown area [[$grownarea]]/[[$platewidth]]", min: 0, max: 0.37, step: 0.01, value: 0.25 } },
    draw({ area }, g) {
      const narrow = small(g), d = DATA.growth, now = stateAt(area), size = narrow ? (g.width - 46) / 2 : 160, top = 72, xs = narrow ? [8, size + 38] : [8, 208];
      [[xs[0], START, "start"], [xs[1], now.cracks, "after growth"]].forEach(([x, cracks, name], i) => {
        plate(g, x, top, size, cracks);
        g.text(x, top - 44, name, { bold: true }).text(x + size / 2, top + size + 46, `creep power ${i ? `${num(now.power)} [[$creeppower]](0)` : "[[$creeppower]](0)"}`, { at: "middle" });
      });
      const a = g.axes({
        x: { from: 0, to: 0.38, ticks: Book.ticks(0, 0.1, 0.2, 0.3), label: "grown area [[$grownarea]]/[[$platewidth]]" },
        y: { from: 0, to: 6, ticks: Book.ticks(0, 1, 2, 3, 4, 5, 6), label: "creep power [[$creeppower]]([[$t]])/[[$creeppower]](0)" },
        box: narrow ? [54, 350, g.width - 14, 570] : [436, 40, g.width - 14, 332],
      });
      const start = d.power[0], sum = (...lists) => d.area.map((x, i) => [x, 1 + total(lists.map((l) => l[i])) / start]), level = d.area.map((x) => [x, 1]), between = (low, high) => [...low, ...high.toReversed()];
      a.area(between(level, sum(d.released)), { colour: "gold", fade: 0.35 }).area(between(sum(d.released), sum(d.released, d.jumps)), { colour: "violet", fade: 0.5 });
      a.across(1, { colour: "ink" }).line(d.area.map((x, i) => [x, d.power[i] / start]), { colour: "blue", width: 3 });
      a.line([[now.area, 0], [now.area, now.power]], { colour: "soft", width: 1.5 }).point(now.area, now.power, { colour: "blue" });
    },
    legend: () => [
      ["line", "ink", "cracks at the start"],
      ["line", "red", "cracked since the start: grown area [[$grownarea]] and the ligament that broke at once"],
      ["line", "blue", "creep power of the plate"],
      ["area", "gold", "released by the tips: right side of [[:e4]]"],
      ["area", "violet", "rise at the moment when the two cracks join"],
      ["dash", "ink", "creep power at the start"],
    ],
    values: ({ area }) => stateAt(area).parts.map((v, i) => [num(100 * v, 0) + "\u00a0%", ["of the rise [[$powerrise]] is released by the tips", "of the rise comes from the join", "of the rise is an error of the calculation"][i]]),
    caption: () =>
      "Calculation (data/life-ideas-extract.py with crack_life.py): plate of the width and length [[$platewidth]] and the thickness 1 in plane stress and steady Norton creep, [[$n]] = 3, [[$growthexponent]] = 0.85, 200 elements across the width. All tips move by the growth law. [[$Cstar]] of each tip is a domain integral. The creep power of whole elements comes from the rate of displacement. For the part of an element that a tip has already crossed it is [[$Cstar]] times the length, so that [[:e4]] holds there by construction. Inequality [[:e4]] is an assumption, and this plate agrees with it: the rise consists of the part that the tips release and the rise when the cracks join. The last ligament between the two cracks is less than four elements wide. It breaks at once and is not counted as grown area. The small white area below the blue line is the numerical error, because a tip keeps its speed while it crosses an element. The marked state is the last one computed up to the selected area.",
  });

  /** Estimates of Theorem 2 for this plate: without cracks at the start, and by Theorem 3 later. In units of the creep power at the start.
   * The first step ends where the line from the first estimate touches the curve of Theorem 3. From there the curve is steeper than this line,
   * so that no later slope is lower than the first one. */
  const COVERED = total(START.map(([a, b]) => b - a)), FIRST = WAYS[0].powers[0], END = 0.3;
  const limitLoad = (area) => INTACT / (1 - COVERED - area) ** 3 / FIRST;
  const TOUCH = (() => {
    let [low, high] = [0.001, END];
    for (let i = 0; i < 50; i++) {
      const x = (low + high) / 2, tangent = (3 * limitLoad(x)) / (1 - COVERED - x);
      tangent * x < limitLoad(x) - INTACT / FIRST ? (low = x) : (high = x);
    }
    return high;
  })();
  const estimates = (k) => [[0, INTACT / FIRST], ...(k > 1 ? grid(TOUCH, END, k - 1) : [END]).map((x) => [x, limitLoad(x)])];
  Book.figure("arrangements", {
    alt: "Creep power of a plate with two cracks for all computed ways of growth against the grown area. The steps of Theorem 2 start below the first point and lie above all later points, and their slopes do not fall",
    height: (w) => (w < 640 ? 680 : 420),
    controls: {
      area: { label: "Grown area of the two plates, [[$grownarea]]/[[$platewidth]]", min: 0.02, max: END, step: 0.02, value: 0.2 },
      k: { label: "Number of steps [[$steps]]", min: 1, max: 5, step: 1, value: 3 },
    },
    draw({ area, k }, g) {
      const narrow = small(g), chosen = wayAt(area);
      const a = g.axes({
        x: { from: 0, to: 0.31, ticks: Book.ticks(0, 0.1, 0.2, 0.3), label: "grown area [[$grownarea]]/[[$platewidth]]" },
        y: { from: 0, to: 8, ticks: Book.ticks(0, 2, 4, 6, 8), label: "creep power [[$creeppower]]/[[$creeppower]]_{0}" },
        box: narrow ? [54, 40, g.width - 14, 350] : [54, 40, g.width - 260, 366],
      });
      path(g, WAYS.flatMap((v) => v.powers.map((p) => `M${(a.X(v.area) - 5).toFixed(1)} ${a.Y(p / FIRST).toFixed(1)}h10`)).join(""), { colour: "ink", width: 2, fade: 0.75 });
      a.curve(limitLoad, { from: 0, to: END, colour: "gold", width: 2, dash: true }).line(estimates(k), { colour: "blue", width: 3 });
      estimates(k).forEach(([x, u], i) => a.point(x, u).label(x, u, `[[$estimate]]_{${i}}`, i ? { dx: -12, dy: -6, at: "end" } : { dx: 12, dy: 18 }));
      const size = narrow ? (g.width - 60) / 2 : 120, places = narrow ? [[8, 474], [size + 44, 474]] : [[g.width - 150, 66], [g.width - 150, 266]];
      [["highest", chosen.powers.at(-1), "red"], ["lowest", chosen.powers[0], "violet"]].forEach(([name, power, colour], i) => {
        const [x, y] = places[i];
        plate(g, x, y, size, chosen[name]);
        a.point(chosen.area, power / FIRST, { colour });
        g.dot(x + 6, y - 38, { colour }).text(x + 18, y - 33, `${name}: ${num(power / FIRST)} [[$creeppower]]_{0}`);
      });
    },
    legend: () => [
      ["line", "ink", "short lines: creep power of one arrangement of the cracks with the grown area [[$grownarea]]"],
      ["dash", "gold", "bound of Theorem 3 for a bar with the same cracked area"],
      ["line", "blue", "estimates [[$estimate]]_{i} and the steps between them"],
      ["dot", "red", "highest computed creep power at the selected area, with its cracks on a plate"],
      ["dot", "violet", "the lowest one"],
      ["line", "red", "on the plates: new cracked area"],
    ],
    values: ({ area }) => { const { powers } = wayAt(area); return [[num(powers.at(-1) / powers[0], 1), "highest over lowest creep power at the selected grown area"]]; },
    caption: () =>
      `Calculation (data/life-ideas-extract.py with crack_life.py): plate of the width and length [[$platewidth]] in plane stress with two cracks at the start, [[$n]] = 3, 200 elements across the width. Each tip has moved by a multiple of 0.02 [[$platewidth]]. All ${total(WAYS.map((v) => v.powers.length))} different arrangements up to the grown area 0.3 [[$platewidth]] are drawn. Equal grown areas can have different creep powers. Theorem 2 needs a lower estimate [[$estimate]]_{0} at the start, later estimates [[$estimate]]_{i} not below any creep power that can occur at their grown area, and slopes that do not fall. Here [[$estimate]]_{0} is the creep power without cracks. With two or more steps the first one ends at ${num(TOUCH, 3)} [[$platewidth]], where the line from [[$estimate]]_{0} touches the curve of Theorem 3. After a shorter first step the next slope can be lower. Where two cracks have joined, their tips have swept the whole ligament. A ligament that breaks at once is not considered here. Theorem 4 counts it as cracked at the start.`,
  });

  // ---------- one step: paths between two states ----------
  // Creep power over the grown area for a front whose C* changes linearly. s: C* at the start over its mean value. Both axes from 0 to 1.
  const rise = (s, x) => s * x + (1 - s) * x * x, tip = (s, x) => s + 2 * (1 - s) * x;
  /** Time of this growth over the time with the constant mean value of C*: the integral of tip^-q. */
  const pathTime = (s, q) => {
    if (Math.abs(s - 1) < 1e-9) return 1;
    const primitive = (c) => (Math.abs(q - 1) < 1e-9 ? Math.log(c) : c ** (1 - q) / (1 - q));
    return (primitive(2 - s) - primitive(s)) / (2 * (1 - s));
  };
  Book.figure("growth-paths", {
    alt: "Creep power against grown area for two ways between the same ends, and the time per grown area of both. The constant crack tip parameter takes the shorter time",
    height: (w) => (w < 640 ? 700 : 390),
    controls: {
      s: { label: "[[$Cstar]] at the start relative to its mean value [[$powerrise]]/[[$grownarea]]", min: 0.3, max: 1.7, step: 0.1, value: 0.3 },
      q: { label: "Exponent of the growth law [[$growthexponent]]", min: 0.3, max: 1.2, step: 0.05, value: 0.85 },
    },
    draw({ s, q }, g) {
      const [first, second] = two(g), x = { from: 0, to: 1, ticks: Book.ticks(0, 0.25, 0.5, 0.75, 1), label: "grown area [[$grownarea]]([[$t]])/[[$grownarea]]" };
      const a = g.axes({ x, y: { from: 0, to: 1.05, ticks: Book.ticks(0, 0.5, 1), label: "creep power ([[$creeppower]]([[$t]]) − [[$creeppower]](0))/[[$powerrise]]" }, box: first });
      a.across(1, { colour: "soft", width: 1 });
      a.line([[0, 0], [1, 1]], { colour: "ink" }).curve((v) => rise(s, v), { colour: "blue", width: 3 });
      a.point(0, 0, { colour: "ink" }).point(1, 1, { colour: "ink" });
      a.label(0.03, 1, "rise [[$powerrise]], given", { dy: 18 });
      const b = g.axes({ x, y: { from: 0, to: 4.5, ticks: Book.ticks(0, 1, 2, 3, 4), label: "time per area, relative to constant [[$Cstar]]" }, box: second }), pace = (v) => tip(s, v) ** -q;
      b.area([[0, 0], ...grid(0, 1, 80).map((v) => [v, pace(v)]), [1, 0]], { colour: "blue" });
      b.across(1, { colour: "ink" }).curve(pace, { colour: "blue", width: 3 });
    },
    legend: () => [
      ["line", "ink", "growth at the constant value [[$Cstar]] = [[$powerrise]]/[[$grownarea]] on the first graph"],
      ["dash", "ink", "the same on the second graph: time per area 1"],
      ["line", "blue", "growth with a [[$Cstar]] that changes linearly with the grown area"],
      ["area", "blue", "area in proportion to the time of this growth"],
      ["dot", "ink", "start and end, the same for both"],
    ],
    values: ({ s, q }) => [[num(pathTime(s, q), 3), "time of this growth over the least time of Theorem 1"], ["1.000", "the same at constant [[$Cstar]]"]],
    caption: () =>
      "Calculation for one front of the constant length [[$frontlength]] that moves exactly by the growth law and raises the creep power exactly by [[$Cstar]] per grown area. On the first graph the slope is [[$Cstar]]. Both lines have the same ends, and so the same mean slope. Where the slope is below the mean, the front is slow, and more time is lost there than is gained where the slope is above it. Equation [[:e8]] states this for every such front. Theorem 1 gives the same least time, under its conditions, for all cracks together.",
  });

  // ---------- one step: mean over the fronts ----------
  /** Two fronts of equal length. r: C* of front 2 over that of front 1. share: speed of front 2 over that of the growth law.
   * Places are [speed, released power], in units of front 1. */
  function meanOfFronts({ r, share }) {
    const fronts = [[1, 1], [share * r ** Q, share * r ** (1 + Q)]], mean = [0, 1].map((i) => (fronts[0][i] + fronts[1][i]) / 2), p = mean[1] / mean[0];
    return { fronts, mean, p, best: [p ** Q, p ** (1 + Q)], ratio: mean[0] / p ** Q };
  }
  Book.figure("front-mean", {
    alt: "Released creep power against speed for two fronts. Both points and their mean lie on or above the curve of the growth law",
    height: 430,
    controls: {
      r: { label: "[[$Cstar]] of front 2 relative to front 1, *c*_{2}/*c*_{1}", min: 0.2, max: 3, step: 0.1, value: 3 },
      share: { label: "Speed of front 2 relative to the growth law", min: 0, max: 1, step: 0.1, value: 1 },
    },
    draw(v, g) {
      const { fronts, mean, p, best } = meanOfFronts(v), high = 8, law = (u) => u ** (1 + 1 / Q);
      const a = g.axes({
        x: { from: 0, to: 2.8, ticks: Book.ticks(0, 0.5, 1, 1.5, 2, 2.5), label: "speed of the front [[$speed]]/([[$growthfactor]] *c*_{1}^{[[$growthexponent]]})" },
        y: { from: 0, to: high, ticks: Book.ticks(0, 2, 4, 6, 8), label: "released power [[$Cstar]][[$speed]], relative to front 1" },
      });
      const edge = high ** (1 / (1 + 1 / Q));
      a.area([[0, 0], ...grid(0, edge, 80).map((u) => [u, law(u)]), [0, high]], { colour: "blue", fade: 0.12 });
      const line = (u) => ((1 + Q) * p ** -Q * u - 1) * (p ** (1 + Q) / Q), from = p ** Q / (1 + Q), to = Math.min(2.8, (1 + (Q * high) / p ** (1 + Q)) * from);
      a.curve(line, { from, to, colour: "red", width: 2 });
      a.line([[0, 0], ...[Math.min(2.8, high / p)].map((u) => [u, p * u])], { colour: "soft", dash: true, width: 1.5 });
      a.curve(law, { to: edge, colour: "blue", width: 3 });
      a.line(fronts, { colour: "ink", width: 1.5 });
      // the names stand on the free side of the lines
      const left = { dx: -12, dy: 4, at: "end" }, above = { dx: 0, dy: -14, at: "middle" }, slow = fronts[1][0] <= mean[0];
      const places = [from > 0.85 ? left : { dx: 8, dy: 20 }, fronts[1][0] < 0.15 || (!slow && a.X(fronts[1][0]) - a.X(mean[0]) < 60) ? above : left];
      fronts.forEach(([x, y], i) => a.point(x, y, { colour: "ink" }).label(x, y, String(i + 1), places[i]));
      a.point(...mean, { colour: "gold", size: 7 }).label(...mean, "mean", { ...(slow ? above : { ...left, dy: -4 }), bold: true });
      a.point(...best, { colour: "red", open: true });
      a.label(0.06, high, "allowed by condition 2", { dy: 20 });
    },
    legend: () => [
      ["line", "blue", "fronts that move exactly by the growth law"],
      ["area", "blue", "slower fronts: [[$speed]] ≤ [[$growthfactor]] ([[$Cstar]])^{[[$growthexponent]]}"],
      ["dot", "ink", "front 1 and front 2"],
      ["dot", "gold", "mean over both fronts and the time: [[$grownarea]]/([[$frontlength]][[$growthtime]]) and [[$powerrise]]/([[$frontlength]][[$growthtime]])"],
      ["dash", "soft", "line with the slope *p* = [[$powerrise]]/[[$grownarea]]"],
      ["open", "red", "a single front with [[$Cstar]] = *p* that moves by the growth law"],
      ["line", "red", "equality in [[:e7]] per front length and time. Every allowed front lies on this line or on its left"],
    ],
    values: (v) => {
      const { ratio, p } = meanOfFronts(v);
      return [[num(ratio, 3), "least time of Theorem 1 over the time of the two fronts. It is the distance of the mean from the origin over that of the red circle"], [num(p), "*p*/*c*_{1}, best number *p* of step 4"]];
    },
    caption: () =>
      "Calculation for two fronts of equal, constant length with the constant values *c*_{1} and *c*_{2} of [[$Cstar]], for [[$growthexponent]] = 0.85. Each raises the creep power exactly by its [[$Cstar]] per grown area, so that [[$Cstar]][[$speed]] is the released power per front length. A point of a front at one time is a point of this graph. A fast front stands high: it releases much power. The mean lies on the straight line between the fronts, and so never below the curve. This is the inequality of Theorem 1 for the two fronts.",
  });

  // ---------- many steps: terms of the sum ----------
  /** Two equal steps for a front with C* = 1 + 3x on 0 to 1, in units of its value at the start. All errors are shares of the whole rise. */
  const ERRORS = { start: -0.1, end: 0.1 }, GROWTH = 3, RISE = 1 + GROWTH / 2;
  function balance(middle) {
    const at = [0, 0.5, 1], truth = at.map((x) => (x + (GROWTH / 2) * x * x) / RISE), eta = [ERRORS.start, middle, ERRORS.end];
    const u = truth.map((t, i) => t + eta[i]), slope = [0, 1].map((i) => (u[i + 1] - u[i]) / 0.5), w = slope.map((p) => p ** -(1 + Q));
    const time = (((1 + GROWTH) ** (1 - Q) - 1) / (GROWTH * (1 - Q))) * RISE ** Q; // integral of C*^-q, with C* in units of the mean value
    const mean = [0, 1].map((i) => (truth[i + 1] - truth[i]) / 0.5), change = 1 - total(mean.map((c) => 0.5 * c ** -Q)) / time; // change: share of the rest from the change of C* within the steps
    const terms = [total(slope.map((p) => 0.5 * p ** -Q)), -Q * w[0] * eta[0], Q * (w[0] - w[1]) * eta[1], Q * w[1] * eta[2]].map((v) => v / time);
    return { at, truth, u, slope, terms, rest: 1 - total(terms), change };
  }
  const TERMS = [
    ["blue", "sum of the steps, the bound of Theorem 2"],
    ["gold", "lower estimate at the start: −[[$growthexponent]] *w*_{0} *η*_{0}"],
    ["violet", "upper estimate in the middle: [[$growthexponent]] (*w*_{0} − *w*_{1}) *η*_{1}"],
    ["red", "upper estimate at the end: [[$growthexponent]] *w*_{1} *η*_{2}"],
  ];
  Book.figure("step-balance", {
    alt: "True creep power and its estimates with their errors, and the terms of the sum as parts of a bar. None is negative",
    height: (w) => (w < 640 ? 560 : 500),
    controls: { m: { label: "Error *η*_{1} of the middle estimate, in % of the rise [[$powerrise]]", min: 0, max: 15, step: 1, value: 8 } },
    draw({ m }, g) {
      const { at, truth, u, terms, rest } = balance(m / 100), low = 320;
      const a = g.axes({
        x: { from: 0, to: 1, ticks: [[0, "[[$grownarea]]_{0}"], [0.5, "[[$grownarea]]_{1}"], [1, "[[$grownarea]]_{2}"]].map(([v, t]) => [v, t.replace(/\*([^*]+)\*_\{(\d)\}/, '<tspan font-style="italic">$1</tspan><tspan dy="4" font-size="10.5">$2</tspan>')]), label: "grown area" },
        y: { from: -0.25, to: 1.2, ticks: Book.ticks(0, 0.5, 1), label: "creep power ([[$creeppower]] − [[$creeppower]](0))/[[$powerrise]]" },
        box: [54, 40, g.width - 40, low],
      });
      a.curve((x) => (x + (GROWTH / 2) * x * x) / RISE, { colour: "ink" });
      a.line(at.map((x, i) => [x, u[i]]), { colour: "blue", width: 3 });
      at.forEach((x, i) => {
        line(g, a.X(x), a.Y(truth[i]), a.X(x), a.Y(u[i]), { colour: TERMS[i + 1][0], width: 7 });
        a.point(x, u[i]);
        a.label(x, Math.min(truth[i], u[i]), `*η*_{${i}}`, { dx: i ? 4 : 10, dy: i ? 20 : 14, at: i ? "middle" : "start" });
      });
      a.label(0.25, (u[0] + u[1]) / 2, "slope [[$slope]]_{0}", { dx: -8, dy: -12, at: "end" }).label(0.75, (u[1] + u[2]) / 2, "slope [[$slope]]_{1}", { dx: -10, dy: -10, at: "end" });
      const left = 8, wide = g.width - 16, top = low + 106, tall = 30;
      g.text(left, top - 12, "parts of the time [[$growthfactor]] [[$frontlength]] [[$growthtime]] in [[:e4]] and [[:e5]]");
      let x = left;
      [...terms, rest].forEach((v, i) => {
        const size = v * wide;
        rect(g, x, top, Math.max(0, size - (i < 4 ? 2 : 0)), tall, i < 4 ? { colour: "none", fill: TERMS[i][0], fade: 0.85 } : { colour: "soft", dash: "4 3" });
        x += size;
      });
      measure(g, [left, top + tall + 14], [left + wide, top + tall + 14], "true time [[$growthfactor]] [[$frontlength]] [[$growthtime]]");
    },
    legend: () => [
      ["line", "ink", "true creep power"],
      ["line", "blue", "steps between the estimates [[$estimate]]_{i}"],
      ...TERMS.map(([c, text]) => ["full", c, text]),
      ["box", "soft", "rest: loss of inequality [[:e2]], because [[$Cstar]] differs from the slope [[$slope]]_{i} of its step"],
    ],
    values: ({ m }) => balance(m / 100).terms.map((v, i) => [num(100 * v, 1) + " %", ["of the true time: sum of the steps", "term of *η*_{0}", "term of *η*_{1}", "term of *η*_{2}"][i]]),
    caption: () =>
      "Calculation for one front that moves exactly by the growth law with [[$growthexponent]] = 0.85, while its [[$Cstar]] rises linearly to four times the value at the start. Two equal steps. The errors *η*_{0} = −10 % and *η*_{2} = 10 % of the rise are assumed. In the upper graph each error is a vertical bar in the colour of its term. No term is negative, so that the sum of the steps alone is not longer than the true time. The rest has two causes: [[$Cstar]] changes within each step, and the errors of the estimates change the slopes. At *η*_{1} = 15 % both slopes are equal and the term of *η*_{1} vanishes. Beyond it the slopes fall, the term is negative, and Theorem 2 does not apply.",
  });

  // ---------- many steps: error of the sum ----------
  /** k equal steps for a front with C* from 1 to r, linear in the grown area from 0 to 1. Times in units of that at C* = 1. */
  function stepError(k, r, q = Q) {
    const c = (x) => 1 + (r - 1) * x, at = grid(0, 1, k), slope = at.slice(1).map((x, i) => (c(x) + c(at[i])) / 2);
    const time = (r ** (1 - q) - 1) / ((r - 1) * (1 - q)), sum = total(slope.map((p) => p ** -q)) / k;
    return { c, at, slope, time, sum, limit: (1 - r ** -q) / k };
  }
  Book.figure("step-error", {
    alt: "Time per grown area with steps. The boxes that contain the error of each step are stacked to one column of the width of a step",
    height: 420,
    controls: {
      k: { label: "Number of steps [[$steps]]", min: 2, max: 20, step: 1, value: 4 },
      r: { label: "[[$Cstar]] at the end relative to the start", min: 2, max: 20, step: 1, value: 10 },
    },
    draw({ k, r }, g) {
      const { c, at, slope } = stepError(k, r), y = (x) => c(x) ** -Q, beside = 1.08, far = 1.62;
      const a = g.axes({
        x: { from: 0, to: far, ticks: Book.ticks(0, 0.5, 1), label: "grown area [[$grownarea]]/[[$grownarea]]_{[[$steps]]}" },
        y: { from: 0, to: 1.2, ticks: Book.ticks(0, 0.5, 1), label: "time per area ([[$Cstar]](0)/[[$Cstar]]([[$grownarea]]))^{[[$growthexponent]]}" },
      });
      slope.forEach((p, i) => {
        const [from, to, high, low] = [at[i], at[i + 1], y(at[i]), y(at[i + 1])];
        a.area([[from, 0], [from, p ** -Q], [to, p ** -Q], [to, 0]], { colour: "blue" });
        for (const x of [from, beside]) {
          const box = [[x, low], [x, high], [x + 1 / k, high], [x + 1 / k, low]];
          a.area(box, { colour: "red", fade: 0.22 });
          a.line([...box, box[0]], { colour: "red", width: 1 });
        }
        a.line([[from, p ** -Q], [to, p ** -Q]], { colour: "blue", width: 3 });
      });
      a.curve(y, { from: 0, to: 1, colour: "ink" }).line([[1, 0], [1, 1.2]], { colour: "soft", width: 1 });
      const end = a.X(beside + 1 / k);
      measure(g, [a.X(beside), a.Y(1) - 12], [end, a.Y(1) - 12], "*δ*_{[[$grownarea]]}", -1);
      g.text(Math.min(a.X(beside), g.width - 92), a.Y(1) - 38, "stacked boxes");
    },
    legend: () => [
      ["line", "ink", "true time per area. The area below this line is in proportion to [[$growthfactor]] [[$frontlength]] [[$growthtime]]"],
      ["line", "blue", "steps with the slopes [[$slope]]_{i}"],
      ["area", "blue", "sum of the steps"],
      ["area", "red", "box of a step, between the values at its two ends. It contains the line and the step. On the right the same boxes are stacked"],
    ],
    values: ({ k, r }) => {
      const { time, sum, limit } = stepError(k, r);
      return [[num(100 * (1 - sum / time), 1) + " %", "of the true time is missing in the sum"], [num((100 * limit) / time, 1) + " %", "limit by [[:e6]]: area of the column on the right"]];
    },
    caption: () =>
      "Calculation for one front with [[$growthexponent]] = 0.85 whose [[$Cstar]] rises linearly with the grown area. The estimates are exact, and the steps are equal. In each step the error is not larger than the box. The boxes stand on one another without a gap, because each begins at the value where the one before it ends. Their sum is a column of the width of one step *δ*_{[[$grownarea]]} and of the height between the first and the last value. It becomes narrow with more steps.",
  });

  // ---------- creep power ----------
  const BESIDE = 776; // the graph and both sketches need this width beside each other
  Book.figure("power-and-motion", {
    alt: "Creep rate against stress with the creep power per volume as the area below the line, a motion of a cracked bar and a stress field in equilibrium",
    height: (w) => (w < BESIDE ? 728 : 400),
    controls: { n: { label: "Stress exponent [[$n]]", min: 1, max: 10, step: 1, value: 3 } },
    draw({ n }, g) {
      const narrow = g.width < BESIDE, box = narrow ? [54, 40, g.width - 14, 290] : [54, 40, 330, 330];
      const a = g.axes({ x: { from: 0, to: 1.25, ticks: [[0, "0"], [1, "1"]], label: "stress, relative to [[$sigma]]" }, y: { from: 0, to: 1.25, ticks: [[0, "0"], [1, "1"]], label: "creep rate, relative to [[$norton]][[$sigma]]^{[[$n]]}" }, box });
      const law = (x) => x ** n;
      a.area([...grid(0, 1, 60).map((x) => [x, law(x)]), [1, 0]], { colour: "blue", fade: 0.3 }).area([[0, 0], ...grid(0, 1, 60).map((x) => [x, law(x)]), [0, 1]], { colour: "gold", fade: 0.14 });
      a.line([[0, 1], [1, 1], [1, 0]], { colour: "soft", width: 1 }).curve(law, { to: 1.25 ** (1 / n), colour: "ink", width: 3 }).point(1, 1, { colour: "ink" });
      if (n < 7) a.label(1, 0, "[[$powerdensity]]", { dx: -14, dy: -12, at: "end", bold: true });
      const wide = narrow ? (g.width - 60) / 2 : 130, tall = 190, top = narrow ? 440 : 100, x1 = narrow ? 14 : 416, x2 = narrow ? x1 + wide + 32 : 632, middle = top + tall / 2, open = 12;
      // the motion: both halves move apart as a whole at the crack, and the strip on the right is stretched
      const crack = 0.45 * wide, lift = 16;
      g.text(x1 + wide / 2, top - 62, "a motion", { at: "middle", bold: true });
      path(g, `M${x1} ${middle - open}V${top - lift}h${wide}V${top + tall + lift}h${-wide}V${middle + open}Q${x1 + crack * 0.8} ${middle + open} ${x1 + crack} ${middle}Q${x1 + crack * 0.8} ${middle - open} ${x1} ${middle - open}Z`, { fill: "wash" });
      rect(g, x1, top, wide, tall, { colour: "soft", dash: "4 3" });
      for (const [y, d] of [[top - lift, -1], [top + tall + lift, 1]]) g.arrow(x1 + wide * 0.72, y, x1 + wide * 0.72, y + 24 * d, { colour: "gold", width: 3 });
      g.text(x1 + wide - 8, top + 24, "ends part", { at: "end", halo: false }).text(x1 + wide - 8, top + 42, "at the rate [[$extensionrate]]", { at: "end", halo: false });
      g.text(x1 + 6, middle + open + 20, "faces part", { halo: false });
      // the stress field
      g.text(x2 + wide / 2, top - 62, "a stress field", { at: "middle", bold: true });
      rect(g, x2, top, wide, tall, { colour: "ink" });
      rect(g, x2 + crack, top, wide - crack, tall, { colour: "none", fill: "blue", fade: 0.2 });
      for (const f of [0.15, 0.5, 0.85]) {
        const x = x2 + crack + (wide - crack) * f;
        g.arrow(x, top - 4, x, top - 30, { colour: "blue", width: 2, head: 7 }).arrow(x, top + tall + 4, x, top + tall + 30, { colour: "blue", width: 2, head: 7 });
      }
      line(g, x2, middle, x2 + crack, middle, { colour: "red", width: 5 });
      g.text(x2 + crack / 2, top + 24, "0", { at: "middle" }).text(x2 + (crack + wide) / 2, top + 24, "tension", { at: "middle", halo: false }).text(x2 + (crack + wide) / 2, top + tall + 48, "load [[$load]]", { at: "middle" });
      g.text((x1 + x2 + wide) / 2, top + tall + (narrow ? 78 : 84), "[[:e2]]: power of the field = [[$load]] [[$extensionrate]] in every motion", { at: "middle" });
    },
    legend: () => [
      ["line", "ink", "Norton law in uniaxial tension"],
      ["area", "blue", "area [[$powerdensity]] = [[$norton]][[$sigma]]^{[[$n]]+1}/([[$n]] + 1), the creep power per volume of [[:e1]]. In the sketch: strip that carries the load"],
      ["area", "gold", "rest of the power [[$sigma]] times creep rate"],
      ["dash", "soft", "the bar before the motion"],
      ["arrow", "gold", "velocity of the ends"],
      ["line", "red", "crack. No stress passes through it"],
    ],
    values: ({ n }) => [[`1/${n + 1}`, "share of [[$powerdensity]] in the power per volume, 1/([[$n]] + 1)"]],
    caption: () =>
      "Graph: calculation with [[:e1]] for uniaxial tension at the stress [[$sigma]]. Sketches, not to scale: one of the motions that a bar with a crack allows, and one of the stress fields that are in equilibrium with its load. Equation [[:e2]] compares each stress field with all motions. In the sketch the crack opens, and the field has no stress there.",
  });

  // ---------- effect of a crack: three bars ----------
  const corner = (n) => 3 ** n;
  /** Creep power of a stress field in three equal bars with the load shares b, over that with equal stress. */
  const threeBars = (b, n) => total(b.map((v) => (3 * v) ** (n + 1))) / 3;
  /** Load shares on a line from the centre, in the direction t, where the creep power has the value `level`. */
  function onContour(t, level, n) {
    const way = [Math.cos(t), Math.cos(t - (2 * Math.PI) / 3), Math.cos(t + (2 * Math.PI) / 3)], share = (d) => way.map((v) => 1 / 3 + d * v);
    let [near, far] = [0, 2];
    for (let i = 0; i < 40; i++) {
      const d = (near + far) / 2;
      total(share(d).map((v) => Math.abs(3 * v) ** (n + 1))) / 3 < level ? (near = d) : (far = d);
    }
    return share(near);
  }
  const STATES = [
    { name: "no crack", cut: [], best: [1 / 3, 1 / 3, 1 / 3], colour: "blue" },
    { name: "bar 3 cut", cut: [2], best: [0.5, 0.5, 0], colour: "violet" },
    { name: "bars 2, 3 cut", cut: [1, 2], best: [1, 0, 0], colour: "red" },
  ];
  Book.figure("cut-bars", {
    alt: "Three parallel bars without a crack, with one and with two bars cut. The fields in equilibrium with uniform tension in each bar form a triangle, then one of its sides, then one corner. The least creep power rises",
    height: (w) => (w < 640 ? 560 : 430),
    controls: { n: { label: "Stress exponent [[$n]]", min: 1, max: 10, step: 1, value: 3 } },
    draw({ n }, g) {
      const narrow = small(g), side = narrow ? g.width - 70 : 380, x0 = narrow ? 34 : g.width - side - 60, low = narrow ? 522 : 392, high = (side * Math.sqrt(3)) / 2;
      const place = ([a, b, c]) => [x0 + side * (b + c / 2), low - high * c], corners = [[1, 0, 0], [0, 1, 0], [0, 0, 1]].map(place);
      STATES.forEach(({ name, cut, colour }, i) => {
        const x = narrow ? 8 + (i * (g.width - 16)) / 3 : 20, y = narrow ? 44 : 44 + i * 132, tall = narrow ? 76 : 70;
        g.dot(x + 6, y - 24, { colour }).text(x + 18, y - 19, name);
        line(g, x, y, x + 84, y, { width: 4 });
        line(g, x, y + tall, x + 84, y + tall, { width: 4 });
        [0, 1, 2].forEach((b) => {
          const left = x + 6 + b * 27, style = cut.includes(b) ? { colour: "soft", fill: "bg" } : { fill: "blue", fade: 0.25 };
          if (cut.includes(b)) {
            rect(g, left, y + 2, 18, tall / 2 - 6, style);
            rect(g, left, y + tall / 2 + 4, 18, tall / 2 - 6, style);
          } else rect(g, left, y + 2, 18, tall - 4, style);
          g.text(left + 9, y + tall / 2 - 8, String(b + 1), { at: "middle", halo: false });
        });
        if (!narrow) g.text(x + 100, y + 30, ["load in all three bars", "no load in bar 3", "all load in bar 1"][i]).text(x + 100, y + 50, `least [[$creeppower]]: ${["1", "(3/2)^{[[$n]]}", "3^{[[$n]]}"][i]}`);
      });
      g.raw(`<defs><clipPath id="cut-bars-clip"><path d="M${points(corners)}Z"/></clipPath></defs><g clip-path="url(#cut-bars-clip)">`);
      shape(g, corners, { colour: "none", fill: "blue", fade: 0.4 });
      for (const part of [0.85, 0.6, 0.36, 0.18, 0.06]) shape(g, grid(0, 2 * Math.PI, 120).map((t) => place(onContour(t, corner(n) ** part, n))), { colour: "blue", width: 1, fill: "bg", fade: 0.3 });
      g.raw("</g>");
      shape(g, corners, { colour: "blue", width: 2 });
      line(g, ...corners[0], ...corners[1], { colour: "violet", width: 5 });
      for (const { best, colour } of STATES) g.dot(...place(best), { colour, size: 8 });
      g.text(corners[2][0], corners[2][1] - 10, "all load in bar 3", { at: "middle" });
      g.text(corners[0][0] - (narrow ? 26 : 30), low + 24, "in bar 1").text(corners[1][0] + 24, low + 24, "in bar 2", { at: "end" });
      if (!narrow) g.text((corners[0][0] + corners[1][0]) / 2, low + 24, "bar 3 without load", { at: "middle" });
    },
    legend: () => [
      ["area", "blue", "triangle: stress fields in equilibrium without a crack that have uniform tension or no stress in each bar. Each point is one division of the load"],
      ["line", "blue", "thin lines: fields with equal creep power. It is lowest in the middle and rises with the depth of the colour"],
      ["thick", "violet", "side: those of them that remain when bar 3 is cut"],
      ["dot", "blue", "least creep power without a crack"],
      ["dot", "violet", "least creep power with bar 3 cut"],
      ["dot", "red", "the only one of them that remains when bars 2 and 3 are cut"],
    ],
    values: ({ n }) => STATES.map(({ name, best }) => [((v) => num(v, v < 100 ? 1 : 0))(threeBars(best, n)), `least creep power, ${name}, relative to no crack`]),
    caption: () =>
      "Calculation with [[:e1]] for three equal parallel bars in tension whose ends move together. For such a bundle [[:e6]] is an equality. Fields with compression in a bar, or with a stress that varies within a bar, are in equilibrium too. They are not drawn, and none of them has less creep power than the least values given. A crack adds a motion and excludes stress fields. The least value over the side cannot be below the least value over the whole triangle, which contains the side.",
  });

  // ---------- lower bound at the start: mean of a convex function ----------
  Book.figure("mean-power", {
    alt: "Bar with a crack, divided into a part without stress and a part with a high stress, and the creep power per volume against the equivalent stress. The mean of the two parts lies above the curve",
    height: (w) => (w < 640 ? 760 : 400),
    controls: {
      c: { label: "Share of the volume without stress", min: 0.1, max: 0.5, step: 0.05, value: 0.35 },
      n: { label: "Stress exponent [[$n]]", min: 1, max: 6, step: 1, value: 3 },
    },
    draw({ c, n }, g) {
      const narrow = small(g), wide = 150, tall = 210, x0 = narrow ? (g.width - wide) / 2 : 30, y0 = 76, edge = x0 + c * wide;
      rect(g, x0, y0, wide, tall, { colour: "none", fill: "bg" });
      rect(g, edge, y0, x0 + wide - edge, tall, { colour: "none", fill: "blue", fade: 0.22 });
      line(g, edge, y0, edge, y0 + tall, { colour: "blue", width: 1, dash: "4 4" });
      line(g, x0, y0 + tall / 2, edge, y0 + tall / 2, { colour: "red", width: 5 });
      rect(g, x0, y0, wide, tall, {});
      for (const f of [0.25, 0.75]) {
        const x = edge + (x0 + wide - edge) * f;
        g.arrow(x, y0 - 4, x, y0 - 30, { colour: "blue" }).arrow(x, y0 + tall + 4, x, y0 + tall + 30, { colour: "blue" });
      }
      g.text(x0 + wide / 2, y0 - 42, "load [[$load]]", { at: "middle" }).text(x0 + (c * wide) / 2, y0 + 30, "0", { at: "middle" });
      g.text((edge + x0 + wide) / 2, y0 + 30, `${num(1 / (1 - c))} [[$sigma]]_{0}`, { at: "middle", halo: false }).text(x0 + wide / 2, y0 + tall + 52, "section [[$section]], mean stress [[$sigma]]_{0}", { at: "middle" });
      const most = 1 / (1 - c), top = 1.12 * most ** (n + 1), step = top > 60 ? 20 : top > 24 ? 10 : top > 12 ? 4 : top > 5 ? 2 : 1;
      const a = g.axes({
        x: { from: 0, to: 2.1, ticks: Book.ticks(0, 0.5, 1, 1.5, 2), label: "equivalent stress, relative to [[$sigma]]_{0}" },
        y: { from: 0, to: top, ticks: Book.range(0, top, step).map((v) => [v, String(v)]), label: "creep power per volume [[$powerdensity]]/[[$powerdensity]]([[$sigma]]_{0})" },
        box: narrow ? [54, 440, g.width - 14, 710] : [270, 40, g.width - 14, 342],
      });
      a.up(1, { colour: "soft", width: 1 });
      a.curve((x) => x ** (n + 1), { to: Math.min(2.1, top ** (1 / (n + 1))), colour: "blue", width: 3 });
      a.curve((x) => (n + 1) * x - n, { from: n / (n + 1), to: Math.min(2.1, (top + n) / (n + 1)), colour: "gold", dash: true, width: 2 });
      a.line([[0, 0], [most, most ** (n + 1)]], { colour: "ink", width: 1.5 });
      a.point(0, 0, { colour: "ink" }).point(most, most ** (n + 1), { colour: "ink" });
      if (a.Y(1) - a.Y(most ** n) > 30) g.arrow(a.X(1), a.Y(1) - 8, a.X(1), a.Y(most ** n) + 10, { colour: "red" });
      a.point(1, most ** n, { colour: "red", size: 7 }).point(1, 1, { colour: "blue", size: 7, open: true });
      a.label(1, most ** n, "mean", { dx: -12, dy: -6, at: "end" });
    },
    legend: () => [
      ["line", "blue", "creep power per volume, in proportion to the power [[$n]] + 1 of the equivalent stress"],
      ["dot", "ink", "the two parts of the bar"],
      ["line", "red", "in the sketch: crack"],
      ["dash", "soft", "mean equivalent stress [[$sigma]]_{0}"],
      ["dot", "red", "mean of both parts: creep power of this field over that of uniform stress"],
      ["arrow", "red", "rise of the creep power by the uneven stress"],
      ["open", "blue", "uniform stress [[$sigma]]_{0} = [[$load]]/[[$section]] in the whole bar, right side of [[:e7]]"],
      ["dash", "gold", "tangent at [[$sigma]]_{0}, inequality [[:e9]]"],
    ],
    values: ({ c, n }) => [[num((1 - c) ** -n), "creep power of this field over that of uniform stress"]],
    caption: () =>
      "Calculation with [[:e1]] for the stress field of [[:e6]]. This is one of the stress fields in equilibrium with the load, and not the actual one: the volume above and below the crack is taken without stress, and the rest carries the whole load. The actual field has the lowest creep power of all fields in equilibrium. The mean equivalent stress of the field drawn is [[$sigma]]_{0}. If the contraction is free, no field in equilibrium has a lower one, by [[:e8]]. The curve is convex, so that the mean of the creep power lies above the value at the mean stress. For free contraction the proof shows the same for every stress field in equilibrium, with the tangent in place of the curve.",
  });

  // ---------- rule at the corners ----------
  /** Creep power per volume on a line of a triangle where the stress changes linearly from -0.5 to 1, and its mean by the corner rule. */
  const along = (x) => 1.5 * x - 0.5, onLine = (n) => (x) => Math.abs(along(x)) ** (n + 1);
  function cornerRule(n, parts) {
    const at = grid(0, 1, parts), w = at.map(onLine(n)), exact = (1 + 0.5 ** (n + 2)) / (1.5 * (n + 2));
    return { at, w, exact, rule: total(w.slice(1).map((v, i) => (v + w[i]) / 2)) / parts };
  }
  Book.figure("corner-rule", {
    alt: "Convex function of the stress along a line of a triangle with the straight lines between the corners. The lines lie above the function, and closer to it after a division",
    height: 400,
    controls: {
      parts: { label: "Parts of the line after the division", min: 1, max: 8, step: 1, value: 2 },
      n: { label: "Stress exponent [[$n]]", min: 1, max: 10, step: 1, value: 3 },
    },
    draw({ parts, n }, g) {
      const { at, w } = cornerRule(n, parts), f = onLine(n), fine = grid(0, 1, 200);
      const a = g.axes({
        x: { from: 0, to: 1, ticks: [[0, "corner 1"], [1, small(g) ? "2" : "corner 2"]], label: "place on the line" },
        y: { from: 0, to: 1.05, ticks: Book.ticks(0, 0.5, 1), label: "creep power per volume, relative to corner 2" },
        box: [64, 40, g.width - 34, 350],
      });
      a.area([...fine.map((x) => [x, f(x)]), ...at.map((x, i) => [x, w[i]]).toReversed()], { colour: "red", fade: 0.25 }).area([[0, 0], ...fine.map((x) => [x, f(x)]), [1, 0]], { colour: "blue" });
      a.line(at.map((x, i) => [x, w[i]]), { colour: "red", width: 2 }).curve(f, { colour: "blue", width: 3, points: 200 });
      at.forEach((x, i) => a.point(x, w[i], { colour: "red", size: 5 }));
    },
    legend: () => [
      ["line", "blue", "[[$powerdensity]] on the line, where the stress changes linearly from corner to corner"],
      ["line", "red", "straight lines between the values at the corners"],
      ["area", "blue", "exact integral of [[$powerdensity]]"],
      ["area", "red", "excess of the rule at the corners. It is never negative"],
    ],
    values: ({ parts, n }) => { const { exact, rule } = cornerRule(n, parts); return [[num(rule / exact), "integral by the rule at the corners over the exact integral, on this line"]]; },
    caption: () =>
      "Calculation with [[:e3]] for uniaxial stress on one side of a triangle, from −0.5 to 1 times the stress at corner 2. A straight line between two points of a convex function lies above it. In a triangle the plane through the three corner values does the same. So the sums in [[:e5]] are upper values of the integrals. The program cuts each triangle into 64, that is each side into eight parts.",
  });

  // ---------- open questions: contraction hindered in one direction ----------
  /** Equivalent stress under the axial stress 1 and the transverse stress y, with no stress in the third direction. */
  const equivalent = (y) => Math.sqrt(1 - y + y * y), WALLED = equivalent(0.5);
  /** Cross-section of the bar before and after the extension. `walls`: no strain along y. */
  function crossSection(g, x, y, size, walls) {
    const shrink = walls ? [0.24, 0] : [0.12, 0.12], [dx, dy] = shrink.map((v) => (v * size) / 2), middle = [x + size / 2, y + size / 2];
    if (walls)
      for (const [top, side] of [[y - 14, -1], [y + size, 1]]) {
        rect(g, x - 14, top, size + 28, 14, { colour: "none", fill: "soft", fade: 0.35 });
        for (const f of [0.25, 0.75]) g.arrow(x + f * size, side < 0 ? y + 4 : y + size - 4, x + f * size, side < 0 ? y - 26 : y + size + 26, { colour: "gold" });
      }
    rect(g, x + dx, y + dy, size - 2 * dx, size - 2 * dy, { fill: "blue", fade: 0.22 });
    rect(g, x, y, size, size, { colour: "soft", dash: "4 3" });
    for (const side of [-1, 1]) {
      g.arrow(middle[0] + side * (size / 2 + 22), middle[1], middle[0] + side * (size / 2 - dx + 2), middle[1], { colour: "red" });
      if (!walls) g.arrow(middle[0], middle[1] + side * (size / 2 + 22), middle[0], middle[1] + side * (size / 2 - dy + 2), { colour: "red" });
    }
    g.dot(...middle, { colour: "ink", size: 7, open: true }).dot(...middle, { colour: "ink", size: 2.5 }).text(middle[0] + 13, middle[1] + 5, "[[$sigma]]", { halo: false });
  }
  Book.figure("walled-bar", {
    alt: "Cross-section of a bar in tension with free contraction and between two walls, and the equivalent stress against the stress of the walls. It is lowest where the walls prevent the strain",
    height: (w) => (w < 640 ? 640 : 390),
    draw(_, g) {
      const narrow = small(g), size = narrow ? 104 : 120, top = narrow ? 86 : 110, xs = narrow ? [34, g.width - size - 34] : [34, 232];
      xs.forEach((x, i) => {
        crossSection(g, x, top, size, i === 1);
        g.text(x + size / 2, top - 50, i ? "held along *y*" : "free contraction", { at: "middle", bold: true });
      });
      g.text(xs[1] + 0.75 * size + 10, top - 20, "[[$sigma]]_{yy}");
      const [ox, oy] = narrow ? [g.width / 2 - 14, top + size + 52] : [180, top + size + 66];
      g.arrow(ox, oy, ox + 34, oy, { width: 1.5, head: 6 }).arrow(ox, oy, ox, oy - 34, { width: 1.5, head: 6 }).text(ox + 40, oy + 5, "*x*").text(ox - 4, oy - 40, "*y*", { at: "middle" });
      const a = g.axes({
        x: { from: -0.25, to: 1.25, ticks: Book.ticks(0, 0.5, 1), label: "stress along *y*, [[$sigma]]_{yy}/[[$sigma]]" },
        y: { from: 0.8, to: 1.2, ticks: [[0.8, "0.8"], [WALLED, "√3/2"], [1, "1"], [1.2, "1.2"]], label: "equivalent stress, relative to [[$sigma]]" },
        box: narrow ? [58, 370, g.width - 14, 590] : [458, 40, g.width - 14, 332],
      });
      a.line([[-0.25, WALLED], [0.5, WALLED], [0.5, 0.8]], { colour: "soft", dash: true, width: 1.5 }).curve(equivalent, { colour: "blue", width: 3 });
      a.point(0, 1, { colour: "red", open: true }).point(0.5, WALLED, { colour: "gold" });
      a.label(0, 1, "free contraction", { dx: 12, dy: -4 }).label(0.5, WALLED, "held along *y*", { dx: 12, dy: 20 });
    },
    legend: () => [
      ["dash", "soft", "section before the extension"],
      ["area", "blue", "section after it. The extension along the axis is the same in both bars"],
      ["arrow", "red", "contraction"],
      ["arrow", "gold", "stress [[$sigma]]_{yy} with which the walls hold the bar"],
      ["open", "ink", "tension [[$sigma]] along the axis *z*, normal to the section"],
      ["line", "blue", "equivalent stress for [[$sigma]]_{xx} = 0"],
      ["open", "red", "free contraction, [[$sigma]]_{yy} = 0"],
      ["dot", "gold", "no strain along *y*, [[$sigma]]_{yy} = [[$sigma]]/2: equation [[:e1]]"],
    ],
    values: () => [3, 10].map((n) => [num(WALLED ** (n + 1)), `creep power of the bar held along *y* over that with free contraction, [[$n]]\u00a0=\u00a0${n}`]),
    caption: () =>
      "Left or above: sketch of a bar without cracks, with contractions drawn much too large. At constant volume the section becomes smaller by the same share in both bars, but in the second one only along *x*. Right or below: calculation with the equivalent stress of von Mises. The walls give the bar the transverse stress at which the equivalent stress is lowest. The same load then causes less creep, so that the estimate for free contraction is too high at the start.",
  });

  /** Estimates of the least time for the bar of the example, in units of the creep power without cracks and with free contraction. */
  const CUT = 0.1, ENDS = [0, 0.2, 0.4], bar = (n, area) => (1 - CUT - area) ** -n;
  const wallFactor = (n) => WALLED ** (n + 1);
  function walledLife(n, kind) {
    const c = wallFactor(n), start = kind === "free" ? 1 : c, later = kind === "a" ? c : 1, u = ENDS.map((x, i) => (i ? later * bar(n, x) : start)), slope = [0, 1].map((i) => (u[i + 1] - u[i]) / 0.2);
    return { u, slope, time: total(slope.map((p) => 0.2 * p ** -Q)) };
  }
  const CASES = [["free", "ink", "4 4"], ["b", "red", ""], ["a", "blue", ""]];
  Book.figure("walled-estimates", {
    alt: "Estimates of the creep power against grown area for free contraction and for both cases of hindered contraction",
    height: 410,
    controls: { n: { label: "Stress exponent [[$n]]", min: 2, max: 8, step: 1, value: 3 } },
    draw({ n }, g) {
      const top = bar(n, 0.4), a = g.axes({
        x: { from: 0, to: 0.42, ticks: Book.ticks(0, 0.1, 0.2, 0.3, 0.4), label: "grown area [[$grownarea]]/[[$section]]" },
        y: { from: 0, to: 1.08, ticks: Book.ticks(0, 0.5, 1), label: "creep power/[[$estimate]]([[$section]] − [[$initialarea]] − [[$grownarea]]_{2})" },
      });
      for (const factor of [1, wallFactor(n)]) a.curve((x) => (factor * bar(n, x)) / top, { to: 0.4, colour: "soft", width: 1.5 });
      for (const [kind, colour, dash] of CASES) {
        const { u } = walledLife(n, kind);
        a.line(ENDS.map((x, i) => [x, u[i] / top]), { colour, width: kind === "free" ? 2 : 3, dash });
        ENDS.forEach((x, i) => a.point(x, u[i] / top, { colour, size: kind === "free" ? 7 : 5, open: kind === "free" }));
      }
      a.label(0.4, 1, "(b)", { dx: -12, dy: 2, at: "end" }).label(0.4, wallFactor(n), "(a)", { dx: 2, dy: n > 5 ? -12 : 24 });
    },
    legend: () => [
      ["line", "blue", "case (a), no motion strains the bar along *y*: all estimates have the factor *c*"],
      ["line", "red", "case (b), such motions are possible: only the estimate at the start has the factor *c*"],
      ["dash", "ink", "free contraction, Theorem 4. At the start it is too high for the held bar"],
      ["line", "soft", "upper estimates for every grown area, with and without the factor *c*"],
    ],
    values: ({ n }) => { const free = walledLife(n, "free").time; return [[num(wallFactor(n)), "factor *c*"], [num(walledLife(n, "a").time / free), "least time in case (a) over that for free contraction"], [num(walledLife(n, "b").time / free), "least time in case (b) over that for free contraction"]]; },
    caption: () =>
      "Calculation with [[:e2]] and [[:e3]] for the bar of the example below: [[$initialarea]] = 0.1 [[$section]], growth by 0.4 [[$section]] in two steps, [[$growthexponent]] = 0.85. Each estimate at the start is that of the bar without cracks. It lies below the grey line of its own case, which counts the cracks at the start. The constants of the growth law are the same in all cases. For a real bar they are not, as the text on the least time says. In case (b) the first step is steeper than with free contraction, and the least time is shorter.",
  });

  // ---------- open questions: blocks of load ----------
  /** Blocks of the length `long` with the load factors 1 and `other` in turn. `rate` gives the life fraction per time at a load factor, `cost` what each
   * change adds. Returns the corners of the sum of life fractions up to the value 1, and the time at which it is reached. Times in units of the
   * least time at the reference load. */
  function lifeSum({ long, other, rate, cost = () => 0, most = 400 }) {
    const corners = [];
    let time = 0, used = 0;
    for (let i = 0; i < most; i++) {
      const load = i % 2 ? other : 1, r = rate(load);
      corners.push([time, used, i], [time, used + cost(load), i]);
      used += cost(load);
      if (used >= 1) return { corners, end: time };
      if (used + r * long >= 1) {
        const end = time + (1 - used) / r;
        corners.push([end, 1, i]);
        return { corners, end };
      }
      time += long;
      used += r * long;
      corners.push([time, used, i]);
    }
    return { corners, end: NaN };
  }
  const LONG = 0.12, lifeRate = (n, q = Q) => (load) => load ** ((n + 1) * q);
  Book.figure("load-blocks", {
    alt: "Load factor against time in blocks, and the sum of life fractions, which reaches 1 at the least time",
    height: (w) => (w < 640 ? 560 : 520),
    controls: {
      other: { label: "Load factor *λ*_{2} of every second block", min: 0.7, max: 1.3, step: 0.05, value: 1.2 },
      n: { label: "Stress exponent [[$n]]", min: 3, max: 10, step: 1, value: 5 },
    },
    draw({ other, n }, g) {
      const rate = lifeRate(n), { corners, end } = lifeSum({ long: LONG, other, rate }), far = 2, x = { from: 0, to: far, ticks: Book.ticks(0, 0.5, 1, 1.5, 2) };
      const a = g.axes({ x: { ...x, label: "time [[$t]]/[[$leasttime]]" }, y: { from: 0, to: 1.4, ticks: Book.ticks(0, 1), label: "load factor *λ*([[$t]])" }, box: [54, 40, g.width - 14, 150] });
      const b = g.axes({ x: { ...x, label: "time [[$t]]/[[$leasttime]]" }, y: { from: 0, to: 1.1, ticks: Book.ticks(0, 0.5, 1), label: "sum of the life fractions [[$t]]_{i}/[[$growthtime]]_{i}" }, box: [54, 250, g.width - 14, g.height - 50] });
      for (let i = 0; i * LONG < far; i++) {
        const [from, to, load] = [i * LONG, Math.min(far, (i + 1) * LONG), i % 2 ? other : 1];
        a.area([[from, 0], [from, load], [to, load], [to, 0]], { colour: i % 2 ? "red" : "blue", fade: from < end ? 0.4 : 0.12 }).line([[from, load], [to, load]], { colour: i % 2 ? "red" : "blue", width: 2.5, fade: from < end ? 1 : 0.35 });
      }
      a.line([[end, 0], [end, 1.4]], { colour: "ink", width: 1.5 });
      b.line([[0, 0], [1, 1]], { colour: "soft", dash: true, width: 1.5 }).across(1, { colour: "ink" });
      for (let i = 0; i <= corners.at(-1)[2]; i++) b.line(corners.filter((c) => c[2] === i), { colour: i % 2 ? "red" : "blue", width: 3 });
      b.line([[end, 0], [end, 1]], { colour: "ink", width: 1.5 }).point(end, 1, { colour: "ink" });
      b.label(end, 0, "least time", { dx: end > 1.5 ? -8 : 8, dy: -10, at: end > 1.5 ? "end" : "start" });
    },
    legend: () => [
      ["line", "blue", "blocks at the reference load, *λ* = 1"],
      ["line", "red", "blocks at the load factor *λ*_{2}"],
      ["dash", "soft", "constant reference load: the sum is 1 at [[$leasttime]]"],
      ["dot", "ink", "the sum of [[:e10]] is 1. With steady creep in every block the cracks cannot have grown by [[$grownarea]]_{[[$steps]]} before this time"],
      ["area", "soft", "pale blocks: after the least time"],
    ],
    values: ({ other, n }) => [[num(lifeRate(n)(other)), "life fraction per time at *λ*_{2}, relative to the reference load: *λ*_{2}^{([[$n]]+1)[[$growthexponent]]}"], [num(lifeSum({ long: LONG, other, rate: lifeRate(n) }).end), "least time over [[$leasttime]]"]],
    caption: () =>
      `Calculation with [[:e10]] for [[$growthexponent]] = 0.85 and blocks of equal length, 0.12 [[$leasttime]]. The load history is assumed. The slope of each part of the second graph is [[$leasttime]]/[[$growthtime]]_{i}. For [[$n]] = 5 an increase of the load by 10 % makes it ${num(lifeRate(5)(1.1))} times as steep. The stress is that of steady creep in each block from its start. With the redistribution times of [[:e11]] the least time is shorter.`,
  });

  /** Integral of the factor of early creep over a block, equation e9 of the section on early creep, in units of the time at steady creep. */
  const EARLY = 0.7, FIVE = 5, early = (time, red) => { const m = 1 / (1 - EARLY); return red > 0 ? red * Math.expm1(m * Math.log1p(time / red)) ** (1 / m) : time; };
  const redistribution = (red) => (load) => red * load ** (1 - FIVE); // elastic strain over the rate of secondary creep, both for a stress in proportion to the load
  function blocksWithRedistribution({ count, red, other = 1.1 }) {
    const long = 1 / count, rate = lifeRate(FIVE, EARLY), cost = (load) => rate(load) * redistribution(red)(load), bound = lifeSum({ long, other, rate, cost }), without = lifeSum({ long, other, rate });
    const curve = [];
    let used = 0;
    for (let i = 0; i < 400 && used < 1; i++) {
      const load = i % 2 ? other : 1;
      for (const f of grid(0, 1, 24)) curve.push([(i + f ** 3) * long, used + rate(load) * early(f ** 3 * long, redistribution(red)(load))]);
      used = curve.at(-1)[1];
    }
    const over = curve.findIndex((c) => c[1] >= 1), [p, q] = [curve[over - 1], curve[over]], end = p[0] + ((1 - p[1]) * (q[0] - p[0])) / (q[1] - p[1]);
    return { bound, without, curve: [...curve.slice(0, over), [end, 1]], end };
  }
  Book.figure("block-redistribution", {
    alt: "Sum of life fractions against time in blocks of load. Each change of the load adds a step, and the sum reaches 1 earlier",
    height: 430,
    controls: {
      count: { label: "Blocks of load in the time [[$leasttime]]", min: 1, max: 20, step: 1, value: 5 },
      red: { label: "Redistribution time at the reference load over [[$leasttime]]", min: 0.01, max: 0.1, step: 0.01, value: 0.05 },
    },
    draw(v, g) {
      const { bound, without, curve, end } = blocksWithRedistribution(v), a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.25, 0.5, 0.75, 1), label: "time [[$t]]/[[$leasttime]]" }, y: { from: 0, to: 1.1, ticks: Book.ticks(0, 0.5, 1), label: "sum of the life fractions" } });
      a.across(1, { colour: "ink" });
      a.line(without.corners, { colour: "soft", dash: true, width: 2 }).line(curve, { colour: "red", width: 2.5 }).line(bound.corners.map(([x, y]) => [x, Math.min(1, y)]), { colour: "blue", width: 3 });
      a.point(without.end, 1, { colour: "soft", open: true }).point(end, 1, { colour: "red", size: 9, open: true }).point(bound.end, 1, { colour: "blue", size: 5 });
    },
    legend: () => [
      ["line", "blue", "left side of [[:e11]]: each block adds [[$t]]_{i}/[[$growthtime]]_{i}, and each change of the load [[$t]]_{red,i}/[[$growthtime]]_{i} at once"],
      ["line", "red", "integral of the factor [[$speedfactor]], divided by [[$leasttime]], with the value [[early-creep:e9]] of [[early-creep]] in each block"],
      ["dash", "soft", "without redistribution, [[:e10]]"],
      ["dot", "blue", "least time by [[:e11]]"],
      ["open", "red", "least time by the integral"],
      ["open", "soft", "least time without redistribution"],
    ],
    values: (v) => { const { bound, without, end } = blocksWithRedistribution(v); return [[num(bound.end), "least time over [[$leasttime]] by [[:e11]]"], [num(end), "the same by the integral"], [num(without.end), "the same without redistribution"]]; },
    caption: () =>
      "Calculation for [[$n]] = 5 and [[$growthexponent]] = 0.7 with the load factors 1 and 1.1 in turn and blocks of equal length. The load history is assumed. The redistribution time is taken in proportion to *λ*_{i}^{1−[[$n]]}, which is the rule [[early-creep:e6]] of [[early-creep]] for a constant reference stress in proportion to the load. The first loading counts as the first change. That each change acts at most like a first loading is the assumption of this section. With short blocks a large part of the sum comes from the changes of the load.",
  });

  // ---------- open questions: increase of the load before steady creep ----------
  /** C(t) after the increase over that after the first loading, for the body with K = 0. */
  const HIGHER = (time) => { const i = DATA.increase.time.indexOf(time), [first, later] = DATA.increase.values[0]; return later[i] / first[i]; };
  const TRACTIONS = [(t) => 2 * Math.sin(1.5 * t) + 1.5 * Math.sin(2.5 * t), (t) => Math.sin(0.5 * t)];
  Book.figure("load-increase", {
    alt: "Crack tip parameter against time after a first loading and after an increase of the load, for two bodies. In the first body the increase gives the higher values",
    height: (w) => (w < 640 ? 920 : 500),
    draw(_, g) {
      const narrow = small(g), { time, values } = DATA.increase, below = two(g, { top: 200, bottom: 440, first: 380, second: 860 });
      below.forEach((box, k) => {
        if (narrow) box = k ? [54, 650, box[2], 860] : box;
        const r = 62, cx = (box[0] + box[2]) / 2, cy = box[1] - 58, size = 12, tractions = TRACTIONS[k];
        path(g, `M${cx - r} ${cy}A${r} ${r} 0 0 1 ${cx + r} ${cy}Z`, { fill: "wash" });
        line(g, cx - r, cy, cx, cy, { colour: "red", width: 5 });
        for (const t of grid(0.06, Math.PI - 0.06, 24)) {
          const length = size * tractions(t), at = (d) => [cx + d * Math.cos(t), cy - d * Math.sin(t)];
          line(g, ...at(r), ...at(r + length), { colour: length > 0 ? "gold" : "violet", width: 2.5 });
        }
        g.dot(cx, cy, { colour: "red", size: 4 }).text(box[0] - 46, box[1] - 148, k ? "load with [[$K]] above zero" : "load with [[$K]] = 0", { bold: true });
        const a = g.axes({
          x: { from: 0.01, to: 3, log: true, ticks: Book.ticks(0.01, 0.1, 1), label: "time after the last change [[$t]]/[[$t]]_{0}" },
          y: { from: k ? 5 : 0.01, to: k ? 100 : 0.2, log: true, ticks: k ? Book.ticks(5, 10, 20, 50, 100) : Book.ticks(0.01, 0.02, 0.05, 0.1, 0.2), label: "[[$Ct]]/*C*_{0}" },
          box,
        });
        a.across(values[k][0].at(-1), { colour: "soft" });
        values[k].forEach((list, i) => {
          const colour = i ? "red" : "blue";
          a.line(time.map((t, j) => [t, list[j]]), { colour, width: 3, dash: i ? "7 4" : "" });
          list.forEach((v, j) => a.point(time[j], v, { colour, size: 4, open: i === 1 }));
        });
      });
    },
    legend: () => [
      ["dot", "blue", "first loading to the whole load"],
      ["open", "red", "increase from 0.9 times to the whole load after creep for the time 2 [[$t]]_{0}"],
      ["dash", "soft", "value at 3 [[$t]]_{0}, close to [[$Cstar]]"],
      ["line", "red", "crack in the half disc, with the tip at the centre"],
      ["line", "gold", "traction [[:e12]] on the rim, positive"],
      ["line", "violet", "traction on the rim, negative"],
    ],
    caption: () =>
      `Calculation (data/life-ideas-extract.py with open-load-increase.py), the two bodies and histories of the table above at more times. [[$Ct]] is the mean over the radii 0.003 to 0.01. The length of a line on the rim is in proportion to the shear traction, with the same scale for both bodies. The traction acts normal to the page. Left or above: after the first loading [[$Ct]] rises. The increase of the load gives the higher values at all times drawn up to 0.5 [[$t]]_{0}, where they are still ${num(100 * (HIGHER(0.5) - 1), 0)} % higher. At [[$t]]_{0} they are not higher. This body does not fulfil the condition of the conjecture. Right or below: [[$Ct]] falls after the first loading. Up to 0.5 [[$t]]_{0} the values after the increase are lower. Later the two values agree within 0.02 %.`,
  });

  if (typeof module !== "undefined") module.exports = { WAYS, wayAt, limitLoad, HIGHER, rise, tip, pathTime, meanOfFronts, balance, stepError, threeBars, onContour, STATES, stateAt, estimates, cornerRule, along, equivalent, wallFactor, walledLife, lifeSum, lifeRate, early, blocksWithRedistribution, TRACTIONS };
}
