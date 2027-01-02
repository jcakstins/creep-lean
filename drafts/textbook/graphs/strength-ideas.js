// Pictures of the ideas behind the statements of [[strength-evolution]], [[state-equation]], [[rupture-time-scale]], [[common-factor]],
// [[rupture-data]] and [[open-states]]. Every curve is calculated here from the equations of the page that shows it.
{
  const { num, ticks, decades, range } = Book, { GAS, KELVIN } = Book.data("constants");
  const { exp, log, cbrt } = Math;
  const SHARED = " "; // the name of a time axis that stands below the lowest of several panels

  /** Boxes of panels that stand side by side on a screen and below each other on a phone. */
  const beside = (g, height) => {
    const middle = g.width / 2, right = g.width - 14;
    return g.width < 560 ? [[54, 34, right, height - 50], [54, height + 54, right, 2 * height - 30]] : [[54, 34, middle - 26, height - 50], [middle + 54, 34, right, height - 50]];
  };
  const besideHeight = (height) => (width) => (width < 560 ? 2 * height + 20 : height);
  const RIM = 9, LEAST = 7; // pixels: from the centre of a point to its rim, and the shortest arrow
  /** An arrow along one axis, from `from` to `to` in pixels. `put` places it. Where a point stands at an end, it stops at the rim. Too short for that, it stands beside the points. */
  const along = (from, to, { rim = 0, foot = 0, side = 13 }, put) => {
    const size = Math.abs(to - from), way = Math.sign(to - from), beside = rim + foot > 0 && size - rim - foot < 10, ends = beside ? [from, to] : [from + way * foot, to - way * rim];
    if (size >= LEAST) put(...ends, beside ? side : 0, Math.min(8, Math.abs(ends[1] - ends[0])));
  };
  const rise = (g, a, x, from, to, colour, rims = {}) => along(a.Y(from), a.Y(to), rims, (y1, y2, side, head) => g.arrow(a.X(x) + side, y1, a.X(x) + side, y2, { colour, width: 2.5, head }));
  const run = (g, a, y, from, to, colour, rims = {}) => along(a.X(from), a.X(to), rims, (x1, x2, side, head) => g.arrow(x1, a.Y(y) - side, x2, a.Y(y) - side, { colour, width: 2.5, head }));
  /** Whether `rise` draws an arrow: from and to on an axis { from, to, log } of the height `tall` in pixels. The legend asks it. */
  const risen = (axis, tall, from, to) => { const f = axis.log ? log : (v) => v; return (Math.abs(f(to) - f(from)) / (f(axis.to) - f(axis.from))) * tall >= LEAST; };
  /** Entries of a legend for arrows that are drawn, and the words for one that is too short. */
  const only = (...items) => items.filter(([drawn]) => drawn).map(([, item]) => item);
  const short = (size, drawn, what) => (!drawn && Math.abs(size) > 1e-9 ? ` The arrow for ${what} is left out here, because it would be too short.` : "");
  /** A function that keeps its results, so that a page calculates only what it draws. */
  const once = (f) => { const known = new Map(); return (k) => { if (!known.has(k)) known.set(k, f(k)); return known.get(k); }; };
  const signed = (v, d) => (v > 0 ? "+" : "") + num(Math.abs(v) < 0.5 * 10 ** -d ? 0 : v, d);

  // --- [[strength-evolution]] ----------------------------------------------------------------------------------

  // Creep strain in proportion to the power 5 of the stress and the power 1/2 of the time. The stresses are 1 and 1.1.
  const LAW = { stress: 5, time: 0.5, ratio: 1.1 };
  /** Creep after a change of the stress at the time `at`: the curves of the two stresses, and the strain by the two laws. */
  function changedStress(at, up) {
    const size = (stress) => stress ** LAW.stress, [before, after] = (up ? [1, LAW.ratio] : [LAW.ratio, 1]).map(size);
    const creep = (factor) => (t) => factor * t ** LAW.time, reached = creep(before)(at), equal = (reached / after) ** (1 / LAW.time);
    return {
      before: creep(before), after: creep(after), reached,
      equal, // time at which the curve of the new stress has the creep strain reached so far
      strainLaw: (t) => creep(after)(t - at + equal),
      timeLaw: (t) => reached + creep(after)(t) - creep(after)(at),
      jumps: [(after / before) ** (1 / LAW.time), after / before], // creep rate after the change divided by that before
    };
  }
  Book.figure("hardening-laws", {
    alt: "Creep strain against time before and after a change of the stress, by strain hardening and by time hardening", height: 420,
    controls: { at: { label: "Time of the change, [[$t]]^{*}/[[$t]]_{0}", min: 0.5, max: 3.5, step: 0.1, value: 2 } },
    choices: { way: { label: "Change of the stress", options: [["up", "stress increases"], ["down", "stress decreases"]] } },
    draw({ at, way }, g) {
      const a = g.axes({ x: { from: 0, to: 10, ticks: ticks(0, 2, 4, 6, 8, 10), label: "time [[$t]]/[[$t]]_{0}" }, y: { from: 0, to: 5.5, ticks: ticks(0, 1, 2, 3, 4, 5), label: "creep strain [[$strain]]/*ε*_{0}" } });
      const c = changedStress(at, way === "up");
      a.curve(c.before, { colour: "soft", width: 1.5 }); a.curve(c.after, { colour: "soft", width: 1.5 });
      a.label(10, c.before(10), way === "up" ? "[[$sigma]]_{1}" : "[[$sigma]]_{2}", { at: "end", dy: way === "up" ? 20 : -10 }); a.label(10, c.after(10), way === "up" ? "[[$sigma]]_{2}" : "[[$sigma]]_{1}", { at: "end", dy: way === "up" ? -10 : 20 });
      a.curve(c.strainLaw, { colour: "red", width: 3, from: at }); a.curve(c.timeLaw, { colour: "gold", width: 3, from: at }); a.curve(c.before, { colour: "blue", width: 3.5, to: at });
      a.line([[at, c.reached], [c.equal, c.reached]], { colour: "red", dash: true, width: 1.8 }); a.line([[at, c.reached], [at, c.after(at)]], { colour: "gold", dash: true, width: 1.8 });
      a.point(c.equal, c.reached, { colour: "red", open: true, size: 5 }); a.point(at, c.after(at), { colour: "gold", open: true, size: 5 }); a.point(at, c.reached, { colour: "blue" });
    },
    legend: () => [["line", "blue", "creep before the change"], ["dot", "blue", "state at the time of the change"], ["line", "red", "after it, strain hardening"], ["line", "gold", "after it, time hardening"], ["line", "soft", "creep at each of the two stresses from the start"], ["open", "red", "same creep strain on the curve of the new stress: strain hardening continues with the slope of this point"], ["open", "gold", "same time on the curve of the new stress: time hardening continues with the slope of this point"], ["dash", "soft", "from the state to these two points, in their colours"]],
    values: ({ at, way }) => changedStress(at, way === "up").jumps.map((v, i) => [num(v, 2), `creep rate just after the change divided by that just before, ${i ? "time" : "strain"} hardening`]),
    caption: () => "Calculated for the assumed law [[$strain]] = *ε*_{0} ([[$sigma]]/[[$sigma]]_{1})^{5} ([[$t]]/[[$t]]_{0})^{1/2} at constant stress, with [[$sigma]]_{2} = 1.1 [[$sigma]]_{1}. At the time [[$t]]^{*} the stress changes from one value to the other. Both laws describe the same two creep curves, and they give different strains after the change. The strain hardening curve is the curve of the new stress moved along the time. The time hardening curve is the same curve moved along the strain."
  });

  // --- [[state-equation]] --------------------------------------------------------------------------------------

  // Example of the equation of state: ln rate = 10 x - X and dX/dt = a + 5 x - X, with x = ln(stress) and the time constant as the unit of time.
  const EXPONENT = 10, ADAPTED = 5;
  const lnRate = (x, X) => EXPONENT * x - X, change = (x, X, a = 0) => a + ADAPTED * x - X;

  /** State after a step of ln(stress) from 0 to x at the time 1. Before the step the state is adapted to the stress. */
  const afterStep = (x, t) => (t < 1 ? 0 : ADAPTED * x * (1 - exp(1 - t)));
  const OUTPUT = { from: 0.15, to: 6, log: true }, LATE = 5.2, steps = (s) => [EXPONENT * log(s), lnRate(log(s), afterStep(log(s), LATE))]; // ln of the creep rate just after the step, and later
  const shown = (s) => { const [jump, later] = steps(s).map(exp); return [risen(OUTPUT, 128, 1, jump), risen(OUTPUT, 128, jump, later)]; };
  Book.figure("state-step", {
    alt: "A step of the stress, the slow change of the state and the creep rate that follows from both", height: 560,
    controls: { s: { label: "Stress after the step, [[$sigma]]_{2}/[[$sigma]]_{1}", min: 0.85, max: 1.15, step: 0.01, value: 1.1 } },
    draw({ s }, g) {
      const x = log(s), right = g.width - 14, time = { from: 0, to: 6, ticks: ticks(0, 1, 2, 3, 4, 5, 6) }, state = (t) => afterStep(x, t), rate = (t) => exp(lnRate(t < 1 ? 0 : x, state(t)));
      const input = g.axes({ box: [54, 34, right, 124], x: { ...time, label: SHARED }, y: { from: 0.8, to: 1.2, ticks: ticks(0.8, 1, 1.2), label: "input: stress [[$sigma]]/[[$sigma]]_{1}" } });
      const inside = g.axes({ box: [54, 198, right, 308], x: { ...time, label: SHARED }, y: { from: -1, to: 1, ticks: ticks(-1, 0, 1), label: "state [[$state]]" } });
      const output = g.axes({ box: [54, 382, right, 510], x: { ...time, label: "time [[$t]]/[[$t]]_{0}" }, y: { ...OUTPUT, ticks: ticks(0.2, 0.5, 1, 2, 5), label: "output: creep rate [[$rate]]/[[$rate]]_{1}" } });
      input.line([[0, 1], [1, 1], [1, s], [6, s]], { colour: "blue", width: 3 });
      inside.across(ADAPTED * x, { colour: "soft" }); inside.curve(state, { colour: "gold", width: 3 }); inside.label(6, ADAPTED * x, "adapted to [[$sigma]]_{2}", { at: "end", dy: -10 });
      output.line([[0, 1], [1, 1]], { colour: "red", width: 3 }); output.curve(rate, { colour: "red", width: 3, from: 1 }); output.line([[1, exp(EXPONENT * x)], [6, exp(EXPONENT * x)]], { colour: "ink", dash: true, width: 1.5 });
      rise(g, output, 1, 1, exp(EXPONENT * x), "ink");
      rise(g, output, LATE, exp(EXPONENT * x), rate(LATE), "gold");
    },
    legend: ({ s }) => [["line", "blue", "stress, chosen from outside"], ["line", "gold", "state, which follows the stress with a delay"], ["line", "red", "creep rate, a function of the present stress and the present state"], ...only([shown(s)[0], ["arrow", "ink", "jump at constant state: [[$rapidexponent]] times the change of ln [[$sigma]]"]], [shown(s)[1], ["arrow", "gold", "effect of the change of the state"]]), ["dash", "ink", "creep rate if the state did not change"], ["dash", "soft", "value at which the state no longer changes"]],
    values: ({ s }) => [[num(s ** EXPONENT, 2), "creep rate just after the step, [[$rate]]/[[$rate]]_{1}"], [num(s ** (EXPONENT - ADAPTED), 2), "creep rate after a long time, [[$rate]]/[[$rate]]_{1}"]],
    caption: ({ s }) => "Calculated with the assumed functions [[$ratelaw]] = 10 ln([[$sigma]]/[[$sigma]]_{1}) − [[$state]] and [[$statelaw]] = [5 ln([[$sigma]]/[[$sigma]]_{1}) − [[$state]]]/[[$t]]_{0} in equations [[:e1]], at constant temperature. The stress acts on the creep rate in two ways: at once through [[$ratelaw]], and with a delay through the state. At the jump, ln [[$rate]] changes by [[$rapidexponent]] = 10 of equation [[:e2]] times the change of ln [[$sigma]]." + short(s - 1, shown(s)[0], "the jump") + short(s - 1, shown(s)[1], "the effect of the change of the state")
  });

  // A test with a stress that decreases and increases again. The state starts at 0 and hardens towards 2 + 5 x.
  const wave = (t) => -0.12 * Math.sin((Math.PI * t) / 6), slopeOfWave = (t) => -0.02 * Math.PI * Math.cos((Math.PI * t) / 6), HARDEST = 2;
  const TIMES = range(0, 600).map((i) => i / 100), STATES = Book.solve((t, [X]) => [change(wave(t), X, HARDEST)], [0], TIMES).map(([X]) => X);
  /** The test and the creep test that branches off at the time t: state, and the three rates of ln rate in Theorem 1. */
  function branch(t) {
    const X = STATES[Math.round(100 * t)], x = wave(t), goal = HARDEST + ADAPTED * x;
    return { X, x, y: lnRate(x, X), stress: EXPONENT * slopeOfWave(t), creep: -change(x, X, HARDEST), held: (u) => lnRate(x, goal + (X - goal) * exp(t - u)) };
  }
  const LOW = { from: -3.5, to: 0.3 }, LENGTH = 1.2, parted = (t) => risen(LOW, 270, 0, LENGTH * branch(t).stress);
  Book.figure("state-branch", {
    alt: "A test with changing stress and the creep test that branches off from it at constant stress", height: 560,
    controls: { t: { label: "Time at which the creep test branches off, [[$t]]/[[$t]]_{0}", min: 0.2, max: 4.6, step: 0.1, value: 1.2 } },
    draw({ t }, g) {
      const right = g.width - 14, time = { from: 0, to: 6, ticks: ticks(0, 1, 2, 3, 4, 5, 6) }, b = branch(t), length = LENGTH, end = t + length;
      const top = g.axes({ box: [54, 34, right, 164], x: { ...time, label: SHARED }, y: { from: 0.86, to: 1.02, ticks: [[0.88, "0.88"], [0.92, "0.92"], [0.96, "0.96"], [1, "1.00"]], label: "stress [[$sigma]]/[[$sigma]]_{0}" } });
      const low = g.axes({ box: [54, 240, right, 510], x: { ...time, label: "time [[$t]]/[[$t]]_{0}" }, y: { ...LOW, ticks: ticks(-3, -2, -1, 0), label: "ln([[$rate]]/[[$rate]]_{0})" } });
      top.curve((u) => exp(wave(u)), { colour: "blue", width: 3 }); top.line([[t, exp(b.x)], [6, exp(b.x)]], { colour: "red", width: 3 }); top.point(t, exp(b.x), { colour: "ink" });
      low.line(TIMES.map((u, i) => [u, lnRate(wave(u), STATES[i])]), { colour: "blue", width: 3 }); low.curve(b.held, { colour: "red", width: 3, from: t });
      const creep = b.y + b.creep * length, test = creep + b.stress * length;
      low.line([[t, b.y], [end, creep]], { colour: "red", dash: true, width: 1.6 }); low.line([[t, b.y], [end, test]], { colour: "blue", dash: true, width: 1.6 });
      rise(g, low, end, creep, test, "ink");
      low.point(t, b.y, { colour: "ink" });
    },
    legend: ({ t }) => [["line", "blue", "test with changing stress"], ["line", "red", "creep test from the same state, stress constant from there on"], ["dot", "ink", "same stress, same state, same creep rate"], ["dash", "blue", "slope of the test at this point"], ["dash", "red", "slope of the creep test at this point"], ...only([parted(t), ["arrow", "ink", `difference of the two slopes times ${LENGTH} [[$t]]_{0}: term of the stress`]])],
    values: ({ t }) => { const b = branch(t); return [[signed(b.stress, 2), "term of the stress, [[$rapidexponent]] d ln [[$sigma]]/d[[$t]]"], [signed(b.creep, 2), "(d ln [[$rate]]/d[[$t]])_{c}, slope of the creep test"], [signed(b.stress + b.creep, 2), "d ln [[$rate]]/d[[$t]], slope of the test, equation [[:e3]]"]]; },
    caption: ({ t }) => "Calculated at constant temperature, so that the second term of equation [[:e3]] is zero, with the assumed functions [[$ratelaw]] = 10 ln([[$sigma]]/[[$sigma]]_{0}) − [[$state]] and [[$statelaw]] = [2 + 5 ln([[$sigma]]/[[$sigma]]_{0}) − [[$state]]]/[[$t]]_{0}. The values are in units of 1/[[$t]]_{0}. At the branch both tests have the same state, and the state changes at the same rate in both. Their slopes differ only by the term of the stress." + short(branch(t).stress, parted(t), "the term of the stress")
  });

  // Hardening with the creep strain: ln rate = 10 ln(stress) - X with X = 1.5 [1 - exp(-strain/0.25 %)], slope -600 at the start.
  const hardened = (percent) => 1.5 * (1 - exp(-percent / 0.25));
  Book.figure("constant-rate-triangle", {
    alt: "Creep rate against stress with a creep test and a test at constant creep rate between lines of constant state", height: 440,
    controls: { e: { label: "Creep strain [[$strain]] in both tests, %", min: 0, max: 0.5, step: 0.01, value: 0.15 } },
    draw({ e }, g) {
      const a = g.axes({ x: { from: 0.97, to: 1.2, log: true, ticks: ticks(1, 1.05, 1.1, 1.15, 1.2), label: "stress [[$sigma]]/[[$sigma]]_{0}" }, y: { from: 0.2, to: 1.6, log: true, ticks: ticks(0.2, 0.3, 0.5, 0.7, 1, 1.5), label: "creep rate [[$rate]]/[[$rate]]_{0}" } });
      const X = hardened(e), stress = exp(X / EXPONENT), line = (state, style) => a.curve((s) => exp(EXPONENT * log(s) - state), style);
      for (const percent of [0, 0.05, 0.1, 0.2, 0.3, 0.5]) line(hardened(percent), { colour: "soft", width: 1, fade: 0.7 });
      if (e) a.area([[1, 1], [stress, 1], [1, exp(-X)]], { colour: "violet", fade: 0.16 });
      line(X, { colour: "violet", width: 2.5 });
      run(g, a, 1, 1, stress, "blue", { rim: RIM, foot: RIM }); rise(g, a, 1, 1, exp(-X), "red", { rim: RIM, foot: RIM, side: -13 }); a.point(1, 1, { colour: "ink" }); a.point(stress, 1, { colour: "blue" }); a.point(1, exp(-X), { colour: "red" });
      if (X > 0.5) { a.label(exp(X / EXPONENT / 2), 1, "Δ ln [[$sigma]]", { at: "middle", dy: -12 }); a.label(1, exp(-X / 2), "−Δ ln [[$rate]]", { dx: 9, dy: -4 }); }
    },
    legend: ({ e }) => [["dot", "ink", "common start"], ...only([e, ["arrow", "blue", "test at constant creep rate: the stress rises"]], [e, ["arrow", "red", "creep test at constant stress: the creep rate falls"]]), ["dot", "blue", "test at constant creep rate, at the chosen strain"], ["dot", "red", "creep test, at the chosen strain"], ["line", "violet", "constant state at the chosen strain, slope [[$rapidexponent]] = 10"], ...only([e, ["area", "violet", "triangle of the two changes at equal strain"]]), ["line", "soft", "constant state at 0, 0.05, 0.1, 0.2, 0.3 and 0.5 % of creep strain"]],
    values: ({ e }) => { const X = hardened(e); return [[num(X / EXPONENT, 3), "increase of ln [[$sigma]] at constant creep rate"], [num(X, 2), "decrease of ln [[$rate]] in creep"], [X ? num(EXPONENT, 1) : "–", "second value divided by the first: [[$rapidexponent]]"]]; },
    caption: () => "Calculated for [[$rate]] proportional to [[$sigma]]^{10} exp(−[[$state]]) with a state that depends on the creep strain only, here assumed as [[$state]] = 1.5 [1 − exp(−[[$strain]]/0.25 %)]. At equal creep strain both tests are in the same state and lie on one line of constant state. The two arrows are the sides of a triangle with the slope [[$rapidexponent]]. This is equation [[:e7]], which is for small changes. It holds for the whole arrows here, because the exponent is constant and the state depends on the strain only."
  });

  /** Example of [[state-equation]]: ln rate = x^3 - t. The creep rate is constant for x = t^(1/3). */
  Book.figure("cube-root", {
    alt: "Lines of constant state with a horizontal tangent, and the stress of the test at constant creep rate against time", height: besideHeight(400),
    controls: { t: { label: "Time [[$t]]/[[$t]]_{0}", min: -0.8, max: 0.8, step: 0.05, value: 0 } },
    draw({ t }, g) {
      const [first, second] = beside(g, 400), x = cbrt(t), stress = { from: -1, to: 1, ticks: ticks(-1, -0.5, 0, 0.5, 1) };
      const plane = g.axes({ box: first, x: { ...stress, label: "logarithm of the stress [[$logstress]]" }, y: { from: -1, to: 1, ticks: ticks(-1, -0.5, 0, 0.5, 1), label: "ln([[$rate]]/[[$rate]]_{0})" } });
      for (const state of [-0.8, -0.4, 0.4, 0.8]) plane.curve((u) => u ** 3 - state, { colour: "soft", width: 1 });
      plane.across(0, { colour: "blue", dash: false, width: 2.5 }); plane.curve((u) => u ** 3 - t, { colour: "violet", width: 2.5 }); plane.point(x, 0, { colour: "ink" });
      const history = g.axes({ box: second, x: { from: -1, to: 1, ticks: ticks(-1, -0.5, 0, 0.5, 1), label: "time [[$t]]/[[$t]]_{0}" }, y: { ...stress, label: "logarithm of the stress [[$logstress]]" } });
      history.up(0, { colour: "red" }); history.line(range(-100, 100).map((i) => [(i / 100) ** 3, i / 100]), { colour: "blue", width: 3 }); history.point(t, x, { colour: "ink" });
    },
    legend: () => [["line", "violet", "constant state at the chosen time, slope [[$rapidexponent]] = 3 [[$logstress]]^{2}"], ["line", "soft", "constant state at other times"], ["line", "blue", "test at constant creep rate"], ["dot", "ink", "chosen time"], ["dash", "red", "vertical tangent at [[$t]] = 0"]],
    values: ({ t }) => { const n = 3 * cbrt(t) ** 2; return [[num(n, 2), "[[$rapidexponent]] at the stress of the test"], [t ? num(1 / n, 2) : "none", "derivative of ln [[$sigma]] with respect to [[$t]]/[[$t]]_{0}"], [t ? "1" : "none", "product of both"], ["1", "product that equation [[:e7]] requires, with time in place of strain"]]; },
    caption: () => "Calculated for the law of the statement, ln([[$rate]]/[[$rate]]_{0}) = [[$logstress]]^{3} − [[$t]]/[[$t]]_{0}. Left: the line of constant state moves downwards at a constant speed, and the test at constant creep rate follows its intersection with zero. Right: the stress of this test. At [[$t]] = 0 the line is horizontal at the intersection, so that the stress has no finite rate of change there, and equation [[:e7]] has no solution. Before and after this moment it holds."
  });

  // Creep law of Theorem 7 with k = 3 and F = exp(7 y): exponent 3 + 7 y at the ratio y of stress and strength
  const BASE = 3, FORM = 7, creepLaw = (stress, strength) => stress ** BASE * exp(FORM * (stress / strength - 1));
  const RATES = { from: 0.1, to: 20, log: true }, moved = (p) => risen(RATES, 356, 1, creepLaw(1, 1 + p / 100));
  Book.figure("strength-shift", {
    alt: "Creep rate against stress for two strengths of the initial state", height: 440,
    controls: { p: { label: "Change of the strength [[$initialstrength]], %", min: -10, max: 10, step: 1, value: -8 } },
    draw({ p }, g) {
      const a = g.axes({ x: { from: 0.8, to: 1.25, log: true, ticks: ticks(0.8, 0.9, 1, 1.1, 1.2), label: "stress [[$sigma]]/[[$sigma]]_{1}" }, y: { ...RATES, ticks: ticks(0.1, 0.3, 1, 3, 10), label: "creep rate [[$rate]]/[[$rate]]_{1}" } }), s = 1 + p / 100;
      a.curve((x) => creepLaw(x, 1), { colour: "blue", width: 3 }); a.curve((x) => creepLaw(x, s), { colour: "red", width: 3 });
      a.curve((x) => x ** BASE, { colour: "violet", dash: true, width: 1.8 });
      rise(g, a, 1, 1, creepLaw(1, s), "ink", { rim: RIM, foot: RIM }); a.point(1, 1, { colour: "blue" }); a.point(1, creepLaw(1, s), { colour: "red" }); if (p) a.point(s, creepLaw(s, s), { colour: "red", open: true, size: 5 });
    },
    legend: ({ p }) => [["line", "blue", "strength before the change"], ["line", "red", "strength after the change"], ["dot", "blue", "creep rate at the stress [[$sigma]]_{1} before the change"], ["dot", "red", "creep rate at the same stress after it"], ...only([moved(p), ["arrow", "ink", "change of the creep rate at this stress"]], [p, ["open", "red", "point with the ratio [[$sigma]]/[[$initialstrength]] of the blue point"]]), ["dash", "violet", "slope [[$baseexponent]] = 3: points with this ratio for all strengths"]],
    values: ({ p }) => { const s = 1 + p / 100; return [[num(creepLaw(1, s), 2), "ratio of the creep rates at the stress [[$sigma]]_{1}"], [num(exp(-FORM * log(s)), 2), "the same from the slope −([[$n]] − [[$baseexponent]]) = −7 of equation [[:e12]]"]]; },
    caption: ({ p }) => "Calculated for equation [[:e11]] with [[$baseexponent]] = 3 and the assumed form [[$form]] = exp(7 [[$sigma]]/[[$initialstrength]]). At the stress [[$sigma]]_{1} the exponent is [[$n]] = 10. A change of the strength moves the whole curve along lines of the slope [[$baseexponent]]. For a small change, ln [[$rate]] at constant stress therefore changes by −([[$n]] − [[$baseexponent]]) times the change of ln [[$initialstrength]]. The second value is close to the first for small changes only." + short(p, moved(p), "the change of the creep rate")
  });

  // --- [[rupture-time-scale]] ----------------------------------------------------------------------------------

  /** Difference of −1/(RT) between two temperatures in °C, mol/kJ. An activation energy multiplied by it is a change of a logarithm. */
  const ease = (celsius, from) => (1 / (from + KELVIN) - 1 / (celsius + KELVIN)) / GAS;
  const RELATIVE = { from: 1e-4, to: 10, log: true }, COLD = ease(550, 650), differ = (q) => risen(RELATIVE, 346, exp(400 * COLD), exp(q * COLD));
  Book.figure("two-energies", {
    alt: "Minimum creep rate and reciprocal time to rupture against the temperature, with two activation energies", height: 430,
    controls: { q: { label: "Activation energy of rupture [[$ruptureenergy]], kJ/mol", min: 250, max: 450, step: 10, value: 300 } },
    draw({ q }, g) {
      const a = g.axes({ x: { from: ease(520, 650), to: ease(680, 650), ticks: [550, 575, 600, 625, 650, 675].map((c) => [ease(c, 650), String(c)]), label: "temperature in °C, on the scale of −1/([[$R]][[$T]])" }, y: { ...RELATIVE, ticks: decades(-4, 1), label: "rate divided by its value at 650 °C" } });
      a.up(COLD, { colour: "soft" }); a.curve((z) => exp(400 * z), { colour: "blue", width: 3 }); a.curve((z) => exp(q * z), { colour: "red", width: 3 });
      rise(g, a, COLD, exp(400 * COLD), exp(q * COLD), "ink", { rim: RIM, foot: RIM }); a.point(0, 1, { colour: "ink" }); a.point(COLD, exp(400 * COLD), { colour: "blue" }); a.point(COLD, exp(q * COLD), { colour: "red" });
    },
    legend: ({ q }) => [["line", "blue", "minimum creep rate [[$minrate]], slope [[$Q]] = 400 kJ/mol"], ["line", "red", "reciprocal time to rupture 1/[[$tr]], slope [[$ruptureenergy]]"], ["dot", "ink", "test temperature, both quantities measured"], ["dash", "soft", "temperature of the component, 550 °C"], ["dot", "blue", "minimum creep rate there"], ["dot", "red", "reciprocal time to rupture there"], ...only([differ(q), ["arrow", "ink", "error of the life at 550 °C if it is converted with [[$Q]] in place of [[$ruptureenergy]]"]])],
    values: ({ q }) => { const z = COLD; return [[num(exp(-400 * z), 0), "factor from 650 to 550 °C with [[$Q]]"], [num(exp(-q * z), 0), "factor on the life with [[$ruptureenergy]]"], [num(exp((q - 400) * z), 1), "first factor divided by the second"]]; },
    caption: ({ q }) => "Calculated with equations [[:e1]] and [[:e2]] at constant stress and assumed activation energies. Both quantities are divided by their values at 650 °C. The slope of each line is an activation energy. If the two slopes are equal, the lines coincide and one energy converts both. If they differ, the lines separate more, the further the temperature is from that of the test." + short(q - 400, differ(q), "the error of the life")
  });

  // --- [[common-factor]] ---------------------------------------------------------------------------------------

  // A steel with two state variables. In the changed time u: dz1/du = (1 - z1)/1.5 (hardening), dz2/du = c/(1 - z2)^3 (damage), rupture at
  // z2 = 0.5, which c places at u = 5. The creep rate for the factor 1 is exp(-2.5 z1)/(1 - z2)^3.
  const LIFE = 5, LIMIT = 0.5, SPEED = (1 - (1 - LIMIT) ** 4) / 4 / LIFE;
  const hardening = (u) => 1 - exp(-u / 1.5), damage = (u) => 1 - (1 - 4 * SPEED * u) ** 0.25, flow = (u) => exp(-2.5 * hardening(u)) / (1 - damage(u)) ** 3;
  const FINE = range(0, 1000).map((i) => (LIFE * i) / 1000), STRAIN = [0];
  for (const u of FINE.slice(1)) STRAIN.push(STRAIN.at(-1) + (LIFE / 1000) * flow(u - LIFE / 2000));
  const SLOWEST = Math.min(...FINE.map(flow));
  const WARM = [["blue", 1], ["gold", 2], ["red", 4]]; // colour and factor at the temperatures T1 < T2 < T3
  Book.figure("state-path", {
    alt: "Path of the state from the start to rupture, with the positions of tests at three temperatures", height: 440,
    controls: { t: { label: "Time [[$t]] since the start, divided by the life at [[$T]]_{3}", min: 0, max: 4, step: 0.05, value: 0.6 } },
    draw({ t }, g) {
      const a = g.axes({ x: { from: 0, to: 1, ticks: ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "first state variable, hardening *z*_{1}" }, y: { from: 0, to: 0.6, ticks: ticks(0, 0.1, 0.2, 0.3, 0.4, 0.5), label: "second state variable, damage *z*_{2}" } });
      a.area([[0, LIMIT], [1, LIMIT], [1, 0.6], [0, 0.6]], { colour: "soft", fade: 0.16 }); a.across(LIMIT, { colour: "ink" }); a.label(0.02, LIMIT, "rupture", { dy: -12 });
      a.line(FINE.map((u) => [hardening(u), damage(u)]), { colour: "ink", width: 2 }); a.point(0, 0, { colour: "ink", open: true }); a.label(0, 0, "start", { dx: 12, dy: -12 });
      WARM.toReversed().forEach(([colour, factor], i) => { const u = Math.min(LIFE, (factor * t * LIFE) / 4); a.point(hardening(u), damage(u), { colour, size: 9 - 1.5 * i }); });
    },
    legend: () => [["line", "ink", "path of the state at one value of [[$sigma]]/[[$strength]], the same at all temperatures"], ["open", "ink", "start of the test"], ...WARM.map(([colour, factor], i) => ["dot", colour, `state at the time [[$t]] at [[$T]]_{${i + 1}}, factor *D* = ${factor}`]), ["dash", "ink", "criterion of rupture"], ["area", "soft", "states after rupture, not reached"]],
    values: ({ t }) => WARM.map(([, factor], i) => [factor * t >= 4 ? "ruptured" : `${num(25 * factor * t, 0)} %`, `used part of the life at [[$T]]_{${i + 1}}`]),
    caption: () => `Calculated for equation [[:e1]] with one factor *D* and two state variables. Assumed: *z*_{1} approaches 1 at the rate *D* (1 − *z*_{1})/(1.5 [[$t]]_{0}), *z*_{2} grows at the rate ${num(SPEED, 4)} *D*/[[[$t]]_{0} (1 − *z*_{2})^{3}], and rupture occurs at *z*_{2} = ${LIMIT}, after the time ${LIFE} [[$t]]_{0}/*D*. The three tests have the same [[$sigma]]/[[$strength]] at the temperatures [[$T]]_{1} < [[$T]]_{2} < [[$T]]_{3}. The temperature changes only the speed along the path, and not the path.`
  });

  const PAIRS = { one: [1, 2, 4], two: [1, 2 ** 1.5, 8] }; // factor of the creep rate at the three temperatures. That of the state is 1, 2, 4
  /** Time to rupture, minimum creep rate and their product for the factors of the creep rate and of the state. */
  const ruptured = (creep, state) => ({ life: LIFE / state, slowest: creep * SLOWEST, product: (creep * SLOWEST * LIFE) / state });
  Book.figure("product-line", {
    alt: "Creep curves at three temperatures up to rupture, each with the line of its minimum creep rate", height: 440,
    choices: { k: { label: "Factors of the rates", options: [["one", "one factor"], ["two", "two factors"]] } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 0, to: 5.4, ticks: ticks(0, 1, 2, 3, 4, 5), label: "time [[$t]]/[[$t]]_{0}" }, y: { from: 0, to: 5.5, ticks: ticks(0, 1, 2, 3, 4, 5), label: "creep strain [[$strain]]/*ε*_{0}" } });
      if (k === "one") a.across(ruptured(1, 1).product, { colour: "ink" });
      WARM.forEach(([colour, state], i) => {
        const creep = PAIRS[k][i], r = ruptured(creep, state);
        a.line(FINE.map((u, j) => [u / state, (creep / state) * STRAIN[j]]), { colour, width: 3 }); a.line([[0, 0], [r.life, r.product]], { colour, width: 1.8, dash: true });
        a.line([[r.life, r.product], [r.life, (creep / state) * STRAIN.at(-1)]], { colour, width: 1 }); a.point(r.life, (creep / state) * STRAIN.at(-1), { colour, open: true, size: 5 }); a.point(r.life, r.product, { colour });
      });
    },
    legend: ({ k }) => [...WARM.map(([colour, state], i) => ["line", colour, `creep curve at [[$T]]_{${i + 1}}, ${k === "one" ? `*D* = ${state}` : `*D*_{1} = ${num(PAIRS.two[i], i === 1 ? 2 : 0)}, *D*_{2} = ${state}`}`]), ["open", "soft", "rupture at the time [[$tr]]"], ["dash", "soft", "line through the origin with the slope [[$minrate]]"], ["dot", "soft", "its height at [[$tr]] is the product [[$minrate]] [[$tr]]"], ...(k === "one" ? [["dash", "ink", "common value of the three products"]] : [])],
    values: ({ k }) => WARM.map(([, state], i) => [num(ruptured(PAIRS[k][i], state).product, 2), `[[$minrate]] [[$tr]]/*ε*_{0} at [[$T]]_{${i + 1}}`]),
    caption: ({ k }) => `Calculated for the steel of the previous figure at the same [[$sigma]]/[[$strength]] at three temperatures, with the assumed creep rate [[$rate]] = ${k === "one" ? "*D*" : "*D*_{1}"} (*ε*_{0}/[[$t]]_{0}) exp(−2.5 *z*_{1})/(1 − *z*_{2})^{3}. ${k === "one" ? "One factor shortens the time axis of the whole curve. The minimum creep rate increases by the factor by which the life decreases, and the three products are equal, as in equation [[:e3]]." : "The case lies outside of statement A: the creep rate has the factor *D*_{1} and the changes of the state the factor *D*_{2}, equations [[:e1]] and [[:e2]]. The product then depends on the temperature also at equal [[$sigma]]/[[$strength]]."}`
  });

  // Two isotherms of a rate D (stress/strength)^n at 600 and 650 °C. The factor D has the activation energy 300 kJ/mol.
  const STEP = ease(650, 600), CREEP = { n: 8, t: 5, energy: 300 };
  const ISOTHERMS = { from: 0.03, to: 2000, log: true };
  Book.figure("isotherm-shift", {
    alt: "Isotherms of the minimum creep rate and of the reciprocal time to rupture, moved by the factor and by the strength", height: besideHeight(440),
    controls: { h: { label: "Decrease of the strength with temperature [[$strengthdrop]], kJ/mol", min: 0, max: 60, step: 5, value: 40 } },
    draw({ h }, g) {
      const name = ["minimum creep rate [[$minrate]], relative", "reciprocal life 1/[[$tr]], relative"], term = ["[[$strengthdrop]] [[$n]]", "[[$strengthdrop]] [[$ruptureexponent]]"];
      beside(g, 440).forEach((box, i) => {
        const n = [CREEP.n, CREEP.t][i], up = exp(CREEP.energy * STEP), all = up * exp(h * n * STEP), left = exp(-h * STEP);
        const a = g.axes({ box, x: { from: 0.5, to: 1.3, log: true, ticks: ticks(0.5, 0.6, 0.8, 1, 1.2), label: "stress [[$sigma]]/[[$sigma]]_{0}" }, y: { ...ISOTHERMS, ticks: decades(-1, 3), label: name[i] } });
        a.curve((s) => s ** n, { colour: "blue", width: 3 }); a.curve((s) => up * s ** n, { colour: "soft", dash: true, width: 2, to: 1 }); a.curve((s) => all * s ** n, { colour: "red", width: 3 });
        rise(g, a, 1, 1, up, "ink", { foot: RIM, rim: Math.max(0, RIM - Math.abs(a.Y(all) - a.Y(up))) }); rise(g, a, 1, up, all, "gold", { rim: RIM }); run(g, a, up, 1, left, "violet");
        a.label(1, up ** 0.5, "[[$QD]]", { dx: 9, dy: 5 }); if (h >= 20) a.label(1, up * (all / up) ** 0.5, term[i], { dx: 9, dy: 6 }); a.point(1, 1, { colour: "blue" }); a.point(1, all, { colour: "red" });
      });
    },
    legend: ({ h }) => [["line", "blue", "600 °C"], ["line", "red", "650 °C"], ["dot", "blue", "rate at 600 °C and [[$sigma]]_{0}"], ["dot", "red", "rate at 650 °C and [[$sigma]]_{0}"], ["dash", "soft", "600 °C, multiplied by the ratio of the factors *D* only, drawn up to [[$sigma]]_{0}"], ["arrow", "ink", "effect of the factor, equal in both graphs"], ...only([h, ["arrow", "violet", "shift to lower stress by the lower strength, equal in both graphs"]], [h, ["arrow", "gold", "effect of this shift on the rate: the shift times the slope, [[$n]] = 8 or [[$ruptureexponent]] = 5"]])],
    values: ({ h }) => [[num(CREEP.energy + h * CREEP.n, 0), "[[$Q]] = [[$QD]] + [[$strengthdrop]] [[$n]], kJ/mol"], [num(CREEP.energy + h * CREEP.t, 0), "[[$ruptureenergy]] = [[$QD]] + [[$strengthdrop]] [[$ruptureexponent]], kJ/mol"], [num(h * (CREEP.n - CREEP.t), 0), "[[$Q]] − [[$ruptureenergy]], equation [[:e5]], kJ/mol"]],
    caption: ({ h }) => "Calculated for power laws with the assumed values [[$n]] = 8, [[$ruptureexponent]] = 5, [[$QD]] = 300 kJ/mol and a constant [[$strengthdrop]]. The vertical arrows belong to the constant stress [[$sigma]]_{0}. A short one stands beside the points. Both rates are divided by their values at 600 °C and this stress. One factor moves both isotherms upwards by the same amount. A strength that decreases with temperature moves both to the left by the same amount, and the steeper isotherm then rises more at constant stress." + short(h, risen(ISOTHERMS, 356, 1, exp(h * CREEP.t * STEP)), "the effect of the shift on the reciprocal life")
  });

  const LIVES = { from: 0.0006, to: 5, log: true }, apart = ({ m, e }) => risen(LIVES, 346, 1, 10 ** (e * (m - 1)));
  Book.figure("one-relation", {
    alt: "Time to rupture against minimum creep rate for two tests with one factor and the Monkman-Grant line through one of them", height: 430,
    controls: { m: { label: "Exponent of the Monkman-Grant relation [[$mgexponent]]", min: 0.5, max: 1.2, step: 0.05, value: 0.75 }, e: { label: "Ratio of the factors *q* = *D*([[$T]]_{1})/*D*([[$T]]_{2})", min: 0.3, max: 2, step: 0.1, value: 1.5, show: (v) => num(10 ** v, v < 1 ? 1 : 0) } },
    draw({ m, e }, g) {
      const q = 10 ** e, a = g.axes({ x: { from: 0.3, to: 1000, log: true, ticks: decades(0, 3), label: "minimum creep rate [[$minrate]], test 2 = 1" }, y: { ...LIVES, ticks: decades(-3, 0), label: "time to rupture [[$tr]], test 2 = 1" } });
      a.curve((r) => 1 / r, { colour: "ink", dash: true, width: 2 }); a.curve((r) => r ** -m, { colour: "blue", width: 3 }); rise(g, a, q, q ** -m, 1 / q, "gold", { rim: RIM }); a.point(1, 1, { colour: "ink" }); a.point(q, 1 / q, { colour: "red" });
      a.label(1, 1, "test 2, [[$T]]_{2}", { dx: 10, dy: -8 }); a.label(q, 1 / q, "test 1, [[$T]]_{1}", m < 1 ? { dx: -10, dy: 14, at: "end" } : { dx: 10, dy: -8 });
    },
    legend: (v) => [["dash", "ink", "one factor, same [[$sigma]]/[[$strength]], other temperatures: slope −1"], ["line", "blue", "Monkman-Grant relation through test 2: slope −[[$mgexponent]]"], ["dot", "ink", "test 2"], ["dot", "red", "test 1"], ...only([apart(v), ["arrow", "gold", "deviation of test 1 from this relation"]])],
    values: ({ m, e }) => [[num(10 ** (e * (m - 1)), 2), "[[$minrate]]^{[[$mgexponent]]} [[$tr]] of test 1 divided by that of test 2, *q*^{[[$mgexponent]]−1}"], [m === 1 ? "both tests" : "test 2 only", "on the relation"]],
    caption: (v) => "Calculated from statement A for two tests with one factor and the same [[$sigma]]/[[$strength]]. Test 1 has *q* times the minimum creep rate of test 2 and 1/*q* times its life. It lies on a line of slope −1 through test 2, for every creep law of statement A. A relation with another slope contains at most one of the two tests." + short(v.m - 1, apart(v), "the deviation of test 1")
  });

  // The steel of `overlapNeeded`: minimum creep rate D y^4 and time to rupture h(y)/(D y^2), h = 2 up to y = 2, 4 - y up to 3, then 1
  const separate = (D, y) => [D * y ** 4, Math.max(1, Math.min(2, 4 - y)) / (D * y * y)];
  Book.figure("separate-ranges", {
    alt: "Time to rupture against minimum creep rate of a steel with one factor, tested in separate ranges of the reduced stress", height: 440,
    draw(v, g) {
      const a = g.axes({ x: { from: 0.7, to: 1500, log: true, ticks: decades(0, 3), label: "minimum creep rate [[$minrate]], units of the example" }, y: { from: 0.012, to: 4, log: true, ticks: [[0.02, "0.02"], [0.05, "0.05"], [0.1, "0.1"], [0.2, "0.2"], [0.5, "0.5"], [1, "1"], [2, "2"]], label: "time to rupture [[$tr]], units of the example" } });
      const path = (D, from, to) => range(0, 100).map((i) => separate(D, from + ((to - from) * i) / 100));
      a.curve((r) => r ** -0.5, { colour: "ink", dash: true, width: 1.8 });
      a.line(path(4, 1, 4), { colour: "red", width: 1.5 }); a.line(path(1, 1, 4), { colour: "blue", width: 1.5 }); a.line(path(4, 1, 2), { colour: "red", width: 6 }); a.line(path(1, 3, 4), { colour: "blue", width: 6 });
      for (const y of [1, 2, 3, 4]) { const [p, q] = [separate(1, y), separate(4, y)]; a.line([p, q], { colour: "soft", width: 1.2 }); a.point(...p, { colour: "blue", size: 4 }); a.point(...q, { colour: "red", size: 4 }); a.label(...p, String(y), { dx: 8, dy: -8 }); }
    },
    legend: () => [["thick", "red", "tests at the temperature with *D* = 4, at [[$sigma]]/[[$strength]] from 1 to 2"], ["thick", "blue", "tests at the temperature with *D* = 1, at [[$sigma]]/[[$strength]] from 3 to 4"], ["line", "red", "the same steel at *D* = 4, not tested"], ["line", "blue", "the same steel at *D* = 1, not tested"], ["dash", "ink", "Monkman-Grant relation with [[$mgexponent]] = 1/2 and [[$mgconstant]] = 1"], ["dot", "soft", "points at [[$sigma]]/[[$strength]] = 1, 2, 3 and 4, in the colours of their temperatures"], ["line", "soft", "equal [[$sigma]]/[[$strength]], marked with its value: slope −1"]],
    caption: () => "Calculated for the steel of the Lean file: [[$minrate]] = *D* *y*^{4} and [[$tr]] = *h*(*y*)/(*D* *y*^{2}) with *y* = [[$sigma]]/[[$strength]], where *h* is 2 up to *y* = 2, 4 − *y* from 2 to 3, and 1 above. All tests made (thick) meet the relation, although the steel has one factor. Tests at equal [[$sigma]]/[[$strength]] would show the contradiction of statement C: two points that are connected by a line do not both meet the relation."
  });

  // --- [[rupture-data]] ----------------------------------------------------------------------------------------

  /** Coefficients of the ordinary least squares of y on the columns. */
  function leastSquares(columns, y) {
    const n = columns.length, dot = (a, b) => a.reduce((sum, v, i) => sum + v * b[i], 0), m = columns.map((c) => [...columns.map((d) => dot(c, d)), dot(c, y)]);
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (j !== i) { const f = m[j][i] / m[i][i]; m[j] = m[j].map((v, k) => v - f * m[i][k]); }
    return m.map((row, i) => row[n] / row[i]);
  }
  // Tests at three temperatures. Each has the same pattern of stresses, which is moved by a multiple of the shift.
  // Five tests at each of three temperatures, at equal steps of x = ln(stress/modulus). The middle of the five is at 0.5 and -0.5 at the two outer temperatures.
  const OUTER = 0.5, PLAN = [[550, "gold"], [600, "blue"], [650, "red"]], PATTERN = range(-2, 2).map((i) => 0.07 * i), SLOPE = 2, MIDDLES = range(-5, 5).map((i) => i / 20);
  function falsePlane(curvature, middle) {
    const centre = [OUTER, middle, -OUTER], truth = (x) => SLOPE * x + curvature * x * x, tests = PLAN.flatMap(([c, colour], i) => PATTERN.map((p) => ({ c, colour, x: p + centre[i], z: ease(c, 600) })));
    const fit = leastSquares([tests.map(() => 1), tests.map((t) => t.x), tests.map((t) => t.z)], tests.map((t) => truth(t.x)));
    return { truth, tests, fit, energy: fit[2] };
  }
  Book.figure("curved-plane", {
    alt: "Tests on one curved line for three temperatures and the three parallel lines of the regression", height: 440,
    controls: { c: { label: "Curvature of the dependence on stress", min: 0, max: 1.5, step: 0.25, value: 1.5 }, d: { label: "Middle of the stresses at 600 °C, *x*", min: MIDDLES[0], max: MIDDLES.at(-1), step: 0.05, value: 0, show: (v) => signed(v, 2) } },
    draw({ c, d }, g) {
      const a = g.axes({ x: { from: 0.5, to: 2, log: true, ticks: ticks(0.5, 0.7, 1, 1.5, 2), label: "stress over modulus [[$sigma]]/[[$G]], relative" }, y: { from: 0.25, to: 9, log: true, ticks: ticks(0.5, 1, 2, 5), label: "product [[$minrate]] [[$tr]], relative" } }), { truth, tests, fit } = falsePlane(c, d);
      a.curve((s) => exp(truth(log(s))), { colour: "ink", width: 2 });
      for (const [celsius, colour] of PLAN) { const own = tests.filter((t) => t.c === celsius), f = (s) => exp(fit[0] + fit[1] * log(s) + fit[2] * own[0].z); a.curve(f, { colour, width: 2, dash: true, from: exp(own[0].x - 0.08), to: exp(own.at(-1).x + 0.08) }); }
      for (const t of tests) a.point(exp(t.x), exp(truth(t.x)), { colour: t.colour, size: 5 });
    },
    legend: () => [["line", "ink", "true dependence, the same at all temperatures"], ...PLAN.map(([celsius, colour]) => ["dot", colour, `tests at ${celsius} °C, without scatter`]), ["dash", "soft", "regression, one line for each temperature in its colour"]],
    values: ({ c, d }) => { const whole = (v) => signed(v, 0), all = MIDDLES.map((m) => falsePlane(c, m).energy); return [["0", "true [[$Q]] − [[$ruptureenergy]], kJ/mol"], [whole(falsePlane(c, d).energy), "[[$Q]] − [[$ruptureenergy]] from the regression, kJ/mol"], [c ? `${whole(Math.min(...all))} to ${whole(Math.max(...all))}` : "0", "the same for all middles that can be set at 600 °C"]]; },
    caption: () => `Calculated with assumed test data: ln([[$minrate]] [[$tr]]) is ${SLOPE}*x* plus the curvature times *x*^{2}, where *x* is the logarithm of the ratio of [[$sigma]]/[[$G]] to a reference value. It does not depend on the temperature. Each temperature has five tests at steps of ${num(PATTERN[1] - PATTERN[0], 2)} in *x*. Their middle is at *x* = ${OUTER} for 550 °C and at −${OUTER} for 650 °C. That for 600 °C is set above, and zero gives equal steps. The regression is equation [[:e1]]. Its coefficient is then the first sum of equation [[:e2]] alone. With curvature it is in general not zero, and its size and its sign depend on the stresses at which the tests were made. Without curvature it is zero.`
  });

  // --- [[open-states]] -----------------------------------------------------------------------------------------

  // Creep rate s^10 exp(-X - Y) with the stress s divided by that of the comparison. X hardens with the creep strain towards a value that
  // depends on the stress, and Y more slowly towards a constant one. The creep strain is divided by the elastic strain at the stress 1.
  const STATE = { 1: { start: 4, stress: 0, quick: 6, slow: 0, limit: 0 }, 2: { start: 2, stress: 8, quick: 8, slow: 1, limit: 3 } }, LOADED = 1.4;
  /** Two specimens of a steel with one or two state variables: one relaxes until the stress is 1, the other creeps at this stress until it has
   * the same creep rate. Both then creep at this stress. The time zero of each is the moment of the equal creep rate. */
  function twoSpecimens(variables) {
    const M = STATE[variables], speed = (s, X, Y) => s ** EXPONENT * exp(-X - Y);
    const rates = (held) => (t, [s, X, Y]) => { const v = speed(s, X, Y); return [held ? 0 : -v, M.quick * v * (M.start + M.stress * log(s) - X), M.slow * v * (M.limit - Y)]; };
    const grid = (to, n) => range(0, n).map((i) => (to * i) / n), follow = (held, start, times) => Book.solve(rates(held), start, times).map((y, i) => ({ t: times[i], stress: y[0], rate: speed(...y), state: y }));
    const stressAfter = (t) => follow(false, [LOADED, 0, 0], [0, t]).at(-1).stress;
    let [low, high] = [0, 64];
    for (let i = 0; i < 40; i++) { const middle = (low + high) / 2; if (stressAfter(middle) > 1) low = middle; else high = middle; }
    const relaxed = follow(false, [LOADED, 0, 0], grid(high, 300)), goal = relaxed.at(-1), creep = follow(true, [1, 0, 0], grid(20, 2000)), same = creep.findIndex((p) => p.rate <= goal.rate);
    const before = [creep.slice(0, same + 1), relaxed].map((list) => list.map((p) => ({ ...p, t: p.t - list.at(-1).t })));
    return { before, after: [creep[same], goal].map((p) => follow(true, p.state, grid(30, 300))), times: [creep[same].t, high] };
  }
  const specimens = once(twoSpecimens);
  Book.figure("equal-rate-test", {
    alt: "Stress and creep rate of a creep specimen and of a specimen that relaxes to the same stress and then creeps", height: 580,
    choices: { k: { label: "State of the steel", options: [["2", "two state variables"], ["1", "one state variable"]] } },
    draw({ k }, g) {
      const S = specimens(k), right = g.width - 14, time = { from: -16, to: 30, ticks: ticks(-10, 0, 10, 20, 30) }, style = [["red", 6], ["blue", 2.5]];
      const top = g.axes({ box: [54, 34, right, 164], x: { ...time, label: SHARED }, y: { from: 0.9, to: 1.45, ticks: ticks(1, 1.2, 1.4), label: "stress divided by the final stress" } });
      const low = g.axes({ box: [54, 240, right, 530], x: { ...time, label: "time from equal creep rates [[$t]]/[[$t]]_{0}" }, y: { from: 0.01, to: 50, log: true, ticks: [[0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"]], label: "creep rate divided by a reference rate" } });
      for (const a of [top, low]) a.up(0, { colour: "soft" });
      style.forEach(([colour, width], i) => { const all = [...S.before[i], ...S.after[i]]; top.line(all.map((p) => [p.t, p.stress]), { colour, width }); low.line(all.map((p) => [p.t, p.rate]), { colour, width }); });
      low.point(0, S.after[0][0].rate, { colour: "ink", size: 7 });
      low.label(-16, 50, "histories", { dx: 8, dy: 20 }); low.label(0, 50, "comparison", { dx: 10, dy: 20 });
    },
    legend: () => [["thick", "red", "specimen 1: creep at the final stress from the start"], ["line", "blue", "specimen 2: relaxation from a higher stress, then creep at the final stress"], ["dot", "ink", "time zero: same stress and same creep rate"], ["dash", "soft", "time zero: end of the histories, start of the comparison"]],
    values: ({ k }) => { const S = specimens(k), ratio = S.after[1][100].rate / S.after[0][100].rate; return [[num(ratio, 2), "creep rate of specimen 2 divided by that of specimen 1 at the time 10 [[$t]]_{0}"]]; },
    caption: ({ k }) => { // the constants of the text are those of the calculation
      const M = STATE[k], end = (start, stress) => (stress ? `${start} + ${stress} ln [[$sigma]]` : start), law = `the creep rate is [[$sigma]]^{${EXPONENT}} exp(−*y*${k === "2" ? "_{1} − *y*_{2}" : ""}), with [[$sigma]] divided by the final stress`;
      const loads = `In the relaxation, which starts at ${LOADED}, the decrease of [[$sigma]] is equal to the creep strain. At the time zero`;
      return k === "2" ? `Calculated with an assumed law: ${law}. Two variables start at zero and change with the creep strain: d*y*_{1}/d[[$strain]] = ${M.quick} (${end(M.start, M.stress)} − *y*_{1}) and d*y*_{2}/d[[$strain]] = ${M.limit} − *y*_{2}. The first is fast and approaches a value that increases with the stress. The second is slow and increases. ${loads} the specimens have equal creep rates in different states, because the relaxation left more of the first variable and less of the second. The following curves separate. The first variable of specimen 2 decreases after the time zero, and its creep rate at first increases at constant stress. Later it decreases, because the second variable increases.`
        : `Calculated with an assumed law: ${law}. One variable starts at zero and increases with the creep strain: d*y*/d[[$strain]] = ${M.quick} (${end(M.start, M.stress)} − *y*). ${loads} both specimens are in the same state, whatever their histories were, and the following curves coincide, as in [[:e1]]. They are drawn with different widths.`;
    }
  });

  if (typeof module !== "undefined") module.exports = { changedStress, branch, STATES, TIMES, wave, hardened, creepLaw, hardening, damage, flow, STRAIN, SLOWEST, LIFE, LIMIT, ruptured, PAIRS, WARM, separate, leastSquares, falsePlane, MIDDLES, STATE, specimens, ease };
}
