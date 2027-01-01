// Graphs of the chapter on creep rate and rupture at different temperatures
{
  const { GAS, KELVIN } = Book.data("constants"), STEEL = { "Type 304": "blue", "Type 316": "violet", "Grade 91": "red", "2.25Cr-1Mo": "gold" };
  const DATA = () => Book.data("open-energies"), SOURCE = "own regression with the tests of [[sources]]";
  const short = name => name.replace("Type ", "").replace("Grade 91", "91").replace("2.25Cr-1Mo", "2.25Cr");
  const colour = h => STEEL[h.steel] || "blue", pm = ([v, e]) => `${Math.round(v)} ± ${Math.round(e)} kJ/mol`;
  const list = (g, rows, x, low) => { // axes with one line for each heat
    const small = g.width < 600;
    return g.axes({ x, y: { from: rows.length + 0.3, to: 0.3, ticks: rows.map((h, i) => [i + 1, small ? short(h.name) : `${h.name} (${h.tests})`]), label: small ? "steel, heat" : "steel, heat and number of tests" }, box: [small ? 122 : 236, 34, g.width - 14, low] });
  };
  const bar = (g, a, i, from, to, c) => g.raw(`<path d="M${a.X(from).toFixed(1)} ${a.Y(i + 1).toFixed(1)}H${a.X(to).toFixed(1)}" stroke="var(--${c})" stroke-width="2.5"/>`);
  Book.figure("rupture-energies", {
    alt: "Difference of the activation energies of the minimum creep rate and of rupture for fifteen heats, with error bars", height: 590,
    draw(v, g) {
      const d = DATA().heats, a = list(g, d, { from: -80, to: 280, ticks: g.width < 600 ? Book.ticks(0, 100, 200) : Book.ticks(-50, 0, 50, 100, 150, 200, 250), label: "difference [[$Q]] − [[$ruptureenergy]] in kJ/mol" }, 540);
      a.up(0, { colour: "ink" });
      d.forEach((h, i) => { const [m, e] = h.difference; bar(g, a, i, Math.max(-80, m - 2 * e), m + 2 * e, colour(h)); a.point(m, i + 1, { colour: colour(h), open: h.known, title: pm(h.difference) }); });
    },
    legend: () => [["dash", "ink", "[[$Q]] = [[$ruptureenergy]]: one factor, strengths proportional to the shear modulus"], ["dot", "blue", "Type 304"], ["open", "violet", "Type 316"], ["open", "red", "Grade 91"], ["dot", "gold", "2.25Cr-1Mo"], ["line", "soft", "two standard errors on each side"], ["open", "soft", "open symbols: result known in an earlier form before the criterion was fixed"]],
    caption: () => `Measured, ${SOURCE}, at equal [[$sigma]]/[[$G]]. [[$Q]]: apparent activation energy of the minimum creep rate. [[$ruptureenergy]]: that of the reciprocal time to rupture. [[$G]]: shear modulus. All heats with at least 15 tests of one source at three temperatures or more below 800 °C. The errors assume independent scatter of equal size. Two products of heat 796 differ by more than these errors allow.`
  });
  Book.figure("rupture-strengths", {
    alt: "Values of theta that one factor permits for each heat and for two products of heat 796", height: 650,
    draw(v, g) {
      const { heats, products } = DATA(), top = 250, d = [heats[0], ...products.map(p => ({ ...p, name: p.name.replace("Product ", "Type 304, product ") })), ...heats.slice(1)], a = list(g, d, { from: 0, to: top, ticks: Book.ticks(0, 50, 100, 150, 200, 250), label: "[[$strengthdrop]] of the strength in kJ/mol" }, 600);
      a.up(5, { colour: "ink" });
      d.forEach((h, i) => {
        const [kind, p, q] = h.thetas, c = colour(h), y = a.Y(i + 1), from = kind === "outside" ? q : kind === "all" ? 0 : Math.max(0, p), to = kind === "inside" ? q : Infinity;
        bar(g, a, i, from, Math.min(to, top), c); if (to > top) g.arrow(a.X(top) - 12, y, a.X(top), y, { colour: c, width: 2.5 });
        for (const e of [from, to]) if (e > 0 && e <= top) g.raw(`<path d="M${a.X(e).toFixed(1)} ${(y - 6).toFixed(1)}v12" stroke="var(--${c})" stroke-width="2.5"/>`);
      });
    },
    legend: () => [["line", "blue", "Type 304: values of [[$strengthdrop]] with which one factor agrees with the tests (95 %)"], ["line", "violet", "Type 316"], ["line", "red", "Grade 91"], ["line", "gold", "2.25Cr-1Mo"], ["arrow", "soft", "the range extends beyond the graph"], ["dash", "ink", "[[$strengthdrop]] = 5 kJ/mol. Strengths proportional to the shear modulus have 3 to 7 kJ/mol"]],
    caption: () => `Measured, ${SOURCE}. [[$strengthdrop]] = −[[$R]][[$T]]^{2} d ln [[$strength]]/d[[$T]]: decrease of the strength [[$strength]] with temperature, as an energy. A bar contains the values of [[$strengthdrop]] ≥ 0 for which [[$Q]] − [[$ruptureenergy]] = [[$strengthdrop]] ([[$n]] − [[$ruptureexponent]]) at constant stress is not rejected at the 95 % level (Fieller's limits). One factor for all heats of a steel with one strength law would need one vertical line through all its bars.`
  });
  /** Tests and regression of one set without the effect of the stress: each product divided by the regression at the stress of the test and at 649 °C. */
  const REFERENCE = 649, warmth = (celsius) => (1 / (REFERENCE + KELVIN) - 1 / (celsius + KELVIN)) / GAS;
  const withoutStress = ({ slopes: [c, n, q], mean, tests }) => ({ q, tests: tests.map(([t, s, r, tr]) => [t, r * tr / Math.exp(c + n * Math.log(s / 1000) - q / GAS * (1 / (REFERENCE + KELVIN) - 1 / mean))]) });
  const warmAxes = (g, from, to, shown, low, high) => g.axes({ x: { from: warmth(from), to: warmth(to), ticks: shown.map(t => [warmth(t), String(t)]), label: "temperature in °C, on the scale of −1/[[$T]]" }, y: { from: low, to: high, log: true, ticks: [[0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"]].filter(([y]) => y >= low), label: "[[$minrate]] [[$tr]] divided by its value at 649 °C" } });
  Book.figure("rupture-plane", {
    alt: "Product of minimum creep rate and time to rupture without the effect of the stress against the temperature", height: 430,
    choices: { h: { label: "Heat", options: [["Type 304, 796", "Type 304, heat 796"], ["Type 316, HEDL-2990", "Type 316, heat HEDL-2990"], ["Grade 91, F6", "Grade 91, plate F6"], ["2.25Cr-1Mo, 0.135 % C", "2.25Cr-1Mo, 0.135 % C"]], value: "Type 304, 796" } },
    draw({ h }, g) {
      const a = warmAxes(g, 440, 780, [450, 500, 550, 600, 650, 700, 750], 0.004, 20), { q, tests } = withoutStress(DATA().points[h]), all = tests.map(t => t[0]);
      a.across(1, { colour: "ink" }); tests.forEach(([t, y]) => a.point(warmth(t), y, { colour: "blue", open: true, size: 4 }));
      a.line([Math.min(...all), Math.max(...all)].map(t => [warmth(t), Math.exp(q * warmth(t))]), { colour: "red", width: 3 });
    },
    legend: () => [["open", "blue", "test. Its distance from the red line is the residual of the regression"], ["line", "red", "regression. Its slope is the coefficient [[$Q]] − [[$ruptureenergy]]"], ["dash", "ink", "slope zero: one factor, and a strength in proportion to [[$G]]"]],
    values: ({ h }) => [[pm(DATA().heats.find(x => x.name === h).difference), "[[$Q]] − [[$ruptureenergy]], slope of the red line"], [String(DATA().points[h].tests.length), "tests"]],
    caption: () => "Measured points, tests of [[sources]]. Each product [[$minrate]] [[$tr]] is divided by the value of equation [[:e1]] at the [[$sigma]]/[[$G]] of the test and at 649 °C, so that the effect of the temperature alone is left. Equation [[:e1]] is then a straight line on the scale of the inverse temperature."
  });
  const PRODUCTS = [["Product 796P", "blue", false], ["Product K796", "red", true]];
  Book.figure("two-products", {
    alt: "Product of minimum creep rate and time to rupture against the temperature for two products of heat 796", height: 430,
    draw(v, g) {
      const a = warmAxes(g, 470, 775, [482, 538, 593, 649, 704, 760], 0.01, 20), { pair } = DATA();
      a.across(1, { colour: "ink" });
      PRODUCTS.forEach(([name, c, open], i) => {
        const { q, tests } = withoutStress(pair[name]), all = tests.map(t => t[0]), aside = i ? 0.0004 : -0.0004;
        tests.forEach(([t, y]) => a.point(warmth(t) + aside, y, { colour: c, open, size: 4 })); a.line([Math.min(...all), Math.max(...all)].map(t => [warmth(t), Math.exp(q * warmth(t))]), { colour: c, width: 3 });
      });
    },
    legend: () => PRODUCTS.flatMap(([name, c, open]) => [[open ? "open" : "dot", c, `${name.replace("Product", "product")}, ${DATA().pair[name].tests.length} tests`], ["line", c, "its regression"]]).concat([["dash", "ink", "slope zero: one factor, and a strength in proportion to [[$G]]"]]),
    values: () => PRODUCTS.map(([name]) => [pm(DATA().products.find(p => p.name === name).difference), `[[$Q]] − [[$ruptureenergy]] of ${name.replace("Product", "product")}`]),
    caption: () => "Measured points of Type 304 steel, heat 796, tests of [[sources]]. Each product [[$minrate]] [[$tr]] is divided by the value of the regression [[:e1]] of its own set at the [[$sigma]]/[[$G]] of the test and at 649 °C. The two sets are drawn slightly beside each other at the temperatures that both have. The scatter about each line is the one from which the standard errors are calculated. It does not contain the difference between the slopes of the two lines."
  });
  const warm = ["soft", "gold", "blue", "red", "violet", "ink"];
  Book.figure("rupture-product", {
    alt: "Product of minimum creep rate and time to rupture against stress over shear modulus at several temperatures", height: 430,
    choices: { h: { label: "Heat", options: [["Type 304, 796", "Type 304, heat 796"], ["Type 316, HEDL-2990", "Type 316, heat HEDL-2990"], ["Grade 91, F6", "Grade 91, plate F6"], ["2.25Cr-1Mo, 0.135 % C", "2.25Cr-1Mo, 0.135 % C"]], value: "Type 304, 796" } },
    draw({ h }, g) {
      const d = DATA().points[h], ts = [...new Set(d.tests.map(t => t[0]))].sort((a, b) => a - b), a = g.axes({ x: { from: 0.8, to: 10, log: true, ticks: Book.ticks(1, 2, 5, 10), label: "stress over modulus [[$sigma]]/[[$G]] in 10^{−3}" }, y: { from: 0.001, to: 1, log: true, ticks: [[0.001, "0.001"], [0.01, "0.01"], [0.1, "0.1"], [1, "1"]], label: "product [[$minrate]] [[$tr]]" } });
      const [c, n, q] = d.slopes;
      ts.forEach((t, i) => { const own = d.tests.filter(u => u[0] === t), x = own.map(u => u[1]), f = s => Math.exp(c + n * Math.log(s / 1000) - q / GAS * (1 / (t + KELVIN) - 1 / d.mean)); if (Math.max(...x) > Math.min(...x)) a.curve(f, { from: Math.min(...x), to: Math.max(...x), colour: warm[i], width: 2 }); for (const u of own) a.point(u[1], u[2] * u[3], { colour: warm[i], size: 5 }); });
    },
    legend: ({ h }) => { const d = DATA().points[h], ts = [...new Set(d.tests.map(t => t[0]))].sort((a, b) => a - b); return [...ts.map((t, i) => ["dot", warm[i], `${t} °C, ${d.tests.filter(u => u[0] === t).length} tests`]), ["line", "ink", "regression, equation [[:e1]] of [[rupture-data]], one line for each temperature in its colour"]]; },
    values: ({ h }) => [[pm(DATA().heats.find(x => x.name === h).difference), "[[$Q]] − [[$ruptureenergy]] at equal [[$sigma]]/[[$G]]"], [Book.num(DATA().points[h].slopes[1], 2), "[[$n]] − [[$ruptureexponent]], slope of the lines"]],
    caption: () => "Measured points, tests of [[sources]]. If one thermally activated factor governs creep and rupture and the strengths are proportional to the shear modulus [[$G]], the points of all temperatures lie on one curve. [[$minrate]]: minimum creep rate. [[$tr]]: time to rupture."
  });
  Book.figure("rupture-two-factors", {
    alt: "Time to rupture against minimum creep rate at three temperatures for one factor and for two factors", height: 450,
    controls: { q: { label: "Activation energy [[$Q]]_{2} of the changes up to rupture in kJ/mol", min: 250, max: 450, step: 10, value: 300 }, m: { label: "Ratio of the exponents [[$ruptureexponent]]/[[$n]]", min: 0.7, max: 1, step: 0.05, value: 0.9 } },
    draw({ q, m }, g) {
      const e = t => -1 / GAS * (1 / (t + KELVIN) - 1 / 873.15), a = g.axes({ x: { from: 1e-4, to: 1e3, log: true, ticks: Book.decades(-4, 3), label: "minimum creep rate [[$minrate]] / [[$rate]]_{0}" }, y: { from: 1e-3, to: 1e4, log: true, ticks: Book.decades(-3, 4), label: "time to rupture [[$tr]] / [[$t]]_{0}" } });
      const at = (t, u) => [Math.exp(400 * e(t) + 8 * Math.log(u)), Math.exp(-q * e(t) - 8 * m * Math.log(u))];
      for (const u of [0.7, 1, 1.4]) a.line([550, 600, 650].map(t => at(t, u)), { colour: "soft", dash: true, width: 1.5 });
      [[550, "gold"], [600, "blue"], [650, "red"]].forEach(([t, c]) => { a.line(Book.range(0, 20).map(i => at(t, 0.6 * (1.5 / 0.6) ** (i / 20))), { colour: c, width: 3 }); for (const u of [0.7, 1, 1.4]) a.point(...at(t, u), { colour: c, size: 5 }); });
    },
    legend: () => [["line", "gold", "550 °C"], ["line", "blue", "600 °C"], ["line", "red", "650 °C"], ["dot", "ink", "tests at [[$sigma]]/[[$strength]] of 0.7, 1 and 1.4 times the reference value"], ["dash", "soft", "equal [[$sigma]]/[[$strength]] at three temperatures, slope −[[$Q]]_{2}/[[$Q]]_{1}"]],
    values: ({ q, m }) => [[Book.num(m, 2), "[[$ruptureexponent]]/[[$n]], slope along the stress with the opposite sign"], [Book.num(q / 400, 2), "[[$Q]]_{2}/[[$Q]]_{1}, slope along the temperature with the opposite sign"], [q === 400 ? "one factor" : "two factors", Math.abs(q / 400 - m) < 0.013 ? "one Monkman-Grant line for all temperatures" : "one Monkman-Grant line for each temperature"]],
    caption: () => "Calculation with invented values: [[$Q]]_{1} = 400 kJ/mol for creep, [[$n]] = 8, equations [[:e7]] and [[:e8]] of [[common-factor]]. [[$strength]]: characteristic strength. [[$rate]]_{0} and [[$t]]_{0}: values at 600 °C and the reference value of [[$sigma]]/[[$strength]]. For [[$Q]]_{2} = [[$Q]]_{1} both rates have one factor."
  });
  if (typeof module !== "undefined") module.exports = { warmth, withoutStress, PRODUCTS };
}
