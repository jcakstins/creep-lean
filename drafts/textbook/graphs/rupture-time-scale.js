// Graphs of the chapter on creep rate and rupture at different temperatures
{
  const { num } = Book, { GAS, KELVIN } = Book.data("constants"), STEEL = { "Type 304": "blue", "Type 316": "violet", "Grade 91": "red", "2.25Cr-1Mo": "gold" };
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
  /** A partial residual: the product without the effect of the stress in the regression, divided by the value of the regression at 649 °C. */
  const withoutStress = ({ slopes: [c, n, q], mean, tests }) => ({ q, tests: tests.map(([t, s, r, tr]) => [t, r * tr / Math.exp(c + n * Math.log(s / 1000) - q / GAS * (1 / (REFERENCE + KELVIN) - 1 / mean))]) });
  const sum = v => v.reduce((a, b) => a + b, 0), mean = v => sum(v) / v.length, about = v => v.map(x => x - mean(v)), times = (a, b) => sum(a.map((x, i) => x * b[i]));
  /** What the drawn points do not show: the correlation of stress and temperature in the tests, and the standard deviation of ln(product)
      about the regression and about one without an effect of the temperature. */
  function scatter(set) {
    const { q, tests } = withoutStress(set), x = about(set.tests.map(t => Math.log(t[1]))), z = about(set.tests.map(t => warmth(t[0]))), y = about(set.tests.map(t => Math.log(t[2] * t[3]))), n = y.length;
    const left = tests.map(([t, p]) => Math.log(p) - q * warmth(t)), flat = y.map((v, i) => v - times(x, y) / times(x, x) * x[i]);
    return { r: times(x, z) / Math.sqrt(times(x, x) * times(z, z)), regression: Math.sqrt(times(left, left) / (n - 3)), flat: Math.sqrt(times(flat, flat) / (n - 2)), centre: mean(set.tests.map(t => warmth(t[0]))) };
  }
  /** The line of the regression over the tests, and two lines whose slopes differ by two standard errors. They cross at the mean of the tests. */
  function slopes(a, set, error, colour) {
    const { q, tests } = withoutStress(set), { centre } = scatter(set), ends = [Math.min(...tests.map(t => t[0])), Math.max(...tests.map(t => t[0]))].map(warmth);
    for (const k of [-2, 2]) a.line(ends.map(z => [z, Math.exp(q * z + k * error * (z - centre))]), { colour, width: 1.6, dash: true });
    a.line(ends.map(z => [z, Math.exp(q * z)]), { colour, width: 3 });
  }
  const heat = name => DATA().heats.find(h => h.name === name), product = name => DATA().products.find(p => p.name === name);
  const SOURCES = { "Type 304, 796": "[[@sikka-1977()]]", "Type 316, HEDL-2990": "[[@sikka-1980()]]", "Grade 91, F6": "[[@asayama-2007()]]", "2.25Cr-1Mo, 0.135 % C": "[[@klueh-1974()]]" };
  const warmAxes = (g, from, to, shown, low, high) => g.axes({ x: { from: warmth(from), to: warmth(to), ticks: shown.map(t => [warmth(t), String(t)]), label: "temperature in °C, on the scale of −1/([[$R]][[$T]])" }, y: { from: low, to: high, log: true, ticks: [[0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"]].filter(([y]) => y >= low), label: "[[$minrate]] [[$tr]] divided by its value at 649 °C" } });
  Book.figure("rupture-plane", {
    alt: "Partial residual plot: product of minimum creep rate and time to rupture without the effect of the stress against the temperature", height: 430,
    choices: { h: { label: "Heat", options: [["Type 304, 796", "Type 304, heat 796"], ["Type 316, HEDL-2990", "Type 316, heat HEDL-2990"], ["Grade 91, F6", "Grade 91, plate F6"], ["2.25Cr-1Mo, 0.135 % C", "2.25Cr-1Mo, 0.135 % C"]], value: "Type 304, 796" } },
    draw({ h }, g) {
      const a = warmAxes(g, 440, 780, [450, 500, 550, 600, 650, 700, 750], 0.004, 20), set = DATA().points[h];
      a.across(1, { colour: "ink" }); withoutStress(set).tests.forEach(([t, y]) => a.point(warmth(t), y, { colour: "blue", open: true, size: 4 })); slopes(a, set, heat(h).difference[1], "red");
    },
    legend: ({ h }) => [["open", "blue", `test, ${DATA().points[h].tests.length} in all. Its distance from the red line is the residual of the regression`], ["line", "red", "regression. Its slope is the coefficient [[$Q]] − [[$ruptureenergy]]"], ["dash", "red", "slopes that differ from it by two standard errors of the regression"], ["dash", "ink", "slope zero, as for one factor and a strength in proportion to [[$G]]"]],
    values: ({ h }) => { const { r, regression, flat } = scatter(DATA().points[h]); return [[pm(heat(h).difference), "[[$Q]] − [[$ruptureenergy]] with the standard error of the regression"], [num(r, 2), "correlation of ln([[$sigma]]/[[$G]]) and −1/([[$R]][[$T]]) in the tests"], [`${num(regression, 2)} and ${num(flat, 2)}`, "standard deviation of ln([[$minrate]] [[$tr]]) about the regression, and about a regression with slope zero"]]; },
    caption: ({ h }) => `Partial residual plot of measured points, creep tests of ${SOURCES[h]}. Each product [[$minrate]] [[$tr]] is divided by the value of equation [[:e1]] at the [[$sigma]]/[[$G]] of the test and at 649 °C. The effect of the temperature in this equation and the residual are left. The effect of the stress is estimated from the same tests, in which the stress is on average lower at the higher temperature. The standard error of the slope is therefore larger than the scatter of the points about the line suggests. The distances of the points from the line of slope zero are on average larger than the residuals of a regression with slope zero.${Math.max(...DATA().points[h].tests.map(t => t[0])) < REFERENCE ? " All tests of this heat lie below 649 °C, so that the slope has a meaning and the level has none." : ""}`
  });
  const PRODUCTS = [["Product 796P", "blue", false], ["Product K796", "red", true]];
  Book.figure("two-products", {
    alt: "Partial residual plot: product of minimum creep rate and time to rupture against the temperature for two products of heat 796", height: 430,
    draw(v, g) {
      const a = warmAxes(g, 470, 775, [482, 538, 593, 649, 704, 760], 0.01, 20), { pair } = DATA();
      a.across(1, { colour: "ink" });
      PRODUCTS.forEach(([name, c, open], i) => {
        const other = new Set(pair[PRODUCTS[1 - i][0]].tests.map(t => t[0])), aside = t => other.has(t) ? (i ? 0.0004 : -0.0004) : 0;
        withoutStress(pair[name]).tests.forEach(([t, y]) => a.point(warmth(t) + aside(t), y, { colour: c, open, size: 4 })); slopes(a, pair[name], product(name).difference[1], c);
      });
    },
    legend: () => PRODUCTS.flatMap(([name, c, open]) => [[open ? "open" : "dot", c, `${name.replace("Product", "product")}, ${DATA().pair[name].tests.length} tests`], ["line", c, "its regression"], ["dash", c, "slopes that differ from it by two standard errors"]]).concat([["dash", "ink", "slope zero, as for one factor and a strength in proportion to [[$G]]"]]),
    values: () => PRODUCTS.map(([name]) => [pm(product(name).difference), `[[$Q]] − [[$ruptureenergy]] of ${name.replace("Product", "product")}. Correlation of ln([[$sigma]]/[[$G]]) and −1/([[$R]][[$T]]): ${num(scatter(DATA().pair[name]).r, 2)}`]),
    caption: () => "Partial residual plot of measured points of Type 304 steel, heat 796, creep tests of [[@sikka-1977()]]. Each product [[$minrate]] [[$tr]] is divided by the value of the regression [[:e1]] of its own set at the [[$sigma]]/[[$G]] of the test and at 649 °C. The effect of the temperature in the regression and the residual are left. At the temperatures that both sets have, the points are moved slightly to the left and to the right. The standard errors are calculated from the scatter about each line and from the correlation of stress and temperature in the tests of each set. They do not contain the difference between the slopes of the two lines."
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
  if (typeof module !== "undefined") module.exports = { warmth, withoutStress, scatter, SOURCES, PRODUCTS };
}
