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
}
