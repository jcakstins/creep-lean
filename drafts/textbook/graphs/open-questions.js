// Graphs of chapters 7 and 8
{
  const KINDS = { proved: "blue", supported: "gold", open: "violet" };
  const plain = s => s.replace(/[*{}]|_|\^/g, "").length;
  const wrap = (s, width) => { // lines of a label, about 7.1 px for a letter
    const lines = [""]; for (const w of s.split(" ")) { const k = lines.length - 1, t = lines[k] ? lines[k] + " " + w : w; if (plain(t) * 7.1 > width && lines[k]) lines.push(w); else lines[k] = t; } return lines;
  };
  const GROUPS = [
    ["Creep law", [
      ["proved", "*n* = *m* + 2 if no strength and no length of the material enters, in steady creep of parallel dislocations (4.1)", "scaling-law.html"],
      ["proved", "One strength that depends on temperature only: Δ*Q* = *θ* Δ*n* (4.3)", "temperature-test.html"],
      ["supported", "*n*_{i} is higher than *n*_{m} in one T91 tube (4.6)", "rapid-changes.html"],
      ["supported", "One strength of Grade 91 tubes and plates needs *θ* of 42 to 47 kJ/mol (4.5)", "exponent-data.html"],
      ["open", "8.2 Origin of *n*_{i} ≈ 10", "open-exponent.html"], ["open", "8.6 Number and nature of the state variables", "open-states.html"], ["open", "8.8 Creep at low stress", "open-low-stress.html"], ["open", "8.11 Steady state in three dimensions", "open-dislocations.html"]]],
    ["Cracks", [
      ["proved", "*n* ≥ 3: no energy flux into the tip in anti-plane shear, no mean flux in the opening mode, under the conditions of 2.1 and 2.3", "crack-tip-energy.html"],
      ["proved", "Least time for a given crack growth, under the conditions of chapter 3", "crack-life.html"],
      ["supported", "*Φ* follows *r*^{(n−3)/(n−1)} in the computed field for *n* = 4 (2.4)", "flux-numbers.html"],
      ["open", "8.3 Energy and length of the fracture zone", "open-fracture-zone.html"], ["open", "8.4 Exponent that applies at a crack tip", "open-tip-exponent.html"], ["open", "8.9 Energy flux without the envelope", "open-flux.html"], ["open", "8.10 Least life beyond steady creep", "open-life.html"]]],
    ["Heats and rupture", [
      ["proved", "Two heats differ by one factor on strength only if their exponents are equal at equal creep rate (6.1)", "two-heats.html"],
      ["supported", "One strength for each heat, constant in time, is not sufficient (6.4)", "composition-results.html"],
      ["supported", "*Q* of the creep rate is higher than *Q*_{t} of rupture in 12 of 16 heats (7.2)", "rupture-time-scale.html"],
      ["open", "8.1 One or two thermally activated rates", "open-rates.html"], ["open", "8.5 Second quantity that differs between heats", "open-heats.html"], ["open", "8.7 Strength from particles and solutes", "open-particles.html"]]]];
  const plan = w => { // position of each box
    const small = w < 600, gap = 22, cw = small ? w - 4 : (w - 2 * gap - 4) / 3, out = []; let low = 0;
    GROUPS.forEach(([name, items], c) => {
      const x = small ? 2 : 2 + c * (cw + gap); let y = small ? low + (c ? 34 : 0) : 0, last = "";
      out.push({ name, x, y: y + 15 }); y += 26;
      for (const [kind, t, to] of items) { if (last && kind !== last) { out.push({ arrow: true, x: x + cw / 2, y: y - 4 }); y += 22; } const lines = wrap(t, cw - 20), h = 14 + 19 * lines.length; out.push({ kind, lines, to, x, y, w: cw, h }); y += h + 7; last = kind; }
      low = Math.max(low, y);
    });
    return { out, height: low + 4 };
  };
  Book.figure("questions-map", {
    alt: "Map of the results that are proved, the results that are supported by data or calculation, and the eleven open questions that follow from them", height: w => plan(w).height,
    draw(v, g) {
      for (const b of plan(g.width).out) {
        if (b.name) g.text(b.x, b.y, b.name, { bold: true });
        else if (b.arrow) g.arrow(b.x, b.y, b.x, b.y + 21, { colour: "soft" });
        else {
          g.raw(`<a href="${b.to}"><rect x="${b.x}" y="${b.y}" width="${b.w}" height="${b.h}" rx="3" fill="${b.kind === "open" ? "var(--bg)" : "var(--wash)"}" stroke="var(--${KINDS[b.kind]})" stroke-width="2"/>`);
          b.lines.forEach((t, i) => g.text(b.x + 10, b.y + 20 + 19 * i, t, { halo: false, bold: b.kind === "open" })); g.raw("</a>");
        }
      }
    },
    legend: () => [["area", "blue", "proved in Lean, under the conditions of the section named"], ["area", "gold", "supported by data or by a calculation for the cases named in the section"], ["area", "violet", "open question of this chapter, numbered in the order of the text"], ["arrow", "soft", "the results above lead to the questions below"]],
    caption: () => "Map of the questions. Each box opens its section. *n*: stress exponent. *m*: power of the stress in the velocity of a dislocation. *Q*, *Q*_{t}: apparent activation energies of the minimum creep rate and of the reciprocal time to rupture. Δ: difference between two stresses at one temperature. *θ*: temperature dependence of a strength. *n*_{i}: exponent at constant microstructure. *n*_{m}: exponent of the minimum creep rate. *Φ*: energy flux through a circle of the radius *r* around the crack tip."
  });

  // 7 and 7.1 Exponent at a crack tip. L: logarithm of the rate over the adapted rate; X: logarithm of the stress over that at the start
  const ratio = v => v < 1 ? Book.num(v, v < 0.1 ? 3 : 2) : Book.num(v, v < 10 ? 1 : 0), excess = (P, d, L0) => X => L0 * Math.exp(-P * X) + d / P * (1 - Math.exp(-P * X));
  const CONTROL = { P: { label: "Group *Π*, adaptation per unit of ln *σ*", min: -2, max: 2, step: 0.1, value: 0.5, show: v => ratio(10 ** v) }, ni: { label: "Exponent at constant state *n*_{i}", min: 6, max: 16, step: 1, value: 10 }, nm: { label: "Exponent of the minimum creep rate *n*_{m}", min: 3, max: 6, step: 1, value: 5 } };
  Book.figure("exponent-regimes", {
    alt: "Mean stress exponent along the path of a material point against the group Pi, between the exponent at constant state and that of the minimum creep rate", height: 400,
    controls: { ni: CONTROL.ni, nm: CONTROL.nm, q: { label: "Increase of the stress along the path, *σ*_{1}/*σ*_{0}", min: 1.2, max: 5, step: 0.1, value: 2 } },
    draw({ ni, nm, q }, g) {
      const X = Math.log(q), high = 10 * (ni - nm), a = g.axes({ x: { from: 0.01, to: 1000, log: true, ticks: g.width < 600 ? [[0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"], [100, "100"], [1000, "1,000"]] : [[0.01, "0.01"], [0.1, "0.1"], [1, "1"], [10, "10"], [100, "100"], [1000, "1,000"]], label: "group *Π* = *h* @^{c} *r* / (*p* *v*)" }, y: { from: 0, to: 18, ticks: Book.ticks(0, 3, 6, 9, 12, 15, 18), label: "mean exponent ln(@^{c}_{1}/@^{c}_{0}) / ln(*σ*_{1}/*σ*_{0})" } });
      a.area([[0.01, 0], [0.01, 18], [0.1, 18], [0.1, 0]], { colour: "red", fade: 0.1 }); a.area([[high, 0], [high, 18], [1000, 18], [1000, 0]], { colour: "blue", fade: 0.1 });
      a.across(ni, { colour: "red" }); a.across(nm, { colour: "blue" }); a.curve(P => nm + (ni - nm) * (1 - Math.exp(-P * X)) / (P * X), { colour: "ink", width: 3 });
      a.label(0.0115, ni + 0.6, "*n*_{i}"); a.label(900, nm - 1.1, "*n*_{m}", { at: "end" });
    },
    legend: ({ ni, nm }) => [["line", "ink", "mean exponent for linear adaptation, equation (11) of section 7.1, start in the adapted state"], ["dash", "red", `exponent at constant state, *n*_{i} = ${ni}`], ["dash", "blue", `exponent of the minimum creep rate, *n*_{m} = ${nm}`], ["area", "red", "*Π* below 0.1"], ["area", "blue", `*Π* above 10 (*n*_{i} − *n*_{m}) = ${10 * (ni - nm)}`]],
    values: ({ ni, nm, q }) => [0.1, 1, 10].map(P => [Book.num(nm + (ni - nm) * (1 - Math.exp(-P * Math.log(q))) / (P * Math.log(q)), 1), `mean exponent for *Π* = ${P}`]),
    caption: () => "Calculation with invented exponents and a constant *Π*. No crack in a steel has been evaluated yet. *h*: adaptation per unit of creep strain. @^{c}: creep rate at the distance *r* from the tip. *v*: speed of the crack tip. *p*: power of the stress field *σ* ∝ *r*^{−p}. Index 0: start of the path, index 1: end."
  });
  Book.figure("crack-path", {
    alt: "A crack tip that moves to the right towards a material point, and the stress on the point against its distance from the tip", height: 430,
    controls: { r: { label: "Distance of the material point from the tip, *r*/*r*_{0}", min: 0.05, max: 1, step: 0.01, value: 0.4 } },
    choices: { f: { label: "Field", options: [["grow", "Growing crack, p = 1/(n − 1)"], ["still", "Stationary crack, p = 1/(n + 1)"]], value: "grow" } },
    draw({ r, f }, g) {
      const w = g.width, left = w < 600 ? 92 : 190, p = f === "grow" ? 1 / 9 : 1 / 11, a = g.axes({ x: { from: 0, to: 1.1, ticks: [[0, "0"], [0.5, "0.5"], [1, "1"]], label: "distance from the crack tip *r* / *r*_{0}" }, y: { from: 0.8, to: 2, ticks: [[1, "1.0"], [1.5, "1.5"], [2, "2.0"]], label: "stress *σ* / *σ*_{0}" }, box: [left, 34, w - 14, 220] });
      a.curve(x => x ** -p, { from: 0.0022, points: 600, colour: "red" }); a.point(r, r ** -p, { colour: "blue", size: 7 });
      const y = 345, t = a.X(0), x = a.X(r); g.raw(`<rect x="4" y="290" width="${w - 8}" height="110" fill="var(--wash)" stroke="var(--line)"/><path d="M4 ${y - 9}L${t} ${y}L4 ${y + 9}Z" fill="var(--bg)" stroke="var(--ink)" stroke-width="1.5"/>`);
      g.raw(`<path d="M${x.toFixed(1)} ${(a.Y(r ** -p) + 10).toFixed(1)}V222M${x.toFixed(1)} 272V${y - 8}" stroke="var(--soft)" stroke-dasharray="3 4"/>`);
      g.arrow(t + 4, y - 32, t + 44, y - 32, { colour: "ink", width: 2 }); g.text(t + 50, y - 27, "*v*"); g.dot(x, y, { colour: "blue", size: 7 });
      g.arrow(t + (x - t) / 2, y + 26, t + 2, y + 26, { colour: "soft", width: 1.3, head: 6 }); g.arrow(t + (x - t) / 2, y + 26, x - 2, y + 26, { colour: "soft", width: 1.3, head: 6 }); g.text(t + (x - t) / 2, y + 46, "*r*", { at: "middle" });
      g.text(10, 306, "crack");
    },
    legend: () => [["dot", "blue", "material point, at the same distance *r* in both parts"], ["line", "red", "stress ahead of the tip, *σ* ∝ *r*^{−p} with *n* = 10"], ["arrow", "ink", "speed *v* of the crack tip"]],
    values: ({ r, f }) => { const p = f === "grow" ? 1 / 9 : 1 / 11; return [[Book.num(r ** -p, 2), "stress *σ*/*σ*_{0}"], [Book.num(-p * Math.log(r), 2), "increase of ln *σ* since *r*_{0}"], [Book.num(10 * -p * Math.log(r), 1), "increase of ln @^{c} since *r*_{0} if the exponent is 10"]]; },
    caption: () => "Diagram and calculation. Above: stress on the line ahead of the tip. Below: body with the crack. The distance *r*_{0} is any reference distance inside the field. The distance *r* of the material point decreases at the rate *v* while the tip approaches."
  });
  Book.figure("exponent-path", {
    alt: "Creep rate against stress along the path of a material point, between the line of the adapted rate and the line at constant state", height: 440, controls: { ...CONTROL, L0: { label: "Excess at the start *L*_{0}", min: 0, max: 2, step: 0.1, value: 0 } },
    draw({ P, ni, nm, L0 }, g) {
      const k = 10 ** P, d = ni - nm, L = excess(k, d, L0), top = 2 * Math.ceil((ni * Math.log10(3) + L0 * Math.LOG10E) / 2), a = g.axes({ x: { from: 1, to: 3, log: true, ticks: Book.ticks(1, 1.5, 2, 2.5, 3), label: "stress *σ* / *σ*_{0}" }, y: { from: 1, to: 10 ** top, log: true, ticks: Book.decades(0, top, 2), label: "creep rate @^{c} / @^{c}_{a}(*σ*_{0})" } });
      const s = Book.range(0, 80).map(i => 3 ** (i / 80)), cap = v => Math.min(v, 10 ** top);
      a.area([...s.map(q => [q, q ** nm]), ...s.slice().reverse().map(q => [q, cap(Math.exp(L0) * q ** ni)])], { colour: "gold", fade: 0.18 });
      a.curve(q => q ** nm, { colour: "blue", dash: true }); a.curve(q => Math.exp(L0) * q ** ni, { colour: "red", dash: true }); a.curve(q => q ** nm * Math.exp(L(Math.log(q))), { colour: "ink", width: 3 }); a.point(1, Math.exp(L0), { colour: "ink" });
    },
    legend: ({ ni, nm }) => [["line", "ink", "creep rate along the path, equation (10)"], ["dash", "blue", `adapted rate @^{c}_{a}(*σ*), exponent *n*_{m} = ${nm}`], ["dash", "red", `constant state, exponent *n*_{i} = ${ni}`], ["area", "gold", "range that Theorem A permits"], ["dot", "ink", "start of the path"]],
    values: ({ P, ni, nm, L0 }) => { const k = 10 ** P, d = ni - nm, L = excess(k, d, L0)(Math.log(3)); return [[Book.num(ni - k * L, 1), "exponent d ln @^{c} / d ln *σ* at *σ* = 3 *σ*_{0}"], [Book.num(L, 2), "excess *L* at *σ* = 3 *σ*_{0}"], [Book.num(Math.max(L0, d / k), 2), "upper limit of *L* in Theorem C"]]; },
    caption: () => "Calculation for the law of linear adaptation, equation (9), with a constant group *Π* and invented exponents. @^{c}_{a}: adapted creep rate. *L*: logarithm of the creep rate divided by the adapted rate at the same stress."
  });
  const late = (P, d, k, L0) => { const out = [[0, L0]]; let L = L0, z = L0; for (let i = 1; i <= 800; i++) { const e = 0.0025, f = (u, v) => [d - P * v, k * (u - v)], [a, b] = f(L, z), [c, q] = f(L + a * e / 2, z + b * e / 2); L += c * e; z += q * e; out.push([i * e, L]); } return out; };
  Book.figure("exponent-overshoot", {
    alt: "Excess of the creep rate against the logarithm of the stress for a law that satisfies Theorem A and for a law with delay that violates its conditions", height: 380,
    controls: { k: { label: "Rate *k* of the delayed variable per unit of ln *σ*", min: 1, max: 40, step: 1, value: 3 } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 0, to: 2, ticks: [[0, "0"], [0.5, "0.5"], [1, "1.0"], [1.5, "1.5"], [2, "2.0"]], label: "ln(*σ*/*σ*_{0}) along the path" }, y: { from: -1.5, to: 2, ticks: Book.ticks(-1, 0, 1, 2), label: "excess *L* = ln(@^{c}/@^{c}_{a})" } });
      a.area([[0, 0], [2, 0], [2, -1.5], [0, -1.5]], { colour: "red", fade: 0.1 }); a.across(0, { colour: "blue" }); a.curve(excess(8, 2, 2), { colour: "ink" }); a.line(late(8, 2, k, 2), { colour: "red" });
    },
    legend: () => [["line", "ink", "linear adaptation: all conditions of Theorem A hold"], ["line", "red", "adaptation through a second variable with delay"], ["dash", "blue", "adapted rate, *L* = 0"], ["area", "red", "creep rate below the adapted rate, which Theorem A excludes under its conditions"]],
    values: ({ k }) => [[Book.num(Math.min(...late(8, 2, k, 2).map(q => q[1])), 2), "lowest excess *L* of the law with delay"]],
    caption: () => "Calculation with invented values: *n*_{i} − *n*_{m} = 2, *Π* = 8, *L*_{0} = 2. With a slow second variable the creep rate falls below the adapted rate while creep still hardens the material. The condition of Theorem A on creep below the adapted rate then fails, and so does its lower bound."
  });

  // 7.2 Temperature dependence of creep rate and rupture
  const GAS = 8.314462618e-3, STEEL = { "Type 304": "blue", "Type 316": "violet", "Grade 91": "red", "2.25Cr-1Mo": "gold" }, known = h => h.steel === "Grade 91" || h.steel === "Type 316";
  Book.figure("rupture-energies", {
    alt: "Difference of the activation energies of the minimum creep rate and of rupture for sixteen heats, with error bars", height: 620,
    draw(v, g) {
      const d = Book.data("open-energies").heats, small = g.width < 600, k = d.length, name = h => small ? h.name.replace("Type ", "").replace("Grade 91", "91").replace("2.25Cr-1Mo", "2.25Cr") : `${h.name} (${h.tests})`;
      const a = g.axes({ x: { from: -80, to: 280, ticks: small ? Book.ticks(0, 100, 200) : Book.ticks(-50, 0, 50, 100, 150, 200, 250), label: "difference *Q* − *Q*_{t} in kJ/mol" }, y: { from: k + 0.3, to: 0.3, ticks: d.map((h, i) => [i + 1, name(h)]), label: small ? "steel, heat" : "steel, heat and number of tests" }, box: [small ? 122 : 212, 34, g.width - 14, 570] });
      a.up(0, { colour: "ink" });
      d.forEach((h, i) => { const y = a.Y(i + 1); g.raw(`<path d="M${a.X(Math.max(-80, h.difference - 2 * h.error)).toFixed(1)} ${y.toFixed(1)}H${a.X(h.difference + 2 * h.error).toFixed(1)}" stroke="var(--${STEEL[h.steel]})" stroke-width="2.5"/>`); a.point(h.difference, i + 1, { colour: STEEL[h.steel], open: known(h), title: `${Math.round(h.difference)} ± ${Math.round(h.error)} kJ/mol` }); });
    },
    legend: () => [["dash", "ink", "*Q* = *Q*_{t}: one thermally activated factor, strengths proportional to the shear modulus"], ["dot", "blue", "Type 304"], ["open", "violet", "Type 316, seen before the criterion was fixed"], ["open", "red", "Grade 91, seen before the criterion was fixed"], ["dot", "gold", "2.25Cr-1Mo"], ["line", "soft", "range of two standard errors on each side"]],
    caption: () => "Preliminary evaluation of individual creep tests at equal *σ*/*G* (own regression with the data of chapter 9). *Q*: apparent activation energy of the minimum creep rate. *Q*_{t}: that of the reciprocal time to rupture. *G*: shear modulus. All heats with at least 15 tests at three temperatures or more below 800 °C. Errors from ordinary least squares with independent scatter."
  });
  const warm = ["soft", "gold", "blue", "red", "violet", "ink"];
  Book.figure("rupture-product", {
    alt: "Product of minimum creep rate and time to rupture against stress over shear modulus at several temperatures", height: 430,
    choices: { h: { label: "Heat", options: [["796P", "Type 304, heat 796"], ["HEDL-2990", "Type 316, heat HEDL-2990"], ["F6", "Grade 91, plate F6"], ["0.135 % C", "2.25Cr-1Mo, 0.135 % C"]], value: "796P" } },
    draw({ h }, g) {
      const d = Book.data("open-energies").points[h], ts = [...new Set(d.tests.map(t => t[0]))].sort((a, b) => a - b), a = g.axes({ x: { from: 0.8, to: 10, log: true, ticks: Book.ticks(1, 2, 5, 10), label: "stress over modulus *σ*/*G* in 10^{−3}" }, y: { from: 0.001, to: 1, log: true, ticks: [[0.001, "0.001"], [0.01, "0.01"], [0.1, "0.1"], [1, "1"]], label: "product @^{c}_{min} *t*_{r}" } });
      const [c, n, q] = d.slopes;
      ts.forEach((t, i) => { const own = d.tests.filter(u => u[0] === t), x = own.map(u => u[1]), f = s => Math.exp(c + n * Math.log(s / 1000) - q / GAS * (1 / (t + 273.15) - 1 / d.mean)); if (Math.max(...x) > Math.min(...x)) a.curve(f, { from: Math.min(...x), to: Math.max(...x), colour: warm[i], width: 2 }); for (const u of own) a.point(u[1], u[2] * u[3], { colour: warm[i], size: 5 }); });
    },
    legend: ({ h }) => { const d = Book.data("open-energies").points[h], ts = [...new Set(d.tests.map(t => t[0]))].sort((a, b) => a - b); return [...ts.map((t, i) => ["dot", warm[i], `${t} °C, ${d.tests.filter(u => u[0] === t).length} tests`]), ["line", "ink", "regression (11), one line for each temperature in its colour"]]; },
    values: ({ h }) => { const d = Book.data("open-energies"), r = d.heats.find(x => x.name.endsWith(", " + h)); return [[`${Math.round(r.difference)} ± ${Math.round(r.error)} kJ/mol`, "*Q* − *Q*_{t} at equal *σ*/*G*"], [`${Book.num(r.dn, 2)} ± ${Book.num(r.dn_error, 2)}`, "*n* − *n*_{t}, slope of the lines"]]; },
    caption: () => "Measured points, source: chapter 9. If one thermally activated factor governs creep and rupture and the strengths are proportional to the shear modulus *G*, the points of all temperatures lie on one curve. @^{c}_{min}: minimum creep rate. *t*_{r}: time to rupture."
  });
  Book.figure("rupture-two-factors", {
    alt: "Time to rupture against minimum creep rate at three temperatures for one factor and for two factors", height: 450,
    controls: { q: { label: "Activation energy *Q*_{2} of the changes up to rupture in kJ/mol", min: 250, max: 450, step: 10, value: 300 }, m: { label: "Ratio of the exponents *n*_{t}/*n*", min: 0.7, max: 1, step: 0.05, value: 0.9 } },
    draw({ q, m }, g) {
      const e = t => -1 / GAS * (1 / (t + 273.15) - 1 / 873.15), a = g.axes({ x: { from: 1e-4, to: 1e3, log: true, ticks: Book.decades(-4, 3), label: "minimum creep rate @^{c}_{min} / @^{c}_{0}" }, y: { from: 1e-3, to: 1e4, log: true, ticks: Book.decades(-3, 4), label: "time to rupture *t*_{r} / *t*_{0}" } });
      const at = (t, u) => [Math.exp(400 * e(t) + 8 * Math.log(u)), Math.exp(-q * e(t) - 8 * m * Math.log(u))];
      for (const u of [0.7, 1, 1.4]) a.line([550, 600, 650].map(t => at(t, u)), { colour: "soft", dash: true, width: 1.5 });
      [[550, "gold"], [600, "blue"], [650, "red"]].forEach(([t, c]) => { a.line(Book.range(0, 20).map(i => at(t, 0.6 * (1.5 / 0.6) ** (i / 20))), { colour: c, width: 3 }); for (const u of [0.7, 1, 1.4]) a.point(...at(t, u), { colour: c, size: 5 }); });
    },
    legend: () => [["line", "gold", "550 °C"], ["line", "blue", "600 °C"], ["line", "red", "650 °C"], ["dot", "ink", "tests at *σ*/*s* of 0.7, 1 and 1.4 times the reference value"], ["dash", "soft", "equal *σ*/*s* at three temperatures, slope −*Q*_{2}/*Q*_{1}"]],
    values: ({ q, m }) => [[Book.num(m, 2), "slope *n*_{t}/*n* along the stress"], [Book.num(q / 400, 2), "slope *Q*_{2}/*Q*_{1} along the temperature"], [q === 400 ? "one factor" : "two factors", Math.abs(q / 400 - m) < 0.013 ? "one Monkman-Grant line for all temperatures" : "one Monkman-Grant line for each temperature"]],
    caption: () => "Calculation with invented values: *Q*_{1} = 400 kJ/mol for creep, *n* = 8, equations (7) and (8). *s*: characteristic strength. @^{c}_{0} and *t*_{0}: values at 600 °C and the reference value of *σ*/*s*. For *Q*_{2} = *Q*_{1} both rates have one factor."
  });

  // 8 Open questions
  Book.figure("constant-state", {
    alt: "Creep rate against stress at constant microstructure for three laws with the same exponent at the reference stress", height: 430,
    controls: { n: { label: "Exponent *n*_{i} at the reference stress", min: 8, max: 14, step: 1, value: 11 }, k: { label: "Exponent *k* of the law without obstacles", min: 1, max: 4, step: 1, value: 3 } },
    draw({ n, k }, g) {
      const a = g.axes({ x: { from: 0.6, to: 1.4, log: true, ticks: [[0.6, "0.6"], [0.7, "0.7"], [0.8, "0.8"], [0.9, "0.9"], [1, "1"], [1.2, "1.2"], [1.4, "1.4"]], label: "stress after the change *σ* / *σ*_{0}" }, y: { from: 1e-4, to: 1e2, log: true, ticks: Book.decades(-4, 2), label: "creep rate at constant state @^{c} / @^{c}_{0}" } }), s = 1 - k / n;
      a.area([[0.8, 1e-4], [0.8, 1e2], [1.25, 1e2], [1.25, 1e-4]], { colour: "soft", fade: 0.1 });
      a.curve(x => x > s ? Math.max(((x - s) / (1 - s)) ** k, 1e-5) : 1e-5, { colour: "red", points: 500 }); a.curve(x => x ** n, { colour: "blue" }); a.curve(x => x ** k * Math.exp((n - k) * (x - 1)), { colour: "gold" }); a.point(1, 1, { colour: "ink" });
    },
    legend: ({ n, k }) => [["line", "red", `(a) threshold stress *σ*_{th} = (1 − *k*/*n*_{i}) *σ*_{0} = ${Book.num(1 - k / n, 2)} *σ*_{0}`], ["line", "blue", "(b) wide distribution of strengths: constant exponent"], ["line", "gold", "(c) thermally activated bypass of obstacles of one strength"], ["dot", "ink", "state before the change, at the stress *σ*_{0}"], ["area", "soft", "changes of the stress by 20 % down and 25 % up"]],
    values: ({ n, k }) => { const s = 1 - k / n, x = 0.8; return [[x > s ? Book.num(((x - s) / (1 - s)) ** k / x ** n, 2) : "0", "rate of law (a) over that of (b) after a reduction by 20 %"], [Book.num(x ** k * Math.exp((n - k) * (x - 1)) / x ** n, 2), "rate of law (c) over that of (b) after a reduction by 20 %"]]; },
    caption: () => "Calculation for the laws (1) with the same exponent *n*_{i} at *σ*_{0}. Small changes of the stress do not separate the laws, large ones do. @^{c}_{0}: creep rate at *σ*_{0} before the change."
  });
  Book.figure("zone-energy", {
    alt: "Energy flux through a circle around the tip of a growing crack against its radius, for a selected exponent", height: 420,
    controls: { n: { label: "Stress exponent *n* in the field at the tip", min: 4, max: 15, step: 1, value: 5 }, d: { label: "Energy *Γ* that fracture needs, relative to *Φ*(*r*_{1})", min: 0.05, max: 1, step: 0.05, value: 0.3 } },
    draw({ n, d }, g) {
      const a = g.axes({ x: { from: 1e-4, to: 1, log: true, ticks: Book.decades(-4, 0), label: "radius *r* / *r*_{1}" }, y: { from: 0.001, to: 2, log: true, ticks: [[0.001, "0.001"], [0.01, "0.01"], [0.1, "0.1"], [1, "1"]], label: "energy flux *Φ*(*r*) / *Φ*(*r*_{1})" } }), c = (n - 3) / (n - 1), z = d ** (1 / c);
      if (z > 1e-4) a.area([[1e-4, 0.001], [1e-4, 2], [z, 2], [z, 0.001]], { colour: "red", fade: 0.1 }); a.across(d, { colour: "red" }); a.curve(r => r ** c, { colour: "blue", width: 3 }); if (z > 1e-4) a.point(z, d, { colour: "ink" });
    },
    legend: () => [["line", "blue", "energy flux through the circle, *Φ* ∝ *r*^{(n−3)/(n−1)}"], ["dash", "red", "energy per crack area that the fracture process needs, *Γ*"], ["dot", "ink", "smallest fracture zone *r*_{0} that receives *Γ*"], ["area", "red", "zones that receive less than *Γ*"]],
    values: ({ n, d }) => { const c = (n - 3) / (n - 1), z = d ** (1 / c); return [[Book.num(c, 2), "power (*n* − 3)/(*n* − 1)"], [z < 0.001 ? Book.num(z * 1e4, 2) + " · 10^{−4}" : Book.num(z, 3), "smallest zone *r*_{0}/*r*_{1}"]]; },
    caption: () => "Calculation by scaling for the asymptotic field of a growing crack in steady power-law creep, equation (1) of section 8.3. *r*_{1}: a reference radius inside this field. The use of a fracture zone with a fixed energy demand is a proposal, not a result."
  });
}
