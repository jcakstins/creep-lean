// Graphs of the open questions
{
  const KINDS = { proved: "blue", supported: "gold", open: "violet" };
  const plain = s => s.replace(/[*{}]|_|\^/g, "").length;
  const wrap = (s, width) => { // lines of a label, about 7.1 px for a letter
    const lines = [""]; for (const w of s.split(" ")) { const k = lines.length - 1, t = lines[k] ? lines[k] + " " + w : w; if (plain(t) * 7.1 > width && lines[k]) lines.push(w); else lines[k] = t; } return lines;
  };
  const GROUPS = [
    ["Creep law", [
      ["proved", "[[$n]] = [[$velocitypower]] + 2 if no strength and no length of the material enters, in steady creep of parallel dislocations ([[#scaling-law]])", "scaling-law.html"],
      ["proved", "One strength that depends on temperature only: Δ[[$Q]] = [[$strengthdrop]] Δ[[$n]] ([[#temperature-test]])", "temperature-test.html"],
      ["supported", "[[$rapidexponent]] − [[$minexponent]] of one T91 tube is 1.7 to 5.1 standard errors ([[#rapid-changes]])", "rapid-changes.html"],
      ["supported", "One strength of Grade 91 tubes and plates needs [[$strengthdrop]] of 42 to 47 kJ/mol ([[#exponent-data]])", "exponent-data.html"],
      ["open", "[[#open-exponent]] Origin of [[$rapidexponent]] ≈ 10", "open-exponent.html"], ["open", "[[#open-states]] Number and nature of the state variables", "open-states.html"], ["open", "[[#open-low-stress]] Creep at low stress", "open-low-stress.html"], ["open", "[[#open-dislocations]] Steady state in three dimensions", "open-dislocations.html"]]],
    ["Cracks", [
      ["proved", "[[$n]] ≥ 3: no energy flux into the tip in anti-plane shear, no mean flux in the opening mode, under the conditions of [[#antiplane-proof]] and [[#opening-mode-proof]]", "crack-tip-energy.html"],
      ["proved", "Least time for a given crack growth, under the conditions of [[crack-life]]", "crack-life.html"],
      ["supported", "[[$flux]] falls with the power 0.30 of [[$r]] in the computed anti-plane field for [[$n]] = 4. By scaling: 0.33 ([[#flux-numbers]])", "flux-numbers.html"],
      ["open", "[[#open-fracture-zone]] Energy and length of the fracture zone", "open-fracture-zone.html"], ["open", "[[#open-tip-exponent]] Exponent that applies at a crack tip", "open-tip-exponent.html"], ["open", "[[#open-flux]] Energy flux without an envelope", "open-flux.html"], ["open", "[[#open-life]] Least life beyond steady creep", "open-life.html"]]],
    ["Heats and rupture", [
      ["proved", "Two heats differ by one factor on strength only if their exponents are equal at equal creep rate ([[#two-heats]])", "two-heats.html"],
      ["supported", "One factor on strength and one on time for each heat are not sufficient for the lives of 2.25Cr, 9Cr and 12Cr steels, under the assumptions of [[#regression]] ([[#composition-results]])", "composition-results.html"],
      ["supported", "[[$Q]] of the creep rate exceeds [[$ruptureenergy]] of rupture by more than two standard errors in 11 of 15 heats ([[#rupture-data]])", "rupture-data.html"],
      ["open", "[[#open-rates]] One or two thermally activated rates", "open-rates.html"], ["open", "[[#open-heats]] Further quantity that differs between heats", "open-heats.html"], ["open", "[[#open-particles]] Strength from particles and solutes", "open-particles.html"]]]];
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
    legend: () => [["area", "blue", "proved in Lean, under the conditions of the section named"], ["area", "gold", "supported by data or by a calculation for the cases named in the section, not proved"], ["area", "violet", "open question of this chapter, numbered in the order of the text"], ["arrow", "soft", "the results above lead to the questions below"]],
    caption: () => "Map of the questions. Each box opens its section. [[$n]]: stress exponent. [[$velocitypower]]: power of the stress in the velocity of a dislocation. [[$Q]], [[$ruptureenergy]]: apparent activation energies of the minimum creep rate and of the reciprocal time to rupture. Δ: difference between two stresses at one temperature. [[$strengthdrop]]: temperature dependence of a strength. [[$rapidexponent]]: exponent at constant microstructure. [[$minexponent]]: exponent of the minimum creep rate. *[[$flux]]*: energy flux through a circle of the radius [[$r]] around the crack tip."
  });

  Book.figure("constant-state", {
    alt: "Creep rate against stress at constant microstructure for three laws with the same exponent at the reference stress", height: 430,
    controls: { n: { label: "Exponent [[$rapidexponent]] at the reference stress", min: 8, max: 14, step: 1, value: 11 }, k: { label: "Exponent [[$baseexponent]] of the law without obstacles", min: 1, max: 4, step: 1, value: 3 } },
    draw({ n, k }, g) {
      const a = g.axes({ x: { from: 0.6, to: 1.4, log: true, ticks: [[0.6, "0.6"], [0.7, "0.7"], [0.8, "0.8"], [0.9, "0.9"], [1, "1"], [1.2, "1.2"], [1.4, "1.4"]], label: "stress after the change [[$sigma]] / [[$sigma]]_{0}" }, y: { from: 1e-4, to: 1e2, log: true, ticks: Book.decades(-4, 2), label: "creep rate at constant state [[$rate]] / [[$rate]]_{0}" } }), s = 1 - k / n;
      a.area([[0.8, 1e-4], [0.8, 1e2], [1.25, 1e2], [1.25, 1e-4]], { colour: "soft", fade: 0.1 });
      a.curve(x => x > s ? Math.max(((x - s) / (1 - s)) ** k, 1e-5) : 1e-5, { colour: "red", points: 500 }); a.curve(x => x ** n, { colour: "blue" }); a.curve(x => x ** k * Math.exp((n - k) * (x - 1)), { colour: "gold" }); a.point(1, 1, { colour: "ink" });
    },
    legend: ({ n, k }) => [["line", "red", `(a) threshold stress [[$sigma]]_{th} = (1 − [[$baseexponent]]/[[$rapidexponent]]) [[$sigma]]_{0} = ${Book.num(1 - k / n, 2)} [[$sigma]]_{0}`], ["line", "blue", "(b) wide distribution of strengths: constant exponent"], ["line", "gold", "(c) thermally activated bypass of obstacles of one strength"], ["dot", "ink", "state before the change, at the stress [[$sigma]]_{0}"], ["area", "soft", "changes of the stress by 20 % down and 25 % up"]],
    values: ({ n, k }) => { const s = 1 - k / n, x = 0.8; return [[x > s ? Book.num(((x - s) / (1 - s)) ** k / x ** n, 2) : "0", "rate of law (a) over that of (b) after a reduction by 20 %"], [Book.num(x ** k * Math.exp((n - k) * (x - 1)) / x ** n, 2), "rate of law (c) over that of (b) after a reduction by 20 %"], [Book.num(Math.max(1.5 * x ** (n / k) - 0.5, 0) ** k / 0.7 ** n, 2), "the same for (a) at 0.7 [[$sigma]]_{0}, if [[$sigma]]_{th} is fitted so that (a) and (b) agree at 0.8 [[$sigma]]_{0}"], [Book.num((x ** 1.5 / 0.7) ** (n - k), 2), "the same for (c) at 0.7 [[$sigma]]_{0}, if *c* is fitted so that (c) and (b) agree at 0.8 [[$sigma]]_{0}"]]; },
    caption: () => "Calculation for the laws [[:e1]] with the same exponent [[$rapidexponent]] at [[$sigma]]_{0}. Small changes of the stress do not separate the laws. Large ones separate (a) from the others. Laws (b) and (c) differ little if the exponent is fitted as well. [[$rate]]_{0}: creep rate at [[$sigma]]_{0} before the change."
  });
  Book.figure("zone-energy", {
    alt: "Energy flux through a circle around the tip of a growing crack against its radius, for a selected exponent", height: 420,
    controls: { n: { label: "Stress exponent [[$n]] in the field at the tip", min: 4, max: 15, step: 1, value: 5 }, d: { label: "Energy *Γ* that fracture needs, relative to *[[$flux]]*([[$r]]_{1})", min: 0.05, max: 1, step: 0.05, value: 0.3 } },
    draw({ n, d }, g) {
      const a = g.axes({ x: { from: 1e-4, to: 1, log: true, ticks: Book.decades(-4, 0), label: "radius [[$r]] / [[$r]]_{1}" }, y: { from: 0.001, to: 2, log: true, ticks: [[0.001, "0.001"], [0.01, "0.01"], [0.1, "0.1"], [1, "1"]], label: "energy flux *[[$flux]]*([[$r]]) / *[[$flux]]*([[$r]]_{1})" } }), c = (n - 3) / (n - 1), z = d ** (1 / c);
      if (z > 1e-4) a.area([[1e-4, 0.001], [1e-4, 2], [z, 2], [z, 0.001]], { colour: "red", fade: 0.1 }); a.across(d, { colour: "red" }); a.curve(r => r ** c, { colour: "blue", width: 3 }); if (z > 1e-4) a.point(z, d, { colour: "ink" });
    },
    legend: () => [["line", "blue", "energy flux through the circle, *[[$flux]]* ∝ [[$r]]^{([[$n]]−3)/([[$n]]−1)}"], ["dash", "red", "energy per crack area that the fracture process needs, *Γ*"], ["dot", "ink", "smallest fracture zone [[$r]]_{0} that receives *Γ*"], ["area", "red", "zones that receive less than *Γ*"]],
    values: ({ n, d }) => { const c = (n - 3) / (n - 1), z = d ** (1 / c); return [[Book.num(c, 2), "power ([[$n]] − 3)/([[$n]] − 1)"], [z < 0.001 ? Book.num(z * 1e4, 2) + " · 10^{−4}" : Book.num(z, 3), "smallest zone [[$r]]_{0}/[[$r]]_{1}"]]; },
    caption: () => "Calculation by scaling for the asymptotic field of a growing crack in steady power-law creep, equation [[:e1]]. [[$r]]_{1}: a reference radius inside this field. The use of a fracture zone with a fixed energy demand is a proposal, not a result."
  });
}
