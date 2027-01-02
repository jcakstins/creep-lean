// Energy of the growth of cavities, from the energies of creep and of rupture of data/open-energies.json. The cavities themselves are drawn in tip-energy-proofs.js
{
  const POWERS = { two: 2 / 3, one: 1 }, growth = (h, k) => h.growth[k === "two" ? 0 : 1], DIFFUSION = 167, MEASURED = { Ni: [133.9, 8], Cr: [150.7, 9.6], Fe: [177, 17.2] }; // kJ/mol: value chosen by the source, and the measured values that it names, with their errors
  Book.figure("energies-of-growth", {
    alt: "Activation energies of the creep rate and of rupture for four austenitic heats, and the energy of cavity growth that follows from them", height: 420,
    choices: { k: { label: "Power *p* of the age", options: [["two", "*p* = 2/3, constant shape"], ["one", "*p* = 1"]] } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 0, to: 700, ticks: Book.ticks(...Book.range(0, 700, g.width < 600 ? 200 : 100)), label: "activation energy in kJ/mol" }, y: { from: 0, to: 4, label: "heat" }, box: [14, 34, g.width - 14, 370] });
      const span = (y, from, to, colour, width, more = "") => g.raw(`<path d="M${a.X(from).toFixed(1)} ${y}H${a.X(to).toFixed(1)}" stroke="var(--${colour})" stroke-width="${width}" ${more}/>`);
      const { Ni: [low], Fe: [high] } = MEASURED; a.area([[low, 0], [low, 4], [high, 4], [high, 0]], { colour: "gold", fade: 0.16 }); a.up(DIFFUSION, { colour: "gold", width: 2 });
      Book.data("open-energies").cavities.forEach((h, i) => {
        const y = a.Y(3.4 - i), all = [[h.q, "red", "*Q*_{1}"], [h.qt, "ink", "[[$ruptureenergy]]"], [growth(h, k), "blue", "*Q*_{2}"]]; g.text(a.X(690), y - 26, h.name, { at: "end" });
        span(y, h.qt[0], h.q[0], "violet", 1.5); span(y, growth(h, k)[0], h.qt[0], "blue", 1, 'stroke-dasharray="4 3"');
        for (const [[v, e], colour, name] of all) { span(y, v - e, v + e, colour, 2.5); if (!i) g.text(a.X(v), y + 25, name, { at: "middle" }); }
        g.raw(`<rect x="${(a.X(h.q[0]) - 6).toFixed(1)}" y="${y - 6}" width="12" height="12" fill="var(--red)" stroke="var(--bg)" stroke-width="1.5"/>`); g.dot(a.X(h.qt[0]), y, { colour: "ink" }); g.dot(a.X(growth(h, k)[0]), y, { colour: "blue", open: true });
      });
    },
    legend: () => [["full", "red", "*Q*_{1}: creep rate, from tests"], ["dot", "ink", "[[$ruptureenergy]]: reciprocal time to rupture, from tests"], ["open", "blue", "*Q*_{2}: growth of the cavities, from equation [[:e3]]"], ["line", "violet", "difference *Q*_{1} − [[$ruptureenergy]]"], ["dash", "blue", "the same difference, multiplied by 1/*p*"], ["dash", "gold", `${DIFFUSION} kJ/mol, value for diffusion along the grain boundaries of Types 304 and 316`], ["area", "gold", `range of the measured values from which it was chosen, from ${Book.num(MEASURED.Ni[0], 0)} for Ni to ${MEASURED.Fe[0]} kJ/mol for Fe, without their errors of ${MEASURED.Ni[1]} and ${Book.num(MEASURED.Fe[1], 0)} kJ/mol`]],
    values: ({ k }) => [[Book.num(1 / POWERS[k], 1), "1/*p*, the factor of the difference in equation [[:e3]]"], ...Book.data("open-energies").cavities.map(h => [growth(h, k).map(x => Book.num(x, 0)).join(" ± "), `*Q*_{2} of ${h.name}, kJ/mol`])],
    caption: () => "Calculation from equation [[:e3]] with the energies *Q*_{1} and [[$ruptureenergy]] at constant [[$sigma]]/[[$G]] from the tests of [[rupture-data]]. The short bars in the colour of a value are one standard error to each side. By equation [[:e2]] the energy of rupture lies between that of the formation and that of the growth of cavities, at distances in the ratio *p* : 1. The tests give the energies of creep, which the model takes for the formation, and of rupture. The model then places *Q*_{2} on the other side of [[$ruptureenergy]]. The value for diffusion is from [[@frost-1982(<work>chapter 8</work>)]]."
  });
  if (typeof module !== "undefined") module.exports = { POWERS, growth, DIFFUSION, MEASURED };
}
