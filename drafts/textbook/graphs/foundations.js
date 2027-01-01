// Graphs of chapter 1
{
  const places = Book.range(0, 80).map(i => [(i * 0.754878 + 0.5) % 1, (i * 0.56984 + 0.5) % 1]);
  Book.figure("dislocation-box", {
    alt: "Crystal with moving dislocations whose number and velocity increase with stress", height: 300,
    controls: { q: { label: "Stress relative to the reference stress, *σ*/*σ*_{0}", min: 1, max: 3, step: 0.1, value: 1.5 } },
    draw({ q }, g) {
      const w = g.width, h = g.height;
      g.raw(`<rect x="26" y="34" width="${w - 52}" height="${h - 68}" fill="var(--wash)" stroke="var(--ink)"/>`);
      g.arrow(w / 2 - 20 * q, 18, w / 2 + 20 * q, 18, { colour: "red", width: 2.5 }); g.arrow(w / 2 + 20 * q, h - 14, w / 2 - 20 * q, h - 14, { colour: "red", width: 2.5 });
      g.text(w / 2 + 20 * q + 10, 23, `*σ* = ${Book.num(q, 1)} *σ*_{0}`);
      places.slice(0, Math.round(7 * q * q)).forEach(([x, y], i) => {
        const px = 62 + x * (w - 124), py = 62 + y * (h - 120), d = i % 2 ? -1 : 1;
        g.raw(`<path d="M${px - 7} ${py + 5}h14M${px} ${py + 5}v-13" transform="${d < 0 ? `rotate(180 ${px} ${py})` : ""}" stroke="var(--blue)" stroke-width="2.5"/>`);
        g.arrow(px + d * 10, py, px + d * (10 + 12 * q), py, { colour: "soft", width: 1.5, head: 5 });
      });
    },
    legend: () => [["tee", "blue", "dislocation, seen along its line. Number in proportion to the density *ρ*"], ["arrow", "soft", "velocity *v*"], ["arrow", "red", "applied stress *σ*"]],
    values: ({ q }) => [[Book.num(q ** 2, 1), "density *ρ*/*ρ*_{0} = (*σ*/*σ*_{0})^{2}"], [Book.num(q, 1), "velocity *v*/*v*_{0} = *σ*/*σ*_{0}"], [Book.num(q ** 3, 1), "creep rate @^{c} / @^{c}_{0} = (*σ*/*σ*_{0})^{3}"]],
    caption: () => "Schematic. The index 0 denotes the values at the reference stress *σ*_{0}."
  });
  Book.figure("norton-slopes", {
    alt: "Creep rate against stress with logarithmic axes for the exponents 3, 5 and a selected one", height: 360,
    controls: { n: { label: "Stress exponent *n*", min: 3, max: 20, step: 1, value: 10 } },
    draw({ n }, g) {
      const a = g.axes({ x: { from: 0.5, to: 2, log: true, ticks: Book.ticks(0.5, 0.7, 1, 1.4, 2), label: "stress *σ* / *σ*_{0}" }, y: { from: 1e-4, to: 1e4, log: true, ticks: Book.decades(-4, 4, 2), label: "creep rate @^{c} / @^{c}(*σ*_{0})" } });
      a.curve(x => x ** 3, { colour: "ink", dash: true }); a.curve(x => x ** 5, { colour: "gold" }); a.curve(x => x ** n, { colour: "blue", width: 3 }); a.point(1, 1, { colour: "ink" });
    },
    legend: ({ n }) => [["line", "blue", `selected exponent, *n* = ${n}`], ["line", "gold", "*n* = 5, upper value of common models"], ["dash", "ink", "*n* = 3, natural creep law"], ["dot", "ink", "reference stress *σ*_{0}"]],
    values: ({ n }) => [[n < 14 ? Book.num(1.1 ** n, 1) : Book.num(1.1 ** n, 0), "factor on the creep rate for a stress that is higher by 10 %"]],
    caption: () => "Norton law @^{c} = *A* *σ*^{n} with logarithmic axes. The exponent *n* is the slope."
  });
}
