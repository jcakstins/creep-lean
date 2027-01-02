// Graphs of [[open-flux]]: the limit of the flux at the tip and the envelope of the stress.
{
  /** Assumed flux through the circle with the radius r, both relative to the edge of the disc. F is its limit at the tip. */
  const flux = F => r => F + (1 - F) * Math.sqrt(r), OUTER = 0.75, bound = F => flux(F)(0.5) - (1 - F);
  Book.figure("flux-limit", {
    alt: "A disc around the crack tip with the ring between two circles, and the flux through a circle against its radius with its limit at the tip", height: w => w < 600 ? 690 : 400,
    controls: { F: { label: "Limit at the tip [[$flux]]_{0}/[[$flux]]([[$disc]])", min: 0, max: 0.6, step: 0.05, value: 0.2 }, r: { label: "Radius of the inner circle [[$r]]_{1}/[[$disc]]", min: 0.02, max: 0.5, step: 0.02, value: 0.3 } },
    draw({ F, r }, g) {
      const small = g.width < 600, w = small ? g.width : g.width * 0.42, x = w / 2, y = small ? 145 : 170, R = 128, f = flux(F), circle = (q, colour, more = "") => `<circle cx="${x}" cy="${y}" r="${(q * R).toFixed(1)}" fill="none" stroke="var(--${colour})" ${more}/>`;
      g.raw(`<circle cx="${x}" cy="${y}" r="${R}" fill="var(--wash)" stroke="var(--soft)"/>` + circle((OUTER + r) / 2, "gold", `stroke-opacity=".4" stroke-width="${((OUTER - r) * R).toFixed(1)}"`) + circle(OUTER, "blue", 'stroke-width="2.5"') + circle(r, "red", 'stroke-width="2.5"'));
      g.raw(`<path d="M${x - R} ${y - 5}L${x} ${y}L${x - R} ${y + 5}Z" fill="var(--bg)" stroke="var(--ink)" stroke-width="2"/>`); const at = (q, d) => [x + q * R * Math.cos(d), y - q * R * Math.sin(d)];
      for (const d of [-0.5, 0.5]) { const [a, b] = at(r, d), [c, e] = at(Math.max(r - 0.2, 0.02), d); if (r > 0.24) g.arrow(a, b, c, e, { colour: "red", width: 2 }); const [p, q] = at(1, d), [s, t] = at(OUTER, d); g.arrow(p, q, s, t, { colour: "blue", width: 2 }); }
      g.text(...at(OUTER + 0.04, 1.2), "[[$r]]_{2}"); g.text(...at(r + 0.09, 2.1), "[[$r]]_{1}", { at: "end" }); g.text(...at(1.1, -0.95), "[[$disc]]");
      const a = g.axes({ box: [small ? 54 : w + 66, small ? 330 : 34, g.width - 14, g.height - 50], x: { from: 0, to: 1, ticks: Book.ticks(0, 0.25, 0.5, 0.75, 1), label: "radius of the circle [[$r]]/[[$disc]]" }, y: { from: -0.4, to: 1.1, ticks: [[0, "0"], [0.5, "0.5"], [1, "1"]], label: "flux [[$flux]]([[$r]])/[[$flux]]([[$disc]])" } });
      a.across(0, { colour: "soft", dash: false, width: 1 }); a.across(bound(F), { colour: "violet" });
      a.curve(f, { from: 1e-6, colour: "ink", points: 400 }); a.line([[r, f(r)], [r, f(OUTER)]], { colour: "gold", width: 4 }); a.line([[r, f(OUTER)], [OUTER, f(OUTER)]], { colour: "soft", width: 1.5 }); a.point(OUTER, f(OUTER), { colour: "blue" }); a.point(r, f(r), { colour: "red" }); a.point(0, F, { colour: "ink", open: true });
    },
    legend: () => [["line", "ink", "flux through a circle, assumed"], ["dot", "blue", "flux through the circle with the radius [[$r]]_{2}"], ["dot", "red", "flux through the circle with the radius [[$r]]_{1}"], ["thick", "gold", "difference of the two values, equation [[:e1]]: dissipation in the ring divided by the speed [[$speed]]. The grey line carries the value at [[$r]]_{2} to [[$r]]_{1}"], ["area", "gold", "ring between the two circles"], ["arrow", "blue", "direction of the energy flux, through both circles"], ["open", "ink", "limit [[$flux]]_{0} at the tip"], ["dash", "violet", "lower bound [[$flux]]([[$disc]]/2) − *M*"]],
    values: ({ F, r }) => [[Book.num(flux(F)(OUTER) - flux(F)(r), 2), "([[$flux]]([[$r]]_{2}) − [[$flux]]([[$r]]_{1}))/[[$flux]]([[$disc]])"], [Book.num(bound(F), 2), "lower bound/[[$flux]]([[$disc]])"]],
    caption: () => "The course of the flux is assumed, [[$flux]]_{0} + ([[$flux]]([[$disc]]) − [[$flux]]_{0})([[$r]]/[[$disc]])^{1/2}, and is not that of a calculated field. It falls towards the tip and stays above the bound, so that it has a limit. *M* is here the difference [[$flux]]([[$disc]]) − [[$flux]]_{0}. The statement does not say how large the limit is. Whether it is zero under the conditions of the conjectures is the open question."
  });

  /** Assumed largest stress on the circle with the radius r: a power with three peaks of the relative height h. */
  const PEAKS = [0.003, 0.025, 0.2], POWER = 1 / 3, HIGHEST = 2 / POWER - 1, largest = h => r => r ** -POWER * (1 + h * PEAKS.reduce((s, p) => s + Math.exp(-((Math.log(r / p) / 0.28) ** 2)), 0));
  /** Smallest function that does not increase with r and is nowhere below f, on a list of distances in increasing order. */
  const envelope = (f, list) => { let top = 0; return [...list].reverse().map(r => [r, (top = Math.max(top, f(r)))]).reverse(); };
  const distances = Book.range(0, 900).map(i => 10 ** (-3 + 3 * i / 900));
  Book.figure("envelope-of-stress", {
    alt: "Largest stress on a circle around the tip against the distance, with peaks, and a function above it that does not increase with the distance", height: 430,
    controls: { h: { label: "Height of the peaks, relative to the stress around them", min: 0, max: 4, step: 0.25, value: 2 } },
    draw({ h }, g) {
      const a = g.axes({ x: { from: 1e-3, to: 1, log: true, ticks: Book.decades(-3, 0), label: "distance from the tip [[$pointdistance]]/[[$disc]]" }, y: { from: 0.5, to: 50, log: true, ticks: Book.ticks(0.5, 1, 2, 5, 10, 20, 50), label: "stress, relative to a constant stress" } }), f = largest(h), top = envelope(f, distances);
      a.area([...top, ...distances.map(r => [r, f(r)]).reverse()], { colour: "red", fade: 0.18 }); a.line(top, { colour: "red", width: 7, fade: 0.5 }); a.line(distances.map(r => [r, f(r)]), { colour: "blue" });
    },
    legend: () => [["line", "blue", "largest stress |[[$shear]]| on the circle with the radius [[$pointdistance]], assumed"], ["thick", "red", "smallest function that does not increase with [[$pointdistance]] and is nowhere below the blue line. Where no red area is shown both coincide"], ["area", "red", "difference between both"]],
    caption: () => `Sketch with an assumed stress, which is not a calculated field. Outside the peaks the stress is proportional to [[$pointdistance]]^{−1/3}. For such a power the integral [[:e3]] can be finite only for [[$n]] < ${Book.num(HIGHEST, 0)}, whereas the conjecture concerns every [[$n]] ≥ 3. Each peak stands for a small region of high stress near the tip. An envelope [[$envelope]]([[$pointdistance]]) has to stay above such a peak at all smaller distances as well. The conjecture says that there is an envelope for which the integral [[:e3]] is finite. This is not proved, and the figure does not show it.`
  });

  if (typeof module !== "undefined") module.exports = { flux, OUTER, bound, POWER, HIGHEST, largest, envelope, distances };
}
