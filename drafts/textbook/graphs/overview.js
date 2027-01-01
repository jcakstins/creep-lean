// Map of the book on the first page
Book.figure("book-map", {
  alt: "Creep test and cracked component with the chapters that treat each part", height: w => w < 560 ? 790 : 430,
  draw(v, g) {
    const w = g.width, narrow = w < 560, W = narrow ? w : w / 2 - 20, R = narrow ? 0 : w / 2 + 20, D = narrow ? 410 : 0;
    // creep strain against t/t_r: primary creep, steady creep and tertiary creep, zero at the start
    const late = t => 0.14 * (Math.exp(9 * (t - 1)) - Math.exp(-9)), curve = t => 0.15 * (1 - Math.exp(-9 * t)) + 0.24 * t + late(t);
    const rate = t => 1.35 * Math.exp(-9 * t) + 0.24 + 1.26 * Math.exp(9 * (t - 1)), low = Book.range(0, 200).map(i => i / 200).reduce((a, b) => rate(b) < rate(a) ? b : a);
    // left: creep curves of a bar
    g.text(0, 18, "Uncracked bar: creep rate and rupture", { bold: true });
    const l = 44, r = W - 10, b = 262, top = 70, end = { red: 0.42, blue: 0.94 }, X = t => l + t * (r - l), Y = e => b - e * (b - top) / 0.56;
    const path = (points, style) => g.raw(`<path d="M${points.map(([t, e]) => `${X(t).toFixed(1)} ${Y(e).toFixed(1)}`).join("L")}" fill="none" ${style}/>`);
    g.raw(`<path d="M${l} ${top - 16}V${b}H${r}" fill="none" stroke="var(--ink)"/>`); g.text(X((end.red + end.blue) / 2), b + 24, "time *t*, h", { at: "middle" }); g.text(0, top - 24, "creep strain *ε*^{c}");
    for (const [c, e] of Object.entries(end)) {
      path(Book.range(0, 100).map(i => [i / 100 * e, curve(i / 100)]), `stroke="var(--${c})" stroke-width="3"`);
      path([[e, 0], [e, curve(1)]], `stroke="var(--soft)" stroke-dasharray="3 4"`);
      g.raw(`<path transform="translate(${X(e)} ${Y(curve(1))})" d="M-6 -6L6 6M6 -6L-6 6" stroke="var(--${c})" stroke-width="3"/>`);
    }
    const at = low * end.blue, tangent = t => curve(low) + rate(low) / end.blue * (t - at); // the smallest slope of the blue curve
    path([at - 0.37, at + 0.4].map(t => [t, tangent(t)]), `stroke="var(--ink)" stroke-width="2" stroke-dasharray="6 4"`); g.raw(`<circle cx="${X(at)}" cy="${Y(tangent(at))}" r="4.5" fill="var(--ink)"/>`);
    g.text(X(at) + 6, Y(tangent(at)) + 34, "slope: creep rate [[$rate]]"); g.text(X(end.red) + 12, Y(curve(1)) + 5, "higher [[$sigma]]", { colour: "red" }); g.text(X(end.blue) - 14, Y(curve(1)) + 5, "lower [[$sigma]]", { at: "end", colour: "blue" });
    g.text(X(end.blue), b + 24, "[[$tr]]", { at: "middle" }); g.text(X(end.red), b + 24, "[[$tr]]", { at: "middle" });
    ["How strongly does [[$rate]] depend on [[$sigma]], and why?  [[^stress-exponent]]", "Does the strength change during creep?  [[^strength-evolution]]", "Why do heats of one steel differ?  [[^heats]]", "Do [[$rate]] and [[$tr]] vary alike with temperature?  [[^rupture-time-scale]]"].forEach((t, i) => g.text(0, 318 + 26 * i, t));
    // right: cracked component
    g.text(R, D + 18, "Component with a crack: growth of the crack", { bold: true });
    const x0 = R + 30, x1 = R + W - 30, y0 = D + 62, y1 = D + 262, ym = (y0 + y1) / 2, tip = x0 + 0.42 * (x1 - x0);
    g.raw(`<rect x="${x0}" y="${y0}" width="${x1 - x0}" height="${y1 - y0}" fill="var(--wash)" stroke="var(--ink)"/>`);
    g.raw(`<circle cx="${tip}" cy="${ym}" r="52" fill="var(--gold)" fill-opacity=".18"/><circle cx="${tip}" cy="${ym}" r="20" fill="var(--red)" fill-opacity=".3"/>`);
    g.raw(`<path d="M${x0} ${ym - 7}L${tip} ${ym}L${x0} ${ym + 7}" fill="var(--bg)" stroke="var(--ink)" stroke-width="2"/>`); g.arrow(tip + 4, ym, tip + 44, ym, { colour: "red", width: 2.5 });
    for (const q of [0.2, 0.5, 0.8]) { const x = x0 + q * (x1 - x0); g.arrow(x, y0 - 2, x, y0 - 24, { colour: "blue" }); g.arrow(x, y1 + 2, x, y1 + 24, { colour: "blue" }); }
    g.text(x1 - 8, y0 + 22, "stress [[$sigma]]", { at: "end" }); g.text(tip + 58, ym + 5, "growth");
    ["Does energy reach the crack tip itself?  [[^crack-tip-energy]]", "How long does the crack need at least?  [[^crack-life]]", "Which exponent governs the tip zone?  [[^crack-tip-exponent]]"].forEach((t, i) => g.text(R, D + 318 + 26 * i, t));
  },
  legend: () => [["line", "blue", "creep curve at a lower stress [[$sigma]]"], ["line", "red", "creep curve at a higher stress [[$sigma]]"], ["cross", "blue", "rupture at the time [[$tr]]"], ["dash", "ink", "tangent. Its slope is the creep rate [[$rate]], here where the rate is smallest"], ["area", "gold", "zone at the crack tip in which creep governs"], ["area", "red", "zone at the crack tip in which the material separates"]],
  caption: () => "Schematic. Left: creep strain of a bar at constant stress and temperature. Right: a plate with a crack that grows by creep."
});
