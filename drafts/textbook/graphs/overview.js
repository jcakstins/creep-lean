// Map of the book on the first page
Book.figure("book-map", {
  alt: "Creep test and cracked component with the chapters that treat each part", height: w => w < 560 ? 790 : 430,
  draw(v, g) {
    const w = g.width, narrow = w < 560, W = narrow ? w : w / 2 - 20, R = narrow ? 0 : w / 2 + 20, D = narrow ? 410 : 0;
    const curve = t => 0.06 + 0.2 * (1 - Math.exp(-7 * t)) + 0.28 * t + 0.0000012 * Math.exp(12.6 * t);
    // left: creep curves of a bar
    g.text(0, 18, "Uncracked bar: creep rate and rupture", { bold: true });
    const a = (() => { const l = 44, t = 62, r = W - 10, b = 262, X = x => l + x * (r - l), Y = y => b - y * (b - t); g.raw(`<path d="M${l} ${t - 8}V${b}H${r}" fill="none" stroke="var(--ink)"/>`); g.text(r, b + 24, "time *t*, h", { at: "end" }); g.text(0, t - 20, "creep strain *ε*^{c}"); return { X, Y }; })();
    const line = (k, c, end) => g.raw(`<path d="M${Book.range(0, 100).map(i => { const t = i / 100 * end; return `${a.X(t * k).toFixed(1)} ${a.Y(Math.min(1, curve(t / end * 0.985) * 0.95)).toFixed(1)}`; }).join("L")}" fill="none" stroke="var(--${c})" stroke-width="3"/>`);
    line(1, "red", 0.45); line(1, "blue", 0.96);
    g.raw(`<path d="M${a.X(0.28)} ${a.Y(0.2)}L${a.X(0.75)} ${a.Y(0.44)}" stroke="var(--ink)" stroke-width="1.5" stroke-dasharray="6 4"/>`); g.text(a.X(0.52), a.Y(0.2), "slope: creep rate @^{c}"); g.text(a.X(0.4), a.Y(0.93), "higher *σ*", { at: "end", colour: "red" }); g.text(a.X(0.9), a.Y(0.93), "rupture at *t*_{r}", { at: "end" });
    ["How strongly does @^{c} depend on *σ*, and why?  [[^stress-exponent]]", "Does the strength change during creep?  [[^strength-evolution]]", "Why do heats of one steel differ?  [[^heats]]", "Do @^{c} and *t*_{r} vary alike with temperature?  [[^rupture-time-scale]]"].forEach((t, i) => g.text(0, 318 + 26 * i, t));
    // right: cracked component
    g.text(R, D + 18, "Component with a crack: growth of the crack", { bold: true });
    const x0 = R + 30, x1 = R + W - 30, y0 = D + 62, y1 = D + 262, ym = (y0 + y1) / 2, tip = x0 + 0.42 * (x1 - x0);
    g.raw(`<rect x="${x0}" y="${y0}" width="${x1 - x0}" height="${y1 - y0}" fill="var(--wash)" stroke="var(--ink)"/>`);
    g.raw(`<circle cx="${tip}" cy="${ym}" r="52" fill="var(--gold)" fill-opacity=".18"/><circle cx="${tip}" cy="${ym}" r="20" fill="var(--red)" fill-opacity=".3"/>`);
    g.raw(`<path d="M${x0} ${ym - 7}L${tip} ${ym}L${x0} ${ym + 7}" fill="var(--bg)" stroke="var(--ink)" stroke-width="2"/>`); g.arrow(tip + 4, ym, tip + 44, ym, { colour: "red", width: 2.5 });
    for (const q of [0.2, 0.5, 0.8]) { const x = x0 + q * (x1 - x0); g.arrow(x, y0 - 2, x, y0 - 24, { colour: "blue" }); g.arrow(x, y1 + 2, x, y1 + 24, { colour: "blue" }); }
    g.text(x1 - 8, y0 + 22, "stress *σ*", { at: "end" }); g.text(tip + 58, ym + 5, "growth");
    ["Does energy reach the crack tip itself?  [[^crack-tip-energy]]", "How long does the crack need at least?  [[^crack-life]]", "Which exponent governs the tip zone?  [[^crack-tip-exponent]]"].forEach((t, i) => g.text(R, D + 318 + 26 * i, t));
  },
  legend: () => [["line", "blue", "creep curve at a lower stress *σ*"], ["line", "red", "creep curve at a higher stress *σ*"], ["area", "gold", "zone at the crack tip in which creep governs"], ["area", "red", "zone at the crack tip in which the material separates"]],
  caption: () => "Schematic. Left: creep strain of a bar at constant stress and temperature. Right: a plate with a crack that grows by creep."
});
