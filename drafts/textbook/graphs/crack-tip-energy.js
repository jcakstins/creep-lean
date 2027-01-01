// Graphs of [[crack-tip-energy]]. Data: data/crack-tip-energy-extract.py
{
  const curves = Book.data("crack-tip-energy-curves"), tables = Book.data("crack-tip-energy-tables"), family = Book.data("crack-tip-energy-family");
  const NS = [2, 2.5, 3, 4, 6, 9.82], TINT = { 2: "soft", 2.5: "gold", 3: "ink", 4: "blue", 6: "violet", 9.82: "red" }, pi = Math.PI;
  const up = v => v.toString().replace("-", "−"), power = v => "10^{" + up(v) + "}";
  const near = x => x >= 100 || x < 0.01 && x > 0 ? (e => `${Book.num(x / 10 ** e, 1)}·${power(e)}`)(Math.floor(Math.log10(x) + 1e-9)) : Book.num(x, x < 0.1 ? 3 : x < 10 ? 2 : 0);
  const path = (p, s) => `<path d="M${p.map(q => q[0].toFixed(1) + " " + q[1].toFixed(1)).join("L")}" ${s}/>`;
  const C = q => { const i = Math.min(family.length - 2, Math.max(0, Math.floor((q - 0.5) / 0.05 + 1e-9))), [a, b] = [family[i], family[i + 1]], f = (q - a[0]) / (b[0] - a[0]); return (a[1] * (2 - a[0]) * (1 - f) + b[1] * (2 - b[0]) * f) / (2 - q); };

  // --- chapter page
  Book.figure("loading-modes", {
    alt: "Body with a crack under opening load and under anti-plane shear, seen along the crack front", height: w => w < 560 ? 470 : 250,
    draw(v, g) {
      const w = g.width, narrow = w < 560, W = narrow ? w : w / 2 - 16;
      const panel = (x0, y0, title, anti) => {
        const l = x0 + 34, r = x0 + W - 34, t = y0 + 54, b = y0 + 190, m = (t + b) / 2, tip = l + 0.45 * (r - l);
        g.text(x0 + 4, y0 + 16, title, { bold: true });
        g.raw(`<rect x="${l}" y="${t}" width="${r - l}" height="${b - t}" fill="var(--wash)" stroke="var(--ink)"/>`);
        g.raw(`<path d="M${l} ${m - 6}L${tip} ${m}L${l} ${m + 6}" fill="var(--bg)" stroke="var(--ink)" stroke-width="2"/>`);
        g.arrow(tip, m, tip + 58, m, { colour: "ink", width: 1.5 }); g.text(tip + 63, m + 5, "[[$ahead]]"); g.arrow(tip, m, tip, m - 48, { colour: "ink", width: 1.5 }); g.text(tip + 6, m - 42, "[[$across]]");
        if (anti) for (const q of [0.14, 0.38, 0.62, 0.86]) {
          const x = l + q * (r - l);
          g.raw(`<circle cx="${x}" cy="${t - 15}" r="9" fill="var(--bg)" stroke="var(--red)" stroke-width="2"/><circle cx="${x}" cy="${t - 15}" r="2.5" fill="var(--red)"/>`);
          g.raw(`<circle cx="${x}" cy="${b + 15}" r="9" fill="var(--bg)" stroke="var(--red)" stroke-width="2"/><path d="M${x - 6} ${b + 9}l12 12m0 -12l-12 12" stroke="var(--red)" stroke-width="2"/>`);
        } else for (const q of [0.14, 0.38, 0.62, 0.86]) { const x = l + q * (r - l); g.arrow(x, t - 3, x, t - 26, { colour: "red" }); g.arrow(x, b + 3, x, b + 26, { colour: "red" }); }
      };
      panel(0, 0, "Opening mode, a load in the plane", false); panel(narrow ? 0 : w / 2 + 16, narrow ? 228 : 0, "Anti-plane shear", true);
    },
    legend: () => [["arrow", "red", "load in the plane [[$ahead]], [[$across]], across the crack"], ["open", "red", "load along the crack front: with a dot towards the reader, with a cross away from the reader"], ["arrow", "ink", "coordinates [[$ahead]], [[$across]] with the origin at the crack tip"]],
    caption: () => "Schematic. The crack front is perpendicular to the drawing. The crack lies on [[$across]] = 0, [[$ahead]] &lt; 0 and grows towards positive [[$ahead]]."
  });

  Book.figure("energy-between-circles", {
    alt: "Two circles around a growing crack tip with the energy that passes each of them, without creep and with creep", height: w => w < 600 ? 752 : 372,
    draw(v, g) {
      const w = g.width, narrow = w < 600, W = narrow ? w : (w - 26) / 2, c = curves["anti-1-4"], at = (r, q = c.flux) => q[c.r.indexOf(r)];
      [["Without creep, [[$norton]] = 0", 0.5, 0.5], ["With creep, [[$n]] = 4", at(1e-3), at(1e-1)]].forEach(([title, inner, outer], i) => {
        const x0 = narrow ? 0 : i * (W + 26), y0 = narrow ? i * 380 : 0, cx = x0 + W / 2, cy = y0 + 162, R = 88, r = 36, bar = (W - 46 - 106) / 0.5, x1 = x0 + 46;
        g.text(x0 + 4, y0 + 16, title, { bold: true }); g.raw(`<rect x="${x0 + 2}" y="${y0 + 28}" width="${W - 4}" height="268" fill="var(--wash)"/><circle cx="${cx}" cy="${cy}" r="${R}" fill="${i ? "var(--gold)" : "var(--bg)"}" fill-opacity="${i ? 0.3 : 1}" stroke="var(--blue)" stroke-width="2"/><circle cx="${cx}" cy="${cy}" r="${r}" fill="var(--bg)" stroke="var(--blue)" stroke-width="2"/>`);
        g.raw(`<path d="M${x0 + 2} ${cy - 8}L${cx} ${cy}L${x0 + 2} ${cy + 8}" fill="var(--bg)" stroke="var(--ink)" stroke-width="2"/>`);
        for (const [q0, q1, f] of [[R, 42, outer], [r, 42, inner]]) for (const a of [-75, -25, 25, 75, 130, 230]) { const q = a * pi / 180, d = q0 + q1, s = q0 + 5; g.arrow(cx + d * Math.cos(q), cy - d * Math.sin(q), cx + s * Math.cos(q), cy - s * Math.sin(q), { colour: "blue", width: 18 * f, head: 7 + 14 * f }); }
        g.dot(cx, cy, { colour: "ink", size: 4 }); g.text(cx + R * 0.64 + 6, cy - R * 0.77 - 4, "[[$r]]_{2}", { bold: true }); g.text(cx + r + 5, cy + 5, "[[$r]]_{1}", { bold: true }); g.arrow(cx + R + 12, cy, cx + R + 48, cy, { colour: "ink", width: 1.5, head: 6 }); g.text(cx + R + 30, cy + 20, "growth", { at: "middle" });
        g.text(x0 + 2, y0 + 322, "*[[$flux]]*([[$r]]_{2})"); g.text(x0 + 2, y0 + 352, "*[[$flux]]*([[$r]]_{1})");
        g.raw(`<rect x="${x1}" y="${y0 + 308}" width="${bar * outer}" height="18" fill="var(--blue)"/><rect x="${x1}" y="${y0 + 338}" width="${bar * inner}" height="18" fill="var(--blue)"/>`); if (i) g.raw(`<rect x="${x1 + bar * inner + 2}" y="${y0 + 338}" width="${bar * (outer - inner) - 2}" height="18" fill="var(--gold)" fill-opacity=".6"/>`);
        g.text(x1 + bar * outer + 8, y0 + 322, Book.num(outer, 3)); g.text(x1 + bar * outer + 8, y0 + 352, i ? `${Book.num(inner, 3)} + ${Book.num(outer - inner, 3)}` : Book.num(inner, 3));
      });
    },
    legend: () => [["arrow", "blue", "energy flux *[[$flux]]*([[$r]]) through a circle towards the tip, and its value as a bar. The width of the arrows is proportional to it"], ["area", "gold", "ring in which creep consumes energy, and the energy consumed there per new crack area, *[[$flux]]*([[$r]]_{2}) − *[[$flux]]*([[$r]]_{1})"]],
    caption: () => { const c = curves["anti-1-4"], mesh = tables.cracks.filter(x => x.mode === "anti" && x.n === 4 && x.R === 1), i = r => c.inside[c.r.indexOf(r)]; return `Sketch with calculated values in [[$K]]^{2}/[[$G]], anti-plane shear. The circles are not to scale: [[$r]]_{1} = 0.001 and [[$r]]_{2} = 0.1. Without creep: elastic field of a crack, equation [[exponent-three-limit:e7]] of [[^exponent-three-limit]]. With creep: finite element solution of Table 2 in [[^flux-numbers]] with [[$G]] = [[$speed]] = [[$norton]] = [[$K]] = 1 and a body of half width [[$disc]] = 1. There the flux belongs to squares of half width [[$r]]. The dissipation between the two squares, calculated separately from the same solution, is ${Book.num(i(1e-1) - i(1e-3), 3)}. By the energy balance the difference of the fluxes should have the same value. It is ${mesh.map(x => `${Book.num(x.flux[0] - x.flux[2], 3)} with ${x.cells} cells`).join(" and ")}, the mesh of the picture. The numerical error becomes smaller with the finer mesh.`; }
  });

  Book.figure("tip-balance", {
    alt: "Circle around a growing crack tip with the energy that flows through it and the energy lost by creep outside", height: 410,
    choices: { n: { label: "Stress exponent", options: NS.map(n => [String(n), `[[$n]] = ${n}`]), value: "4" } },
    controls: { k: { label: "Radius of the circle [[$r]]", min: -5, max: -0.6, step: 0.2, value: -2, show: k => near(10 ** k) } },
    draw({ n, k }, g) {
      const c = curves[`anti-1-${n}`], w = g.width, cx = w / 2, cy = 142, rad = 24 + 92 * (k + 5) / 4.4, i = c.r.reduce((b, r, j) => Math.abs(Math.log(r / 10 ** k)) < Math.abs(Math.log(c.r[b] / 10 ** k)) ? j : b, 0), part = c.flux[i] / c.supply;
      g.raw(`<rect x="10" y="12" width="${w - 20}" height="260" fill="var(--gold)" fill-opacity=".16"/><circle cx="${cx}" cy="${cy}" r="${rad}" fill="var(--bg)" stroke="var(--blue)" stroke-width="2.5"/>`);
      g.raw(`<path d="M10 ${cy - 8}L${cx} ${cy}L10 ${cy + 8}" fill="var(--bg)" stroke="var(--ink)" stroke-width="2"/>`);
      for (const a of [-70, -25, 25, 70, 125, 235]) { const q = a * pi / 180, d = rad + 48, s = rad + 6; g.arrow(cx + d * Math.cos(q), cy - d * Math.sin(q), cx + s * Math.cos(q), cy - s * Math.sin(q), { colour: "blue", width: 1 + 9 * part, head: 9 + 6 * part }); }
      g.dot(cx, cy, { colour: "red", size: 5 }); g.text(18, 34, "creep outside the circle"); g.text(cx + rad * 0.72 + 8, cy - rad * 0.72 - 6, "[[$r]]", { bold: true });
      const L = 12, W = w - 24, x1 = L + W * part; g.text(L, 302, "Energy supplied by the load, per new crack area");
      g.raw(`<rect x="${L}" y="312" width="${W * part}" height="34" fill="var(--blue)"/><rect x="${x1 + 2}" y="312" width="${Math.max(0, W - W * part - 2)}" height="34" fill="var(--gold)" fill-opacity=".45"/>`);
      g.text(L, 368, `${Book.num(100 * part, part < 0.1 ? 1 : 0)} % pass through the circle`); g.text(L + W, 392, `${Book.num(100 * (1 - part), part < 0.1 ? 1 : 0)} % lost by creep outside it`, { at: "end" });
    },
    legend: () => [["arrow", "blue", "energy flux *[[$flux]]*([[$r]]) through the circle towards the tip"], ["area", "gold", "energy lost by creep between the circle and the edge of the body"], ["dot", "red", "crack tip"]],
    caption: ({ n }) => `Schematic with computed shares: crack in anti-plane shear, [[$n]] = ${n}, finite element solution of Table 2 in [[^flux-numbers]] with [[$G]] = [[$speed]] = [[$norton]] = [[$K]] = 1 and a body of half width [[$disc]] = 1. The flux belongs to a square of half width [[$r]]. The drawn radius is on a logarithmic scale.`
  });

  const shape = { anti: { name: "anti-plane shear", unit: "[[$K]]^{2}/[[$G]]", ones: "[[$G]] = [[$speed]] = [[$norton]] = [[$K]] = 1" }, open: { name: "opening mode", unit: "[[$K]]^{2}/[[$E]]", ones: "[[$E]] = [[$speed]] = [[$norton]] = [[$K]] = 1" } };
  function fluxGraph(g, mode, R) {
    const top = R > 1 ? 50 : 0.5, low = mode === "anti" ? 3e-4 : 2e-3, a = g.axes({ x: { from: 3e-6, to: top, log: true, ticks: Book.decades(-5, R > 1 ? 1 : -1), label: "distance from the tip [[$r]], unit of length" }, y: { from: low, to: 1.3, log: true, ticks: Book.decades(mode === "anti" ? -3 : -2, 0), label: `energy flux *[[$flux]]*([[$r]]), ${shape[mode].unit}` } });
    for (const n of NS) { const c = curves[`${mode}-${R}-${n}`]; a.line(c.r.map((r, i) => [r, c.flux[i]]), { colour: TINT[n], dash: n < 3, width: n === 3 ? 3.5 : 2.5 }); }
    for (const c of tables.cracks) if (c.mode === mode && c.R === R && [10368, 16200].includes(c.cells)) c.flux.forEach((f, i) => a.point([1e-1, 1e-2, 1e-3, 1e-4, 1e-5][i], f, { colour: TINT[c.n], size: 4.5 }));
    for (const n of [4, 6, 9.82]) { const c = curves[`${mode}-${R}-${n}`], i = c.r.findIndex(r => r > (n === 6 ? 4.5e-6 : 2.3e-5)); a.label(c.r[i], c.flux[i], `[[$n]] = ${n}`, { dx: n === 6 ? 2 : 9, dy: n === 6 ? 19 : 17 }); }
    return a;
  }
  const fluxKeys = mode => [...NS.map(n => [n < 3 ? "dash" : "line", TINT[n], `[[$n]] = ${n}${n < 3 ? ": T1 and T3 do not apply" : ""}`]), ["dot", "ink", `values of Table ${mode === "anti" ? 2 : 3} in [[^flux-numbers]]`]];
  const fluxNote = (mode, R) => `Calculation: finite elements, ${shape[mode].name}${mode === "open" ? ", plane strain, Poisson's ratio 0.3" : ""}, ${shape[mode].ones}, edge of the body at [[$disc]] = ${R}. Flux through a square of half width [[$r]]. Both axes are logarithmic.`;
  const modes = { label: "Loading", options: [["anti", "anti-plane shear"], ["open", "opening mode"]] }, sizes = { label: "Size of the body", options: [["1", "[[$disc]] = 1"], ["100", "[[$disc]] = 100"]] };
  Book.figure("tip-main", {
    alt: "Energy flux against the distance from the tip for stress exponents from 2 to 9.82", height: 400, choices: { m: modes },
    draw: ({ m }, g) => { fluxGraph(g, m, 1); }, legend: ({ m }) => fluxKeys(m), caption: ({ m }) => fluxNote(m, 1)
  });
  Book.figure("fem-flux", {
    alt: "Energy flux against the distance from the tip for both modes and two sizes of the body", height: 400, choices: { m: modes, R: sizes },
    draw: ({ m, R }, g) => { fluxGraph(g, m, +R); }, legend: ({ m }) => fluxKeys(m), caption: ({ m, R }) => fluxNote(m, R)
  });

  // --- 2.1 anti-plane shear
  Book.figure("disc-line", {
    alt: "Disc around the crack tip with the path of a material point at the height y", height: w => Math.min(w - 40, 520) / 2 + 146,
    controls: { a: { label: "Angle of the point on the circle, [[$azimuth]] in degrees", min: 4, max: 176, step: 1, value: 125 } },
    draw({ a }, g) {
      const w = g.width, D = Math.min(w - 40, 520) / 2, cx = w / 2, cy = D + 24, r = 0.45 * D, q = a * pi / 180, px = cx + r * Math.cos(q), py = cy - r * Math.sin(q), X = Math.sqrt(D * D - (cy - py) ** 2);
      g.raw(`<path d="M${cx - D} ${cy}A${D} ${D} 0 1 1 ${cx + D} ${cy}A${D} ${D} 0 0 1 ${cx - D} ${cy}" fill="var(--wash)" stroke="var(--soft)" stroke-width="1.5" clip-path="inset(0 0 ${D - 92}px 0)"/>`);
      g.raw(`<path d="M${cx - r} ${cy}A${r} ${r} 0 0 1 ${cx + r} ${cy}" fill="none" stroke="var(--blue)" stroke-width="2.5"/><path d="M${cx + r} ${cy}A${r} ${r} 0 0 1 ${cx - r} ${cy}" fill="none" stroke="var(--blue)" stroke-width="2.5" clip-path="inset(0 0 ${Math.max(0, r - 84)}px 0)"/>`);
      g.raw(`<path d="M${cx - D} ${cy}H${cx}" stroke="var(--ink)" stroke-width="5"/><path d="M${cx} ${cy}H${cx + D}" stroke="var(--soft)" stroke-width="1" stroke-dasharray="3 4"/>`);
      g.raw(`<path d="M${cx + X} ${py}H${cx - X}" stroke="var(--red)" stroke-width="2" stroke-dasharray="7 4"/>`); g.arrow(px + 2, py, Math.max(cx - X, px - 60), py, { colour: "red", width: 2.5 });
      g.raw(`<path d="M${cx} ${cy}L${px} ${py}" stroke="var(--blue)" stroke-width="1.5"/>`);
      g.raw(`<path d="M${cx + 26} ${cy}A26 26 0 0 0 ${cx + 26 * Math.cos(q)} ${cy - 26 * Math.sin(q)}" fill="none" stroke="var(--ink)"/>`);
      g.raw(`<path d="M${cx + 0.72 * D} ${cy}V${py}" stroke="var(--ink)" stroke-width="1.5"/>`); g.text(cx + 0.72 * D + 7, (cy + py) / 2 + 5, "[[$across]]");
      g.dot(cx, cy, { colour: "ink", size: 5 }); g.dot(px, py, { colour: "red", size: 7 }); g.dot(cx + X, py, { colour: "red", open: true, size: 6 });
      g.text(cx + 32, cy - 8, "[[$azimuth]]"); g.text(cx - D + 12, cy + 22, "crack"); g.text(cx + 8, cy + 22, "tip"); g.text(px + (a > 90 ? -8 : 8), py - 10, "[[$r]], [[$azimuth]]", { bold: true, at: a > 90 ? "end" : "start" });
      g.text(cx + D * 0.7, cy - D * 0.74 - 8, "[[$disc]]", { bold: true }); g.text(Math.min(w - 4, cx + X - 12), py - 9, "entry", { at: "end" });
      const y0 = cy + 108; g.text(cx - D, y0 + 0, "growth of the crack"); g.arrow(cx - D + 150, y0 - 5, cx - D + 200, y0 - 5, { colour: "ink" });
    },
    legend: () => [["dash", "red", "path of a material point, seen from the tip, on the line at the height [[$across]]"], ["open", "red", "entry into the disc at [[$ahead]] = [[$entrance]], where |[[$creepshear]]| ≤ [[$entrystrain]]"], ["dot", "red", "point on the circle at the angle [[$azimuth]], with [[$across]] = [[$r]] sin [[$azimuth]]"], ["line", "blue", "circle of radius [[$r]], through which the energy flux *[[$flux]]*([[$r]]) passes"], ["line", "ink", "crack"]],
    values: ({ a }) => [[Book.num(Math.sin(a * pi / 180), 3), "height of the line relative to the radius, [[$across]]/[[$r]] = sin [[$azimuth]]"], [Book.num(Math.sin(a * pi / 180) ** (2 / 5 - 1), 2), "factor |sin [[$azimuth]]|^{[[$limitpower]]−1} of the creep strain for [[$n]] = 4, [[$limitpower]] = 0.4"]],
    caption: () => "Schematic. The disc of radius [[$disc]] in which the conditions hold moves with the tip. The material moves through it from the right to the left."
  });

  Book.figure("line-strain", {
    alt: "Creep strain of material points on three lines against the position", height: 380,
    choices: { n: { label: "Stress exponent", options: [3, 4, 6].map(n => [String(n), `[[$n]] = ${n}`]), value: "4" } },
    controls: { f: { label: "Stress singularity relative to its limit, [[$singularity]]/[[$limitpower]]", min: 0.5, max: 1, step: 0.05, value: 0.95 } },
    draw({ n, f }, g) {
      n = +n; const s = f * 2 / (n + 1), q = n * s, a = g.axes({ x: { from: -1, to: 1, ticks: Book.ticks(-1, -0.5, 0, 0.5, 1), label: "position [[$ahead]] / [[$disc]]" }, y: { from: 0.05, to: 3000, log: true, ticks: Book.decades(-1, 3), label: "creep strain integral *I*([[$ahead]], [[$across]]), [[$disc]]^{1−[[$n]][[$singularity]]}" } });
      [[0.1, "gold"], [0.01, "blue"], [0.001, "red"]].forEach(([y, c]) => {
        const X = Math.sqrt(1 - y * y), w1 = Math.asinh(X / y), N = 700, p = []; let sum = 0, last = 0;
        for (let i = 0; i <= N; i++) { const w = w1 - 2 * w1 * i / N, h = (y * Math.cosh(w)) ** (1 - q); if (i) sum += (h + last) / 2 * 2 * w1 / N; last = h; if (sum > 0.05) p.push([y * Math.sinh(w), sum]); }
        a.line(p, { colour: c, width: 3 }); a.label(-0.98, p[p.length - 1][1], `[[$across]] = ${y} [[$disc]]`, { dy: -8 });
      });
      a.up(0, { colour: "soft", width: 1 }); a.label(0, 0.07, "tip", { dx: 6 }); const b = a.bottom - 46; g.arrow(a.X(0.9), b, a.X(0.55), b, { colour: "ink" }); g.text(a.X(0.9), b - 8, "motion", { at: "end" });
    },
    legend: () => [["line", "gold", "line at the height [[$across]] = 0.1 [[$disc]]"], ["line", "blue", "[[$across]] = 0.01 [[$disc]]"], ["line", "red", "[[$across]] = 0.001 [[$disc]]"]],
    values: ({ n, f }) => [[Book.num(2 * n * f / (+n + 1), 2), "power [[$n]][[$singularity]] of the creep rate, [[$r]]^{−[[$n]][[$singularity]]}"], [Book.num(2 * n * f / (+n + 1) - 1, 2), "power [[$n]][[$singularity]] − 1 in |[[$across]]|^{−([[$n]][[$singularity]]−1)} of the strain left behind, if it is positive"]],
    caption: () => "Calculation: *I*([[$ahead]], [[$across]]) = ∫ [[$pointdistance]]^{−[[$n]][[$singularity]]} d[[$ahead]]′ along the line from the entry to [[$ahead]], for the stress [[$pointdistance]]^{−[[$singularity]]} with [[$pointdistance]] = √([[$ahead]]′^{2} + [[$across]]^{2}). The creep strain is *I* times [[$norton]]/[[$speed]]. The limit of [[$singularity]] is [[$limitpower]] = 2/([[$n]] + 1). The vertical axis is logarithmic."
  });

  Book.figure("term-exponents", {
    alt: "Exponent of the distance r in the bounds of the three terms of the flux, against the stress exponent", height: 400,
    controls: { f: { label: "Stress singularity relative to its limit, [[$singularity]]/[[$limitpower]]", min: 0.5, max: 1.1, step: 0.05, value: 1 } },
    draw({ f }, g) {
      const a = g.axes({ x: { from: 1, to: 10, ticks: Book.ticks(1, 2, 3, 4, 5, 6, 7, 8, 9, 10), label: "stress exponent [[$n]]" }, y: { from: -1.25, to: 1.25, ticks: Book.ticks(-1, -0.5, 0, 0.5, 1), label: "exponent *e* of the bound [[$r]]^{e}" } }), s = n => 2 * f / (n + 1);
      a.area([[1, -1.25], [10, -1.25], [10, 0], [1, 0]], { colour: "red", fade: 0.08 }); a.across(0, { colour: "ink", width: 1 });
      a.curve(n => 1 - s(n), { colour: "gold" }); a.curve(n => 2 - 2 * f, { colour: "violet" }); a.curve(n => 1 - 2 * s(n), { colour: "blue", width: 3.5 });
      const n0 = 4 * f - 1; if (n0 > 1) { a.point(n0, 0, { colour: "blue", size: 7 }); a.label(n0, 0, `[[$n]] = ${Book.num(n0, 1)}`, { dx: 8, dy: 20 }); }
      a.label(9.9, -1.1, "the bound grows towards the tip", { at: "end" }); a.label(9.9, 1.12, "the bound vanishes at the tip", { at: "end" });
    },
    legend: () => [["line", "blue", "elastic part, *e* = 1 − 2[[$singularity]]. For [[$singularity]] = [[$limitpower]] this is ([[$n]] − 3)/([[$n]] + 1)"], ["line", "violet", "part with the strain |[[$across]]|^{1−[[$n]][[$singularity]]}, *e* = 2 − ([[$n]] + 1)[[$singularity]]. For [[$singularity]] = [[$limitpower]] this is 0"], ["line", "gold", "part with the bounded creep strain [[$boundedstrain]], *e* = 1 − [[$singularity]]"], ["dot", "blue", "elastic part with *e* = 0"]],
    caption: () => "Calculation from the formulas of steps 5 and 6 for the stress [[$r]]^{−[[$singularity]]}, [[$singularity]] = *f* [[$limitpower]] with [[$limitpower]] = 2/([[$n]] + 1) and the selected ratio *f* = [[$singularity]]/[[$limitpower]]. Condition 3 holds for *f* &lt; 1. An envelope of finite dissipation that is no power law can come close to *f* = 1, but stays below every multiple of [[$r]]^{−[[$limitpower]]}."
  });

  Book.figure("family-flux", {
    alt: "Energy flux of an explicit field against the radius with its elastic and its creep part", height: 400,
    choices: { n: { label: "Stress exponent", options: [2.5, 3, 4, 6].map(n => [String(n), `[[$n]] = ${n}`]), value: "4" } },
    controls: { f: { label: "Stress singularity relative to its limit, [[$singularity]]/[[$limitpower]]", min: 0.75, max: 1.05, step: 0.05, value: 0.8 } },
    draw({ n, f }, g) {
      n = +n; const s = 2 * f / (n + 1), e = r => pi * r ** (1 - 2 * s), c = r => C(n * s) * r ** (2 - (n + 1) * s), a = g.axes({ x: { from: 1e-8, to: 1, log: true, ticks: Book.decades(-8, 0, 2), label: "distance from the tip [[$r]] / [[$disc]]" }, y: { from: 1e-5, to: 1e3, log: true, ticks: Book.decades(-4, 2, 2), label: "energy flux *[[$flux]]*([[$r]]), [[$fieldstrength]]^{2}/[[$G]]" } });
      a.curve(r => e(r) + c(r), { colour: "blue", width: 4 }); a.curve(e, { colour: "gold", dash: true }); a.curve(c, { colour: "violet", dash: "2 4" });
    },
    legend: () => [["line", "blue", "energy flux *[[$flux]]*([[$r]]), sum of both parts"], ["dash", "gold", "elastic part, π [[$r]]^{1−2[[$singularity]]}"], ["dash", "violet", "creep part, *C*([[$n]][[$singularity]]) [[$r]]^{2−([[$n]]+1)[[$singularity]]}"]],
    values: ({ n, f }) => { const s = 2 * f / (+n + 1); return [[Book.num(s, 3), "power [[$singularity]] of the stress [[$r]]^{−[[$singularity]]}"], [Book.num(n * s, 2), "power [[$n]][[$singularity]] of the creep rate, between 1 and 2"], [f < 0.999 ? "yes" : "no", "condition 3, [[$singularity]] &lt; 2/([[$n]] + 1)"], [Book.num(1 - 2 * s, 2), "power of [[$r]] in the elastic part"], [Book.num(2 - 2 * f, 2), "power of [[$r]] in the creep part"]]; },
    caption: () => "Calculation from equation [[:e14]] for the field [[:e12]] with [[$G]] = [[$speed]] = [[$norton]] = [[$fieldstrength]] = [[$disc]] = 1. Both axes are logarithmic. T1 applies for [[$n]] ≥ 3 and [[$singularity]] &lt; 2/([[$n]] + 1): the sum then falls towards the tip."
  });

  // --- 2.2 limit n = 3
  Book.figure("k-integrand", {
    alt: "Two parts of the elastic flux density against the angle and their constant sum", height: 350,
    draw(v, g) {
      const a = g.axes({ x: { from: -180, to: 180, ticks: [-180, -90, 0, 90, 180].map(x => [x, up(x) + "°"]), label: "angle [[$azimuth]]" }, y: { from: -0.1, to: 0.2, ticks: [-0.1, 0, 0.1, 0.2].map(x => [x, Book.num(x, 1)]), label: "flux per angle, [[$K]]^{2}/[[$G]]" } }), k = 1 / (4 * pi), c = t => Math.cos(t * pi / 180);
      a.across(0, { colour: "soft", width: 1 }); a.curve(t => k * c(t), { colour: "gold" }); a.curve(t => k * (1 - c(t)), { colour: "violet" }); a.curve(() => k, { colour: "blue", width: 4 }); a.label(0, k, "1/(4π) = 0.080", { dy: -9, at: "middle" });
    },
    legend: () => [["line", "blue", "sum *φ*_{e}: the same for every angle"], ["line", "gold", "energy carried by the material, [[$r]] [[$energydensity]] cos [[$azimuth]]"], ["line", "violet", "work of the traction, −[[$r]] [[$traction]] [[$shear]]_{xz}/[[$G]]"]],
    caption: () => "Calculation from equation [[:e6]]: energy flux per unit of angle in the elastic field of a crack in anti-plane shear. The value does not depend on the radius."
  });

  Book.figure("k-flux", {
    alt: "Energy flux of the elastic field with creep strain relative to its elastic value for exponents from 2.1 to 3.8", height: 390,
    controls: { n: { label: "Stress exponent [[$n]]", min: 2.1, max: 3.8, step: 0.1, value: 2.5 } },
    draw({ n }, g) {
      const a = g.axes({ x: { from: 1e-8, to: 1, log: true, ticks: Book.decades(-8, 0, 2), label: "distance from the tip, [[$r]] / *ℓ*" }, y: { from: 0.5, to: 1e4, log: true, ticks: Book.decades(0, 4), label: "energy flux *[[$flux]]*([[$r]]) / [[[$K]]^{2}/(2[[$G]])]" } });
      a.curve(r => 1 + C(1.5) / pi, { colour: "gold", width: 2 });
      a.across(1, { colour: "ink" }); a.curve(r => 1 + C(n / 2) / pi * r ** ((3 - n) / 2), { colour: "blue", width: 4 });
    },
    legend: ({ n }) => [["line", "blue", `field [[:e1]] with the selected exponent, [[$n]] = ${Book.num(n, 1)}`], ["line", "gold", "[[$n]] = 3: constant, 1 + *C*(3/2)/π"], ["dash", "ink", "elastic value [[$K]]^{2}/(2[[$G]])"]],
    values: ({ n }) => [[Book.num((3 - n) / 2, 2), "power of [[$r]] in the creep part, (3 − [[$n]])/2"], [n < 2.95 ? "yes" : "no", "condition 3 holds ([[$n]] &lt; 3)"]],
    caption: () => "Calculation from equation [[:e9]]: elastic field of a crack with the creep strain that it produces. *ℓ* is the unit of length of equation [[:e10]], and for [[$n]] = 3, where no such length exists, [[$norton]] [[$G]] [[$fieldstrength]]^{2}/[[$speed]] = 1. For [[$n]] ≥ 3 the field violates condition 3 and T1 does not apply."
  });

  Book.figure("strip-diagram", {
    alt: "Field with a strip of high stress on the line ahead of the tip that leaves creep strain in the material", height: 250,
    draw(v, g) {
      const w = g.width, m = 128, l = 12, r = w - 12, X = x => l + (x + 0.55) / 1.6 * (r - l);
      g.raw(`<rect x="${l}" y="30" width="${r - l}" height="196" fill="var(--wash)"/>`);
      for (let i = 0; i < 10; i++) g.raw(`<rect x="${X(0.25)}" y="${m - 4 - 5 * i}" width="${X(0.75) - X(0.25)}" height="${8 + 10 * i}" fill="var(--red)" fill-opacity=".055"/>`);
      for (const [d, k] of [[6, 4], [18, 2.6], [36, 1.6], [62, 0.9]]) for (const s of [-1, 1]) { g.raw(`<path d="M${X(0.98)} ${m + s * d}H${X(0.5)}" stroke="var(--soft)" stroke-width="0.8"/>`); g.arrow(X(0.5), m + s * d, X(-0.35), m + s * d, { colour: "violet", width: k, head: 6 + k }); }
      g.raw(`<path d="M${l} ${m}H${X(0)}" stroke="var(--ink)" stroke-width="5"/><circle cx="${X(0)}" cy="${m}" r="26" fill="none" stroke="var(--blue)" stroke-width="2.5"/>`); g.dot(X(0), m, { colour: "ink", size: 5 });
      g.text(X(0), 20, "tip", { at: "middle" }); g.text(X(0.25), 20, "[[$ahead]] = 1/4", { at: "middle" }); g.text(X(0.75), 20, "[[$ahead]] = 3/4", { at: "middle" }); g.raw(`<path d="M${X(0.25)} 26V${226}M${X(0.75)} 26V${226}" stroke="var(--soft)" stroke-dasharray="4 4"/>`); g.text(l + 6, m + 22, "crack");
    },
    legend: () => [["area", "red", "strip with the stress *β*([[$ahead]]) |[[$across]]|^{−0.18}, unbounded at the line [[$across]] = 0"], ["arrow", "violet", "creep strain that the strip leaves behind, |[[$across]]|^{−0.72}/10, larger close to the line"], ["line", "blue", "circle of radius [[$r]] around the tip"]],
    caption: () => "Schematic of the field [[:e13]] for [[$n]] = 4, *a* = 0.38 and *b* = 0.18 with [[$G]] = [[$speed]] = [[$norton]] = [[$disc]] = 1. Its dissipation is finite, and no envelope exists. The stress behind the tip is not drawn."
  });

  Book.figure("wake-flux", {
    alt: "Elastic and creep part of the energy flux for the field without an envelope of finite dissipation", height: 380,
    draw(v, g) {
      const strip = Book.data("crack-tip-energy-strip"), a = g.axes({ x: { from: 1e-16, to: 1e-1, log: true, ticks: Book.decades(-16, -1, 3), label: "distance from the tip [[$r]] / [[$disc]]" }, y: { from: 5e-5, to: 1e2, log: true, ticks: Book.decades(-4, 2), label: "parts of the energy flux *[[$flux]]*([[$r]])" } });
      a.curve(r => pi / 20 * r ** -0.1, { colour: "ink", dash: true, width: 2 }); a.curve(r => 2 / 3 * r ** 0.24, { colour: "blue", dash: true, width: 2 });
      for (const [r, e, c] of strip) { a.point(r, c, { colour: "red" }); a.point(r, e, { colour: "blue" }); }
      a.label(1e-7, 3.8, "creep part", { dy: -20, at: "middle" }); a.label(1e-5, 0.042, "elastic part", { dy: 30, dx: 10 }); a.label(1e-11, 1.98, "lower bound", { dy: 28, at: "middle" });
    },
    legend: () => [["dot", "red", "creep part of the flux, second term of [[:e15]]"], ["dot", "blue", "elastic part, first term of [[:e15]]"], ["dash", "blue", "(2/3) [[$r]]^{0.24}, the first term of [[:e15]] in closed form"], ["dash", "ink", "lower bound (π/20) [[$r]]^{−0.1} of the flux, equation [[:e16]]"]],
    caption: () => "Calculation for the field [[:e13]] with [[$n]] = 4, *a* = 0.38, *b* = 0.18 and [[$G]] = [[$speed]] = [[$norton]] = [[$disc]] = 1. The flux grows without bound towards the tip although [[$n]] ≥ 3 and the dissipation of the field is finite. Both axes are logarithmic."
  });

  // --- 2.3 opening mode
  const weight = s => s > 0.25 && s < 1 ? 1048.8157 * ((s - 0.25) * (1 - s)) ** 3 : 0;
  Book.figure("ring-path", {
    alt: "Ring around the tip with the path from the crack face to a point on which the force function is estimated", height: w => Math.min(w, 520) * 0.82 + 20,
    controls: { a: { label: "Angle of the point, [[$azimuth]] in degrees", min: -175, max: 175, step: 5, value: 20 } },
    draw({ a }, g) {
      const w = g.width, D = Math.min(w - 30, 430) / 2, cx = w / 2, cy = (g.height) / 2, q = a * pi / 180, rr = 0.8 * D, x = rr * Math.cos(q), y = rr * Math.sin(q), m = Math.max(Math.abs(x), Math.abs(y)), s = a < 0 ? -1 : 1;
      g.raw(`<path d="M${cx - D} ${cy}a${D} ${D} 0 1 0 ${2 * D} 0a${D} ${D} 0 1 0 ${-2 * D} 0M${cx - D / 2} ${cy}a${D / 2} ${D / 2} 0 1 1 ${D} 0a${D / 2} ${D / 2} 0 1 1 ${-D} 0" fill="var(--wash)" fill-rule="evenodd" stroke="var(--blue)" stroke-width="1.5"/>`);
      g.raw(`<path d="M${Math.max(2, cx - D - 14)} ${cy}H${cx}" stroke="var(--ink)" stroke-width="5"/><path d="M${cx} ${cy}H${cx + D}" stroke="var(--soft)" stroke-dasharray="3 4"/>`);
      const P = [[-m, 0]]; if (x <= -m + 1e-6) P.push([-m, Math.abs(y)]); else { P.push([-m, m]); if (Math.abs(y) >= m - 1e-6) P.push([x, m]); else P.push([m, m], [m, Math.abs(y)]); }
      const Q = P.map(([u, t]) => [cx + u, cy - s * (t + (t === 0 ? 3 : 0))]); g.raw(path(Q, 'fill="none" stroke="var(--red)" stroke-width="3"')); const e = Q.length - 1, d = Math.hypot(Q[e][0] - Q[e - 1][0], Q[e][1] - Q[e - 1][1]); if (d > 14) g.arrow(Q[e - 1][0], Q[e - 1][1], Q[e][0], Q[e][1], { colour: "red", width: 3 });
      g.dot(Q[0][0], Q[0][1], { colour: "red", open: true }); g.dot(cx + x, cy - y, { colour: "red", size: 7 }); g.dot(cx, cy, { colour: "ink", size: 5 });
      g.text(cx + 8, cy + (s > 0 ? 20 : -10), "tip"); g.text(cx - D / 2 + 4, cy + (s > 0 ? 22 : -12), "*ψ* = 0 on the face", { at: "middle" }); g.text(cx + D * 0.5 + 4, cy + (s > 0 ? 40 : -32), "ring", { at: "start" }); g.text(cx + D * 0.73, cy + s * D * 0.73 + (s > 0 ? 14 : -4), "[[$r]]"); g.text(cx + D * 0.35 - 14, cy + s * (D * 0.35 - 12), "[[$r]]/2", { at: "end" });
    },
    legend: () => [["area", "blue", "ring between the circles of radius [[$r]]/2 and [[$r]]"], ["line", "red", "path from the face to the point, parts of a square of half width *a*"], ["dot", "red", "point ([[$ahead]], [[$across]]), with *a* = max(|[[$ahead]]|, |[[$across]]|)"], ["line", "ink", "crack"]],
    values: ({ a }) => { const q = a * pi / 180, x = Math.cos(q), y = Math.abs(Math.sin(q)), m = Math.max(Math.abs(x), y), l = x <= -m + 1e-6 ? y / m : y >= m - 1e-6 ? 2 + x / m : 4 - y / m; return [[Book.num(l, 2), "length of the path divided by *a*. It is at most 4, so that |*ψ*| ≤ 4 *a* [[$envelope]](*a*)"]]; },
    caption: () => "Schematic. On each part of the path the stress is at most [[$envelope]](*a*), because the distance from the tip is at least *a*."
  });

  Book.figure("ring-weight", {
    alt: "Weight of the circles in the mean against their radius", height: 330,
    draw(v, g) {
      const a = g.axes({ x: { from: 0, to: 1.2, ticks: Book.ticks(0, 0.25, 0.5, 0.75, 1), label: "radius of the circle [[$pointdistance]] / [[$r]]" }, y: { from: 0, to: 5, ticks: Book.ticks(0, 1, 2, 3, 4, 5), label: "weight of the circle 2([[$pointdistance]]/[[$r]]) [[$ringweight]]([[$pointdistance]]^{2}/[[$r]]^{2})" } }), f = t => 2 * t * weight(t * t);
      a.area([[0.5, 0], ...Book.range(0, 80).map(i => 0.5 + i / 160).map(t => [t, f(t)]), [1, 0]], { colour: "blue" }); a.curve(f, { colour: "blue", width: 3, points: 240 }); a.label(0.78, 1, "area 1", { at: "middle" });
    },
    legend: () => [["line", "blue", "weight for [[$ringweight]](*s*) = *c*_{[[$ringweight]]} [(*s* − 1/4)(1 − *s*)]^{3} with *c*_{[[$ringweight]]} = 1048.8"], ["area", "blue", "ring between [[$r]]/2 and [[$r]]. The area is the total weight"]],
    caption: () => "Calculation. Example of a weight that is twice differentiable, nowhere negative, zero outside the ring and has the total 1."
  });

  const swings = { fast: ["sin(*ℓ*/[[$pointdistance]])", t => Math.sin(1 / t)], log: ["cos(6 ln([[$pointdistance]]/*ℓ*))", t => Math.cos(6 * Math.log(t))], fall: ["([[$pointdistance]]/*ℓ*)^{1/3}", t => Math.cbrt(t)] };
  const ringMean = (f, N = 400) => r => { let s = 0; for (let i = 0; i < N; i++) { const t = 0.25 + 0.75 * (i + 0.5) / N; s += weight(t) * f(r * Math.sqrt(t)); } return s * 0.75 / N; };
  Book.figure("mean-swing", {
    alt: "Three functions of the radius and their weighted means over rings", height: 370,
    choices: { k: { label: "Function", options: [["fast", "swing that becomes faster"], ["log", "swing periodic in ln [[$pointdistance]]"], ["fall", "steady decrease"]] } },
    draw({ k }, g) {
      const f = swings[k][1], a = g.axes({ x: { from: 0.01, to: 1, log: true, ticks: Book.ticks(0.01, 0.1, 1), label: "radius [[$pointdistance]] / *ℓ*, or [[$r]] / *ℓ* for the mean" }, y: { from: -1.2, to: 1.2, ticks: Book.ticks(-1, 0, 1), label: "*φ*([[$pointdistance]]) and its mean ⟨*φ*⟩_{r}" } });
      a.across(0, { colour: "soft", width: 1 }); a.curve(f, { colour: "soft", width: 1.2, points: 1600 });
      a.curve(ringMean(f), { colour: "red", width: 3.5, points: 400 });
    },
    legend: ({ k }) => [["line", "soft", `function *φ*([[$pointdistance]]) = ${swings[k][0]}`], ["line", "red", "weighted mean ⟨*φ*⟩_{r} over the ring between [[$r]]/2 and [[$r]]"]],
    caption: ({ k }) => `Calculation with the weight of the previous graph. ${{ fast: "The mean tends to zero and the function has no limit. It is an example of the first kind in the statement above.", log: "The mean repeats itself with the same factor as the function, an example of the second kind. In this calculation it is not zero and does not tend to zero.", fall: "The function does not increase towards the tip, and the mean lies between its values on the ring, as in T3 (c)." }[k]} The functions are examples of analysis and not fluxes of computed cracks.`
  });

  const OUTCOMES = [["Steady fall to zero", "as in (c)", t => Math.sqrt(t), 1], ["Limit above zero", "excluded by (b)", t => 0.4 + 0.6 * Math.sqrt(t), 0], ["Growth to infinity", "excluded by (b)", t => 0.25 / Math.sqrt(Math.sqrt(t)), 0], ["Swing without limit", "not excluded by T3", t => 0.9 * Math.sin(0.05 / t), 1]];
  Book.figure("flux-outcomes", {
    alt: "Four courses of the energy flux towards the crack tip, and which of them the theorem excludes", height: w => w < 680 ? 560 : 290,
    draw(v, g) {
      const narrow = g.width < 680, gap = narrow ? 10 : 16, W = narrow ? (g.width - gap) / 2 : (g.width - 3 * gap) / 4;
      OUTCOMES.forEach(([title, said, f, open], i) => {
        const x0 = (narrow ? i % 2 : i) * (W + gap), y0 = narrow ? 280 * Math.floor(i / 2) : 0, a = g.axes({ x: { from: 1e-3, to: 1, log: true, ticks: Book.decades(-3, 0), label: "distance [[$r]] / [[$disc]]" }, y: { from: -1.1, to: 1.5, ticks: Book.ticks(-1, 0, 1), label: "flux, arbitrary unit" }, box: [x0 + 30, y0 + 84, x0 + W - 8, y0 + 224] });
        g.text(x0 + 2, y0 + 16, title, { bold: true }); g.text(x0 + 2, y0 + 36, said);
        a.across(0, { colour: "soft", width: 1 }); a.curve(f, { colour: open ? "blue" : "red", width: 2.5, dash: !open && "8 4", points: 1500 }); if (i === 3) a.curve(ringMean(f, 2000), { colour: "ink", width: 3.5, points: 200 });
      });
    },
    legend: () => [["line", "blue", "course that T3 does not exclude"], ["dash", "red", "course that T3 excludes"], ["line", "ink", "weighted mean of the swing over the circles between [[$r]]/2 and [[$r]]. It tends to zero, as (a) requires"]],
    caption: () => "Calculation for four simple functions. They are examples of analysis and not fluxes of computed cracks. The tip is at the left. For [[$n]] ≥ 3 and under conditions 1 to 6, T3 excludes a limit other than zero, also an infinite one. It does not exclude a flux without a limit whose means tend to zero, as in the last graph. Whether conditions 1 to 6 exclude such a flux is not known. Where the energy balance [[:e1]] holds, it is excluded: the flux then does not increase towards the tip, as in the first graph. The weight of the mean is the one of [[^opening-mode-proof]]."
  });

  // --- 2.4 numbers
  Book.figure("random-fields", {
    alt: "Largest size of the energy flux among eight random fields for six stress exponents against the radius", height: 400,
    draw(v, g) {
      const a = g.axes({ x: { from: 1e-11, to: 1, log: true, ticks: Book.decades(-10, 0, 2), label: "distance from the tip [[$r]] / [[$disc]]" }, y: { from: 0.2, to: 1500, log: true, ticks: Book.decades(0, 3), label: "largest |*[[$flux]]*([[$r]])| of 8 fields" } });
      for (const t of tables.random) { const p = [1e-1, 1e-4, 1e-7, 1e-10].map((r, i) => [r, t.flux[i]]); a.line(p, { colour: TINT[t.n], dash: t.n < 3 }); p.forEach(q => a.point(...q, { colour: TINT[t.n], size: 5 })); }
      a.label(1e-10, 680, "[[$n]] = 2", { dx: 4, dy: -12 }); a.label(1e-10, 8.2, "[[$n]] = 2.5", { dx: 4, dy: -12 });
    },
    legend: () => NS.map(n => [n < 3 ? "dash" : "line", TINT[n], `[[$n]] = ${n}${n < 3 ? ": T1 does not apply" : ""}`]),
    caption: () => "Calculation, Table 1: largest size of the flux among eight smooth random fields within conditions 1 to 3, stress [[$r]]^{−[[$singularity]]} *f*([[$azimuth]]) with [[$singularity]] = 0.97 · 2/([[$n]] + 1), [[$G]] = [[$speed]] = [[$norton]] = [[$disc]] = 1. Both axes are logarithmic. The lines only connect the points."
  });

  const fine = m => tables.cracks.filter(c => c.mode === m && [10368, 16200].includes(c.cells));
  Book.figure("slope-compare", {
    alt: "Exponent of the energy flux in the computed cases against the stress exponent", height: 370,
    draw(v, g) {
      const a = g.axes({ x: { from: 1.5, to: 10.5, ticks: Book.ticks(2, 3, 4, 5, 6, 7, 8, 9, 10), label: "stress exponent [[$n]]" }, y: { from: -0.05, to: 0.9, ticks: [0, 0.2, 0.4, 0.6, 0.8].map(y => [y, Book.num(y, 1)]), label: "exponent *g* of the flux, *[[$flux]]* ∝ [[$r]]^{g}" } });
      a.curve(n => (n - 3) / (n - 1), { from: 3, colour: "ink", dash: true, width: 2 });
      for (const c of fine("anti")) a.point(c.n, c.slope, { colour: "blue" }); for (const c of fine("open")) a.point(c.n, c.slope, { colour: "red", open: true });
    },
    legend: () => [["dash", "ink", "([[$n]] − 3)/([[$n]] − 1), from the stress [[$r]]^{−1/([[$n]]−1)} of Hui and Riedel"], ["dot", "blue", "anti-plane shear, Table 2"], ["open", "red", "opening mode, Table 3"]],
    caption: () => "Calculation: slope of ln *[[$flux]]* against ln [[$r]] between [[$r]] = 10^{−5} and 10^{−3}, finer mesh, [[$disc]] = 1 and [[$disc]] = 100."
  });
  Book.figure("stress-compare", {
    alt: "Singularity of the stress in the computed cases against the limit of condition 3", height: 370,
    draw(v, g) {
      const a = g.axes({ x: { from: 1.5, to: 10.5, ticks: Book.ticks(2, 3, 4, 5, 6, 7, 8, 9, 10), label: "stress exponent [[$n]]" }, y: { from: 0, to: 0.8, ticks: [0, 0.2, 0.4, 0.6, 0.8].map(y => [y, Book.num(y, 1)]), label: "singularity [[$singularity]] of the stress, [[$r]]^{−[[$singularity]]}" } });
      a.area([...Book.range(0, 90).map(i => 1.5 + i / 10).map(n => [n, 2 / (n + 1)]), [10.5, 0.8], [1.5, 0.8]], { colour: "red", fade: 0.08 }); a.curve(n => 2 / (n + 1), { colour: "red", width: 3 }); a.curve(n => 1 / (n - 1), { from: 3, colour: "ink", dash: true, width: 2 }); a.line([[1.5, 0.5], [3, 0.5]], { colour: "ink", dash: true, width: 2 });
      for (const c of fine("anti")) a.point(c.n, c.stress, { colour: "blue" }); for (const c of fine("open")) a.point(c.n, c.stress, { colour: "gold", open: true });
      a.label(10.3, 0.72, "condition 3 violated", { at: "end" });
    },
    legend: () => [["line", "red", "limit of condition 3 for a power law, 2/([[$n]] + 1)"], ["dash", "ink", "comparison: 1/2 of the elastic field for [[$n]] ≤ 3, and 1/([[$n]] − 1) of the field of Hui and Riedel for [[$n]] &gt; 3"], ["dot", "blue", "anti-plane shear, Table 2"], ["open", "gold", "opening mode, Table 3"]],
    caption: () => "Calculation: growth of the largest stress outside [[$r]] between [[$r]] = 10^{−3} and 10^{−5}, finer mesh, [[$disc]] = 1 and [[$disc]] = 100. The points say nothing about smaller distances."
  });
  Book.figure("inverse-flux", {
    alt: "Inverse of the energy flux for n = 3 against the logarithm of the radius", height: 370,
    draw(v, g) {
      const a = g.axes({ x: { from: -5.5, to: -0.5, ticks: Book.range(-5, -1).map(x => [x, up(x)]), label: "logarithm of the distance, lg [[$r]]" }, y: { from: 0, to: 12, ticks: Book.ticks(0, 2, 4, 6, 8, 10, 12), label: "inverse of the energy flux 1/*[[$flux]]*([[$r]])" } });
      for (const [m, c] of [["anti", "blue"], ["open", "red"]]) { const q = curves[`${m}-100-3`]; a.line(q.r.map((r, i) => [Math.log10(r), 1 / q.flux[i]]), { colour: c, width: 2 }); fine(m).filter(t => t.n === 3 && t.R === 100)[0].flux.forEach((f, i) => a.point(-1 - i, 1 / f, { colour: c })); }
      a.label(-3, 7.9, "slope −1.27", { dx: 12, dy: -6 }); a.label(-3, 1.71, "slope −0.12", { dx: 12, dy: -12 });
    },
    legend: () => [["line", "blue", "anti-plane shear, [[$n]] = 3, [[$disc]] = 100, in [[$G]]/[[$K]]^{2}"], ["line", "red", "opening mode, [[$n]] = 3, [[$disc]] = 100, in [[$E]]/[[$K]]^{2}"], ["dot", "ink", "values of Tables 2 and 3"]],
    caption: () => "Calculation. A straight line means that the flux is one over a linear function of lg [[$r]]."
  });
}
