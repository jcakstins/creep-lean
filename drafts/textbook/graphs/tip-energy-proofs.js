// Pictures of the idea behind the statements on the energy at a crack tip ([[crack-tip-energy]]), and of two open questions.
{
  const pi = Math.PI, isWide = w => w >= 600, rad = d => d * pi / 180, hex = { red: "var(--red)", blue: "var(--blue)", ink: "var(--ink)", soft: "var(--soft)", gold: "var(--gold)", violet: "var(--violet)" };
  const join = p => "M" + p.map(q => q.map(x => x.toFixed(1)).join(" ")).join("L");
  const shape = (g, p, s) => g.raw(`<path d="${join(p)}Z" ${s}/>`), stroke = (g, p, s) => g.raw(`<path d="${join(p)}" fill="none" ${s}/>`);
  // k panels: beside each other on a screen, below each other on a phone. Three panels need more space for their labels
  const beside = (w, k) => k < 3 ? isWide(w) : w >= 700;
  const panels = (g, k, tall, gap = 18) => Book.range(0, k - 1).map(i => beside(g.width, k) ? { x: i * (g.width + gap) / k, y: 0, w: (g.width + gap) / k - gap } : { x: 0, y: i * tall, w: g.width });
  const tallness = (k, tall) => w => beside(w, k) ? tall : k * tall;
  const plot = (g, p, tall, title, x, y, second) => { g.text(p.x + 4, p.y + 16, title, { bold: true }); if (second) g.text(p.x + 4, p.y + 36, second); return g.axes({ x, y, box: [p.x + 50, p.y + (second ? 84 : 62), p.x + p.w - 18, p.y + tall - 54] }); };
  const wrap = (s, width) => s.split(" ").reduce((l, word) => { const t = `${l[l.length - 1]} ${word}`.trim(); return t.replace(/[*{}_^]/g, "").length * 7.3 > width && l[l.length - 1] ? [...l, word] : [...l.slice(0, -1), t]; }, [""]);
  const out = { towards: (g, x, y, c = "red") => g.raw(`<circle cx="${x}" cy="${y}" r="8" fill="var(--bg)" stroke="${hex[c]}" stroke-width="2"/><circle cx="${x}" cy="${y}" r="2.5" fill="${hex[c]}"/>`) };
  const arc = (cx, cy, r, from, to, k = 24) => Book.range(0, k).map(i => { const q = rad(from + (to - from) * i / k); return [cx + r * Math.cos(q), cy - r * Math.sin(q)]; });

  // --- models
  const limit = n => 2 / (n + 1); // largest power of a stress that condition 3 admits
  // ∫ |τ|^{n−1} τ dx′ along a line from the far front to the point at the distance 1 and the angle a, for the field r^{−q/n} (−sin, cos)(φ/2)
  const passed = (q, a) => { const k = 2 / (q - 1), N = 400, s = Math.abs(Math.sin(a)), b = Math.abs(a); let x = 0, y = 0; for (let i = 0; i < N; i++) { const u = (i + 0.5) / N, f = b * u ** k, d = b * k * u ** (k - 1) * Math.sin(f) ** (q - 2) / N; x -= d * Math.sin(f / 2); y += d * Math.cos(f / 2); } return [Math.sign(a) * x * s ** (1 - q), y * s ** (1 - q)]; };
  // the same from the front of the disc of radius 1 along the line at the height h: [position, size of the integral]
  const wake = (n, h, N = 500) => { const X = Math.sqrt(1 - h * h), w1 = Math.asinh(X / Math.abs(h)), p = [[X, 0]]; let x = 0, y = 0, last = null; for (let i = 0; i <= N; i++) { const w = w1 - 2 * w1 * i / N, at = h * Math.sinh(w) * Math.sign(h), r = Math.hypot(at, h), f = Math.atan2(h, at) / 2, now = [-Math.sin(f) * r ** (1 - n / 2), Math.cos(f) * r ** (1 - n / 2)]; if (last) { x += (now[0] + last[0]) * w1 / N; y += (now[1] + last[1]) * w1 / N; p.push([at, Math.hypot(x, y)]); } last = now; } return p; };
  // an envelope close to the limit of condition 3: T = r^{−p} L^{−1/2} with L = 3 + ln(1/r), and the bounds of steps 5 and 6 for G = M = 1
  const long = r => 3 - Math.log(r), edge = (n, r) => r ** -limit(n) * long(r) ** -0.5, bounds = { elastic: (n, r) => 3 * pi * r * edge(n, r) ** 2, singular: (n, r) => pi * (n + 1) * r ** limit(n) * edge(n, r), bounded: (n, r) => 2 * pi * r * edge(n, r) }, edgeIntegral = n => 2 * 3 ** ((1 - n) / 2) / (n - 1);
  // assumed stress in five directions, and its least envelope: the largest stress at this or a larger distance
  const field = (r, j) => r ** -0.25 * (0.55 + 0.25 * Math.sin(1.1 * Math.log(r) + 1.7 * j) + (j === 2 ? 0.9 * Math.exp(-(((Math.log(r / 0.08)) / 0.35) ** 2)) : 0));
  const GRID = Book.range(0, 600).map(i => 10 ** (-6 * i / 600)), least = (() => { let top = 0; return GRID.map(r => [r, (top = Math.max(top, ...[0, 1, 2, 3, 4].map(j => field(r, j))))]); })();
  // cavities that form at equal intervals up to the rupture time 1 and cover the area 0.3 of the boundary then: [time of formation, area at the time t]
  const CAVITIES = 24, FULL = 0.3, cavities = (t, p) => Book.range(0, CAVITIES - 1).map(i => (i + 0.5) / CAVITIES).map(u => [u, t > u ? FULL * (1 + p) / CAVITIES * (t - u) ** p : 0]);
  // opening of the strip between the distances 1 and l for the rate x^{−m}, and the two creep rates at the distance r, equal at r = v = 1
  const opening = (m, l) => Math.abs(m - 1) < 1e-9 ? Math.log(l) : (1 - l ** (1 - m)) / (m - 1), growing = (n, v, r) => (v / r) ** (n / (n - 1)), standing = (n, r) => r ** (-n / (n + 1));
  if (typeof module !== "undefined") module.exports = { cavities, FULL, opening, growing, standing, limit, passed, wake, edge, bounds, edgeIntegral, field, least };

  // --- [[crack-tip-energy]]
  Book.figure("admitted-stress", {
    alt: "Map of the stress exponent and the power of the stress at the tip: what condition 3 admits, and where T1 and T2 apply", height: 430,
    draw(v, g) {
      const a = g.axes({ x: { from: 1, to: 10, ticks: Book.ticks(1, 2, 3, 4, 5, 6, 7, 8, 9, 10), label: "stress exponent [[$n]]" }, y: { from: 0, to: 1, ticks: [0, 0.25, 0.5, 0.75, 1].map(y => [y, String(y)]), label: "power [[$singularity]] of the stress [[$r]]^{−[[$singularity]]} at the tip" } }), along = (from, to) => Book.range(0, 90).map(i => from + (to - from) * i / 90).map(n => [n, limit(n)]);
      a.area([...along(1, 10), [10, 1]], { colour: "red", fade: 0.12 }); a.area([[3, 0], ...along(3, 10), [10, 0]], { colour: "blue", fade: 0.2 }); a.line([[3, 0], [3, 0.5]], { colour: "blue", width: 1.5 });
      a.across(0.5, { colour: "soft" }); a.curve(limit, { colour: "red", width: 3 }); a.line([[1, 0.5], [3, 0.5]], { colour: "ink", width: 6 }); a.point(1, 0.5, { colour: "ink", open: true }); a.point(3, 0.5, { colour: "ink", open: true });
      a.label(9.8, 0.86, "condition 3 does not hold", { at: "end" }); a.label(9.8, 0.5, "elastic crack, [[$singularity]] = 1/2", { at: "end", dy: -8 }); a.label(6.4, 0.1, "T1: *[[$flux]]* → 0", { at: "middle", bold: true }); a.label(1.95, 0.5, "T2", { at: "middle", dy: 24, bold: true });
    },
    legend: () => [["line", "red", "limit of condition 3 for a power law, [[$singularity]] = 2/([[$n]] + 1). The line itself is not admitted"], ["area", "red", "powers that condition 3 does not admit"], ["area", "blue", "T1, [[$n]] ≥ 3: the flux vanishes at the tip for every field of this area that satisfies conditions 1 and 2"], ["thick", "ink", "T2: field with [[$singularity]] = 1/2 and the limit [[$K]]^{2}/(2[[$G]]) of the flux, for 1 &lt; [[$n]] &lt; 3"], ["dash", "soft", "power of the elastic field of a crack, [[$singularity]] = 1/2"]],
    caption: () => "Calculation for an envelope [[$envelope]] ∝ [[$r]]^{−[[$singularity]]}: the integral of condition 3 is finite for [[$singularity]] &lt; 2/([[$n]] + 1). The elastic energy per volume is proportional to [[$envelope]]^{2} and the length of a circle to [[$r]], so that the energy at the circle varies as [[$r]]^{1−2[[$singularity]]}. It is the same at each distance for [[$singularity]] = 1/2. For [[$n]] ≥ 3 condition 3 admits only powers below 1/2. For [[$n]] &lt; 3 it also admits the elastic crack. Condition 3 admits the white area for [[$n]] &lt; 3, and T1 makes no statement on it."
  });

  // --- [[antiplane-proof]]
  Book.figure("energy-into-circle", {
    alt: "Circle around the crack tip with one element through which material enters and one through which it leaves", height: w => isWide(w) ? 380 : 340,
    draw(v, g) {
      const w = g.width, cx = w / 2, cy = g.height / 2 + 4, r = isWide(w) ? 132 : 104, L = isWide(w) ? 92 : 58, M = Math.min(w / 2 - 4, 330);
      g.raw(`<rect x="${cx - M}" y="14" width="${2 * M}" height="${g.height - 20}" fill="var(--wash)"/>`);
      for (const y of [0.05, 0.37, 0.69]) g.arrow(cx + M - 8, cy + y * r, cx + M - 50, cy + y * r, { colour: "soft", width: 1.5 });
      const enter = arc(cx, cy, r, 32, 56), leave = arc(cx, cy, r, 124, 148), shift = (p, d) => p.map(([x, y]) => [x + d, y]).reverse();
      shape(g, [...enter, ...shift(enter, L)], `fill="${hex.blue}" fill-opacity=".28" stroke="${hex.blue}"`); shape(g, [...leave, ...shift(leave, -L)], `fill="${hex.gold}" fill-opacity=".28" stroke="${hex.gold}" stroke-dasharray="5 3"`);
      g.raw(`<circle cx="${cx}" cy="${cy}" r="${r}" fill="none" stroke="${hex.blue}" stroke-width="2"/><path d="M${cx - M} ${cy - 7}L${cx} ${cy}L${cx - M} ${cy + 7}" fill="var(--bg)" stroke="${hex.ink}" stroke-width="2"/>`);
      stroke(g, enter, `stroke="${hex.red}" stroke-width="5"`); stroke(g, leave, `stroke="${hex.red}" stroke-width="5"`);
      const q = rad(44), ex = cx + r * Math.cos(q), ey = cy - r * Math.sin(q); g.raw(`<path d="M${cx} ${cy}L${ex} ${ey}M${cx} ${cy}H${cx + r}" stroke="${hex.ink}" stroke-width="1" stroke-dasharray="3 3"/>`); stroke(g, arc(cx, cy, 34, 0, 44), `stroke="${hex.ink}"`);
      g.text(cx + 40, cy - 12, "[[$azimuth]]"); g.text(cx + r * 0.5 * Math.cos(q) - 8, cy - r * 0.5 * Math.sin(q) - 8, "[[$r]]", { at: "end" }); g.dot(cx, cy, { colour: "ink", size: 5 }); out.towards(g, ex, ey); out.towards(g, 2 * cx - ex, ey);
      g.text(cx + r * Math.cos(rad(32)) + L / 2 + 4, cy - r * Math.sin(rad(32)) + 20, "enters", { at: "middle" }); g.text(cx - r * Math.cos(rad(32)) - L / 2 - 4, cy - r * Math.sin(rad(32)) + 20, "leaves", { at: "middle" });
      const y = cy - r * Math.sin(rad(56)) - 9, x = cx + r * Math.cos(rad(56)); g.arrow(x + L, y, x, y, { colour: "ink", width: 1.5, head: 6 }); g.text(x + L / 2 + 4, y - 8, "[[$speed]] d[[$t]]", { at: "middle" });
      g.text(cx, cy + r * 0.55, "part of the energy is", { at: "middle" }); g.text(cx, cy + r * 0.55 + 18, "consumed by creep", { at: "middle" }); g.text(cx + M - 8, cy + r + 22, "material, speed [[$speed]]", { at: "end" }); g.text(cx - M + 8, cy + 26, "crack");
    },
    legend: () => [["area", "blue", "material that enters through an element in the time d[[$t]], cos [[$azimuth]] &gt; 0. It carries the elastic energy |[[$shear]]|^{2}/(2[[$G]]) per volume"], ["area", "gold", "material that leaves, cos [[$azimuth]] &lt; 0. It carries elastic energy out"], ["line", "red", "elements of the circle, of length [[$r]] d[[$azimuth]]"], ["open", "red", "traction [[$traction]] on the element, along the crack front. It does work while the displacement changes at the rate −[[$speed]] [[$growthshear]]"], ["arrow", "soft", "motion of the material, seen from the tip"]],
    caption: () => "Sketch, not to scale, of the two contributions in equation [[:e4]]. The area of a strip is [[$speed]] d[[$t]] · cos [[$azimuth]] · [[$r]] d[[$azimuth]], which gives the factor cos [[$azimuth]] in the first term. What is carried in and out and the work of the traction are added over the whole circle and divided by the new crack area."
  });

  Book.figure("envelope-condition", {
    alt: "Stress in five directions against the distance from the tip, its envelope, and multiples of the limiting power", height: 430,
    draw(v, g) {
      const a = g.axes({ x: { from: 1e-6, to: 1, log: true, ticks: Book.decades(-6, 0), label: "distance from the tip [[$r]] / [[$disc]]" }, y: { from: 0.2, to: 400, log: true, ticks: [[1, "1"], [10, "10"], [100, "100"]], label: "stress |[[$shear]]|, relative to a reference stress" }, box: [50, 34, g.width - 54, g.height - 56] });
      a.area([...least, [1e-6, 0.2], [1, 0.2]], { colour: "blue", fade: 0.14 }); for (const j of [0, 1, 2, 3, 4]) a.line(GRID.map(r => [r, field(r, j)]), { colour: "soft", width: 1.1 });
      for (const [e, name] of [[1, "1"], [0.5, "1/2"], [0.25, "1/4"]]) { const f = r => e * r ** -0.4, k = least.findLastIndex(([r, y]) => y > f(r)) + 1; a.curve(f, { colour: "red", dash: true, width: 2 }); a.label(1, e, `*ϵ* = ${name}`, { dy: 5, dx: 6 }); if (k > 0) a.point(...least[k], { colour: "ink", size: 5 }); }
      a.line(least, { colour: "blue", width: 4 }); a.label(1.2e-3, 2.2, "stress within the envelope", { dy: 92, at: "middle" });
    },
    legend: () => [["line", "soft", "stress |[[$shear]]| in five directions [[$azimuth]] (assumed)"], ["line", "blue", "envelope [[$envelope]]([[$r]]): above |[[$shear]]| in all directions, and not increasing with [[$r]]. Here the least one, the largest stress at this or a larger distance"], ["area", "blue", "stresses that this envelope admits"], ["dash", "red", "multiples *ϵ* [[$r]]^{−[[$limitpower]]} of the limiting power, [[$limitpower]] = 2/([[$n]] + 1) = 0.4 for [[$n]] = 4"], ["dot", "ink", "radius *δ* below which [[$envelope]]([[$r]]) ≤ *ϵ* [[$r]]^{−[[$limitpower]]}"]],
    caption: () => "Calculation for an assumed stress that varies as [[$r]]^{−1/4} times a function of distance and direction, with a local peak in one direction. Condition 3 requires a finite integral of [[$envelope]]^{[[$n]]+1} [[$r]]. Step 1 of the proof derives from it that the envelope falls below each multiple of [[$r]]^{−[[$limitpower]]} close enough to the tip, however small *ϵ* is. The three points show this for three values of *ϵ*. The stress can still be infinite at the tip. Both axes are logarithmic."
  });

  Book.figure("outer-half", {
    alt: "Area under the integrand of the dissipation up to the radius r, with a rectangle over its outer half", height: 380,
    controls: { r: { label: "Radius [[$r]] / [[$disc]]", min: 0.1, max: 1, step: 0.05, value: 0.8 } },
    draw({ r }, g) {
      const f = x => x ** -0.25, a = g.axes({ x: { from: 0, to: 1.1, ticks: [[0, "0"], [1, "1"]], label: "distance from the tip *ξ* / [[$disc]]" }, y: { from: 0, to: 2.6, ticks: Book.ticks(0, 1, 2), label: "integrand [[$envelope]](*ξ*)^{[[$n]]+1} *ξ*, relative to its value at [[$disc]]" } }), from = 2.6 ** -4, c = f(r) / r, pts = Book.range(0, 80).map(i => from + (r - from) * i / 80).map(x => [x, f(x)]);
      a.area([[0, 0], [0, 2.6], ...pts, [r, 0]], { colour: "blue", fade: 0.18 }); a.area([[r / 2, 0], [r / 2, c * r / 2], [r, c * r / 2], [r, 0]], { colour: "gold", fade: 0.55 }); a.line([[r / 2, 0], [r / 2, c * r / 2], [r, c * r / 2], [r, 0]], { colour: "gold", width: 2 });
      a.line([[r / 2, c * r / 2], [r, c * r]], { colour: "ink", dash: true, width: 2 }); a.curve(f, { from, to: 1.1, colour: "blue", width: 3 }); a.line([[r, 0], [r, f(r)]], { colour: "ink", width: 1 });
      if (r > 0.25) a.label(r / 2, 0, "[[$r]]/2", { dy: 20, at: "middle" }); if (r < 0.95) a.label(r, 0, "[[$r]]", { dy: 20, at: "middle" });
    },
    legend: () => [["area", "blue", "*F*([[$r]]): integral of the integrand from the tip to [[$r]]"], ["full", "gold", "rectangle over the outer half, of width [[$r]]/2 and height [[$envelope]]([[$r]])^{[[$n]]+1} [[$r]]/2"], ["line", "blue", "integrand [[$envelope]](*ξ*)^{[[$n]]+1} *ξ*"], ["dash", "ink", "[[$envelope]]([[$r]])^{[[$n]]+1} *ξ*. It lies below the integrand, because [[$envelope]](*ξ*) ≥ [[$envelope]]([[$r]]) for *ξ* ≤ [[$r]]"]],
    values: ({ r }) => [[Book.num(r ** 0.75 / 0.75, 2), "area *F*([[$r]])"], [Book.num(r ** 0.75 / 4, 2), "area of the rectangle, [[$envelope]]([[$r]])^{[[$n]]+1} [[$r]]^{2}/4"]],
    caption: () => "Calculation for [[$n]] = 4 and the envelope [[$envelope]] ∝ *ξ*^{−1/4}, with [[$envelope]] and the distance relative to their values at [[$disc]]. The rectangle lies below the curve, so that its area is at most *F*([[$r]]). If the integral is finite, *F*([[$r]]) tends to zero with [[$r]], and the rectangle with it. This bounds the value of the envelope at the single distance [[$r]]."
  });

  const THREE = [2, 3, 5], powers = { 2: "[[$r]]^{−1/3}", 3: "[[$r]]^{0}", 5: "[[$r]]^{1/3}" };
  Book.figure("bounds-three", {
    alt: "Bounds of three parts of the energy flux against the distance from the tip for stress exponents 2, 3 and 5", height: tallness(3, 320),
    draw(v, g) {
      panels(g, 3, 320).forEach((p, i) => {
        const n = THREE[i], a = plot(g, p, 320, `[[$n]] = ${n}${n < 3 ? ": T1 does not apply" : ""}`, { from: 1e-12, to: 1, log: true, ticks: Book.decades(-12, 0, 4), label: "distance from the tip [[$r]]" }, { from: 1e-5, to: 1e5, log: true, ticks: Book.decades(-4, 4, 2), label: "bound of a part of |*[[$flux]]*|" });
        a.curve(r => bounds.bounded(n, r), { colour: "gold", dash: "2 4" }); a.curve(r => bounds.singular(n, r), { colour: "violet", dash: "8 4" }); a.curve(r => bounds.elastic(n, r), { colour: "blue", width: 4 });
        a.label(1e-10, bounds.elastic(n, 1e-10), powers[n], { dx: n === 5 ? 16 : 8, dy: n === 5 ? 16 : n === 3 ? 22 : -8 });
      });
    },
    legend: () => [["line", "blue", "elastic part, 3π [[$r]] [[$envelope]]^{2}/[[$G]] of [[:e11]]. The label gives its power of [[$r]], 1 − 2[[$limitpower]], without the logarithm"], ["dash", "violet", "part with the strain |[[$across]]|^{[[$limitpower]]−1}, π([[$n]] + 1) [[$r]]^{[[$limitpower]]} [[$envelope]], from [[:e10]]: its power of [[$r]] is zero"], ["dash", "gold", "dotted: part with the bounded strain [[$boundedstrain]], 2π [[$boundedstrain]] [[$r]] [[$envelope]], from [[:e10]]: power 1 − [[$limitpower]]"]],
    caption: () => `Calculation from the bounds of steps 5 and 6 for the assumed envelope [[$envelope]] = [[$r]]^{−[[$limitpower]]} [3 + ln(1/[[$r]])]^{−1/2}, which is close to the limit of condition 3, with [[$G]] = [[$boundedstrain]] = [[$disc]] = 1. The integral of condition 3 is ${THREE.map(n => Book.num(edgeIntegral(n), 2)).join(", ")} for the three exponents. For [[$n]] = 5 the elastic part falls with a power of the distance. For [[$n]] = 3 its power is zero, and it falls only because [[$envelope]] becomes small in comparison with [[$r]]^{−[[$limitpower]]}, here through the logarithm. For [[$n]] = 2 the bound of the elastic part grows and proves nothing. Both axes are logarithmic.`
  });

  // --- [[exponent-three-limit]]
  Book.figure("crack-field-map", {
    alt: "Map of the stress around the tip of a crack in anti-plane shear and of the creep strain that it leaves in the material", height: w => Math.min(w, 700) * 0.62 + 26,
    draw(v, g) {
      const w = g.width, u = Math.min(w, 700) / 2 - 6, cx = w / 2, cy = (g.height - 20) / 2 + 2, k = isWide(w) ? 15 : 8.5;
      g.raw(`<clipPath id="field-clip"><rect x="0" y="0" width="${w}" height="${g.height - 22}"/></clipPath><g clip-path="url(#field-clip)"><circle cx="${cx}" cy="${cy}" r="${u}" fill="var(--wash)" stroke="${hex.soft}"/></g>`);
      const top = wake(2.5, 0.045).at(-1)[1]; for (const h of [0.045, 0.14, 0.27, 0.43]) for (const s of [1, -1]) { const p = wake(2.5, s * h, 300), y = cy - s * h * u, b = q => q[1] / top * u * 0.036; shape(g, [...p.map(q => [cx + q[0] * u, y - b(q)]), ...p.map(q => [cx + q[0] * u, y + b(q)]).reverse()], `fill="${hex.gold}" fill-opacity=".55"`); }
      g.raw(`<path d="M${cx - u} ${cy}H${cx}" stroke="${hex.ink}" stroke-width="4"/>`);
      for (const r of [0.2, 0.43, 0.72]) for (const d of Book.range(-150, 150, 30)) { const q = rad(d), x = cx + r * u * Math.cos(q), y = cy - r * u * Math.sin(q), l = k / Math.sqrt(r), dx = -Math.sin(q / 2) * l / 2, dy = -Math.cos(q / 2) * l / 2; if (Math.abs(r * Math.sin(q)) < 0.6) g.arrow(x - dx, y - dy, x + dx, y + dy, { colour: "blue", width: 2, head: isWide(w) ? 7 : 5 }); }
      g.dot(cx, cy, { colour: "ink", size: 5 }); g.text(cx - u + 6, g.height - 4, "wake, [[$ahead]] &lt; 0"); g.text(cx + u - 6, g.height - 4, "front of the disc, [[$ahead]] = [[$entrance]]", { at: "end" });
    },
    legend: () => [["arrow", "blue", "stress [[$shear]] of equation [[:e1]] as an arrow with the components [[$shear]]_{xz} and [[$shear]]_{yz}. The length is proportional to |[[$shear]]|, that is to [[$r]]^{−1/2}"], ["area", "gold", "creep strain of the material on eight lines, equation [[:e3]]. The width is proportional to |[[$creepshear]]|"], ["line", "ink", "crack"]],
    caption: () => "Calculation from equations [[:e1]] and [[:e3]] for [[$n]] = 2.5 in the disc of radius [[$disc]]. The arrows show shear stresses along the crack front, and not forces in the plane of the drawing. The material enters at the right without creep strain. It creeps most while it passes the tip, and it carries the strain with it to the left. A line close to the crack plane keeps more strain."
  });

  const Cfield = Object.fromEntries(Book.data("crack-tip-energy-family"))[1.25];
  const CASES = [{ n: 2.5, title: "T2, [[$n]] = 2.5: limit above zero", s: 0.5, flux: x => (1 + Cfield / pi * x ** 0.25) / (1 + Cfield / pi), rest: 1 / (1 + Cfield / pi) }, { n: 4, title: "T1, [[$n]] = 4: limit zero", s: 0.3125, flux: x => (pi * x ** 0.375 + Cfield * x ** 0.4375) / (pi + Cfield), rest: 0 }];
  Book.figure("two-exponents", {
    alt: "Stress and energy flux against the distance from the tip: the elastic crack for an exponent of 2.5, and an admitted stress for an exponent of 4", height: w => isWide(w) ? 590 : 1150,
    draw(v, g) {
      const half = 285; panels(g, 2, 2 * half).forEach((p, i) => {
        const c = CASES[i], y0 = isWide(g.width) ? 0 : i * 10, x = (label) => ({ from: 1e-6, to: 1, log: true, ticks: Book.decades(-6, 0, 2), label });
        const a = plot(g, { ...p, y: p.y + y0 }, half, c.title, x("distance from the tip [[$r]] / [[$disc]]"), { from: 1, to: 1e4, log: true, ticks: Book.decades(0, 4), label: "stress |[[$shear]]|, relative to that at [[$disc]]" }), q = limit(c.n);
        a.area([[1, 1], [1e-6, 1e6 ** q], [1e-6, 1e4], [1, 1e4]], { colour: "red", fade: 0.12 }); a.curve(r => r ** -q, { colour: "red", width: 2.5 }); a.curve(r => r ** -0.5, { colour: "ink", dash: c.s !== 0.5, width: c.s === 0.5 ? 4 : 2 }); if (c.s !== 0.5) a.curve(r => r ** -c.s, { colour: "blue", width: 4 });
        a.label(0.6, 3500, "steeper powers: not admitted", { at: "end" }); a.label(3e-4, 3e-4 ** -0.5, "1/2", c.s === 0.5 ? { dx: -2, dy: 18, at: "end" } : { dx: 4, dy: -8 }); if (c.s !== 0.5) a.label(3e-4, 3e-4 ** -c.s, "0.31", { dx: -2, dy: 18, at: "end" });
        const b = plot(g, { ...p, y: p.y + y0 + half }, half, "", x("radius of the circle [[$r]] / [[$disc]]"), { from: 0, to: 1.05, ticks: [0, 0.5, 1].map(y => [y, String(y)]), label: "flux *[[$flux]]*([[$r]]) / *[[$flux]]*([[$disc]])" });
        if (c.rest) { b.across(c.rest, { colour: "soft" }); b.label(0.5, c.rest, "[[$K]]^{2}/(2[[$G]])", { at: "end", dy: 24 }); } b.curve(c.flux, { colour: c.rest ? "ink" : "blue", width: 4 });
      });
    },
    legend: () => [["line", "red", "limit of condition 3 for a power law, [[$r]]^{−2/([[$n]]+1)}: a power of 0.57 for [[$n]] = 2.5 and 0.4 for [[$n]] = 4"], ["area", "red", "powers of [[$r]] that condition 3 does not admit. Each line is a power law with the value 1 at [[$r]] = [[$disc]]"], ["line", "ink", "elastic field of a crack, [[$r]]^{−1/2}, admitted for [[$n]] = 2.5, and its flux"], ["dash", "ink", "the same field for [[$n]] = 4, where condition 3 excludes it"], ["line", "blue", "example of an admitted stress for [[$n]] = 4, [[$r]]^{−0.31}, and its flux"], ["dash", "soft", "limit of the flux in T2"]],
    caption: () => "Calculation from equation [[:e9]] with *ℓ* = [[$disc]] for [[$n]] = 2.5, and from equation [[antiplane-proof:e14]] of [[^antiplane-proof]] with the power 0.3125 and all constants 1 for [[$n]] = 4. In both, the material arrives with the creep strain of a field that extends ahead of the disc without an end, and not with that of equation [[:e3]]. Condition 3 limits the integral of [[$envelope]]^{[[$n]]+1} [[$r]] and not the stress at a single distance. The exponent decides whether it admits the stress of the elastic crack. If it does, a part of the energy arrives at the tip in this field, for which no displacement is claimed. For [[$n]] ≥ 3 and under conditions 1 and 2, T1 holds for every stress below an envelope that condition 3 admits. The graph shows one."
  });

  const RATIO = [2.5, 3, 4], size = n => Math.hypot(...passed(n / 2, pi / 2));
  Book.figure("strains-at-tip", {
    alt: "Elastic strain and creep strain in the elastic field of a crack against the distance from the tip for stress exponents 2.5, 3 and 4", height: tallness(3, 342),
    draw(v, g) {
      panels(g, 3, 342).forEach((p, i) => {
        const n = RATIO[i], k = size(n), e = r => r ** -0.5, c = r => k * r ** (1 - n / 2), a = plot(g, p, 342, `[[$n]] = ${n}`, { from: 1e-6, to: 100, log: true, ticks: Book.decades(-6, 2, 2), label: "distance from the tip [[$r]]" }, { from: 1e-2, to: 1e7, log: true, ticks: Book.decades(-2, 6, 2), label: "elastic strain and creep strain" }, n < 3 ? "admitted by condition 3" : "excluded by condition 3");
        const both = Book.range(0, 80).map(j => 10 ** (-6 + j / 10)).filter(r => c(r) > e(r) && c(r) < 1e7); if (both.length) a.area([...both.map(r => [r, c(r)]), ...both.map(r => [r, e(r)]).reverse()], { colour: "violet", fade: 0.16 });
        a.curve(e, { colour: "blue", width: 3 }); a.curve(c, { colour: "violet", width: 3, dash: "8 4" });
      });
    },
    legend: () => [["line", "blue", "elastic strain |[[$shear]]|/[[$G]], proportional to [[$r]]^{−1/2}"], ["dash", "violet", "creep strain |[[$creepshear]]|, proportional to [[$r]]^{1−[[$n]]/2}"], ["area", "violet", "distances at which the creep strain is the larger one"]],
    values: () => RATIO.map(n => [Book.num((3 - n) / 2, 2), `power of [[$r]] in the ratio of creep strain to elastic strain, (3 − [[$n]])/2, for [[$n]] = ${n}`]),
    caption: () => "Calculation from equation [[:e11]] for the elastic field of a crack, |[[$shear]]| = [[$fieldstrength]] [[$r]]^{−1/2}, in the direction [[$azimuth]] = 90°, with [[$G]] = [[$speed]] = [[$norton]] = [[$fieldstrength]] = 1. In this field the elastic strain becomes the larger one towards the tip, at the left, for [[$n]] = 2.5, and the creep strain for [[$n]] = 4. For [[$n]] = 3 the lines are parallel, and the ratio is the same at every distance. For [[$n]] ≥ 3 condition 3 of T1 excludes this stress. A stress that it admits is less singular, and the graphs for [[$n]] = 3 and 4 do not apply to it. The distance at which the lines cross depends on the constants. Both axes are logarithmic."
  });

  // --- [[opening-mode-proof]]
  Book.figure("strain-and-rotation", {
    alt: "Deformed square element as the sum of a shear strain and a rotation", height: w => isWide(w) ? 262 : 226,
    controls: { o: { label: "Rotation *ω*", min: -0.3, max: 0.3, step: 0.05, value: 0.2 } },
    draw({ o }, g) {
      const w = g.width, e = 0.15, P = w / 3, a = isWide(w) ? 112 : 50, base = isWide(w) ? 200 : 158, sub = "[[$displacement]]_{y}";
      [[e + o, e - o, "Element", "∂_{x}" + sub, e + o, "red"], [e, e, "Shear strain", "[[$varepsilon]]_{xy}", e, "blue"], [o, -o, "Rotation", "*ω*", o, "gold"]].forEach(([up, side, title, name, value, c], i) => {
        const x0 = i * P + (P - a) / 2, at = (x, y) => [x0 + (x + side * y) * a, base - (y + up * x) * a];
        g.text(i * P + P / 2, 16, title, { bold: true, at: "middle" }); g.raw(`<rect x="${x0}" y="${base - a}" width="${a}" height="${a}" fill="none" stroke="${hex.soft}" stroke-dasharray="4 4"/>`);
        shape(g, [at(0, 0), at(1, 0), at(1, 1), at(0, 1)], `fill="${hex[c]}" fill-opacity=".2" stroke="${hex[c]}" stroke-width="2.5"`); stroke(g, [at(0, 0), at(1, 0)], `stroke="${hex[c]}" stroke-width="5"`); g.dot(x0, base, { colour: "ink", size: 4 });
        if (i) g.text(i * P, base - a / 2 + 8, i === 1 ? "=" : "+", { at: "middle", bold: true });
        g.text(i * P + P / 2, base + (isWide(w) ? 50 : 54), `${name} = ${Book.num(value, 2)}`, { at: "middle" });
      });
    },
    legend: () => [["line", "red", "deformed element. The slope of its lower side is ∂_{x}[[$displacement]]_{y}, which the flux contains"], ["line", "blue", "part with the shear strain [[$varepsilon]]_{xy}. The stress and the creep law bound it"], ["line", "gold", "part with the rotation *ω*. It changes no strain and no stress, and these give no bound for it at the point"], ["dash", "soft", "element before the deformation"]],
    caption: () => `Calculation from equation [[:e6]] for a shear strain of 0.15, much larger than in a test. The control changes the rotation alone. The slope ∂_{x}[[$displacement]]_{y} then changes, and the strain and the stress do not. A bound of the strain is therefore no bound of the slope. The equation holds for small strains and rotations. At the size drawn here the element under rotation is up to ${Book.num(100 * (Math.hypot(1, 0.3) - 1), 0)} % longer, which is the error of the linear formula.`
  });

  const PLACES = ["disc: elastic strain and power-law creep", "front of the disc: creep strain at most [[$entrystrain]]", "every circle: stresses at most [[$envelope]]([[$pointdistance]]), which does not increase with [[$pointdistance]]. Finite integral of [[$envelope]]^{[[$n]]+1} [[$pointdistance]]", "disc: vertical equilibrium", "faces: [[$sigma]]_{yy} → 0. Ahead: no jump of [[$sigma]]_{yy}, [[$displacement]]_{y}", "outside every circle: regular fields"];
  const number = (g, x, y, k, c = "blue") => g.raw(`<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="11" fill="${hex[c]}"/><text x="${x.toFixed(1)}" y="${(y + 5).toFixed(1)}" text-anchor="middle" style="fill:var(--bg);font-weight:600">${k}</text>`);
  // the list beside the disc, or under it if there is no space for it: left edge, first line, lines of each text, step to the next one, end
  const places = w => { const right = w >= 700, x = right ? 396 : 13, top = right ? 62 : 348, lines = PLACES.map(t => wrap(t, w - x - 24)), step = lines.map(l => Math.max(right ? 44 : 0, 19 * l.length + 9)); return { right, x, top, lines, step, end: top + step.reduce((a, b) => a + b, 0) }; };
  Book.figure("plane-conditions", {
    alt: "Disc around the crack tip with the places at which the six conditions of the theorem hold", height: w => Math.max(356, places(w).end),
    draw(v, g) {
      const w = g.width, list = places(w), D = list.right ? 160 : 150, cx = list.right ? D + 24 : w / 2, cy = D + 14, r = 0.52 * D;
      g.raw(`<circle cx="${cx}" cy="${cy}" r="${D}" fill="var(--wash)" stroke="${hex.soft}"/><circle cx="${cx}" cy="${cy}" r="${r}" fill="none" stroke="${hex.blue}" stroke-width="2"/>`); stroke(g, arc(cx, cy, D, -88, 88, 60), `stroke="${hex.red}" stroke-width="5"`);
      for (const y of [-0.62, -0.36, 0.36, 0.62]) { const x = D * Math.sqrt(1 - y * y); g.arrow(cx + x - 6, cy + y * D, cx + x - 42, cy + y * D, { colour: "soft", width: 1.5, head: 6 }); }
      g.raw(`<path d="M${cx - D} ${cy}H${cx}" stroke="${hex.ink}" stroke-width="5"/><path d="M${cx} ${cy}H${cx + D - 3}" stroke="${hex.gold}" stroke-width="3" stroke-dasharray="8 4"/><path d="M${cx - D} ${cy - 5}H${cx - 6}M${cx - D} ${cy + 5}H${cx - 6}" stroke="${hex.gold}" stroke-width="2"/><path d="M${cx} ${cy}L${cx + r * Math.cos(rad(62))} ${cy - r * Math.sin(rad(62))}" stroke="${hex.blue}"/>`);
      g.dot(cx, cy, { colour: "ink", size: 5 }); g.text(cx + r * 0.5 * Math.cos(rad(62)) - 7, cy - r * 0.5 * Math.sin(rad(62)), "[[$pointdistance]]", { at: "end" }); g.text(cx + 2, cy + 22, "tip");
      number(g, cx - 0.5 * D, cy - 0.62 * D, 1); number(g, cx - 0.5 * D + 28, cy - 0.62 * D, 4); number(g, cx + D * Math.cos(rad(18)) - 2, cy - D * Math.sin(rad(18)), 2, "red"); number(g, cx + r * Math.cos(rad(100)), cy - r * Math.sin(rad(100)), 3); number(g, cx - 0.76 * D, cy, 5, "gold"); number(g, cx + 0.76 * D, cy, 5, "gold"); number(g, cx - 0.3 * D, cy + 0.72 * D, 6);
      const x0 = list.x, colours = ["blue", "red", "blue", "blue", "gold", "blue"];
      let y = list.top; list.lines.forEach((lines, i) => { number(g, x0, y - 5, i + 1, colours[i]); lines.forEach((l, k) => g.text(x0 + 20, y + 19 * k, l)); y += list.step[i]; });
    },
    legend: () => [["line", "red", "front of the disc, where the material enters"], ["line", "blue", "circle of radius [[$pointdistance]] around the tip"], ["line", "ink", "crack"], ["dash", "gold", "crack faces, and line [[$across]] = 0 ahead of the tip"], ["arrow", "soft", "motion of the material, seen from the tip"]],
    caption: () => "Sketch, not to scale. The numbers are those of the conditions in T3, and each stands at the place for which the condition is required. The disc has the radius [[$disc]]. Outside of it the theorem requires nothing. The statement below gives the conditions in full."
  });

  // Boxes of the map of the proof: left and right edge as parts of the width and row, on a screen and on a phone. Title, text, equation, colour.
  const STEPS = {
    stress: { wide: [0, 0.255, 0], small: [0, 0.4, 0], title: "Step 1: stress", text: "[[$envelope]] ≤ *ϵ* [[$pointdistance]]^{−[[$limitpower]]} by [[:e7]], from the finite dissipation, condition 3", to: "e7" },
    strain: { wide: [0.035, 0.3, 1], small: [0.055, 0.44, 1], title: "Step 1: creep strain", text: "≤ [[$boundedstrain]] + |[[$across]]|^{[[$limitpower]]−1} by [[:e8]], from the creep law, conditions 1 and 2", to: "e8" },
    force: { wide: [0.31, 1, 0], small: [0.47, 1, 0], title: "Step 2: force function", text: "|*ψ*| ≤ 4 *a* [[$envelope]](*a*) by [[:e10]], from equilibrium and free faces. No jump ahead of the tip, from condition 5 and [[:e7]]", to: "e10" },
    mean: { wide: [0.36, 0.6, 1], small: [0.52, 0.86, 1], title: "Step 3: mean flux", text: "written as an integral over the ring, [[:e11]]", to: "e11" },
    split: { wide: [0.655, 0.955, 1], small: [0.52, 0.93, 2], title: "Step 4: separation", text: "integrand as strains minus rotation, [[:e15]]. The part with the rotation is a divergence, [[:e16]]", to: "e15" },
    zero: { wide: [0.735, 1, 2], small: [0.64, 1, 3], title: "Step 5: rotation", text: "the integral of the divergence is zero, [[:e17]]", to: "e17" },
    rest: { wide: [0.035, 0.7, 2], small: [0.055, 0.6, 3], title: "Step 6: strains", text: "bound of the rest from the envelope, the creep strain and the force function, [[:e18]]", to: "e18" },
    limit: { wide: [0, 1, 3], small: [0, 1, 4], title: "Step 7: three terms", text: "All three tend to zero with *ϵ*, equation [[:e20]]. The term [[$r]] [[$envelope]]^{2} needs [[$n]] ≥ 3, the other two only [[$n]] > 1", to: "e20", colour: "red" },
    result: { wide: [0, 1, 4], small: [0, 1, 5], title: "Statement (a)", text: "The mean of the flux over the ring tends to zero", to: "statement", colour: "ink" },
  };
  // Uses, compared with the Lean proof by the test. The numbers are the place of a vertical arrow on a screen and on a phone, as parts of the width
  const ARROWS = [["stress", "strain", 0.16, 0.22], ["stress", "force"], ["stress", "limit", 0.0165, 0.027], ["strain", "rest", 0.16, 0.25], ["force", "rest", 0.33, 0.48], ["force", "split", 0.8, 0.895], ["force", "zero", 0.978, 0.966], ["mean", "split", null, 0.69], ["split", "rest", 0.678, 0.56], ["split", "zero", 0.845, 0.78], ["rest", "limit", 0.35, 0.3], ["zero", "limit", 0.87, 0.82], ["limit", "result", 0.5, 0.5]];
  const layout = w => {
    const k = isWide(w) ? "wide" : "small", X = x => 2 + x * (w - 4), boxes = {}, rows = [];
    for (const [name, s] of Object.entries(STEPS)) { const [from, to, row] = s[k], width = X(to) - X(from), titles = wrap(s.title, width - 24), lines = wrap(s.text.replace(/&gt;/g, ">"), width - 18); boxes[name] = { ...s, x: X(from), w: width, row, titles, lines }; rows[row] = Math.max(rows[row] || 0, 15 + 19 * (titles.length + lines.length)); }
    const tops = rows.map((_, i) => 2 + rows.slice(0, i).reduce((a, b) => a + b + 28, 0)); for (const b of Object.values(boxes)) { b.y = tops[b.row]; b.h = rows[b.row]; }
    const arrows = ARROWS.map(([from, to, ...at]) => { const a = boxes[from], b = boxes[to], x = at[k === "wide" ? 0 : 1], y = a.y + a.h / 2; return { from, to, path: x ? [X(x), a.y + a.h, X(x), b.y - 1] : [a.x + a.w, y, b.x - 1, y] }; });
    return { boxes, arrows, height: tops.at(-1) + rows.at(-1) + 4 };
  };
  if (typeof module !== "undefined") Object.assign(module.exports, { ARROWS, layout, places });
  Book.figure("proof-map", {
    alt: "Map of the seven steps of the proof and of the results of each step that the others use", height: w => layout(w).height,
    draw(v, g) {
      const { boxes, arrows } = layout(g.width); for (const { path } of arrows) g.arrow(...path, { colour: "soft" });
      for (const b of Object.values(boxes)) { const c = b.colour || "blue"; g.raw(`<a href="#${b.to === "statement" ? "" : "eq-"}${b.to}"><rect x="${b.x.toFixed(1)}" y="${b.y}" width="${b.w.toFixed(1)}" height="${b.h}" rx="3" fill="var(--wash)" stroke="${hex[c]}" stroke-width="2"/>`); [...b.titles, ...b.lines].forEach((t, i) => g.text(b.x + 9, b.y + 20 + 19 * i, t.replace(/>/g, "&gt;").replace(/</g, "&lt;"), { bold: i < b.titles.length, halo: false })); g.raw("</a>"); }
    },
    legend: () => [["box", "blue", "step and the equation that it gives"], ["box", "red", "step in which the condition [[$n]] ≥ 3 is used"], ["box", "ink", "result"], ["arrow", "soft", "the step at the point of the arrow uses a result of the other"]],
    caption: () => "Map of the proof of (a). The arrows show which step uses which in the proof in Lean. Each box leads to its equation. The part with the rotation has no bound at a point, but its integral is zero. The part with the strains is bounded by the creep strain of step 1 and the force function of step 2. The small number *ϵ* enters step 7 directly from step 1. All later steps contain the weight of step 3 and the two parts of step 4. For these, only the arrows to the next steps are drawn. Three further uses are not drawn. Step 5 takes the bounds of the weight and the existence of its integral from step 6, and step 3 takes the existence of the integral [[:e11]] from step 5."
  });

  const half = w => isWide(w) ? 150 : Math.min(128, (w - 102) / 2); // of the square
  Book.figure("cut-ring", {
    alt: "Square around the ring, cut along the crack plane, with the values of the vector field on its edges", height: w => 2 * half(w) + 76,
    draw(v, g) {
      const w = g.width, D = half(w), cx = w / 2, cy = D + 40, h = 15, s = D + 1;
      g.raw(`<rect x="${cx - s}" y="${cy - s}" width="${2 * s}" height="${s - h}" fill="var(--wash)" stroke="${hex.soft}" stroke-width="2"/><rect x="${cx - s}" y="${cy + h}" width="${2 * s}" height="${s - h}" fill="var(--wash)" stroke="${hex.soft}" stroke-width="2"/>`);
      const a1 = Math.asin(h / D) * 180 / pi, a2 = Math.asin(h / (D / 2)) * 180 / pi; for (const o of [0, 180]) shape(g, [...arc(cx, cy, D, o + a1, o + 180 - a1, 60), ...arc(cx, cy, D / 2, o + 180 - a2, o + a2, 60)], `fill="${hex.blue}" fill-opacity=".25" stroke="${hex.blue}"`);
      g.raw(`<path d="M${cx - s} ${cy}H${cx}" stroke="${hex.ink}" stroke-width="4"/><path d="M${cx} ${cy}H${cx + s}" stroke="${hex.soft}" stroke-dasharray="3 4"/>`); g.dot(cx, cy, { colour: "ink", size: 5 });
      for (const y of [-h, h]) { stroke(g, [[cx - D, cy + y], [cx - D / 2, cy + y]], `stroke="${hex.gold}" stroke-width="5"`); stroke(g, [[cx + D / 2, cy + y], [cx + D, cy + y]], `stroke="${hex.red}" stroke-width="5"`); }
      for (const q of [0.62, 0.75, 0.88]) { const x = cx + q * D; g.arrow(x, cy - h - 30, x, cy - h - 3, { colour: "red", head: 6 }); g.arrow(x, cy + h + 3, x, cy + h + 30, { colour: "red", head: 6 }); }
      g.text(cx, 20, "*P* = 0 on the edge of the square", { at: "middle" }); g.text(cx - D * 0.75, cy - h - 12, "*P*_{y} → 0", { at: "middle" }); g.text(cx - D * 0.75, cy + h + 22, "*P*_{y} → 0", { at: "middle" }); g.text(cx, cy - D * 0.68, "∫ *D* d*S*", { at: "middle", bold: true }); g.text(cx, cy + D * 0.76, "∫ *D* d*S*", { at: "middle", bold: true });
      const e = cx + s + 8; if (isWide(w)) { g.text(e, cy - h - 8, "*P*_{y}([[$ahead]], *h*)"); g.text(e, cy + h + 16, "*P*_{y}([[$ahead]], −*h*)"); } g.raw(`<path d="M${cx - s - 10} ${cy - h}h-12M${cx - s - 10} ${cy}h-12M${cx - s - 16} ${cy - h}V${cy}" stroke="${hex.ink}"/>`); g.text(cx - s - 28, cy - 2, "*h*", { at: "end" });
      g.text(cx - s, cy + s + 22, "crack"); g.text(cx + s, cy + s + 22, "line ahead of the tip", { at: "end" });
    },
    legend: () => [["area", "blue", "ring between the circles of radius [[$r]]/2 and [[$r]]. The weight, and with it *P*, is zero outside"], ["line", "gold", "edges of the cut along the faces: *P*_{y} tends to zero, because *ψ* and [[$sigma]]_{yy} do and the displacements are bounded"], ["line", "red", "edges of the cut ahead of the tip"], ["arrow", "red", "*P*_{y} is the same on both edges for *h* → 0: what leaves the upper part enters the lower one"], ["line", "soft", "edge of the square |[[$ahead]]| ≤ [[$r]], |[[$across]]| ≤ [[$r]]"]],
    caption: () => "Sketch of equation [[:e17]]. *D* is the part of the integrand with the rotation, and *P* the vector field of which *D* is the divergence. *h*: half the height of the cut, which is enlarged. The integral of the divergence over the two parts is equal to what crosses their edges. Nothing crosses the edge of the square. The faces contribute nothing in the limit, and the two edges ahead of the tip cancel. The part of the flux with the rotation therefore adds nothing to the mean. The sense of the arrows is an example."
  });

  // --- [[opening-mode-conditions]]
  Book.figure("parallel-tension", {
    alt: "Body with a crack under tension parallel to the crack, and its energy flux with the mean flux against the radius", height: w => isWide(w) ? 330 : 590,
    draw(v, g) {
      const [p, q] = panels(g, 2, 0), tall = isWide(g.width) ? 0 : 250, cx = p.x + p.w / 2, cy = 136, r1 = 36, r2 = 72, W = Math.min(p.w / 2 - 44, 130);
      g.text(p.x + 4, 16, "Body", { bold: true }); g.raw(`<rect x="${cx - W}" y="${cy - 94}" width="${2 * W}" height="188" fill="var(--wash)" stroke="${hex.ink}"/><circle cx="${cx}" cy="${cy}" r="${r2}" fill="${hex.gold}" fill-opacity=".3" stroke="${hex.blue}" stroke-width="2"/><circle cx="${cx}" cy="${cy}" r="${r1}" fill="var(--wash)" stroke="${hex.blue}" stroke-width="2"/><path d="M${cx - W} ${cy}H${cx}" stroke="${hex.ink}" stroke-width="4"/>`); g.dot(cx, cy, { colour: "ink", size: 5 });
      for (const y of [-70, -23, 23, 70]) { g.arrow(cx - W - 4, cy + y, cx - W - 34, cy + y, { colour: "red" }); g.arrow(cx + W + 4, cy + y, cx + W + 34, cy + y, { colour: "red" }); }
      g.text(cx + 7, cy - r1 + 17, "[[$r]]_{1}"); g.text(cx + 7, cy - r2 + 18, "[[$r]]_{2}");
      const a = plot(g, { ...q, y: tall }, isWide(g.width) ? 320 : 330, "Energy flux", { from: 0, to: 1, ticks: [0, 0.5, 1].map(x => [x, String(x)]), label: "radius [[$r]] / [[$disc]]" }, { from: 0, to: 3.3, ticks: Book.ticks(0, 1, 2, 3), label: "energy flux and its mean" }), pts = Book.range(0, 50).map(i => i / 50);
      a.area([...pts.map(r => [r, pi * r * r]), ...pts.map(r => [r, pi * r * r / 4]).reverse()], { colour: "blue", fade: 0.14 }); for (const [k, look] of [[1, { colour: "blue", width: 3.5 }], [1 / 4, { colour: "blue", width: 2, dash: "2 4" }], [5 / 8, { colour: "ink", dash: "8 4", width: 2.5 }]]) a.curve(r => k * pi * r * r, { ...look, points: 50 });
    },
    legend: () => [["arrow", "red", "tension [[$sigma]]_{xx} = 1 parallel to the crack"], ["area", "gold", "ring between two circles. Its area is the energy that creep consumes there per new crack area"], ["line", "blue", "flux *[[$flux]]*([[$r]]) = π[[$r]]^{2}"], ["dash", "ink", "weighted mean of the flux over the circles between [[$r]]/2 and [[$r]], (5/8) π[[$r]]^{2} for the weight [[$ringweight]] of [[opening-mode-proof]]"], ["dash", "blue", "dotted: flux at the inner edge of the ring, *[[$flux]]*([[$r]]/2) = π[[$r]]^{2}/4"], ["area", "blue", "range between *[[$flux]]*([[$r]]/2) and *[[$flux]]*([[$r]]), which contains the mean by equation [[opening-mode-proof:e21]] of [[opening-mode-proof]]"]],
    caption: () => "Sketch of the body and calculation for the field [[:e23]], in its units. The crack does not disturb a tension parallel to it, so that the stress is finite at the tip. The flux falls to zero with the area of the circle, and the mean lies between its values at the two edges of the ring."
  });

  Book.figure("opening-inflow", {
    alt: "Energy that flows through two circles around the tip of an elastic crack in the opening mode, against the direction", height: w => isWide(w) ? 360 : 640,
    draw(v, g) {
      const [p, q] = panels(g, 2, 0), tall = isWide(g.width) ? 0 : 320, cx = p.x + p.w / 2, cy = 168, L = 44;
      g.text(p.x + 4, 16, "Energy through two circles", { bold: true }); g.raw(`<rect x="${p.x + 2}" y="28" width="${p.w - 4}" height="280" fill="var(--wash)"/><path d="M${p.x + 2} ${cy - 7}L${cx} ${cy}L${p.x + 2} ${cy + 7}" fill="var(--bg)" stroke="${hex.ink}" stroke-width="2"/>`);
      for (const r of [22, 84]) { g.raw(`<circle cx="${cx}" cy="${cy}" r="${r}" fill="none" stroke="${hex.blue}" stroke-width="2"/>`); for (const d of Book.range(r > 50 ? -165 : -150, 165, r > 50 ? 15 : 30)) { const s = Math.sin(rad(d)) ** 2 * L, t = rad(d), c = Math.cos(t), z = Math.sin(t); if (s > 5) g.arrow(...[cx + (r + s + 2) * c, cy - (r + s + 2) * z, cx + (r + 2) * c, cy - (r + 2) * z].map(x => +x.toFixed(1)), { colour: "blue", width: 2, head: 6 }); } }
      g.dot(cx, cy, { colour: "ink", size: 4 }); g.text(cx + 27, cy + 5, "[[$r]]_{1}"); g.text(cx + 90, cy + 5, "[[$r]]_{2}");
      const a = plot(g, { ...q, y: tall }, isWide(g.width) ? 340 : 320, "Density on each circle", { from: -180, to: 180, ticks: [-180, -90, 0, 90, 180].map(x => [x, `${String(x).replace("-", "−")}°`]), label: "angle [[$azimuth]]" }, { from: 0, to: 0.4, ticks: [0, 0.1, 0.2, 0.3, 0.4].map(y => [y, Book.num(y, 1)]), label: "flux per radian / *[[$flux]]*" }), f = d => Math.sin(rad(d)) ** 2 / pi;
      a.area([[-180, 0], ...Book.range(-180, 180, 4).map(d => [d, f(d)]), [180, 0]], { colour: "blue", fade: 0.2 }); a.curve(f, { colour: "blue", width: 3.5 });
    },
    legend: () => [["arrow", "blue", "energy that flows through an element of the circle towards the tip, per unit of angle. The length is proportional to sin^{2} [[$azimuth]], with one scale for both circles"], ["line", "blue", "the same as a graph, (1/π) sin^{2} [[$azimuth]], on every circle"], ["area", "blue", "flux through the circle: 1 on every circle"]],
    caption: () => "Calculation from equations [[:flux]] and [[:e24]] for the elastic crack in plane strain, without creep. Most of the energy arrives from above and from below, and none from straight ahead. The stress grows towards the tip as [[$r]]^{−1/2} and the energy per length of the circle as 1/[[$r]], while the circle becomes shorter in proportion to [[$r]]. The flux [[:e25]] is therefore the same on both circles. Condition 3 admits this stress for [[$n]] &lt; 3 only."
  });

  // --- [[open-rates]]
  const share = { two: 2 / 3, one: 1 };
  const PLACE = [13, 4, 19, 8, 22, 1, 16, 11, 6, 20, 3, 14, 9, 23, 0, 17, 12, 5, 21, 7, 18, 2, 15, 10]; // cell of each cavity, in the order of formation
  Book.figure("cavities-of-different-age", {
    alt: "Grain boundary seen from above with cavities of different age, and the area that they cover against the time", height: w => isWide(w) ? 330 : 590, choices: { k: { label: "Power *p* of the age", options: [["two", "*p* = 2/3, constant shape"], ["one", "*p* = 1"]] } },
    controls: { t: { label: "Time [[$t]] / [[$tr]]", min: 0.05, max: 1, step: 0.05, value: 0.6 } },
    draw({ t, k }, g) {
      const [p, q] = panels(g, 2, 0), tall = isWide(g.width) ? 0 : 268, power = share[k], W = p.w - 8, H = 226, c = Math.min(W / 6, H / 4), x0 = p.x + 4 + (W - 6 * c) / 2, y0 = 28, all = cavities(t, power), area = 24 * c * c;
      g.text(p.x + 4, 16, "Grain boundary, seen from above", { bold: true }); g.raw(`<rect x="${x0}" y="${y0}" width="${6 * c}" height="${4 * c}" fill="var(--wash)" stroke="${hex.ink}"/>`);
      all.forEach(([u, a], i) => { if (!a) return; const m = PLACE[i], jx = 0.08 * Math.sin(9 * i), jy = 0.08 * Math.cos(7 * i); g.raw(`<circle cx="${(x0 + (m % 6 + 0.5 + jx) * c).toFixed(1)}" cy="${(y0 + (Math.floor(m / 6) + 0.5 + jy) * c).toFixed(1)}" r="${Math.sqrt(a * area / pi).toFixed(1)}" fill="${hex.red}" fill-opacity="${(0.2 + 0.6 * (t - u)).toFixed(2)}" stroke="${hex.red}" stroke-width="1.5"><title>formed at ${Book.num(u, 2)} of the life</title></circle>`); });
      const a = plot(g, { ...q, y: tall }, 322, "Area of all cavities", { from: 0, to: 1.05, ticks: [0, 0.5, 1].map(x => [x, String(x)]), label: "time [[$t]] / [[$tr]]" }, { from: 0, to: 0.36, ticks: [0, 0.1, 0.2, 0.3].map(y => [y, String(y)]), label: "area *a*([[$t]]) / area of the boundary" }), f = x => FULL * x ** (1 + power);
      a.across(FULL, { colour: "ink" }); a.curve(f, { to: 1, colour: "red", width: 3.5 }); a.point(t, f(t), { colour: "red", size: 7 }); a.label(0.03, FULL, "rupture (assumed)", { dy: -8 });
    },
    legend: () => [["open", "red", "cavity. It forms at some time and covers an area proportional to its age to the power *p*. The fill is stronger for an older cavity"], ["line", "red", "area of all cavities, equation [[:e1]], proportional to [[$t]]^{1+*p*}"], ["dot", "red", "selected time"], ["dash", "ink", "area at which the boundary ruptures, assumed as 0.3"]],
    values: ({ t, k }) => [[String(cavities(t, share[k]).filter(c => c[1]).length), "cavities of 24 have formed. Their number is proportional to the time"], [Book.num(cavities(t, share[k]).reduce((s, c) => s + c[1], 0), 3), "sum of the areas drawn"], [Book.num(FULL * t ** (1 + share[k]), 3), "*a*([[$t]]) by equation [[:e1]]"]],
    caption: () => "Calculation for the model with a constant creep rate. Cavities form at equal intervals, in number proportional to the creep strain, and their places are arbitrary. Two rates enter the area: the rate *N* of formation follows creep, and the rate *B* of growth follows diffusion. The time to rupture therefore contains both activation energies. The 24 cavities, the area at rupture and the absence of contact between cavities are assumed for the drawing."
  });

  // --- [[open-fracture-zone]]
  Book.figure("strip-ahead", {
    alt: "Strip ahead of the crack tip that opens under traction, and the opening that it collects from material ahead", height: w => isWide(w) ? 350 : 620,
    draw(v, g) {
      const [p, q] = panels(g, 2, 0), tall = isWide(g.width) ? 0 : 278, n = 5, m = 9 / 6, cy = 142, xt = p.x + 0.3 * p.w, end = p.x + p.w - 8, u = (end - xt) / 9, half = X => 20 * X ** (1 - m), xs = Book.range(0, 60).map(i => 1 + 9 * i / 60), at = X => xt + (X - 1) * u;
      g.text(p.x + 4, 16, "Strip on the crack line", { bold: true }); const top = [[p.x + 4, cy - 30], [xt, cy - 20], ...xs.map(X => [at(X), cy - half(X)])], low = top.map(([x, y]) => [x, 2 * cy - y]);
      shape(g, [...top, [end, 30], [p.x + 4, 30]], `fill="var(--wash)" stroke="none"`); shape(g, [...low, [end, 254], [p.x + 4, 254]], `fill="var(--wash)" stroke="none"`); shape(g, [...top.slice(1), ...low.slice(1).reverse()], `fill="${hex.gold}" fill-opacity=".4"`);
      for (const P of [top, low]) { stroke(g, P.slice(0, 2), `stroke="${hex.ink}" stroke-width="2.5"`); stroke(g, P.slice(1), `stroke="${hex.gold}" stroke-width="2"`); }
      for (const X of [1.5, 3, 4.5, 6, 7.5, 9]) { const l = 52 * X ** (-1 / (n + 1)), x = at(X); g.arrow(x, cy - half(X) - 3, x, cy - half(X) - 3 - l, { colour: "red", head: 6 }); g.arrow(x, cy + half(X) + 3, x, cy + half(X) + 3 + l, { colour: "red", head: 6 }); }
      g.raw(`<path d="M${xt - 7} ${cy - 20}V${cy + 20}m-4 0h8M${xt - 11} ${cy - 20}h8" stroke="${hex.ink}" stroke-width="1.5"/>`); g.text(xt - 14, cy + 5, "*δ*_{c}", { at: "end" }); g.text(p.x + 10, cy + 54, "crack"); g.text(at(4.5), 46, "traction [[$sigma]]_{y}", { at: "middle" }); g.arrow(xt, 236, at(3), 236, { colour: "ink", width: 1.5, head: 6 }); g.text(at(3) + 6, 241, "[[$ahead]]"); g.arrow(p.x + 60, 236, p.x + 20, 236, { colour: "soft", width: 1.5, head: 6 }); g.text(p.x + 10, 226, "material", { soft: true });
      const a = plot(g, { ...q, y: tall }, 340, "Opening collected at the distance *X*", { from: 1, to: 1e6, log: true, ticks: Book.decades(0, 6, 2), label: "length of the strip *L* / *X*" }, { from: 0, to: 12, ticks: Book.ticks(0, 2, 4, 6, 8, 10, 12), label: "opening, relative to *X* times the local rate/[[$speed]]" });
      for (const [N, c, dx, dy, l] of [[9, "blue", -4, -10, 9e5], [7.5, "blue", -4, -10, 9e5], [6, "red", 10, 24, 6e4], [4.8, "red", -8, 6, 300]]) { const f = L => opening(N / (n + 1), L); a.curve(f, { colour: c, dash: c === "red" && "8 4", width: 3, points: 400 }); a.label(l, f(l), `*N* = ${N}`, { dx, dy, at: dx < 0 ? "end" : "start" }); }
    },
    legend: () => [["arrow", "red", "traction across the strip, [[$sigma]]_{y} ∝ [[$ahead]]^{−1/([[$n]]+1)}"], ["area", "gold", "strip, which opens by *δ* under the traction. The crack begins where the opening reaches *δ*_{c}"], ["line", "blue", "*N* &gt; [[$n]] + 1: the opening has a limit for a long strip"], ["dash", "red", "*N* ≤ [[$n]] + 1: the opening grows without limit with the length of the strip"]],
    caption: () => { const far = [1.5, 1.25].map(m => [1 / (m - 1), 1 - opening(m, 100) * (m - 1)]); return `Sketch, not to scale, and calculation for [[$n]] = 5. A material point comes from the right and opens under the traction until it reaches the tip. The graph shows ∫ [[$ahead]]^{−*N*/([[$n]]+1)} d[[$ahead]] from *X* to *L*, divided by *X*^{1−*N*/([[$n]]+1)}. *L*: length of the strip over which the opening is collected. For *N* = 9 and 7.5 the opening has a limit, ${far.map(x => Book.num(x[0], 0)).join(" and ")} in the units of the graph. The part of it that comes from beyond the distance 100 *X* is ${far.map(x => Book.num(100 * x[1], 0)).join(" % and ")} %. For *N* = 6 and 4.8 the opening increases without limit with the length, and the size of the body enters the result, condition [[:e5]].`; }
  });

  Book.figure("two-creep-rates", {
    alt: "Creep rate against the distance from the tip in the field of a growing crack and in that of a stationary crack, and the creep strain collected on the way to the tip", height: w => isWide(w) ? 340 : 660,
    controls: { n: { label: "Stress exponent [[$n]]", min: 4, max: 15, step: 1, value: 10 }, v: { label: "Speed of the crack relative to a reference speed, at constant [[$Cstar]]", min: -1, max: 1, step: 0.1, value: 0, show: x => Book.num(10 ** x, 2) } },
    draw({ n, v }, g) {
      const [p, q] = panels(g, 2, 330), a = plot(g, p, 330, "Creep rate", { from: 1e-2, to: 1e2, log: true, ticks: Book.decades(-2, 2), label: "distance from the tip [[$r]] / [[$r]]_{e}" }, { from: 1e-4, to: 1e4, log: true, ticks: Book.decades(-4, 4, 2), label: "creep rate [[$rate]] / [[$rate]]([[$r]]_{e})" });
      if (v) a.curve(r => growing(n, 1, r), { colour: "blue", width: 1.5, fade: 0.5 }); a.curve(r => standing(n, r), { colour: "red", dash: "8 4", width: 3 }); a.curve(r => growing(n, 10 ** v, r), { colour: "blue", width: 3.5 });
      const k = 1 / (n + 1), f = x => 1 - x ** k, b = plot(g, q, 330, "Creep strain on the path of the tip", { from: 0, to: 1, ticks: [0, 0.5, 1].map(x => [x, String(x)]), label: "distance from the tip [[$r]] / *L*" }, { from: 0, to: 1.05, ticks: [0, 0.5, 1].map(x => [x, String(x)]), label: "creep strain / that at the tip" });
      b.curve(x => f(0.1) * (x / 0.1) ** (-n * k), { from: 1e-3, colour: "gold", dash: "2 4", points: 800 }); b.line(Book.range(0, 200).map(i => (i / 200) ** 4).map(x => [x, f(x)]), { colour: "red", width: 3.5 });
    },
    legend: ({ v }) => [["line", "blue", `growing crack, [[:e6]]: the rate depends on the speed and not on the load${v ? ". Thin: at the reference speed" : ""}`], ["dash", "red", "stationary crack: the rate depends on [[$Cstar]] and not on the speed"], ["line", "red", "second graph: creep strain collected in the field of the stationary crack during growth, [[:e7]]. It is finite at the tip"], ["dash", "gold", "second graph, dotted: a strain proportional to [[$r]]^{−[[$n]]/([[$n]]+1)}, equal to the other one at 0.1 *L*. It has no limit at the tip"]],
    values: ({ n }) => [[Book.num(-n / (n - 1), 2), "power of [[$r]] in the rate of the growing crack, −[[$n]]/([[$n]] − 1)"], [Book.num(-n / (n + 1), 2), "power of [[$r]] in the rate of the stationary crack, −[[$n]]/([[$n]] + 1)"]],
    caption: () => "Calculation from equations [[:e6]] and [[:e7]] for the two assumed fields, each taken alone. [[$r]]_{e}: distance at which both rates are equal at the reference speed. *L*: distance at which the observation starts. For a high exponent the two lines have almost the same slope, and a measured slope hardly distinguishes them. A change of the speed at constant [[$Cstar]] moves one line and not the other."
  });
}
