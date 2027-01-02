// Graphs on the guaranteed life of a body with cracks. Data: data/crack-life-extract.py
{
  const plate = Book.data("crack-life-plate"), tests = Book.data("crack-life-tests");
  const Q = plate.q, num = Book.num, grid = (a, b, k) => Book.range(0, k).map(i => a + (b - a) * i / k);
  const floor = (v, d = 2) => num(Math.floor(v * 10 ** d + 1e-9) / 10 ** d, d);                          // a guaranteed value is never rounded up
  const at = (x, y, v) => { let i = 1; while (i < x.length - 1 && x[i] < v) i++; return y[i - 1] + (v - x[i - 1]) / (x[i] - x[i - 1]) * (y[i] - y[i - 1]); };
  const hull = p => { const h = []; for (const r of p) { while (h.length > 1) { const [a, b] = [h[h.length - 2], h[h.length - 1]]; if ((r[1] - b[1]) * (b[0] - a[0]) <= (b[1] - a[1]) * (r[0] - b[0])) h.pop(); else break; } h.push(r); } return h; };
  const sum = (h, q) => h.slice(1).reduce((s, r, i) => s + (r[0] - h[i][0]) * ((r[1] - h[i][1]) / (r[0] - h[i][0])) ** -q, 0);   // Theorem 2 without 1/(D S)
  const grown = plate.a.map(v => v - plate.a[0]), exponents = { label: "Stress exponent", options: [["3", "[[$n]] = 3"], ["10", "[[$n]] = 10"]], value: "3" };
  const line = (g, x1, y1, x2, y2, c = "ink", k = 1.5, dash = "") => g.raw(`<path d="M${x1} ${y1}L${x2} ${y2}" stroke="var(--${c})" stroke-width="${k}" fill="none"${dash ? ` stroke-dasharray="${dash}"` : ""}/>`);
  const box = (g, x, y, w, h, fill = "wash", stroke = "ink", k = 1.5) => g.raw(`<rect x="${x.toFixed(1)}" y="${y.toFixed(1)}" width="${w.toFixed(1)}" height="${h.toFixed(1)}" fill="var(--${fill})" stroke="var(--${stroke})" stroke-width="${k}"/>`);

  const frame = (g, x, y, w, h) => g.raw(`<path d="M${x.toFixed(1)} ${y.toFixed(1)}h${w.toFixed(1)}v${h.toFixed(1)}h${(-w).toFixed(1)}Z" fill="none" stroke="var(--ink)" stroke-width="1.5"/>`);

  // ---------- chapter page ----------
  Book.figure("crack-power", {
    alt: "Plate in tension with a crack in the middle, and its creep power against the crack length. The slope is C*",
    height: w => w < 640 ? 690 : 380, choices: { n: exponents },
    controls: { a: { label: "Crack length relative to the width, [[$cracklength]]/[[$platewidth]]", min: 0.1, max: 0.6, step: 0.01, value: 0.4 } },
    draw({ n, a }, g) {
      const w = g.width, narrow = w < 640, d = plate[n], first = d.omega[0], om = d.omega.map(v => v / first), y = at(plate.a, om, a), c = at(plate.a, d.c_star, a) / first;
      const x0 = narrow ? (w - 180) / 2 : 46, top = 84, half = 90 * a, mid = x0 + 90, speed = 6 + 34 * y / om[om.length - 1];
      box(g, x0, top, 180, 180);
      for (const k of [18, 54, 126, 162]) { g.arrow(x0 + k, top - 3, x0 + k, top - 26, { width: 1.5, head: 6 }); g.arrow(x0 + k, top + 183, x0 + k, top + 206, { width: 1.5, head: 6 }); }
      g.text(mid, top - 34, "load [[$load]]", { at: "middle" }); g.text(mid, top + 230, "load [[$load]]", { at: "middle" });
      g.raw(`<ellipse cx="${mid}" cy="${top + 90}" rx="${half}" ry="${2 + 7 * a}" fill="var(--bg)" stroke="var(--ink)" stroke-width="1.5"/>`);
      for (const e of [-1, 1]) { g.dot(mid + e * half, top + 90, { colour: "red", size: 4 }); g.text(mid + e * (half + 8), top + 82, "[[$Cstar]]", { at: e < 0 ? "end" : "start", colour: "red" }); }
      line(g, mid - half, top + 112, mid + half, top + 112, "soft"); line(g, mid - half, top + 104, mid - half, top + 120, "soft"); line(g, mid + half, top + 104, mid + half, top + 120, "soft"); g.text(mid, top + 134, "[[$cracklength]]", { at: "middle" });
      line(g, x0, top + 262, x0 + 180, top + 262, "soft"); line(g, x0, top + 254, x0, top + 270, "soft"); line(g, x0 + 180, top + 254, x0 + 180, top + 270, "soft"); g.text(mid, top + 282, "[[$platewidth]]", { at: "middle" });
      g.arrow(x0 + 200, top, x0 + 200, top - speed, { colour: "gold", width: 3 }); g.arrow(x0 + 200, top + 180, x0 + 200, top + 180 + speed, { colour: "gold", width: 3 }); g.text(x0 + 208, top + 14, "[[$extensionrate]]/2", { colour: "gold" }); g.text(x0 + 208, top + 174, "[[$extensionrate]]/2", { colour: "gold" });
      const high = n === "3" ? 6 : 1200, s = g.axes({ x: { from: 0.1, to: 0.6, ticks: Book.ticks(0.1, 0.2, 0.3, 0.4, 0.5, 0.6), label: "crack length [[$cracklength]]/[[$platewidth]]" }, y: { from: 0, to: high, ticks: n === "3" ? Book.ticks(0, 2, 4, 6) : Book.ticks(0, 400, 800, 1200), label: "creep power [[$creeppower]]/[[$creeppower]]_{0}" }, box: narrow ? [54, 424, w - 14, 640] : [348, 40, w - 14, 322] });
      s.line(plate.a.map((v, i) => [v, om[i]]), { colour: "blue", width: 3 });
      const l = Math.max(0.1, a - 0.14, a - y / c), r = Math.min(0.6, a + 0.14, a + (high - y) / c); s.line([[l, y + c * (l - a)], [r, y + c * (r - a)]], { colour: "red", width: 2 }); s.point(a, y, { colour: "ink" });
    },
    legend: () => [["line", "blue", "creep power [[$creeppower]] of the whole plate, computed with finite elements"], ["line", "red", "tangent. Its slope is [[$Cstar]] at each tip"], ["dot", "ink", "selected crack length"], ["arrow", "gold", "rate [[$extensionrate]] at which the ends part, not to scale"], ["arrow", "ink", "load [[$load]], constant"]],
    values: ({ n, a }) => { const d = plate[n], y = at(plate.a, d.omega, a) / d.omega[0], c = at(plate.a, d.c_star, a) / d.c_star[0], show = v => v < 100 ? num(v, 1) : num(v, 0); return [[show(y), "creep power [[$creeppower]]/[[$creeppower]]_{0}"], [show(c), "[[$Cstar]] relative to [[$Cstar]] at [[$cracklength]]/[[$platewidth]] = 0.1"]]; },
    caption: () => "Calculation (crack_life.py): plate in plane stress with the length equal to the width [[$platewidth]], steady Norton creep, constant load. [[$creeppower]]_{0} is the creep power at [[$cracklength]]/[[$platewidth]] = 0.1. The plate has the thickness 1, so that the grown area is α = [[$cracklength]] − 0.1 [[$platewidth]]."
  });

  const clock = n => { const c = plate[n].c_star, t = [0]; for (let i = 1; i < c.length; i++) t.push(t[i - 1] + (grown[i] - grown[i - 1]) * (c[i] ** -Q + c[i - 1] ** -Q) / 4); return t; };   // two tips, D = 1
  const few = (n, end, k) => { const d = plate[n]; return sum(hull(grid(0, end, k).map(x => [x, at(grown, d.omega, x)])), Q) / 2; };
  const ligament = (n, end) => { const d = plate[n], p = grown.filter(x => x <= end + 1e-9).map((x, i) => [x, i ? d.ligament[i] : d.whole]); return p.length < 2 ? 0 : sum(hull(p), Q) / 2; };
  Book.figure("growth-window", {
    alt: "Grown crack area against time: computed growth and the region that the theorem excludes", height: 400, choices: { n: exponents },
    controls: { k: { label: "Number of steps [[$steps]] in Theorem 2", min: 1, max: 10, step: 1, value: 3 } },
    draw({ n, k }, g) {
      const t = clock(n), life = t[100], a = g.axes({ x: { from: 0, to: 1.05, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "time [[$t]]/[[$computedtime]]" }, y: { from: 0, to: 0.5, ticks: Book.ticks(0, 0.1, 0.2, 0.3, 0.4, 0.5), label: "grown area [[$grownarea]]/[[$platewidth]]" } });
      const low = grown.filter((_, i) => i % 2 === 0).map(x => [x ? few(n, x, k) / life : 0, x]);
      a.area([[0, 0], ...low, [0, 0.5]], { colour: "blue" }); a.line(low, { colour: "blue", width: 3 });
      a.line(grown.filter((_, i) => i % 4 === 0).map(x => [ligament(n, x) / life, x]), { colour: "gold", dash: true });
      a.line(t.map((v, i) => [v / life, grown[i]]), { colour: "ink", width: 3 });
    },
    legend: ({ k }) => [["line", "ink", "computed growth with the speed [[$growthfactor]] ([[$Cstar]])^{[[$growthexponent]]} at both tips"], ["line", "blue", `least time by Theorem 2 with [[$steps]] = ${k}, from the computed creep power`], ["area", "blue", "excluded region: the area [[$grownarea]] cannot be reached so early"], ["dash", "gold", "least time by Theorem 4, from load, size, creep law, growth law, crack length at the start and [[$frontlength]]"]],
    values: ({ n, k }) => { const life = clock(n)[100]; return [[floor(few(n, 0.5, k) / life), "least time over computed time [[$computedtime]], Theorem 2"], [floor(ligament(n, 0.5) / life), "least time over computed time [[$computedtime]], Theorem 4"]]; },
    caption: () => "Calculation for the plate above with [[$growthexponent]] = 0.85 and [[$frontlength]] = 2 tips, thickness 1. [[$computedtime]] is the computed time in which the crack grows from 0.1 to 0.6 of the width [[$platewidth]]. Steady creep from the start. The selected [[$steps]] is that of the blue line. The line of Theorem 4 uses one step for each 0.005 [[$platewidth]] of growth, up to 100 steps, and leaves out values after which a slope would fall. The creep power of the blue line comes from crack_life.py, with its numerical error of a few per cent. Least times are rounded down."
  });

  Book.figure("front-time", {
    alt: "Crack plane with a front that sweeps a strip of new area, and the time per grown area as a graph. The area below the line is the time", height: w => w < 640 ? 640 : 380, choices: { n: exponents },
    controls: { e: { label: "Grown area [[$grownarea]]/[[$platewidth]]", min: 0.01, max: 0.5, step: 0.01, value: 0.2 } },
    draw({ n, e }, g) {
      const w = g.width, narrow = w < 640, d = plate[n], x0 = narrow ? (w - 300) / 2 : 10, y0 = 50, wide = 300, high = 170, front = x0 + 150, strip = 34;
      g.raw(`<rect x="${x0}" y="${y0}" width="${wide}" height="${high}" fill="var(--wash)"/><rect x="${x0}" y="${y0}" width="${front - x0}" height="${high}" fill="var(--bg)"/><rect x="${front}" y="${y0}" width="${strip}" height="${high}" fill="var(--red)" fill-opacity=".25"/>`); frame(g, x0, y0, wide, high);
      line(g, front, y0, front, y0 + high, "red", 4); line(g, front + strip, y0, front + strip, y0 + high, "red", 1.5, "5 3"); g.arrow(front + 3, y0 + high / 2, front + strip + 34, y0 + high / 2, { width: 2 }); g.text(front + strip + 40, y0 + high / 2 + 5, "[[$speed]]");
      g.text(x0 + 14, y0 + 30, "cracked", { halo: false }); g.text(x0 + wide - 12, y0 + 30, "uncracked", { at: "end", halo: false }); g.text(x0, y0 - 14, "crack plane, seen from above");
      const m = front - 18; line(g, m, y0 + 2, m, y0 + high - 2, "soft"); line(g, m - 6, y0 + 2, m + 6, y0 + 2, "soft"); line(g, m - 6, y0 + high - 2, m + 6, y0 + high - 2, "soft"); g.text(m - 10, y0 + high / 2 + 5, "[[$frontlength]]", { at: "end" });
      g.text(x0, y0 + high + 26, "new area in a short time d[[$t]]:"); g.text(x0, y0 + high + 50, "d[[$grownarea]] = [[$frontlength]] [[$speed]] d[[$t]] = [[$frontlength]] [[$growthfactor]] ([[$Cstar]])^{[[$growthexponent]]} d[[$t]]");
      const a = g.axes({ x: { from: 0, to: 0.5, ticks: Book.ticks(0, 0.1, 0.2, 0.3, 0.4, 0.5), label: "grown area [[$grownarea]]/[[$platewidth]]" }, y: { from: 0, to: 1.05, ticks: Book.ticks(0, 0.5, 1), label: "time per area, relative to the start" }, box: narrow ? [54, 360, w - 14, 590] : [376, 40, w - 14, 322] });
      const pace = grown.map((v, i) => [v, (d.c_star[i] / d.c_star[0]) ** -Q]), y = at(grown, pace.map(r => r[1]), e); a.area([[0, 0], ...pace.filter(r => r[0] < e), [e, y], [e, 0]], { colour: "gold", fade: 0.3 }); a.line(pace, { colour: "ink", width: 3 }); a.point(e, y, { colour: "gold" });
    },
    legend: () => [["line", "red", "crack front of the length [[$frontlength]]"], ["area", "red", "strip d[[$grownarea]] that the front sweeps in the time d[[$t]]"], ["line", "ink", "time per grown area, in proportion to 1/([[$Cstar]])^{[[$growthexponent]]}, for the computed [[$Cstar]]"], ["area", "gold", "integral of [[:e2]] up to the selected area: the time since the start"]],
    values: ({ n, e }) => { const d = plate[n], t = clock(n); return [[num(at(grown, t, e) / t[100]), "time to the selected area over the time [[$computedtime]] to [[$grownarea]] = 0.5 [[$platewidth]]"], [num((at(grown, d.c_star, e) / d.c_star[0]) ** Q, 1), "speed there over the speed at the start"]]; },
    caption: () => "Left or above: sketch, not to scale. Right or below: calculation with [[:e2]] and the values of [[$Cstar]] from crack_life.py for the plate above with one crack in the middle, [[$growthexponent]] = 0.85. Its two tips have the same [[$Cstar]], so that they count as one front of the length 2 for the thickness 1. In this plate the slow growth at the start takes most of the time. The graph needs [[$Cstar]] at every grown area."
  });

  // ---------- 3.1 one step ----------
  const radii = [[0.3, 0.52, 7, 1], [0.68, 1, 10, 0.5], [1, 0, 9, 0.25]];
  Book.figure("swept-area", {
    alt: "Plane with three cracks. The fronts have swept the grown area", height: w => Math.min(w - 40, 640) / 2 + 46,
    controls: { e: { label: "Growth of each front in mm", min: 0, max: 10, step: 0.5, value: 5 } },
    draw({ e }, g) {
      const m = Math.min(g.width - 40, 640) / 100, x0 = (g.width - 100 * m) / 2, y0 = 30;
      g.raw(`<defs><clipPath id="swept-clip"><rect x="${x0}" y="${y0}" width="${100 * m}" height="${50 * m}"/></clipPath></defs>`); box(g, x0, y0, 100 * m, 50 * m);
      let s = ""; for (const [x, y, r] of radii) { const c = `cx="${x0 + x * 100 * m}" cy="${y0 + y * 50 * m}"`; s += `<circle ${c} r="${(r + e) * m}" fill="var(--red)" fill-opacity=".25" stroke="var(--red)" stroke-width="3"/><circle ${c} r="${r * m}" fill="var(--bg)" stroke="var(--ink)" stroke-width="1.5" stroke-dasharray="5 3"/>`; }
      g.raw(`<g clip-path="url(#swept-clip)">${s}</g>`); frame(g, x0, y0, 100 * m, 50 * m);
      const [cx, cy, r] = [x0 + 30 * m, y0 + 26 * m, 7 * m]; if (e > 1) { const c = Math.SQRT1_2; g.arrow(cx + c * r, cy - c * r, cx + c * (r + e * m), cy - c * (r + e * m), { width: 2, head: 6 }); g.text(cx + c * (r + e * m) + 8, cy - c * (r + e * m) - 4, "[[$speed]]"); }
      g.text(x0, y0 - 10, "plane of the cracks, 100 mm × 50 mm"); g.text(cx, cy + 5, "crack", { at: "middle", halo: false });
    },
    legend: () => [["line", "red", "crack fronts now. Their total length is at most [[$frontlength]]"], ["dash", "ink", "crack fronts at the start, [[$t]] = 0"], ["area", "red", "grown area [[$grownarea]]: swept by the fronts since the start"], ["arrow", "ink", "speed [[$speed]] of the front, normal to it"]],
    values: ({ e }) => [[num(radii.reduce((s, [, , r, f]) => s + f * Math.PI * ((r + e) ** 2 - r * r), 0), 0), "mm², grown area [[$grownarea]]"], [num(radii.reduce((s, [, , r, f]) => s + f * 2 * Math.PI * (r + e), 0), 0), "mm, length of all fronts now"]],
    caption: () => "Schematic in the plane of the cracks, with a circular crack inside, a semicircular crack at a side and a quarter circle at a corner. Radii at the start 7, 10 and 9 mm. The area of the cracks at the start does not count in [[$grownarea]]."
  });

  const phi = (x, q) => (1 + q) * x ** q - q * x ** (1 + q);
  Book.figure("young-inequality", {
    alt: "The left side of the inequality against C*/p. It reaches 1 only where C* equals p", height: 380,
    choices: { view: { label: "View", options: [["one", "Left side *φ*"], ["two", "Both sides, separated"]], value: "one" } },
    controls: { q: { label: "Exponent of the growth law [[$growthexponent]]", min: 0.1, max: 1.5, step: 0.05, value: 0.85 }, x: { label: "Selected value *x* = [[$Cstar]]/*p*", min: 0, max: 2.5, step: 0.05, value: 1.8 } },
    draw({ view, q, x }, g) {
      const one = view === "one", a = g.axes({ x: { from: 0, to: 2.5, ticks: Book.ticks(0, 0.5, 1, 1.5, 2, 2.5), label: "ratio *x* = [[$Cstar]]/*p*" }, y: one ? { from: -1, to: 1.2, ticks: Book.ticks(-1, -0.5, 0, 0.5, 1), label: "*φ*(*x*) = (1 + [[$growthexponent]]) *x*^{[[$growthexponent]]} − [[$growthexponent]] *x*^{1+[[$growthexponent]]}" } : { from: 0, to: 5, ticks: Book.ticks(0, 1, 2, 3, 4, 5), label: "value of each side" } });
      if (one) { a.across(0, { colour: "soft", width: 1 }); a.across(1, { colour: "ink" }); a.curve(v => phi(v, q), { colour: "blue", width: 3 }); a.point(x, phi(x, q), { colour: "gold" }); a.point(1, 1, { colour: "red" }); }
      else { a.curve(v => (1 + q) * v ** q, { colour: "blue", width: 3 }); a.curve(v => 1 + q * v ** (1 + q), { colour: "ink", width: 2.5, dash: true }); a.point(x, (1 + q) * x ** q, { colour: "gold" }); a.point(x, 1 + q * x ** (1 + q), { colour: "gold", open: true }); a.point(1, 1 + q, { colour: "red" }); }
    },
    legend: ({ view }) => view === "one" ? [["line", "blue", "*φ*(*x*), left side of the inequality"], ["dash", "ink", "upper limit 1"], ["dot", "red", "equality at *x* = 1, where [[$Cstar]] = *p*"], ["dot", "gold", "selected *x*"]] : [["line", "blue", "(1 + [[$growthexponent]]) *x*^{[[$growthexponent]]}"], ["dash", "ink", "1 + [[$growthexponent]] *x*^{1+[[$growthexponent]]}, never below the blue line"], ["dot", "red", "equality at *x* = 1, where [[$Cstar]] = *p*"], ["dot", "gold", "selected *x*, left side"], ["open", "gold", "selected *x*, right side"]],
    values: ({ q, x }) => [[num(phi(x, q)), "*φ* at the selected *x*"], [num(1 - phi(x, q)), "distance 1 − *φ* to the limit, never negative"]],
    caption: () => "Calculation with the formula. *x* is the ratio of the crack tip parameter [[$Cstar]] at a point of a front to the free number *p*."
  });

  const rising = q => { const c = x => (1 + 9 * x) / 5.5, x = grid(0, 1, 100), t = [0]; for (let i = 1; i <= 100; i++) t.push(t[i - 1] + (c(x[i]) ** -q + c(x[i - 1]) ** -q) / 200); return x.map((v, i) => [t[i], v]); };
  const broken = { none: 1, front: 2, speed: 2, power: 0 };
  Book.figure("one-step-window", {
    alt: "Grown area against time with the region that Theorem 1 excludes, and three ways of growth", height: 430,
    choices: { fault: { label: "Conditions", options: [["none", "All conditions hold"], ["front", "Fronts of length 2[[$frontlength]]"], ["speed", "Speed 2[[$growthfactor]]([[$Cstar]])^{[[$growthexponent]]}"], ["power", "[[$creeppower]] rises by half of [[$Cstar]][[$grownarea]]"]], value: "none" } },
    controls: { q: { label: "Exponent of the growth law [[$growthexponent]]", min: 0.3, max: 1, step: 0.05, value: 0.85 }, D: { label: "Constant of the growth law [[$growthfactor]]/[[$growthfactor]]_{0}", min: 0.5, max: 2, step: 0.1, value: 1 }, S: { label: "Limit of the front length [[$frontlength]]/[[$frontlength]]_{0}", min: 0.5, max: 2, step: 0.1, value: 1 }, W: { label: "Rise of the creep power [[$powerrise]]/[[$powerrise]]_{0}", min: 0.3, max: 2, step: 0.1, value: 1 } },
    draw({ q, D, S, W, fault }, g) {
      const a = g.axes({ x: { from: 0, to: 3, ticks: Book.ticks(0, 1, 2, 3), label: "time [[$growthtime]]/[[$growthtime]]_{0}" }, y: { from: 0, to: 1.5, ticks: Book.ticks(0, 0.5, 1, 1.5), label: "grown area [[$grownarea]]/[[$grownarea]]_{0}" } }), least = 1 / (D * S * W ** q), f = broken[fault] || 2 ** q;
      const most = t => (t / least) ** (1 / (1 + q)), p = grid(0, 3, 200).map(t => [t, most(t)]).filter(r => r[1] <= 1.5), edge = least * 1.5 ** (1 + q) < 3;
      a.area([[0, 0], ...p, ...(edge ? [[least * 1.5 ** (1 + q), 1.5]] : []), ...(edge ? [] : [[3, 1.5]]), [0, 1.5]], { colour: "blue" }); a.line(edge ? [...p, [least * 1.5 ** (1 + q), 1.5]] : p, { colour: "blue", width: 3 });
      a.line(rising(q).map(r => [r[0] * least, r[1]]), { colour: "gold", dash: true }); a.line([[0, 0], [least / f, 1]], { colour: fault === "none" ? "ink" : "red", width: 3 }); a.point(least / f, 1, { colour: fault === "none" ? "ink" : "red" });
    },
    legend: ({ fault }) => [["line", "blue", "greatest area [[$grownarea]] in the time [[$growthtime]] by Theorem 1"], ["area", "blue", "region excluded by Theorem 1"], fault === "none" ? ["line", "ink", "growth at one constant [[$Cstar]]: reaches the limit exactly"] : ["line", "red", "growth at one constant [[$Cstar]] that breaks the selected condition"], ["dash", "gold", "growth with [[$Cstar]] rising tenfold, same [[$grownarea]]_{0} and [[$powerrise]], conditions fulfilled"]],
    values: ({ q, D, S, W, fault }) => { const t = 1 / (D * S * W ** q); return [[num(t), "least time [[$growthtime]]/[[$growthtime]]_{0} for the area [[$grownarea]]_{0}, Theorem 1"], [num(t / (broken[fault] || 2 ** q)), "time of the growth at constant [[$Cstar]]"], [num(t * rising(q)[100][0]), "time of the growth with rising [[$Cstar]]"]]; },
    caption: () => "Calculation with Theorem 1 in relative quantities. [[$growthtime]]_{0} = [[$grownarea]]_{0}^{1+[[$growthexponent]]}/([[$growthfactor]]_{0} [[$frontlength]]_{0} [[$powerrise]]_{0}^{[[$growthexponent]]}) is the least time for the area [[$grownarea]]_{0} in the reference case with [[$growthfactor]]_{0}, [[$frontlength]]_{0} and [[$powerrise]]_{0}. The buttons break condition 4, 2 or 3. The growth then reaches the area [[$grownarea]]_{0} before the least time, and its end point lies in the excluded region."
  });

  // ---------- 3.2 many steps ----------
  const chain = (n, k, e) => { const d = plate[n], f = d.omega[0], p = grid(0, 0.5, k).map((x, i) => [x, at(grown, d.omega, x) / f * (i ? 1 + e / 100 : 1 - e / 100)]), h = hull(p); return { p, h, share: sum(h, Q) * f ** -Q / 2 / clock(n)[100] }; };
  Book.figure("step-calculator", {
    alt: "Creep power with straight steps, and the time per grown area with the steps below it", height: w => w < 640 ? 700 : 390, choices: { n: exponents },
    controls: { k: { label: "Number of steps [[$steps]]", min: 1, max: 10, step: 1, value: 3 }, e: { label: "Safety margin *e* of the estimates of the creep power, in %", min: 0, max: 30, step: 1, value: 0 } },
    draw({ n, k, e }, g) {
      const w = g.width, narrow = w < 640, d = plate[n], { p, h } = chain(n, k, e), high = n === "3" ? 8 : 1500, x = { from: 0, to: 0.5, ticks: Book.ticks(0, 0.1, 0.2, 0.3, 0.4, 0.5), label: "grown area [[$grownarea]]/[[$platewidth]]" };
      const a = g.axes({ x, y: { from: 0, to: high, ticks: n === "3" ? Book.ticks(0, 2, 4, 6, 8) : Book.ticks(0, 500, 1000, 1500), label: "creep power [[$creeppower]]/[[$creeppower]]_{0}" }, box: narrow ? [54, 34, w - 14, 290] : [54, 40, w / 2 - 20, 330] });
      a.line(grown.map((v, i) => [v, d.omega[i] / d.omega[0]]), { colour: "ink", width: 2 }); a.line(h, { colour: "blue", width: 3 }); for (const r of p) a.point(...r, { open: !h.includes(r), size: 5 });
      const b = g.axes({ x, y: { from: 0, to: 1.05, ticks: Book.ticks(0, 0.5, 1), label: "time per area ([[$Cstar]]_{0}/[[$Cstar]])^{[[$growthexponent]]}" }, box: narrow ? [54, 390, w - 14, 640] : [w / 2 + 48, 40, w - 14, 330] }), c0 = d.c_star[0] / d.omega[0];
      const stairs = h.slice(1).flatMap((r, i) => { const v = Math.min(1.05, ((r[1] - h[i][1]) / (r[0] - h[i][0]) / c0) ** -Q); return [[h[i][0], v], [r[0], v]]; });
      b.area([[0, 0], ...stairs, [0.5, 0]], { colour: "blue" }); b.line(stairs, { colour: "blue", width: 3 }); b.line(grown.map((v, i) => [v, (d.c_star[i] / d.c_star[0]) ** -Q]), { colour: "ink", width: 2 });
    },
    legend: () => [["line", "ink", "computed: creep power [[$creeppower]], and time per grown area from [[$Cstar]]"], ["line", "blue", "steps with the slopes [[$slope]]_{i}, and time per grown area 1/[[$slope]]_{i}^{[[$growthexponent]]}"], ["dot", "blue", "estimates [[$estimate]]_{i} of the creep power at the grown areas [[$grownarea]]_{i}"], ["open", "blue", "estimate left out, because a slope would fall"], ["area", "blue", "area in proportion to the least time"]],
    values: ({ n, k, e }) => { const r = chain(n, k, e); return [[floor(r.share), "least time by Theorem 2 over the computed time [[$computedtime]]"], [String(r.h.length - 1), "steps used"]]; },
    caption: () => "Calculation (crack_life.py) for the plate of the chapter page, [[$growthexponent]] = 0.85, [[$frontlength]] = 2 tips, growth from 0.1 to 0.6 of the width [[$platewidth]]. [[$estimate]]_{i} = (1 + *e*) [[$creeppower]] for *i* ≥ 1 and [[$estimate]]_{0} = (1 − *e*) [[$creeppower]]_{0}. The index 0 denotes values at the start. The areas below the two lines on the second graph are in proportion to the times."
  });

  Book.figure("falling-slopes", {
    alt: "Creep power with an upper estimate whose slopes fall. The sum is then longer than the true time", height: 360,
    controls: { e: { label: "Error *e* of the upper estimate at the middle", min: 0, max: 0.45, step: 0.01, value: 0.25 } },
    draw({ e }, g) {
      const a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.5, 1), label: "grown area [[$grownarea]]/[[$grownarea]]_{2}" }, y: { from: 0, to: 1.1, ticks: Book.ticks(0, 0.5, 1), label: "creep power ([[$creeppower]] − [[$creeppower]](0))/(*c* [[$grownarea]]_{2})" } });
      a.line([[0, 0], [1, 1]], { colour: "ink", width: 2 }); a.line([[0, 0], [0.5, 0.5 + e], [1, 1]], { colour: "red", width: 3 }); a.point(0, 0, { colour: "red" }); a.point(0.5, 0.5 + e, { colour: "red" }); a.point(1, 1, { colour: "red" });
      a.label(0.25, 0.25 + e / 2, "[[$slope]]_{0}", { dx: -12, dy: -8, at: "end", colour: "red" }); a.label(0.75, 0.75 + e / 2, "[[$slope]]_{1}", { dx: -4, dy: -12, at: "end", colour: "red" });
    },
    legend: () => [["line", "ink", "true creep power [[$creeppower]] of a front with the constant [[$Cstar]] = *c*"], ["line", "red", "upper estimates [[$estimate]]_{i}, joined by steps with the slopes [[$slope]]_{0} and [[$slope]]_{1}"]],
    values: ({ e }) => [[num(((1 + 2 * e) ** -Q + (1 - 2 * e) ** -Q) / 2), "sum of the steps over the true time. Above 1 it is no bound"], ["1.00", "the same without the middle estimate"]],
    caption: () => "Calculation with the formula in the text for one front of the length [[$frontlength]] with [[$growthexponent]] = 0.85. All estimates are correct upper values, but the slopes fall for *e* > 0. Theorem 2 excludes this case. Without the middle estimate the slopes do not fall, and the sum is the true time."
  });

  // ---------- 3.3 creep power ----------
  Book.figure("two-bars", {
    alt: "Creep power of two parallel bars against the share of the load in the first bar", height: 380,
    controls: { n: { label: "Stress exponent [[$n]]", min: 1, max: 10, step: 1, value: 3 }, f: { label: "Section of bar 1 relative to both bars, [[$section]]_{1}/[[$section]]", min: 0.3, max: 0.7, step: 0.05, value: 0.5 } },
    draw({ n, f }, g) {
      const top = Math.ceil(Math.log10(0.3 ** -n) + 0.2), a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.25, 0.5, 0.75, 1), label: "share of the load in bar 1, *β* = [[$load]]_{1}/[[$load]]" }, y: { from: 0.5, to: 10 ** top, log: true, ticks: Book.decades(0, top), label: "creep power of the stress field/[[$creeppower]]_{intact}" } });
      a.curve(b => f * (b / f) ** (n + 1) + (1 - f) * ((1 - b) / (1 - f)) ** (n + 1), { colour: "blue", width: 3 }); a.point(f, 1, { colour: "ink" }); a.point(1, f ** -n, { colour: "red" }); a.label(1, f ** -n, "bar 2 cut", { dx: -12, dy: 5, at: "end", colour: "red" });
    },
    legend: () => [["line", "blue", "creep power of a stress field that carries the load with the share *β* in bar 1"], ["dot", "ink", "least value: creep power [[$creeppower]]_{intact} of the intact pair, equal stress in both bars"], ["dot", "red", "only possible field if a crack cuts bar 2: *β* = 1"]],
    values: ({ n, f }) => [[f ** -n < 1000 ? num(f ** -n, 1) : num(f ** -n, 0), "creep power with bar 2 cut, relative to the intact pair: ([[$section]]/[[$section]]_{1})^{[[$n]]}"]],
    caption: () => "Calculation with the formulas in the text for two parallel bars of equal length whose ends move together. [[$load]]_{1} is the load in bar 1, [[$load]] the whole load. [[$creeppower]]_{intact} is the creep power of the two intact bars with the stress [[$load]]/[[$section]] in both. A crack removes stress fields, and the least value over the remaining fields cannot be lower."
  });

  Book.figure("ligament-field", {
    alt: "Bar with cracks in one cross-section. Only the strips that meet no crack carry stress", height: 400,
    controls: { c: { label: "Cracked share of the section, ([[$section]] − [[$uncracked]])/[[$section]]", min: 0.1, max: 0.8, step: 0.05, value: 0.4 }, n: { label: "Stress exponent [[$n]]", min: 1, max: 12, step: 1, value: 5 } },
    draw({ c }, g) {
      const w = Math.min(g.width - 110, 420), x0 = (g.width - w) / 2 - 20, y0 = 62, h = 260, cracks = [[0, 0.35 * c], [0.35 * c + 0.3 * (1 - c), 0.35 * c + 0.3 * (1 - c) + 0.45 * c], [1 - 0.2 * c, 1]], free = [[cracks[0][1], cracks[1][0]], [cracks[1][1], cracks[2][0]]];
      box(g, x0, y0, w, h, "bg");
      for (const [a, b] of free) { g.raw(`<rect x="${x0 + a * w}" y="${y0}" width="${(b - a) * w}" height="${h}" fill="var(--blue)" fill-opacity=".2"/>`); const k = Math.max(1, Math.round((b - a) * w / 34)); for (let i = 0; i < k; i++) { const x = x0 + (a + (b - a) * (i + 0.5) / k) * w; g.arrow(x, y0 - 4, x, y0 - 26, { colour: "blue", width: 1.5, head: 6 }); g.arrow(x, y0 + h + 4, x, y0 + h + 26, { colour: "blue", width: 1.5, head: 6 }); } g.raw(`<path d="M${x0 + a * w} ${y0}v${h}M${x0 + b * w} ${y0}v${h}" stroke="var(--blue)" stroke-width="1" stroke-dasharray="4 4"/>`); }
      for (const [a, b] of cracks) line(g, x0 + a * w, y0 + h / 2, x0 + b * w, y0 + h / 2, "red", 5); frame(g, x0, y0, w, h);
      const x = x0 + w + 18; line(g, x, y0, x, y0 + h, "soft"); line(g, x - 7, y0, x + 7, y0, "soft"); line(g, x - 7, y0 + h, x + 7, y0 + h, "soft"); g.text(x + 10, y0 + h / 2 + 5, "[[$barlength]]"); g.text(x0 + w / 2, 22, "load [[$load]]", { at: "middle" }); g.text(x0 + w / 2, y0 + h + 46, "load [[$load]]", { at: "middle" });
      const m = (free[0][0] + free[0][1]) / 2; if ((free[0][1] - free[0][0]) * w > 42) g.text(x0 + m * w, y0 + 40, "[[$load]]/[[$uncracked]]", { at: "middle" }); if (c > 0.35) g.text(x0 + (cracks[1][0] + cracks[1][1]) / 2 * w, y0 + 40, "0", { at: "middle" });
    },
    legend: () => [["line", "red", "cracks, all in one cross-section"], ["area", "blue", "strips that meet no crack, with the stress [[$load]]/[[$uncracked]]. Their total section is [[$uncracked]]"], ["arrow", "blue", "load [[$load]]"]],
    values: ({ c, n }) => { const v = (1 - c) ** -n; return [[num(1 / (1 - c)), "stress in the strips relative to [[$load]]/[[$section]]"], [v < 1000 ? num(v, 1) : v.toExponential(1).replace(/e\+(\d+)/, (_, e) => " × 10^{" + e + "}"), "upper bound of [[$creeppower]] relative to the bar without cracks: ([[$section]]/[[$uncracked]])^{[[$n]]}"]]; },
    caption: () => "Schematic section along the bar. The stress is zero in the white strips. This field is in equilibrium with the load, but it is not the real one. It gives an upper bound of the creep power [[$creeppower]]. [[$barlength]] is the length of the bar."
  });

  Book.figure("plate-bounds", {
    alt: "Creep power of a plate with a crack: computed, and two upper bounds", height: 400, choices: { n: exponents },
    draw({ n }, g) {
      const d = plate[n], u = d.whole, t = n === "3" ? [[1, "1"], [2, "2"], [5, "5"], [10, "10"], [20, "20"]] : Book.decades(0, 4), a = g.axes({ x: { from: 0.1, to: 0.6, ticks: Book.ticks(0.1, 0.2, 0.3, 0.4, 0.5, 0.6), label: "crack length [[$cracklength]]/[[$platewidth]]" }, y: { from: n === "3" ? 0.8 : 0.5, to: n === "3" ? 20 : 1e4, log: true, ticks: t, label: "creep power [[$creeppower]]/[[$creeppower]]_{intact}" } });
      a.across(1, { colour: "ink" }); for (const [k, c, dash] of [["ligament", "red"], ["local", "gold"], ["omega", "blue"]]) a.line(plate.a.map((x, i) => [x, d[k][i] / u]), { colour: c, width: 3, dash });
    },
    legend: () => [["line", "red", "upper bound of Theorem 3: stress [[$load]]/[[$uncracked]] along the whole length"], ["line", "gold", "upper bound from a stress field that differs from the uniform one only near the crack"], ["line", "blue", "creep power [[$creeppower]], computed with finite elements"], ["dash", "ink", "plate without a crack, lower estimate [[$estimate]]_{0} for the start"]],
    values: ({ n }) => { const r = tests.symmetric.find(r => r[0] === "one in the middle" && r[1] === +n && r[2] === 1); return [[num(r[6]), "least time over computed time with the bound of Theorem 3"], [num(r[5]), "the same with the field near the crack"], [num(r[4]), "the same with the computed [[$creeppower]]"]]; },
    caption: () => "Calculation (crack_life.py): plate in plane stress with length equal to width [[$platewidth]] and a crack in the middle, [[$growthexponent]] = 0.85, growth from 0.1 to 0.6 of the width. [[$creeppower]]_{intact} is the creep power without a crack. The values are those of results/two-equal-tips.json. The field near the crack is integrated over a grid and is not in Lean."
  });

  const bar = ({ n, c, e, k }) => { const end = Math.min(e, 0.95 - c), u = x => (1 - c - x) ** -n, p = grid(0, end, k).map((x, i) => [x, i ? u(x) : 1]), h = hull(p); return { end, u, p, h, time: sum(h, Q) }; };
  Book.figure("bar-guarantee", {
    alt: "Upper bound of the creep power of a bar against the grown area, with the steps of Theorem 4", height: 390,
    controls: { n: { label: "Stress exponent [[$n]]", min: 2, max: 12, step: 1, value: 3 }, c: { label: "Cracked share at the start, [[$initialarea]]/[[$section]]", min: 0, max: 0.3, step: 0.05, value: 0.1 }, e: { label: "Grown area at the end, [[$grownarea]]_{k}/[[$section]]", min: 0.05, max: 0.6, step: 0.05, value: 0.4 }, k: { label: "Number of steps [[$steps]]", min: 1, max: 20, step: 1, value: 2 } },
    draw(v, g) {
      const { end, u, p, h } = bar(v), top = u(end), nice = x => x <= 0.101 ? 0.02 : x <= 0.301 ? 0.05 : 0.1, a = g.axes({ x: { from: 0, to: end, ticks: Book.range(0, end, nice(end)).map(x => [x, String(+x.toFixed(2))]), label: "grown area [[$grownarea]]/[[$section]]" }, y: { from: 0, to: 1, ticks: Book.ticks(0, 0.5, 1), label: "creep power relative to [[$estimate]]_{k}" } });
      a.curve(x => u(x) / top, { colour: "red", width: 2 }); a.line(h.map(r => [r[0], r[1] / top]), { colour: "blue", width: 3 }); for (const r of p) a.point(r[0], r[1] / top, { open: !h.includes(r), size: 5 });
    },
    legend: () => [["line", "red", "upper bound of [[$creeppower]] for the uncracked area [[$section]] − [[$initialarea]] − [[$grownarea]], Theorem 3"], ["line", "blue", "steps of Theorem 4"], ["dot", "blue", "values [[$estimate]]_{i}. [[$estimate]]_{0} is that of the bar without cracks"], ["open", "blue", "value left out, because a slope would fall"]],
    values: v => { const r = bar(v), top = r.u(r.end); return [[top < 1000 ? num(top, 1) : top.toExponential(1).replace(/e\+(\d+)/, (_, e) => " × 10^{" + e + "}"), "ratio [[$estimate]]_{k}/[[$estimate]]_{0}"], [r.time > 0.001 ? floor(r.time, 4) : r.time.toExponential(1).replace(/e-(\d+)/, (_, e) => " × 10^{−" + e + "}"), "least time [[$growthtime]] in units of [[$section]]^{1+[[$growthexponent]]}/([[$growthfactor]] [[$frontlength]] [[$estimate]]_{0}^{[[$growthexponent]]})"]]; },
    caption: () => "Calculation with Theorems 3 and 4 for [[$growthexponent]] = 0.85. The bar has the section [[$section]] and nothing hinders its lateral contraction. The values [[$n]] = 3, [[$initialarea]]/[[$section]] = 0.1, [[$grownarea]]_{k}/[[$section]] = 0.4 and [[$steps]] = 2 are those of the example below."
  });

  // ---------- 3.4 early creep ----------
  const made = (q, r, x) => { const m = 1 / (1 - q); return x <= 0 ? 0 : r * Math.expm1(m * Math.log1p(x / r)) ** (1 / m); };                     // Y(eta) with T_s = 1 and tau = r
  const least = (q, r) => { const m = 1 / (1 - q); return r >= 1 ? r * Math.expm1(Math.log1p(r ** -m) / m) : Math.exp(Math.log1p(r ** m) / m) - r; };
  Book.figure("early-growth", {
    alt: "Grown area against time with and without early creep", height: 410,
    choices: { h: { label: "Primary creep", options: [["1", "No primary creep, [[$primary]] = 1"], ["2", "Primary creep, [[$primary]] = 2"]], value: "1" } },
    controls: { r: { label: "Redistribution time [[$tred]]/[[$leasttime]]", min: 0.05, max: 2, step: 0.05, value: 0.3 }, q: { label: "Exponent of the growth law [[$growthexponent]]", min: 0.3, max: 0.9, step: 0.05, value: 0.7 } },
    draw({ h, r, q }, g) {
      const a = g.axes({ x: { from: 0, to: 1.1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "time [[$t]]/[[$leasttime]]" }, y: { from: 0, to: 1.15, ticks: Book.ticks(0, 0.5, 1), label: "grown area [[$grownarea]]/[[$grownarea]]_{k}" } }), k = +h, grow = t => k ** (q - 1) * made(q, r, k * t), low = least(q, r) / k, end = (() => { let [x, y] = [0, 1.2]; for (let i = 0; i < 60; i++) { const m = (x + y) / 2; grow(m) < 1 ? x = m : y = m; } return x; })();
      a.across(1, { colour: "soft", width: 1 }); a.line([[0, 0], [1, 1]], { colour: "ink", width: 2.5 }); if (r < 1) a.line([[0, r], [1 - r, 1]], { colour: "soft", dash: true, width: 2 });
      a.line(grid(0, 1, 240).map(s => [end * s ** 4, grow(end * s ** 4)]), { colour: "red", width: 3 }); a.point(end, 1, { colour: "red" }); a.point(1, 1, { colour: "ink" }); a.point(low, 1, { colour: "blue", open: true, size: 8 });
    },
    legend: ({ h }) => [["line", "ink", "steady creep: the area [[$grownarea]]_{k} is reached at [[$leasttime]]"], ["line", "red", "early creep: speed [[$growthfactor]] ([[$primary]] [[$earlyfactor]] [[$Cstar]])^{[[$growthexponent]]} at a constant [[$Cstar]]"], ["open", "blue", h === "1" ? "least time [[$growthtime]] by the first bound of Theorem 6" : "least time [[$growthtime]] from [[$primarytime]]([[$growthtime]]) = 2[[$growthtime]] and the first bound of Theorem 6"], ["dash", "soft", "line of steady creep, shifted by one redistribution time [[$tred]]"]],
    values: ({ h, r, q }) => [[least(q, r) / h < 0.01 ? (least(q, r) / h).toExponential(0).replace(/e-(\d+)/, (_, e) => " × 10^{−" + e + "}") : floor(least(q, r) / h), "least time [[$growthtime]]/[[$leasttime]] by the first bound"], [r < 1 ? floor((1 - r) / h) : "none", "least time [[$growthtime]]/[[$leasttime]] by the second bound"]],
    caption: () => "Calculation with the formula of R5 for one front at a constant [[$Cstar]] and *ξ* = [[$primarytime]]/[[$tred]]. Without primary creep the first bound is reached exactly. With [[$primary]] = 2 at all times the bounds hold for [[$primarytime]]([[$growthtime]]) = 2[[$growthtime]], and the dashed line is no longer a limit."
  });

  const jump = 0.3, block = 0.15, factors = {                                                            // factor g(t) and its integral, in units of the least time
    r5: [t => (1 / -Math.expm1(-Math.log1p(t / jump) / 0.3)) ** 0.7, t => made(0.7, jump, t)],
    twice: [t => t <= jump ? 2 : 1, t => t + Math.min(t, jump)],
    load: [t => Math.floor(t / block + 1e-9) % 2 ? 2.2 : 0.5, t => { const k = Math.floor(t / block + 1e-9), rest = t - k * block; return block * (Math.ceil(k / 2) * 0.5 + Math.floor(k / 2) * 2.2) + rest * (k % 2 ? 2.2 : 0.5); }]
  };
  const reading = clock => { let [x, y] = [0, 2]; for (let i = 0; i < 50; i++) { const m = (x + y) / 2; clock(m) < 1 ? x = m : y = m; } return y; };                                    // time at which the clock shows the least time
  Book.figure("growth-clock", {
    alt: "Factor on the speed of growth against time with the area below it, and this area as the reading of a clock against time", height: w => w < 640 ? 700 : 390,
    choices: { f: { label: "Factor", options: [["r5", "Early creep"], ["twice", "Doubled up to [[$tred]]"], ["load", "Two values in turn"]], value: "r5" } },
    controls: { t: { label: "Time [[$t]]/[[$leasttime]]", min: 0.05, max: 1.2, step: 0.01, value: 0.5 } },
    draw({ f, t }, g) {
      const w = g.width, narrow = w < 640, [factor, clock] = factors[f], x = { from: 0, to: 1.2, ticks: Book.ticks(0, 0.5, 1), label: "time [[$t]]/[[$leasttime]]" }, end = reading(clock), fine = grid(0, 1.2, 480), high = 4;
      const a = g.axes({ x, y: { from: 0, to: high, ticks: Book.ticks(0, 1, 2, 3, 4), label: "factor on the speed [[$speedfactor]]([[$t]])" }, box: narrow ? [54, 34, w - 14, 290] : [54, 40, w / 2 - 20, 330] }), p = fine.map(s => [s, Math.min(high, factor(Math.max(s, 1e-6)))]);
      a.area([[0, 0], ...p.filter(r => r[0] <= t), [t, p.find(r => r[0] >= t)[1]], [t, 0]], { colour: "gold", fade: 0.3 }); a.across(1, { colour: "ink" }); a.line(p.filter(r => r[1] < high), { colour: "blue", width: 3 }); a.up(t, { colour: "gold", dash: false });
      const b = g.axes({ x, y: { from: 0, to: 1.7, ticks: Book.ticks(0, 0.5, 1, 1.5), label: "reading θ([[$t]])/[[$leasttime]]" }, box: narrow ? [54, 390, w - 14, 640] : [w / 2 + 48, 40, w - 14, 330] });
      b.area([[0, 0], [0, 1.7], [end, 1.7], [end, 0]], { colour: "red", fade: 0.1 }); b.line([[0, 0], [1.2, 1.2]], { colour: "ink", dash: true, width: 1.5 }); b.across(1, { colour: "soft", dash: false, width: 1 }); b.line(fine.map(s => [s, clock(s)]), { colour: "blue", width: 3 });
      b.line([[t, 0], [t, clock(t)]], { colour: "gold", width: 2.5 }); b.point(t, clock(t), { colour: "gold" }); b.point(end, 1, { colour: "red", open: true, size: 7 }); b.label(0.02, 1.7, "growth excluded", { dy: 18 });
    },
    legend: () => [["line", "blue", "factor [[$speedfactor]]([[$t]]), and the reading θ([[$t]]) of the clock that runs faster by this factor"], ["area", "gold", "integral of [[$speedfactor]] up to the time [[$t]]. It is the height of the gold line on the second graph"], ["dash", "ink", "steady creep: [[$speedfactor]] = 1, θ = [[$t]]"], ["open", "red", "the clock shows [[$leasttime]]: least time by [[:e2]]"], ["area", "red", "times at which the cracks cannot have grown by [[$grownarea]]_{k}"]],
    values: ({ f, t }) => { const clock = factors[f][1], end = reading(clock); return [[num(clock(t)), "reading θ([[$t]])/[[$leasttime]]"], [floor(end), "least time [[$growthtime]]/[[$leasttime]] with this factor"], [clock(t) < 1 ? "excluded" : "not excluded", "growth by [[$grownarea]]_{k} up to the time [[$t]]"]]; },
    caption: () => "Calculation with Theorem 5. First choice: the factor of [[:e8]] without primary creep, with [[$growthexponent]] = 0.7 and [[$tred]] = 0.3 [[$leasttime]]. It is not finite at [[$t]] = 0, but its integral is. Second choice: the rule of Exercise 2 with the same [[$tred]]. Third choice: the assumed values 0.5 and 2.2 in turn. Each factor fulfils the condition of Theorem 5 on the factor: it is positive, integrable and the same for all fronts."
  });

  Book.figure("early-bound", {
    alt: "Least time with early creep against the redistribution time", height: 380,
    controls: { q: { label: "Exponent of the growth law [[$growthexponent]]", min: 0.1, max: 0.9, step: 0.05, value: 0.85 } },
    draw({ q }, g) {
      const a = g.axes({ x: { from: 0, to: 2, ticks: Book.ticks(0, 0.5, 1, 1.5, 2), label: "redistribution time [[$tred]]/[[$leasttime]]" }, y: { from: 0, to: 1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "least time [[$growthtime]]/[[$leasttime]]" } });
      for (const k of [0.3, 0.5, 0.7]) a.curve(r => r ? least(k, r) : 1, { colour: "soft", width: 1.5 }); a.line([[0, 1], [1, 0], [2, 0]], { colour: "ink", dash: true }); a.curve(r => r ? least(q, r) : 1, { colour: "blue", width: 3 }); a.point(1, 2 ** (1 - q) - 1, { colour: "blue" });
      for (const k of [0.3, 0.5, 0.7]) a.label(2, least(k, 2), `[[$growthexponent]] = ${k}`, { dx: -2, dy: -6, at: "end", soft: true });
    },
    legend: ({ q }) => [["line", "blue", `first bound of Theorem 6 for [[$growthexponent]] = ${num(q)}`], ["line", "soft", "first bound for [[$growthexponent]] = 0.3, 0.5 and 0.7"], ["dash", "ink", "second bound: 1 − [[$tred]]/[[$leasttime]]"], ["dot", "blue", "value at [[$tred]] = [[$leasttime]]: 2^{1−[[$growthexponent]]} − 1"]],
    values: ({ q }) => [[floor(100 * (2 ** (1 - q) - 1), 1) + " %", "of [[$leasttime]] is left at [[$tred]] = [[$leasttime]]"]],
    caption: () => "Calculation with Theorem 6 without primary creep, [[$primarytime]]([[$growthtime]]) = [[$growthtime]]. [[$leasttime]] is the least time in steady creep by Theorem 2. The number above is rounded down."
  });

  Book.figure("early-factor", {
    alt: "Crack tip parameter in early creep relative to its steady value, against creep strain over elastic strain", height: 390,
    controls: { q: { label: "Exponent of the growth law [[$growthexponent]]", min: 0.3, max: 0.95, step: 0.05, value: 0.85 }, n: { label: "Stress exponent [[$n]]", min: 3, max: 12, step: 1, value: 5 } },
    draw({ q, n }, g) {
      const a = g.axes({ x: { from: 1e-3, to: 10, log: true, ticks: Book.decades(-3, 1), label: "creep strain over elastic strain *ξ*" }, y: { from: 1, to: 1000, log: true, ticks: Book.decades(0, 3), label: "factor [[$earlyfactor]]_{[[$earlyexponent]]} = [[$Ct]]/([[$primary]] [[$Cstar]])" } }), f = m => x => 1 / -Math.expm1(-m * Math.log1p(x));
      a.curve(x => 1 + 1 / x, { colour: "soft", dash: true, width: 1.5 }); a.curve(f(n + 1), { colour: "red" }); a.curve(f(1 / (1 - q)), { colour: "blue", width: 3 });
    },
    legend: ({ q, n }) => [["line", "blue", `[[$earlyexponent]] = 1/(1 − [[$growthexponent]]) = ${num(1 / (1 - q), 1)}, taken by R5`], ["line", "red", `[[$earlyexponent]] = [[$n]] + 1 = ${n + 1}, taken by Webster and Ainsworth`], ["dash", "soft", "[[$earlyexponent]] = 1, limit for small [[$growthexponent]]: 1 + 1/*ξ*"]],
    values: ({ q, n }) => [[n + 1 >= 1 / (1 - q) - 1e-9 ? "covered" : "not covered", "case [[$earlyexponent]] = [[$n]] + 1 in Theorem 6, which needs [[$growthexponent]] ≤ [[$n]]/([[$n]] + 1) = " + num(n / (n + 1))]],
    caption: () => "Calculation with the formula of Theorem 6. *ξ* is the ratio of creep strain to elastic strain at the reference stress. A larger exponent [[$earlyexponent]] gives a lower factor."
  });

  Book.figure("redistribution-loss", {
    alt: "Crack tip parameter in early creep and the factor on the speed against time. The area between the factor and 1 is the lost time. It is smaller than a rectangle with the width of one redistribution time", height: 420,
    controls: { T: { label: "End of the growth [[$growthtime]]/[[$tred]]", min: 0.5, max: 4, step: 0.1, value: 2 }, q: { label: "Exponent of the growth law [[$growthexponent]]", min: 0.3, max: 0.9, step: 0.05, value: 0.7 } },
    draw({ T, q }, g) {
      const high = 4, a = g.axes({ x: { from: 0, to: 4, ticks: Book.ticks(0, 1, 2, 3, 4), label: "time [[$t]]/[[$tred]]" }, y: { from: 0, to: high, ticks: Book.ticks(0, 1, 2, 3, 4), label: "relative to steady creep" } }), m = 1 / (1 - q), tip = t => 1 / -Math.expm1(-m * Math.log1p(t)), fine = grid(1e-4, 4, 800), speed = fine.map(t => [t, Math.min(high, tip(t) ** q)]);
      a.area([[0, 0], [0, 1], [T, 1], [T, 0]], { colour: "blue", fade: 0.12 }); a.area([[0, 1], [0, high], ...speed.filter(r => r[0] <= T), [T, tip(T) ** q], [T, 1]], { colour: "red", fade: 0.28 });
      a.line([[0, 1], [0, 2], [1, 2], [1, 1]], { colour: "gold", width: 2.5 }); a.across(1, { colour: "ink" }); a.line(fine.map(t => [t, tip(t)]), { colour: "soft", width: 2 }); a.line(speed.filter(r => r[1] < high), { colour: "red", width: 3 }); a.up(T, { colour: "ink", dash: false });
      a.label(T, 0, "[[$growthtime]]", T > 3.7 ? { dx: -8, dy: -10, at: "end" } : { dx: 8, dy: -10 });
    },
    legend: () => [["line", "soft", "[[$Ct]]/[[$Cstar]] by [[:e3]] without primary creep"], ["line", "red", "factor on the speed, ([[$Ct]]/[[$Cstar]])^{[[$growthexponent]]}"], ["dash", "ink", "steady creep"], ["area", "blue", "the time [[$growthtime]] itself"], ["area", "red", "steady growth that early creep adds: the lost time"], ["line", "gold", "rectangle with the width [[$tred]] and the height 1"]],
    values: ({ T, q }) => { const s = made(q, 1, T); return [[num(s), "[[$leasttime]]/[[$tred]]: both areas together, by [[:e9]]"], [num(s - T), "lost time ([[$leasttime]] − [[$growthtime]])/[[$tred]]. By [[:e7]] it is at most 1"]]; },
    caption: () => "Calculation with the formula of R5, [[$earlyexponent]] = 1/(1 − [[$growthexponent]]), without primary creep, for one front at a constant [[$Cstar]] with *ξ* = [[$t]]/[[$tred]]. This is the case of equality of Theorem 6. Both lines tend to infinity at [[$t]] = 0. The part of the red area above the edge of the graph is included in the numbers. By [[:e7]] the red area is never larger than the rectangle."
  });

  const withPrimary = (q, r, h) => { const s = h ** (1 - q); return s * least(q, r / s) / h; };             // time of the growth with a constant h, first line of e10, in units of the steady time
  Book.figure("primary-loss", {
    alt: "Time of the growth against the factor of primary creep, with its upper limit, the bound of Theorem 6 and the false bound without primary creep", height: 410,
    controls: { r: { label: "Redistribution time [[$tred]]/[[$leasttime]]", min: 0.05, max: 0.6, step: 0.05, value: 0.1 }, q: { label: "Exponent of the growth law [[$growthexponent]]", min: 0.3, max: 0.9, step: 0.05, value: 0.85 } },
    draw({ r, q }, g) {
      const a = g.axes({ x: { from: 1, to: 4, ticks: Book.ticks(1, 2, 3, 4), label: "factor of primary creep [[$primary]], constant in time" }, y: { from: 0, to: 1.05, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "time [[$growthtime]]/[[$leasttime]]" } }), fine = grid(1, 4, 120);
      a.area([...fine.map(h => [h, Math.min(1 - r, withPrimary(q, r, h))]), [4, 1 - r], [1, 1 - r]], { colour: "red", fade: 0.14 });
      a.across(1 - r, { colour: "red" }); a.curve(h => h ** -q, { colour: "gold", width: 2, dash: "2 4" }); a.curve(h => least(q, r) / h, { colour: "blue", width: 3 }); a.curve(h => withPrimary(q, r, h), { colour: "ink", width: 3 }); a.point(2, withPrimary(q, r, 2), { colour: "ink" }); a.label(4, 1 - r, "[[$leasttime]] − [[$tred]]", { dx: -4, dy: -8, at: "end" });
    },
    legend: () => [["line", "ink", "time of the growth, first line of [[:e10]]"], ["dash", "gold", "dotted: its upper limit [[$leasttime]]/[[$primary]]^{[[$growthexponent]]}, second line of [[:e10]]"], ["line", "blue", "bound of Theorem 6: [[$primary]][[$growthtime]] is at least the first bound of [[:e7]]"], ["dash", "red", "[[$leasttime]] − [[$tred]], the second bound without primary creep"], ["area", "red", "here [[$leasttime]] − [[$tred]] is longer than the time of the growth: it is no bound with primary creep"]],
    values: ({ r, q }) => [[num(withPrimary(q, r, 2)), "time [[$growthtime]]/[[$leasttime]] for [[$primary]] = 2"], [floor(least(q, r) / 2), "bound of Theorem 6 for [[$primary]] = 2"], [num((1 - withPrimary(q, r, 2)) / r, 1), "redistribution times lost for [[$primary]] = 2"]],
    caption: () => "Calculation for one front at a constant [[$Cstar]] that grows by the formula of R5 with [[$earlyexponent]] = 1/(1 − [[$growthexponent]]) and a factor [[$primary]] that is constant in time. The values [[$growthexponent]] = 0.85, [[$tred]] = 0.1 [[$leasttime]] and [[$primary]] = 2 are those of the example below."
  });

  // ---------- 3.5 tests ----------
  const rows = { a: () => tests.many.filter(r => r[2] === 3 && r[3] === 100).map(r => [`${r[0]} (${r[1]})`, r[7], r[8], r[9]]), b: () => tests.many.filter(r => r[2] === 10 && r[3] === 100).map(r => [`${r[0]} (${r[1]})`, r[7], r[8], r[9]]), c: () => tests.symmetric.filter(r => r[2] === 1).map(r => [`${r[0]}, n = ${r[1]}`, r[3], r[4], r[6], r[5]]) };
  Book.figure("bound-tests", {
    alt: "Guaranteed time over computed time for plates with cracks. All values are at most 1", height: 470,
    choices: { set: { label: "Cases", options: [["a", "Moving cracks, [[$n]] = 3"], ["b", "Moving cracks, [[$n]] = 10"], ["c", "Two tips that move alike"]], value: "a" } },
    draw({ set }, g) {
      const list = rows[set](), a = g.axes({ x: { from: 0, to: 1.1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "guaranteed time/computed time" }, y: { from: list.length, to: 0, ticks: [], label: set === "c" ? "cracks" : "cracks (number of tips)" }, box: [18, 42, g.width - 14, 420] });
      a.up(1, { colour: "ink" }); list.forEach(([name, one, steps, limit, near], i) => { g.raw(`<path d="M${a.left} ${a.Y(i + 0.72)}H${a.X(1)}" stroke="var(--line)"/>`); g.text(a.left + 6, a.Y(i + 0.72) - 12, name.replace("n = ", "[[$n]] = ")); a.point(one, i + 0.72, { colour: "gold" }); a.point(steps, i + 0.72); if (limit !== null) a.point(limit, i + 0.72, { colour: "red" }); if (near) a.point(near, i + 0.72, { colour: "red", open: true }); });
    },
    legend: ({ set }) => [["dot", "gold", "one step, Theorem 1 with the computed creep power [[$creeppower]]"], ["dot", "blue", "many steps, Theorem 2 with the computed creep power [[$creeppower]]"], ["dot", "red", "Theorem 4: no computed [[$creeppower]], only load, size, creep law, growth law, cracked area at the start and [[$frontlength]]. Absent for cracks on parallel planes"], ...(set === "c" ? [["open", "red", "Theorem 2 with a stress field that differs from the uniform one only near the cracks"]] : []), ["dash", "ink", "limit 1: a bound may not lie to the right of it"]],
    caption: ({ set }) => set === "c" ? "Calculation (crack_life.py, results/two-equal-tips.json): plates with length equal to width, growth from 0.1 to 0.6 of the width, [[$growthexponent]] = 0.85. The time follows from [[$Cstar]] at eleven crack lengths." : "Calculation (crack_life.py, results/several-cracks.json): plate of width and length 1 in plane stress, 100 elements across the width, [[$growthexponent]] = 0.85. All tips move with the growth law until the cracks take 0.6 of a plane. Values at the end of the growth."
  });

  Book.figure("random-tests", {
    alt: "Share of 1000 random components against the guaranteed time over the computed time", height: 370,
    draw(_, g) {
      const a = g.axes({ x: { from: 0, to: 1.05, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "guaranteed [[$primarytime]]([[$growthtime]])/computed [[$primarytime]]([[$growthtime]])" }, y: { from: 0, to: 1, ticks: Book.ticks(0, 0.25, 0.5, 0.75, 1), label: "share of the components" } }), r = tests.random;
      a.up(1, { colour: "ink" }); a.line(r.share.map((s, i) => [r.three[i], s]), { colour: "gold" }); a.line(r.share.map((s, i) => [r.many[i], s]), { colour: "blue", width: 3 });
    },
    legend: () => [["line", "blue", "many steps in Theorem 6"], ["line", "gold", "three steps in Theorem 6"], ["dash", "ink", "limit 1: a bound may not lie to the right of it"]],
    values: () => { const r = tests.random; return [[num(r.many[100], 4), "greatest value, many steps"], [num(r.many[50]), "middle value, many steps"], [num(r.three[50]), "middle value, three steps"]]; },
    caption: () => "Calculation (early_creep.py, 1000 random components with up to five fronts). The line gives the share of the components with at most the value on the horizontal axis. Without primary creep, [[$primarytime]]([[$growthtime]]) is the time. The cracks grow by the formula of R5, and [[$tred]] is the shortest one that Theorem 6 allows."
  });

  Book.figure("tool-flow", {
    alt: "Steps of the tool: read files, compare them, enclose the creep power, apply Theorems 2 and 6", height: 520,
    draw(_, g) {
      const w = Math.min(g.width - 20, 560), x = (g.width - w) / 2, parts = [["ink", "Input files of CalculiX", "same component and load, one file per", "crack length. [[$growthfactor]], [[$growthexponent]], [[$frontlength]], and [[$tred]] if wanted"], ["gold", "Checks", "files read as CalculiX reads them,", "same body, load and supports in all files"], ["blue", "Creep power from both sides", "below: velocity fields, for the start ([[$estimate]]_{0})", "above: balanced stresses, for later ([[$estimate]]_{i})"], ["ink", "Theorem 2", "least time to each crack length,", "steady creep"], ["ink", "Theorem 6", "least time with early creep,", "if [[$tred]] is given"]];
      parts.forEach(([c, a, b, d], i) => { const y = 8 + i * 102; box(g, x, y, w, 78, c === "ink" ? "bg" : "wash", c, 2); g.text(x + 16, y + 23, a, { bold: true, halo: false }); g.text(x + 16, y + 44, b, { halo: false }); g.text(x + 16, y + 64, d, { halo: false }); if (i) g.arrow(g.width / 2, y - 23, g.width / 2, y - 2, { width: 2 }); });
    },
    legend: () => [["area", "gold", "the program refuses the files if a check fails"], ["area", "blue", "calculation on the mesh of the file, refined where the two sides differ"], ["arrow", "ink", "order of the steps"]],
    caption: () => "Schematic of calculix_life.py. [[$growthfactor]] and [[$growthexponent]] are the constants of the growth law, [[$frontlength]] is the greatest length of all fronts, [[$tred]] the redistribution time, and [[$estimate]]_{0} and [[$estimate]]_{i} are the lower and upper estimates of the creep power."
  });
  if (typeof module !== "undefined") module.exports = { clock, grown, plate, made, least, factors, reading, withPrimary };
}
