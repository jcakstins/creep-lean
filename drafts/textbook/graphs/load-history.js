// Graphs on the growth of a surface crack under a varying load, in a relaxation dwell and through a surface layer
{
  const num = Book.num;
  const line = (g, x1, y1, x2, y2, c = "ink", k = 1.5, dash = "") => g.raw(`<path d="M${x1.toFixed(1)} ${y1.toFixed(1)}L${x2.toFixed(1)} ${y2.toFixed(1)}" stroke="var(--${c})" stroke-width="${k}" fill="none"${dash ? ` stroke-dasharray="${dash}"` : ""}/>`);
  const box = (g, x, y, w, h, fill = "wash", stroke = "ink", k = 1.5) => g.raw(`<rect x="${x.toFixed(1)}" y="${y.toFixed(1)}" width="${w.toFixed(1)}" height="${h.toFixed(1)}" fill="var(--${fill})" stroke="var(--${stroke})" stroke-width="${k}"/>`);
  const grid = (a, b, k) => Book.range(0, k).map(i => a + (b - a) * i / k);
  const logGrid = (a, b, k) => grid(Math.log(a), Math.log(b), k).map(Math.exp);
  const upper = (v, d = 2) => num(Math.ceil(v * 10 ** d - 1e-9) / 10 ** d, d);
  const marks = (top, k = 4) => { const unit = 10 ** Math.floor(Math.log10(top / k)), step = [1, 2, 5, 10].map(m => m * unit).find(s => top / s <= k + 1); return Book.ticks(...Book.range(0, Math.floor(top / step + 1e-9)).map(i => +(i * step).toPrecision(6))); };
  const length = v => +(10 ** v).toPrecision(2), hours = v => `${length(v)} h`;

  // ---------- models ----------
  // Mean creep of Type 316H at 550 °C and the growth law of the page (series/papers/part-6-crack-growth). Units: MPa, h, mm. E is the modulus of a multiaxial stress.
  const STEEL = { n: 8.2, A: 5.28e-26, E: 3 * 160000 / 2.6, primary: 2.96e-14, timePower: 0.42131, stressPower: 4.18 }, D = 3, Q = 0.85;
  /** Driving length over the depth of a shallow crack: a fit within 1 % to finite elements for n from 1 to 12. At n = 1 it is (K/stress)² over the depth. */
  const driving = n => 1.1215 ** 2 * Math.PI * n ** 0.46;
  const area = (x, mu) => Math.abs(mu) < 1e-9 ? -Math.log(x) : (1 - x ** mu) / mu;
  /** Growth load of a dwell with Norton creep that relaxes to x, over (Z s0²/E)^q T^(1-q). */
  const master = (x, n, q) => ((x ** (1 - n) - 1) / (n - 1)) ** (q - 1) * area(x, (n + 1) * q - n + 1);
  const worst = (n, q) => { let [a, b] = [-60, -1e-9]; const f = v => master(Math.exp(v), n, q), r = (Math.sqrt(5) - 1) / 2; for (let i = 0; i < 90; i++) { const c = b - r * (b - a), d = a + r * (b - a); f(c) > f(d) ? b = d : a = c; } return Math.exp((a + b) / 2); };
  const relaxed = ({ A, n, E, Z, s0 }, t) => (1 + (n - 1) * E * A * s0 ** (n - 1) * t / Z) ** (-1 / (n - 1));
  const dwellLoad = (d, t, q = Q) => t ? (d.Z * d.s0 ** 2 / d.E) ** q * t ** (1 - q) * master(relaxed(d, t), d.n, q) : 0;
  /** The bound for every creep law. */
  const bound = ({ Z, s0, E }, t, q = Q) => (Z * s0 ** 2 / (2 * E)) ** q * t ** (1 - q);
  /** Growth function in mm per unit of growth load, at the depth x in mm in a layer to the depth `layer` and in the bulk. */
  const growth = (x, m) => D * (m.length * x * 1e-3) ** Q / (x < m.layer ? m.top : m.bulk);
  /** Resistance between two depths, in closed form on each side of the edge of the layer. */
  const resistance = (from, to, m) => { const part = (a, b, e) => b > a ? e * (b ** (1 - Q) - a ** (1 - Q)) / ((1 - Q) * D * (m.length * 1e-3) ** Q) : 0; return part(from, Math.min(to, m.layer), m.top) + part(Math.max(from, m.layer), to, m.bulk); };
  /** Depth after a growth load: the inverse of the resistance. */
  const depthAfter = (load, from, m) => { let [a, b] = [from, from * 2]; while (resistance(from, b, m) < load) b *= 2; for (let i = 0; i < 60; i++) { const c = (a + b) / 2; resistance(from, c, m) < load ? a = c : b = c; } return (a + b) / 2; };
  /** Depth at given times by integration of the rate of growth. `power` is the creep power, with the jumps of `stops`. */
  const grown = (power, from, m, stops, k = 24) => {
    const out = [[0, from]]; let a = from;
    for (let i = 1; i < stops.length; i++) { const t = grid(0, 1, k).map(u => u ** 3 * (stops[i] - stops[i - 1])), y = Book.solve((v, [x]) => [growth(x, m) * power(stops[i - 1] + Math.min(v, t[k] * (1 - 1e-12))) ** Q], [a], t, { tol: 1e-7, small: 1e-9 }); y.slice(1).forEach((s, j) => out.push([stops[i - 1] + t[j + 1], s[0]])); a = y.at(-1)[0]; }
    return out;
  };
  /** Dwells of 1000 h one after the other, each from its own stress with Norton creep. */
  const LONG = 1000, sequence = (starts, Z = 1) => {
    const all = starts.map(s0 => ({ ...STEEL, s0, Z })), at = t => Math.min(all.length - 1, Math.floor(t / LONG)), full = all.map(d => dwellLoad(d, LONG));
    return { power: t => { const d = all[at(t)], s = d.s0 * relaxed(d, t - at(t) * LONG); return d.A * s ** (d.n + 1); }, load: t => full.slice(0, at(t)).reduce((a, b) => a + b, 0) + dwellLoad(all[at(t)], t - at(t) * LONG), stops: Book.range(0, all.length).map(i => i * LONG) };
  };
  /** One dwell for a creep rate that may depend on the creep strain. The creep strain is the variable of the integration, so that an infinite rate
   * at the start does no harm. Returns rows of time, stress and growth load up to the time T. */
  const history = ({ Z, s0, E }, rate, T, q = Q, k = 90) => {
    const whole = Z * s0 / E, stress = e => s0 - E * e / Z, f = (e, [t]) => { const r = rate(stress(e), e); return Number.isFinite(r) ? [1 / r, stress(e) ** q * r ** (q - 1)] : [0, 0]; }, e = grid(0, 1, k).map(u => 0.96 * whole * u ** 3), y = Book.solve(f, [0, 0], e, { tol: 1e-6, small: 1e-6 });
    const i = Math.max(1, y.findIndex(v => v[0] >= T) < 0 ? k : y.findIndex(v => v[0] >= T)), fine = grid(e[i - 1], e[i], 60), z = Book.solve(f, y[i - 1], fine, { tol: 1e-7, small: 1e-6 }), j = Math.max(1, z.findIndex(v => v[0] >= T) < 0 ? 60 : z.findIndex(v => v[0] >= T)), w = Math.min(1, (T - z[j - 1][0]) / (z[j][0] - z[j - 1][0]));
    const end = z[j - 1].map((v, c) => v + w * (z[j][c] - v));
    return [...y.slice(0, i).map((v, c) => [v[0], stress(e[c]), v[1]]), [end[0], stress(fine[j - 1] + w * (fine[j] - fine[j - 1])), end[1]]];
  };
  /** Creep rates: Norton creep, and the larger one of primary creep with strain hardening and secondary creep. */
  const rates = { norton: k => s => k * STEEL.A * s ** STEEL.n, primary: k => (s, e) => { const p = STEEL.timePower; return k * Math.max(STEEL.A * s ** STEEL.n, p * STEEL.primary ** (1 / p) * s ** (STEEL.stressPower / p) * e ** (1 - 1 / p)); } };
  /** Parameter of the crack tip over its steady value, for z = (driving length over elastic length) × (creep over elastic strain). */
  const added = (z, n) => 1 + 1 / ((n + 1) * z), between = (z, n) => 1 / (1 - (1 + z) ** (-n - 1));
  /** Weight of the stress at the relative depth x in K of an edge crack, over its mean: formula of the handbook of Tada, Paris and Irwin. */
  const weight = x => 2 * (1.3 - 0.3 * x ** 1.25) / (Math.PI * 1.1215 * Math.sqrt(1 - x * x));
  /** K from a stress between the surface and the relative depth u, over K from this stress on the whole crack. */
  const share = u => { const top = Math.asin(Math.min(1, u)), f = v => 2 * (1.3 - 0.3 * Math.sin(v) ** 1.25) / (Math.PI * 1.1215), h = top / 60; let s = f(0) + f(top); for (let i = 1; i < 60; i++) s += f(i * h) * (i % 2 ? 4 : 2); return Math.min(1, s * h / 3); };
  // Wall of a tube with a crack ten times as long as deep, inner radius ten times the wall: K/(stress √(π a)) at four relative depths, Table 5.1 in zerbst-2007
  const TUBE = [[0, 1.053], [0.2, 1.062], [0.5, 1.359], [0.8, 1.783]], factor = x => { const i = Math.min(2, Math.max(0, TUBE.findIndex(p => x <= p[0]) - 1)), [a, b] = [TUBE[i], TUBE[i + 1]]; return a[1] + (b[1] - a[1]) * (x - a[0]) / (b[0] - a[0]); };
  const BULK = 189, YOUNG = 146000, curve = l => (0.3 + 0.7 * Math.exp(-Math.min(0.001 * YOUNG / BULK, 0.6) * l ** 6)) / Math.sqrt(1 + l * l / 2);
  /** Point of the diagram for the depth a in mm. `extra` is (M - 1) times the depth of the layer in mm: for V = 1 the additional length in K,
   * and the additional force of the layer over the bulk stress in the load of the wall before the crack. */
  const assess = (a, { wall, stress, tough, extra }) => [stress * (1 + extra / wall) / (BULK * (1 - a / wall)), factor(a / wall) * stress * Math.sqrt(Math.PI * a * 1e-3) * (1 + extra / a) / tough];
  const critical = (d, from) => { const bad = a => { const [l, k] = assess(a, d); return l > 1 || k > curve(l); }; const i = grid(from, 0.8 * d.wall, 400).findIndex(bad); if (i < 0) return NaN; if (!i) return from; let [a, b] = [i - 1, i].map(j => from + (0.8 * d.wall - from) * j / 400); for (let j = 0; j < 40; j++) { const c = (a + b) / 2; bad(c) ? b = c : a = c; } return a; };
  /** K of a crack at the relative depth x = a over the depth of the layer, over K at the edge of the layer: inside the layer, and the bound beyond it. */
  const pass = (x, M) => x < 1 ? Math.sqrt(x) : (Math.sqrt(x) + (M - 1) / Math.sqrt(x)) / M;
  /** First depth, over the depth of the layer, at which the bound shows an arrest. Not defined if it shows none up to 10 layer depths. */
  const arrested = (M, k) => [1, ...grid(1, 10, 900)].find(x => pass(x, M) < k);
  /** Ductility of a layer that changes gradually into the bulk, at the depth x in mm: an assumed curve from 1 % to 21 %. */
  const graded = x => 0.01 + 0.2 / (1 + Math.exp((0.15 - x) / 0.025));
  /** Growth load to each of the depths (mm) for a ductility that depends on the depth: the integral of ductility/(D ℓ^q) by the trapezoidal rule in x^(1−q). */
  const loads = (ductility, depths) => { const c = D * (driving(STEEL.n) * 1e-3) ** Q * (1 - Q), v = depths.map(x => x ** (1 - Q)); let sum = 0; return depths.map((x, i) => i ? sum += (ductility(x) + ductility(depths[i - 1])) / 2 * (v[i] - v[i - 1]) / c : 0); };
  /** Speed of a crack in mm/h by the growth law with the constant k, for C* in MJ/(m² h). */
  const speed = (c, k, ductility) => k * c ** Q / ductility;
  if (typeof module !== "undefined") module.exports = { graded, loads, speed, STEEL, D, Q, driving, master, worst, relaxed, dwellLoad, bound, growth, resistance, depthAfter, grown, sequence, history, rates, added, between, weight, share, factor, curve, assess, critical, pass, arrested, length };

  const layerControl = { label: "Ductility of the layer in %", min: 0.5, max: 21, step: 0.5, value: 1 }, followControl = { label: "Follow-up factor [[$followup]]", min: 1, max: 10, step: 0.5, value: 1 }, ORDERS = { falling: [320, 280, 240], rising: [240, 280, 320] };

  /** Growth load of the three dwells up to the time t. The dwell that ends at t is the last one counted. */
  const loadAt = (order, t) => sequence(ORDERS[order]).load(t - 1e-9);

  const pair = w => w < 640 ? 660 : 390, left = g => g.width < 640 ? [54, 34, g.width - 14, 280] : [54, 34, g.width * 0.5 - 14, 340], right = g => g.width < 640 ? [54, 368, g.width - 14, 610] : [g.width * 0.5 + 52, 34, g.width - 14, 340];

  // ---------- chapter page ----------
  Book.figure("crack-model", {
    alt: "Section through a wall with a surface layer and a crack that grows from the surface", height: 330,
    draw(_, g) {
      const w = g.width, wide = Math.min(w - 140, 560), x = (w - wide) / 2, y = 70, h = 190, layer = wide * 0.16, a = wide * 0.38, mid = y + h / 2;
      box(g, x, y, wide, h, "wash", "wash", 0); g.raw(`<rect x="${x}" y="${y}" width="${layer}" height="${h}" fill="var(--gold)" fill-opacity="0.35"/>`);
      line(g, x, y, x, y + h, "ink", 2); line(g, x + wide, y, x + wide, y + h, "ink", 2);
      g.raw(`<path d="M${x} ${mid - 11}L${x + a} ${mid}L${x} ${mid + 11}Z" fill="var(--bg)" stroke="var(--ink)" stroke-width="1.5"/>`);
      for (const p of [0.08, 0.3, 0.52, 0.74, 0.94]) { g.arrow(x + wide * p, y - 8, x + wide * p, y - 38, { colour: "blue" }); g.arrow(x + wide * p, y + h + 8, x + wide * p, y + h + 38, { colour: "blue" }); }
      g.text(x + wide * 0.52 + 10, y - 22, "[[$sigma]]"); g.text(x + layer / 2, y + 24, "layer", { at: "middle", halo: false }); g.text(x + wide * 0.7, y + 24, "bulk", { at: "middle", halo: false });
      line(g, x, mid + 36, x + a, mid + 36, "ink", 1.2); line(g, x + a, mid + 6, x + a, mid + 42, "soft", 1, "4 3"); g.text(x + a / 2 + layer / 2, mid + 56, "[[$cracklength]]", { at: "middle", halo: false });
      g.dot(x + a, mid, { colour: "red", size: 4 }); g.text(x + a + 10, mid - 10, "crack tip", { halo: false });
      line(g, x, y + h - 12, x + layer, y + h - 12, "ink", 1.2); g.text(x + layer + 8, y + h - 8, "[[$layerdepth]]", { halo: false }); g.text(x - 12, mid + 4, "surface", { at: "end", soft: true, halo: false });
    },
    legend: () => [["arrow", "blue", "stress [[$sigma]] of the wall without the crack, parallel to the surface"], ["area", "gold", "surface layer with a lower ductility, to the depth [[$layerdepth]]"], ["dot", "red", "crack tip at the depth [[$cracklength]]"]],
    caption: () => "Sketch, not to scale. A crack of the depth [[$cracklength]] grows from the surface of a wall. The layer is present in carburised or otherwise altered surfaces. In the general statements the properties can change with depth gradually or in steps."
  });

  Book.figure("growth-law", {
    alt: "Speed of a creep crack against the crack tip parameter for plane stress and plane strain", height: 430,
    controls: { e: { label: "Creep ductility [[$ductility]] in %", min: 1, max: 50, step: 1, value: 21 } },
    draw({ e }, g) {
      const a = g.axes({ x: { from: 1e-7, to: 1e-1, log: true, ticks: Book.decades(-7, -1), label: "crack tip parameter [[$Cstar]] in MJ/(m² h)" }, y: { from: 1e-6, to: 1e4, log: true, ticks: Book.decades(-6, 4, 2), label: "speed of the crack d[[$cracklength]]/d[[$t]] in mm/h" } }), x = logGrid(1e-6, 1e-1, 40), low = logGrid(1e-7, 1e-6, 10), of = (v, k) => v.map(c => [c, speed(c, k, e / 100)]);
      a.area([...of(x, 150), ...of(x, D).reverse()], { colour: "gold", fade: 0.2 });
      for (const [k, c] of [[150, "red"], [D, "blue"]]) { a.line(of(x, k), { colour: c, width: 3 }); a.line(of(low, k), { colour: c, dash: true, width: 1.5 }); }
      for (const [s, depth] of [[220, 0.15], [300, 0.25]]) { const c = STEEL.A * s ** (STEEL.n + 1) * driving(STEEL.n) * depth * 1e-3; a.point(c, speed(c, D, e / 100), { colour: "ink", open: true }); }
    },
    legend: () => [["line", "red", "plane strain, [[$ductilegrowth]] = 150"], ["line", "blue", "plane stress, [[$ductilegrowth]] = 3"], ["area", "gold", "range between the two laws at this ductility"], ["open", "ink", "cracks of 0.15 mm at 220 MPa and of 0.25 mm at 300 MPa in Type 316H steel at 550 °C"]],
    caption: () => `Growth law with [[$growthexponent]] = 0.85 ([[@webster-1994]], Eqs 5.19 and 5.20). The source plots the speed times the ductility. The two lines then approximately span its tests, which reach from [[$Cstar]] = 10^{−6} to 10^{−1} MJ/(m² h) (Fig. 5.18). Below this range the lines are dashed. A lower ductility moves both lines up in inverse proportion. The two examples use steady Norton creep with [[$n]] = 8.2 and the mean coefficient of secondary creep of Type 316H steel at 550 °C, without primary creep, and [[$drivinglength]] = ${num(driving(8.2), 1)} [[$cracklength]].`
  });

  Book.figure("equal-areas", {
    alt: "Two graphs with equal shaded areas: the growth load of three dwells, and the resistance of the material up to the present depth of the crack", height: w => w < 640 ? 690 : 400,
    choices: { order: { label: "Order of the dwells", options: [["falling", "High stress first"], ["rising", "High stress last"]], value: "falling" } },
    controls: { t: { label: "Time [[$t]] in h", min: 50, max: 3000, step: 50, value: 2300 }, top: layerControl, layer: { label: "Depth of the layer [[$layerdepth]] in mm", min: 0.05, max: 0.3, step: 0.01, value: 0.15 } },
    draw({ t, top, layer, order }, g) {
      const w = g.width, narrow = w < 640, m = { length: driving(STEEL.n), layer, top: top / 100, bulk: 0.21 }, s = sequence(ORDERS[order]), load = loadAt(order, t), depth = depthAfter(load, 0.02, m), high = 1000 * s.power(order === "falling" ? 0 : 2000) ** Q * 1.1;
      const a = g.axes({ x: { from: 0, to: 3000, ticks: Book.ticks(0, 1000, 2000, 3000), label: "time [[$t]] in h" }, y: { from: 0, to: high, ticks: marks(high), label: "[[$pointpower]]^{[[$growthexponent]]} in 10^{−3} (MJ/(m³ h))^{0.85}" }, box: narrow ? [54, 34, w - 20, 290] : [54, 34, w * 0.5 - 14, 346] });
      const times = [0, 1, 2].flatMap(i => grid(0, 1, 50).map(u => i * 1000 + Math.min(999.999, 1000 * u ** 3))), rows = times.map(v => [v, 1000 * s.power(v) ** Q]), past = rows.filter(r => r[0] <= t);
      a.area([[0, 0], ...past, [t, past.at(-1)[1]], [t, 0]], { colour: "blue", fade: 0.3 }); a.line(rows, { colour: "blue" });
      const stop = Math.max(0.5, 1.15 * depth), inverse = x => 1 / growth(x, m), first = 0.02, x0 = grid(first, Math.min(layer, stop), 40), x1 = stop > layer ? grid(layer, stop, 60) : [], peak = 1.12 * Math.max(...[...x0.map(x => Math.min(x, layer - 1e-9)), ...x1].map(inverse));
      const b = g.axes({ x: { from: 0, to: stop, ticks: marks(stop, 5), label: "depth of the crack [[$cracklength]] in mm" }, y: { from: 0, to: peak, ticks: marks(peak), label: "1/[[$growthfunction]] in h (MJ/(m³ h))^{0.85} per mm" }, box: narrow ? [54, 380, w - 20, 636] : [w * 0.5 + 52, 34, w - 20, 346] });
      const curve = [...x0.map(x => [x, inverse(Math.min(x, layer - 1e-9))]), ...x1.map(x => [x, inverse(x)])], inside = curve.filter(p => p[0] <= depth);
      b.area([[first, 0], ...inside, [depth, inverse(depth)], [depth, 0]], { colour: "blue", fade: 0.3 }); b.line(curve, { colour: "red" }); if (stop > layer) b.up(layer, { colour: "gold" }); b.line([[depth, 0], [depth, inverse(depth)]], { colour: "ink", width: 2 });
    },
    legend: () => [["line", "blue", "creep power to the power [[$growthexponent]]. Shaded: growth load [[$growthload]] up to the time [[$t]]"], ["line", "red", "reciprocal growth function. Shaded: resistance up to the depth of the crack"], ["dash", "gold", "lower edge of the layer"], ["line", "ink", "depth of the crack at the time [[$t]]"]],
    values({ t, top, layer, order }) { const m = { length: driving(STEEL.n), layer, top: top / 100, bulk: 0.21 }, load = loadAt(order, t); return [[num(load, 2), "growth load [[$growthload]], which is each of the two shaded areas"], [num(depthAfter(load, 0.02, m), 2), "mm, depth of the crack"]]; },
    caption: () => `The two shaded areas are equal if each is measured in the units of its axes. The scales differ, so they look different at most settings. The page calculates three dwells of 1000 h from 320, 280 and 240 MPa or in the opposite order: Norton creep with [[$n]] = 8.2 and the mean coefficient of secondary creep of Type 316H steel at 550 °C, without primary creep, [[$followup]] = 1, modulus 184.6 GPa, no primary stress. Growth law with [[$ductilegrowth]] = 3 and [[$growthexponent]] = 0.85 (mm/h, MJ/(m² h)), [[$drivinglength]] = ${num(driving(8.2), 1)} [[$cracklength]], ductility of the bulk 21 %, depth at the start 0.02 mm. The unit of the growth load is h (MJ/(m³ h))^{0.85}. The transient at the crack tip after each loading is not included.`
  });

  // ---------- growth load and resistance ----------
  Book.figure("separation", {
    alt: "Speed of a crack against its depth under two stresses: on a logarithmic scale the two curves are shifted by the same distance at every depth", height: 420,
    controls: { s: { label: "Stress [[$sigma]] of the second crack in MPa", min: 240, max: 320, step: 5, value: 280 }, top: layerControl },
    draw({ s, top }, g) {
      const m = { length: driving(STEEL.n), layer: 0.15, top: top / 100, bulk: 0.21 }, a = g.axes({ x: { from: 0, to: 0.5, ticks: Book.ticks(0, 0.1, 0.2, 0.3, 0.4, 0.5), label: "depth of the crack [[$cracklength]] in mm" }, y: { from: 1e-7, to: 1, log: true, ticks: Book.decades(-7, 0), label: "speed of the crack d[[$cracklength]]/d[[$t]] in mm/h" } });
      a.area([[0, 1e-7], [0.15, 1e-7], [0.15, 1], [0, 1]], { colour: "gold", fade: 0.25 });
      const curve = k => [...logGrid(0.005, 0.1499, 40), ...grid(0.15, 0.5, 40)].map(x => [x, growth(x, m) * (STEEL.A * k ** (STEEL.n + 1)) ** Q]);
      for (const [k, c] of [[220, "blue"], [s, "red"]]) a.line(curve(k), { colour: c, width: 3 });
      for (const x of [0.06, 0.25, 0.42]) { const [low, high] = [220, s].map(k => a.Y(growth(x, m) * (STEEL.A * k ** (STEEL.n + 1)) ** Q)), side = Math.sign(high - low); g.arrow(a.X(x), low + 3 * side, a.X(x), high - 4 * side, { colour: "ink" }); }
    },
    legend: ({ s }) => [["line", "blue", "crack at 220 MPa"], ["line", "red", `crack at ${s} MPa`], ["arrow", "ink", "ratio of the speeds, the same at every depth"], ["area", "gold", "layer"]],
    values: ({ s }) => [[num((s / 220) ** ((STEEL.n + 1) * Q), 2), "ratio of the speeds: ratio of the values of [[$pointpower]]^{[[$growthexponent]]}"]],
    caption: () => `Calculation with the separated growth law. The shape of a curve is that of the growth function [[$growthfunction]] and contains the material. Another stress moves the curve without a change of its shape. Layer of 0.15 mm that creeps like the bulk, ductility of the bulk 21 %, steady Norton creep with [[$n]] = 8.2 and the mean coefficient of secondary creep of Type 316H steel at 550 °C, without primary creep, [[$growthexponent]] = 0.85, [[$ductilegrowth]] = 3, [[$drivinglength]] = ${num(driving(8.2), 1)} [[$cracklength]].`
  });

  Book.figure("unknown-ductility", {
    alt: "Ductility against depth and depth of the crack against the growth load: actual ductility, a lower bound and the mean ductility", height: pair,
    controls: { k: { label: "Lower bound, relative to the actual ductility", min: 0.3, max: 0.9, step: 0.05, value: 0.6 }, b: { label: "Depth [[$cracklength]]_{2} up to which the mean is taken, in mm", min: 0.1, max: 0.45, step: 0.01, value: 0.35 } },
    draw({ k, b }, g) {
      const x = logGrid(0.02, 0.5, 160), path = logGrid(0.02, b, 160), whole = loads(graded, path).at(-1), mean = whole / loads(() => 1, path).at(-1), cases = [["blue", graded, x, 3], ["red", v => k * graded(v), x, 2.5], ["gold", () => mean, x, 2.5]], depth = { from: 0, to: 0.5, ticks: Book.ticks(0, 0.1, 0.2, 0.3, 0.4, 0.5) }, far = 1.02 * loads(graded, x).at(-1);
      const p = g.axes({ x: { ...depth, label: "depth of the crack [[$cracklength]] in mm" }, y: { from: 0, to: 24, ticks: Book.ticks(0, 5, 10, 15, 20), label: "ductility [[$ductility]] in %" }, box: left(g) }), q = g.axes({ x: { from: 0, to: far, ticks: marks(far), label: "growth load [[$growthload]]" }, y: { ...depth, label: "depth of the crack [[$cracklength]] in mm" }, box: right(g) });
      p.up(b, { colour: "soft" }); q.across(b, { colour: "soft" });
      for (const [c, f, v, width] of cases) { const dash = c === "gold"; p.line(v.map(u => [u, 100 * f(u)]), { colour: c, width, dash }); const l = loads(f, v); q.line(v.map((u, i) => [l[i], u]), { colour: c, width, dash }); }
      q.point(whole, b, { colour: "ink" });
    },
    legend: () => [["line", "blue", "actual ductility, assumed here as a function of the depth"], ["line", "red", "lower bound of the ductility: the crack is at no time less deep"], ["dash", "gold", "uniform ductility equal to the mean [[$meanductility]] between 0.02 mm and [[$cracklength]]_{2}"], ["dot", "ink", "actual ductility and mean ductility give the same growth load to [[$cracklength]]_{2}"], ["dash", "soft", "depth [[$cracklength]]_{2}"]],
    values: ({ b }) => { const path = logGrid(0.02, b, 160); return [[`${num(100 * loads(graded, path).at(-1) / loads(() => 1, path).at(-1), 1)} %`, "mean ductility [[$meanductility]] up to the depth [[$cracklength]]_{2}"]]; },
    caption: () => `Calculation of the resistance as an integral over the depth. The actual ductility is an assumed curve that rises from 1 % at the surface to 21 % in the bulk. [[$drivinglength]] = ${num(driving(8.2), 1)} [[$cracklength]], [[$growthexponent]] = 0.85, [[$ductilegrowth]] = 3, depth at the start 0.02 mm. The unit of the growth load is h (MJ/(m³ h))^{0.85}.`
  });

  Book.figure("two-histories", {
    alt: "Depth of a crack against time for two load histories, and the same depths against the growth load, where they lie on one curve", height: w => w < 640 ? 660 : 390,
    controls: { s: { label: "Steady stress of the first crack in MPa", min: 160, max: 240, step: 5, value: 220 }, top: layerControl, bulk: { label: "Ductility of the bulk in %", min: 15, max: 30, step: 1, value: 21 } },
    draw({ s, top, bulk }, g) {
      const w = g.width, narrow = w < 640, m = { length: driving(STEEL.n), layer: 0.15, top: top / 100, bulk: bulk / 100 }, power = STEEL.A * s ** (STEEL.n + 1), steady = grown(() => power, 0.02, m, [0, 3000], 40), q = sequence(ORDERS.falling), dwells = grown(q.power, 0.02, m, q.stops), high = 1.1 * Math.max(steady.at(-1)[1], dwells.at(-1)[1]), loads = [3000 * power ** Q, q.load(3000 - 1e-9)], far = 1.05 * Math.max(...loads), y = { from: 0, to: high, ticks: marks(high), label: "depth [[$cracklength]] in mm" };
      const a = g.axes({ x: { from: 0, to: 3000, ticks: Book.ticks(0, 1000, 2000, 3000), label: "time [[$t]] in h" }, y, box: narrow ? [54, 34, w - 20, 280] : [54, 34, w * 0.5 - 14, 340] }), b = g.axes({ x: { from: 0, to: far, ticks: marks(far), label: "growth load [[$growthload]]" }, y, box: narrow ? [54, 368, w - 14, 610] : [w * 0.5 + 52, 34, w - 14, 340] });
      for (const q of [a, b]) q.across(0.15, { colour: "gold" });
      a.line(steady, { colour: "blue", width: 3 }); a.line(dwells, { colour: "red", width: 3 });
      b.line(steady.map(([t, x]) => [t * power ** Q, x]), { colour: "blue", width: 7, fade: 0.4 }); b.line(dwells.map(([t, x]) => [Math.min(q.load(t >= 3000 ? t - 1e-9 : t), far), x]), { colour: "red", width: 2.5 });
      for (const k of [0.1, 0.3, 0.5, 0.7, 0.9]) { const l = k * Math.max(...loads); b.point(l, depthAfter(l, 0.02, m), { colour: "ink", open: true, size: 5 }); }
    },
    legend: ({ s, top, bulk }) => [["line", "blue", "crack under a steady stress"], ["line", "red", "crack under three dwells from 320, 280 and 240 MPa"], ["open", "ink", "depth at which the resistance is equal to the growth load"], ...(1.1 * depthAfter(Math.max(3000 * (STEEL.A * s ** (STEEL.n + 1)) ** Q, loadAt("falling", 3000)), 0.02, { length: driving(STEEL.n), layer: 0.15, top: top / 100, bulk: bulk / 100 }) >= 0.15 ? [["dash", "gold", "lower edge of the layer at 0.15 mm"]] : [])],
    caption: () => `The page integrates the rate of growth in time for both histories and then calculates their growth loads. The open circles come from the theorem, without an integration in time. Norton creep with [[$n]] = 8.2 and the mean coefficient of secondary creep of Type 316H steel at 550 °C, without primary creep, in the dwells [[$followup]] = 1, no primary stress and the modulus 184.6 GPa. The layer creeps like the bulk. [[$ductilegrowth]] = 3, [[$growthexponent]] = 0.85, [[$drivinglength]] = ${num(driving(8.2), 1)} [[$cracklength]], depth at the start 0.02 mm. This driving length is that of a crack which is shallow compared with the wall. No transient at the crack tip. The unit of the growth load is h (MJ/(m³ h))^{0.85}.`
  });

  Book.figure("curvature", {
    alt: "Depth of a crack against the growth load for a growth function that rises, is constant or falls with depth", height: 410,
    controls: { c: { label: "Power of the depth in the growth function", min: -1, max: 1, step: 0.05, value: 0.85 } },
    draw({ c }, g) {
      const R = x => area(1 / x, c - 1) , all = R(10), x = logGrid(1, 10, 120), a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.5, 1), label: "[[$growthload]], relative to its value at the end" }, y: { from: 0, to: 10.5, ticks: Book.ticks(0, 2, 4, 6, 8, 10), label: "[[$cracklength]]/[[$initialcrack]]" } });
      a.line([[0, 1], [1, 10]], { colour: "soft", dash: true, width: 1.5 }); a.line(x.map(v => [R(v) / all, v]), { colour: "blue", width: 3 }); for (const k of [0.25, 0.5, 0.75]) { let [l, h] = [1, 10]; for (let i = 0; i < 50; i++) { const v = (l + h) / 2; R(v) / all < k ? l = v : h = v; } a.point(k, l, { colour: "blue" }); }
    },
    legend: ({ c }) => [["line", "blue", c > 0.001 ? "growth function that rises with depth: convex curve" : c < -0.001 ? "growth function that falls with depth: concave curve" : "constant growth function: straight line"], ["dash", "soft", "straight line between start and end"], ["dot", "blue", "depths after equal parts of the growth load"]],
    caption: () => "Calculation with the growth function [[$growthfunction]] proportional to a power of the depth, from the depth [[$initialcrack]] to ten times this depth. The power 0.85 is that of a shallow crack in uniform material with [[$growthexponent]] = 0.85."
  });

  Book.figure("passage-arrest", {
    alt: "Depth of a crack against the growth load if the growth function falls towards zero at a given depth, or keeps a remaining value", height: 410,
    controls: { m: { label: "Growth function at the depth [[$stopdepth]], relative to the start", min: 0, max: 0.5, step: 0.01, value: 0.1 } },
    draw({ m }, g) {
      const k = 1 - m, f = l => (1 - Math.exp(-k * l)) / k, a = g.axes({ x: { from: 0, to: 12, ticks: Book.ticks(0, 2, 4, 6, 8, 10, 12), label: "growth load [[$growthload]] [[$growthfunction]]([[$initialcrack]])/([[$stopdepth]] − [[$initialcrack]])" }, y: { from: 0, to: 1.5, ticks: [[0, "0"], [0.5, "0.5"], [1, "1"], [1.5, "1.5"]], label: "([[$cracklength]] − [[$initialcrack]])/([[$stopdepth]] − [[$initialcrack]])" } });
      a.across(1, { colour: "gold", dash: false, width: 2 }); if (m && 1 / k <= 1.5) a.across(1 / k, { colour: "violet" }); if (m) a.curve(l => 1 - Math.exp(-l), { colour: "soft", dash: true }); a.line(grid(0, 12, 200).map(l => [l, f(l)]).filter(p => p[1] <= 1.5), { colour: "blue", width: 3 }); if (m * 12 >= 1) { a.up(1 / m, { colour: "red" }); a.point(1 / m, Math.min(1.5, f(1 / m)), { colour: "red", open: true }); }
    },
    legend: ({ m }) => [["line", "blue", "depth of the crack"], ["line", "gold", "depth [[$stopdepth]]"], ...(m && 1 / (1 - m) <= 1.5 ? [["dash", "violet", "depth at which the growth function is zero"]] : []), ...(m ? [["dash", "soft", "the same with the value 0 at [[$stopdepth]]: arrest"]] : []), ...(m * 12 >= 1 ? [["dash", "red", "growth load at which the crack is certainly beyond [[$stopdepth]]"], ["open", "red", "depth of the crack at this growth load"]] : [])],
    values: ({ m }) => [[m ? "yes" : "no", "the crack passes the depth [[$stopdepth]]"]],
    caption: ({ m }) => `Calculation for a growth function that decreases linearly with the depth between [[$initialcrack]] and [[$stopdepth]], and at the same slope beyond. ${m ? `At the setting shown it is zero at ${num(1 / (1 - m), 2)} in the units of the vertical axis. The crack passes [[$stopdepth]] once the growth load is large enough, and approaches the depth at which the growth function is zero.` : "It is zero at [[$stopdepth]]. The crack approaches this depth and never reaches it."}`
  });

  // ---------- growth in a dwell ----------
  Book.figure("creep-work", {
    alt: "Stress against creep strain in a dwell: the area under the straight line is the creep work", height: 420,
    controls: { Z: { label: "Follow-up factor [[$followup]]", min: 1, max: 10, step: 0.5, value: 3 }, x: { label: "Stress at the end over stress at the start", min: 0, max: 1, step: 0.01, value: 0.6 } },
    draw({ Z, x }, g) {
      const most = 1000 * Z * 300 / STEEL.E, end = most * (1 - x), a = g.axes({ x: { from: 0, to: 1.05 * most, ticks: marks(1.05 * most), label: "creep strain [[$strain]] in 10^{−3}" }, y: { from: 0, to: 330, ticks: Book.ticks(0, 100, 200, 300), label: "stress [[$sigma]] in MPa" } });
      a.area([[0, 0], [0, 300], [most, 0]], { colour: "red", fade: 0.12 }); a.area([[0, 0], [0, 300], [end, 300 * x], [end, 0]], { colour: "blue", fade: 0.35 });
      if (Z > 1) a.line([[0, 300], [most / Z, 0]], { colour: "soft", dash: true }); a.line([[0, 300], [most, 0]], { colour: "red", dash: true, width: 1.5 }); a.line([[0, 300], [end, 300 * x]], { colour: "blue", width: 3.5 }); a.point(end, 300 * x, { colour: "blue" });
    },
    legend: ({ Z }) => [["line", "blue", "path of the dwell. The area below it is the creep work per volume"], ["dot", "blue", "end of the dwell"], ["area", "red", "area that the path cannot exceed: complete relaxation"], ...(Z > 1 ? [["dash", "soft", "path for [[$followup]] = 1. The area below it is the elastic energy at the start"]] : [])],
    values: ({ Z, x }) => { const all = Z * 300 ** 2 / (2 * STEEL.E); return [[num(all * (1 - x * x), 3), "MJ/m³, creep work of the dwell"], [num(all, 3), "MJ/m³, work of a complete relaxation"]]; },
    caption: () => "Calculation for a constant follow-up factor. The path is the straight line [[$sigma]] = [[$startstress]] − [[$E]] [[$strain]]/[[$followup]] for every creep law. The creep law decides only how far the stress moves along it in the time available. [[$startstress]] = 300 MPa, modulus 184.6 GPa, no primary stress. 1 MPa is 1 MJ/m³."
  });

  Book.figure("dwell-growth", {
    alt: "Stress during a dwell, and its growth load with the bound that holds for every creep law", height: w => w < 640 ? 660 : 390,
    choices: { law: { label: "Creep law", options: [["norton", "Norton creep"], ["primary", "Primary creep with strain hardening, then secondary creep"]], value: "norton" } },
    controls: { k: { label: "Creep rate relative to the mean", min: -2, max: 2, step: 0.1, value: 0, show: v => num(10 ** v, 2) }, t: { label: "Length of the dwell [[$dwelltime]]", min: 1, max: 5, step: 0.1, value: 3, show: hours }, Z: followControl },
    draw({ law, k, t, Z }, g) {
      const w = g.width, narrow = w < 640, T = length(t), d = { ...STEEL, s0: 300, Z }, rows = history(d, rates[law](10 ** k), T, Q, 500), x = { from: 0, to: T, ticks: [[0, "0"], [T / 2, `${T / 2}`], [T, `${T}`]], label: "time [[$t]] in h" }, top = 1.12 * bound(d, T);
      const a = g.axes({ x, y: { from: 0, to: 320, ticks: Book.ticks(0, 100, 200, 300), label: "stress [[$sigma]] in MPa" }, box: narrow ? [54, 34, w - 28, 280] : [54, 34, w * 0.5 - 14, 340] }), b = g.axes({ x, y: { from: 0, to: top, ticks: marks(top), label: "growth load [[$growthload]]" }, box: narrow ? [54, 368, w - 28, 610] : [w * 0.5 + 52, 34, w - 28, 340] });
      a.line(rows.map(r => [r[0], r[1]]), { colour: "blue", width: 3 }); b.line(grid(0, 1, 80).map(u => [T * u ** 3, bound(d, T * u ** 3)]), { colour: "red", width: 2.5 });
      b.line(rows.map(r => [r[0], bound(d, r[0]) * (1 - (r[1] / 300) ** 2) ** Q]), { colour: "gold", dash: true }); b.line(rows.map(r => [r[0], r[2]]), { colour: "blue", width: 3 });
    },
    legend: () => [["line", "blue", "integration of the creep rate in the page"], ["line", "red", "bound for every creep law, for the time passed"], ["dash", "gold", "sharper bound with the present stress"]],
    values({ law, k, t, Z }) { const T = length(t), d = { ...STEEL, s0: 300, Z }, end = history(d, rates[law](10 ** k), T).at(-1); return [[num(end[1] / 300, 2), "relaxation ratio [[$relaxationratio]]"], [end[2] < 0.01 ? "below 0.01" : num(end[2], 2), "growth load of the dwell"], [upper(bound(d, T), 2), "bound, rounded up"]]; },
    caption: ({ law }) => `The page integrates time and growth load over the creep strain, with [[$sigma]] = [[$startstress]] − [[$E]] [[$strain]]/[[$followup]]. ${law === "norton" ? "Norton creep with [[$n]] = 8.2. The mean is the secondary creep of a published law for Type 316H steel at 550 °C ([[@coules-2020]])." : "Creep rate: the larger one of primary creep and secondary creep of a published mean law for Type 316H steel at 550 °C ([[@coules-2020]])."} [[$startstress]] = 300 MPa, no primary stress, modulus 184.6 GPa, [[$growthexponent]] = 0.85. The unit of the growth load is h (MJ/(m³ h))^{0.85}.`
  });

  Book.figure("growth-relaxation", {
    alt: "Growth load of a dwell against the relaxation ratio for Norton creep, with its maximum and two bounds that need no creep law", height: 430,
    controls: { n: { label: "Stress exponent [[$n]]", min: 2, max: 15, step: 0.2, value: 9.8 }, q: { label: "Exponent of the growth law [[$growthexponent]]", min: 0.5, max: 0.98, step: 0.01, value: 0.85 } },
    draw({ n, q }, g) {
      const x = worst(n, q), a = g.axes({ x: { from: 0, to: 1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "relaxation ratio [[$relaxationratio]] = [[$finalstress]]/[[$startstress]]" }, y: { from: 0, to: 0.8, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8), label: "[[$growthload]], relative" } });
      a.across(0.5 ** q, { colour: "red", dash: false, width: 2.5 }); a.curve(v => ((1 - v * v) / 2) ** q, { colour: "gold", dash: true }); a.line([...logGrid(1e-4, 0.03, 30), ...grid(0.035, 0.9995, 190)].map(v => [v, master(v, n, q)]), { colour: "blue", width: 3 }); a.line([[x, 0], [x, master(x, n, q)]], { colour: "violet", dash: true, width: 1.5 }); a.point(x, master(x, n, q), { colour: "violet" });
    },
    legend: () => [["line", "blue", "Norton creep"], ["dot", "violet", "greatest growth load with Norton creep"], ["line", "red", "bound for every creep law"], ["dash", "gold", "bound for every creep law, with the stress at the end"]],
    values: ({ n, q }) => { const x = worst(n, q); return [[num(x, 2), "[[$worstratio]], relaxation ratio of the greatest growth load"], [upper(master(x, n, q) / 0.5 ** q, 2), "greatest growth load with Norton creep, as a part of the bound"]]; },
    caption: () => "Calculation with the closed form. The growth load is divided by ([[$followup]] [[$startstress]]²/[[$E]])^{[[$growthexponent]]} [[$dwelltime]]^{1−[[$growthexponent]]}. The curves hold for a dwell with a constant follow-up factor, without a primary stress and without the transient at the crack tip."
  });

  Book.figure("transient-sum", {
    alt: "Crack tip parameter after loading over its steady value: the sum of two terms lies above the interpolation", height: 410,
    controls: { n: { label: "Stress exponent [[$n]]", min: 1, max: 15, step: 0.2, value: 8.2 }, r: { label: "Ratio of the driving lengths [[$drivinglength]]/[[$elasticlength]]", min: 1, max: 4, step: 0.1, value: 2.6 } },
    draw({ n, r }, g) {
      const a = g.axes({ x: { from: 1e-4, to: 10, log: true, ticks: Book.decades(-4, 1), label: "creep strain over elastic strain" }, y: { from: 0.9, to: 1e4, log: true, ticks: Book.decades(0, 4), label: "[[$Ct]]/[[$Cstar]]" } });
      a.across(1, { colour: "soft" }); a.curve(e => added(r * e, n), { colour: "red", width: 2.5 }); a.curve(e => between(r * e, n), { colour: "blue", width: 2.5 });
    },
    legend: () => [["line", "red", "sum of the steady value and the term that decreases with 1/[[$t]]"], ["line", "blue", "interpolation between the two limits"], ["dash", "soft", "steady creep"]],
    caption: () => "Calculation for power-law creep, a constant depth of the crack, a steady stress and a steady creep rate. The creep strain is counted from the loading and divided by the elastic strain [[$sigma]]/[[$E]]. It is proportional to the time. The elastic length is that of the stress intensity factor."
  });

  // ---------- fracture of a layer and of the wall ----------
  Book.figure("layer-weight", {
    alt: "Additional stress of a strong layer and the weight of the stress in the stress intensity factor, both against the depth in the crack", height: w => w < 640 ? 640 : 370,
    choices: { form: { label: "Layer", options: [["sharp", "Sharp edge"], ["graded", "Strength that decreases in proportion to the depth"]], value: "sharp" } },
    controls: { M: { label: "Stress of the layer over that of the bulk [[$layerratio]]", min: 1, max: 4, step: 0.1, value: 2.7 }, x: { label: "Depth of the crack over that of the layer [[$cracklength]]/[[$layerdepth]]", min: 1, max: 6, step: 0.1, value: 2 } },
    draw({ M, x, form }, g) {
      const w = g.width, narrow = w < 640, u = 1 / x, s = v => v > u ? 0 : (M - 1) * (form === "sharp" ? 1 : 1 - v / u), mean = (M - 1) * u * (form === "sharp" ? 1 : 0.5), axis = { from: 0, to: 1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "depth over the depth of the crack" };
      const a = g.axes({ x: axis, y: { from: 0, to: 3.2, ticks: Book.ticks(0, 1, 2, 3), label: "[[$extrastress]]/[[$sigma]]" }, box: narrow ? [54, 34, w - 14, 270] : [54, 34, w * 0.5 - 14, 320] }), b = g.axes({ x: axis, y: { from: 0, to: 3.2, ticks: Book.ticks(0, 1, 2, 3), label: "weight, relative to its mean" }, box: narrow ? [54, 354, w - 14, 590] : [w * 0.5 + 52, 34, w - 14, 320] });
      a.area([[0, 0], ...grid(0, u, 20).map(v => [v, s(v)]), [u, 0]], { colour: "gold", fade: 0.4 }); a.line([...grid(0, u, 20).map(v => [v, s(v)]), [u, 0], [1, 0]], { colour: "gold", width: 2.5 }); a.across(mean, { colour: "blue" });
      const shown = v => Math.min(3.2, weight(Math.min(v, 0.9999))); b.area([[0, 0], ...grid(0, 1, 120).map(v => [u * (1 - (1 - v) ** 2), shown(u * (1 - (1 - v) ** 2))]), [u, 0]], { colour: "gold", fade: 0.25 }); b.across(1, { colour: "soft" }); b.line(grid(0, 1, 120).map(v => 1 - (1 - v) ** 2).filter(v => weight(Math.min(v, 0.9999)) < 3.2).map(v => [v, shown(v)]), { colour: "red", width: 3 });
    },
    legend: () => [["line", "gold", "additional stress of the layer, divided by the bulk stress"], ["dash", "blue", "its mean over the crack, [[$extralength]]/[[$cracklength]] for [[$plasticityfactor]] = 1"], ["line", "red", "weight of the stress at each depth, edge crack in a thick wall"], ["dash", "soft", "mean of the weight"], ["area", "gold", "layer"]],
    caption: () => "Calculation for a bulk stress that is uniform over the depth of the crack. The additional stress does not increase with the depth. The weight is below its mean down to 0.79 of the depth of the crack, and above it from there to the tip. The effect of the layer is therefore at most that of its mean stress over the whole crack. The weight is a handbook formula for an elastic edge crack in a wall much thicker than the crack is deep ([[@tada-2000]])."
  });

  Book.figure("equivalent-depth", {
    alt: "Stress intensity factor of a crack through a strong layer relative to that of the bulk stress alone: the bound and the value for an edge crack", height: 420,
    controls: { M: { label: "Stress of the layer over that of the bulk [[$layerratio]]", min: 1, max: 4, step: 0.1, value: 2.7 }, V: { label: "Factor for plasticity [[$plasticityfactor]]", min: 0, max: 1, step: 0.05, value: 1 } },
    draw({ M, V }, g) {
      const a = g.axes({ x: { from: 1, to: 8, ticks: Book.ticks(1, 2, 3, 4, 5, 6, 7, 8), label: "depth of the crack [[$cracklength]]/[[$layerdepth]]" }, y: { from: 0, to: 4.2, ticks: Book.ticks(0, 1, 2, 3, 4), label: "[[$K]]/[[$K]] of the bulk stress" } });
      a.across(1, { colour: "soft" }); a.line(grid(0, 1, 90).map(u => 1 + 7 * u ** 3).map(x => [x, 1 + V * (M - 1) * share(1 / x)]), { colour: "blue", width: 3 }); a.curve(x => 1 + V * (M - 1) / x, { colour: "red", width: 2.5 });
    },
    legend: () => [["line", "red", "bound 1 + [[$extralength]]/[[$cracklength]]"], ["line", "blue", "edge crack in a thick elastic wall"], ["dash", "soft", "bulk stress alone"]],
    values: ({ M, V }) => [[num(V * (M - 1), 2), "[[$extralength]]/[[$layerdepth]]"], [num((2 + V * (M - 1)) ** 2 / 2, 1), "[[$equivalentdepth]]/[[$layerdepth]] for a crack twice as deep as the layer"]],
    caption: () => "Calculation for a sharp layer that the crack has penetrated, uniform bulk stress over the depth of the crack. The bound holds if the weight meets the condition of the theorem. The blue curve is the integral of the handbook weight for an elastic edge crack ([[@tada-2000]])."
  });

  Book.figure("assessment-diagram", {
    alt: "Failure assessment diagram with the path of a crack that grows through the wall of a tube", height: 450,
    controls: { stress: { label: "Stress [[$sigma]] in MPa", min: 40, max: 170, step: 5, value: 100 }, wall: { label: "Thickness of the wall [[$wall]] in mm", min: 2, max: 60, step: 1, value: 40 }, j: { label: "Toughness [[$toughness]] in MPa√m", min: 30, max: 300, step: 5, value: 50 }, M: { label: "Stress of the layer over that of the bulk [[$layerratio]]", min: 1, max: 4, step: 0.1, value: 2.7 } },
    draw({ stress, wall, j, M }, g) {
      const d = { wall, stress, tough: j, extra: 0 }, e = { ...d, extra: (M - 1) * 0.2 }, a = g.axes({ x: { from: 0, to: 1.4, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1, 1.2, 1.4), label: "load ratio [[$loadratio]]" }, y: { from: 0, to: 1.2, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1, 1.2), label: "toughness ratio [[$toughnessratio]]" } });
      a.area([[0, 0], ...grid(0, 1, 60).map(l => [l, curve(l)]), [1, 0]], { colour: "gold", fade: 0.13 }); a.line([...grid(0, 1, 60).map(l => [l, curve(l)]), [1, 0]], { colour: "ink", width: 2.5 });
      const path = q => grid(0.2, 0.8 * wall, 160).map(x => assess(x, q)).filter(p => p[0] <= 1.4 && p[1] <= 1.2), far = critical(e, 0.2), own = critical(d, 0.2);
      a.line(path(d), { colour: "blue", dash: true }); a.line(path(e), { colour: "red", width: 3 }); for (const [x, q, c] of [[own, d, "blue"], [far, e, "red"]]) if (x > 0.2) { const p = assess(x, q); a.point(Math.min(1, p[0]), p[1], { colour: c, open: c === "blue" }); }
    },
    legend: ({ stress, wall, j, M }) => [["line", "ink", "assessment curve, ended at [[$loadratio]] = 1"], ["line", "red", "crack from 0.2 mm to 0.8 of the wall, with the depth [[$equivalentdepth]] and the force of the layer"], ["dash", "blue", "the same crack without a layer"], ...(critical({ wall, stress, tough: j, extra: (M - 1) * 0.2 }, 0.2) > 0.2 ? [["dot", "red", "critical depth calculated with [[$equivalentdepth]]"]] : []), ...(critical({ wall, stress, tough: j, extra: 0 }, 0.2) > 0.2 ? [["open", "blue", "critical depth without a layer"]] : []), ["area", "gold", "acceptable states"]],
    values({ stress, wall, j, M }) { const show = extra => { const x = critical({ wall, stress, tough: j, extra }, 0.2); return Number.isNaN(x) ? `over ${num(0.8 * wall, 1)} mm` : x <= 0.2 ? "0.2 mm or less" : `${num(Math.floor(x * 100) / 100, 2)} mm`; }; return [[show((M - 1) * 0.2), "critical depth with the layer, calculated with [[$equivalentdepth]]"], [show(0), "critical depth without a layer"]]; },
    caption: () => "Calculation in the page: tube with an inner radius of ten times the wall, crack ten times as long as deep with the factor [[$geometryfactor]] of a published table ([[@zerbst-2007]], Table 5.1), sharp layer of 0.2 mm, [[$plasticityfactor]] = 1, proof stress of the bulk 189 MPa, uniform stress, no residual or thermal stress. Limit load of a wall that cannot rotate at the crack. The load is that of the wall before the crack: the bulk stress times the thickness and, with the layer, the force of the additional stress. The curve is the standard one of the procedure, Option 1B."
  });

  Book.figure("arrest", {
    alt: "Stress intensity factor of a crack that runs through a brittle layer into the bulk, relative to its value at the edge of the layer", height: 420,
    controls: { M: { label: "Stress of the layer over that of the bulk [[$layerratio]]", min: 1, max: 4, step: 0.1, value: 2.7 }, k: { label: "Arrest toughness of the bulk over the value needed at the edge", min: 0.6, max: 1.4, step: 0.01, value: 1.1 }, b: { label: "Depth at which the crack becomes unstable, over [[$layerdepth]]", min: 0.1, max: 0.95, step: 0.05, value: 0.5 } },
    draw({ M, k, b }, g) {
      const a = g.axes({ x: { from: 0, to: 10, ticks: Book.ticks(0, 1, 2, 4, 6, 8, 10), label: "depth of the crack [[$cracklength]]/[[$layerdepth]]" }, y: { from: 0, to: 1.8, ticks: Book.ticks(0, 0.5, 1, 1.5), label: "[[$K]], relative to the edge of the layer" } });
      a.area([[0, 0], [1, 0], [1, 1.8], [0, 1.8]], { colour: "gold", fade: 0.25 }); a.line([[1, k], [10, k]], { colour: "red", dash: true, width: 2.5 }); const path = (from, to) => grid(Math.sqrt(from), Math.sqrt(to), 150).map(y => [y * y, pass(y * y, M)]).filter(p => p[1] <= 1.8); a.line(path(0, 10), { colour: "blue", width: 3 });
      const stop = arrested(M, k); a.line(path(b, 1), { colour: "violet", width: 7, fade: 0.45 }); if (stop !== 1) a.line(path(1, stop || 10), { colour: "violet", width: 5, dash: "9 7" }); if (stop) a.point(stop, pass(stop, M), { colour: "violet" }); a.point(b, pass(b, M), { colour: "violet", open: true });
    },
    legend: ({ M, k }) => [["line", "blue", "[[$K]] within the layer, and its bound beyond the layer"], ["dash", "red", "arrest toughness of the bulk divided by [[$dynamicfactor]]"], ["thick", "violet", "unstable growth"], ["open", "violet", "start of the unstable growth"], ...(arrested(M, k) === 1 ? [] : [["dash", "violet", "unstable growth not excluded"]]), ...(arrested(M, k) ? [["dot", "violet", "arrest at this depth at the latest"]] : []), ["area", "gold", "layer"]],
    values({ M, k }) { const stop = arrested(M, k); return [[stop === 1 ? "at the edge of the layer" : stop ? `${num(stop, 2)} layer depths` : "no arrest shown", "depth of the arrest at the latest"], ...(M >= 2 ? [[num((M - 1) ** 2, 2), "layer depths up to which [[$K]] is at most its value at the edge"]] : [])]; },
    caption: () => "Calculation for a sharp layer, a uniform bulk stress, a constant geometry factor [[$geometryfactor]] and [[$plasticityfactor]] = 1. No arrest toughness of the layer is assumed: the crack is taken to run through it. Beyond the layer the line is the bound, which holds if the weight meets the condition of the theorem. The actual [[$K]] can be lower. The crack may then stop at a smaller depth than shown, or stop although no arrest is shown."
  });
}
