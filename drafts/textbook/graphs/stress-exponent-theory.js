// Graphs of [[stress-exponent]], theory: stress-exponent, scaling-law, sum-rule, temperature-test, forms-of-law
{
  const num = Book.num, { GAS: RG } = Book.data("constants"), { log, exp, sqrt, sin, cos, sinh, cosh, PI } = Math;
  const slope = (f, x, h = 1e-4) => (f(x + h) - f(x - h)) / (2 * h);
  const many = v => v < 10 ? num(v, 1) : v < 1e4 ? num(v, 0).replace(/\B(?=(\d{3})+$)/g, ",") : (e => `${num(v / 10 ** e, 1)} · 10^{${e}}`)(Math.floor(Math.log10(v)));
  const small = v => v >= 0.001 ? num(v, 3) : (e => `${num(v / 10 ** e, 1)} · 10^{−${-e}}`)(Math.floor(Math.log10(v) + 1e-9));
  const tee = (x, y, sign, c = "var(--blue)") => `<path d="M${(x - 7).toFixed(1)} ${(y + 5).toFixed(1)}h14M${x.toFixed(1)} ${(y + 5).toFixed(1)}v-13"${sign < 0 ? ` transform="rotate(180 ${x.toFixed(1)} ${y.toFixed(1)})"` : ""} stroke="${c}" stroke-width="2.5" fill="none"/>`;

  // ---------------------------------------------------------------- chapter page
  Book.figure("exponent-argument", {
    alt: "Line of argument from the classical exponent to the test with two stresses", height: 506,
    draw(_, g) {
      const w = Math.min(g.width, 760), wide = w > 560, H = 52, gap = 24;
      const rows = [
        ["blue", "No strength and no length: [[$n]] = [[$velocitypower]] + 2", wide ? "[[$velocitypower]]: power of the force in the velocity law. [[$velocitypower]] = 1 gives [[$n]] = 3" : "[[$velocitypower]] = 1 for a velocity ∝ force: [[$n]] = 3"],
        ["red", "Type 316H, heat C: [[$n]] = 10.7 ± 0.9", wide ? "minimum creep rates at 550 and 600 °C, 216 to 300 MPa" : "550 and 600 °C, 216 to 300 MPa"],
        ["blue", "A strength [[$strength]] or a length [[$l]] is necessary", wide ? "sum rule for [[$velocitypower]] = 1: Σ [[$lengtheffect]]_{i} − Σ [[$strengtheffect]]_{j} = [[$n]] − 3" : "Σ [[$lengtheffect]]_{i} − Σ [[$strengtheffect]]_{j} = [[$n]] − 3 for [[$velocitypower]] = 1"],
        ["blue", "One strength [[$strength]]([[$T]]): [[$Q]] − [[$QD]] = [[$strengthdrop]] ([[$n]] − [[$baseexponent]])", wide ? "test of a strength by temperature, but [[$QD]] and [[$baseexponent]] have to be known" : "[[$QD]] and [[$baseexponent]] have to be known"],
        ["blue", "Two stresses: Δ[[$Q]]/Δ[[$n]] = [[$strengthdrop]], or ≤ [[$strengthdrop]] if Δ[[$n]] > 0", wide ? "[[$QD]], [[$baseexponent]] and the form of the law cancel. Exception: a strength that decreases with time" : "[[$QD]] and [[$baseexponent]] cancel"],
        ["red", "Grade 91 tubes: Δ[[$Q]]/Δ[[$n]] = 47 kJ/mol", wide ? "575 to 675 °C, 95 % range 40 to 55 kJ/mol. The modulus has [[$modulusdrop]] = 6.0 kJ/mol" : "modulus: [[$modulusdrop]] = 6.0 kJ/mol"],
        ["violet", "Open: which strength or process", wide ? "not identified, and the value of [[$n]] is not derived" : "the value of [[$n]] is not derived"]];
      rows.forEach(([c, a, b], i) => {
        const y = 4 + i * (H + gap / 1.3);
        g.raw(`<rect x="1" y="${y}" width="${w - 2}" height="${H}" fill="var(--wash)"/><rect x="1" y="${y}" width="7" height="${H}" fill="var(--${c})"/>`);
        g.text(20, y + 21, a, { halo: false }); g.text(20, y + 41, b, { halo: false, soft: true });
        if (i) g.arrow(36, y - gap / 1.3 + 1, 36, y - 1, { colour: "soft", width: 2, head: 6 });
      });
    },
    legend: () => [["thick", "blue", "statement proved in Lean under the conditions on the subpages"], ["thick", "red", "result of tests"], ["thick", "violet", "open question"]],
    caption: () => "Line of argument of the chapter. [[$n]]: stress exponent, [[$Q]]: apparent activation energy, [[$QD]]: activation energy of the rate-controlling process, [[$baseexponent]]: exponent without obstacles, [[$strengthdrop]]: temperature dependence of a strength, [[$lengtheffect]]_{i} and [[$strengtheffect]]_{j}: sensitivities of the creep rate to the lengths and strengths, Δ: difference between two stresses. Every step holds under conditions, which are given in the table of results and on the subpages. Whether a steel meets the conditions of the scaling law is not known."
  });

  const SIM = () => Book.data("stress-exponent-theory-simulation");
  Book.figure("exponent-simulation", {
    alt: "Simulated creep rate divided by the cube of the stress against the ratio of stress and strength", height: 400,
    controls: { i: { label: "Interval of [[$sigma]]/[[$strength]] in which the exponent is evaluated", min: 1, max: 12, step: 1, value: 6, show: (i, v) => { const p = SIM().sets[0].points; return `${p[i - 1][0]} to ${p[i][0]}`; } } },
    choices: { S: { label: "Reduction factor of the mobility", options: [["100", "[[$slowdown]] = 100"], ["1000", "[[$slowdown]] = 1,000"]], value: "100" } },
    draw({ S, i }, g) {
      const a = g.axes({ x: { from: 0.27, to: 2.2, log: true, ticks: Book.ticks(0.3, 0.5, 0.7, 1, 1.5, 2), label: "stress / characteristic strength, [[$sigma]]/[[$strength]]" }, y: { from: 4e-4, to: 2, log: true, ticks: Book.decades(-3, 0), label: "creep rate / stress cubed, [[$rate]]/[[$sigma]]^{3}" } });
      const sets = SIM().sets.filter(s => s.S === +S), c = { 15: "blue", 22: "gold", 30: "violet" };
      a.up(1, { colour: "soft" }); a.label(1, 6e-4, "[[$sigma]] = [[$strength]]", { dx: 7 }); a.across(SIM().free[1][1], { colour: "ink", width: 2 });
      for (const s of sets) { a.line(s.points, { colour: c[s.L], width: 1.8 }); s.points.forEach(p => a.point(p[0], p[1], { colour: c[s.L], size: 4.5, title: `σ/s = ${p[0]}: ${p[1]} ± ${p[2]}` })); }
      const p = sets[0].points; a.line([p[i - 1], p[i]], { colour: "red", width: 6 });
    },
    legend: ({ S }) => [["dash", "ink", "free dislocations without a strength: [[$rate]] ∝ [[$sigma]]^{3}"], ["dot", "blue", "one strength [[$strength]], cell side [[$cell]] = 15"], ["dot", "gold", "the same, [[$cell]] = 22"], ...(S === "100" ? [["dot", "violet", "the same, [[$cell]] = 30"]] : []), ["thick", "red", "selected interval, [[$cell]] = 15"]],
    values: ({ S, i }) => {
      const s = SIM().sets.find(s => s.S === +S && s.L === 15).points, n = (a, b) => 3 + log(b[1] / a[1]) / log(b[0] / a[0]);
      return [[num(n(s[i - 1], s[i]), 1), "exponent [[$n]] in the selected interval, [[$cell]] = 15"], [num(n(s[0], s[10]), 1), "mean exponent from [[$sigma]]/[[$strength]] = 0.3 to 1, [[$cell]] = 15"]];
    },
    caption: ({ S }) => `Calculation with a two-dimensional simulation of edge dislocations, not a measurement. The creep rate is given in the units of the simulation. Below the strength [[$strength]] the mobility is smaller by the factor [[$slowdown]] = ${S === "100" ? "100" : "1,000"}. [[$cell]] is given in units of [[$G]] [[$burgers]]/[2π(1 − [[$nu]]) [[$sigma]]], and all lengths of the simulation are prescribed in proportion to 1/[[$sigma]]. The position of the steep range and the exponents in it depend on [[$cell]] and are not converged. Data: stress-exponent/data/two_speeds.csv and creep-exponent/results/no-friction.json.`
  });

  // ---------------------------------------------------------------- scaling law
  const places = [[0.16, 0.2, 1], [0.52, 0.12, -1], [0.83, 0.3, 1], [0.34, 0.47, -1], [0.68, 0.55, 1], [0.13, 0.72, 1], [0.48, 0.83, -1], [0.86, 0.85, -1]], SIDE = 9;
  const field = (x, y) => { const q = x * x + y * y; return q ? x * (x * x - y * y) / (q * q) : 0; };
  const speeds = (side, stress, modulus = 1) => places.map(([x, y, s]) => { // glide velocity in units of M b, lengths in units of G b/(2π(1-ν)) per unit of stress
    let f = s * stress; for (const [u, v, r] of places) for (let i = -3; i <= 3; i++) for (let j = -3; j <= 3; j++) f += s * r * modulus * field((x - u - i) * side, (y - v - j) * side); return f;
  });
  const climb = (x, y) => { const q = x * x + y * y; return q ? y * (3 * x * x + y * y) / (q * q) : 0; };
  Book.figure("scaling-copy", {
    alt: "An arrangement of dislocations and a copy reduced by the factor c, with velocities c times as high", height: w => Math.min((w - 34) / 2, 350) + 92,
    controls: { c: { label: "Scale factor [[$scale]]", min: 1, max: 2, step: 0.1, value: 1.6 } },
    choices: { p: { label: "Particles", options: [["no", "No further length"], ["yes", "With particles at the spacing [[$l]]"]], value: "no" } },
    draw({ c, p }, g) {
      const a = Math.min((g.width - 34) / 2, 350), x0 = [(g.width - 34) / 2 - a, (g.width + 34) / 2], top = 50, unit = a > 250 ? 24 : 13;
      [[1, x0[0]], [c, x0[1]]].forEach(([k, left], n) => {
        const side = a / k, l = left + (a - side) / 2, t = top + (a - side) / 2, v = speeds(SIDE / k, k);
        g.raw(`<rect x="${l}" y="${t}" width="${side}" height="${side}" fill="var(--wash)" stroke="var(--ink)"/>`);
        if (p === "yes") for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) g.raw(`<circle cx="${(l + side * (i + 0.5) / 4).toFixed(1)}" cy="${(t + side * (j + 0.5) / 4).toFixed(1)}" r="3.2" fill="var(--gold)"/>`);
        places.forEach(([x, y, s], i) => { const X = l + x * side, Y = t + y * side, d = Math.sign(v[i]); g.arrow(X + d * 8, Y, X + d * 8 + v[i] * unit, Y, { colour: "soft", width: 1.8, head: 5 }); g.raw(tee(X, Y, s)); });
        g.arrow(left + a / 2 - 18 * k, 30, left + a / 2 + 18 * k, 30, { colour: "red", width: 2.5 });
        g.text(left + a / 2, 17, n ? `stress [[$scale]][[$sigma]] = ${num(c, 1)} [[$sigma]]` : "stress [[$sigma]]", { at: "middle" });
        const b = top + a + 16; g.raw(`<path d="M${l} ${b}h${side}M${l} ${b - 4}v8M${l + side} ${b - 4}v8" stroke="var(--ink)" fill="none"/>`);
        g.text(left + a / 2, b + 20, n ? "side [[$cell]]/[[$scale]]" : "side [[$cell]]", { at: "middle" });
      });
    },
    legend: ({ p }) => [["tee", "blue", "edge dislocation, seen along its line. Turned by 180°: opposite sign"], ["arrow", "soft", "velocity *v*_{i} from the force of the stress and of all neighbours"], ["arrow", "red", "applied stress"], ...(p === "yes" ? [["dot", "gold", "particle: spacing [[$l]] on the left, [[$l]]/[[$scale]] on the right"]] : [])],
    values: ({ c }) => { const u = speeds(SIDE, 1), v = speeds(SIDE / c, c), r = v.map((x, i) => x / u[i]); return [[num(Math.min(...r), 2) + (Math.max(...r) - Math.min(...r) > 0.005 ? " to " + num(Math.max(...r), 2) : ""), "velocity on the right / velocity on the left, for every dislocation"], [num(c * c, 2), "density on the right / density on the left, [[$scale]]^{2}"], [num(c ** 3, 2), "creep rate on the right / creep rate on the left, [[$scale]]^{3}"]]; },
    caption: ({ p }) => "Calculated velocities for a velocity proportional to the force ([[$velocitypower]] = 1) and glide in the horizontal direction, with the elastic field of equation [[:e2]] and seven by seven copies of the cell. Example arrangement." + (p === "yes" ? " The particles of a given steel have a fixed spacing. The picture on the right therefore belongs to another material, whose spacing is smaller by the factor [[$scale]]." : "")
  });

  // A cell with its dislocations and their velocities
  function cell(g, left, top, side, list, v, unit) {
    g.raw(`<rect x="${left.toFixed(1)}" y="${top.toFixed(1)}" width="${side.toFixed(1)}" height="${side.toFixed(1)}" fill="var(--wash)" stroke="var(--ink)"/>`);
    list.forEach(([x, y, s], i) => { const X = left + x * side, Y = top + y * side, d = Math.sign(v[i]); g.arrow(X + d * 8, Y, X + d * 8 + v[i] * unit, Y, { colour: "soft", width: 1.8, head: 5 }); g.raw(tee(X, Y, s)); });
  }
  const measure = (g, x, y, side, text) => { g.raw(`<path d="M${x.toFixed(1)} ${y}h${side.toFixed(1)}M${x.toFixed(1)} ${y - 4}v8M${(x + side).toFixed(1)} ${y - 4}v8" stroke="var(--ink)" fill="none"/>`); g.text(x + side / 2, y + 20, text, { at: "middle" }); };

  const LENGTH = `[[$cell]] = ${SIDE} [[$G]][[$burgers]]/[2π(1 − [[$nu]])[[$sigma]]]`; // side of the cell in the pictures
  const ONE = 4, OTHER = 3; // the dislocation i whose forces are drawn, and its neighbour j
  const neighbours = () => { // force of all others on dislocation i in units of b σ, with y upwards
    const [x, y, s] = places[ONE], f = [0, 0]; for (const [u, v, r] of places) for (let i = -3; i <= 3; i++) for (let j = -3; j <= 3; j++) { const q = [(x - u - i) * SIDE, (v + j - y) * SIDE]; f[0] += s * r * field(...q); f[1] += s * r * climb(...q); } return f;
  };
  Book.figure("scaling-force", {
    alt: "Forces on one dislocation of a cell, and the elastic force around a dislocation at two distances", height: w => w < 600 ? 690 : 372,
    draw(_, g) {
      const small = g.width < 600, a = small ? 280 : 300, left = small ? (g.width - a) / 2 : Math.max(20, g.width / 4 - a / 2), top = 32, unit = 56;
      g.text(left + a / 2, 15, "Cell and forces on dislocation *i*", { at: "middle", bold: true });
      g.raw(`<rect x="${left}" y="${top}" width="${a}" height="${a}" fill="var(--wash)" stroke="var(--ink)"/>`);
      const at = i => [left + places[i][0] * a, top + places[i][1] * a], [X, Y] = at(ONE), [U, V] = at(OTHER), f = neighbours();
      g.raw(`<path d="M${U} ${V}H${X}V${Y}" fill="none" stroke="var(--ink)" stroke-dasharray="3 3"/><path d="M${U} ${V}L${X} ${Y}" stroke="var(--ink)"/>`);
      g.text((U + X) / 2, V - 7, "*x*", { at: "middle" }); g.text(X + 8, (V + Y) / 2 + 2, "*y*");
      g.arrow(X, Y, X + unit, Y, { colour: "red", width: 2.8 }); g.arrow(X, Y, X + f[0] * unit, Y - f[1] * unit, { colour: "gold", width: 2.8 }); g.arrow(X, Y, X + (1 + f[0]) * unit, Y - f[1] * unit, { colour: "ink", width: 2.8 });
      places.forEach(([, , s], i) => g.raw(tee(...at(i), s, i === ONE ? "var(--red)" : "var(--blue)")));
      g.text(X - 10, Y + 17, "*i*", { at: "end", bold: true }); g.text(U - 12, V + 16, "*j*", { at: "end", bold: true });
      measure(g, left, top + a + 14, a, "side [[$cell]]");
      const cx = small ? g.width / 2 : g.width * 0.75, cy = small ? top + a + 220 : top + a / 2 + 6, R = 58, arrow = 34;
      g.text(cx, small ? top + a + 66 : 15, "Elastic force of one dislocation", { at: "middle", bold: true });
      for (const k of [1, 2]) {
        g.raw(`<circle cx="${cx}" cy="${cy}" r="${R * k}" fill="none" stroke="var(--soft)" stroke-dasharray="2 4"/>`);
        for (let i = 0; i < 12; i++) { const t = PI * i / 6, x = k * cos(t), y = k * sin(t), q = [cx + R * x, cy - R * y]; g.arrow(...q, q[0] + arrow * field(x, y), q[1] - arrow * climb(x, y), { colour: k === 1 ? "blue" : "violet", width: 2, head: 6 }); }
      }
      g.raw(tee(cx, cy, 1));
    },
    legend: () => [["tee", "blue", "edge dislocation, seen along its line. Turned by 180°: opposite sign"], ["tee", "red", "dislocation *i*"], ["arrow", "red", "force of the applied stress on *i*, [[$burgers]] [[$sigma]]"], ["arrow", "gold", "force of all other dislocations on *i*, the sum in equation [[:e1]]"], ["arrow", "ink", "total force on *i*. Its components drive glide (horizontal) and climb (vertical)"], ["line", "ink", "distance between *i* and *j*, with its components *x* and *y* (dashed)"], ["arrow", "blue", "elastic force of one dislocation at the distance [[$separation]] (inner circle), equation [[:e2]]"], ["arrow", "violet", "the same at the distance 2[[$separation]] (outer circle): same directions, half the magnitude"]],
    caption: () => `Calculated from equations [[:e1]] and [[:e2]] for the example arrangement of the figure above and a side ${LENGTH}, with seven by seven copies of the cell. The lengths of the arrows are in proportion to the forces within each picture. *x* and *y* are the components of the distance between *i* and *j*. The elastic force of one dislocation is drawn for a second one of the same sign. Its direction does not depend on the distance, and its magnitude decreases as 1/[[$separation]]. The field contains no length with which the distance could be compared.`
  });

  // The upper part of the crystal is displaced by b where the glide plane has slipped. Places are parts of the side of the cell.
  const behind = u => x => x < u - 1e-9 || u === 1; // a dislocation ⊥ that came from the side x = 0 to u
  const EVENT = { pair: [[0.25, 1], [0.75, -1]], before: x => x < 0.25 || x > 0.75, after: () => true }; // ⊥ came from the side x = 0 and ⊤ from the side x = 1. They annihilate
  Book.figure("scaling-strain", {
    alt: "Slip of a crystal by the motion of one dislocation and by the annihilation of two", height: w => w < 600 ? 590 : 318,
    controls: { u: { label: "Displacement of the dislocation as a part of the side, Δ*x*_{i}/[[$cell]]", min: 0, max: 1, step: 0.05, value: 0.6 } },
    choices: { e: { label: "Event", options: [["after", "after the annihilation"], ["before", "before the annihilation"]], value: "after" } },
    draw({ u, e }, g) {
      const small = g.width < 600, a = small ? 210 : 220, b = 9, top = 34, lines = 11;
      const block = (left, top, title, slipped, more) => { // upper part is shifted by b where the plane has slipped
        const mid = top + a / 2, X = x => left + x * a; g.text(left + a / 2, top - 18, title, { at: "middle", bold: true });
        g.raw(`<path d="M${left} ${top + a}V${mid}H${X(0) + (slipped(0) ? b : 0)}V${top}H${X(1) + (slipped(1) ? b : 0)}V${mid}H${X(1)}V${top + a}Z" fill="var(--wash)"/>`);
        for (let i = 0; i <= lines; i++) { const x = i / lines, d = slipped(x) ? b : 0; g.raw(`<path d="M${X(x).toFixed(1)} ${top + a}V${mid}M${(X(x) + d).toFixed(1)} ${mid}V${top}" stroke="var(--soft)" stroke-width="1.3"/>`); }
        g.raw(`<path d="M${left - 4} ${mid}h${a + b + 8}" stroke="var(--ink)" stroke-width="1"/>`); more(X, mid); measure(g, left, top + a + 14, a, "side [[$cell]]");
      };
      const plane = (X, y, p, q, c) => g.raw(`<path d="M${X(p)} ${y}H${X(q)}" stroke="var(--${c})" stroke-width="4"/>`);
      const x1 = small ? (g.width - a) / 2 : g.width / 4 - a / 2, x2 = small ? x1 : g.width * 0.75 - a / 2, y2 = small ? top + a + 84 : top;
      block(x1, top, "Motion of one dislocation", behind(u), (X, y) => {
        if (u) plane(X, y, 0, u, "red"); g.raw(tee(X(u), y - 3, 1)); if (u > 0.2) { g.arrow(X(0), y + 24, X(u), y + 24, { colour: "red" }); g.text(X(u / 2), y + 44, "Δ*x*_{i}", { at: "middle" }); }
      });
      const [[p], [q]] = EVENT.pair;
      block(x2, y2, e === "after" ? "After two dislocations annihilate" : "Before two dislocations annihilate", EVENT[e], (X, y) => {
        plane(X, y, 0, p, "gold"); plane(X, y, q, 1, "gold"); plane(X, y, p, q, "red"); for (const [x, sign] of EVENT.pair) g.raw(tee(X(x), y - 3 * sign, sign, "var(--violet)"));
        g.raw(`<path d="M${X(p)} ${y + 24}H${X(q)}M${X(p)} ${y + 19}v10M${X(q)} ${y + 19}v10" stroke="var(--red)" stroke-width="2" fill="none"/>`); g.text(X((p + q) / 2), y + 44, "*d*_{ev}", { at: "middle" });
      });
    },
    legend: ({ u, e }) => [["tee", "blue", "dislocation after the displacement Δ*x*_{i} from the left side of the cell"], ["tee", "violet", e === "after" ? "places that the two dislocations of opposite sign had before. No dislocation is left" : "two dislocations of opposite sign"], ["line", "red", `part of the glide plane that slips by the Burgers vector [[$burgers]] ${u ? "during the displacement Δ*x*_{i}, and in the event" : "in the event"}${e === "after" ? "" : ", here not yet slipped between the two dislocations"}`], ["line", "gold", "part that had slipped before, when the two dislocations moved to these places"], ["line", "soft", "lines of the crystal, straight before any slip. A step at the glide plane is [[$burgers]]"]],
    values: ({ u }) => [[`${num(u, 2)} [[$burgers]]/[[$cell]]`, "contribution [[$burgers]] Δ*x*_{i}/[[$cell]]^{2} of the motion to the creep strain"], [`${num(EVENT.pair[1][0] - EVENT.pair[0][0], 2)} [[$burgers]]/[[$cell]]`, "contribution [[$burgers]] *d*_{ev}/[[$cell]]^{2} of the event, for *d*_{ev} = [[$cell]]/2"]],
    caption: () => "Sketch of the two sums in equation [[:e3]], not to scale: in a real cell [[$burgers]] is far smaller than [[$cell]], and the distance *d*_{ev} of an annihilation is also far smaller than [[$cell]]. A dislocation that has crossed the whole cell has displaced the upper part against the lower part by [[$burgers]], and contributes the strain [[$burgers]]/[[$cell]]. On a shorter path it contributes the corresponding part. After the annihilation the upper part is displaced by [[$burgers]] over the whole side. The event contributes the slip between the two dislocations. The slip on the outer parts is the contribution of their motion."
  });

  Book.figure("scaling-density", {
    alt: "A cell at the stress sigma and a cell of the same size at twice the stress with four reduced copies", height: w => w < 600 ? 2 * (Math.min(w - 50, 300) + 92) : Math.min((w - 34) / 2, 330) + 88,
    draw(_, g) {
      const small = g.width < 600, a = small ? Math.min(g.width - 50, 300) : Math.min((g.width - 34) / 2, 330), x0 = (small ? g.width : g.width - 34) / 2 - (small ? a / 2 : a), x1 = small ? x0 : (g.width + 34) / 2, top = 46, next = small ? top + a + 92 : top, unit = small ? 14 : 20;
      const four = [0, 1].flatMap(i => [0, 1].flatMap(j => places.map(([x, y, s]) => [(x + i) / 2, (y + j) / 2, s]))), fast = speeds(SIDE / 2, 2);
      cell(g, x0, top, a, places, speeds(SIDE, 1), unit); cell(g, x1, next, a, four, [...fast, ...fast, ...fast, ...fast], unit);
      g.raw(`<path d="M${x1 + a / 2} ${next}v${a}M${x1} ${next + a / 2}h${a}" stroke="var(--ink)" stroke-dasharray="4 4"/>`);
      [["stress [[$sigma]]", x0, 1, top], ["stress 2[[$sigma]]", x1, 2, next]].forEach(([t, x, k, y]) => { g.text(x + a / 2, y - 31, t, { at: "middle" }); g.arrow(x + a / 2 - 18 * k, y - 16, x + a / 2 + 18 * k, y - 16, { colour: "red", width: 2.5 }); measure(g, x, y + a + 14, a, "side [[$cell]]"); });
    },
    legend: () => [["tee", "blue", "edge dislocation, seen along its line"], ["arrow", "soft", "glide velocity *v*_{i}, in proportion to the force component along the glide plane"], ["arrow", "red", "applied stress"], ["dash", "ink", "sides of the four reduced copies"]],
    values: () => [["4 = 2^{2}", "times as many dislocations in the same area"], ["2 = 2^{[[$velocitypower]]}", "times the velocity, for [[$velocitypower]] = 1"], ["8 = 2^{[[$velocitypower]]+2}", "times the creep rate: exponent [[$n]] = [[$velocitypower]] + 2 = 3"]],
    caption: () => `Origin of the exponent [[$velocitypower]] + 2, for the scale factor [[$scale]] = 2 and a material without a length or a strength. Velocities calculated as in the first figure of this page, for the side ${LENGTH} with the stress [[$sigma]] of the first cell. The same area contains four reduced copies of the cell. In equation [[:e3]] the number of dislocations contributes the factor 2^{2} and their velocity the factor 2^{[[$velocitypower]]}.`
  });

  Book.figure("form-conditions", {
    alt: "Three cells with dislocations: the given one, one with reduced lengths and twice the stress, and one of the same size with twice the stress and twice the modulus", height: w => w < 600 ? 836 : (w - 48) / 3 * 0.9 + 92,
    draw(_, g) {
      const small = g.width < 600, a = small ? 224 : (g.width - 48) / 3 * 0.9, edge = 20 + a / 2, wide = g.width / 2 - edge, unit = small ? 11 : 13, states = [["given state", a, 1, speeds(SIDE, 1)], ["condition (a)", a / 2, 2, speeds(SIDE / 2, 2)], ["condition (b)", a, 2, speeds(SIDE, 2, 2)]];
      let below = 46;
      states.forEach(([name, side, k, v], i) => {
        const mid = small ? g.width / 2 : edge + i * wide, x = mid - side / 2, y = small ? below : 46 + (a - side) / 2, head = small ? y : 46; below += side + 92;
        cell(g, x, y, side, places, v, unit); g.text(mid, head - 31, name, { at: "middle", bold: true }); g.arrow(mid - 15 * k, y - 15, mid + 15 * k, y - 15, { colour: "red", width: 2.5 }); measure(g, x, y + side + 14, side, i === 1 ? "[[$cell]]/2" : "[[$cell]]");
      });
    },
    legend: () => [["tee", "blue", "edge dislocation, seen along its line"], ["arrow", "soft", "glide velocity, to the same scale in the three cells"], ["arrow", "red", "applied stress: [[$sigma]] in the first cell, 2[[$sigma]] in the two others"]],
    values: () => [["8 = 2^{[[$velocitypower]]+2}", "(a) creep rate / rate of the given state"], ["2 = 2^{[[$velocitypower]]}", "(b) creep rate / rate of the given state"]],
    caption: () => "The two conditions of the next statement for [[$scale]] = 2 and [[$velocitypower]] = 1, calculated with the forces, the arrangement and the side of the cell in [[scaling-law]]. (a): stress and strengths are doubled at the same modulus, and all lengths are halved. The velocities double, and four cells fit into the area of one. (b): stress, modulus and strengths are doubled, and the arrangement keeps its size. All forces and velocities double, and the number of dislocations per area does not change."
  });

  Book.figure("scaling-history", {
    alt: "Creep strain against time for a history and for its scaled copy", height: 380,
    controls: { c: { label: "Scale factor [[$scale]]", min: 1, max: 2, step: 0.1, value: 1.5 }, t: { label: "Time [[$t]]_{1} of the marked point, [[$t]]_{1}/[[$t]]_{0}", min: 0.5, max: 4, step: 0.1, value: 3 } },
    draw({ c, t }, g) {
      const a = g.axes({ x: { from: 0, to: 4, ticks: Book.ticks(0, 1, 2, 3, 4), label: "time [[$t]] / [[$t]]_{0}" }, y: { from: 0, to: 8, ticks: Book.ticks(0, 2, 4, 6, 8), label: "creep strain [[$strain]] / *ε*_{0}" } }), e = x => 1 - exp(-1.6 * x) + 0.5 * x;
      a.curve(e, { colour: "blue" }); a.curve(x => c * e(c * c * x), { colour: "red" });
      a.curve(x => 1 + 0.5 * x, { colour: "blue", dash: true, width: 1.5 }); a.curve(x => c * (1 + 0.5 * c * c * x), { colour: "red", dash: true, width: 1.5 });
      const p = [t, e(t)], q = [t / c ** 2, c * e(t)]; a.point(...p, { colour: "blue" }); a.point(...q, { colour: "red" });
      if (c > 1.05) g.arrow(a.X(p[0]), a.Y(p[1]) - 8, a.X(q[0]) + 8, a.Y(q[1]), { colour: "soft", width: 1.5, head: 6 });
    },
    legend: () => [["line", "blue", "history at the stress [[$sigma]]: strain [[$strain]]([[$t]])"], ["line", "red", "scaled history at the stress [[$scale]] [[$sigma]]: strain [[$scale]] [[$strain]]([[$scale]]^{2} [[$t]])"], ["dash", "blue", "steady creep rate [[$rate]] at [[$sigma]]"], ["dash", "red", "steady creep rate [[$scale]]^{3} [[$rate]] at [[$scale]] [[$sigma]]"], ["arrow", "soft", "point at [[$t]]_{1} and its image at [[$t]]_{1}/[[$scale]]^{2}"]],
    values: ({ c }) => [[num(c, 1), "factor on the strain, [[$scale]]"], [num(c * c, 2), "factor by which the time is shorter, [[$scale]]^{[[$velocitypower]]+1} = [[$scale]]^{2}"], [num(c ** 3, 2), "factor on the creep rate, [[$scale]]^{[[$velocitypower]]+2} = [[$scale]]^{3}"]],
    caption: () => "Schematic for [[$velocitypower]] = 1 with the example curve [[$strain]]/*ε*_{0} = 1 − exp(−1.6 [[$t]]/[[$t]]_{0}) + 0.5 [[$t]]/[[$t]]_{0}. [[$t]]_{0} and *ε*_{0} are the units of time and strain."
  });

  Book.figure("scaling-price", {
    alt: "Factor on the creep rate if all lengths are c times as long and all strengths c times as low", height: 380,
    controls: { n: { label: "Stress exponent [[$n]] between [[$sigma]] and [[$scale]] [[$sigma]]", min: 3, max: 18, step: 0.1, value: 10.7 } },
    choices: { m: { label: "Velocity law", options: [["1", "velocity ∝ force, [[$velocitypower]] = 1"], ["0", "thermally activated glide, [[$velocitypower]] = 0"]], value: "1" } },
    draw({ n, m }, g) {
      const a = g.axes({ x: { from: 1, to: 2, ticks: Book.ticks(1, 1.2, 1.4, 1.6, 1.8, 2), label: "scale factor [[$scale]]" }, y: { from: 0.5, to: 1e5, log: true, ticks: Book.decades(0, 5), label: "factor on the creep rate [[$rate]], [[$scale]]^{[[$n]]−[[$velocitypower]]−2}" } });
      a.across(1, { colour: "ink", width: 2 }); a.curve(c => c ** (n - m - 2), { colour: "blue", width: 3 }); a.point(2, 2 ** (n - m - 2), { colour: "blue" });
    },
    legend: ({ n, m }) => [["line", "blue", `factor [[$scale]]^{[[$n]]−[[$velocitypower]]−2} for [[$n]] = ${num(n, 1)}, [[$velocitypower]] = ${m}`], ["dash", "ink", `[[$n]] = [[$velocitypower]] + 2 = ${+m + 2}: lengths and strengths without influence in this combination`], ["dot", "blue", "[[$scale]] = 2: all lengths doubled, all strengths halved"]],
    values: ({ n, m }) => [[many(2 ** n), "creep rate at twice the stress / creep rate, 2^{[[$n]]}"], [many(2 ** (n - m - 2)), "creep rate with all lengths doubled and all strengths halved / creep rate, 2^{[[$n]]−[[$velocitypower]]−2}"]],
    caption: () => "Calculation with statement 3 at constant stress, modulus, Burgers vector and mobility. The factor is an identity for a change of all lengths and all strengths together. It is not the effect of a single length or strength."
  });

  // ---------------------------------------------------------------- sum rule
  Book.figure("sum-plane", {
    alt: "Lines of equal creep rate in the plane of the logarithms of stress and strength", height: 400,
    controls: { p: { label: "Sensitivity to the ratio of stress and strength, [[$ratioeffect]]", min: 0, max: 12, step: 1, value: 4 } },
    draw({ p }, g) {
      const a = g.axes({ x: { from: 0.35, to: 2.9, log: true, ticks: Book.ticks(0.4, 0.6, 1, 1.5, 2.5), label: "stress [[$sigma]]/[[$sigma]]_{0} (logarithmic)" }, y: { from: 0.35, to: 2.9, log: true, ticks: Book.ticks(0.4, 0.6, 1, 1.5, 2.5), label: "strength [[$strength]]/[[$strength]]_{0} (logarithmic)" } });
      const lo = log(0.35), hi = log(2.9);
      for (let k = -40; k <= 40; k += 2) { // ln rate = (3 + p) X - p Y = k
        const X = Y => (k + p * Y) / (3 + p), pts = []; for (let i = 0; i <= 200; i++) { const Y = lo + (hi - lo) * i / 200; if (X(Y) >= lo && X(Y) <= hi) pts.push([exp(X(Y)), exp(Y)]); } a.line(pts, { colour: k ? "blue" : "ink", width: k ? 1.3 : 2.5 });
      }
      const A = [0.5, 0.5], e = (x, y, c, d) => g.arrow(a.X(A[0]), a.Y(A[1]), a.X(A[0] * x), a.Y(A[1] * y), { colour: c, width: 3, head: 10 }), c = 3.6;
      e(c, 1, "ink"); e(1, c, "gold"); e(c, c, "red"); a.point(...A, { colour: "red", size: 7 });
      a.label(A[0] * c, A[1], "[[$scale]] [[$sigma]]", { dx: 8, dy: 5 }); a.label(A[0], A[1] * c, "[[$scale]] [[$strength]]", { dx: -6, dy: -8, at: "middle" }); a.label(A[0] * c, A[1] * c, "[[$scale]] [[$sigma]], [[$scale]] [[$strength]]", { dx: 8, dy: -4 });
    },
    legend: () => [["line", "blue", "line of equal creep rate. From line to line the rate changes by the factor e^{2} = 7.4"], ["line", "ink", "line through [[$sigma]]_{0}, [[$strength]]_{0}"], ["arrow", "ink", "only the stress is multiplied by [[$scale]]: factor [[$scale]]^{[[$n]]}"], ["arrow", "gold", "only the strength is multiplied by [[$scale]]: factor [[$scale]]^{[[$strengtheffect]]}"], ["arrow", "red", "both are multiplied by [[$scale]]: factor [[$scale]]^{3} for every [[$ratioeffect]]"]],
    values: ({ p }) => [[num(3 + p, 0), "stress exponent [[$n]] = 3 + [[$ratioeffect]]"], [num(-p, 0), "sensitivity to the strength [[$strengtheffect]] = −[[$ratioeffect]]"], ["3", "sum [[$n]] + [[$strengtheffect]] = [[$velocitypower]] + 2"]],
    caption: () => "Calculation for [[$rate]] ∝ [[$sigma]]^{3} ([[$sigma]]/[[$strength]])^{[[$ratioeffect]]} with [[$velocitypower]] = 1, no length and one strength [[$strength]]. [[$sigma]]_{0} and [[$strength]]_{0} are reference values. The red arrow crosses the same difference of the creep rate for every [[$ratioeffect]], while the lines turn."
  });

  const TERMS = [["stress", 1, "n", "stress exponent [[$n]]"], ["friction", 1, "q", "sensitivity to the friction stress, [[$strengtheffect]]"], ["cell", -1, "−p₁", "minus the sensitivity to the side of the cell, −[[$lengtheffect]]_{1}"], ["core", -1, "−p₂", "minus that to the annihilation distance, −[[$lengtheffect]]_{2}"], ["width", -1, "−p₃", "minus that to the initial width of a pair, −[[$lengtheffect]]_{3}"], ["path", -1, "−p₄", "minus that to the glide distance between multiplications, −[[$lengtheffect]]_{4}"]];
  Book.figure("sum-balance", {
    alt: "Terms of the sum rule in the simulation, added one after another", height: 400,
    choices: { k: { label: "Case of the simulation", options: [["0", "weak friction"], ["1", "strong friction"], ["2", "weak friction, larger steps"]], value: "0" } },
    draw({ k }, g) {
      const d = Book.data("stress-exponent-theory-sums").rows, a = g.axes({ x: { from: 0, to: 7, ticks: [...TERMS.map((t, i) => [i + 0.5, t[2]]), [6.5, "sum"]], label: "term of the sum rule" }, y: { from: 0, to: 4, ticks: Book.ticks(0, 1, 2, 3, 4), label: "sum of the terms up to this one" } });
      a.across(3, { colour: "ink", width: 2 }); let s = 0;
      const bar = (i, u, v, c) => g.raw(`<rect x="${a.X(i + 0.2).toFixed(1)}" width="${(a.X(0.6) - a.X(0)).toFixed(1)}" y="${a.Y(Math.max(u, v)).toFixed(1)}" height="${Math.max(1.5, Math.abs(a.Y(u) - a.Y(v))).toFixed(1)}" fill="var(--${c})"/>`);
      TERMS.forEach(([name, sign], i) => { const v = sign * d[name][k][0]; bar(i, s, s + v, i ? (v > 0 ? "blue" : "red") : "gold"); s += v; if (i < 5) a.line([[i + 0.8, s], [i + 1.2, s]], { colour: "soft", width: 1.5 }); const h = Math.max(s, s - v); a.label(i + 0.5, Math.abs(h - 3) < 0.25 ? Math.max(h, 3) : h, (v > 0 ? "+" : "") + num(v, 2), { at: "middle", dy: -8 }); });
      const [t, e] = d["stress + friction - lengths"][k]; bar(6, 0, t, "ink"); a.error(6.5, t, e, { colour: "red" }); a.label(6.5, 3, num(t, 2), { at: "middle", dy: -10 });
    },
    legend: () => [...TERMS.map((t, i) => ["thick", i ? "soft" : "gold", `${t[2]}: ${t[3]}`]), ["thick", "blue", "positive term"], ["thick", "red", "negative term"], ["thick", "ink", "sum, with ± one standard error in red"], ["dash", "ink", "[[$velocitypower]] + 2 = 3, value of the sum rule"]],
    values: ({ k }) => { const [t, e] = Book.data("stress-exponent-theory-sums").rows["stress + friction - lengths"][k]; return [[`${num(t, 2)} ± ${num(e, 2)}`, "[[$n]] + [[$strengtheffect]] − [[$lengtheffect]]_{1} − [[$lengtheffect]]_{2} − [[$lengtheffect]]_{3} − [[$lengtheffect]]_{4}"]]; },
    caption: ({ k }) => `Calculation with the dislocation simulation of the draft creep-exponent (sum_rule.py), 64 runs for each value. Each quantity is made ${k === "2" ? "1.5" : "1.25"} times larger and smaller, with all others constant. The sums lie below 3 by 1.0 to 1.6 standard errors. The sensitivities are differences over these finite steps and not derivatives. The program was written to meet the scaling condition, so that the graph is no test of the condition for steel.`
  });

  // ---------------------------------------------------------------- temperature test
  const TK = 850, both = (f, x, T) => { const h = 1e-4, n = (f(x + h, T) - f(x - h, T)) / (2 * h), Q = RG * T * T * (f(x, T + 0.05) - f(x, T - 0.05)) / 0.1; return [n, Q]; };
  const LAWS = { power: ["([[$sigma]]/[[$strength]])^{7}", u => 7 * log(u), [1.2, 2, 3.5]], threshold: ["(1 − [[$strength]]/[[$sigma]])^{3}", u => 3 * log(1 - 1 / u), [1.2, 1.25, 1.3, 1.4, 1.6, 2, 3, 4]], heat: ["sinh([[$sigma]]/[[$strength]])", u => log(sinh(u)), [1, 2, 4, 6, 8, 10, 12, 14]] };
  Book.figure("energy-line", {
    alt: "Apparent activation energy against the stress exponent for one strength and several forms of the creep law", height: 420,
    controls: { th: { label: "Temperature dependence of the strength, [[$strengthdrop]] in kJ/mol", min: 0, max: 50, step: 1, value: 30 }, qd: { label: "Activation energy of the rate-controlling process, [[$QD]] in kJ/mol", min: 250, max: 460, step: 10, value: 280 } },
    choices: { f: { label: "Form of the creep law", options: [["threshold", "threshold: [[$form]] = (1 − [[$strength]]/[[$sigma]])^{3}"], ["heat", "[[$form]] = sinh([[$sigma]]/[[$strength]])"], ["power", "power: [[$form]] = ([[$sigma]]/[[$strength]])^{7}"]], value: "threshold" } },
    draw({ th, qd, f }, g) {
      const a = g.axes({ x: { from: 2, to: 20, ticks: Book.ticks(3, 5, 10, 15, 20), label: "stress exponent [[$n]]" }, y: { from: 200, to: 1400, ticks: Book.ticks(200, 400, 600, 800, 1000, 1200, 1400), label: "apparent activation energy [[$Q]], kJ/mol" } });
      const F = LAWS[f][1], L = (x, T) => -qd / (RG * T) + 3 * x + F(exp(x) / exp(th / RG * (1 / T - 1 / TK)));
      a.across(qd, { colour: "soft" }); a.curve(n => qd + th * (n - 3), { colour: "red", from: 3 });
      a.curve(n => qd + 6 * (n - 3), { colour: "gold", dash: true, from: 3 });
      LAWS[f][2].forEach(u => { const [n, Q] = both(L, log(u), TK); a.point(n, Q, { colour: "blue", title: `σ/s = ${u}: n = ${n.toFixed(1)}, Q = ${Q.toFixed(0)} kJ/mol` }); });
      a.point(3, qd, { colour: "ink", open: true });
    },
    legend: ({ th, f }) => [["dot", "blue", `[[$n]] and [[$Q]] from the numerical derivatives of [[$rate]] ∝ exp(−[[$QD]]/[[$R]][[$T]]) [[$sigma]]^{3} ${LAWS[f][0]} at ${LAWS[f][2].length} values of [[$sigma]]/[[$strength]] (${LAWS[f][2][0]} to ${LAWS[f][2].at(-1)})`], ["line", "red", `[[$Q]] = [[$QD]] + [[$strengthdrop]] ([[$n]] − [[$baseexponent]]) with [[$strengthdrop]] = ${th} kJ/mol`], ["dash", "gold", "the same for a strength proportional to the modulus, [[$modulusdrop]] = 6 kJ/mol"], ["dash", "soft", "[[$QD]]"], ["open", "ink", "[[$n]] = [[$baseexponent]] and [[$Q]] = [[$QD]]: no influence of the strength"]],
    values: ({ th }) => [[num(100 * (1 - exp(th / RG * (1 / (TK + 10) - 1 / TK))), 1) + " %", "decrease of the strength [[$strength]] from 850 to 860 K"]],
    caption: () => "Calculation at [[$T]] = 850 K with [[$baseexponent]] = 3 and ln [[$strength]] = [[$strengthdrop]]/([[$R]][[$T]]) + constant. The form of the law [[$form]] determines where on the line the points lie, and not the line. A power law has one [[$n]] and one [[$Q]] at all stresses, so that all its points coincide. [[$modulusdrop]] = 6 kJ/mol is the value of Grade 91 steel (Table 1 of the draft stress-exponent)."
  });

  Book.figure("weighted-mean", {
    alt: "The ratio of the excess energy and the excess exponent as a weighted mean of two values of theta", height: 210,
    controls: { b: { label: "Sensitivity to the first strength, [[$ratioeffect]]_{1} (with [[$ratioeffect]]_{1} + [[$ratioeffect]]_{2} = 7)", min: 0, max: 7, step: 0.5, value: 5 } },
    draw({ b }, g) {
      const l = 26, r = g.width - 26, X = t => l + (r - l) * t / 36, y = 104, mean = (30 * b + 4 * (7 - b)) / 7;
      g.raw(`<path d="M${l} ${y}H${r}" stroke="var(--ink)" fill="none"/>`);
      for (const t of [0, 10, 20, 30]) g.raw(`<path d="M${X(t)} ${y}v24" stroke="var(--ink)"/><text class="s" x="${X(t)}" y="${y + 40}" text-anchor="middle">${t}</text>`);
      g.text(r, y + 62, "temperature dependence [[$strengthdrop]], kJ/mol", { at: "end" });
      if (b) g.dot(X(30), y, { colour: "blue", size: 5 + 2.2 * b }); if (b < 7) g.dot(X(4), y, { colour: "gold", size: 5 + 2.2 * (7 - b) });
      g.raw(`<path d="M${X(mean)} ${y - 26}v46" stroke="var(--red)" stroke-width="5"/>`); g.text(X(mean), y - 34, `${num(mean, 1)}`, { at: "middle", bold: true });
      g.text(X(4), y - 60, "[[$strengthdrop]]_{2}", { at: "middle" }); g.text(X(30), y - 60, "[[$strengthdrop]]_{1}", { at: "middle" });
    },
    legend: ({ b }) => [["dot", "blue", `first strength, [[$strengthdrop]]_{1} = 30 kJ/mol, weight [[$ratioeffect]]_{1} = ${num(b, 1)}`], ["dot", "gold", `second strength, [[$strengthdrop]]_{2} = 4 kJ/mol, weight [[$ratioeffect]]_{2} = ${num(7 - b, 1)}`], ["thick", "red", "([[$Q]] − [[$QD]])/([[$n]] − [[$baseexponent]]) in kJ/mol: mean of [[$strengthdrop]]_{1} and [[$strengthdrop]]_{2} with the weights [[$ratioeffect]]_{1} and [[$ratioeffect]]_{2}"]],
    values: ({ b }) => [[num(30 * b + 4 * (7 - b), 0) + " kJ/mol", "[[$Q]] − [[$QD]] = [[$ratioeffect]]_{1}[[$strengthdrop]]_{1} + [[$ratioeffect]]_{2}[[$strengthdrop]]_{2}"], ["7", "[[$n]] − [[$baseexponent]] = [[$ratioeffect]]_{1} + [[$ratioeffect]]_{2}"]],
    caption: () => "Calculation for two strengths. The area of a disc grows with its weight. For [[$ratioeffect]]_{1} = 5 and [[$ratioeffect]]_{2} = 2 this is the example in Lean, 158/7 = 22.6 kJ/mol. A strength with [[$ratioeffect]]_{j} = 0 has no influence and is not counted."
  });

  const meets = T => exp(30 / RG * (1 / T - 1 / TK));
  Book.figure("equal-rates", {
    alt: "Two creep laws with logarithmic axes at two temperatures and the stress at which their rates are equal", height: 420,
    controls: { T: { label: "Temperature [[$T]] in K", min: 810, max: 890, step: 2, value: 880 } },
    draw({ T }, g) {
      const a = g.axes({ x: { from: 0.4, to: 2.5, log: true, ticks: Book.ticks(0.5, 0.7, 1, 1.5, 2), label: "stress [[$sigma]] / [[$sigma]]_{×}(850 K)" }, y: { from: 1e-3, to: 1e3, log: true, ticks: Book.decades(-3, 3), label: "creep rate [[$rate]] / @_{a}^{[[$scale]]}([[$sigma]]_{×}, 850 K)" } });
      const A = (x, t) => exp(-280 / RG * (1 / t - 1 / TK)) * x ** 3, B = (x, t) => exp(-490 / RG * (1 / t - 1 / TK)) * x ** 10, m = meets(T);
      a.curve(x => A(x, TK), { colour: "ink", dash: true, width: 1.8 }); a.curve(x => B(x, TK), { colour: "gold", dash: true, width: 1.8 });
      a.curve(x => A(x, T), { colour: "ink" }); a.curve(x => B(x, T), { colour: "gold" });
      a.point(1, 1, { colour: "red", open: true }); a.point(m, A(m, T), { colour: "red" });
    },
    legend: ({ T }) => [["line", "ink", `mechanism a at ${T} K: [[$n]]_{a} = 3, [[$Q]]_{a} = 280 kJ/mol`], ["line", "gold", `mechanism b at ${T} K: [[$n]]_{b} = 10, [[$Q]]_{b} = 490 kJ/mol`], ["dash", "ink", "mechanism a at 850 K"], ["dash", "gold", "mechanism b at 850 K"], ["open", "red", "equal rates at 850 K"], ["dot", "red", `equal rates at ${T} K, stress [[$sigma]]_{×}`]],
    values: ({ T }) => [[num(meets(T), 3), `[[$sigma]]_{×}(${T} K) / [[$sigma]]_{×}(850 K)`], ["30 kJ/mol", "[[$strengthdrop]] = (490 − 280)/(10 − 3)"]],
    caption: () => "Calculation for two power laws with the constants of the example in Lean. With increasing temperature the mechanism with the higher activation energy gains, and the stress of equal rates decreases as a strength with [[$strengthdrop]] = 30 kJ/mol does."
  });

  const drop = (th, T, T0 = TK) => exp(th / RG * (1 / T - 1 / T0)), T5 = 894.15;
  const CLASSES = {
    a: { name: "(a) one strength", th: 30, T: TK, x: [1, 2], law: (x, T) => -280 / (RG * T) + 3 * x + (x - log(drop(30, T))) ** 2, text: "[[$rate]] ∝ exp(−[[$QD]]/[[$R]][[$T]]) [[$sigma]]^{3} [[$form]] with ln [[$form]] = [ln([[$sigma]]/[[$strength]])]^{2}, [[$QD]] = 280 kJ/mol, ln([[$sigma]]/[[$strength]]) = 1 and 2, 850 K" },
    b: { name: "(b) bypass", th: 4.33, T: T5, x: [log(200), log(300)], law: (x, T) => { const s = 850 * drop(4.33, T, T5); return -280 / (RG * T) + 3 * x - 155 * s / 850 * (1 - exp(x) / s) / (RG * T); }, text: "Δ[[$G]] = 155 kJ/mol · (*ŝ*/*ŝ*_{0})(1 − [[$sigma]]/*ŝ*), *ŝ*_{0} = 850 MPa, [[$QD]] = 280 kJ/mol, [[$baseexponent]] = 3, [[$sigma]] = 200 and 300 MPa, 621 °C" },
    c: { name: "(c) two power laws", th: 30, T: TK, x: [log(0.85), log(1.2)], law: (x, T) => log(exp(3 * x - 280 / RG * (1 / T - 1 / TK)) + exp(10 * x - 490 / RG * (1 / T - 1 / TK))), text: "exponents 3 and 10, activation energies 280 and 490 kJ/mol, [[$sigma]]/[[$sigma]]_{×} = 0.85 and 1.2, 850 K" },
    d: { name: "(d) two strengths", th: 30, T: TK, x: [1, 2], law: (x, T) => { const u = x - log(drop(30, T)), v = x - log(drop(4, T)); return -280 / (RG * T) + 3 * x + u * u + v * v - v; }, text: "[[$strengthdrop]]_{1} = 30 and [[$strengthdrop]]_{2} = 4 kJ/mol, [[$ratioeffect]]_{1} rises from 2 to 4 and [[$ratioeffect]]_{2} from 1 to 3, [[$QD]] = 280 kJ/mol, 850 K" },
    e: { name: "(e) strength decreases with time", th: 6, T: TK, x: [log(0.5), log(0.8)].map(z => (z + (488 + 42 - 230) / (RG * TK)) / 10), law: (x, T) => exp((-488 - 42 + 230) / (RG * T) + 10 * x) - 230 / (RG * T), text: "example in Lean: [[$QD]] = 488, [[$changeenergy]] = 230 kJ/mol, [[$baseexponent]] = 3, [[$ratioeffect]] = 7, [[$rapidexponent]] = 10, 850 K" }
  };
  Book.figure("two-stress-classes", {
    alt: "Exponent and activation energy at two stresses for five classes of creep laws", height: 420,
    choices: { k: { label: "Class of the creep law", options: Object.entries(CLASSES).map(([k, c]) => [k, c.name]), value: "a" } },
    draw({ k }, g) {
      const a = g.axes({ x: { from: 3, to: 13, ticks: Book.ticks(3, 5, 7, 9, 11, 13), label: "stress exponent [[$n]]" }, y: { from: 250, to: 650, ticks: Book.ticks(300, 400, 500, 600), label: "apparent activation energy [[$Q]], kJ/mol" } });
      const c = CLASSES[k], [p, q] = c.x.map(x => both(c.law, x, c.T));
      a.curve(n => p[1] + c.th * (n - p[0]), { colour: "red", dash: true, width: 2 });
      a.curve(n => p[1] + (q[1] - p[1]) / (q[0] - p[0]) * (n - p[0]), { colour: "blue", from: p[0], to: q[0], width: 3 });
      a.point(...p, { colour: "blue", size: 7 }); a.point(...q, { colour: "blue", size: 7 });
      a.label(p[0], p[1], "[[$sigma]]_{1}", { dx: -6, dy: -12, at: "end" }); a.label(q[0], q[1], "[[$sigma]]_{2}", { dx: 8, dy: q[1] < p[1] ? 20 : -10 });
    },
    legend: ({ k }) => [["dot", "blue", "[[$n]] and [[$Q]] at the stresses [[$sigma]]_{1} < [[$sigma]]_{2}, from numerical derivatives"], ["line", "blue", "slope Δ[[$Q]]/Δ[[$n]]"], ["dash", "red", `slope [[$strengthdrop]] = ${num(CLASSES[k].th, k === "b" ? 1 : 0)} kJ/mol${{ a: " of the strength", b: " of the obstacle strength", c: " of the stress of equal rates", d: ", the larger of the two", e: " of the strength [[$strength]]_{0}([[$T]])" }[k]}`]],
    values: ({ k }) => { const c = CLASSES[k], [p, q] = c.x.map(x => both(c.law, x, c.T)), r = (q[1] - p[1]) / (q[0] - p[0]); return [[num(r, 1) + " kJ/mol", "Δ[[$Q]]/Δ[[$n]]"], [num(c.th, k === "b" ? 1 : 0) + " kJ/mol", "[[$strengthdrop]]"], [{ a: "equal", b: "Δ[[$Q]]/Δ[[$n]] < [[$strengthdrop]]", c: "equal", d: "Δ[[$Q]]/Δ[[$n]] < [[$strengthdrop]]_{1}", e: "Δ[[$Q]]/Δ[[$n]] > [[$strengthdrop]]" }[k], "comparison in this example"]]; },
    caption: ({ k }) => `Calculation, class ${CLASSES[k].name}: ${CLASSES[k].text}.` + (k === "e" ? " The ratio is larger than [[$strengthdrop]]. It therefore does not show that the strength has a high temperature dependence." : "")
  });

  // ---------------------------------------------------------------- forms of the law
  const coth = y => cosh(y) / sinh(y);
  const forms = (b, S) => [
    { c: "red", n: x => 3 * x / (x - 1), P: x => (1 - 1 / x) ** 3, from: 1.001, text: "threshold stress: ([[$sigma]] − [[$strength]])^{3}" },
    { c: "gold", n: x => 3 + x * coth(x), P: x => sinh(x) / sinh(1), text: "[[$sigma]]^{3} sinh([[$sigma]]/[[$strength]])" },
    { c: "blue", n: x => { const f = x ** b * (1 - 1 / S); return 3 + b * f / (f + 1 / S); }, P: x => x ** b * (1 - 1 / S) + 1 / S, to: 1, text: `bounded distribution with the highest strength [[$strength]], [[$ratioeffect]] = ${b}, *S* = ${S}` },
    { c: "violet", n: x => 3 + b * x ** b / (1 + x ** b), P: x => (1 + x ** b) / 2, text: `two parallel power laws, exponents 3 and ${3 + b}, equal rates at [[$strength]]` }];
  Book.figure("form-curves", {
    alt: "Stress exponent against the ratio of stress and strength for four forms of the creep law", height: 430,
    controls: { b: { label: "Exponent [[$spread]] of the distribution and excess of the second power law", min: 2, max: 12, step: 1, value: 7 }, q: { label: "Reduction factor *S* of the distribution", min: 1, max: 4, step: 0.5, value: 2, show: q => many(10 ** q) } },
    choices: { y: { label: "Quantity", options: [["n", "exponent [[$n]]"], ["P", "creep rate [[$rate]]/[[$sigma]]^{3}"]], value: "n" } },
    draw({ b, q, y }, g) {
      const x = { from: 0.1, to: 10, log: true, ticks: Book.ticks(0.1, 0.3, 1, 3, 10), label: "stress / parameter of the form, [[$sigma]]/*s*" };
      const a = g.axes({ x, y: y === "n" ? { from: 0, to: 20, ticks: Book.ticks(0, 3, 5, 10, 15, 20), label: "stress exponent [[$n]]" } : { from: 1e-4, to: 1e4, log: true, ticks: Book.decades(-4, 4, 2), label: "[[$rate]]/[[$sigma]]^{3}, relative to the value at a reference stress" } });
      if (y === "n") a.across(3, { colour: "ink" }); else a.across(1, { colour: "ink" }); a.up(1, { colour: "soft" });
      for (const f of forms(b, 10 ** q)) a.curve(f[y], { colour: f.c, from: f.from, to: f.to, points: 400 });
      a.label(1, y === "n" ? 0.6 : 2e-4, "[[$sigma]] = *s*", { dx: 7 });
    },
    legend: ({ b, q }) => [...forms(b, Math.round(10 ** q)).map(f => ["line", f.c, f.text]), ["dash", "ink", "[[$n]] = [[$baseexponent]] = 3, no influence of a strength"]],
    values: ({ b, q }) => { const f = forms(b, 10 ** q)[2]; return [[num(f.n(0.5), 1), "[[$n]] of the distribution at [[$sigma]] = *s*/2"], [num(3 + b / 2, 1), "[[$n]] of the two power laws at [[$sigma]] = *s*"], ["9", "[[$n]] of the threshold law at [[$sigma]] = 1.5 *s*"]]; },
    caption: ({ y }) => "Calculation with statements 3 to 5, [[$baseexponent]] = 3. The meaning of *s* differs: threshold stress, stress parameter of thermal activation, highest strength of the distribution, stress of equal rates." + (y === "P" ? " Reference stress: infinity for the threshold, *s* for the others." : "")
  });

  Book.figure("strength-distribution", {
    alt: "Density of the strengths of regions with the part below the applied stress shaded", height: 380,
    controls: { x: { label: "Stress relative to the highest strength, [[$sigma]]/*s*_{m}", min: 0.1, max: 1, step: 0.05, value: 0.6 }, b: { label: "Exponent [[$spread]] of the distribution", min: 2, max: 10, step: 1, value: 7 }, q: { label: "Reduction factor *S*", min: 1, max: 4, step: 0.5, value: 2, show: q => many(10 ** q) } },
    draw({ x, b }, g) {
      const a = g.axes({ x: { from: 0, to: 1.1, ticks: Book.ticks(0, 0.2, 0.4, 0.6, 0.8, 1), label: "strength of a region / highest strength, *s*/*s*_{m}" }, y: { from: 0, to: 10.5, ticks: Book.ticks(0, 2, 4, 6, 8, 10), label: "density of the strengths · *s*_{m}" } }), d = s => b * s ** (b - 1);
      const p = Book.range(0, 80).map(i => x * i / 80); a.area([[0, 0], ...p.map(s => [s, d(s)]), [x, 0]], { colour: "blue", fade: 0.3 });
      a.curve(d, { colour: "blue", from: 0, to: 1, points: 300 }); a.line([[1, 0], [1, b]], { colour: "blue" }); a.up(x, { colour: "red", dash: false, width: 2 }); a.label(x, 9.6, "[[$sigma]]", { dx: x > 0.9 ? -8 : 7, at: x > 0.9 ? "end" : "start" });
    },
    legend: () => [["line", "blue", "density [[$spread]] *s*^{[[$spread]]−1}/*s*_{m}^{[[$spread]]} of the volume over the strength *s*"], ["area", "blue", "volume fraction *f* = ([[$sigma]]/*s*_{m})^{[[$spread]]} with a strength below [[$sigma]]: creeps at the rate [[$sigma]]^{[[$baseexponent]]}"], ["line", "red", "applied stress [[$sigma]]. The remainder creeps slower by the factor *S*"]],
    values: ({ x, b, q }) => { const S = 10 ** q, f = x ** b, w = f * (1 - 1 / S) / (f * (1 - 1 / S) + 1 / S); return [[small(f), "volume fraction *f*"], [num(w, 2), "weight *w*"], [num(3 + b * w, 1), "exponent [[$n]] = 3 + [[$spread]] *w*"]]; },
    caption: () => "Calculation with statement 4 for [[$baseexponent]] = 3 and uniform stress. The distribution is an assumption and has not been measured in steel."
  });

  const TRIO = [[1, 1, "gold"], [4, 1, "ink"], [10, 1, "violet"]];
  Book.figure("parallel-rates", {
    alt: "Creep rates of three parallel mechanisms and their sum with logarithmic axes", height: 430,
    controls: { u: { label: "Stress [[$sigma]]/[[$sigma]]_{0}", min: 0.3, max: 3, step: 0.05, value: 1.2 } },
    draw({ u }, g) {
      const a = g.axes({ x: { from: 0.25, to: 4, log: true, ticks: Book.ticks(0.3, 0.5, 1, 2, 3), label: "stress [[$sigma]]/[[$sigma]]_{0}" }, y: { from: 1e-3, to: 1e5, log: true, ticks: Book.decades(-3, 5, 2), label: "creep rate [[$rate]] / @_{1}^{c}([[$sigma]]_{0})" } });
      const s = x => TRIO.reduce((t, [n, c]) => t + c * x ** n, 0); TRIO.forEach(([n, c, k]) => a.curve(x => c * x ** n, { colour: k, width: 1.8 })); a.curve(s, { colour: "blue", width: 3.5 });
      const w = TRIO.map(([n, c]) => c * u ** n / s(u)), N = TRIO.reduce((t, [n], i) => t + w[i] * n, 0); a.curve(x => s(u) * (x / u) ** N, { colour: "red", width: 2, dash: true, from: u / 1.6, to: u * 1.6 }); a.point(u, s(u), { colour: "red" });
    },
    legend: () => [["line", "gold", "mechanism 1, [[$n]]_{1} = 1"], ["line", "ink", "mechanism 2, [[$n]]_{2} = 4"], ["line", "violet", "mechanism 3, [[$n]]_{3} = 10"], ["line", "blue", "sum of the three rates, [[$rate]]"], ["dash", "red", "tangent with the slope [[$n]] at the selected stress"]],
    values: ({ u }) => { const r = TRIO.map(([n, c]) => c * u ** n), s = r.reduce((a, b) => a + b), w = r.map(x => x / s), N = w.reduce((t, x, i) => t + x * TRIO[i][0], 0), V = w.reduce((t, x, i) => t + x * (TRIO[i][0] - N) ** 2, 0); return [[w.map(x => num(x, 2)).join(" / "), "weights *w*_{1}, *w*_{2}, *w*_{3}"], [num(N, 1), "exponent [[$n]] = Σ *w*_{i} [[$n]]_{i}"], [num(V, 1), "d[[$n]]/d ln [[$sigma]] = variance of the exponents"]]; },
    caption: () => "Calculation for three power laws with equal rates at [[$sigma]]_{0}. [[$sigma]]_{0} is a reference stress."
  });

  const step = (x, S) => 1 / S + (1 - 1 / S) * x ** 16 / (x ** 16 + 0.6 ** 16);
  Book.figure("mean-exponent", {
    alt: "A transition and a single power law with the same rates at two stresses", height: 400,
    controls: { q: { label: "Reduction factor *S* of the transition", min: 1, max: 4, step: 0.5, value: 2, show: q => many(10 ** q) }, u: { label: "Lower stress [[$sigma]]_{1}/[[$sigma]]_{2}", min: 0.2, max: 0.5, step: 0.05, value: 0.3 } },
    draw({ q, u }, g) {
      const S = 10 ** q, a = g.axes({ x: { from: 0.15, to: 1.2, log: true, ticks: Book.ticks(0.2, 0.3, 0.5, 0.7, 1), label: "stress [[$sigma]]/[[$sigma]]_{2}" }, y: { from: 5e-5, to: 5, log: true, ticks: Book.decades(-4, 0), label: "*P* = [[$rate]]/[[$sigma]]^{3}, relative to its value at [[$sigma]]_{2}" } });
      const P = x => step(x, S) / step(1, S), b = log(1 / P(u)) / log(1 / u), f = x => log(P(exp(x)));
      a.curve(x => x ** b, { colour: "red", dash: true }); a.curve(P, { colour: "blue" });
      let hit = []; for (let i = 0, last; i <= 4000; i++) { const x = log(u) * (1 - i / 4000), d = slope(f, x, 1e-5) - b; if (last !== undefined && last * d < 0) hit.push(x); last = d; }
      for (const x of hit) a.line([-0.16, 0.16].map(e => [exp(x + e), exp(f(x) + b * e)]), { colour: "gold", width: 4 }); hit.forEach(x => a.point(exp(x), exp(f(x)), { colour: "gold" }));
      a.point(u, P(u), { colour: "ink" }); a.point(1, 1, { colour: "ink" }); a.label(u, P(u), "[[$sigma]]_{1}", { dy: 22, at: "middle" }); a.label(1, 1, "[[$sigma]]_{2}", { dy: -12, at: "middle" });
    },
    legend: ({ q, u }) => { const S = 10 ** q, n = 3 + log(step(1, S) / step(u, S)) / log(1 / u); return [["line", "blue", "transition between two regimes with [[$n]] = 3"], ["dash", "red", `single power law with [[$n]] = ${num(n, 1)}`], ["dot", "ink", "the two measured stresses"], ["line", "gold", "tangents to the transition with the slope of the power law"]]; },
    values: ({ q, u }) => { const S = 10 ** q, r = step(1, S) / step(u, S); return [[num(r, r < 10 ? 1 : 0), "*P*_{2}/*P*_{1}"], [num(3 + log(r) / log(1 / u), 1), "mean exponent of both curves between [[$sigma]]_{1} and [[$sigma]]_{2}"]]; },
    caption: () => "Calculation for [[$baseexponent]] = 3 with an example curve. Both curves give the same creep rates at [[$sigma]]_{1} and [[$sigma]]_{2}, and therefore the same mean exponent. Statement 1 gives at least one stress between them at which the exponent of the transition has this value."
  });

  if (typeof module !== "undefined") module.exports = { behind, EVENT, places, SIDE, field, climb, speeds, neighbours };
}
