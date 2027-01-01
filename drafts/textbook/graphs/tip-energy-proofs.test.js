// The models of tip-energy-proofs.js and open-rates.js against closed forms, limits and the stored values
const test = require("node:test"), assert = require("node:assert"), path = require("path");
const { load, settings, near } = require("../lib/testing");
const m = load("tip-energy-proofs.js"), pi = Math.PI, data = name => require(path.join(__dirname, "../data", `${name}.json`));
const sum = (f, from, to, k) => { let s = 0; for (let i = 0; i < k; i++) s += f(from + (to - from) * (i + 0.5) / k); return s * (to - from) / k; }; // midpoint rule

test("the creep strain of the field gives the stored numbers C(q)", () => {
  // [[antiplane-proof:e15]]: C(q) = −2 ∫ sin(ϑ/2) x dϑ over the upper half, where x is the component along the crack. The steps are short near ϑ = π
  const stored = new Map(data("crack-tip-energy-family")), at = (q, u) => { const a = pi * (1 - (1 - u) ** 6); return -2 * Math.sin(a / 2) * m.passed(q, a)[0] * 6 * pi * (1 - u) ** 5; };
  for (const q of [1.25, 1.5, 1.75]) near(sum(u => at(q, u), 0, 1, 2000), stored.get(q), 0.01, `C(${q})`);
});

test("the strain behind the disc does not depend on the steps, and is larger close to the crack", () => {
  const end = (n, h, N) => m.wake(n, h, N).at(-1)[1];
  for (const h of [0.045, 0.14, 0.43]) { near(end(2.5, h, 300), end(2.5, h, 4000), 1e-3, `line at ${h}`); near(end(2.5, -h), end(2.5, h), 1e-12, "both sides"); }
  assert.ok(end(2.5, 0.045) > end(2.5, 0.14) && end(2.5, 0.14) > end(2.5, 0.43)); assert.equal(m.wake(2.5, 0.2)[0][1], 0);
  // n = 2: the stress to the power n has the size 1/r, and its components have closed integrals only for the size: |strain| ≤ ∫ dx/r
  assert.ok(end(2, 0.1) <= 2 * Math.asinh(Math.sqrt(1 - 0.01) / 0.1));
});

test("the assumed envelope does not increase with the distance, and its integral of condition 3 is finite", () => {
  for (const n of [2, 3, 5]) {
    const r = Array.from({ length: 200 }, (_, i) => 10 ** (-12 + i * 12 / 199)); for (let i = 1; i < r.length; i++) assert.ok(m.edge(n, r[i]) <= m.edge(n, r[i - 1]));
    // T^{n+1} r dr = L^{−(n+1)/2} dL from L = 3 on
    near(3 ** ((1 - n) / 2) * sum(u => u ** ((n - 3) / 2), 0, 1, 2e5), m.edgeIntegral(n), 2e-3, `n = ${n}`);
    near(m.edge(n, 1e-3) ** (n + 1) * 1e-6, (3 + Math.log(1000)) ** (-(n + 1) / 2), 1e-9, "integrand");
  }
});

test("the three bounds have the powers of the labels", () => {
  const power = (f, n, r = 1e-9) => Math.log(f(n, r * 1.01) / f(n, r / 1.01)) / Math.log(1.01 ** 2), slow = r => 1 / (3 - Math.log(r)); // the logarithm adds 1/L or 1/(2L)
  for (const n of [2, 3, 5]) {
    const p = 2 / (n + 1); near(power(m.bounds.elastic, n) + 1, 1 - 2 * p + slow(1e-9) + 1, 1e-4, "elastic"); near(power(m.bounds.singular, n) + 1, slow(1e-9) / 2 + 1, 1e-4, "singular"); near(power(m.bounds.bounded, n), 1 - p + slow(1e-9) / 2, 1e-4, "bounded");
  }
  assert.ok(m.bounds.elastic(3, 1e-12) < m.bounds.elastic(3, 1e-6) && m.bounds.elastic(2, 1e-12) > m.bounds.elastic(2, 1e-6));
});

test("the least envelope lies above every direction and falls below each multiple of the limiting power", () => {
  m.least.forEach(([r, top], i) => { for (let j = 0; j < 5; j++) assert.ok(m.field(r, j) <= top); if (i) assert.ok(top >= m.least[i - 1][1]); });
  for (const e of [1, 0.5, 0.25]) { const k = m.least.findLastIndex(([r, y]) => y > e * r ** -0.4) + 1; assert.ok(k > 0 && k < m.least.length - 100); for (const [r, y] of m.least.slice(k)) assert.ok(y <= e * r ** -0.4); }
});

test("the rectangle over the outer half lies below the curve and its area below F(r)", () => {
  for (const { r } of settings(m.figures["outer-half"])) {
    const c = r ** -1.25, f = x => x ** -0.25; near(f(r), c * r, 1e-12, "touch at r"); for (let i = 1; i <= 50; i++) assert.ok(c * (r * i / 50) <= f(r * i / 50) * (1 + 1e-12));
    const [[F], [R]] = m.figures["outer-half"].values({ r }); assert.ok(+R < +F); assert.ok(Math.abs(F - sum(f, 0, r, 1e5)) < 0.006 && Math.abs(R - c * r * r / 4) < 0.006, `areas for ${r}`);
  }
});

test("the cavities cover the area of the integral and do not touch", () => {
  for (const { t, k } of settings(m.figures["cavities-of-different-age"])) {
    const p = { two: 2 / 3, one: 1 }[k], all = m.cavities(t, p), total = all.reduce((s, c) => s + c[1], 0); assert.equal(all.filter(c => c[1] > 0).length, all.filter(c => c[0] < t).length);
    assert.ok(Math.abs(total - m.FULL * t ** (1 + p)) < 0.002, `${k}, ${t}: ${total}`); assert.ok(Math.sqrt(Math.max(...all.map(c => c[1])) * 24 / pi) <= 0.5, "radius below half a cell");
  }
});

test("the opening of the strip has a limit for N > n + 1 only", () => {
  for (const q of [0.8, 1, 1.25, 1.5]) near(m.opening(q, 50), sum(u => Math.exp(u * (1 - q)), 0, Math.log(50), 1e4), 1e-6, `power ${q}`);
  near(m.opening(1.5, 1e12), 2, 1e-5, "limit for 1.5"); near(m.opening(1.25, 1e40), 4, 1e-5, "limit for 1.25"); assert.ok(m.opening(1, 1e40) > 90 && m.opening(0.8, 1e12) > 1000);
});

test("the two creep rates have the powers of the page and are equal at the reference", () => {
  for (const { n, v } of settings(m.figures["two-creep-rates"])) {
    const speed = 10 ** v; near(m.growing(n, speed, 2) / m.growing(n, speed, 1), 2 ** (-n / (n - 1)), 1e-9, "growing"); near(m.standing(n, 2) / m.standing(n, 1), 2 ** (-n / (n + 1)), 1e-9, "stationary"); near(m.growing(n, speed, 1), speed ** (n / (n - 1)), 1e-9, "speed");
    // strain collected from 1 to r, relative to that at the tip
    near(sum(x => m.standing(n, x), 0.1, 1, 1e4) / (n + 1), 1 - 0.1 ** (1 / (n + 1)), 1e-4, "strain");
  }
});

test("the energy of growth follows from those of creep and of rupture", () => {
  const { POWERS, growth } = load("open-rates.js"), { cavities } = data("open-energies"); assert.equal(cavities.length, 4);
  for (const h of cavities) for (const [k, p] of Object.entries(POWERS)) { near(growth(h, k)[0], h.qt[0] - (h.q[0] - h.qt[0]) / p, 1e-3, `${h.name}, ${k}`); near((h.q[0] + p * growth(h, k)[0]) / (1 + p), h.qt[0], 1e-3, "mean"); }
});

test("the flux through the inner circle and the energy consumed between the circles give the flux through the outer one", () => {
  const c = data("crack-tip-energy-curves")["anti-1-4"], at = (r, q) => q[c.r.indexOf(r)]; near(at(1e-1, c.flux) - at(1e-3, c.flux), at(1e-1, c.inside) - at(1e-3, c.inside), 0.03, "balance");
});

test("the energy of the opening mode through a circle does not depend on the radius", () => near(sum(a => Math.sin(a) ** 2 / pi, -pi, pi, 1000), 1, 1e-9, "flux"));
