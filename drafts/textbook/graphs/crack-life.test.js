const test = require("node:test"), assert = require("node:assert");
const { load, settings, near } = require("../lib/testing");
const life = load("crack-life.js"), figure = (name) => settings(life.figures[name]);
/** Integral over the time, with points close together at the start, where the factor of early creep is not finite. */
const integral = (f, to, parts = 40000) => { let sum = 0, last = 0; for (let i = 1; i <= parts; i++) { const t = to * (i / parts) ** 12; sum += f((t + last) / 2) * (t - last); last = t; } return sum; };
const early = (q, r) => (t) => (1 / -Math.expm1(-Math.log1p(t / r) / (1 - q))) ** q;

test("early creep: closed form, limit of the lost time and least time", () => {
  for (const { T, q } of figure("redistribution-loss")) {
    near(life.made(q, 1, T), integral(early(q, 1), T), 2e-3, `T = ${T}, q = ${q}`);
    const lost = life.made(q, 1, T) - T;
    assert.ok(lost > 0 && lost <= 1);
  }
  for (const q of [0.3, 0.7, 0.9]) for (const r of [0.05, 0.3, 2]) near(life.made(q, r, life.least(q, r)), 1, 1e-9, "the least time is the inverse");
});

test("factors on the speed: the clock is the integral of the factor", () => {
  for (const [name, [factor, clock]] of Object.entries(life.factors)) {
    for (const t of [0.2, 0.55, 1.2]) near(clock(t), integral(factor, t), 2e-3, `${name} at ${t}`);
    near(clock(life.reading(clock)), 1, 1e-6, "least time");
    assert.ok(clock(life.figures["growth-clock"].controls.t.max) <= 1.7, `${name}: the reading stays on the axis`);
  }
});

test("constant factor of primary creep: between the bound of Theorem 6 and the upper limit", () => {
  for (const { r, q } of figure("primary-loss")) for (let h = 1; h <= 4; h += 0.25) {
    const t = life.withPrimary(q, r, h), m = 1 / (1 - q);
    near(h ** (q - 1) * ((r + h * t) ** m - r ** m) ** (1 / m), 1, 1e-9, "first line of the equation");
    assert.ok(t >= life.least(q, r) / h - 1e-12 && t <= h ** -q + 1e-12, `h = ${h}`);
  }
  near(life.withPrimary(0.85, 0.1, 1), life.least(0.85, 0.1), 1e-12, "no primary creep");
});
