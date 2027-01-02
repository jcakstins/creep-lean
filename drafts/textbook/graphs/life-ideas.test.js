const test = require("node:test"), assert = require("node:assert");
const { load, settings, near } = require("../lib/testing");
const life = load("life-ideas.js"), DATA = require("../data/life-ideas.json"), Q = 0.85, LAW = { plate: 0.22, intact: 0.25 };
const integral = (f, from, to, parts = 20000) => { const h = (to - from) / parts; let sum = 0; for (let i = 0; i < parts; i++) sum += f(from + (i + 0.5) * h); return sum * h; };
const sum = (list) => list.reduce((a, b) => a + b, 0), figure = (name) => settings(life.figures[name]);

test("time on a path: closed form, and never shorter than with a constant C*", () => {
  for (const s of [0.1, 0.5, 1, 1.5, 1.9]) for (const q of [0.3, 0.85, 1]) {
    near(life.pathTime(s, q), integral((x) => life.tip(s, x) ** -q, 0, 1), 1e-3, `s = ${s}, q = ${q}`);
    near(life.rise(s, 0.7), integral((x) => life.tip(s, x), 0, 0.7), 1e-6, "rise");
    assert.ok(life.pathTime(s, q) >= 1 - 1e-12);
  }
});

test("two fronts: the mean never exceeds the bound of Theorem 1", () => {
  for (const v of figure("front-mean")) {
    const { mean, p, ratio } = life.meanOfFronts(v);
    assert.ok(ratio <= 1 + 1e-12 && mean[0] <= p ** Q + 1e-12, JSON.stringify(v));
  }
  near(life.meanOfFronts({ r: 1, share: 1 }).ratio, 1, 1e-12, "equal fronts");
});

test("terms of the energy balance of the steps: none negative, and the sum below the true time", () => {
  for (const { m } of figure("step-balance")) {
    const { terms, rest, slope, change } = life.balance(m / 100);
    assert.ok(terms.every((t) => t >= -1e-12) && rest >= 0 && slope[1] >= slope[0] - 1e-12, `${m} %`);
    // the rest has two causes, and the change of C* within the steps is less than the whole
    assert.ok(change > 0 && rest > change, `${m} %: rest ${rest}, of it ${change} from the change of C*`);
  }
  near(life.balance(0.15).slope[0], life.balance(0.15).slope[1], 1e-12, "slopes at 15 %");
});

test("error of the steps: between 0 and the limit, and the integral in closed form", () => {
  for (const { k, r } of figure("step-error")) {
    const { c, time, sum: steps, limit } = life.stepError(k, r);
    near(time, integral((x) => c(x) ** -Q, 0, 1), 1e-5, "time");
    assert.ok(time - steps >= 0 && time - steps <= limit, `${k} steps, ${r}`);
  }
});

test("three bars: least creep powers, and the lines of equal creep power", () => {
  for (const { n } of figure("cut-bars")) {
    life.STATES.forEach(({ best, cut }, i) => {
      const least = life.threeBars(best, n), free = [0, 1, 2].filter((k) => !cut.includes(k));
      near(least, (3 / (3 - i)) ** n, 1e-12, `state ${i}`);
      for (const d of [-0.1, 0.05, 0.2]) if (free.length > 1) assert.ok(life.threeBars(best.map((b, k) => b + (k === free[0] ? d : k === free[1] ? -d : 0)), n) > least);
    });
    assert.ok(life.threeBars([0.6, 0.5, -0.1].map(Math.abs), n) >= life.threeBars(life.STATES[0].best, n), "compression in a bar is in equilibrium too and has more creep power");
    for (const t of [0.3, 2, 4]) { const share = life.onContour(t, 1.05, n); near(sum(share), 1, 1e-9, "sum of the shares"); near(life.threeBars(share.map(Math.abs), n), 1.05, 1e-6, "creep power on the line"); }
  }
});

test("arrangements: every combination of the four tips is there once, and the marked ones are the lowest and the highest", () => {
  // the cracks 20 to 26 and 34 to 50 grow by p, q, r and s hundredths at their four tips. Joined cracks are one crack, however the tips shared the ligament
  const known = new Map(), step = [...Array(16).keys()].map((i) => 2 * i);
  for (const p of step) for (const q of step) for (const r of step) for (const s of step) {
    const area = p + q + r + s;
    if (area > 30 || p > 20 || q + r > 8 || s > 50) continue;
    if (!known.has(area)) known.set(area, new Set());
    known.get(area).add(String(q + r === 8 ? [20 - p, 50 + s] : [20 - p, 26 + q, 34 - r, 50 + s]));
  }
  assert.equal(DATA.arrangements.length, known.size);
  for (const { area, states } of DATA.arrangements) {
    const found = states.map(([, ...tips]) => String(tips)), all = known.get(Math.round(100 * area));
    assert.equal(found.length, all.size, `number of arrangements at ${area}`);
    assert.ok(found.every((tips) => all.has(tips)) && new Set(found).size === all.size, `arrangements at ${area}`);
    const powers = states.map(([power]) => power), way = life.wayAt(area), tips = (cracks) => String(cracks.flat().map((v) => Math.round(100 * v)));
    for (const [name, power] of [["highest", Math.max(...powers)], ["lowest", Math.min(...powers)]]) assert.ok(states.some(([p, ...t]) => p === power && String(t) === tips(way[name])), `${name} at ${area}`);
    assert.ok(powers.every((p) => p <= way.powers.at(-1) && p >= way.powers[0]));
    assert.ok(Math.max(...powers) <= LAW.intact / (1 - LAW.plate - area) ** 3 && Math.min(...powers) > LAW.intact, `bounds at ${area}`);
  }
});

test("estimates of Theorem 2: its conditions hold at every setting of the control", () => {
  const first = life.wayAt(0).powers[0], { min, max } = life.figures.arrangements.controls.k;
  for (let k = min; k <= max; k++) {
    const u = life.estimates(k), slope = u.slice(1).map(([x, y], i) => (y - u[i][1]) / (x - u[i][0]));
    assert.equal(slope.length, k);
    assert.ok(u[0][0] === 0 && u[0][1] < 1 && slope[0] > 0, "lower estimate at the start");
    slope.forEach((p, i) => assert.ok(!i || p >= slope[i - 1], `k = ${k}: slopes ${slope}`));
    near(u.at(-1)[0], 0.3, 1e-12, "end");
    for (const { area, powers } of life.WAYS) { const i = u.findIndex(([x]) => x >= area - 1e-9); if (i > 0) assert.ok(u[i][1] * first >= powers.at(-1), `k = ${k}, area ${area}`); }
  }
});

test("growth of two cracks: the tips and the join release no more than the rise", () => {
  for (const { area } of figure("power-balance")) { const { parts } = life.stateAt(area); if (area > 0) { near(sum(parts), 1, 1e-9, "parts"); assert.ok(parts[2] >= -0.02 && parts[2] < 0.12, `rest ${parts[2]} at ${area}`); } }
  DATA.growth.power.forEach((p, i) => assert.ok(!i || p >= DATA.growth.power[i - 1]));
});

test("rule at the corners: never below the integral, and exact in the limit", () => {
  for (const { n, parts } of figure("corner-rule")) {
    const { rule, exact } = life.cornerRule(n, parts);
    assert.ok(rule >= exact);
    near(exact, integral((x) => Math.abs(life.along(x)) ** (n + 1), 0, 1), 1e-5, "integral");
    near(life.cornerRule(n, 800).rule, exact, 1e-3, "many parts");
  }
});

test("held bar: lowest equivalent stress, and the numbers of the text", () => {
  near(life.equivalent(0.5), Math.sqrt(3) / 2, 1e-12, "held");
  for (let y = -0.25; y <= 1.25; y += 0.01) assert.ok(life.equivalent(y) >= life.equivalent(0.5));
  for (const { n } of figure("walled-estimates")) {
    const free = life.walledLife(n, "free").time;
    near(life.walledLife(n, "a").time / free, life.wallFactor(n) ** -Q, 1e-12, "case (a)");
    assert.ok(life.walledLife(n, "b").time < free, "case (b)");
    for (const kind of ["free", "a", "b"]) { const { slope } = life.walledLife(n, kind); assert.ok(slope[1] >= slope[0] && slope[0] > 0); }
  }
});

test("blocks of load: the sum of the life fractions at the least time is 1", () => {
  for (const { other, n } of figure("load-blocks")) {
    const rate = life.lifeRate(n), { end } = life.lifeSum({ long: 0.12, other, rate });
    near(integral((t) => rate(Math.floor(t / 0.12) % 2 ? other : 1), 0, end, 200000), 1, 1e-4, `${other}, n = ${n}`);
  }
  near(life.lifeSum({ long: 0.12, other: 1, rate: life.lifeRate(5) }).end, 1, 1e-9, "constant load");
});

test("blocks with redistribution: the formula is at most one redistribution time above the steady time", () => {
  for (const t of [0.001, 0.1, 1, 10]) for (const red of [0.01, 0.3]) assert.ok(life.early(t, red) >= t && life.early(t, red) <= t + red);
  for (const v of figure("block-redistribution")) {
    const { bound, without, end } = life.blocksWithRedistribution(v);
    assert.ok(bound.end <= end + 1e-9 && end <= without.end + 1e-9, JSON.stringify(v));
  }
});

test("increase of the load with K = 0: the higher values last at least to 0.5 t_0 and end before t_0", () => {
  const { time } = DATA.increase;
  for (const t of time) assert.ok(t <= 0.5 ? life.HIGHER(t) > 1.03 : life.HIGHER(t) < 1.01, `${t}: ${life.HIGHER(t)}`);
});

test("increase of the load with K > 0: lower values up to 0.5 t_0, and then a difference below 0.02 %", () => {
  const { time, values: [, [first, later]] } = DATA.increase, at = (t) => time.indexOf(t);
  time.forEach((t, i) => { const ratio = later[i] / first[i]; assert.ok(t <= 0.5 ? ratio < 0.999 : Math.abs(ratio - 1) < 2e-4, `${t}: ${ratio}`); });
  for (const change of [later[at(1)] / first[at(1)], first[at(3)] / first[at(1)]]) assert.equal((100 * (change - 1)).toFixed(2), "0.01");
});

test("loads of the half disc: the first one has K = 0", () => {
  const share = (k) => integral((t) => life.TRACTIONS[k](t) * Math.sin(t / 2), 0, Math.PI); // the parts of the series are orthogonal
  assert.ok(Math.abs(share(0)) < 1e-9 && share(1) > 1);
});
