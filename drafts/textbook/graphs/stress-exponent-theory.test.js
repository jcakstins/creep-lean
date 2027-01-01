// The forces of graphs/stress-exponent-theory.js against the scaling of the page and closed forms.
const test = require("node:test"), assert = require("node:assert");
const { load, near } = require("../lib/testing");
const { places, SIDE, field, climb, speeds, neighbours } = load("stress-exponent-theory.js");

test("elastic force: 1/r at a constant direction, equal to b/x on the glide plane", () => {
  for (const [x, y] of [[1, 0.3], [-2, 1.1], [0.4, -3]]) { near(field(x / 2, y / 2), 2 * field(x, y), 1e-12, "g_x"); near(climb(x / 2, y / 2), 2 * climb(x, y), 1e-12, "g_y"); }
  near(field(4, 0), 1 / 4, 1e-12, "glide plane"); assert.equal(field(0, 0), 0); assert.equal(climb(0, 0), 0);
});

test("half the lengths and twice the stress, and twice the stress and the modulus, double every velocity", () => {
  const given = speeds(SIDE, 1);
  speeds(SIDE / 2, 2).forEach((v, i) => near(v, 2 * given[i], 1e-9, `condition (a), dislocation ${i}`));
  speeds(SIDE, 2, 2).forEach((v, i) => near(v, 2 * given[i], 1e-9, `condition (b), dislocation ${i}`));
});

test("force of the neighbours: the glide component is that of the velocities", () => {
  near(1 + neighbours()[0], speeds(SIDE, 1)[4], 1e-9, "dislocation i"); assert.equal(places[4][2], 1);
  near(Array.from(speeds(SIDE, 1)).reduce((s, v, i) => s + v - places[i][2], 0) + 1, 1, 1e-9, "sum of the inner forces");
});
