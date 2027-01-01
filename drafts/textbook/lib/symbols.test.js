// Tests of the quantities of the book: node --test lib/*.test.js
const test = require("node:test"), assert = require("node:assert/strict");
const { quantities } = require("./symbols");

const entry = (name, symbol) => `"${name}": {"symbol": "${symbol}", "meaning": "a quantity", "unit": "none"}`;

test("a name that stands twice is refused", () => {
  assert.deepEqual(Object.keys(quantities(`{${entry("first", "a")}, ${entry("second", "b")}}`)), ["first", "second"]);
  assert.throws(() => quantities(`{${entry("first", "a")}, ${entry("first", "b")}}`), /first stands there twice/);
});

test("a quantity without a meaning or a unit is refused", () => {
  assert.throws(() => quantities('{"first": {"symbol": "a", "unit": "none"}}'), /first needs a symbol, a meaning and a unit/);
});
