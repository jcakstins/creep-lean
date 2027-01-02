const test = require("node:test"), assert = require("node:assert"), fs = require("fs"), path = require("path"), vm = require("vm");
const window = {};
vm.runInNewContext(fs.readFileSync(path.join(__dirname, "book.js"), "utf8"), { window });
const { html, text, surface, outside, inward } = window.Book, letters = (svg) => svg.replace(/<[^>]+>/g, "");

test("an index and an exponent can contain italic letters and an index of their own", () => {
  assert.equal(html("*σ*^{*n*_{i}}"), "<i>σ</i><sup><i>n</i><sub>i</sub></sup>");
  assert.equal(html("*x*^{−*N*/(n+1)}"), "<i>x</i><sup>−<i>N</i>/(n+1)</sup>");
  assert.equal(html("C^{*}, *t*_{red}"), "C<sup>*</sup>, <i>t</i><sub>red</sub>");
});

test("the text of a drawing contains no character of the markup", () => {
  assert.equal(letters(text(0, 0, "*σ*^{*n*_{i}} and *t*^{1+*p*}")), "σni and t1+p");
  assert.equal(letters(text(0, 0, "*C*^{*}")), "C*");
});

test("a point outside the axes is counted, and the caption says so", () => {
  const g = surface(300, 200, "test"), axis = { from: 0, to: 1, label: "x" }, a = g.axes({ x: axis, y: axis });
  a.point(0.5, 0.5).point(1, 1);
  assert.equal(outside(g.points), "");
  a.point(0.5, 2);
  assert.equal(outside(g.points), " 1 of 3 points lies outside the axes and is not drawn.");
  a.point(-1, 0.5).point(0.5, Infinity); // a point that does not exist is not one that is left out
  assert.equal(outside(g.points), " 2 of 4 points lie outside the axes and are not drawn.");
});

test("a text that leaves the drawing moves inwards by what is missing, and no other text moves", () => {
  assert.equal(inward(10, 90, 300), 0);
  assert.equal(inward(260, 310, 300), -12);
  assert.equal(inward(-20, 60, 300), 22);
  assert.equal(inward(20, 420, 300), -18); // too long for the drawing: its beginning stays visible
});
