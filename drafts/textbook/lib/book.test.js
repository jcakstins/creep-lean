const test = require("node:test"), assert = require("node:assert"), fs = require("fs"), path = require("path"), vm = require("vm");
const window = {};
vm.runInNewContext(fs.readFileSync(path.join(__dirname, "book.js"), "utf8"), { window });
const { html, text } = window.Book, letters = (svg) => svg.replace(/<[^>]+>/g, "");

test("an index and an exponent can contain italic letters and an index of their own", () => {
  assert.equal(html("*σ*^{*n*_{i}}"), "<i>σ</i><sup><i>n</i><sub>i</sub></sup>");
  assert.equal(html("*x*^{−*N*/(n+1)}"), "<i>x</i><sup>−<i>N</i>/(n+1)</sup>");
  assert.equal(html("C^{*}, *t*_{red}"), "C<sup>*</sup>, <i>t</i><sub>red</sub>");
});

test("the text of a drawing contains no character of the markup", () => {
  assert.equal(letters(text(0, 0, "*σ*^{*n*_{i}} and *t*^{1+*p*}")), "σni and t1+p");
  assert.equal(letters(text(0, 0, "*C*^{*}")), "C*");
});
