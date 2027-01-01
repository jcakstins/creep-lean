// Tests of the lists of symbols: node --test lib/nomenclature.test.js
const test = require("node:test"), assert = require("node:assert");
const { nomenclature, withMeanings } = require("./nomenclature"), { words } = require("./graphs");

const SYMBOLS = {
  sigma: { symbol: "\\sigma", meaning: "stress", unit: "MPa" },
  n: { symbol: "n", meaning: "slope of $\\ln\\rate$ against $\\ln\\sigma$", unit: "none" },
  rate: { symbol: "\\dot\\varepsilon", meaning: "creep rate", unit: "1/h" },
  norton: { symbol: "A", meaning: "constant", unit: "none" },
  T: { symbol: "T", meaning: "temperature", unit: "K" },
};
const GRAPHS = { slope: "slope [[$n]] at the stress *σ*_{0} and the depth *w*", plain: "[[$T]]" };
const read = (source) => nomenclature(source, SYMBOLS, (name) => GRAPHS[name]);

/** The lists of a page in short: "heading: symbols", and what was explained above after a bar. */
const lists = (source) =>
  read(source).lists.map(({ groups, again }) => groups.map(({ title, lines }) => `${title}: ${lines.map((l) => l.symbol).join(" ")}`).join("; ") + (again.length ? ` | ${again.map((l) => l.symbol).join(" ")}` : ""));
const PLACE = "<symbols></symbols>", EQ = "<eq>\\rate=\\norton\\sigma^n</eq>";

test("below an equation stand its symbols in their order, and no other", () => {
  assert.deepEqual(lists(`<eq>\\norton\\,\\sigma</eq>${PLACE}`), ["Symbols in the equation: \\norton \\sigma"]);
  assert.deepEqual(lists(`<eq>\\norton\\,\\sigma+T</eq>${PLACE}`), ["Symbols in the equation: \\norton \\sigma T"], "one more in the equation is one more in the list");
});

test("what only a definition contains has a heading of its own", () => {
  assert.deepEqual(lists(`<eq>T^n</eq>${PLACE}`), ["Symbols in the equation: T n; Used in these definitions: \\rate \\sigma"]);
});

test("the text above is apart from the equation, and a section explains it once", () => {
  const text = "<p>At $T$.</p>";
  assert.deepEqual(lists(`${text}${EQ}${PLACE}${text}<eq>\\sigma</eq>${PLACE}`), ["Symbols in the equation: \\rate \\norton \\sigma n; In the text above: T", "Symbols in the equation: \\sigma | T"]);
  assert.deepEqual(lists(`${text}${PLACE}<h2>Next</h2>${text}${PLACE}`), ["Symbols: T", "Symbols: T"], "the next section explains it again");
});

test("a graph has a list of its own, with the symbols that it shows", () => {
  const source = '<p>At $T$.</p><figure data-figure="plain"></figure>';
  assert.deepEqual(lists(source), ["Symbols in the diagram: T"]);
  const own = "<symbols>\n$\\sigma_0$ | reference stress | MPa\n$w$ | depth | mm\n</symbols>";
  assert.deepEqual(lists(`<figure data-figure="slope"></figure>${own}`), ["Symbols in the diagram: n \\sigma_0 w; Used in these definitions: \\rate \\sigma"]);
  assert.deepEqual(read('<figure data-figure="slope"></figure>').missing, ["w"]);
});

test("the end of a section explains what its lists leave out", () => {
  assert.deepEqual(lists(`${EQ}${PLACE}<p>At $T$.</p><h2>Next</h2><p>Words.</p>`), ["Symbols in the equation: \\rate \\norton \\sigma n", "Symbols: T"]);
  assert.match(read(`<p>At $T$.</p>\n<p>Words.</p><h2>Next</h2>`).text, /^<p>At \$T\$\.<\/p>\n<symbols><\/symbols>\n<p>Words/, "it stands below the last formula");
  assert.deepEqual(read("$x$").missing, ["x"], "a formula outside every block counts too");
});

test("words on a quantity hold in their section, and those of the first section on the page", () => {
  const meanings = (source) => read(source).lists.flatMap((l) => l.groups.flatMap((g) => g.lines.map((x) => `${x.meaning} ${x.unit}`)));
  const section = (words) => `<h2>A</h2><eq>T</eq><symbols>${words}</symbols>`;
  assert.deepEqual(meanings([`<eq>\\sigma</eq><symbols>\nsigma | Constant | Pa\n</symbols>`, section("\nT | At the start\n"), section(""), "<h2>B</h2><eq>\\sigma</eq>", PLACE].join("")), ["stress. Constant Pa", "temperature. At the start K", "temperature K", "stress. Constant Pa"]);
});

test("a letter in an index is a label until it is a quantity", () => {
  const symbols = (source) => read(source).lists.map((l) => l.groups.flatMap((g) => g.lines.map((x) => x.symbol)));
  const source = `<eq>\\sigma_B</eq>${PLACE}<h2>A</h2><eq>\\sigma_B</eq><symbols>\n$B$ | number | none\n</symbols>`;
  assert.deepEqual(symbols(source), [["\\sigma"], ["\\sigma", "B"]]);
});

test("the words for a review have the meanings of their own section", () => {
  const text = "<eq>T</eq>", source = `${text}<symbols>\nT | Constant\n</symbols><h2>B</h2>${text}<symbols>\nT | At the start\n</symbols>`;
  assert.match(withMeanings(text, source.indexOf("<h2>"), read(source)), /temperature\. Constant/);
});

test("a symbol without a line and a line without a use are found", () => {
  const { missing, unused } = read("<eq>x+\\sigma</eq><symbols>\n$y$ | width | m\n</symbols>");
  assert.deepEqual([missing, unused.map((l) => l.symbol)], [["x"], ["y"]]);
  assert.deepEqual(read("<!-- known: x --><eq>x+\\sigma_{k}</eq>").missing, [], "an index is a label");
  assert.deepEqual(read("<eq>\\sigma=3\\ \\mathrm{kJ/(m^2\\,h)}</eq>").missing, [], "a unit is no symbol");
});

test("the words for a review are the text with the meanings, without the places of the lists", () => {
  const label = (source, text) => withMeanings(text, source.length, read(source));
  const text = "<p>The $\\rate$ rises.</p>", with_ = `<p>The $\\rate$ rises.</p>${PLACE}`;
  assert.equal(label(text, text), "<p>The $\\rate$ rises.</p>\n$\\rate$ | creep rate | 1/h");
  assert.equal(label(with_, with_), label(text, text), "a list more or less changes nothing");
  const rate = (changes) => nomenclature(text, { ...SYMBOLS, rate: { ...SYMBOLS.rate, ...changes } }, () => ""), said = (changes) => withMeanings(text, text.length, rate(changes));
  assert.equal(said({ symbol: "r" }), said({}), "nor does a new symbol");
  assert.notEqual(said({ meaning: "rate of the strain" }), said({}));
  assert.notEqual(said({ unit: "%/h" }), said({}));
});

test("the words of a graph are those of all its choices, drawn without a browser", () => {
  const graph = 'Book.figure("g", { alt: "x", choices: { k: { label: "case", options: [["a", "A"], ["b", "B"]] } }, height: () => 100, draw(v, g) { g.text(10, 10, v.k === "b" ? "*w*" : "[[$n]]"); }, legend: () => [], caption: () => "[[$T]]" });';
  const shown = words({ figures: { g: { file: "g.js" } }, read: () => graph })("g");
  for (const word of ["*w*", "[[$n]]", "[[$T]]"]) assert.ok(shown.includes(word), word);
});

test("one value of many has the line for all of them, also if the letter alone is another quantity", () => {
  const line = "<symbols>\n$n_i$ | exponent of the part $i$ | none\n</symbols>";
  assert.deepEqual(lists(`<!-- known: i --><eq>n_1</eq>${line}`), ["Symbols in the equation: n_i"]);
  assert.deepEqual(lists(`<!-- known: i --><eq>n_{\\mathrm{a}}+n_2</eq>${line}`), ["Symbols in the equation: n n_i; Used in these definitions: \\rate \\sigma"], "an upright index names one quantity");
});
