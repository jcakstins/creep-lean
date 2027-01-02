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
const GRAPHS = { slope: "slope [[$n]] at the stress *σ*_{0} and the depth *w*", plain: "[[$T]]", exposure: "[[$T]]_{a}", values: "[[$sigma]]_{1} and [[$sigma]]_{[[$n]]}", accent: "*\u015d* and *s*" };
const read = (source) => nomenclature(source, SYMBOLS, (name) => GRAPHS[name]);
/** The symbols without a line, and the meanings that the lists of a page print, list by list. */
const missing = (source) => read(source).missing.map((m) => m.symbol);
const meanings = (source) => read(source).lists.map((l) => l.groups.flatMap((g) => g.lines.map((x) => `${x.meaning} | ${x.unit}`)));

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
  assert.deepEqual(missing('<figure data-figure="slope"></figure>'), ["\\sigma _{0}", "w"], "stress at no index is not the meaning of \\sigma_0");
});

test("the end of a section explains what its lists leave out", () => {
  assert.deepEqual(lists(`${EQ}${PLACE}<p>At $T$.</p><h2>Next</h2><p>Words.</p>`), ["Symbols in the equation: \\rate \\norton \\sigma n", "Symbols: T"]);
  assert.match(read(`<p>At $T$.</p>\n<p>Words.</p><h2>Next</h2>`).text, /^<p>At \$T\$\.<\/p>\n<symbols><\/symbols>\n<p>Words/, "it stands below the last formula");
  assert.deepEqual(missing("$x$"), ["x"], "a formula outside every block counts too");
});

test("a line holds in its section, and with the mark `page` to the end of the page", () => {
  const all = (...parts) => meanings(parts.join("")).flat(), eq = `<eq>\\sigma</eq>${PLACE}`;
  const general = "stress | MPa", own = "stress. Constant | Pa", mark = (page) => `<eq>\\sigma</eq><symbols${page}>\nsigma | Constant | Pa\n</symbols>`;
  assert.deepEqual(all(mark(""), eq, "<h2>B</h2>", eq), [own, own, general], "the first section has no rule of its own");
  assert.deepEqual(all(mark(" page"), "<h2>B</h2>", eq), [own, own]);
  assert.deepEqual(all(eq, "<h2>B</h2>", mark(" page"), "<h2>C</h2>", eq), [general, own, own], "from there on, and not above it");
  const section = "<eq>\\sigma</eq><symbols>\nsigma | At the start\n</symbols>";
  assert.deepEqual(all(mark(" page"), "<h2>B</h2>", section, "<h2>C</h2>", eq), [own, "stress. At the start | MPa", own], "a line of the section goes before one of the page");
  assert.deepEqual(all(section, eq, "<eq>\\sigma</eq><symbols>\nsigma\n</symbols>"), ["stress. At the start | MPa", "stress. At the start | MPa", general], "a name alone ends the words");
  assert.deepEqual(all("<symbols page>\n$w$ | width | m\n</symbols>", "<h2>B</h2><eq>w</eq>", PLACE), ["width | m"], "a letter of the page");
  assert.deepEqual(missing(`<h2>A</h2><eq>w</eq><symbols>\n$w$ | width | m\n</symbols><h2>B</h2><eq>w</eq>${PLACE}`), ["w"], "a letter of another section is none");
});

test("words of a later list do not reach the equation above, a typed letter does", () => {
  const source = (line) => `<eq>\\sigma\\,w</eq>${PLACE}<figure data-figure="plain"></figure><symbols>\n${line}\n</symbols><eq>\\sigma\\,w</eq>${PLACE}`;
  assert.deepEqual(meanings(source("sigma | In the figure constant\n$w$ | width | m"))[0], ["stress | MPa", "width | m"]);
});

test("a list without lines and a tag that is no list", () => {
  assert.throws(() => read("<symbols pages>\n$w$ | width | m\n</symbols>"), /not understood: <symbols pages>/);
  assert.deepEqual(read("<symbols page>\n$w$ | width | m\n</symbols><eq>w</eq>").lists.map((l) => l.groups.length), [0, 1]);
});

test("a letter in an index is a label until it is a quantity", () => {
  const symbols = (source) => read(source).lists.map((l) => l.groups.flatMap((g) => g.lines.map((x) => x.symbol)));
  const source = `<eq>\\sigma_B</eq>${PLACE}<h2>A</h2><eq>\\sigma_B</eq><symbols>\n$B$ | number | none\n</symbols>`;
  assert.deepEqual(symbols(source), [["\\sigma"], ["\\sigma", "B"]]);
});

test("the words for a review have the meanings that the page prints", () => {
  const list = (words) => `<symbols>\nT | ${words}\n</symbols>`, source = `<eq>T</eq>${list("Constant")}<h2>B</h2><eq>T</eq>${list("At the start")}<eq>T</eq>${list("At the end")}`, b = source.indexOf("<h2>"), last = source.lastIndexOf("<eq>");
  const said = (from, end) => withMeanings(read(source), from, end).split("\n").slice(1);
  assert.deepEqual(said(0, b), ["$T$ | temperature. Constant | K"]);
  assert.deepEqual(said(b, last), ["$T$ | temperature. At the start | K"], "those of the list below the text");
  assert.deepEqual(said(b, source.length), ["$T$ | temperature. At the end | K", "$T$ | temperature. At the start | K"], "and of every list in it");
  const marked = `<symbols page>\nT | Constant\n</symbols>\n<h2>B</h2><p>At $T$.</p>`;
  assert.match(withMeanings(read(marked), marked.indexOf("<h2>"), marked.length), /temperature\. Constant/);
});

test("a symbol with an index, a prime or an accent needs words of its own", () => {
  const typed = (...lines) => `<symbols>\n${lines.join("\n")}\n</symbols>`;
  for (const symbol of ["D_{0}", "D_{\\mathrm {a}}", "D'", "\\hat D"]) {
    assert.deepEqual(missing(`<eq>${symbol}</eq>${typed("$D$ | diffusion | m²/s")}`), [symbol], `${symbol} is not D`);
    assert.deepEqual(missing(`<eq>${symbol}</eq>${typed(`$D,\\ ${symbol}$ | diffusion at two places | m²/s`)}`), [], "a line of its own");
    assert.deepEqual(missing(`<eq>${symbol}</eq>${typed(`$D$ | diffusion. $${symbol}$ is that at the start | m²/s`)}`), [], "the words of the line say it");
  }
  const sigma = (formula, ...lines) => missing(`<eq>${formula}</eq>${typed(...lines)}`);
  assert.deepEqual(sigma("\\sigma_0", "sigma | $\\sigma_1$ is that at the start"), ["\\sigma _{0}"], "another index");
  assert.deepEqual(sigma("\\sigma_2+\\sigma_{k+1}", "sigma | $\\sigma_i$ belongs to the bar $i$", "$i$ | number of the bar | none"), [], "words for all values");
  assert.deepEqual(sigma("\\hat\\sigma_2", "sigma | $\\sigma_i$ belongs to the bar $i$", "$i$ | number of the bar | none"), ["\\hat \\sigma _{2}"], "but not with an accent");
  assert.deepEqual(sigma("\\sigma_2", "$\\hat\\sigma_i$ | stress of the bar $i$ at the start | MPa", "$i$ | number of the bar | none"), ["\\sigma _{2}"], "nor words for the accent");
  assert.deepEqual(sigma("\\sigma^{\\mathrm{el}}_2", "sigma | $\\sigma_i$ belongs to the bar $i$", "$i$ | number of the bar | none"), ["\\sigma ^{\\mathrm {el}}_{2}"], "nor with a label above");
  assert.deepEqual(missing(`<!-- known: i --><eq>\\sigma_i+\\sigma_{i+1}+\\sigma_k</eq>${PLACE}`), ["\\sigma _{k}"], "a letter that is known says what the index is");
  const index = typed("$\\mathrm B,\\ \\mathrm L$ | as an index: the bulk and the layer | none");
  assert.deepEqual(missing(`<eq>\\sigma_{\\mathrm B}+T_{\\mathrm L}</eq>${index}`), [], "and so does its own line");
  assert.deepEqual(lists(`<eq>\\sigma_{\\mathrm B}</eq>${index}`), ["Symbols in the equation: \\sigma \\mathrm B,\\ \\mathrm L"], "which the list then shows");
});

test("a graph is read as a formula is", () => {
  const graph = (name, ...lines) => `<figure data-figure="${name}"></figure><symbols>\n${lines.join("\n")}\n</symbols>`;
  assert.deepEqual(missing(graph("exposure", "T | At the start")), ["T_{a}"]);
  assert.deepEqual(meanings(graph("exposure", "$T_{\\mathrm{a}}$ | temperature of the exposure | °C")), [["temperature of the exposure | °C"]], "an upright index");
  assert.deepEqual(missing(graph("values", "sigma | $\\sigma_1$ is that at the start")), ["\\sigma _{n}"]);
  assert.deepEqual(missing(graph("values", "sigma | $\\sigma_1$ and $\\sigma_n$ are those at the start and at the end")), [], "a quantity as the index");
  assert.deepEqual(missing(graph("accent", "$s$ | strength | MPa")), ["s\u0302"]);
  assert.deepEqual(missing(graph("accent", "$s,\\ \\hat s$ | strength, and that of the obstacle | MPa")), []);
});

test("a symbol with its argument, its label above and its index in any order", () => {
  const typed = (line) => `<symbols>\n${line}\n</symbols>`;
  assert.deepEqual(missing(`<eq>\\sigma^{\\mathrm{el}}_i</eq>${typed("$\\sigma_i^{\\mathrm{el}}$ | stress without creep | MPa")}`), []);
  assert.deepEqual(meanings(`<eq>\\sigma^{\\mathrm{el}}_i</eq>${typed("$\\sigma_i^{\\mathrm{el}}$ | stress without creep | MPa")}`), [["stress without creep | MPa"]]);
  assert.deepEqual(meanings(`<!-- known: r --><h2>A</h2><eq>r</eq>${typed("$r$ | distance | m")}<eq>\\sigma_r</eq>${typed("sigma | $\\sigma_r$ is that in the direction $r$")}`)[1], ["stress. $\\sigma_r$ is that in the direction $r$ | MPa"], "a known letter in an index is a label");
});

test("a symbol without a line and a line without a use are found", () => {
  const { missing: without, unused } = read("<h2>A</h2><eq>x+\\sigma</eq><symbols>\n$y$ | width | m\n</symbols>");
  assert.deepEqual([without, unused.map((l) => l.symbol)], [[{ symbol: "x", section: "A" }], ["y"]]);
  assert.deepEqual(missing("<!-- known: x k --><eq>x+\\sigma_{k}</eq>"), [], "a letter that the page calls known");
  assert.deepEqual(missing("<eq>\\sigma=3\\ \\mathrm{kJ/(m^2\\,h)}</eq>"), [], "a unit is no symbol");
  assert.deepEqual(missing("<eq>\\Delta\\sigma+\\Delta T</eq>"), [], "\\Delta before a symbol is a sign");
});

test("the words for a review are the text with the meanings, without the places of the lists", () => {
  const label = (source) => withMeanings(read(source), 0, source.length);
  const text = "<p>The $\\rate$ rises.</p>", with_ = `<p>The $\\rate$ rises.</p>${PLACE}`;
  assert.equal(label(text), "<p>The $\\rate$ rises.</p>\n$\\rate$ | creep rate | 1/h");
  assert.equal(label(with_), label(text), "a list more or less changes nothing");
  assert.equal(label(`<div>${text}\n${PLACE}</div>`), label(`<div>${text}</div>`), "nor does the line that it stands on");
  const rate = (changes) => nomenclature(text, { ...SYMBOLS, rate: { ...SYMBOLS.rate, ...changes } }, () => ""), said = (changes) => withMeanings(rate(changes), 0, text.length);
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

test("the line of a symbol with a label above is not that of the letter with the same index", () => {
  const label = "$S_i^{\\mathrm{el}}$ | strength without creep | MPa", actual = "$S_i$ | strength at the point | MPa";
  assert.deepEqual(missing(`<eq>S_i</eq><symbols>\n${label}\n</symbols>`), ["S"]);
  assert.deepEqual(meanings(`<eq>S_i</eq><symbols>\n${actual}\n${label}\n</symbols>`), [["strength at the point | MPa"]]);
  assert.deepEqual(meanings(`<eq>S_i^{\\mathrm{el}}</eq><symbols>\n${actual}\n${label}\n</symbols>`), [["strength without creep | MPa"]]);
});
