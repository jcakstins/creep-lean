// Tests of the build: node --test test.js
const test = require("node:test"), assert = require("node:assert"), fs = require("fs"), os = require("os"), path = require("path");
const { arrange, visible, proofLabels, open } = require("./lib/model"), { render, navigation, document } = require("./lib/page"), rules = require("./lib/rules"), { catalogue } = require("./lib/references"), { markup, listed } = require("./lib/symbols"), { nomenclature, withMeanings } = require("./lib/nomenclature");

const chapter = (slug, ...pages) => ({ slug, title: slug, short: slug, about: "about", pages: pages.map((p) => ({ slug: p, title: p, short: p, about: "about" })) });
const part = (title, ...chapters) => ({ title, about: "about", chapters });
const BOOK = { title: "Book", about: "about", repository: "https://example.org/", front: { slug: "index", title: "Overview", short: "Overview" } };

const SYMBOLS = {
  sigma: { symbol: "\\sigma", meaning: "applied stress", unit: "MPa" },
  n: { symbol: "n", meaning: "stress exponent", unit: "none" },
  rate: { symbol: "\\dot{\\varepsilon}^{\\mathrm{c}}", meaning: "creep rate", unit: "1/h" },
  minrate: { symbol: "\\rate_{\\min}", meaning: "minimum creep rate", unit: "1/h" },
  rapid: { symbol: "\\n_{\\mathrm{i}}", meaning: "exponent at constant state", unit: "none" },
  speed: { symbol: "v", meaning: "speed of the crack tip", unit: "m/h" },
  glide: { symbol: "v", meaning: "velocity of a dislocation", unit: "m/s" },
};

const list = (...lines) => `<symbols>\n${lines.join("\n")}\n</symbols>`;

/** A small book in a temporary folder. */
function small(parts, pages, graphs = {}, works = [], lean = {}, symbols = SYMBOLS) {
  const folder = fs.mkdtempSync(path.join(os.tmpdir(), "book-"));
  for (const sub of ["pages", "graphs", "data"]) fs.mkdirSync(path.join(folder, sub));
  fs.writeFileSync(path.join(folder, "book.json"), JSON.stringify({ ...BOOK, parts }));
  fs.writeFileSync(path.join(folder, "symbols.json"), JSON.stringify(symbols));
  fs.writeFileSync(path.join(folder, "data/references.json"), JSON.stringify(works));
  fs.writeFileSync(path.join(folder, "data/lean.json"), JSON.stringify(lean));
  for (const [slug, text] of Object.entries(pages)) fs.writeFileSync(path.join(folder, "pages", `${slug}.html`), text);
  for (const [name, text] of Object.entries(graphs)) fs.writeFileSync(path.join(folder, "graphs", name), text);
  return { model: open(folder), folder };
}

test("numbers follow from the order, and a new chapter moves the later ones", () => {
  const numbers = (...parts) => Object.fromEntries(arrange({ ...BOOK, parts }).map((p) => [p.slug, p.number]));
  const first = part("One", chapter("a", "a1")), last = part("Two", chapter("b", "b1", "b2"));
  assert.deepEqual(numbers(first, last), { index: "", a: "1", a1: "1.1", b: "2", b1: "2.1", b2: "2.2" });
  assert.equal(numbers(first, part("New", chapter("c")), last).b2, "3.2");
  assert.throws(() => numbers(first, first), /twice/);
});

test("references are words with the number, and links outside links and headings", () => {
  const { model, folder } = small([part("One", chapter("a", "a1"), chapter("b"))], {
    a: '<eq id="first">1</eq><eq id="second">2</eq>',
    a1: '<h2>To [[b]]</h2>See [[a]], [[^a1]], [[#b]], [[a:second]] and <a href="b.html">all of [[b]]</a>. <eq id="own">3</eq> Use [[:own]].',
  });
  const html = render(model, "a1", folder);
  for (const text of ['<h2>To chapter\u00a02</h2>', '<a href="a.html">chapter\u00a01</a>', '<a href="a1.html">Section\u00a01.1</a>', '<a href="b.html">2</a>', '<a href="a.html#eq-second">(2)</a>', '<a href="b.html">all of chapter\u00a02</a>', '<a href="#eq-own">(1)</a>', 'id="eq-own"', '<span class="no">(1)</span>'])
    assert.ok(html.includes(text), text);
});

test("a library of Lean is its file and the files of its folder", () => {
  const { model, folder } = small([part("One", chapter("a"))], { a: "" });
  fs.mkdirSync(path.join(folder, "Notes"));
  for (const file of ["Notes.lean", "Notes/Steps.lean", "Notes/readme.txt"]) fs.writeFileSync(path.join(folder, file), "");
  assert.deepEqual(model.libraries(), ["Notes.lean", "Notes/Steps.lean"]);
});

test("a list of symbols has symbol, meaning and unit, and a bar inside a formula separates nothing", () => {
  const { model, folder } = small([part("One", chapter("a"))], { a: "$\\sigma\\,x\\,|z|$<symbols>\n$x$ | size of $|y|$ here | MPa\n$|z|$ | number | none\n</symbols>" });
  const html = render(model, "a", folder);
  assert.equal(html.match(/<dt>/g).length, 3);
  assert.ok(html.includes("here [MPa]") && html.includes("number (no dimension)") && html.includes("applied stress [MPa]"));
  const other = small([part("One", chapter("a"))], { a: "$\\sigma$<symbols>\nsigma | Divided by the yield stress | none\n</symbols>" });
  assert.ok(render(other.model, "a", other.folder).includes("applied stress. Divided by the yield stress (no dimension)"), "a page can give another unit");
  const same = small([part("One", chapter("a"))], { a: "<symbols>\nsigma | In tension | MPa\n</symbols>" });
  assert.throws(() => render(same.model, "a", same.folder), /this unit of sigma stands in symbols.json/);
  const wrong = small([part("One", chapter("a"))], { a: "<symbols>\n$x$\n</symbols>" });
  assert.throws(() => render(wrong.model, "a", wrong.folder), /symbol line/);
});

test("files of the repository are linked, and a missing one stops the build", () => {
  const { model, folder } = small([part("One", chapter("a", "b"))], { a: '<h2>[[=b]]</h2><file path="A.lean"></file>', b: '<file path="none.txt"></file>' });
  fs.writeFileSync(path.join(folder, "A.lean"), "");
  const html = render(model, "a", folder);
  assert.ok(html.includes(`<h2>${model.bySlug.b.title}</h2>`) && html.includes(`<a href="${model.book.repository}A.lean">A.lean</a>`));
  assert.throws(() => render(model, "b", folder), /no file/);
});

test("a table of numbers is taken from a file that a program wrote", () => {
  const table = '<datatable file="numbers" name="flux"></datatable>';
  const { model, folder } = small([part("One", chapter("a"))], { a: table });
  assert.throws(() => render(model, "a", folder), /numbers.json/);
  fs.writeFileSync(path.join(folder, "data/numbers.json"), JSON.stringify({ tables: { flux: { head: ["Test", "$n$"], rows: [["EFU-1", "−3"], ["all", ""]] } } }));
  const html = render(model, "a", folder);
  assert.ok(html.includes('<th>Test</th><th class="n">') && html.includes('<td>EFU-1</td><td class="n">−3</td>'));
});

test("an unknown page or equation stops the build", () => {
  const { model, folder } = small([part("One", chapter("a"), chapter("b"))], { a: "[[c]]", b: "[[a:none]]" });
  assert.throws(() => render(model, "a", folder), /no page c/);
  assert.throws(() => render(model, "b", folder), /no equation none/);
});

test("captions of graphs use the equations of the page that shows the graph", () => {
  const { model } = small([part("One", chapter("a"), chapter("b"))], { a: '<eq id="x">1</eq>', b: '<eq id="y">1</eq><eq id="x">2</eq><figure data-figure="g"></figure>' }, { "g.js": 'Book.figure("g", { caption: "equation [[:x]] of [[b]], not [[1, 2]]" })' });
  assert.match(model.graphText("g.js"), /equation \(2\) of chapter\u00a02, not \[\[1, 2\]\]/);
});

const work = (key, year, ...authors) => ({ key, authors, year, title: `Title of ${key}`, journal: "Journal", volume: "7", pages: "1–9", doi: `10.1/${key}` });
const WORKS = [
  work("frost-1982", 1982, "H. J. Frost", "M. F. Ashby"),
  work("evans-2014", 2014, "M. Evans"),
  work("evans-2025", 2025, "M. Evans"),
  work("abe-2007a", 2007, "F. Abe", "K. Yagi", "C. Ito"),
  work("abe-2007b", 2007, "F. Abe", "K. Yagi", "C. Ito"),
];
const ONE = [part("One", chapter("a"), chapter("b"))], REST = "<references>\nfrost-1982\nevans-2014\nevans-2025\nabe-2007a\nabe-2007b\n</references>";

test("the words of a citation come from the data of the work, and lead to its entry", () => {
  const { model } = small(ONE, { a: REST }, {}, WORKS), text = (source) => model.plainReferences(source, "a");
  assert.equal(text("[[@frost-1982]], [[@frost-1982()]], [[@evans-2014(p. 3)]]"), "Frost and Ashby 1982, Frost and Ashby (1982), Evans (2014, p. 3)");
  assert.equal(text("[[@evans-2014 evans-2025]], [[@evans-2014 evans-2025()]]"), "Evans 2014, 2025, Evans (2014, 2025)");
  assert.equal(text("[[@abe-2007b]], [[@abe-2007a abe-2007b()]]"), "Abe et al. 2007b, Abe et al. (2007a, 2007b)");
  assert.equal(model.linkReferences("[[@evans-2014 evans-2025(p. 3)]] <h3>[[@evans-2014]]</h3>", "a"), '<a href="#ref-evans-2014">Evans (2014</a>, <a href="#ref-evans-2025">2025</a>, p. 3) <h3>Evans 2014</h3>');
  assert.equal(model.linkReferences('<status kind="assumed">[[@evans-2014]]</status><status kind="proved">[[@evans-2014]]</status>', "a"), '<status kind="assumed"><a href="#ref-evans-2014">Evans 2014</a></status><status kind="proved">Evans 2014</status>');
  assert.throws(() => text("[[@evans-2013]]"), /no work evans-2013/);
  assert.throws(() => text("[[@evans-2014 frost-1982]]"), /frost-1982 has other names/);
  assert.throws(() => catalogue([WORKS[0], WORKS[0]]), /frost-1982 occurs twice/);
});

test("the list of a page holds the works of its text, of its graphs and of its own lines", () => {
  const graph = 'Book.figure("g", { draw() {}, caption: () => "Data of [[@evans-2014()]]" })', page = '[[@frost-1982]] <figure data-figure="g"></figure><references>\nfrost-1982 | See [[b]].\nevans-2025\n</references>';
  const { model, folder } = small(ONE, { a: page, b: "<bibliography></bibliography>" }, { "g.js": graph }, WORKS.slice(0, 3));
  const entries = (slug) => render(model, slug, folder).match(/<li id="ref-.*<\/li>/g);
  assert.deepEqual(model.faults, []);
  assert.match(model.graphText("g.js"), /Data of Evans \(2014\)/);
  assert.deepEqual(entries("a").map((e) => e.match(/ref-([^"]+)/)[1]), ["evans-2014", "evans-2025", "frost-1982"]);
  assert.equal(entries("a")[2], '<li id="ref-frost-1982">H. J. Frost and M. F. Ashby, Title of frost-1982, <i>Journal</i> 7, 1–9, 1982, <a href="https://doi.org/10.1/frost-1982">doi:10.1/frost-1982</a>. See <a href="b.html">chapter\u00a02</a>.</li>');
  assert.match(entries("b")[0], /\. Cited in <a href="a.html">1<\/a>\.<\/li>$/);
});

test("a book is printed without a journal, and an address with the name of its site", () => {
  const book = { key: "hull-2011", authors: ["D. Hull", "D. J. Bacon"], year: 2011, title: "Dislocations", publisher: "Press", url: "https://www.example.org/file.pdf" };
  const { model, folder } = small(ONE, { a: "[[@hull-2011]] <references></references>" }, {}, [book]);
  assert.ok(render(model, "a", folder).includes('D. Hull and D. J. Bacon, <i>Dislocations</i>, Press, 2011, <a href="https://www.example.org/file.pdf">example.org</a>.</li>'));
});

test("faults of the lists: no list, an empty list, a work without a citation, a citation outside of the graphs", () => {
  const faults = (pages, graphs) => small(ONE, pages, graphs, WORKS.slice(0, 1)).model.faults;
  assert.deepEqual(faults({ a: "[[@frost-1982]]" }), ["a: the page cites works and has no <references></references>"]);
  assert.deepEqual(faults({ a: "<references></references>" }), ["a: <references></references> is empty", "data/references.json: no page cites frost-1982"]);
  assert.match(faults({ a: "<references>frost-1982</references>" }, { "g.js": "// [[@frost-1982]]" })[0], /g.js: frost-1982 is cited outside/);
  const { model, folder } = small(ONE, { a: "<references>\nFrost 1982\n</references>" });
  assert.throws(() => render(model, "a", folder), /no work Frost 1982/);
});

test("rules: a work is not cited by hand", () => {
  const typed = (text) => rules.citationsAreNotTyped(text, catalogue(WORKS)).map((t) => t.match(/"(.*)"/)[1]);
  assert.deepEqual(typed("Evans 2014, Evans (2025, p. 3), Frost and Ashby (1982), Abe et al. 2007"), ["Frost and Ashby (1982", "Evans 2014", "Evans (2025", "Abe et al. 2007", "Abe et al. 2007"]);
  assert.deepEqual(typed('<a href="https://doi.org/10.1/EVANS-2014">report</a>'), ["10.1/evans-2014"]);
  assert.deepEqual(typed("[[@evans-2014]], Evans, and McEvans 2014, in 2014 <code>Evans 2014</code>"), []);
});

test("every label of a proved statement names its theorems", () => {
  const box = (by, id = "") => `<div class="statement"${id}><h3>S</h3><status kind="proved"${by}></status></div>`, lean = (n) => `<lean name="${n}"></lean>`;
  const names = (source) => proofLabels(source).map((l) => [l.title, l.theorems, l.missing]);
  assert.deepEqual(names(box(' by="two one"') + lean("one") + lean("two")), [["S", ["two", "one"], []]]);
  assert.deepEqual(names("<h2>A</h2>" + box(' by="two"', ' id="s"') + '<h4>B</h4><status kind="proved" by="one">Proved: x</status>' + lean("one")), [["S", ["two"], ["two"]], ["B", ["one"], []]]);
  assert.deepEqual(names('<table><tr><td><status kind="proved"></status></td></tr></table>'), []);
  const labelled = (source) => rules.statementsAreLabelled(source, (name) => name !== "definition");
  assert.deepEqual(labelled(box(' by="one"') + box(' by="one"') + lean("one")), []);
  assert.deepEqual(labelled(box("", ' id="s"') + lean("one")), ['label below "S" names no theorem: <status kind="proved" by="…">']);
  assert.deepEqual(labelled('<div class="statement" id="s"><h3>S</h3><p>x</p></div>'), ['statement "S" has no status']);
  assert.deepEqual(labelled(box(' by="one"') + lean("one") + lean("definition") + lean("two")), ['label below "S" does not name two, which stands beside it']);
  assert.deepEqual(labelled(box(' by="one"') + lean("one") + "<h3>Proof</h3>" + lean("two")), []);
});

test("a label that no check would see stops the build", () => {
  const lean = { "N.t": { kind: "theorem", file: "F.lean", line: 1, doc: "", statement: "N.t : 1 = 1", rests: [], example: "" } };
  const build = (source, chapters = [chapter("a")]) => {
    const { model, folder } = small([part("One", ...chapters)], { a: source }, {}, [], lean);
    fs.writeFileSync(path.join(folder, "data/t.json"), JSON.stringify({ tables: { t: { head: ["x"], rows: [['<status kind="proved"></status>']], text: true } } }));
    return render(model, "a", folder);
  };
  const shown = '<lean name="N.t"></lean>';
  build(`<h2>T</h2><status kind="proved" by="N.t"></status>${shown}<table><tr><td><a href="#lean-N.t">T</a> <status kind="proved"></status></td></tr></table><status kind="open">Conjecture, not proved</status>`);
  for (const label of ['<status by="N.t" kind="proved">', "<status kind='proved'>", '<status  kind="proved">', '<status kind="proved"\n by="N.t">', '<STATUS kind="proved">', '<span class="status proved">', "<b class='status'>"])
    assert.throws(() => build(`<h2>T</h2>${label}Proved</status>${shown}`), /label not understood/, label);
  assert.throws(() => build('<h2>T</h2><status kind="computed">Proved in Lean 4</status>'), /of the kind "computed" says/);
  assert.throws(() => build('<table><tr><td>Claim</td><td><status kind="proved"></status></td></tr></table>'), /no link to its statement/);
  assert.throws(() => build('<datatable file="t" name="t"></datatable>'), /no link to its statement/);
  const about = { ...chapter("a", "b"), pages: [{ slug: "b", title: "b", short: "b", about: '<status kind="proved" by="N.t"></status>' }] };
  assert.throws(() => build(`<sections></sections>${shown}`, [about]), /outside of the source/);
});

test("a label speaks for the text from its heading to the next one", () => {
  const source = '<h2>A</h2><p>before</p><div><status kind="proved" by="N.t"></status><div>in</div><p>after</p></div><h3>B</h3><p>other</p>';
  assert.match(proofLabels(source)[0].text, /^<h2>A.*before.*in.*after/);
  assert.doesNotMatch(proofLabels(source)[0].text, /other/);
  assert.deepEqual(proofLabels(visible(`<h2>A</h2><!-- ${source} -->`)), []);
  assert.equal(proofLabels(visible('<h2>A</h2><status kind="proved"<!-- x --> by="N.t"></status>')).length, 1);
});

test("a statement in any frame has a label", () => {
  for (const frame of ['<div id="s" class="statement">', "<div class='statement'>", '<div class="wide statement">'])
    assert.deepEqual(rules.statementsAreLabelled(`${frame}<h3>S</h3><p>x</p></div>`), ['statement "S" has no status'], frame);
  assert.deepEqual(rules.statementsAreLabelled('<div class="statement"><p>x</p></div>'), ['statement "" has no status']);
});

test("a Lean statement is shown as Lean reads it, with links to its definitions, its case and its file", () => {
  const said = (kind, line, statement, rests = [], example = "") => ({ kind, file: "f/F.lean", line, doc: "Comment.", statement, rests, example });
  const lean = { "N.t": said("theorem", 3, "theorem N.t (h : a < d) : True", ["N.d", "N.e"], "N.Example.t"), "N.d": said("def", 1, "def N.d : Nat := 3"), "N.e": said("def", 2, "def N.e : Nat := 4"), "N.Example.t": said("theorem", 9, "theorem N.Example.t : True") };
  const show = (source) => {
    const { model, folder } = small([part("One", chapter("a"))], { a: source }, {}, [], lean);
    return render(model, "a", folder);
  };
  const html = show('<h2>T</h2><status kind="proved" by="N.t"></status><lean name="N.t"></lean><lean name="N.d"></lean>');
  for (const text of ["<pre>/-- Comment. -/\ntheorem N.t (h : a &lt; d) : True</pre>", '<a href="#lean-N.d"><code>N.d</code></a>', '<a href="https://example.org/f/F.lean#L2"><code>N.e</code></a>', 'A case with numbers is <a href="https://example.org/f/F.lean#L9">', '<a class="status proved" href="#lean-N.t">'])
    assert.ok(html.includes(text), text);
  assert.equal(html.match(/<h2>T<\/h2>|class="status proved"/g).join(), '<h2>T</h2>,class="status proved"');
  assert.throws(() => show('<lean name="N.missing"></lean>'), /no N.missing in data/);
  assert.throws(() => show('<h2>T</h2><status kind="proved" by="N.d"></status><lean name="N.d"></lean>'), /no theorem N.d/);
});

test("rules: undefined symbols and typed numbers", () => {
  const defined = (source, symbols = SYMBOLS) => rules.listsAreComplete(nomenclature(source, symbols, () => ""), symbols);
  assert.deepEqual(defined("$\\sigma^k$<symbols>\n$k$ | exponent | none\n</symbols>"), []);
  assert.match(defined("$\\sigma^k\\,\\speed\\,v$")[0], /: k v$/, "a typed letter is not the quantity");
  assert.deepEqual(defined("$\\sigma_{v}$<symbols>\nsigma | $\\sigma_v$ is that of the volume\n</symbols>"), [], "but it is a label in an index");
  assert.match(defined("<h2>A</h2>$\\sigma_{v}$")[0], /^symbols without a definition in "A": \\sigma _\{v\}$/, "and no list leaves the index out");
  assert.deepEqual(defined("$|\\sigma|$<symbols>\n$|\\sigma|$ | size of the stress | MPa\n</symbols>"), []);
  const slope = { ...SYMBOLS, n: { ...SYMBOLS.n, meaning: "slope of $\\rate$ against $w$" } };
  assert.match(defined("$n$", slope)[0], /: w$/, "the meaning of n contains both");
  assert.match(defined("$\\sigma$<symbols>\nsigma\n</symbols>")[0], /line sigma: a list has the quantities/);
  assert.match(defined("$\\sigma$<symbols>\nn | Constant\n</symbols>")[0], /line n: nothing on this page uses it/);
  assert.equal(rules.numbersAreNotTyped("In 1982, see section 4.1 and equation (3)").length, 2);
  assert.deepEqual(rules.numbersAreNotTyped("Frost and Ashby 1982, <work>chapter 2</work>, and [[a]]"), []);
});

test("a page, its check and the words for its review have the same lists", () => {
  const page = `<!-- known: r k --><h2>A</h2><status kind="proved" by="N.t"></status><lean name="N.t"></lean><eq>\\sigma_r\\,w_k</eq>${list("$w_k$ | weight of the ring $k$ | none", "sigma | $\\sigma_r$ is the radial one")}<datatable file="d" name="t"></datatable><eq>r</eq>${list("$r$ | radius | m")}`;
  const { folder } = small([part("One", chapter("a"))], { a: page }, {}, [], { "N.t": { kind: "theorem", file: "f/F.lean", line: 3, doc: "", statement: "theorem N.t : True", rests: [], example: "" } });
  fs.writeFileSync(path.join(folder, "data/d.json"), JSON.stringify({ tables: { t: { head: ["$\\speed$"], rows: [["1"]] } } }));
  const model = open(folder), here = model.symbolsOf("a"), html = render(model, "a", folder), shown = here.lists.flatMap((l) => l.groups.flatMap((g) => g.lines.map((x) => x.meaning.split(/[. ]/)[0])));
  assert.deepEqual(shown, ["applied", "weight", "radius", "speed"], "r is known, so that no list has it in an index, and the table of data/ has a symbol");
  assert.deepEqual([...html.matchAll(/<dd>(\w+)/g)].map((m) => m[1]), shown);
  assert.equal(model.symbolsOf("a"), here, "one description of the page for all that ask");
  const [{ from, end }] = proofLabels(here.text);
  assert.deepEqual(withMeanings(here, from, end).split("\n").slice(1).map((l) => l.split(" | ")[1].split(/[. ]/)[0]).sort(), [...shown].sort());
  const program = (file) => fs.readFileSync(path.join(__dirname, file), "utf8");
  for (const file of ["lib/page.js", "lib/claims.js", "check.js"]) assert.ok(program(file).includes("symbolsOf(") && !/\bnomenclature\(/.test(program(file)), `${file} makes no lists`);
});

test("a list that shows nothing prints nothing", () => {
  const { model, folder } = small([part("One", chapter("a"))], { a: "<symbols page>\n$w$ | width | m\n</symbols><p>At $w$.</p>" });
  assert.equal(render(model, "a", folder).split('<div class="symbols">').length, 2);
});

test("rules: a typed line for a quantity of symbols.json, and two lines for one symbol", () => {
  const typed = (line) => rules.quantitiesAreNamed(`$\\sigma$${list(line)}`, SYMBOLS).join();
  assert.match(typed("$\\sigma(\\zeta)$ | stress at the rate $\\zeta$ | MPa"), /\\sigma is the name of a quantity/, "also with an argument");
  assert.equal(typed("sigma | $\\sigma(\\zeta)$ is that at the rate $\\zeta$"), "");
  const once = (source) => rules.listsNameOnce(nomenclature(source, SYMBOLS, () => ""), SYMBOLS);
  const pair = nomenclature(`<eq>p\\,m</eq>${list("$m$ | number of casts | none", "$m,\\ p$ | number of tested and of other casts | none")}`, SYMBOLS, () => "");
  assert.deepEqual([rules.listsNameOnce(pair, SYMBOLS), rules.listsAreComplete(pair, SYMBOLS)], [[], ["symbol line m: nothing on this page uses it"]], "a letter and a pair with this letter");
  assert.match(once(`<eq>\\speed_0+v_0</eq>${list("$\\speed_0$ | speed at the start | m/h", "$v_0$ | volume | m³")}`)[0], /^list 1: v_\{0\} has the lines "speed at the start" and "volume"$/, "a name and a letter that print alike");
  assert.deepEqual(once(`<eq>m+p</eq>${list("$m,\\ p$ | number of tested and of other casts | none")}`), []);
});

test("the contents name each part, and open the chapter of the page", () => {
  const { model } = small([part("One", chapter("a", "a1")), part("Two", chapter("b", "b1"))], { a: "", a1: "", b: "", b1: "" });
  const html = navigation(model, "a1");
  assert.ok(html.includes("<span>Two</span>") && html.includes('aria-current="page">1.1 a1') && !html.includes("b1"));
});

test("a change in symbols.json reaches the formulas, the lists and the graphs", () => {
  const page = `<p>$\\speed$</p>${list("speed | Constant in time")}<eq>\\minrate</eq>${list()}<figure data-figure="f"></figure>`, graph = 'Book.figure("f", { draw() {} }); "speed [[$speed]], [[$minrate]] and 10^{[[$n]]}"';
  const show = (symbols) => {
    const { model, folder } = small([part("One", chapter("a"))], { a: page }, { "a.js": graph }, [], {}, symbols);
    return [render(model, "a", folder), model.graphText("a.js")];
  };
  const [html, drawn] = show(SYMBOLS);
  assert.match(html, /<dd>speed of the crack tip\. Constant in time \[m\/h\]<\/dd>/);
  assert.match(html, /<dd>minimum creep rate \[1\/h\]<\/dd>/);
  assert.ok(drawn.includes('"speed *v*, @^{c}_{min} and 10^{n}"'), drawn);

  const [later, redrawn] = show({ ...SYMBOLS, speed: { symbol: "\\dot a", meaning: "growth rate", unit: "mm/h" }, rate: { ...SYMBOLS.rate, symbol: "r" } });
  const tex = (text) => [...text.matchAll(/<annotation[^>]*>([^<]*)</g)].map((m) => m[1].replace(/[\s{}]/g, ""));
  assert.deepEqual(tex(html), ["v", "v", "\\dot\\varepsilon^\\mathrmc_\\min", "\\dot\\varepsilon^\\mathrmc_\\min"]);
  assert.deepEqual(tex(later), ["\\dota", "\\dota", "r_\\min", "r_\\min"]);
  assert.match(later, /growth rate\. Constant in time \[mm\/h\]/);
  assert.ok(redrawn.includes('"speed *a\u0307*, *r*_{min} and 10^{n}"'), redrawn);
});

test("symbols.json: a name is a word that KaTeX does not know, and an entry is complete", () => {
  const show = (symbols, page = "") => {
    const { model, folder } = small([part("One", chapter("a"))], { a: page }, {}, [], {}, { ...SYMBOLS, ...symbols });
    return render(model, "a", folder);
  };
  const entry = { symbol: "w", meaning: "width", unit: "m" };
  assert.throws(() => show({ frac: entry }), /frac is a command of KaTeX/);
  assert.throws(() => show({ "a.width": entry }), /a name consists of letters/);
  assert.throws(() => show({ width: { symbol: "w", meaning: "width" } }), /needs a symbol, a meaning and a unit/);
  assert.throws(() => show({}, list("width")), /unknown symbol width/);
  assert.throws(() => show({}, list("speed", "speed | Constant")), /speed: it stands twice in one list/);
  assert.throws(() => show({}, list("speed | Constant | m/h")), /this unit of speed stands in symbols.json/);
});

test("a formula keeps its words, and a symbol can be that of another quantity with a sign", () => {
  const symbols = { ...SYMBOLS, sigma: { ...SYMBOLS.sigma, symbol: "\\bar\\sigma" } };
  const { model, folder } = small([part("One", chapter("a"))], { a: "$\\sigma_{\\mathrm{n}}\\text{ in }\\mathrm n$" }, {}, [], {}, { ...symbols, n: { ...symbols.n, symbol: "N" } });
  assert.match(render(model, "a", folder), /\\bar\\sigma\s*_\{\\mathrm\{n\}\}\\text\{ in \}\\mathrm n</);
});

test("the symbol of a graph follows from that of the formulas", () => {
  const drawn = (symbol) => markup("x", { ...SYMBOLS, x: { symbol } });
  const cases = { "\\rate_{\\min}": "@^{c}_{min}", "C^{*}": "*C*^{*}", "\\n_{\\mathrm i}": "*n*_{i}", "\\bar\\sigma": "*σ\u0304*", "\\Omega": "Ω", "\\varPi": "*Π*", "\\Delta\\speed": "Δ*v*", "C(t)": "*C*(*t*)" };
  for (const [symbol, text] of Object.entries(cases)) assert.equal(drawn(symbol), text, symbol);
  const { model } = small([part("One", chapter("a"))], { a: "" }, { "a.js": '"[[$vector]]"' }, [], {}, { vector: { symbol: "\\boldsymbol{r}", meaning: "position", unit: "m" } });
  assert.throws(() => model.graphText("a.js"), /a graph cannot draw the symbol of vector/);
});

test("rules: a quantity of symbols.json is named, not typed", () => {
  const faults = (source) => rules.quantitiesAreNamed(source, SYMBOLS);
  assert.deepEqual(faults(`${list("rapid", "minrate", "$n_0$ | value at the start | none")}$\\rapid\\gt n_0\\;\\minrate_1\\;\\int_{i}\\mathrm{i}$`), []);
  assert.match(faults("$n_{\\mathrm i}$")[0], /write \\rapid$/);
  assert.match(faults("$\\dot\\varepsilon^{\\mathrm{c}}_{\\min}$").join(), /write \\minrate$/);
  assert.match(faults("the exponent <i>n</i>")[0], /write a formula/);
  assert.match(faults(list("$n$ | exponent of the life | none"))[0], /^n is the name of a quantity/);
});

/** What a page shows if its lists have these lines. */
const shown = (...lines) => ({ shown: listed(list(...lines), SYMBOLS) });

test("rules: a symbol stands for one quantity on a page", () => {
  const faults = (...lines) => rules.symbolsAreUnique(shown(...lines), SYMBOLS);
  assert.deepEqual(faults("speed", "$w$ | width | m"), []);
  assert.match(faults("speed", "glide | In step 2")[0], /v stands for speed and glide/);
  assert.deepEqual(faults("speed | In step 1", "glide | In step 2"), []);
  assert.match(faults("speed", "$v$ | volume of the bar | m³")[0], /v stands for speed and for "volume of the bar"/);
  assert.deepEqual(faults("speed", "$v$ | variable of integration | m"), []);
});

test("rules: a graph names the quantities of its page", () => {
  const faults = (text) => rules.graphsNameQuantities(text, shown("speed", "rapid"), SYMBOLS);
  assert.deepEqual(faults("[[$speed]] and *n* at 2 * v * x"), [], "the page does not name n");
  assert.match(faults("speed *v*")[0], /write \[\[\$speed\]\]/);
  assert.match(faults("*n*_{i}")[0], /write \[\[\$rapid\]\]/);
});

test("rules: a quantity of two pages stands in symbols.json, and every quantity there is used", () => {
  const { sigma, n } = SYMBOLS, width = "$w$ | width of the plate | m", variable = "$w$ | variable of integration | m";
  assert.deepEqual(rules.sharedQuantities({ a: shown("sigma", width, variable), b: shown("n", variable) }, { sigma, n }), []);
  const faults = rules.sharedQuantities({ a: shown("sigma", width), b: shown(width) }, { sigma, n });
  assert.match(faults[0], /is defined on a and b: give it a name/);
  assert.match(faults[1], /no page uses n/);
});

test("the test of a model is not a graph", () => {
  const { model } = small([part("One", chapter("a"))], { a: "" }, { "g.js": "", "g.test.js": "" });
  assert.deepEqual(model.list("graphs", ".js"), ["g.js"]);
});

test("a page gets the solver only if one of its graphs calls it", () => {
  const graph = (name, text) => `Book.figure("${name}", { draw: () => ${text} });`, page = (name) => `<figure data-figure="${name}"></figure>`;
  const { model, folder } = small([part("One", chapter("a", "b"))], { a: page("f"), b: page("g") }, { "f.js": graph("f", "Book.solve(() => [0], [1], [0, 1])"), "g.js": graph("g", "0") });
  const solver = '<script src="book.js"></script>\n<script src="solve.js"></script>\n<script src="graphs/f.js"></script>';
  assert.ok(document(model, "a", folder).includes(solver) && !document(model, "b", folder).includes("solve.js"));
});

test("rules: a page opens quickly, with its scripts and data", () => {
  const faults = (page, script) => rules.pagesOpenQuickly(`${"x".repeat(page)}<script src="a.js"></script>`, () => script);
  assert.deepEqual(faults(1000, 1000), []);
  assert.match(faults(2e6, 0)[0], /the page has 2000 kB/);
  assert.match(faults(0, 4e5)[0], /scripts and data have 400 kB/);
});
