// The one description of the book: pages and their order, numbers, references, works, symbols, labels, Lean statements.
// build.js writes the pages from it and check.js compares the pages with it. Nothing here draws or writes a file.
const fs = require("fs"), path = require("path");
const { visible } = require("./formulas"), { words } = require("./graphs"), { nomenclature } = require("./nomenclature"), { withTables } = require("./tables"), { CITATION, catalogue, cite, cited, listFaults } = require("./references"), { quantities, inGraph } = require("./symbols");

const KINDS = {
  proved: "Proved in Lean 4",
  computed: "Computed",
  data: "Supported by data",
  assumed: "Assumption, with source",
  open: "Open question",
};
const ROMAN = ["I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X"];
// [[slug]] section 4.1   [[^slug]] Section 4.1   [[#slug]] 4.1   [[=slug]] its title
// [[slug:name]] (3), an equation of that page   [[:name]] an equation of this page
const REFERENCE = /\[\[([#^=]?)([a-z][a-z0-9-]*)?(?::([a-z0-9][a-z0-9-]*))?\]\]/g;
// Parts of a page in which a reference or a citation stays plain text, because they are links or headings themselves
const PLAIN = 'a|status(?= kind="proved")|h\\d|eq';

/** Places every page: number, part, chapter and neighbours follow from the order in book.json. */
function arrange(book) {
  const pages = [{ ...book.front, number: "", chapter: null, part: null }];
  let chapterNumber = 0;
  book.parts.forEach((part, p) => {
    for (const chapter of part.chapters) {
      chapterNumber += 1;
      const place = { part: { ...part, number: ROMAN[p] }, chapter };
      pages.push({ ...chapter, ...place, number: `${chapterNumber}` });
      (chapter.pages || []).forEach((page, s) => pages.push({ ...page, ...place, number: `${chapterNumber}.${s + 1}` }));
    }
  });
  const twice = pages.map((p) => p.slug).filter((s, i, all) => all.indexOf(s) !== i);
  if (twice.length) throw new Error(`book.json: ${twice[0]} occurs twice`);
  return pages;
}

/** Names of the numbered equations of a page, in order. The number of an equation is its place. */
function equationNames(source) {
  const names = [...source.matchAll(/<eq (?:id|n)="([^"]+)">/g)].map((m) => m[1]);
  const twice = names.find((n, i) => names.indexOf(n) !== i);
  if (twice) throw new Error(`equation ${twice} occurs twice`);
  return names;
}

const PROVED = /<status kind="proved"(?: by="([^"]*)")?\s*>([\s\S]*?)<\/status>/g;

/** The Lean declarations that a page shows, by their full names. */
const shownLean = (source) => new Set([...source.matchAll(/<lean name="([^"]+)"/g)].map((m) => m[1]));

/** The labels "proved" of a page with the theorems that they name: by="first second". Those that the page does not show are missing.
 * `text` is what a label speaks for: from the heading above it to the next heading. `beside` are the Lean declarations shown from the
 * label to the next label or heading. In a table a row links to its statement instead. */
function proofLabels(source) {
  const shown = shownLean(source), headings = [...source.matchAll(/<h[1-6]\b[^>]*>([\s\S]*?)<\/h[1-6]>/g)];
  const tables = [...source.matchAll(/<table\b[\s\S]*?<\/table>/g)].map((m) => [m.index, m.index + m[0].length]);
  return [...source.matchAll(PROVED)].filter((m) => !tables.some(([from, to]) => from < m.index && m.index < to)).map((m) => {
    const theorems = (m[1] || "").split(" ").filter(Boolean), end = m.index + m[0].length;
    const above = headings.findLast((h) => h.index < m.index), next = headings.find((h) => h.index > m.index)?.index ?? source.length;
    const from = above?.index ?? 0, text = source.slice(from, next), beside = [...shownLean(source.slice(end, next).split('<status kind="proved" by')[0])];
    return { at: m.index, from, end: next, length: m[0].length, words: m[2].trim(), title: above?.[1] ?? "", text, theorems, missing: theorems.filter((t) => !shown.has(t)), beside };
  });
}

/** Opens the book in a folder with book.json, symbols.json, data/references.json, data/lean.json, pages/ and graphs/. */
function open(folder) {
  const read = (file) => fs.readFileSync(path.join(folder, file), "utf8");
  const list = (sub, end) => (fs.existsSync(path.join(folder, sub)) ? fs.readdirSync(path.join(folder, sub)).filter((f) => f.endsWith(end) && !f.endsWith(".test.js")) : []);
  // A library of Lean is a file and the files of the folder with its name.
  const libraries = () => list(".", ".lean").flatMap((file) => [file, ...list(file.slice(0, -5), ".lean").map((part) => `${file.slice(0, -5)}/${part}`)]);
  const book = JSON.parse(read("book.json")), symbols = quantities(read("symbols.json")), works = catalogue(JSON.parse(read("data/references.json")));
  const pages = arrange(book), bySlug = Object.fromEntries(pages.map((p) => [p.slug, p]));
  const source = (slug) => read(`pages/${slug}.html`), written = new Set(list("pages", ".html").map((f) => f.replace(/\.html$/, "")));
  const equations = Object.fromEntries(pages.filter((p) => written.has(p.slug)).map((p) => [p.slug, equationNames(source(p.slug))]));
  const figures = {}, faults = [];
  for (const file of list("graphs", ".js"))
    for (const [, name] of read(`graphs/${file}`).matchAll(/Book\.figure\("([^"]+)"/g)) {
      if (figures[name]) faults.push(`figure ${name} is declared in ${figures[name].file} and ${file}`);
      figures[name] = { file, page: pages.find((p) => written.has(p.slug) && source(p.slug).includes(`data-figure="${name}"`))?.slug };
    }

  /** Words and address of one reference on the page `here`. */
  function resolve(how, slug, equation, here) {
    const page = bySlug[slug || here];
    if (!page) throw new Error(`no page ${slug}`);
    if (equation) {
      const place = (equations[page.slug] || []).indexOf(equation);
      if (place < 0) throw new Error(`no equation ${equation} on ${page.slug}`);
      return { words: `(${place + 1})`, address: `${page.slug === here ? "" : page.slug + ".html"}#eq-${equation}` };
    }
    const word = page.number.includes(".") ? "section" : "chapter", address = `${page.slug}.html`;
    const forms = { "": `${word}\u00a0${page.number}`, "^": `${word[0].toUpperCase()}${word.slice(1)}\u00a0${page.number}`, "#": page.number, "=": page.title };
    return { words: forms[how], address };
  }
  /** A text with the words of its references and citations. `link` joins the words with their address. */
  const refer = (text, here, link) =>
    text
      .replace(REFERENCE, (_, how, slug, eq) => {
        const { words, address } = resolve(how, slug, eq, here);
        return link(words, address);
      })
      .replace(CITATION, (_, keys, place) => cite(works, keys, place, (words, key) => link(words, `#ref-${key}`)));
  const plainReferences = (text, here) => refer(text, here, (words) => words);
  /** References and citations become links, except inside links and headings. */
  function linkReferences(text, here) {
    const either = new RegExp(`<(${PLAIN})\\b[^>]*>[\\s\\S]*?</\\1>|\\[\\[[^\\]]*\\]\\]`, "g");
    return text.replace(either, (part, tag) => (tag ? plainReferences(part, here) : refer(part, here, (words, address) => `<a href="${address}">${words}</a>`)));
  }
  /** The declarations of the graphs in a file, each with the page that shows it. What stands between two belongs to the first. */
  const graphParts = (file) => {
    return read(`graphs/${file}`).split(/(?=Book\.figure\(")/).map((text) => ({ text, page: figures[text.match(/^Book\.figure\("([^"]+)"/)?.[1]]?.page }));
  };
  /** The graphs of a file with the words of their references and the symbols of their quantities. */
  const graphText = (file) => inGraph(graphParts(file).map(({ text, page }) => plainReferences(text, page)).join(""), symbols);

  // The works that each page cites, in its text and in its graphs
  const citedOn = Object.fromEntries(pages.filter((p) => written.has(p.slug)).map((p) => [p.slug, new Set(cited(source(p.slug)))]));
  for (const file of list("graphs", ".js"))
    for (const { text, page } of graphParts(file))
      for (const key of cited(text)) page ? citedOn[page].add(key) : faults.push(`graphs/${file}: ${key} is cited outside of the graphs that a page shows`);
  faults.push(...listFaults(works, citedOn, source));
  let lean;
  /** What Lean says of a declaration. series/tools/book.py writes it down. */
  function declaration(name) {
    lean ??= JSON.parse(read("data/lean.json"));
    if (!lean[name]) throw new Error(`no ${name} in data/lean.json: run python3 tools/book.py --write in series/`);
    return { name, ...lean[name] };
  }
  const graphWords = words({ figures, read }), symbolsHere = {};
  /** The text of a page with its tables and a place for each list of symbols, and what the lists show. The build, the checks and the words for a
   * review take the lists from here and from nowhere else, so that they cannot differ. */
  const symbolsOf = (slug) => (symbolsHere[slug] ??= nomenclature(withTables(read, source(slug)), symbols, graphWords));
  return { book, symbols, works, declaration, pages, bySlug, written, equations, figures, citedOn, faults, read, list, libraries, source, linkReferences, plainReferences, graphText, graphWords, symbolsOf };
}

module.exports = { KINDS, REFERENCE, arrange, equationNames, visible, shownLean, proofLabels, open };
