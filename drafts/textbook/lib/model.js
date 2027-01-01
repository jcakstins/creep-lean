// The one description of the book: pages and their order, numbers, references, symbols, labels, Lean statements.
// build.js writes the pages from it and check.js compares the pages with it. Nothing here draws or writes a file.
const fs = require("fs"), path = require("path");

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
// Parts of a page in which a reference stays plain text, because they are links, labels or headings themselves
const PLAIN = "a|status|h\\d|eq";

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

/** The Lean declarations of a file with their full names and lines. */
function declarations(text) {
  const open = [], found = [], lines = text.split("\n");
  lines.forEach((line, i) => {
    const start = line.match(/^(namespace|(?:noncomputable )?section)\b\s*([\w.']*)/);
    if (start) return open.push(start[1] === "namespace" ? start[2] : null);
    if (/^end\b/.test(line)) return open.pop();
    const name = line.match(
      /^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|structure|abbrev|class|instance)\s+([^\s({[:]+)/,
    );
    if (name) found.push({ name: [...open.filter(Boolean), name[1]].join("."), line: i });
  });
  return { lines, found };
}

/** One declaration: its comment and statement without the proof. */
function statement({ lines, found }, name) {
  const fit = found.filter((d) => d.name === name || d.name.endsWith("." + name));
  const depth = (d) => d.name.split(".").length, least = Math.min(...fit.map(depth)), best = fit.filter((d) => depth(d) === least);
  if (best.length !== 1) throw new Error(best.length ? `${name} is not unique` : `no ${name}`);
  const at = best[0].line, isProof = /theorem|lemma/.test(lines[at]);
  let from = at, to = at;
  if (/-\/\s*$/.test(lines[at - 1] || "")) for (from = at - 1; from > 0 && !/^\s*\/--/.test(lines[from]); ) from--;
  const ends = () => (isProof ? /:=\s*(by\b.*)?$|:= by\b/.test(lines[to]) : lines[to + 1].trim() === "");
  while (to < lines.length - 1 && !ends()) to++;
  const code = lines.slice(from, to + 1).join("\n");
  return { code: isProof ? code.replace(/\s*:=\s*by\b[\s\S]*$|\s*:=\s*$/, "") : code, isProof, line: at + 1 };
}

const PROVED = /<status kind="proved"(?: by="([^"]*)")?\s*>([\s\S]*?)<\/status>/g;

/** The labels "proved" of a page with the theorems that they name: by="first second". Those without a theorem on the page are missing.
 * In a table a row links to its statement instead. */
function proofLabels(source, isProof = () => true) {
  const shown = new Set([...source.matchAll(/<lean file="([^"]+)" name="([^"]+)"/g)].filter((m) => isProof(m[1], m[2])).map((m) => m[2]));
  const tables = [...source.matchAll(/<table\b[\s\S]*?<\/table>/g)].map((m) => [m.index, m.index + m[0].length]);
  return [...source.matchAll(PROVED)].filter((m) => !tables.some(([from, to]) => from < m.index && m.index < to)).map((m) => {
    const theorems = (m[1] || "").split(" ").filter(Boolean);
    const title = source.slice(0, m.index).match(/<h[1-6]\b[^>]*>(?![\s\S]*<h[1-6]\b)([\s\S]*?)<\/h/)?.[1] ?? "";
    return { at: m.index, length: m[0].length, words: m[2].trim(), title, theorems, missing: theorems.filter((t) => !shown.has(t)) };
  });
}

/** Opens the book in a folder with book.json, symbols.json, pages/ and graphs/. */
function open(folder) {
  const read = (file) => fs.readFileSync(path.join(folder, file), "utf8");
  const list = (sub, end) => (fs.existsSync(path.join(folder, sub)) ? fs.readdirSync(path.join(folder, sub)).filter((f) => f.endsWith(end)) : []);
  const book = JSON.parse(read("book.json")), symbols = JSON.parse(read("symbols.json"));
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
  const plainReferences = (text, here) => text.replace(REFERENCE, (_, how, slug, eq) => resolve(how, slug, eq, here).words);
  /** References become links, except inside links, labels and headings. */
  function linkReferences(text, here) {
    const either = new RegExp(`<(${PLAIN})\\b[^>]*>[\\s\\S]*?</\\1>|${REFERENCE.source}`, "g");
    return text.replace(either, (all, tag, how, slug, eq) => {
      if (tag) return plainReferences(all, here);
      const { words, address } = resolve(how, slug, eq, here);
      return `<a href="${address}">${words}</a>`;
    });
  }
  /** References in the captions of the graphs, as plain text. Each figure belongs to the page that shows it. */
  function graphText(file) {
    const pieces = read(`graphs/${file}`).split(/(?=Book\.figure\(")/);
    return pieces.map((t) => plainReferences(t, figures[t.match(/^Book\.figure\("([^"]+)"/)?.[1]]?.page)).join("");
  }
  return { book, symbols, pages, bySlug, written, equations, figures, faults, read, list, source, linkReferences, plainReferences, graphText };
}

module.exports = { KINDS, REFERENCE, arrange, equationNames, declarations, statement, proofLabels, open };
