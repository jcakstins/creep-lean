// Turns the source of a page (lib/guide.md) into HTML. No file is written here.
const fs = require("fs"), path = require("path"), katex = require("katex");
const { KINDS, declarations, statement, proofLabels } = require("./model"), { LIST, ALL, find, notes } = require("./references");

const MACROS = {
  "\\rate": "\\dot{\\varepsilon}^{\\mathrm{c}}",
  "\\minrate": "\\dot{\\varepsilon}^{\\mathrm{c}}_{\\min}",
  "\\strain": "\\varepsilon^{\\mathrm{c}}",
  "\\tr": "t_{\\mathrm{r}}",
  "\\Cstar": "C^{*}",
  "\\dd": "\\mathrm{d}",
  "\\pd": "\\partial",
};
const UNITS = "%|MPa|GPa|h\\b|K\\b|°C|kJ|mm\\b|m\\b|nm\\b|years?\\b";
const SHORT = 28; // characters of a formula that stays on one line with the punctuation around it
const escape = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
const unescape = (s) => s.replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&amp;/g, "&");

function formula(tex, displayMode) {
  try {
    return katex.renderToString(unescape(tex).trim(), { displayMode, macros: { ...MACROS }, strict: "error", throwOnError: true });
  } catch (e) {
    throw new Error(`${e.message}\n${tex.trim().slice(0, 200)}`);
  }
}

const files = {};
function leanStatement(drafts, file, name) {
  files[file] ??= declarations(fs.readFileSync(path.join(drafts, file), "utf8"));
  return statement(files[file], name);
}

function leanBlock(drafts, repository, file, name) {
  const { code, isProof, line } = leanStatement(drafts, file, name);
  const [what, where] = isProof ? ["Statement", "The full proof"] : ["Definition", "The definition"];
  return `<details class="more" id="lean-${escape(name)}"><summary>${what} in Lean: <code>${escape(name)}</code></summary><pre>${escape(code)}</pre><p class="note">${where} is in <a href="${repository}${file}#L${line}">${escape(file)}, line ${line}</a>.</p></details>`;
}

function symbolList(text, symbols) {
  const rows = text.trim().split("\n").map((l) => l.trim()).filter(Boolean).map((line) => {
    if (!line.startsWith("$")) {
      if (!symbols[line]) throw new Error(`unknown symbol ${line}`);
      return symbols[line];
    }
    const columns = line.match(/(?:\$[^$]*\$|[^|$])+/g).map((t) => t.trim()); // a bar inside a formula separates nothing
    const symbol = columns[0].match(/^\$([^$]+)\$$/);
    if (!symbol || columns.length < 2 || columns.length > 3) throw new Error(`symbol line ${line}`);
    return [symbol[1], ...columns.slice(1)];
  });
  const unit = (u) => (!u ? "" : u === "none" ? " (no dimension)" : ` [${u}]`);
  const items = rows.map(([symbol, meaning, u]) => `<dt>$${symbol}$</dt><dd>${meaning}${unit(u)}</dd>`).join("");
  return `<div class="symbols${rows.length > 5 ? " wide" : ""}"><p>Symbols</p><dl>${items}</dl></div>`;
}

/** A table of data/<file>.json: {"tables": {name: {head: […], rows: [[…]], text: true}}}. A program writes it, so that no number is typed. */
function dataTable(model, file, name) {
  const table = JSON.parse(model.read(`data/${file}.json`)).tables?.[name];
  if (!table) throw new Error(`no table ${name} in data/${file}.json`);
  const row = (cells, tag) => `<tr>${cells.map((c) => `<${tag}${table.text ? "" : ' class="n"'}>${c}</${tag}>`).join("")}</tr>`;
  return `<div class="scroll"><table${table.text ? ' class="stack"' : ""}><thead>${row(table.head, "th")}</thead><tbody>\n${table.rows.map((r) => row(r, "td")).join("\n")}\n</tbody></table></div>`;
}

/** The list of the sections of a chapter, with one line on each. */
const sectionList = (chapter) =>
  `<ul class="subpages">${(chapter.pages || []).map((p) => `<li><a href="${p.slug}.html">[[#${p.slug}]] ${p.title}</a><br>${p.about}</li>`).join("\n")}</ul>`;

/** The list of all parts and chapters, for the first page. */
const partList = (model) =>
  model.book.parts.map((part, i) => {
    const number = model.bySlug[part.chapters[0].slug].part.number;
    const chapters = part.chapters.map((c) => `<li><a href="${c.slug}.html">[[#${c.slug}]] ${c.title}</a><br>${c.about}</li>`).join("\n");
    return `<h3>Part ${number}. ${part.title}</h3>\n<p>${part.about}</p>\n<ul class="subpages">${chapters}</ul>`;
  }).join("\n");

/** One work in a list. A book or a report has its own title in italics, an article that of the journal. */
function workEntry(work, note) {
  const { authors, title, journal, volume, publisher, number, pages, printedYear, doi, url } = work;
  const people = [authors.slice(0, -1).join(", "), authors.at(-1)].filter(Boolean).join(" and ");
  const parts = [
    people,
    journal ? escape(title) : `<i>${escape(title)}</i>`,
    journal && `<i>${escape(journal)}</i>${volume ? ` ${volume}` : ""}`,
    publisher && escape(publisher),
    number,
    pages,
    printedYear,
    doi && `<a href="https://doi.org/${escape(doi)}">doi:${escape(doi)}</a>`,
    url && `<a href="${escape(url)}">${new URL(url).hostname.replace(/^www\./, "")}</a>`,
  ];
  return `<li id="ref-${work.key}">${parts.filter(Boolean).join(", ")}.${note ? ` ${note}` : ""}</li>`;
}

/** A list of works in the order of their names and years. `note` gives the words after a work. */
function workList(model, keys, note) {
  const order = ({ names, printedYear }) => `${names} ${printedYear}`;
  const works = [...keys].map((key) => find(model.works, key)).sort((v, w) => order(v).localeCompare(order(w), "en"));
  return `<ul class="works">\n${works.map((w) => workEntry(w, note(w.key))).join("\n")}\n</ul>`;
}

/** The works that a page cites, with the notes in the lines of its list. */
function referenceList(model, slug) {
  const note = Object.fromEntries(notes(model.source(slug)));
  return workList(model, model.citedOn[slug], (key) => note[key]);
}

/** All works, each with the pages that cite it. */
const bibliography = (model) =>
  workList(model, Object.keys(model.works), (key) => `Cited in ${model.pages.filter((p) => model.citedOn[p.slug]?.has(key)).map((p) => `[[#${p.slug}]]`).join(", ")}.`);

/** The label "proved" is a link to the first theorem. Several theorems are also named. */
function proofLink({ title, words, theorems, missing }) {
  if (!theorems.length || missing.length) throw new Error(`no theorem ${missing.join(" ")} for the label below ${title}`);
  const names = theorems.length > 1 ? ` <span class="by">${theorems.map((t) => `<a href="#lean-${t}"><code>${t}</code></a>`).join(" ")}</span>` : "";
  return `<a class="status proved" href="#lean-${theorems[0]}">${words || KINDS.proved}</a>${names}`;
}

/** The inner HTML of a page. Finished pieces are kept aside, so that later steps do not change them. */
function render(model, slug, drafts) {
  const kept = [], keep = (html) => `\u0001${kept.push(html) - 1}\u0002`;
  const { book, symbols } = model, page = model.bySlug[slug];
  let s = model.source(slug).replace(/<!--[\s\S]*?-->/g, "");

  s = s.replace(/<sections>\s*<\/sections>/g, () => sectionList(page.chapter)).replace(/<parts>\s*<\/parts>/g, () => partList(model));
  s = s.replace(/<datatable file="([^"]+)" name="([^"]+)"\s*>\s*<\/datatable>/g, (_, file, name) => dataTable(model, file, name));
  s = s.replace(LIST, () => referenceList(model, slug)).replace(ALL, () => bibliography(model));
  s = model.linkReferences(s, slug);
  for (const label of proofLabels(s, (file, name) => leanStatement(drafts, file, name).isProof).reverse()) s = s.slice(0, label.at) + proofLink(label) + s.slice(label.at + label.length);
  s = s.replace(/<lean file="([^"]+)" name="([^"]+)"\s*>\s*<\/lean>/g, (_, file, name) => keep(leanBlock(drafts, book.repository, file, name)));
  s = s.replace(/<file path="([^"]+)"\s*>([\s\S]*?)<\/file>/g, (_, file, words) => {
    if (!fs.existsSync(path.join(drafts, file))) throw new Error(`no file ${file}`);
    return `<a href="${book.repository}${file}">${words || path.basename(file)}</a>`;
  });
  s = s.replace(/<\/?work>/g, "");
  s = s.replace(/<(pre|code)\b[\s\S]*?<\/\1>/g, keep);
  s = s.replace(/<symbols>([\s\S]*?)<\/symbols>/g, (_, text) => symbolList(text, symbols));
  s = s.replace(/<status kind="(\w+)"\s*>([\s\S]*?)<\/status>/g, (_, kind, words) => {
    if (!KINDS[kind]) throw new Error(`status ${kind}`);
    return `<span class="status ${kind}">${words.trim() || KINDS[kind]}</span>`;
  });
  s = s.replace(/<eq(?: id="([^"]+)")?>([\s\S]*?)<\/eq>/g, (_, name, tex) => {
    const number = name && `<span class="no">${model.plainReferences(`[[:${name}]]`, slug)}</span>`;
    return `<div class="eq"${name ? ` id="eq-${name}"` : ""}>${keep(formula(tex, true))}${number || ""}</div>`;
  });
  s = s.replace(/([([]?)\$([^$]+)\$([.,;:)\]]*)/g, (_, before, tex, after) => {
    const math = before + keep(formula(tex, false)) + after;
    return (before || after) && tex.length < SHORT ? `<span class="whole">${math}</span>` : math;
  });
  if (s.includes("$")) throw new Error("single $");
  if (s.includes("[[")) throw new Error(`reference not understood: ${s.slice(s.indexOf("[["), s.indexOf("[[") + 40)}`);
  s = s.replace(new RegExp(`(\\d) (${UNITS})`, "g"), "$1\u00a0$2");
  while (/\u0001\d+\u0002/.test(s)) s = s.replace(/\u0001(\d+)\u0002/g, (_, n) => kept[n]);
  return s;
}

/** The table of contents beside every page: all chapters, and the sections of the chapter that is open. */
function navigation(model, slug) {
  const here = model.bySlug[slug];
  const item = (p, below = "") =>
    `<li><a href="${p.slug}.html"${p.slug === slug ? ' aria-current="page"' : ""}>${`${model.bySlug[p.slug].number} ${p.short}`.trim()}</a>${below}</li>`;
  const sections = (c) => (c.pages && (slug === model.book.front.slug || here.chapter?.slug === c.slug) ? `<ol>${c.pages.map((p) => item(p)).join("")}</ol>` : "");
  const parts = model.book.parts.map((part) => `<li class="part"><span>${part.title}</span></li>${part.chapters.map((c) => item(c, sections(c))).join("")}`);
  return `<ol>${item(model.book.front)}${parts.join("")}</ol>`;
}

const OPEN_TARGET = `{const c=document.getElementById("contents");if(innerWidth>900)c.open=true;const show=()=>{const t=location.hash&&document.getElementById(decodeURIComponent(location.hash.slice(1)));for(let d=t;d;d=d.parentElement)if(d.tagName==="DETAILS")d.open=true;if(t)t.scrollIntoView()};addEventListener("hashchange",show);show()}`;

/** The complete document of a page. */
function document(model, slug, drafts) {
  const { book, pages, bySlug } = model, page = bySlug[slug], inner = render(model, slug, drafts);
  const at = pages.indexOf(page), isFront = page === pages[0], title = isFront ? book.title : page.title;
  const scripts = [...new Set([...inner.matchAll(/data-figure="([^"]+)"/g)].map(([, name]) => {
    if (!model.figures[name]) throw new Error(`no figure ${name} in graphs/`);
    return model.figures[name].file;
  }))];
  const data = [...new Set(scripts.flatMap((f) => [...model.read(`graphs/${f}`).matchAll(/Book\.data\("([^"]+)"\)/g)].map((m) => m[1])))];
  const path = [`<a href="${book.front.slug}.html">Contents</a>`];
  if (page.chapter && page.chapter.slug !== slug) path.push(`<a href="${page.chapter.slug}.html">${page.chapter.title}</a>`);
  const turn = (p, word) => (p ? `<a href="${p.slug}.html"><small>${word}</small>${p.title}</a>` : "");
  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${title}</title>
<meta name="claude:search" content="${escape((page.about || book.about).replace(/<[^>]*>|\$/g, ""))}">
<link href="https://fonts.googleapis.com/css2?family=Literata:ital,opsz,wght@0,7..72,400;0,7..72,600;1,7..72,400&amp;display=swap" rel="stylesheet">
<link rel="stylesheet" href="katex/katex.min.css"><link rel="stylesheet" href="style.css">
</head>
<body><div class="frame">
<nav class="contents"><details id="contents"><summary>Contents</summary>${navigation(model, slug)}</details></nav>
<main>${isFront ? "" : `<p class="path">${path.join(" / ")}</p>`}
<h1>${title}</h1>
${inner}
<div class="turn">${turn(pages[at - 1], "Previous")}${turn(pages[at + 1], "Next")}</div>
</main></div>
${data.map((n) => `<script type="application/json" id="data-${n}">${model.read(`data/${n}.json`).replace(/</g, "\\u003c")}</script>`).join("\n")}
<script>${OPEN_TARGET}</script>
${scripts.length ? `<script src="book.js"></script>\n${scripts.map((f) => `<script src="graphs/${f}"></script>`).join("\n")}\n<script>Book.start()</script>` : ""}
</body></html>`;
}

module.exports = { render, navigation, document };
