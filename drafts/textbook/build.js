// Builds the textbook: node build.js [slug ...]. Without names, all pages. Writes the folder site/.
// Needs katex (npm install) and Playwright with Chromium. See lib/guide.md for the form of a page.
const fs = require("fs"), path = require("path"), katex = require("katex"), { chromium } = require("playwright");
const HERE = __dirname, SITE = process.env.SITE || path.join(HERE, "site"), DRAFTS = path.dirname(HERE);
const SOURCE = "https://github.com/jcakstins/creep-lean/blob/claude/optimistic-galileo-i2lvy1/drafts/";
const read = f => fs.readFileSync(path.join(HERE, f), "utf8"), book = JSON.parse(read("book.json")), symbols = JSON.parse(read("symbols.json"));
const macros = { "\\rate": "\\dot{\\varepsilon}^{\\mathrm{c}}", "\\minrate": "\\dot{\\varepsilon}^{\\mathrm{c}}_{\\min}", "\\strain": "\\varepsilon^{\\mathrm{c}}", "\\tr": "t_{\\mathrm{r}}", "\\Cstar": "C^{*}", "\\dd": "\\mathrm{d}", "\\pd": "\\partial" };
const esc = s => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;"), plain = s => s.replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&amp;/g, "&");
const order = book.chapters.flatMap(c => [{ ...c, chapter: c }, ...(c.pages || []).map(p => ({ ...p, chapter: c }))]);
const number = {};                                                                       // numbers of chapters and sections follow from their place in book.json
book.chapters.filter(c => c.slug !== "index").forEach((c, i) => { number[c.slug] = `${i + 1}`; (c.pages || []).forEach((p, j) => number[p.slug] = `${i + 1}.${j + 1}`); });
const REFERENCE = /\[\[([#^]?)([a-z][a-z0-9-]*)\]\]/g;                                    // [[slug]] section 4.1, [[^slug]] Section 4.1, [[#slug]] 4.1
function reference(how, slug, where) {
  const n = number[slug]; if (!n) throw new Error(`${where}: no page ${slug}`); if (how === "#") return n;
  const word = n.includes(".") ? "section" : "chapter"; return `${how ? word[0].toUpperCase() + word.slice(1) : word}\u00a0${n}`;
}
const KINDS = { proved: "Proved in Lean 4", computed: "Computed", data: "Supported by data", assumed: "Assumption, with source", open: "Open question" };

function math(tex, block, where) {
  try { return katex.renderToString(plain(tex).trim(), { displayMode: block, macros: { ...macros }, strict: "error", throwOnError: true }); }
  catch (e) { throw new Error(`${where}: ${e.message}\n${tex.trim().slice(0, 200)}`); }
}
const listed = {};
function names(file) {                                                                  // declarations of a Lean file with their full names
  if (listed[file]) return listed[file];
  const lines = fs.readFileSync(path.join(DRAFTS, file), "utf8").split("\n"), open = [], found = [];
  lines.forEach((l, i) => {
    let m = l.match(/^(namespace|(?:noncomputable )?section)\b\s*([\w.']*)/); if (m) { open.push(m[1] === "namespace" ? m[2] : null); return; }
    if (/^end\b/.test(l)) { open.pop(); return; }
    m = l.match(/^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*(?:theorem|lemma|def|structure|abbrev|class|instance)\s+([^\s({\[:]+)/); if (m) found.push([[...open.filter(Boolean), m[1]].join("."), i]);
  });
  return listed[file] = { lines, found };
}
function lean(file, name, where) {
  const { lines, found } = names(file), fit = found.filter(([n]) => n === name || n.endsWith("." + name));
  if (!fit.length) throw new Error(`${where}: no ${name} in ${file}`);
  const least = Math.min(...fit.map(([n]) => n.split(".").length)), best = fit.filter(([n]) => n.split(".").length === least);
  if (best.length > 1) throw new Error(`${where}: ${name} is not unique in ${file}`);
  const at = best[0][1];
  let from = at; if (/-\/\s*$/.test(lines[at - 1] || "")) { from = at - 1; while (from > 0 && !/^\s*\/--/.test(lines[from])) from--; }
  const isProof = /theorem|lemma/.test(lines[at]); let to = at;
  while (to < lines.length - 1 && !(isProof ? /:=\s*(by\b.*)?$|:= by\b/.test(lines[to]) : lines[to + 1].trim() === "")) to++;
  const code = lines.slice(from, to + 1).join("\n").replace(/\s*:=\s*by\b[\s\S]*$|\s*:=\s*$/, isProof ? "" : "$&");
  return `<details class="more" id="lean-${esc(name)}"><summary>${isProof ? "Statement" : "Definition"} in Lean: <code>${esc(name)}</code></summary><pre>${esc(code)}</pre><p class="note">${isProof ? "The full proof" : "The definition"} is in <a href="${SOURCE}${file}#L${at + 1}">${esc(file)}, line ${at + 1}</a>.</p></details>`;
}
function symbolList(body, where) {
  const rows = body.trim().split("\n").map(l => l.trim()).filter(Boolean).map(l => {
    if (l.startsWith("$")) { const m = l.match(/^\$(.+?)\$\s*\|\s*([^|]+?)\s*(?:\|\s*(.+))?$/); if (!m) throw new Error(`${where}: symbol line ${l}`); return [m[1], m[2], m[3]]; }
    if (!symbols[l]) throw new Error(`${where}: unknown symbol ${l}`); return symbols[l];
  });
  return `<div class="symbols${rows.length > 5 ? " wide" : ""}"><p>Symbols</p><dl>${rows.map(([t, x, u]) => `<dt>$${t}$</dt><dd>${x}${u ? (u === "none" ? " (no dimension)" : ` [${u}]`) : ""}</dd>`).join("")}</dl></div>`;
}
function body(slug) {
  let s = read(`pages/${slug}.html`); const where = `pages/${slug}.html`, kept = [];
  const keep = x => `\u0001${kept.push(x) - 1}\u0002`;
  s = s.replace(/<!--[\s\S]*?-->/g, "");
  s = s.replace(/<(a|status|h\d|eq|title)\b[^>]*>[\s\S]*?<\/\1>|\[\[[#^]?[a-z][a-z0-9-]*\]\]/g, (t, tag) => tag ? t.replace(REFERENCE, (_, h, x) => reference(h, x, where)) : t.replace(REFERENCE, (_, h, x) => `<a href="${x}.html">${reference(h, x, where)}</a>`));
  const shown = [...s.matchAll(/<lean file="[^"]+" name="([^"]+)"/g)].map(m => m[1]);
  s = s.split(/(?=<div class="statement">)/).map((part, i) => {                          // the label of a proved statement leads to its theorem
    if (!part.startsWith('<div class="statement">')) return part;
    return part.replace(/^(<div class="statement">\s*<h3>[\s\S]*?<\/h3>\s*)<status kind="proved"(?: by="([^"]+)")?\s*>([\s\S]*?)<\/status>/, (_, head, by, t) => { const n = by || part.match(/<lean file="[^"]+" name="([^"]+)"/)?.[1]; if (!n || !shown.includes(n)) throw new Error(`${where}: no theorem for the statement ${head.match(/<h3>([\s\S]*?)<\/h3>/)[1]}`); return `${head}<a class="status proved" href="#lean-${n}">${t.trim() || KINDS.proved}</a>`; });
  }).join("");
  s = s.replace(/<lean file="([^"]+)" name="([^"]+)"\s*>\s*<\/lean>/g, (_, f, n) => keep(lean(f, n, where)));
  s = s.replace(/<(pre|code)\b[\s\S]*?<\/\1>/g, keep);
  s = s.replace(/<symbols>([\s\S]*?)<\/symbols>/g, (_, b) => symbolList(b, where));
  s = s.replace(/<status kind="(\w+)"\s*>([\s\S]*?)<\/status>/g, (_, k, t) => { if (!KINDS[k]) throw new Error(`${where}: status ${k}`); return `<span class="status ${k}">${t.trim() || KINDS[k]}</span>`; });
  s = s.replace(/<eq(?: n="([^"]+)")?>([\s\S]*?)<\/eq>/g, (_, n, t) => `<div class="eq"${n ? ` id="eq-${n}"` : ""}>${keep(math(t, true, where))}${n ? `<span class="no">(${n})</span>` : ""}</div>`);
  s = s.replace(/([(\[]?)\$([^$]+)\$([.,;:)\]]*)/g, (_, a, t, z) => { const m = keep(math(t, false, where)); return (a || z) && t.length < 28 ? `<span class="whole">${a}${m}${z}</span>` : a + m + z; });
  if (s.includes("$")) throw new Error(`${where}: single $`);
  s = s.replace(/(\d) (%|MPa|GPa|h\b|K\b|°C|kJ|mm\b|m\b|nm\b|years?\b)/g, "$1\u00a0$2");                     // number and unit on one line
  for (let i = 0; i < 3; i++) s = s.replace(/\u0001(\d+)\u0002/g, (_, n) => kept[n]);
  return s;
}
function contents(slug) {
  const item = (p, sub = "") => `<li><a href="${p.slug}.html"${p.slug === slug ? ' aria-current="page"' : ""}>${number[p.slug] ? number[p.slug] + " " : ""}${p.short || p.title}</a>${sub}</li>`;
  return `<ol>${book.chapters.map(c => item(c, c.pages && (slug === "index" || c.slug === slug || c.pages.some(p => p.slug === slug)) ? `<ol>${c.pages.map(p => item(p)).join("")}</ol>` : "")).join("")}</ol>`;
}
function page(p) {
  const i = order.findIndex(q => q.slug === p.slug), before = order[i - 1], after = order[i + 1], inner = body(p.slug);
  const figures = [...inner.matchAll(/data-figure="([^"]+)"/g)].map(m => m[1]), files = fs.readdirSync(path.join(HERE, "graphs")).filter(f => f.endsWith(".js"));
  const scripts = [...new Set(figures.map(n => { const f = files.find(f => read("graphs/" + f).includes(`Book.figure("${n}"`)); if (!f) throw new Error(`${p.slug}: no figure ${n} in graphs/`); return f; }))];
  const data = [...new Set(scripts.flatMap(f => [...read("graphs/" + f).matchAll(/Book\.data\("([^"]+)"\)/g)].map(m => m[1])))];
  const title = p.slug === "index" ? book.title : p.title, here = p.chapter.slug !== p.slug ? `<p class="path"><a href="index.html">Contents</a> / <a href="${p.chapter.slug}.html">${p.chapter.title}</a></p>` : p.slug === "index" ? "" : '<p class="path"><a href="index.html">Contents</a></p>';
  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${title}</title>
<meta name="claude:search" content="${esc(p.about || book.about)}">
<link href="https://fonts.googleapis.com/css2?family=Literata:ital,opsz,wght@0,7..72,400;0,7..72,600;1,7..72,400&amp;display=swap" rel="stylesheet">
<link rel="stylesheet" href="katex/katex.min.css"><link rel="stylesheet" href="style.css">
</head>
<body><div class="frame">
<nav class="contents"><details id="contents"><summary>Contents</summary>${contents(p.slug)}</details></nav>
<main>${here}
<h1>${title}</h1>
${inner}
<div class="turn">${before ? `<a href="${before.slug}.html"><small>Previous</small>${before.title}</a>` : ""}${after ? `<a href="${after.slug}.html"><small>Next</small>${after.title}</a>` : ""}</div>
</main></div>
${data.map(n => `<script type="application/json" id="data-${n}">${read(`data/${n}.json`).replace(/</g, "\\u003c")}</script>`).join("\n")}
<script>{const c=document.getElementById("contents");if(innerWidth>900)c.open=true;const show=()=>{const t=location.hash&&document.getElementById(decodeURIComponent(location.hash.slice(1)));for(let d=t;d;d=d.parentElement)if(d.tagName==="DETAILS")d.open=true;if(t)t.scrollIntoView()};addEventListener("hashchange",show);show()}</script>
${figures.length ? `<script src="book.js"></script>\n${scripts.map(f => `<script src="graphs/${f}"></script>`).join("\n")}\n<script>Book.start()</script>` : ""}
</body></html>`;
}
async function drawn(names) { // the finished graphs become part of the page, so that they are visible without a script
  const browser = await chromium.launch(), tab = await browser.newPage({ viewport: { width: 1200, height: 900 } }), faults = [];
  for (const n of names) {
    const file = path.join(SITE, n + ".html"); let s = fs.readFileSync(file, "utf8"); if (!s.includes("data-figure=")) continue;
    const note = t => t.includes("Failed to load resource") || faults.push(`${n}: ${t}`), a = e => note(e.message), b = m => m.type() === "error" && note(m.text()); tab.on("pageerror", a); tab.on("console", b);
    await tab.goto("file://" + file); await tab.waitForTimeout(500);
    for (const [name, inner] of await tab.evaluate(() => [...document.querySelectorAll("[data-figure]")].map(f => [f.dataset.figure, f.innerHTML])))
      s = s.replace(new RegExp(`(<figure[^>]*data-figure="${name}"[^>]*>)\\s*</figure>`), (_, t) => `${t}${inner}</figure>`);
    fs.writeFileSync(file, s); tab.off("pageerror", a); tab.off("console", b);
  }
  await browser.close(); return faults;
}
(async () => {
  const asked = process.argv.slice(2), faults = [], done = [];
  fs.mkdirSync(path.join(SITE, "katex/fonts"), { recursive: true }); fs.mkdirSync(path.join(SITE, "graphs"), { recursive: true });
  const dist = path.dirname(require.resolve("katex/package.json")) + "/dist";
  fs.writeFileSync(path.join(SITE, "katex/katex.min.css"), fs.readFileSync(dist + "/katex.min.css", "utf8").replace(/,url\(fonts\/[^)]*\.(woff|ttf)\) format\("[a-z]+"\)/g, ""));
  for (const f of fs.readdirSync(dist + "/fonts")) if (f.endsWith(".woff2")) fs.copyFileSync(`${dist}/fonts/${f}`, path.join(SITE, "katex/fonts", f));
  fs.copyFileSync(path.join(HERE, "lib/style.css"), path.join(SITE, "style.css")); fs.copyFileSync(path.join(HERE, "lib/book.js"), path.join(SITE, "book.js"));
  for (const f of fs.readdirSync(path.join(HERE, "graphs"))) fs.writeFileSync(path.join(SITE, "graphs", f), read("graphs/" + f).replace(REFERENCE, (t, h, x) => number[x] ? reference(h, x, f) : t));
  for (const p of order) {
    if (asked.length && !asked.includes(p.slug)) continue;
    if (!fs.existsSync(path.join(HERE, "pages", p.slug + ".html"))) { faults.push(`missing page ${p.slug}`); continue; }
    try { fs.writeFileSync(path.join(SITE, p.slug + ".html"), page(p)); done.push(p.slug); } catch (e) { faults.push(e.message); }
  }
  faults.push(...await drawn(done)); console.log(`${done.length} pages built`);
  if (faults.length) { console.error(faults.join("\n")); process.exit(1); }
})();
