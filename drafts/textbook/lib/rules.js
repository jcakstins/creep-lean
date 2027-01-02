// Rules for the sources of the pages that need no browser. Each rule returns sentences about what is wrong.
const { visible, proofLabels } = require("./model"), { keysOf } = require("./nomenclature"), { formulas, spelling } = require("./formulas"), { surname } = require("./references"), { written, printed, markup, listed } = require("./symbols");

/** The symbols that a line defines: `$a,\ b$` are two. */
const own = (row) => row.symbol.split(/,(?:\\,|\\ |\s)*/);
const isLetter = (symbol) => /^\\?[A-Za-z]+$/.test(symbol);

/** Every symbol of a formula or a graph has a line in its section, for the page or in symbols.json, unless a comment `known: a b` names its
 * letter. A letter in an index is a label, and the words of a line say what the symbol with the index is. A page writes no line that no list
 * shows, and a name alone only where the words of an earlier line end. */
function listsAreComplete({ missing, unused, lines }, symbols) {
  const isPlain = (l) => l.name && !l.further && l.unit === symbols[l.name].unit, name = (l) => l.name || l.symbol;
  return [
    ...[...Map.groupBy(missing, (m) => m.section)].map(([section, all]) => `symbols without a definition in "${section}": ${all.map((m) => m.symbol).join(" ")}`),
    ...lines.filter((l, i) => isPlain(l) && !lines.slice(0, i).some((o) => o.name === l.name)).map((l) => `symbol line ${name(l)}: a list has the quantities above it by itself`),
    ...unused.filter((l) => !isPlain(l)).map((l) => `symbol line ${name(l)}: nothing on this page uses it`),
  ];
}

const isVariable = (row) => /^(any|arbitrary|number of (a|the))\b|variable of integration/.test(row.meaning);

/** A quantity of symbols.json is not typed: n_{\mathrm{i}} is \rapidexponent. A typed letter is not found here but by `symbolsAreDefined`,
 * because the list of the page has the name and not the letter. */
function quantitiesAreNamed(source, symbols) {
  const rows = listed(source, symbols).filter((r) => !r.name), typed = rows.flatMap(own), ofThisPage = typed.map(spelling).filter((symbol) => !isLetter(symbol));
  const texts = [...formulas(source), ...typed].map((tex) => ofThisPage.reduce((rest, symbol) => rest.replaceAll(symbol, " "), spelling(tex)));
  const isTyped = (symbol) => {
    const withoutNames = symbol.replace(/\\(?=[A-Za-z](?![A-Za-z]))/g, ""); // \n_{\mathrm{i}} of symbols.json is n_{\mathrm{i}} on a page
    return [withoutNames, printed(symbol, symbols)].map(spelling).some((form) => texts.some((tex) => tex.includes(form)));
  };
  return [
    ...[...source.matchAll(/<i>\p{L}<\/i>/gu)].map(([sign]) => `typed symbol ${sign}: write a formula`),
    ...Object.entries(symbols).filter(([, { symbol }]) => !isLetter(symbol) && isTyped(symbol)).map(([name, { symbol }]) => `typed symbol ${spelling(symbol)}: write ${written(name)}`),
    ...rows.flatMap((r) => keysOf(r.symbol)).filter((key) => Object.keys(symbols).some((name) => written(name) === key)).map((key) => `${key} is the name of a quantity of symbols.json: write its line, also for a value such as ${key}(x), or give the other quantity a name`),
  ];
}

/** A symbol stands for one quantity on a page. Where it has to stand for two of symbols.json, each of the two lines says in further words
 * where it holds. */
function symbolsAreUnique({ shown: rows }, symbols) {
  const seen = (tex) => spelling(printed(tex, symbols)), name = (r) => r.name || `"${r.meaning}"`;
  const named = new Map(rows.filter((r) => r.name).map((r) => [r.name, r])), owners = Map.groupBy(named.values(), (r) => seen(r.symbol));
  return [
    ...[...owners].filter(([, all]) => all.length > 1 && !all.every((r) => r.further)).map(([symbol, all]) => `${symbol} stands for ${all.map(name).join(" and ")} on this page`),
    ...rows.filter((r) => !r.name && !isVariable(r)).flatMap((r) => own(r).filter((symbol) => owners.has(seen(symbol))).map((symbol) => `${symbol} stands for ${name(owners.get(seen(symbol))[0])} and for ${name(r)} on this page`)),
  ];
}

/** A list has one line for a symbol as it is printed. Two quantities of symbols.json with the same symbol say where they hold, see above. */
function listsNameOnce({ lists }, symbols) {
  const seen = (key) => spelling(printed(key, symbols)).replace(/\s/g, "");
  return lists.flatMap(({ groups, again }, i) => {
    const owners = Map.groupBy([...groups.flatMap((g) => g.lines), ...again].flatMap((l) => (l.keys ?? [l.symbol]).map((key) => ({ l, key }))), ({ key }) => seen(key));
    return [...owners].filter(([, all]) => new Set(all.map(({ l }) => l)).size > 1 && !all.every(({ l }) => l.name && l.further)).map(([symbol, all]) => `list ${i + 1}: ${symbol} has the lines ${all.map(({ l }) => `"${l.meaning}"`).join(" and ")}`);
  });
}

/** A graph names the quantities that its page names. */
function graphsNameQuantities(text, { shown }, symbols) {
  const plain = text.replace(/\[\[[^\]]*\]\]/g, " "), names = new Set(shown.map((r) => r.name).filter(Boolean));
  return [...names].filter((name) => plain.includes(markup(name, symbols))).map((name) => `typed symbol ${markup(name, symbols)}: write [[$${name}]]`);
}

/** Over all pages: a quantity of two pages stands in symbols.json, and every quantity there is used. */
function sharedQuantities(pages, symbols) {
  const all = Object.entries(pages).flatMap(([slug, { shown }]) => shown.map((r) => ({ ...r, slug }))), used = new Set(all.map((r) => r.name));
  const same = Map.groupBy(all.filter((r) => !r.name && !isVariable(r)), (r) => `${spelling(r.symbol)} | ${r.meaning}`);
  return [
    ...[...same].map(([line, rows]) => [line, [...new Set(rows.map((r) => r.slug))]]).filter(([, slugs]) => slugs.length > 1).map(([line, slugs]) => `"${line}" is defined on ${slugs.join(" and ")}: give it a name in symbols.json`),
    ...Object.keys(symbols).filter((name) => !used.has(name)).map((name) => `symbols.json: no page uses ${name}`),
  ];
}

/** Every statement has a label, and every label "proved" names its theorems, which the page shows. A theorem that stands beside a label
 * is named by one: the review of a label and its seal hold for the theorems that it names. */
function statementsAreLabelled(source, isTheorem) {
  const text = visible(source), labels = proofLabels(text), named = new Set(labels.flatMap((l) => l.theorems));
  const frames = [...text.matchAll(/<div\b[^>]*\bclass\s*=[^>]*\bstatement\b[^>]*>\s*(?:<h3>([\s\S]*?)<\/h3>\s*(<status )?)?/gi)];
  return [
    ...frames.filter(([, , label]) => !label).map(([, title]) => `statement "${title ?? ""}" has no status`),
    ...labels.filter((l) => !l.theorems.length).map(({ title }) => `label below "${title}" names no theorem: <status kind="proved" by="…">`),
    ...labels.flatMap(({ title, missing }) => missing.map((t) => `label below "${title}" names ${t}, which the page does not show`)),
    ...labels.filter((l) => l.theorems.length).flatMap(({ title, beside }) =>
      beside.filter((t) => isTheorem(t) && !named.has(t)).map((t) => `label below "${title}" does not name ${t}, which stands beside it`)),
  ];
}

/** Numbers of chapters, sections and equations follow from names. Those of another work stand in <work>…</work>. */
function numbersAreNotTyped(source) {
  const text = source.replace(/<!--[\s\S]*?-->|<(pre|code|eq|work)\b[\s\S]*?<\/\1>|\$[^$]*\$/g, " ");
  const typed = [...text.matchAll(/\b(sections?|chapters?)\s+\d+(\.\d+)*|\b(equations?|eqs?\.?)\s+\(\d+\)/gi)];
  const wrong = typed.map((m) => `typed number "${m[0]}": write [[page]] or [[page:equation]], or <work>${m[0]}</work> for another work`);
  if (/<eq n=/.test(source)) wrong.push('<eq n="…">: give the equation a name, <eq id="…">');
  if (/class="subpages"/.test(source)) wrong.push("typed list of sections: write <sections></sections>");
  return wrong;
}

/** A work is cited by its key, so that its names, its year and its address stand in one place, data/references.json. */
function citationsAreNotTyped(source, works) {
  const text = source.replace(/<!--[\s\S]*?-->|<(pre|code)\b[\s\S]*?<\/\1>/g, " ");
  return Object.values(works).flatMap(({ key, authors, year, doi }) => {
    const name = `(?<!\\p{L})${surname(authors[0])}(?: et al\\.|(?:,| and) \\p{Lu}[\\p{L}-]+)*,? \\(?${year}`;
    const typed = [...text.matchAll(new RegExp(name, "gu"))].map((m) => m[0]);
    if (doi && text.toLowerCase().includes(doi.toLowerCase())) typed.push(doi);
    return typed.map((words) => `typed citation "${words}": write [[@${key}]] or [[@${key}()]]`);
  });
}

/** A page opens without a delay on a phone: at most 1.5 MB with its formulas, and 300 kB of scripts and data. `size` gives the bytes of a file. */
function pagesOpenQuickly(html, size) {
  const sum = (sizes) => sizes.reduce((a, b) => a + b, 0), kB = (bytes) => `${Math.round(bytes / 1000)} kB`;
  const data = [...html.matchAll(/<script type="application\/json"[^>]*>([\s\S]*?)<\/script>/g)].map((m) => m[1].length), files = [...html.matchAll(/<script src="([^"]+)"/g)].map((m) => size(m[1]));
  const page = Buffer.byteLength(html), scripts = sum([...data, ...files]), faults = [];
  if (page > 1.5e6) faults.push(`the page has ${kB(page)}, more than 1500 kB: divide it`);
  if (scripts > 3e5) faults.push(`its scripts and data have ${kB(scripts)}, more than 300 kB: store fewer points`);
  return faults;
}

module.exports = { pagesOpenQuickly, listsAreComplete, listsNameOnce, quantitiesAreNamed, symbolsAreUnique, graphsNameQuantities, sharedQuantities, statementsAreLabelled, numbersAreNotTyped, citationsAreNotTyped };
