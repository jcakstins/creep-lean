// The lists of symbols below equations, graphs and proofs. Their content follows from what stands above them, so that no list has a symbol
// too many or too few. A page says only where a list stands, and what symbols.json does not say of a quantity:
//   <symbols></symbols>      the quantities of the equations, the graphs and the text since the list before, or since the heading of the section
//   name | further words     in a list: words that hold for a quantity in this section, and the unit if it is another one. Those of the
//                            first section hold on the whole page
//   $x$ | meaning | unit     in a list: a quantity of this page only, from here on. If it is used above, the line holds there as well
// A graph has a list of its own, and the end of a section has one for what no list of the section contains.
const { LIST, PIECE, GREEK, rows, written, markupOf } = require("./symbols"), { formulas, spelling } = require("./formulas");

const EMPTY = "<symbols></symbols>", CLOSE = "</symbols>";
const FIGURE = /<figure\b[^>]*data-figure="([^"]+)"[^>]*><\/figure>/g;
const BESIDE = /(?:<eq\b[^>]*>(?:(?!<\/eq>)[\s\S])*<\/eq>|<figure\b[^>]*><\/figure>|\s)+$/; // equations and graphs at the end of a text
const isLetter = (key) => /^\\?[A-Za-z]+$/.test(key), isGeneric = (key) => /_\{(?:[a-z]|(?!kk)[i-l]{2})\}$/.test(key), base = (key) => key.replace(/[_^]\{.*$/, "").trim();

/** The symbols that a line defines, without their arguments: `$n_A(y), n_B(y)$` are n_A and n_B. */
function keysOf(symbol) {
  const parts = [""];
  let depth = 0;
  for (const sign of symbol.replace(/\\[,; ]/g, " ")) {
    depth += { "{": 1, "(": 1, "}": -1, ")": -1 }[sign] ?? 0;
    if (sign === "," && !depth) parts.push("");
    else parts[parts.length - 1] += sign;
  }
  return parts.map((part) => spelling(part).replace(/\(.*\)$/, "").trim()).filter((key) => key && !/^\\[a-z]*dots$/.test(key));
}

/** The places of the indices _{…} of a formula. */
function indicesOf(tex) {
  return [...tex.matchAll(/_\{/g)].map(({ index }) => {
    let end = index + 2;
    for (let depth = 1; depth && end < tex.length; end++) depth += { "{": 1, "}": -1 }[tex[end]] ?? 0;
    return [index, end];
  });
}

/** The quantities that a piece of a page uses, each with the line that holds for it there. `graph` gives the words of a graph by its name. */
function reader(source, symbols, graph) {
  const known = new Set([...source.matchAll(/<!-- known: (.*?) -->/g)].flatMap((m) => m[1].split(/[ ,]+/))), missing = new Set();
  const lines = [...source.matchAll(LIST)].flatMap((m) => rows(m[1], symbols).map((row) => ({ ...row, at: m.index, keys: keysOf(row.symbol) })));
  const typed = lines.filter((l) => !l.name), isTyped = (key) => typed.some((l) => l.keys.includes(key));
  const long = [...new Set(typed.flatMap((l) => l.keys).filter((key) => !isLetter(key)))].sort((a, b) => b.length - a.length);
  const nameOf = (key) => [key.replace("\\", "")].find((name) => Object.hasOwn(symbols, name) && written(name) === key);

  const sections = [0, ...[...source.matchAll(/<h2\b/g)].map((m) => m.index)], sectionOf = (at) => sections.findLast((i) => i <= at), opening = lines.length ? sectionOf(lines[0].at) : 0;
  /** The last line above a place, otherwise the first one below it. Further words of a quantity of symbols.json hold in their section, and
   * on the whole page if they stand in the first section with such words, which defines the quantities of the page. */
  function line(key, at) {
    const own = lines.filter((l) => l.keys.includes(key)), within = (section) => own.filter((l) => sectionOf(l.at) === section), name = nameOf(key);
    const last = (all) => all.findLast((l) => l.at <= at) ?? all[0];
    if (!name) return own.findLast((l) => l.at <= at) ?? last(within(sectionOf(at))) ?? own[0];
    return last(within(sectionOf(at))) ?? last(within(opening)) ?? { ...symbols[name], name, symbol: key };
  }
  /** A letter in an index is a label, such as B for heat B, unless it is a quantity of this section or of one above, such as i. */
  const isIntroduced = (letter, at) => typed.some((l) => l.keys.includes(letter) && (l.at <= at || sectionOf(l.at) === sectionOf(at)));
  /** The line for a letter that has none of its own: that of S_i for S_1, or that of a longer symbol with the letter. */
  function relative(letter, at) {
    const near = typed.filter((l) => l.keys.some((key) => base(key) === letter)), generic = near.filter((l) => l.keys.some(isGeneric));
    const choice = [generic, near, typed.filter((l) => l.keys.some((key) => key.match(PIECE)?.includes(letter)) || spelling(l.symbol).match(PIECE)?.includes(letter))].find((list) => list.length) ?? [];
    return choice.findLast((l) => l.at <= at) ?? choice[0];
  }
  /** `indexed`: R_{11} is that of a line for R_{ij}, also if the letter R alone is another quantity. */
  function find(piece, at, indexed = false) {
    const isOwn = isTyped(piece) || nameOf(piece), isOfMany = indexed && typed.some((l) => l.keys.some((key) => isGeneric(key) && base(key) === piece));
    return isOwn && !isOfMany ? line(piece, at) : relative(piece, at);
  }

  function inFormula(tex, at) {
    const found = [];
    let rest = spelling(tex);
    for (const key of long)
      for (let i = rest.indexOf(key); i >= 0; i = rest.indexOf(key)) {
        found.push([i, line(key, at)]);
        rest = rest.slice(0, i) + " ".repeat(key.length) + rest.slice(i + key.length);
      }
    const indices = indicesOf(rest);
    for (const { 0: piece, index } of rest.matchAll(PIECE)) {
      const isLabel = indices.some(([from, to]) => from < index && index < to), isCounted = piece.length > 1 ? GREEK[piece.slice(1)] || nameOf(piece) || isTyped(piece) : isLabel ? isIntroduced(piece, at) : isTyped(piece) || !known.has(piece);
      if (!isCounted) continue;
      const own = find(piece, at, /^ ?_\{[a-z\d+-]+\}/.test(rest.slice(index + piece.length)));
      found.push([index, own]);
      if (!own) missing.add(piece);
    }
    return found;
  }
  /** A longer symbol as a graph writes it: \sigma_0 is [[$sigma]]_{0}. The signs * for italics are left out. */
  const signs = long.flatMap((key) => {
    const withNames = key.replace(/\\mathrm\{(\w*)\}/g, "$1").replace(/\\([A-Za-z]+) ?/g, (command, name) => (nameOf(`\\${name}`) ? `[[$${name}]]` : (GREEK[name] ?? name)));
    const firstNamed = /^[A-Za-z]/.test(key) && nameOf(key[0]) ? `[[$${key[0]}]]${withNames.slice(1)}` : withNames;
    return [...new Set([withNames, firstNamed, markupOf(key, symbols).replaceAll("*", "")])].map((sign) => [sign.replaceAll(" ", "").normalize("NFD"), key]);
  });
  function inGraph(name, at) {
    const found = [], text = graph(name).normalize("NFD"); // a letter and its accent are two signs
    let rest = text.replaceAll("*", "");
    for (const [sign, key] of signs)
      for (let i = rest.indexOf(sign); i >= 0; i = rest.indexOf(sign)) {
        found.push([i, line(key, at)]);
        rest = rest.slice(0, i) + " ".repeat(sign.length) + rest.slice(i + sign.length);
      }
    for (const { 1: quantity, index } of rest.matchAll(/\[\[\$([A-Za-z]+)\]\]/g)) found.push([index, line(written(quantity), at)]);
    for (const sign of new Set([...text.matchAll(/\*([^*\s]\p{M}*)\*/gu)].map((m) => m[1]))) {
      const names = Object.keys(GREEK).filter((n) => GREEK[n] === sign).map((n) => `\\${n}`), piece = names.find((n) => find(n, at)) ?? names[0] ?? sign; // \Phi and \varPhi
      const index = rest.search(new RegExp(`(?<![A-Za-z$])${sign}(?![A-Za-z])`, "u"));
      if (index < 0 || known.has(piece)) continue;
      found.push([index, find(piece, at)]);
      if (!find(piece, at)) missing.add(piece);
    }
    return found;
  }
  const without = (all, others) => all.filter((l) => !others.some((other) => other.symbol === l.symbol));
  const distinct = (all) => all.filter((l, i) => without([l], all.slice(0, i)).length);
  const inOrder = (found) => distinct([...found].sort((a, b) => a[0] - b[0]).flatMap(([, l]) => l ?? []));
  const used = (text, at) => distinct([...[...text.matchAll(FIGURE)].map((m) => inGraph(m[1], at)), ...formulas(text).map((tex) => inFormula(tex, at))].flatMap(inOrder));
  /** The quantities that the meanings of these lines need, and those that their meanings need. */
  function needed(shown, at) {
    const all = [...shown];
    for (const l of all) all.push(...without(used(`${l.meaning} ${l.unit ?? ""}`, at), all)); // the loop goes on over what it adds
    return all.slice(shown.length);
  }
  return { lines, used, needed, without, missing };
}

/** The end of the outermost block that holds the last formula or graph of a text, or of the text if there is none. */
function endOfLast(text) {
  const last = [...text.matchAll(/\$[^$]+\$|<eq\b|<figure\b/g)].at(-1)?.index ?? -1;
  let depth = 0;
  for (const { 0: tag, 1: closes, index } of text.matchAll(/<(\/?)(?:p|ul|ol|div|table|details|figure|eq|section|blockquote)\b[^>]*>/g)) {
    depth += closes ? -1 : 1;
    if (!depth && index > last) return index + tag.length;
  }
  return text.length;
}

/** A page with a list below each graph, and at the end of each section for what the lists of the section leave out. */
function placed(source, symbols, graph) {
  const withGraphs = source.replace(/(<figure\b[^>]*data-figure="[^"]+"[^>]*><\/figure>)(?!\s*<(?:symbols|figure|eq)\b)/g, `$1\n${EMPTY}`), { used, without } = reader(withGraphs, symbols, graph);
  let at = 0;
  const sections = withGraphs.split(/(?=<h2\b)/).map((section) => {
    const last = section.includes(CLOSE) ? section.lastIndexOf(CLOSE) + CLOSE.length : 0, tail = section.slice(last), end = last + endOfLast(tail);
    const left = without(used(tail, at + last), used(section.slice(0, last), at + last));
    at += section.length;
    return left.length ? `${section.slice(0, end)}\n${EMPTY}${section.slice(end)}` : section;
  });
  return sections.join("");
}

/** The heading of the list below these equations and graphs. */
function heading(beside) {
  const count = (tag) => beside.split(`<${tag}`).length - 1, words = [["diagram", count("figure")], ["equation", count("eq")]].filter(([, n]) => n).map(([word, n]) => `the ${word}${n > 1 ? "s" : ""}`);
  return words.length ? `Symbols in ${words.join(" and ")}` : "Symbols";
}

/** What each list of a page shows, in groups with a heading. What stands beside the list, an equation or a graph, is explained in full. Of
 * the text above and of the meanings a list explains what the section has not explained yet, and `again` is the rest. */
function listsOf(text, { used, needed, without }) {
  const starts = [0, ...[...text.matchAll(/<h2\b/g)].map((m) => m.index)];
  let end = 0, section = 0, explained = [];
  return [...text.matchAll(LIST)].map(({ 0: list, index: at }) => {
    const start = starts.findLast((i) => i <= at), piece = text.slice(Math.max(end, start), at);
    if (start !== section) [section, explained] = [start, []];
    end = at + list.length;
    const beside = piece.match(BESIDE)?.[0].trim() ?? "", direct = used(beside, at), above = without(used(piece.slice(0, piece.length - beside.length), at), direct), meant = needed([...direct, ...above], at);
    const isNew = (l) => !explained.some((x) => x.symbol === l.symbol && x.meaning === l.meaning);
    const groups = [[heading(beside), direct], [beside ? "In the text above" : "Symbols", above.filter(isNew)], ["Used in these definitions", meant.filter(isNew)]].filter(([, l]) => l.length).map(([title, lines]) => ({ title, lines }));
    const again = [...above, ...meant].filter((l) => !isNew(l));
    explained.push(...groups.flatMap((g) => g.lines));
    return { groups, again };
  });
}

/** The symbols of a page: its text with a place for every list, what each list shows, every line that is shown, the lines of the page that no
 * list shows, and the letters without a line. */
function nomenclature(source, symbols, graph) {
  const text = placed(source, symbols, graph), read = reader(text, symbols, graph), lists = listsOf(text, read), same = (l) => `${l.symbol} | ${l.meaning} | ${l.unit}`;
  read.used(text, text.length); // a letter without a line is missing also where no list stands
  const shown = [...new Map(lists.flatMap(({ groups, again }) => [...groups.flatMap((g) => g.lines), ...again]).map((l) => [same(l), l])).values()], seen = new Set(shown.map(same));
  return { text, lists, shown, lines: read.lines, unused: read.lines.filter((l) => !seen.has(same(l))), missing: [...read.missing], used: read.used, needed: read.needed };
}

/** The words of a label, and below them the meaning and the unit of every quantity in them. A review is of both: a new meaning in
 * symbols.json ends it, and a new symbol or another place of a list does not. */
function withMeanings(text, end, { used, needed }) {
  const words = text.replace(LIST, ""), last = end - 1, lines = used(words, last); // a text often ends where the next section starts
  const meanings = [...lines, ...needed(lines, last)].map(({ symbol, meaning, unit }) => [`$${symbol}$`, meaning, unit].filter(Boolean).join(" | "));
  return [words.replace(/\s+/g, " ").trim(), ...meanings.sort()].join("\n");
}

module.exports = { nomenclature, withMeanings, keysOf };
