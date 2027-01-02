// The lists of symbols below equations, graphs and proofs. Their content follows from what stands above them, so that no list has a symbol
// too many or too few. A page says only where a list stands, and what symbols.json does not say of a quantity:
//   <symbols></symbols>      the quantities of the equations, the graphs and the text since the list before, or since the heading of the section
//   name | further words     in a list: words that hold for a quantity from here to the end of the section, and the unit if it is another one
//   $x$ | meaning | unit     in a list: a quantity of this section only. If the section uses it above, the line holds there as well
//   <symbols page>           its lines hold from here to the end of the page. A line of a section goes before one of the page
// A graph has a list of its own, and the end of a section has one for what no list of the section contains.
const { LIST, PIECE, GREEK, rows, written, markupOf } = require("./symbols"), { visible, formulas, spelling } = require("./formulas");

const EMPTY = "<symbols></symbols>", CLOSE = "</symbols>", WITH_LINE = new RegExp(`\\s*${LIST.source}`, "g"); // a list and the line that it stands on
const FIGURE = /<figure\b[^>]*data-figure="([^"]+)"[^>]*><\/figure>/g;
const BESIDE = /(?:<eq\b[^>]*>(?:(?!<\/eq>)[\s\S])*<\/eq>|<figure\b[^>]*><\/figure>|\s)+$/; // equations and graphs at the end of a text
const SCRIPT = /^ ?(?:\^\{ ?\\mathrm ?\{[^{}]*\} ?\})?(?:_\{(?:[^{}]|\{[^{}]*\})*\}|'+)|^ ?\^\{ ?\\mathrm ?\{[^{}]*\} ?\}/; // what makes another quantity of a letter: an index, a label above, a prime
const ACCENT = /\\(?:hat|bar|tilde|dot|ddot|boldsymbol)\s*\{?\s*$/; // as an index does
const isLetter = (key) => /^\\?[A-Za-z]+$/.test(key), isGeneric = (key) => /_\{(?:[a-z]|(?!kk)[i-l]{2})\}$/.test(key), isOneOfMany = (key) => /_\{[a-z\d+-]+\}$/.test(key), withoutIndex = (key) => key.replace(/_\{[^{}]*\}$|'+$/, "").trim();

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

/** The letters of the index of a symbol, upright ones as the index has them: i for S_i and for S_{i+1}, and \mathrm {B} for S_{\mathrm B}.
 * None if it has a number. */
function lettersOf(key) {
  const index = key.replace(/ ?[+-] ?\d(?=\}$)/, "").match(/_\{(\D*)\}$/)?.[1] ?? "", upright = /\\mathrm \{[^{}]*\}/g;
  return [...(index.match(upright) ?? []), ...(index.replace(upright, "").match(PIECE) ?? [])];
}

/** The places where the sections of a page start. */
const sectionsOf = (source) => [0, ...[...source.matchAll(/<h2\b/g)].map((m) => m.index)];

/** The quantities that a piece of a page uses, each with the line that holds for it there. `known` are letters that need no line, and `graph`
 * gives the words of a graph by its name. */
function reader(source, known, symbols, graph) {
  const lines = [...source.matchAll(LIST)].flatMap((m) => rows(m[2], symbols).map((row) => ({ ...row, at: m.index, isOfPage: Boolean(m[1]), keys: keysOf(row.symbol) })));
  const typed = lines.filter((l) => !l.name), missing = new Map();
  const long = [...new Set(typed.flatMap((l) => l.keys).filter((key) => !isLetter(key)))].sort((a, b) => b.length - a.length);
  const nameOf = (key) => [key.replace("\\", "")].find((name) => Object.hasOwn(symbols, name) && written(name) === key);

  const sections = sectionsOf(source), sectionOf = (at) => sections.findLast((i) => i <= at);
  const isHere = (l, at) => sectionOf(l.at) === sectionOf(at), isAbove = (l, at) => l.at <= at;
  /** The line of a quantity at a place: the last one above it in the section, or else the last one above it for the page. Without one, a quantity
   * of symbols.json has its general meaning, and a quantity of the page the line below in the section. */
  function line(key, at) {
    const own = lines.filter((l) => l.keys.includes(key)), here = own.filter((l) => isHere(l, at)), name = nameOf(key);
    return here.findLast((l) => isAbove(l, at)) ?? own.findLast((l) => l.isOfPage && isAbove(l, at)) ?? (name ? { ...symbols[name], name, symbol: key } : here[0]);
  }
  /** The line for a letter: its own, or that of S_i, which is also that of S_1 and of S. `isOne`: the letter has such an index. R_{11} is then that
   * of a line for R_{ij}, also if the letter R alone is another quantity. `accented` is the letter with its accent: \hat R_i is no R_i. Nor is
   * a symbol with a label above, whose line is for that label only. */
  function find(letter, at, isOne = false, accented = letter) {
    const generic = typed.filter((l) => (isHere(l, at) || (l.isOfPage && isAbove(l, at))) && l.keys.some((key) => isGeneric(key) && withoutIndex(key) === accented)), ofMany = generic.findLast((l) => isAbove(l, at)) ?? generic[0];
    return isOne ? (ofMany ?? line(letter, at)) : (line(letter, at) ?? ofMany);
  }
  const miss = (key, at) => missing.set(`${sectionOf(at)} ${key}`, { symbol: key, at: sectionOf(at) });
  /** Whether the reader learns what an index or a prime says: from the words of a line that holds here, from a line for all values of the index,
   * or from the line of a letter that is the index, which a letter of `known` does not need. */
  function isExplained(key, at, own) {
    if (key.startsWith("\\dot ") && own.meaning.includes("A dot denotes")) return true;
    const letters = key.replace(/_\{[^{}]*\}$/, "").trim(), index = lettersOf(key), said = [own, ...lines.filter((l) => isHere(l, at) || (l.isOfPage && isAbove(l, at)))].flatMap((l) => [...(l.name ? [] : [l.symbol]), ...formulas(l.meaning)]).map(spelling).join(" ; ");
    const isForAll = () => [...said.matchAll(/ ?_\{[a-z]{1,2}\}/g)].some(({ 0: script, index: i }) => {
      const before = said.slice(0, i).endsWith(letters) && said.slice(0, i - letters.length);
      return isGeneric(script) && before !== false && !/[A-Za-z]$/.test(before) && !ACCENT.test(before);
    });
    const isNumber = /_\{[a-z\d +-]+\}$/.test(key.replace(/\\[A-Za-z]+(?! *[_^{])/g, (name) => (nameOf(name) ? "i" : name))); // a quantity of symbols.json such as \steps is one
    return said.includes(key) || (index.length > 0 && index.every((letter) => known.has(letter) || typed.includes(line(letter, at)))) || (isNumber && isForAll());
  }

  function inFormula(tex, at) {
    const found = [], whole = spelling(tex);
    let rest = whole;
    for (const key of long.filter((k) => line(k, at)))
      for (let i = rest.indexOf(key); i >= 0; i = rest.indexOf(key)) {
        found.push([i, line(key, at)]);
        rest = rest.slice(0, i) + " ".repeat(key.length) + rest.slice(i + key.length);
      }
    const indices = indicesOf(rest);
    for (const { 0: piece, index } of rest.matchAll(PIECE)) {
      const isLabel = indices.some(([from, to]) => from < index && index < to), after = whole.slice(index + piece.length), script = after.match(SCRIPT)?.[0] ?? "", accented = spelling((whole.slice(0, index).match(ACCENT)?.[0] ?? "").replace("{", "") + piece), own = find(piece, at, isOneOfMany(script), accented);
      // A letter in an index is a label, such as B for heat B, unless it is a quantity here, such as i. \Delta before a symbol is a sign.
      const isWord = piece.length > 1, isCounted = isLabel ? own && (isWord || (!own.name && !known.has(piece))) : own || (isWord ? GREEK[piece.slice(1)] : !known.has(piece));
      if (!isCounted || (piece === "\\Delta" && !own && /^ *[\\A-Za-z]/.test(after))) continue;
      const key = spelling(accented + script);
      if (!own) miss(accented, at);
      else {
        found.push([index, own]);
        if (key !== piece && !isLabel && !own.keys?.includes(key) && !isExplained(key, at, own)) miss(key, at);
      }
    }
    return found;
  }
  /** A longer symbol as a graph writes it: \sigma_0 is [[$sigma]]_{0}. The signs * for italics are left out. */
  const signs = long.flatMap((key) => {
    const withNames = key.replace("\\times", "×").replace(/\\mathrm ?\{([^{}]*)\}/g, "$1").replace(/\\([A-Za-z]+) ?/g, (command, name) => (nameOf(`\\${name}`) ? `[[$${name}]]` : (GREEK[name] ?? name)));
    const firstNamed = /^[A-Za-z]/.test(key) && nameOf(key[0]) ? `[[$${key[0]}]]${withNames.slice(1)}` : withNames;
    return [...new Set([withNames, firstNamed, markupOf(key, symbols).replaceAll("*", "")])].map((sign) => [sign.replaceAll(" ", "").normalize("NFD"), key]);
  });
  function inGraph(name, at) {
    const found = [], text = graph(name).normalize("NFD"); // a letter and its accent are two signs
    const plain = text.replaceAll("*", "");
    let rest = plain;
    for (const [sign, key] of signs.filter(([, k]) => line(k, at)))
      for (let i = rest.indexOf(sign); i >= 0; i = rest.indexOf(sign)) {
        found.push([i, line(key, at)]);
        rest = rest.slice(0, i) + " ".repeat(sign.length) + rest.slice(i + sign.length);
      }
    /** A letter of a graph with its index, as a formula writes it. An index of more than one letter is upright. */
    const add = (piece, index, length) => {
      const script = plain.slice(index + length).match(/^_\{([^{}]*)\}/)?.[1].replace(/\[\[\$(\w+)\]\]/g, (_, name) => written(name)), isItalic = /\\|^[a-z\d]$|^[i-lx-z]{2}$/.test(script);
      const slanted = `_{${script}}`, upright = `_{\\mathrm {${script}}}`, form = script && (isItalic ? [slanted, upright] : [upright, slanted]).map((s) => spelling(piece + s)), own = find(piece, at, Boolean(script) && isOneOfMany(form[0]));
      if (!own) return miss(piece, at);
      found.push([index, own]);
      if (!script || own.keys?.some((k) => form.includes(k))) return;
      if (!form.some((k) => isExplained(k, at, own))) miss(form[0], at);
      found.push(...form.flatMap(lettersOf).flatMap((letter) => typed.filter((l) => l === line(letter, at)).map((l) => [index, l])));
    };
    for (const { 0: sign, 1: quantity, index } of rest.matchAll(/\[\[\$([A-Za-z]+)\]\]/g)) add(written(quantity), index, sign.length);
    for (const sign of new Set([...text.matchAll(/\*([^*\s]\p{M}*)\*/gu)].map((m) => m[1]))) {
      const names = Object.keys(GREEK).filter((n) => GREEK[n] === sign).map((n) => `\\${n}`), piece = names.find((n) => find(n, at)) ?? names[0] ?? sign; // \Phi and \varPhi
      if (known.has(piece)) continue;
      for (const { index } of rest.matchAll(new RegExp(`(?<![A-Za-z$])${sign}(?![A-Za-z])`, "gu"))) add(piece, index, sign.length);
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
function placed(source, known, symbols, graph) {
  const withGraphs = source.replace(/(<figure\b[^>]*data-figure="[^"]+"[^>]*><\/figure>)(?!\s*<(?:symbols|figure|eq)\b)/g, `$1\n${EMPTY}`), { used, without } = reader(withGraphs, known, symbols, graph);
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
 * the text above and of the meanings a list explains what the section has not explained yet, and `again` is the rest. `from` and `at` are the
 * ends of the text that the list is for. */
function listsOf(text, { used, needed, without }) {
  const starts = sectionsOf(text);
  let end = 0, section = 0, explained = [];
  return [...text.matchAll(LIST)].map(({ 0: list, index: at }) => {
    const start = starts.findLast((i) => i <= at), from = Math.max(end, start), piece = text.slice(from, at);
    if (start !== section) [section, explained] = [start, []];
    end = at + list.length;
    const beside = piece.match(BESIDE)?.[0].trim() ?? "", direct = used(beside, at), above = without(used(piece.slice(0, piece.length - beside.length), at), direct), meant = needed([...direct, ...above], at);
    const isNew = (l) => !explained.some((x) => x.symbol === l.symbol && x.meaning === l.meaning);
    const groups = [[heading(beside), direct], [beside ? "In the text above" : "Symbols", above.filter(isNew)], ["Used in these definitions", meant.filter(isNew)]].filter(([, l]) => l.length).map(([title, lines]) => ({ title, lines }));
    const again = [...above, ...meant].filter((l) => !isNew(l));
    explained.push(...groups.flatMap((g) => g.lines));
    return { groups, again, from, at };
  });
}

const title = (text, at) => text.slice(at).match(/^<h2\b[^>]*>([\s\S]*?)<\/h2>/)?.[1].trim() ?? "";

/** The symbols of a page: its text without comments and with a place for every list, what each list shows, every line that is shown, the lines
 * of the page that no list shows, and the symbols without a line, each with the title of its section. */
function nomenclature(source, symbols, graph) {
  const known = new Set([...source.matchAll(/<!-- known: (.*?) -->/g)].flatMap((m) => m[1].split(/[ ,]+/)));
  const text = placed(visible(source), known, symbols, graph), read = reader(text, known, symbols, graph), lists = listsOf(text, read), same = (l) => `${l.symbol} | ${l.meaning} | ${l.unit}`;
  const strange = text.replace(LIST, "").match(/<\/?symbols\b[^>]*>/);
  if (strange) throw new Error(`list of symbols not understood: ${strange[0]}`);
  sectionsOf(text).forEach((from, i, all) => read.used(text.slice(from, all[i + 1]), (all[i + 1] ?? text.length) - 1)); // a symbol without a line is missing also where no list stands
  const shown = [...new Map(lists.flatMap(({ groups, again }) => [...groups.flatMap((g) => g.lines), ...again]).map((l) => [same(l), l])).values()], seen = new Set(shown.map(same));
  const missing = [...read.missing.values()].map(({ symbol, at }) => ({ symbol, section: title(text, at) }));
  return { text, lists, shown, lines: read.lines, unused: read.lines.filter((l) => !seen.has(same(l))), missing, used: read.used, needed: read.needed };
}

/** The words of a label, from one place of a page to another, and below them the meaning and the unit of every quantity in them, as the lists
 * of the page print them. A review is of both: a new meaning in symbols.json ends it, and a new symbol or another place of a list does not. */
function withMeanings({ text, lists, used, needed }, from, end) {
  const places = lists.filter((l) => l.from < end && l.at > from), last = places.at(-1);
  if (!last || last.at < end) places.push({ from: last?.at ?? from, at: end - 1 }); // words below all lists of the section
  const meanings = places.flatMap((l) => {
    const words = used(text.slice(Math.max(from, l.from), Math.min(end, l.at)).replace(LIST, "").replace(FIGURE, ""), l.at);
    return [...words, ...needed(words, l.at)].map(({ symbol, meaning, unit }) => [`$${symbol}$`, meaning, unit].filter(Boolean).join(" | "));
  });
  return [text.slice(from, end).replace(WITH_LINE, "").replace(/\s+/g, " ").trim(), ...[...new Set(meanings)].sort()].join("\n");
}

module.exports = { nomenclature, withMeanings, keysOf };
