// The quantities of the book. symbols.json gives each its symbol, its meaning and its unit, once: {name: {symbol, meaning, unit}}.
// A text refers to a quantity by its name, so that a change in symbols.json reaches every page:
//   in a formula    \name, or the letter itself if the name is one letter
//   in <symbols>    a line "name", "name | further words", or "name | further words | unit" if the unit is another one on this page
//   in a graph      [[$name]]
// A symbol can contain other quantities by their names, as in \rate_{\min}, and with the backslash also if the name is one letter: \Q_D.
const LIST = /<symbols>([\s\S]*?)<\/symbols>/g;
const GREEK = {
  alpha: "α", beta: "β", gamma: "γ", delta: "δ", epsilon: "ϵ", varepsilon: "ε", zeta: "ζ", eta: "η", theta: "θ", vartheta: "ϑ", kappa: "κ", lambda: "λ", mu: "μ", nu: "ν", xi: "ξ",
  rho: "ρ", varrho: "ϱ", sigma: "σ", tau: "τ", phi: "ϕ", varphi: "φ", chi: "χ", psi: "ψ", omega: "ω", ell: "ℓ",
  Gamma: "Γ", Delta: "Δ", Theta: "Θ", Lambda: "Λ", Pi: "Π", Sigma: "Σ", Phi: "Φ", Psi: "Ψ", Omega: "Ω", varGamma: "Γ", varPi: "Π", varPhi: "Φ",
};
const ACCENTS = { bar: "\u0304", hat: "\u0302", tilde: "\u0303", dot: "\u0307" }; // Unicode puts them behind their letter
/** The pieces of a formula: a line break or a word as a whole, a command, a letter. */
const PIECE = /\\\\(?:\[[^\]]*\])?|\\(?:mathrm|text|operatorname\*?|begin|end|hspace)\s*(?:\{[^{}]*\}|[A-Za-z])|\\[A-Za-z]+|[A-Za-z]/g;

/** A quantity as the source of a formula writes it. */
const written = (name) => (name.length === 1 ? name : `\\${name}`);

/** The quantities in the text of symbols.json. A name or an entry that no text could use is an error, and so is a name that stands twice:
 * JSON.parse keeps the last one without a word, and the pages of the first would show its symbol. */
function quantities(text) {
  const list = JSON.parse(text), names = [...text.matchAll(/"(\w+)"\s*:\s*\{/g)].map(([, name]) => name), twice = names.find((name, i) => names.indexOf(name) !== i);
  if (twice) throw new Error(`symbols.json: ${twice} stands there twice`);
  for (const [name, { symbol, meaning, unit }] of Object.entries(list)) {
    if (!/^[A-Za-z]+$/.test(name)) throw new Error(`symbols.json: a name consists of letters: ${name}`);
    if (!symbol || !meaning || !unit) throw new Error(`symbols.json: ${name} needs a symbol, a meaning and a unit`);
  }
  return list;
}

function find(symbols, name) {
  if (!Object.hasOwn(symbols, name)) throw new Error(`unknown symbol ${name}: symbols.json has no such name`);
  return symbols[name];
}

/** A formula with the symbols in place of the names. `inside` are the quantities whose symbol it is: \bar\sigma can be the symbol of sigma. */
const printed = (tex, symbols, inside = []) =>
  tex.replace(PIECE, (piece, at) => {
    const name = piece.replace("\\", ""), refers = inside.length ? piece !== name : piece === written(name);
    if (!refers || !Object.hasOwn(symbols, name) || inside.includes(name)) return piece;
    const symbol = printed(symbols[name].symbol, symbols, [...inside, name]);
    return /[_^]\s*$/.test(tex.slice(0, at)) ? `{${symbol}}` : ` ${symbol} `;
  });

/** The symbol of a quantity in the markup of the graphs (lib/book.js). It follows from the formula, so that no symbol is written twice.
 * A backslash is left where the markup has no sign for it. */
function markup(name, symbols) {
  const signs = (tex) =>
    tex
      .replace(/\\(bar|hat|tilde|dot)\s*(\{[^{}]*\}|\\[A-Za-z]+|\w)/g, (_, accent, letter) => letter + ACCENTS[accent])
      .replace(/\\mathrm(?![A-Za-z])|\\(min|max)(?![A-Za-z])/g, "$1")
      .replace(/\\([A-Za-z]+)/g, (command, letter) => GREEK[letter] || command)
      .replace(/[{}\s]/g, "");
  // Small letters and \varPi are slanted in a formula, capital Greek letters are upright.
  const slanted = (tex) => signs(tex.replace(/\\var(Gamma|Pi|Phi)/g, "*\\$1*")).replace(/ε\u0307/g, "@").replace(/[a-zA-Zα-ωϑϕϱϵℓ]\p{M}?/gu, "*$&*");
  const parts = printed(written(name), symbols).split(/([_^]\s*(?:\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\}|\\[A-Za-z]+|\S))/);
  return parts.map((part, i) => (i % 2 ? `${part[0]}{${signs(part.slice(1))}}` : slanted(part))).join("");
}

/** The text of a graph with the symbols in place of the names. Indices and powers are upright. */
function inGraph(text, symbols) {
  const draw = (_, name) => {
    const sign = find(symbols, name) && markup(name, symbols);
    if (sign.includes("\\")) throw new Error(`symbols.json: a graph cannot draw the symbol of ${name}`);
    return sign;
  };
  const NAME = /\[\[\$([A-Za-z]+)\]\]/g, SCRIPT = /[_^]\{(?:[^{}]|\{[^{}]*\})*\}/g;
  return text.replace(SCRIPT, (script) => script.replace(NAME, (...m) => draw(...m).replace(/\*([^*]+)\*/g, "$1"))).replace(NAME, draw);
}

/** One line of a list of symbols: the name of a quantity, or `$x$ | meaning | unit` for a quantity of this page only. */
function row(line, symbols) {
  const columns = line.match(/(?:\$[^$]*\$|[^|$])+/g).map((t) => t.trim()); // a bar inside a formula separates nothing
  if (!line.startsWith("$")) {
    const [name, further, unit = find(symbols, name).unit] = columns, { meaning } = find(symbols, name);
    if (columns.length > 3) throw new Error(`symbol line ${line}`);
    if (columns[2] === find(symbols, name).unit) throw new Error(`symbol line ${line}: this unit of ${name} stands in symbols.json`);
    return { name, further, symbol: written(name), meaning: further ? `${meaning}. ${further}` : meaning, unit };
  }
  const symbol = columns[0].match(/^\$([^$]+)\$$/);
  if (!symbol || columns.length < 2 || columns.length > 3) throw new Error(`symbol line ${line}`);
  return { symbol: symbol[1], meaning: columns[1], unit: columns[2] };
}

function rows(list, symbols) {
  const all = list.split("\n").map((l) => l.trim()).filter(Boolean).map((line) => row(line, symbols)), names = all.map((r) => r.name).filter(Boolean);
  const twice = names.find((name, i) => names.indexOf(name) < i);
  if (twice) throw new Error(`symbol line ${twice}: it stands twice in one list`);
  return all;
}

/** All lines of the lists of a page. */
const listed = (source, symbols) => [...source.matchAll(LIST)].flatMap((m) => rows(m[1], symbols));

/** A page whose lists of symbols give the meaning and the unit on every line. A review is of this text: a new meaning in
 * symbols.json ends it, and a new symbol does not. */
const spelledOut = (source, symbols) =>
  source.replace(LIST, (_, list) => {
    const lines = rows(list, symbols).map(({ symbol, meaning, unit }) => [`$${symbol}$`, meaning, unit].filter(Boolean).join(" | "));
    return `<symbols>\n${lines.join("\n")}\n</symbols>`;
  });

module.exports = { LIST, GREEK, PIECE, written, quantities, printed, markup, inGraph, rows, listed, spelledOut };
