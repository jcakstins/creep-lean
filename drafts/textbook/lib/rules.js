// Rules for the sources of the pages that need no browser. Each rule returns sentences about what is wrong.
const { visible, proofLabels } = require("./model"), { surname } = require("./references");

const LETTERS =
  "alpha|beta|gamma|delta|epsilon|varepsilon|zeta|eta|theta|vartheta|kappa|lambda|mu|nu|xi|rho|sigma|tau|phi|varphi|chi|psi|omega|Gamma|Delta|Theta|Lambda|Sigma|Phi|Psi|Omega|ell|rate|minrate|strain|tr|tred|tredp|Cstar";
const WORDS = /\\(text|mathrm|operatorname\*?|begin|end|tag|hspace|mathsf|textit|mbox)\{[^}]*\}/g;
const OPERATORS =
  /\\(min|max|ln|log|exp|sinh|cosh|tanh|coth|sin|cos|tan|inf|sup|lim|arcsin|arctan|int|sum|prod|frac|dfrac|tfrac|sqrt|left|right|big|Big|bigg|Bigg|quad|qquad|dd|pd|partial|infty)(?![A-Za-z])/g;

/** Base letters of the symbols in a formula. */
function letters(tex) {
  const plain = tex.replace(/\\\\\[[^\]]*\]/g, " ").replace(WORDS, " ").replace(OPERATORS, " ");
  const found = plain.matchAll(new RegExp(`\\\\(${LETTERS})(?![A-Za-z])|\\\\[A-Za-z]+|([A-Za-z])`, "g"));
  return new Set([...found].map((m) => m[1] || m[2]).filter(Boolean));
}

/** Every letter of a formula is defined on the page, in a list of symbols or in a comment `known: a b`. */
function symbolsAreDefined(source, symbols) {
  const known = new Set([...source.matchAll(/<!-- known: (.*?) -->/g)].flatMap((m) => m[1].split(/[ ,]+/)));
  for (const [, list] of source.matchAll(/<symbols>([\s\S]*?)<\/symbols>/g))
    for (const line of list.split("\n").map((l) => l.trim()).filter(Boolean))
      for (const x of letters(line.startsWith("$") ? line.match(/^\$(.+?)\$/)[1] : symbols[line]?.[0] || "")) known.add(x);
  const text = source.replace(/<!--[\s\S]*?-->|<symbols>[\s\S]*?<\/symbols>|<(pre|code)\b[\s\S]*?<\/\1>/g, "");
  const used = [...text.matchAll(/<eq[^>]*>([\s\S]*?)<\/eq>|\$([^$]+)\$/g)].flatMap((m) => [...letters((m[1] || m[2]).replace(/&lt;/g, "<"))]);
  const missing = [...new Set(used)].filter((x) => !known.has(x));
  return missing.length ? [`symbols without a definition on this page: ${missing.join(" ")}`] : [];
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

module.exports = { letters, symbolsAreDefined, statementsAreLabelled, numbersAreNotTyped, citationsAreNotTyped };
