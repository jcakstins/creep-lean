// Rules for the sources of the pages that need no browser. Each rule returns sentences about what is wrong.
const { labelTargets } = require("./model");

const LETTERS =
  "alpha|beta|gamma|delta|epsilon|varepsilon|zeta|eta|theta|vartheta|kappa|lambda|mu|nu|xi|rho|sigma|tau|phi|varphi|chi|psi|omega|Gamma|Delta|Theta|Lambda|Sigma|Phi|Psi|Omega|ell|rate|minrate|strain|tr|Cstar";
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

/** Every statement has a label, and the label of a proved one leads to a theorem on the page. */
const statementsAreLabelled = (source) =>
  labelTargets(source).flatMap(({ title, kind, target }) => {
    if (!title) return [];
    if (!kind) return [`statement "${title}" has no status`];
    return kind === "proved" && !target ? [`statement "${title}" has no theorem`] : [];
  });

/** Numbers of chapters, sections and equations follow from names. A typed number is right only for another work, whose year stands before it. */
function numbersAreNotTyped(source) {
  const text = source.replace(/<!--[\s\S]*?-->|<(pre|code|eq)\b[\s\S]*?<\/\1>|\$[^$]*\$/g, " ");
  const typed = [...text.matchAll(/\b(sections?|chapters?)\s+\d+(\.\d+)*|\b(equations?|eqs?\.?)\s+\(\d+\)/gi)];
  const isForeign = (m) => /\b(19|20)\d\d\b/.test(text.slice(Math.max(0, m.index - 90), m.index));
  const wrong = typed.filter((m) => !isForeign(m)).map((m) => `typed number "${m[0]}": write [[page]] or [[page:equation]]`);
  if (/<eq n=/.test(source)) wrong.push('<eq n="…">: give the equation a name, <eq id="…">');
  if (/class="subpages"/.test(source)) wrong.push("typed list of sections: write <sections></sections>");
  return wrong;
}

module.exports = { letters, symbolsAreDefined, statementsAreLabelled, numbersAreNotTyped };
