// Prints what the book claims with a theorem, as JSON: every label "proved" with its key, its printed text and
// its theorems, and every Lean declaration that a page shows. series/tools/book.py reads it.
const path = require("path"), { open, proofLabels, shownLean } = require("./model"), { withMeanings } = require("./nomenclature");

const model = open(path.join(__dirname, "..")), labels = [], shown = new Set();
for (const slug of [...model.written].sort()) {
  const page = model.symbolsOf(slug);
  for (const name of shownLean(page.text)) shown.add(name);
  for (const { title, from, end, theorems } of proofLabels(page.text)) labels.push({ key: `${slug}: ${title.trim()}`, text: withMeanings(page, from, end), theorems });
}
const twice = labels.map((l) => l.key).filter((k, i, all) => all.indexOf(k) !== i);
if (twice.length) throw new Error(`two labels below one heading: ${twice.join("; ")}`);
console.log(JSON.stringify({ labels, shown: [...shown] }));
