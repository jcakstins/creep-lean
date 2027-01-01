// Prints what the book claims with a theorem, as JSON: every label "proved" with its key, its printed text and
// its theorems, and every Lean declaration that a page shows. series/tools/book.py reads it.
const fs = require("fs"), path = require("path"), { visible, proofLabels, shownLean } = require("./model"), { quantities, spelledOut } = require("./symbols");

const pages = path.join(__dirname, "..", "pages"), labels = [], shown = new Set();
const symbols = quantities(JSON.parse(fs.readFileSync(path.join(__dirname, "..", "symbols.json"), "utf8")));
for (const file of fs.readdirSync(pages).filter((f) => f.endsWith(".html"))) {
  const source = spelledOut(visible(fs.readFileSync(path.join(pages, file), "utf8")), symbols), slug = path.basename(file, ".html");
  for (const name of shownLean(source)) shown.add(name);
  for (const { title, text, theorems } of proofLabels(source)) labels.push({ key: `${slug}: ${title.trim()}`, text: text.replace(/\s+/g, " ").trim(), theorems });
}
const twice = labels.map((l) => l.key).filter((k, i, all) => all.indexOf(k) !== i);
if (twice.length) throw new Error(`two labels below one heading: ${twice.join("; ")}`);
console.log(JSON.stringify({ labels, shown: [...shown] }));
