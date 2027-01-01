// Prints what the book claims with a theorem, as JSON: every label "proved" with its key, its printed text and
// its theorems, and every Lean declaration that a page shows. series/tools/book.py reads it.
const fs = require("fs"), path = require("path"), { proofLabels, shownLean } = require("./model");

const pages = path.join(__dirname, "..", "pages"), labels = [], shown = new Set();
for (const file of fs.readdirSync(pages).filter((f) => f.endsWith(".html"))) {
  const source = fs.readFileSync(path.join(pages, file), "utf8"), slug = path.basename(file, ".html");
  for (const name of shownLean(source)) shown.add(name);
  for (const { at, title, theorems } of proofLabels(source)) {
    // a label stands in the frame of a statement, or below a heading and speaks for its section
    const text = source.slice(at).split(/<\/div>|<h[1-6]\b/)[0].replace(/\s+/g, " ").trim();
    labels.push({ key: `${slug}: ${title.trim()}`, text, theorems });
  }
}
const twice = labels.map((l) => l.key).filter((k, i, all) => all.indexOf(k) !== i);
if (twice.length) throw new Error(`two labels below one heading: ${twice.join("; ")}`);
console.log(JSON.stringify({ labels, shown: [...shown] }));
