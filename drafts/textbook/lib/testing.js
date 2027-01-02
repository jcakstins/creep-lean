// For the tests of the models in graphs/: graphs/<chapter>.test.js.
const assert = require("node:assert"), fs = require("fs"), path = require("path"), vm = require("vm");
const { solve } = require("./solve");
const BOOK = path.join(__dirname, ".."), PAPERS = path.join(BOOK, "../../series/papers");
const json = (...parts) => JSON.parse(fs.readFileSync(path.join(...parts), "utf8"));

/** Loads graphs/<file> without drawing it: what it exports with `module.exports`, and its figures by name. */
function load(file) {
  const figures = {}, module = {}, nothing = () => [];
  const range = (a, b, k = 1) => Array.from({ length: Math.floor((b - a) / k + 1e-9) + 1 }, (_, i) => a + i * k);
  const Book = { solve, range, num: (v, d = 2) => (+v).toFixed(d), ten: String, ticks: nothing, decades: nothing, figure: (name, f) => (figures[name] = f), data: (name) => json(BOOK, "data", `${name}.json`) };
  vm.runInNewContext(fs.readFileSync(path.join(BOOK, "graphs", file), "utf8"), { Book, module, console });
  return { ...module.exports, figures };
}

/** The stored results of the study of a paper, by the number in the name of its folder. */
const results = (part) => json(PAPERS, fs.readdirSync(PAPERS).find((f) => f.startsWith(`part-${part}-`)), "paper/results.json");

/** All combinations of the ends and the first values of the controls of a figure, with every choice. */
function settings({ controls = {}, choices = {} }) {
  const values = [...Object.entries(controls).map(([k, c]) => [k, [...new Set([c.min, c.value, c.max])]]), ...Object.entries(choices).map(([k, c]) => [k, c.options.map(([value]) => value)])];
  return values.reduce((all, [k, list]) => all.flatMap((v) => list.map((x) => ({ ...v, [k]: x }))), [{}]);
}

const near = (found, known, tol, what) => assert.ok(Math.abs(found - known) <= tol * Math.abs(known), `${what}: ${found} and not ${known}`);

module.exports = { load, results, settings, near };
