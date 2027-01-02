// What a graph says. It is drawn without a browser, by lib/book.js, in each of its choices and at the ends of its controls.
const fs = require("fs"), path = require("path"), vm = require("vm"), { solve } = require("./solve");

/** Settings that show every word of a graph: all choices, and each control at its ends with the others at their first values. */
function settings({ controls = {}, choices = {} }) {
  const first = Object.fromEntries(Object.entries(controls).map(([k, c]) => [k, +c.value]));
  const chosen = Object.entries(choices).reduce((all, [k, c]) => all.flatMap((v) => c.options.map(([value]) => ({ ...v, [k]: value }))), [first]);
  return [...chosen, ...Object.entries(controls).flatMap(([k, c]) => [c.min, c.max].map((value) => ({ ...chosen[0], [k]: +value })))];
}

/** For a book with these `figures` and this function `read`: the words of a graph by its name, in the markup of lib/book.js, without drawing twice. */
function words({ figures, read }) {
  const files = {}, said = {};
  function declared(file) {
    const window = {}, context = vm.createContext({ window, module: {}, console });
    vm.runInContext(fs.readFileSync(path.join(__dirname, "book.js"), "utf8"), context);
    const found = {}, Book = { ...window.Book, solve, figure: (name, f) => (found[name] = f), data: (name) => JSON.parse(read(`data/${name}.json`)) };
    vm.runInContext(`{ const Book = window.Book; ${read(`graphs/${file}`)} }`, Object.assign(context, { window: { Book } }));
    return { found, Book };
  }
  return (name) => {
    if (said[name] !== undefined) return said[name];
    if (!figures[name]) throw new Error(`no figure ${name} in graphs/`);
    const { found, Book } = (files[figures[name].file] ??= declared(figures[name].file)), f = found[name], all = new Set();
    for (const c of Object.values(f.controls || {})) all.add(c.label);
    for (const c of Object.values(f.choices || {})) for (const [, label] of c.options) all.add(label);
    for (const v of settings(f)) {
      const width = 620, g = Book.surface(width, typeof f.height === "function" ? f.height(width) : f.height || 360, name);
      f.draw(v, g);
      for (const c of Object.entries(f.controls || {})) if (c[1].show) all.add(c[1].show(v[c[0]], v));
      for (const text of [...g.words, ...(f.legend?.(v) || []).map(([, , t]) => t), ...(f.values?.(v) || []).flat(), f.caption?.(v) ?? ""]) all.add(String(text));
    }
    return (said[name] = [...all].join("\n"));
  };
}

module.exports = { words };
