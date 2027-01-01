// The drawings and the words of the pictures in graphs/exponent-ideas.js and of four pictures in graphs/stress-exponent-theory.js.
// Each picture is drawn on a canvas that writes down what it gets: what is drawn has a meaning in the legend, and the legend names nothing that is absent.
const test = require("node:test"), assert = require("node:assert");
const { load, settings } = require("../lib/testing");
const { figures: ideas } = load("exponent-ideas.js"), { figures: theory } = load("stress-exponent-theory.js");
const MINE = { ...ideas, ...Object.fromEntries(["scaling-force", "scaling-strain", "scaling-density", "form-conditions"].map((k) => [k, theory[k]])) };

/** What a picture draws at one setting: [{ kind, colour, x, y }], the labels, and the points outside their axes. */
function record(f, v, width) {
  const drawn = [], labels = [], outside = [], add = (kind, colour = "ink", x, y, thin, from = [x, y]) => drawn.push({ kind, colour, x, y, thin, from });
  const g = { width, height: typeof f.height === "function" ? f.height(width) : f.height };
  g.text = (x, y, text) => labels.push({ x, y, text });
  g.arrow = (x1, y1, x2, y2, s = {}) => add("arrow", s.colour, x2, y2, false, [x1, y1]);
  g.dot = (x, y, s = {}) => add(s.open ? "open" : "dot", s.colour, x, y);
  g.raw = (html) => {
    for (const [tag, name] of html.matchAll(/<(path|circle|rect)\b[^>]*>/g)) {
      const fill = /fill="var\(--(\w+)\)"/.exec(tag)?.[1], stroke = /stroke="var\(--(\w+)\)"/.exec(tag)?.[1], dash = /stroke-dasharray/.test(tag);
      const x = +/c?x="([-\d.]+)/.exec(tag)?.[1], y = +/c?y="([-\d.]+)/.exec(tag)?.[1];
      if (name === "circle") fill ? add("dot", fill, x, y) : add(dash && stroke !== "soft" ? "dash" : "open", stroke, x, y);
      else if (fill && fill !== "wash") add("full", fill);
      if (name === "path" && stroke) add(/h1[46]M/.test(tag) ? "tee" : dash ? "dash" : "line", stroke, NaN, NaN, stroke === "ink"); // black lines without a dash: outlines and dimensions
    }
  };
  g.axes = ({ x, y, box = [54, 34, width - 14, g.height - 50] }) => {
    const at = (o, p, q) => (t) => p + ((q - p) * (o.log ? Math.log(t / o.from) / Math.log(o.to / o.from) : (t - o.from) / (o.to - o.from)));
    const inside = (o) => (t) => t >= Math.min(o.from, o.to) - 1e-9 && t <= Math.max(o.from, o.to) + 1e-9, ix = inside(x), iy = inside(y), a = { X: at(x, box[0], box[2]), Y: at(y, box[3], box[1]) };
    labels.push({ text: x.label, axis: true }, { text: y.label, axis: true });
    a.line = (p, s = {}) => { if (p.filter((q) => ix(q[0]) && iy(q[1])).length > 1) add(s.dash ? "dash" : "line", s.colour, NaN, NaN, s.colour === "soft" && s.width <= 1.5); return a; };
    a.curve = (h, s = {}) => { const from = s.from ?? x.from, to = s.to ?? x.to; return a.line(Array.from({ length: 101 }, (_, i) => (x.log ? from * (to / from) ** (i / 100) : from + ((to - from) * i) / 100)).map((u) => [u, h(u)]), s); };
    a.area = (p, s = {}) => { add(s.fade > 0.8 ? "full" : "area", s.colour); return a; };
    a.point = (u, w, s = {}) => { if (ix(u) && iy(w)) add(s.open ? "open" : "dot", s.colour || "blue", a.X(u), a.Y(w)); else outside.push([u, w]); return a; };
    a.across = (w, s = {}) => a.line([[x.from, w], [x.to, w]], { dash: true, ...s }); a.up = (u, s = {}) => a.line([[u, y.from], [u, y.to]], { dash: true, ...s });
    a.label = (u, w, text) => { labels.push({ x: a.X(u), y: a.Y(w), text }); return a; };
    return a;
  };
  f.draw(v, g);
  return { drawn, labels, outside };
}

const SAME = { line: ["line", "thick", "arrow", "area"], thick: ["thick", "line"], dash: ["dash"], arrow: ["arrow"], dot: ["dot"], open: ["open"], area: ["area", "full"], full: ["full", "area"], tee: ["tee"] };
const all = (check) => { for (const [name, f] of Object.entries(MINE)) for (const v of settings(f)) for (const width of [360, 900]) check(name, f, v, record(f, v, width), f.legend ? f.legend(v) : [], `${name} ${JSON.stringify(v)} at ${width} pixels`); };

test("what is drawn has a meaning in the legend or a label beside it", () => {
  const faults = new Map();
  all((name, f, v, { drawn, labels }, legend, where) => {
    const words = `${legend.map(([, , t]) => t).join(" ")} ${f.caption(v)}`, WORD = { dot: /\bdots?\b/i, dash: /\b(dotted|dashed)\b/i, line: /\bin the colours of\b/i, open: /\bcircles?\b/i };
    for (const { kind, colour, x, y, thin, from } of drawn) {
      if (thin || colour === "bg") continue;
      const named = legend.some(([k, c]) => c === colour && SAME[kind].includes(k)), beside = labels.some((l) => [0, 0.25, 0.5, 0.75, 1].some((t) => Math.hypot(l.x - from[0] - t * (x - from[0]), l.y - from[1] - t * (y - from[1])) < 32));
      const said = WORD[kind]?.test(words) && (kind === "open" || legend.some(([, c]) => c === colour)); // the words name a second mark in the colour of an entry
      if (!named && !beside && !said) faults.set(`${name}: ${colour} ${kind}`, `for example ${where}`);
    }
  });
  assert.deepEqual([...faults], []);
});

test("the legend names nothing that is absent from the drawing", () => {
  const faults = new Map();
  all((name, f, v, { drawn }, legend, where) => {
    for (const [kind, colour, text] of legend) if (!drawn.some((d) => d.colour === colour && SAME[d.kind].includes(kind))) faults.set(`${name}: ${colour} ${kind} "${text}"`, `for example ${where}`);
  });
  assert.deepEqual([...faults], []);
});

test("every point lies within its axes", () => {
  const faults = [];
  all((name, f, v, { outside }, legend, where) => outside.length && faults.push(`${where}: ${JSON.stringify(outside[0])}`));
  assert.deepEqual(faults, []);
});

test("no word names a graph by its place, because the graphs stand below each other on a phone", () => {
  all((name, f, v, { labels }, legend, where) => {
    const words = JSON.stringify([f.alt, labels.map((l) => l.text), legend, f.values?.(v), f.caption(v)]);
    assert.doesNotMatch(words, /\b(left|right|upper|lower)(-hand)? (picture|graph|drawing|figure|panel|cell)|\bon the (left|right)\b/i, where);
  });
});
