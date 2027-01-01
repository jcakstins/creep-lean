# Guide for the authors of the textbook

The textbook goes through the whole research of `drafts/`. Its reader is a graduate student or an engineer
who knows calculus, mechanics of materials and a little fracture mechanics, and has not read the drafts. The
reader wants to understand the equations, to see how each result is proved, step by step in symbolic
mathematics, to see diagrams and graphs, and to know what is not known.

## Content of a chapter

- **Chapter page**: the question; the component or test it matters for; the classical theory; what was asked and why;
  the results, each with its conditions and its status; one graph or diagram that shows the main result; what
  remains unknown; a list of the subpages (`<ul class="subpages"><li><a href="slug.html">Title</a><br>one line</li></ul>`).
- **Subpage with a proof**: the situation in words with a diagram; definitions; the statement in a
  `div.statement` with all conditions and its status; the idea of the proof in two or three sentences; the proof as `ol.proof`,
  each step with a heading, the reason in words and the equation; the place where each condition is used; a worked example with
  numbers; a graph that shows the statement and, where possible, a case in which a condition fails; the Lean
  statement (`<lean>`); the limits; one or two exercises with solutions in `details.more`.
- **Subpage with data**: the source of the data; the method; a graph of the measured points; the result; what it
  supports and what it does not show.

The steps of a proof must be complete enough to be checked with pencil and paper. Long algebra goes into
`<details class="more"><summary>…</summary>…</details>` in full, not into "it can be shown". The Lean proof and the
README of the draft are the sources. Where the order differs from Lean, say so.

## Rules

1. `AGENTS.md` of the repository binds you. Above all: no claim larger than its proof, and every condition
   without which a statement is false stands beside it, also in leads, captions and summaries.
2. **Every mathematical statement is proved in Lean or is not in the book.** This is the rule of the person who commissioned the book: "if we can prove something and something is within our control, then let us eliminate any ambiguity". It covers every formula that the text derives, also simple ones, exercises and worked relations. If the drafts have no theorem for it, prove it in `drafts/textbook/<Chapter>.lean` (own namespace, comments in words, an `example` with numbers) and show it with `<lean file="textbook/<Chapter>.lean" name="…">`. If it cannot be proved, leave it out.
   Every result carries one status: `proved` (Lean), `computed` (numerical calculation by a program, cases named), `data` (measurements, material named), `assumed` (a law or property of steel taken from the literature, **always with its source**), `open` (not known, only in chapter 7, chapter 8 and in lists of what is not known). There is no status for hand derivations or withdrawn claims. Errors of the past are not told in the book. They stand in the correction files of the drafts. A limit of a result is still stated.
   Do not call something proved because a related statement is proved. Compare the printed statement with the Lean statement, condition by condition.
   Definitions are marked as definitions in the text. They need no proof.
3. Every symbol is defined in a `<symbols>` block next to the equation or graph in which it stands, with its unit. Repetition
   is wanted. A page defines every symbol it uses, also those of its graphs. `check.js` looks for letters without a definition.
4. Notation: creep rate `\rate`, minimum creep rate `\minrate`, creep strain `\strain`, time to rupture `\tr`, stress `\sigma`,
   stress exponent `n`, shear modulus `G`, gas constant `R`. Never `R` for a creep rate, although the drafts do so. Translate the drafts.
5. Numbers come from the READMEs, result files and programs of the drafts, never from memory. Statements about the literature need a
   source with page or equation number where you have it. If you have no source, leave the statement out.
6. Language: formal, impersonal and dry, as in an engineering journal, but explanatory. Short sentences. Headings are noun phrases. No slogans, no
   metaphors, no rhetorical questions in headings. Established terms (bulk, conservative, heat, minimum creep rate). British spelling. No em dashes.
7. Graphs: each axis has a name, a symbol and a unit. Each line and point has an entry in the legend that says what it is, with symbols. The caption says
   whether it is a schematic, a calculation or a measurement, and with which values. Controls where a change teaches something.
8. Nothing confidential, no personal data, no name of a language model.

## Form of a page

A page is `pages/<slug>.html`, only the contents below the title. The list of pages is in `book.json`. Do not change it. Look at
`pages/dislocation-creep.html` and `graphs/foundations.js` as the pattern.

| Form | Meaning |
|---|---|
| `$…$` | formula in the text, LaTeX (KaTeX). Write `\lt`, `\gt` or `&lt;` for < and > |
| `<eq n="3">…</eq>` | displayed formula, with a number if `n` is given (then the id is `eq-3`). Break long ones with `\begin{aligned}…\end{aligned}` so that they fit a phone |
| `<symbols>` lines `</symbols>` | one line for each symbol: a key of `symbols.json`, or `$\tau$ \| meaning \| unit` (unit `none` without dimension). Use own lines where a symbol means something else in your chapter |
| `<status kind="proved"></status>` | status (`proved`, `computed`, `data`, `assumed`, `open`), with the standard text or your own |
| `<status kind="proved" by="name">` | in a `div.statement` the label is a link to the theorem. Without `by` it is the first `<lean>` after the statement |
| `<lean file="crack-life-bound/CrackLife.lean" name="one_step"></lean>` | statement in Lean, taken from the file, with a link. The name must exist |
| `<figure data-figure="name"></figure>` | graph from `graphs/<chapter>.js` |
| `<div class="box"><h3>…</h3>…</div>` | example, exercise, remark |
| `<div class="scroll"><table>…</table></div>` | table. `<table class="stack">` for tables with text on a phone |
| `<!-- known: d i j -->` | letters that need no definition (differential, indices explained in the text) |
| `<a href="slug.html#eq-3">` | link to another page |

Macros: `\rate \minrate \strain \tr \Cstar \dd` (upright d) `\pd` (partial).

## Graphs

Write them in `graphs/<your chapter>.js`, inside `{ … }`. Load data with `Book.data("name")` from `data/name.json`, which a small program or
command extracts from the files of the drafts (say in the caption where the data come from; keep only what is drawn). API: read `lib/book.js`.

`Book.figure(name, {alt, height, controls, choices, draw(v, g), legend(v), values(v), caption(v)})`. In `draw`: `const a = g.axes({x: {from, to, log, ticks, label}, y: {…}})`, then
`a.curve(f, {colour, dash, width, from, to})`, `a.line(points, …)`, `a.area(points, …)`, `a.point(x, y, {colour, open, size, title})`, `a.error(x, y, e)`, `a.across(y)`, `a.up(x)`,
`a.label(x, y, text, {dx, dy, at, bold})`; for diagrams `g.raw(svg)`, `g.arrow(x1, y1, x2, y2, {colour})`, `g.dot`, `g.text(x, y, text)`, `g.width`, `g.height`.
Labels use `*italic*`, `_{sub}`, `^{super}` and `@` for ε with a dot. Colours: blue, red, ink, soft, gold, violet, bg, wash. Ticks: `Book.ticks(1, 2, 5)`, `Book.decades(-3, 3)`.
Width is about 820 px on a screen and 358 px on a phone: place labels so that they do not collide in either. Axis labels at most 44 characters.

## Commands, from `drafts/textbook`

`SITE=<your scratch folder>/site node build.js slug1 slug2 …` builds only these pages. `SITE=… node check.js slug1 …` checks them.
`node /tmp/claude-0/s/675531410919/scratchpad/tb/shot.js $SITE slug 1280 out.png open` makes a picture with all details open (also 390 wide). Look at the pictures with the
Read tool, cut into pieces of at most 2,000 px, and correct what collides, overflows or reads badly.

Check Lean only with `/tmp/claude-0/s/675531410919/scratchpad/tb/lean.sh file.lean`, which lets two processes run at a time (no output means no error). No `sorry`, no added axiom, no `native_decide`.
