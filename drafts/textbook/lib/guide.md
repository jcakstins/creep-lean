# Guide for the authors of the textbook

The textbook goes through the whole research of `drafts/`. Its reader is a graduate student or an engineer
who knows calculus, mechanics of materials and a little fracture mechanics, and has not read the drafts. The
reader wants to understand the equations, to see how each result is proved, step by step in symbolic
mathematics, to see diagrams and graphs, and to know what is not known.

## Content of a chapter

- **Chapter page**: the question; the component or test it matters for; the classical theory; what was asked and why;
  the results, each with its conditions and its status; one graph or diagram that shows the main result; what
  remains unknown; the list of its sections (`<sections></sections>`).
- **Subpage with a proof**: the situation in words with a diagram; definitions; the statement in a
  `div.statement` with all conditions and its status; the idea of the proof in two or three sentences; the proof as `ol.proof`,
  each step with a heading, the reason in words and the equation; the place where each condition is used; a worked example with
  numbers; a graph that shows the statement and, where possible, a case in which a condition fails; the Lean
  statement (`<lean>`); the limits; one or two exercises with solutions in `details.more`.
- **Subpage with data**: the source of the data; the method; a graph of the measured points; the result; what it
  supports and what it does not show.

The steps of a proof must be complete enough to be checked with pencil and paper. Long algebra goes into
`<details class="more"><summary>…</summary>…</details>` in full, not into "it can be shown". The Lean proof is
the source. `record.md` of the draft explains it in words. Where the order differs from Lean, say so.

## Rules

1. `AGENTS.md` of the repository binds you. Above all: no claim larger than its proof, and every condition
   without which a statement is false stands beside it, also in leads, captions and summaries.
2. **Every mathematical statement is proved in Lean or is not in the book.** This is the rule of the person who commissioned the book: "if we can prove something and something is within our control, then let us eliminate any ambiguity". It covers every formula that the text derives, also simple ones, exercises and worked relations. If the drafts have no theorem for it, prove it in `drafts/textbook/<Chapter>.lean` (own namespace, comments in words, and a case with numbers as a theorem in the namespace `Example`) and show it with `<lean name="…">`. If it cannot be proved, leave it out.
   Every result carries one status: `proved` (Lean), `computed` (numerical calculation by a program, cases named), `data` (measurements, material named), `assumed` (a law or property of steel taken from the literature, **always with its source**), `open` (not known, only in the chapter of open questions and in lists of what is not known). There is no status for hand derivations or withdrawn claims. Errors of the past are not told in the book. They stand in the correction files of the drafts. A limit of a result is still stated.
   Do not call something proved because a related statement is proved. Compare the printed statement with the Lean statement, condition by condition.
   Definitions are marked as definitions in the text. They need no proof. The steps of a printed proof belong to the label above them. The numbers of an example or an exercise are calculated with a relation that has a label. They need a theorem of their own only if they are claimed as a result.
3. **Lists of symbols fill themselves.** A list `<symbols></symbols>` shows what the equations, the graphs and the text above it contain, back to
   the list before. What stands directly above it comes first, and quantities that only the definitions use stand below a heading of their own.
   Each graph has its own list, and a section ends with one for what its lists leave out. Repetition is wanted. Write into a list only what
   `symbols.json` does not say.
   - **A line holds in its section**, from its list to the end. Words for a graph therefore stand in the list directly below the graph. In the
     next section a quantity has the meaning of `symbols.json` again. A name alone on a line ends its words within the section.
   - **A line of `<symbols page>` holds from there to the end of the page.** A page has one such list, at the top. It contains only
     what is true wherever the page uses the symbol, such as the radius of its tube. A line of a section goes before one of the page.
   - **A symbol with an index, a prime or an accent is not its base letter.** Either it has its own line, or the words of a line for the base letter say
     what it is: `sigma \| $\sigma_0$ is that at the start`, and `$\sigma_i$ belongs to the bar $i$` for all values of $i$. An index that means the same
     on every symbol has one line: `$\mathrm B$ \| as an index: the bulk \| none`. The words for a value at a place belong to the quantity:
     `flux \| $\flux(r_1)$ is that at the radius $r_1$`.
   - `check.js` reports a symbol without a definition in its section, a line that nothing uses, and a list with two lines for one symbol. It does not
     see whether the words are right. Before words leave a line ("here the largest on the path"), look for a statement that is false without them.
4. **The symbol, the meaning and the unit of a quantity stand once, in `symbols.json`, under a name.** The pages use the name, so that a change
   there reaches all of them. A quantity gets an entry as soon as a second page uses it. Its meaning is true on every page. What holds on one page
   only ("constant in time", "in Lean `b`") stands on that page. Variables of one proof stay on the page, and so do single values of a quantity,
   such as the stress of the second test. A name of one letter (`\sigma`, `n`, `T`) belongs to the quantity that has this letter everywhere in the
   literature, and the letter then stands for nothing else. Every other quantity has a short word as its name: `\speed`, `\grownarea`. A symbol
   stands for one quantity on a page. Translate the drafts: their `R` for a creep rate is `\rate`.
5. Numbers come from the result files (`drafts/<draft>/results/`) and the programs of the drafts, never from a README, a `record.md` or memory. A
   table in a page is a `<datatable>` that `data/tables.py` makes from a result file. A caption or note names the program or the result file. Nothing
   in the book depends on a README. Statements about the literature need a
   source with page or equation number where you have it. If you have no source, leave the statement out.
6. Language: formal, impersonal and dry, as in an engineering journal, but explanatory. Short sentences. Headings are noun phrases. No slogans, no
   metaphors, no rhetorical questions in headings. Established terms (bulk, conservative, heat, minimum creep rate). British spelling. No em dashes.
7. Graphs: each axis has a name, a symbol and a unit. Each line and point has an entry in the legend that says what it is, with symbols. The caption says
   whether it is a schematic, a calculation or a measurement, and with which values. Controls where a change teaches something.
8. **No typed number of a chapter, a section or an equation.** Write its name. Numbers follow from `book.json` and from the order of the
   equations, so that a new chapter changes no page. `check.js` reports typed numbers. Parts are not mentioned by number either.
9. A fact stands in one place: a quantity in `symbols.json`, titles and the one-line descriptions in `book.json`, numbers of a graph
   in a file that a program writes, a proof in one Lean file, a work of the literature in `data/references.json`. Explanations may be repeated on each page where a reader needs them.
10. Nothing confidential, no personal data, no name of a language model.

## Form of a page

A page is `pages/<slug>.html`, only the contents below the title. The order of the pages is in `book.json`. Look at
`pages/dislocation-creep.html` and `graphs/foundations.js` as the pattern.

| Form | Meaning |
|---|---|
| `$…$` | formula in the text, LaTeX (KaTeX). Write `\lt`, `\gt` or `&lt;` for < and > |
| `[[slug]]`, `[[^slug]]`, `[[#slug]]`, `[[=slug]]` | reference to a page: section 4.1, Section 4.1, 4.1, its title. It becomes a link, except in a link, a heading or the label `proved` |
| `[[:name]]`, `[[slug:name]]` | reference to an equation of this or of another page: (3). In words: equation `[[slug:name]]` of `[[slug]]` |
| `[[@evans-2014]]`, `[[@evans-2014()]]`, `[[@evans-2014(p. 3)]]` | citation of a work by its key in `data/references.json`: Evans 2014, Evans (2014), Evans (2014, p. 3). It becomes a link to the entry in the list of the page |
| `[[@evans-2014 evans-2025]]` | two works of the same authors: Evans 2014, 2025. The brackets work as above. Cite works of different authors one by one |
| `<work>Chapter 4</work>` | number of a chapter, a section or an equation of another work, next to its author and year, also inside the brackets of a citation |
| `<references></references>` | list of the works that the page and its graphs cite. A line `evans-2014 \| Only the abstract was read.` adds a note. A line can also name a work that the text does not cite |
| `<bibliography></bibliography>` | list of all works with the pages that cite them, only on the page of sources |
| `<eq id="name">…</eq>` | displayed formula. With `id` it has a number, which is its place on the page. Break long ones with `\begin{aligned}…\end{aligned}` so that they fit a phone |
| `<symbols></symbols>` | the place of a list of symbols, below an equation, a graph or a proof. Its content follows from what stands above. Lines in it add what `symbols.json` does not say, and hold to the end of the section: `load \| Constant in time`, with another unit `rate \| Divided by a reference rate \| none`, and for a symbol without an entry there `$\tau$ \| meaning \| unit` (unit `none` without dimension) |
| `<symbols page></symbols>` | the same with lines that hold to the end of the page. It stands at the top, where nothing is above it, and then prints nothing itself |
| `\name`, `[[$name]]` | a quantity of `symbols.json` in a formula and in a graph: `\minrate\propto\sigma^n`, `[[$minrate]]`. If the name is one letter, a formula has the letter alone. A letter that is a label in an index is typed: `\sigma_{xy}` |
| `<status kind="proved"></status>` | status (`proved`, `computed`, `data`, `assumed`, `open`), with the standard text or your own |
| `<status kind="proved" by="first second">` | names **all** theorems that prove what stands below or beside it. It is a link to the first. Each must be a theorem, not a definition, and shown on the page with `<lean>`. In a table, where a row links to its statement, `by` is left out |
| `<lean name="Growth.one_step"></lean>` | a statement or definition as Lean reads it, with links to its definitions, its case with numbers and its file. The full name. Run `python3 tools/book.py --write` in `series/` after a new name or a change of a Lean file |
| `<figure data-figure="name"></figure>` | graph from `graphs/<chapter>.js` |
| `<div class="box"><h3>…</h3>…</div>` | example, exercise, remark |
| `<div class="scroll"><table>…</table></div>` | table. `<table class="stack">` for tables with text on a phone |
| `<!-- known: d i j -->` | letters that need no definition on this page: the differential, and indices that the words explain. In an index they are labels, also if the letter alone is a quantity of the page |
| `<a href="slug.html">` | link to another page, with your own words. `slug.html#eq-name` leads to an equation |
| `<file path="drafts/creep-data/README.md"></file>` | link to a file of the repository, with its name or your own words. The path starts at the root of the repository |
| `<datatable file="flux" name="largest"></datatable>` | table of numbers from `data/flux.json`, which a program writes as `{"tables": {"largest": {"head": […], "rows": [[…]]}}}`. A column that holds numbers is set to the right. With `"text": true` it is a table of words. Do not copy numbers into a page |
| `<sections></sections>`, `<parts></parts>` | list of the sections of the chapter, list of all parts and chapters, from `book.json` |

References and citations work in the captions and labels of graphs as well, as plain text. An equation there is one of the page that
shows the graph, and a work is listed on that page.

A work in `data/references.json` has a `key` (first author and year, with a letter if two works need it), `authors` with initials,
`year` and `title`. It has a `journal` with `volume` and `pages`, or a `publisher`, or the `number` of a report, and a `doi` or a `url` where one
exists. Take the data from the record of the DOI. Do not type the names with the year or the DOI of a work into a page or a graph: `check.js`
reports it. The build reports an unknown key, a work that no page cites and a page that cites works without a list.

Signs of operators: `\dd` (upright d), `\pd` (partial).

## Graphs

Write them in `graphs/<your chapter>.js`, inside `{ … }`. Load data with `Book.data("name")` from `data/name.json`, which a small program or
command extracts from the files of the drafts (say in the caption where the data come from; keep only what is drawn). API: read `lib/book.js`.

`Book.figure(name, {alt, height, controls, choices, draw(v, g), legend(v), values(v), caption(v)})`. In `draw`: `const a = g.axes({x: {from, to, log, ticks, label}, y: {…}})`, then
`a.curve(f, {colour, dash, width, from, to})`, `a.line(points, …)`, `a.area(points, …)`, `a.point(x, y, {colour, open, size, title})`, `a.error(x, y, e)`, `a.across(y)`, `a.up(x)`,
`a.label(x, y, text, {dx, dy, at, bold})`; for diagrams `g.raw(svg)`, `g.arrow(x1, y1, x2, y2, {colour})`, `g.dot`, `g.text(x, y, text)`, `g.width`, `g.height`.
Labels use `[[$name]]` for a quantity, and `*italic*`, `_{sub}`, `^{super}` and `@` for ε with a dot. Colours: blue, red, ink, soft, gold, violet, bg, wash. Ticks: `Book.ticks(1, 2, 5)`, `Book.decades(-3, 3)`.
A model that a page calculates itself uses `Book.solve(f, start, times)`, the values of the solution of y′ = f(t, y) at the given times (`lib/solve.js`).
Use it only for models of a few equations: a new position of a slider has to be drawn within about 50 ms. Larger calculations are stored in `data/` by a
program. `graphs/<chapter>.test.js` compares the model with stored results or closed forms, and a drawn bound with the curve at all `settings` of the
controls; `lib/testing.js` loads the graphs for it. `check.js` reports a page above 1.5 MB, or above 300 kB of scripts and data. The caption says what the page calculates and with which equations.
Width is about 820 px on a screen and 358 px on a phone: place labels so that they do not collide in either. Axis labels at most 44 characters.

## Commands

`README.md` lists them. `SITE=<folder> node build.js slug …` builds into another folder, for work on single pages. Look at pictures at 1280 and 390
pixels with all details open, and correct what collides, overflows or reads badly. Check a Lean file with `lake env lean <file>` from `series/`.
