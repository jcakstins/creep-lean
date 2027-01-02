# Creep and fracture of steels: textbook

Linked pages that explain the research of `drafts/` for a graduate student: the question, the classical
theory, the result with its conditions, the proof step by step, graphs, data, and what is not known.

## Parts of the book

`book.json` holds the order of the book: parts, chapters and sections, each with a title and one line on
its content. Numbers, contents, lists of sections and references are computed from it. No page contains
the number of a chapter, a section or an equation.

`data/references.json` holds the works of the literature. A page cites a work by its key. The words of the
citation, the list of each page and the full list with the citing pages are computed from it.

| Folder or file | Content |
|---|---|
| `pages/` | the text of each page |
| `graphs/` | the graphs, one file for a chapter |
| `data/` | the values of the graphs and tables, and the programs that take them from the data, the programs and the result files of the drafts |
| `data/references.json` | authors, year, title and address of each cited work |
| `data/lean.json` | every theorem and definition that a page shows, as Lean reads it. `series/tools/book.py` writes it |
| `*.lean`, and the folder with the name of a file | proofs of relations that only the book uses. The main theorems stand in the folders of the drafts |
| `symbols.json` | the quantities of the book: name, symbol, meaning and unit of each |
| `lib/model.js` | the description of the book: order, numbers, references, labels, Lean statements |
| `lib/references.js` | citations and lists of works |
| `lib/symbols.js` | the quantities in formulas, lists and graphs |
| `lib/nomenclature.js` | the lists of symbols: which quantities each of them shows, and where a line holds |
| `lib/tables.js` | the tables of numbers from `data/` in the text of a page |
| `lib/formulas.js`, `lib/graphs.js` | the formulas of a text, and the words of a graph |
| `lib/claims.js` | prints the labels "proved" and the Lean names of all pages, for the programs in `series/tools` |
| `lib/page.js`, `lib/style.css`, `lib/book.js` | form of a page, style, graphs |
| `lib/solve.js` | solves the equations of a small model in the page |
| `lib/rules.js` | rules for the text that need no browser |
| `lib/guide.md` | rules and forms for authors |
| `reviews.toml` | the review of each statement with the label "proved", sealed to its words and its Lean statements |
| `corrections.md` | what was wrong in the text, and what the checks did not see |

## Commands

| | |
|---|---|
| `npm ci` | once |
| `npm test` | tests of the programs |
| `node build.js [slug ...]` | builds the pages in `site/` |
| `node check.js [slug ...]` | checks symbols, labels, references, links, graphs and layout at two widths |
| `uv sync` in `drafts/` | once, for the programs in `data/`. They import `drafts/common` and programs of the drafts |
| `uv run data/tables.py` | writes the tables of computed numbers, `data/tables.json`, from the result files of the drafts, `drafts/<draft>/results/*.json`. Run it after a change of a result |
| `python3 data/sources.py` | fills the tables of tests, proofs and programs of the page on sources from the drafts |
| in `series/`: `lake build --wfail`, `lake test` | checks the proofs, and that they use only the standard axioms of Lean |
| in `series/`: `python3 tools/book.py --write` | writes `data/lean.json`, and checks that every label "proved" has a theorem, and a case with numbers where its conditions could contradict each other |
| `node picture.js slug 1280 file.png open` | picture of a page |

## Addition of a chapter

1. Write the result first: statement, attempt to refute it with numbers, proof in Lean, in a folder of `drafts/`.
   Its README says in a few lines what the folder is about and how to run it, without a result. A program that computes numbers for the book
   writes them into `results/` with `common/results.py`.
2. Add the chapter and its sections to a part in `book.json`. Later chapters are renumbered by the next build.
3. Write `pages/<slug>.html` after `lib/guide.md`, and the graphs in `graphs/<chapter>.js`. Add new works to
   `data/references.json`.
4. Run `python3 tools/book.py --write` in `series/`, and here `python3 data/sources.py`, `node build.js` and `node check.js`.
5. Have the pages reviewed by a reader who did not write them, and correct them.

A new part is one more entry in `parts`. The pages of other chapters do not change.
