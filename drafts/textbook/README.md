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
| `data/` | the values of the graphs, and the programs that extract them from the drafts |
| `data/references.json` | authors, year, title and address of each cited work |
| `*.lean` | proofs of relations that only the book uses. The main theorems stand in the folders of the drafts |
| `symbols.json` | symbols that several pages use |
| `lib/model.js` | the description of the book: order, numbers, references, labels, Lean statements |
| `lib/references.js` | citations and lists of works |
| `lib/page.js`, `lib/style.css`, `lib/book.js` | form of a page, style, graphs |
| `lib/rules.js` | rules for the text that need no browser |
| `lib/guide.md` | rules and forms for authors |

## Commands

| | |
|---|---|
| `npm install` | once |
| `npm test` | tests of the programs |
| `node build.js [slug ...]` | builds the pages in `site/` |
| `node check.js [slug ...]` | checks symbols, labels, references, links, graphs and layout at two widths |
| `python3 data/sources.py` | fills the tables of tests, proofs and programs of the page on sources from the drafts |
| `python3 axioms.py [file.lean ...]` | checks that the proofs use only the standard axioms of Lean |
| `node picture.js slug 1280 file.png open` | picture of a page |

## Addition of a chapter

1. Write the result first: statement, attempt to refute it with numbers, proof in Lean, in a folder of `drafts/`
   with a README.
2. Add the chapter and its sections to a part in `book.json`. Later chapters are renumbered by the next build.
3. Write `pages/<slug>.html` after `lib/guide.md`, and the graphs in `graphs/<chapter>.js`. Add new works to
   `data/references.json`.
4. Run `python3 data/sources.py`, `node build.js` and `node check.js`.
5. Have the pages reviewed by a reader who did not write them, and correct them.

A new part is one more entry in `parts`. The pages of other chapters do not change.
