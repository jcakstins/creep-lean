# The series: how it is organised

Every paper is a project of its own in `papers/`, and all of them have the same structure.

```
papers/part-N-name/
    part-N-name.pdf      the paper
    paper.toml           title, subject, status, and what the paper is about
    README.md            what the paper is about and where to look (generated from paper.toml)
    lean/                definitions, theorems and proofs: the Lean library PartN
    numerics/            the Python package partN, its tests, and the computer algebra
    paper/               the text, the numerical study and its results
    statements.md        every numbered statement as Lean reads it (generated)
    links.toml           what stands behind each result, equation and claim; links.md shows it
    claims.toml          in some papers: the sentences that repeat its results, with their conditions
    reviews.toml         who compared each result with its Lean statement, and how
    faults.toml          every fault that a reader found, with the old words and the new
    readings.toml        who read the whole paper and how many known faults they found (generated)
    printed.md           the paper as plain text, with a claim or number in its place (generated)
journal/part-N/          a short version of a paper for a journal, made from the paper
docs/                    how a result is checked, where that comes from, and what was wrong
kit/vN/                  what the papers have in common: numbering, wording, page layout
template/                what a new paper starts from
tools/                   the checks, and tests of the checks
```

## Rules

1. A paper may build on earlier papers, never on later ones. It imports their Lean library and
   their Python package.
2. Papers have no version numbers. A paper is corrected or completed in place, and git keeps
   what it said before.
3. A kit does not change once a finished paper uses it. A new look or a new helper goes into
   the next kit.
4. All papers are checked with the same version of Lean and Mathlib.
5. A paper stands alone. It cites the others in its list of references, like any other source, and
   never speaks of a series or its parts. [`docs/style.md`](docs/style.md) says how a paper is
   written.

`python3 tools/papers.py check` enforces the first on every push. How a result is checked is in
[`docs/verification.md`](docs/verification.md). It holds for every change, and for people and
agents alike. `python3 tools/gate.py` runs the quick part of it.

## Start a paper

This writes the folder from the template, adds its Lean library to `lakefile.toml` and its row
to the index:

```bash
python3 tools/papers.py new 7 weld-relaxation "Relaxation of a weld" --builds-on 1 2
```

## Rerun everything

With [mise](https://mise.jdx.dev) installed, from this folder:

```bash
mise install
```

```bash
mise run setup
```

```bash
mise run reproduce
```

`setup` installs Lean, downloads the prebuilt Mathlib library (about 8 GB on disk) and installs
the locked Python packages, among them tabard, the library that typesets the papers. Parts VII, VIII
and IX also need the finite element program CalculiX 2.21 as the command `ccx`; on Ubuntu 24.04 it is
the package `calculix-ccx`. `reproduce` stops at the first failure:

| Task | What it does |
|---|---|
| `proofs` | `lake build`: Lean checks every proof |
| `statements` | Lists the statements and fails unless Lean reports every one as proved with its three standard axioms only, an example applies it, and `statements.md` shows it as it is |
| `kernels` | Two programs other than Lean's own kernel check every proof again |
| `rules` | The quick gate: the first rule above, the links, the reviews, forbidden words in proofs, the lint and format of all Python. Then the tests of the checks |
| `verify` | For each paper: the computer algebra, the unit tests, the numerical checks, and the numerical study against its stored `results.json` |
| `papers` | Typesets every paper into `build/`. The build stops if a statement the paper cites is missing or unproved, or if a check or a test fails |

For one paper, for example Part II:

```bash
lake build Part2
```

```bash
python3 tools/papers.py verify 2
```

```bash
python3 tools/papers.py typeset 2
```
