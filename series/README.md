# The series: how it is organised

Every paper is a project of its own in `papers/`, and all of them have the same structure.

```
papers/part-N-name/
    part-N-name.pdf      the paper
    README.md            the key results with their equations and limits, and what is where
    paper.toml           title, question, status
    lean/                definitions, theorems and proofs: the Lean library PartN
    numerics/            the Python package partN, its tests, and the computer algebra
    paper/               the text, the numerical study and its results
    statements.md        every numbered statement as Lean has it (generated)
kit/vN/                  what the papers have in common: numbering, wording, page layout
template/                what a new paper starts from
tools/                   papers.py and statements.py, the commands below
```

## Rules

1. A paper may build on earlier papers, never on later ones. It imports their Lean library and
   their Python package.
2. Papers have no version numbers. A paper is corrected or completed in place, and git keeps
   what it said before.
3. A kit does not change once a finished paper uses it. A new look or a new helper goes into
   the next kit.
4. All papers are checked with the same version of Lean and Mathlib.
5. A paper reads on its own. It cites earlier papers in its list of references, like any other
   source, and explains what it takes from them. Its findings are not in its introduction.

`python3 tools/papers.py check` enforces the first on every push.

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
the locked Python packages. For Parts I to VI it also builds tabard, the library that typesets
the papers, from source, which takes several minutes. Later parts take it from PyPI. Parts VII
and VIII also need the finite element program CalculiX 2.21 as the command `ccx`; on Ubuntu
24.04 it is the package `calculix-ccx`. `reproduce` stops at the first failure:

| Task | What it does |
|---|---|
| `proofs` | `lake build`: Lean checks every proof |
| `statements` | Lists the statements and fails unless Lean reports every one as proved with its three standard axioms only |
| `rules` | The first rule above, and the lint and format check of all Python |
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
