# Part II: Stress redistribution in two-material creep

The model is bars in parallel that share a load and one
strain, each with its own modulus and creep law, in the time before their steady state.

- **Claimed** (proved in Lean; not found in the sources read). At every instant the creep
  strain of each bar, the total strain and every stress stay within the spread of the elastic
  over-strains at the start, for any creep law that does not decrease with stress, any start
  and any number of bars. For the bar that sheds load, the single-point relaxation equation
  with primary load is an upper bound on stress and damage.
- **Compared.** The classical energy theorems bound the deflection of a whole body and are
  tighter in some cases; the paper says where. The bounds here are for each bar, in the
  maximum norm, by a comparison argument.
- **Known, cited and not re-derived.** The steady state, the reduction of two bars to one
  relaxation equation, the relaxation equation with primary load, and that a uniform layer
  is a simplification.
- **In appendices.** The published creep tests on pre-carburised Type 316H read through the
  model, with the caveats on that reading.
- **22 numbered statements, all proved in Lean 4**, each depending only on Lean's three
  standard axioms.

## In this folder

| Path | What it is |
|---|---|
| [`part-2-two-material-creep.pdf`](part-2-two-material-creep.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part2`. `TwoBar` (statements R1 to N5), `Bars` for any number of bars (M1 to M4), `Graded` for a graded layer against a uniform one (G1 to G4) |
| `numerics/` | The Python package `part2` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).

The paper was typeset before these files were moved here. Its text names the repository, the
commit and the file locations of that time, which `paper.toml` records.
