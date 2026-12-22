# Part I: Elastic follow-up and creep damage in a dwell

The model is one dwell at one material point: the stress relaxes at a rate set by the elastic
follow-up factor Z, and creep damage accumulates by ductility exhaustion.

- **Claimed** (proved in Lean; not found in the sources read). For Norton creep and a
  power-law ductility, the damage of a dwell is a reference damage times one curve of the
  relaxation ratio. The curve has one peak, which bounds the damage of a dwell whatever the
  creep coefficient.
- **Claimed, as a condition.** Which creep law of a scatter band is conservative depends on
  the ductility model: neither the fastest nor the slowest if ductility is assigned to strain
  rate, the fastest if it depends on stress only, the slowest if the damage rate depends on
  stress only. Two cases are proved in Lean and two follow by hand from Lean statements.
- **Two smaller statements** (proved in Lean). When a mean stress that does not relax
  removes the bound, and when a larger follow-up factor is the conservative choice.
- **Known, cited and not re-derived.** The relaxation equation with a follow-up factor and
  a primary load, ductility exhaustion in three regimes of strain rate, and that neglecting
  relaxation is safe.
- **In appendices.** Proofs of the paper's own results in ordinary mathematics, the
  parametric study and the comparison with published tests.
- **66 numbered statements, all proved in Lean 4.** Each depends only on Lean's three
  standard axioms.

## In this folder

| Path | What it is |
|---|---|
| [`part-1-elastic-follow-up.pdf`](part-1-elastic-follow-up.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part1`. `Defs` is the model and the file to audit. The statements, by topic: `Relaxation` (A to C), `PrimaryLoad` (D), `Damage` (E), `CreepScatter` (F), `StrainHardening` (G), `Constraint` (H). `Comparison` is the comparison principle that most proofs rest on |
| `numerics/` | The Python package `part1` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `numerics/checks/` | 167 numerical checks, one or more for each Lean statement. They share no code with the package |
| `modelling-review.md` | How each modelling choice was checked against public descriptions of R5 |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).

The paper was typeset before these files were moved here. Its text names the repository, the
commit and the file locations of that time, which `paper.toml` records.
