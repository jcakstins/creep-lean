# Part V: A carburised layer under cyclic loading with dwells

The section is a set of slices that share one strain, each elastic and perfectly
plastic with its own yield stress and creep law, cycled with a tensile dwell.

- **Follow-up acts on the section** (proved in Lean; not found in the sources read). The creep
  strain of a slice in a dwell is the follow-up strain of the whole section plus its own
  elastic stress drop, so a slice exceeds the mean creep strain by at most its own elastic
  strain, whatever the follow-up factor. Each slice relaxes with a follow-up factor of its own.
- **A criterion for one strain-controlled dwell** (proved in Lean). A slice that creeps `k`
  times more slowly has more creep strain than the bulk for every dwell length if it starts at
  least `k^(1/n)` times higher, and less if it starts no higher. It is the exact form of a
  conclusion that an internal report of 2014 states in words.
- **The cycle** (proved in Lean for strain control and perfect plasticity). A slice whose yield
  stress exceeds half the elastic stress range is not returned to yield. Its dwells start lower
  from cycle to cycle, down to the range less its yield stress. The rule for one material is
  known; applying it slice by slice to a hard layer was not found.
- **Untested.** No cyclic test data were available. The numbers for Type 316H come from the
  model and from the proof stresses of one published cast.
- **36 numbered statements, all proved in Lean 4** (F0 to F9, H1 to H4c, K0 to K6). The follow-up
  is derived from a structure in series, and the cycle from the laws of perfect plasticity.

## In this folder

| Path | What it is |
|---|---|
| [`part-5-cyclic-dwell.pdf`](part-5-cyclic-dwell.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part5`. `CyclicDwell`: a dwell with follow-up, a hard slice against the bulk, the rules of the cycle. `OneDwell`: where the follow-up comes from, and the comparison in one dwell completed. `PlasticCycle`: the cycle from the laws of plasticity, its steady state for creep, and where the layer is ahead or behind |
| `numerics/` | The Python package `part5` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
