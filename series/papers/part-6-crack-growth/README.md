# Part VI: Creep crack growth under varying load

One crack grows at a rate set by `C*` and by the creep ductility at its depth. The load may
change with time, the material with depth, and neighbouring cracks may shield it.

- **The load history and the depth separate** (proved in Lean). The depth follows one number, the
  growth load, whatever the history, the ductility profile and the crack geometry.
- **A bound for a relaxation dwell without a creep law** (proved in Lean).
  It needs the start stress, the modulus, the follow-up factor and the dwell time.
- **When a crack slows and when it stops** (proved in Lean). A more ductile material at depth slows a
  crack. Only a growth rate that falls to zero stops it.
- **Close neighbours take over from depth** (computed by finite elements). Cracks closer than about
  eight depths have a `C*` set by their spacing.
- **Carburised Type 316H** (compared with 23 published tests). In the thicker layers the deepest
  cracks lie on a straight line against growth load that starts at 0.10 mm. A brittle layer and
  close neighbours together explain it, and neither does alone. The predicted depths are 0.9 to
  3.8 times the measured ones. No constant was fitted, but the bulk ductility was chosen between
  two published values after both had been tried.
- **The end of growth** (proved in Lean, with the methods of the SINTAP/FITNET procedure). The
  critical depth matters less to the life than the start of growth. In a wall thinner than a limit
  that is in proportion to the toughness, the ligament collapses before the crack fractures. With
  half of the lowest toughness found for crept Type 316H the limit is 28 mm for a crack ten times as
  long as deep and 5.6 mm for a crack along the whole tube. If the steel has hardened by half, the
  two are 14 and 2.8 mm. No measured toughness of Type 316H at 550 °C was found.
- **Fracture with a stronger layer** (proved in Lean, compared with finite elements). Once a crack
  has crossed the layer, the layer acts on `K` like a small extra depth and adds nothing to the
  limit load. An assessment with bulk properties and this depth is safe, and the toughness of the
  layer is not needed.
- **38 numbered statements, all proved in Lean 4** (G0 to G8, W1 to W8, L1 to L6, F1 to F14).

## In this folder

| Path | What it is |
|---|---|
| [`part-6-crack-growth.pdf`](part-6-crack-growth.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part6` |
| `numerics/` | The Python package `part6` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
