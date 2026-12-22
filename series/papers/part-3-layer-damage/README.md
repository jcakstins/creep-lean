# Part III: Creep damage through a carburised layer

The model is a carburised test bar as slices that share one strain.

- **Claimed** (not found in the sources read). A layer that hardens under a held load ends
  with less creep strain than the section, by at most the elastic strain of the stress it
  gains; a specimen carburised before loading can end with more. Proved in Lean for a uniform
  layer that hardens on any course.
- **Claimed, on an assumption.** If creep strength follows hardness, a uniform layer with
  the mean strength understates the stress and the damage rate at the surface. That a
  uniform layer is a simplification is known; the paper gives its size.
- **Known, cited and not re-derived.** Cracking that follows creep strain and hardly rate,
  and that radial and hoop stresses matter little in a round test bar.
- **Withdrawn.** A ductility profile that an earlier draft read from published crack depths.
- **15 numbered statements, all proved in Lean 4.**

## In this folder

| Path | What it is |
|---|---|
| [`part-3-layer-damage.pdf`](part-3-layer-damage.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part3`. `Damage` (D1 to D6), `Service` for a layer that hardens under load (S1 to S3), `RoundBar` for the radial and hoop stress in a test bar (T1 to T6), `Multiaxial` for the definitions of von Mises stress and Spindler's factor |
| `numerics/` | The Python package `part3` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
