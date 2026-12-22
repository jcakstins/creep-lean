# Part IV: Creep damage in a carburised cylinder

The model is a pressurised tube whose creep strength varies with radius, in
steady creep. Nearly all of its mechanics is in the literature and is cited, not claimed.

- **Two observations** (proved in Lean; not found stated in the sources read). At a free
  surface with no axial creep the stress ratios are fixed by the flow rule, so no grading of
  the wall changes a multiaxial ductility factor there, and a layer that hardens towards the
  surface does not raise the triaxiality within itself.
- **A prediction, untested.** The hoop creep strain at which a carburised tube reaches a
  creep damage of one through its layer, as a range over the published multiaxial ductility
  factors. It rests on a uniaxial strain read from mean crack depths, which is not
  conservative.
- **16 numbered statements, all proved in Lean 4** (C1 to C8), from the equations of
  equilibrium, the flow rule with Norton's law, no axial creep and the two pressures.

## In this folder

| Path | What it is |
|---|---|
| [`part-4-cylinder-damage.pdf`](part-4-cylinder-damage.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part4`. `Cylinder` for the relations at one radius, `Tube` for the steady state from the full equations, `Rings` for rings, a layer and the damage of the surface (C1 to C8) |
| `numerics/` | The Python package `part4` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
