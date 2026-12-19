# creep-numerics

Numerical models of creep relaxation, elastic follow-up and creep damage. They put numbers on
the statements proved in `../lean`, and they test the cases the proofs do not reach.

This is research code for a paper. It is kept small and readable, and it is not a library for
assessments.

## Where things are

| Path | What it knows |
|---|---|
| `src/creep_numerics/materials.py` | How a material behaves at one point: `CreepLaw`, `Ductility`, `Material`. No geometry. |
| `src/creep_numerics/type_316h.py` | Published values for Type 316H steel, each with its source: the creep law, the ductility curve read from a published plot, and the published ductility fits for one cast. |
| `src/creep_numerics/dwell.py` | One dwell at one point, with the structure reduced to a follow-up factor and a primary stress. This is the model the Lean theorems are about. |
| `src/creep_numerics/master_curve.py` | The closed forms for Norton creep: the master curve of dwell damage, its worst-case relaxation ratio and the damage bound that needs no creep coefficient. |
| `src/creep_numerics/constraint.py` | The same closed forms when part of the mean stress is held in place while the equivalent stress relaxes, and the level of constraint from which the fastest creep is the worst case. |
| `src/creep_numerics/structures.py` | Geometry: a bar of segments in series, where the follow-up comes out of the dimensions. |
| `src/creep_numerics/_integrate.py` | The one place that chooses the solver and its tolerances. |
| `tests/` | Unit tests: the solver against closed forms, the creep law against its creep curve, the bar against the dwell model, the published fits against hand calculations. |
| `symbolic/constrained_dwell.py` | Computer algebra (SymPy): each manipulation behind the constrained-dwell results, checked exactly for symbolic exponents. |
| `checks/topic1_statements.py` | Evaluates every numbered Lean statement at sample parameters. It uses the standard library only and shares no code with the package, so it is an independent check. |

Materials, geometry and time integration are kept apart on purpose. A structure knows its
dimensions and which material each part is made of. A material knows how it creeps. Neither
knows which solver is used. A new geometry is a new class in `structures.py` and needs no
change anywhere else.

## Units

Stress in MPa, time in hours, strain as a fraction (0.01 is one per cent), temperature in °C,
length in mm.

## Run it

From the repository root, `mise run setup` installs everything. Then:

```bash
mise run test
```

```bash
mise run checks
```

```bash
mise run lint
```

Without mise, from this folder:

```bash
uv sync --locked
```

```bash
uv run pytest
```

## A dwell in a few lines

```python
from creep_numerics import simulate_dwell, type_316h

steel = type_316h.material(550.0)
dwell = simulate_dwell(steel, start_stress=300.0, hours=1500.0, follow_up=3.0, primary_stress=60.0)
print(dwell.end_stress, dwell.total_creep_strain, dwell.total_damage)
```

The studies that produce the numbers in a paper live with that paper, under `../papers`.
