# Part IV: Creep damage in a carburised cylinder

**Question.** What changes when the layer is on a pressurised tube, where the stress is multiaxial?

**Model.** A long tube with closed ends under internal pressure, in steady creep. Its creep strength
varies with radius, so it can carry a hard layer on the outer surface. Nearly all of the mechanics is in
the literature and is cited, not claimed.

## Key results

### 1. A layer does not change the multiaxial ductility factor at the surface

At a free surface with no axial creep the stress ratios are fixed, however the creep strength varies
through the wall:

```math
\frac{\sigma_m}{\overline\sigma} = \frac{1}{\sqrt3}, \qquad
\frac{\sigma_1}{\overline\sigma} = \frac{2}{\sqrt3}
```

Here $\overline\sigma$ is the von Mises stress, $\sigma_m$ the mean stress and $\sigma_1$ the largest
principal stress. A multiaxial ductility factor depends only on these ratios, so its value at the
surface is the same with and without a layer. None of the eight published factors used here is lower
inside the wall where the triaxiality is positive. A layer that hardens towards the surface does not
raise the triaxiality within itself above that of a wall of one strength.

**Evidence.** Proved in Lean from equilibrium, the flow rule with Norton's law, no axial creep and the
two pressures.

### 2. The layer changes the damage rate at its surface only through the creep rate and the uniaxial ductility

Let the layer cut the uniaxial ductility at the surface by the factor $f$. Let $W$ measure the creep
strength of the wall, and $W_0$ be the same without the layer. The time to a given surface damage is then

```math
\frac{t_\mathrm{layer}}{t_\mathrm{plain}} = \frac1f\left(\frac{W}{W_0}\right)^{n}
```

**Evidence.** Proved in Lean.

### 3. A prediction that a test could refute

A carburised tube under internal pressure is predicted to reach a creep damage of one through its layer
at a hoop creep strain of about **0.54 to 1.0 %**. This is for a tube that is in its steady state from
the start. There the hoop creep strain at the outer surface, of radius $b$, fixes
the equivalent creep strain at every depth $x$, whatever the wall is made of. Let $d(x)$ be the strain at
which the damage at that depth reaches one in a uniaxial test, and $F$ the multiaxial ductility factor.
Then

```math
\varepsilon_\theta(b) = \frac{\sqrt3}{2}\left(\frac{b-x}{b}\right)^{2} F\,d(x)
```

The range covers eight published factors, from 0.47 to 0.84 at the surface. The constants advised for
carburised material give the lower end.

**Evidence.** The relation is proved in Lean for a tube that is in its steady state from the start and in
which the creep damage at the depth $x$, the creep strain over $F\,d(x)$, has reached one. That a
published factor holds in the layer is an assumption. The range is computed and has not been tested. The value of $d$ was read from the mean crack depths of one set of tests. That is not
conservative, because the deepest cracks are deeper than the mean.

## Limits

- Constant pressure and steady creep. No cycle is treated.
- No creep test on a pressurised carburised tube was found.
- A factor fitted to uncarburised steel is taken to hold in the layer.
- Creep strength is taken as proportional to hardness, on illustrative tube sizes.
- R5 was not available. Any of this may already be known.

## In this folder

This part has **20 numbered statements, all proved in Lean 4** (C1 to C8). Each depends only on Lean's three
standard axioms. Each with conditions on functions or at every radius is applied to a tube that is
written out in `Example.lean`.

| Path | What it is |
|---|---|
| [`part-4-cylinder-damage.pdf`](part-4-cylinder-damage.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part4`. `Cylinder` for the relations at one radius, `Tube` for the steady state from the full equations, `Rings` for rings, a layer and the damage of the surface (C1 to C8), `Example` for tubes that meet the conditions |
| `numerics/` | The Python package `part4` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation and formula: Lean, computer algebra, tests, study. `links.md` is generated |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
