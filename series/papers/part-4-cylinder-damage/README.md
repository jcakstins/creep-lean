# Part IV: Creep damage in a carburised cylinder

**Subject.** Pressurised tubes and headers of Type 316H stainless steel in the UK's advanced gas-cooled
reactors are carburised by the coolant. In a pressurised wall the stress is multiaxial. This short technical
note determines the effect of the carburised layer on the multiaxial ductility factor and on the damage rate
at the surface, and predicts the hoop creep strain at which a creep damage of one extends through the layer.

The paper is [`part-4-cylinder-damage.pdf`](part-4-cylinder-damage.pdf). This page summarises it.

**Model.** A long tube with closed ends under internal pressure, in steady creep. The creep strength varies
with radius and can therefore represent a layer of higher strength on the outer surface. The mechanics of the
wall are largely established in the literature, and no novelty is claimed for them.

**Dependencies in this repository.** [Part I](../part-1-elastic-follow-up) (definition of the von Mises
stress), [Part II](../part-2-two-material-creep) (equivalent uniform layer, and the hardness and depth of the
published layers) and [Part III](../part-3-layer-damage) (Spindler's factor, and the uniaxial creep strain at
which the mean crack depth reaches the carburised depth).

## Key results

### 1. Multiaxial ductility factor at the surface

At the free outer surface with no axial creep the stress ratios are fixed for any variation of the creep strength
through the wall:

```math
\frac{\sigma_m}{\overline\sigma} = \frac{1}{\sqrt3}, \qquad
\frac{\sigma_1}{\overline\sigma} = \frac{2}{\sqrt3}
```

Here $\overline\sigma$ is the von Mises stress, $\sigma_m$ the mean stress and $\sigma_1$ the largest
principal stress. A multiaxial ductility factor depends only on these ratios, so that its value at the
surface is the same with and without a layer. In the steady state, and for a creep exponent $n > 1/2$, none
of the eight published factors considered is lower than at the surface at any radius where the triaxiality is
positive. In the steady state a layer whose strength increases towards the surface does not raise
the triaxiality within itself above that of a wall of uniform strength.

**Evidence.** Proved in Lean from equilibrium, the flow rule with Norton's law, no axial creep and the
two pressures.

### 2. Damage rate at the surface

In the steady state the layer changes the damage rate at its surface only through the creep rate of the wall
and the uniaxial ductility. Let the layer reduce the uniaxial ductility at the surface by the factor $f$. Let
$W$ measure the creep strength of the wall, and let $W_0$ be its value without the layer. The ratio of the
times to a given damage of the surface is then

```math
\frac{t_\mathrm{layer}}{t_\mathrm{plain}} = \frac1f\left(\frac{W}{W_0}\right)^{n}
```

**Evidence.** Proved in Lean.

### 3. Predicted hoop creep strain for a tube test

If a published factor holds in the layer, a carburised tube of the sizes considered, with closed ends under
internal pressure and in its steady state from the start, is predicted to reach a creep damage of one through
its layer at a hoop creep strain of about **0.54 to 1.0 %**. With the bounding ductility of 0.75 % advised for the
layer in 2018 the range is 0.30 to 0.54 %. In such a tube the hoop creep strain at the outer surface, of radius $b$,
determines the equivalent creep strain at every depth $x$, for any variation of the creep strength through
the wall. Let $d(x)$ be the strain at which the damage at that depth reaches one in a uniaxial test, and $F$
the multiaxial ductility factor. The creep damage at the depth $x$ reaches one when the hoop creep strain of the
outer surface is

```math
\varepsilon_\theta(b) = \frac{\sqrt3}{2}\left(\frac{b-x}{b}\right)^{2} F\,d(x)
```

The range covers eight published factors, from 0.47 to 0.84 at the surface. The constants advised for
carburised material give the lower end. A test on a pressurised carburised tube can refute the prediction.

**Evidence.** The relation is proved in Lean for a tube that is in its steady state from the start and in
which the creep damage at the depth $x$, the creep strain over $F\,d(x)$, has reached one. That a
published factor holds in the layer is an assumption. The range is computed and has not been tested. The
value of $d$ was read from the mean crack depths of one set of tests. This is not conservative, because the
deepest cracks are deeper than the mean.

## Limitations

- Constant pressure and steady creep are assumed. Cyclic loading is not considered.
- No creep test on a pressurised carburised tube was identified.
- A factor fitted to uncarburised steel is assumed to hold in the layer.
- Creep strength is assumed proportional to hardness, on illustrative tube sizes.
- R5 was not available. Any of these results may already be known.

## In this folder

This part has **20 numbered statements, all proved in Lean 4** (C1 to C8). Each depends only on Lean's three
standard axioms. Each statement with conditions on functions or at every radius is applied to a tube that
is written out in `Example.lean`.

| Path | What it is |
|---|---|
| [`part-4-cylinder-damage.pdf`](part-4-cylinder-damage.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part4`. `Cylinder` for the relations at one radius, `Tube` for the steady state from the full equations, `Rings` for rings, a layer and the damage of the surface (C1 to C8), `Example` for tubes that meet the conditions |
| `numerics/` | The Python package `part4` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation and formula: Lean, computer algebra, tests, study. `links.md` is generated |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
