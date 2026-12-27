# Part III: Creep damage through a carburised layer

**Question.** What does a graded or gradually hardening layer do to creep damage in a test bar?

**Model.** A carburised test bar of Type 316H is cut into slices that share one strain, under a
constant mean stress $P$. The layer is stronger in creep than the bulk and takes the area fraction
$\varphi$ of the section. Layer and bulk have one Young's modulus $E$ and creep by Norton's law with one
exponent.

## Key results

### 1. A layer that hardens under load ends with less creep strain than the section

The bar is loaded while all of it is alike, so the layer starts at the stress $P$ like the rest. It then
hardens under load until its creep strength is $\rho$ times that of the bulk. On the way its strength stays
between that of the bulk and this final value. Let $\sigma_L$ be its stress and $c_L$ its creep strain. At
every instant

```math
0 \;\le\; \varepsilon(t) - \varepsilon(0) - c_L(t) \;=\; \frac{\sigma_L(t) - P}{E}
\;\le\; \frac{P\,(\rho - 1)(1 - \varphi)}{E\,\left[1 + \varphi(\rho - 1)\right]}
```

So the layer lags the section in creep strain and never leads it, by at most the elastic strain of the
stress that it gains. At 240 MPa the bound is 0.11 to 0.20 % strain for the published layers of one cast.

A specimen that was carburised before loading is different. Its layer can start at a stress
$\sigma_S(0)$ above its steady-state stress. It then ends with more creep strain than the section. Compare
it with the same finished layer formed under the same load in an equal section. At equal section strain the
layer that was hard before loading has crept more, by at most

```math
\frac{\sigma_S(0) - P}{E}
```

In 18 of the 24 cases that Part II computes from the published tensile data of these tests the layer
starts above its steady-state stress. There the bound is 0.12 to 0.33 % strain, and 0.14 to 0.27 % at
240 MPa. In the other six the sign of the difference is not fixed during the dwell. Once both layers are
steady the layer that was hard before loading has crept more than the layer formed under load there too,
by 0.12 to 0.20 % strain. Laboratory specimens are carburised before loading. Plant layers form under
load.

**Evidence.** The bounds are proved in Lean for a layer that is uniform through its depth, on any course of
hardening within the limits above. The sizes are computed from published tensile data.

### 2. In the steady state a uniform layer gives the right creep rate, but too low a stress and damage rate at the surface

A carburised layer is hardest at the surface. Replace it in the same section by a uniform layer whose
creep strength $\overline\kappa$ is the mean of the strengths of the slices, weighted by area, so that both
give the same steady creep rate. In the steady state, relative to that layer (subscript $U$), slice $i$ with
the creep strength $\kappa_i$ has

```math
\frac{\sigma_i^*}{\sigma_U^*} = \frac{\kappa_i}{\overline\kappa}, \qquad
\frac{\dot D_i}{\dot D_U} = \left(\frac{\kappa_i}{\overline\kappa}\right)^{m_1}
```

where the ductility is $C \dot\varepsilon^{n_1} \sigma^{-m_1}$. If creep strength is proportional to
hardness, the steady surface stress in the published layers is 1.2 to 1.5 times that in the uniform layer.
With a stress-dependent ductility fitted to a different cast, the steady damage rate at the surface is 2.5
to 5.0 times that in the uniform layer.

**Evidence.** The ratios are proved in Lean. The sizes are computed and rest on three assumptions:
creep strength proportional to hardness, for which there is no direct evidence, the shape of the hardness
profile between its published peak and depth (three shapes were tried), and the ductility of the other
cast.

### 3. What the published cracking tests show

The depth of cracking follows the creep strain and hardly the creep rate. This is known, and is used
here. The radial and hoop stresses that a layer sets up in a round test bar are zero in the steady state.
Before it the hoop compression at the surface reaches 2 to 54 MPa in the cases computed at 240 MPa. It is
small where the bar flows by more than one per cent on loading, and can then turn to a tension of at most
21 MPa in these cases. By 1.5 % creep strain at most 4 MPa is left of either.

A ductility profile that an earlier draft read from the crack depths is withdrawn.

## Limits

- Constant load only.
- Laboratory layers, 0.03 to 0.14 mm deep. Plant layers are deeper and form over years.
- No cracks in the model. A cracked slice still carries its load.
- Result 1 says nothing about the ductility of a layer formed under load.
- R5 was not available. Either result may already be known.

## In this folder

This part has **16 numbered statements, all proved in Lean 4**. Each depends only on Lean's three
standard axioms.

| Path | What it is |
|---|---|
| [`part-3-layer-damage.pdf`](part-3-layer-damage.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part3`. `Damage` (D1 to D6), `Service` for a layer that hardens under load (S1 to S4), `RoundBar` for the radial and hoop stress in a test bar (T1 to T6), `Multiaxial` for the definitions of von Mises stress and Spindler's factor, `Example` for written-out structures to which the statements are applied |
| `numerics/` | The Python package `part3` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation and formula, apart from Lean |
| `reviews.toml` | The review of each result, sealed to its text and its Lean statement |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
