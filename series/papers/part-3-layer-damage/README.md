# Part III: Creep damage through a carburised layer

**Subject.** Type 316H stainless steel components of the UK's advanced gas-cooled reactors are carburised by the coolant.
Assessments take the properties of the layer from specimens carburised *before* loading and, in the simplest treatment,
assume a uniform layer. This paper quantifies the effect of both simplifications on creep strain and creep damage in a
uniaxial specimen.

The paper is [`part-3-layer-damage.pdf`](part-3-layer-damage.pdf). This page summarises it.

**Model.** A carburised uniaxial specimen of Type 316H steel is divided into slices with a common total strain, under a
constant mean stress $P$. The layer has a higher creep strength than the bulk and occupies the area fraction $\varphi$ of
the section. Layer and bulk have one Young's modulus $E$ and creep by Norton's law with one exponent.

**Dependencies in this repository.** [Part I](../part-1-elastic-follow-up) (comparison lemma, used in the proofs) and
[Part II](../part-2-two-material-creep) (bars in parallel, steady state, and the initial stresses of the published
specimens).

## Key results

### 1. Creep strain of a layer formed under load

The section is homogeneous when it is loaded, so that the layer starts at the stress $P$. It then hardens under load until
its creep strength is $\rho$ times that of the bulk. During this process its strength is uniform through its depth and stays
between that of the bulk and the final value. With the stress $\sigma_L$ and the creep strain $c_L$ of the layer, at every
instant

```math
0 \;\le\; \varepsilon(t) - \varepsilon(0) - c_L(t) \;=\; \frac{\sigma_L(t) - P}{E}
\;\le\; \frac{P\,(\rho - 1)(1 - \varphi)}{E\,\left[1 + \varphi(\rho - 1)\right]}
```

The creep strain of the layer therefore does not exceed that of the section, and lags it by at most the elastic strain of
the stress that the layer gains. At 240 MPa the bound is 0.11 to 0.20 % strain for the published layers of one cast, with
1.75 to 2.27 times the creep strength of the bulk.

The layer of a specimen carburised before loading can start at a stress $\sigma_S(0)$ above its steady-state stress. Its
creep strain is then higher than that of its section. It is compared with the same fully formed layer, formed under the same
load in an equal section. At equal section strain the creep strain of the pre-carburised layer is higher, by at most

```math
\frac{\sigma_S(0) - P}{E}
```

In 18 of the 24 cases computed in Part II from the published tensile data of these tests, the layer starts above its
steady-state stress. In these cases the bound is 0.12 to 0.33 % strain at 200 to 296 MPa, and 0.14 to 0.27 % at 240 MPa. In
the other six the sign of the difference is not fixed during the dwell. Once both layers have reached the steady state, the
creep strain of the pre-carburised layer at equal section strain is higher in these cases also, by 0.12 to 0.20 % strain. At
equal time the order can be reversed, because the section in which the layer forms creeps faster until the layer is complete.
Laboratory specimens are carburised before loading, whereas layers in plant form under load.

*Modulus of the layer.* The proposition has one modulus. Carburised steel has a modulus 1.31 times that of the bulk. For a
layer whose modulus increases as it forms, with the new stiffness free of stress,
[Part VIII](../part-8-growing-layer) proves that its creep strain does not exceed that of the section and that the bound
above remains an upper limit. In the final steady state the lag is lower than the bound by a factor of at most 1.31: the
computed final lag at 240 MPa is 0.082 to 0.17 % strain. In these solutions it is smaller before that, and it is zero
when the layer starts to form. For the pre-carburised layer the difference in the six other cases is 0.090 to 0.21 % with the higher modulus.

**Evidence.** The bounds are proved in Lean for a layer that is uniform through its depth, for any history of hardening within
the limits above. The magnitudes are computed from published tensile data.

### 2. Uniform-layer approximation of a graded layer in the steady state

The hardness of a carburised layer is highest at the surface. The graded layer is replaced in the same section by a uniform
layer whose creep strength $\overline\kappa$ is the mean of the strengths of the slices, weighted by area, so that both give
the same steady-state creep rate. In the steady state, relative to that layer (subscript $U$), slice $i$ with the creep
strength $\kappa_i$ has

```math
\frac{\sigma_i^*}{\sigma_U^*} = \frac{\kappa_i}{\overline\kappa}, \qquad
\frac{\dot D_i}{\dot D_U} = \left(\frac{\kappa_i}{\overline\kappa}\right)^{m_1}
```

where the ductility is $C \dot\varepsilon^{n_1} \sigma^{-m_1}$. If creep strength is proportional to hardness, the
steady-state surface stress in the published layers is 1.2 to 1.5 times that of the uniform layer. With a stress-dependent
ductility fitted to a different cast, the steady-state damage rate at the surface is 2.5 to 5.1 times that of the uniform
layer.

**Evidence.** The ratios are proved in Lean. The magnitudes are computed and rest on four assumptions: a creep strength
proportional to hardness, for which there is no direct evidence, the shape of the hardness profile between its published peak
and depth (three shapes were considered), the ductility of the other cast, and one ductility law at every depth. If the
ductility constant is lower at the surface, the factor on the damage rate is higher in proportion.

### 3. Radial and hoop stresses in a round specimen

The radial and hoop stresses that a layer induces in a solid round specimen are zero in the steady state. Before the steady
state the hoop compression at the surface reaches 0.9 to 50 MPa in the cases computed at 240 MPa, for a creep strength
proportional to hardness, three assumed profile shapes and a modulus that rises to 1.31 times that of the bulk at the surface.
It is small where the plastic strain on loading exceeds one per cent, and can then change to a tension of at most 25 MPa in
these cases. By 1.5 % creep strain at most 1.3 MPa of either remains.

**Evidence.** The steady state is proved in Lean. The transient is computed in `paper/study.py`.

### 4. Interpretation of published crack depths

In the published tests the depth of cracking follows the creep strain and depends only weakly on the creep rate. This is
consistent with the literature, and no novelty is claimed for it. A ductility profile that was derived from the crack depths in
an earlier draft is withdrawn.

## Limitations

- Constant load only.
- Laboratory layers, 0.03 to 0.14 mm deep. Layers in plant are deeper and form over years.
- No cracks in the model. A cracked slice continues to carry its load.
- Result 1 does not address the ductility of a layer formed under load.
- The R5 procedure was not available. Either of the first two results may already be known.

## In this folder

The paper has **16 numbered statements, all proved in Lean 4**. Each depends only on Lean's three standard axioms.

| Path | What it is |
|---|---|
| [`part-3-layer-damage.pdf`](part-3-layer-damage.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part3`. `Damage` (D1 to D6), `Service` for a layer that hardens under load (S1 to S4), `RoundBar` for the radial and hoop stress in a test bar (T1 to T6), `Multiaxial` for the definitions of von Mises stress and Spindler's factor, `Example` for written-out structures to which the statements are applied |
| `numerics/` | The Python package `part3` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation and formula, apart from Lean |
| `reviews.toml` | The review of each result, sealed to its text and its Lean statement |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
