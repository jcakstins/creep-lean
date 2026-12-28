# Part VIII: Creep damage in a layer carburised in service

**Subject.** Type 316H stainless steel boiler components of the UK's advanced gas-cooled reactors are carburised by the
coolant while they carry service loads. Laboratory specimens are carburised *before* loading. This paper determines the
effect of that sequence on creep damage, and which bounds remain valid while the elastic modulus, yield stress, creep
rate and ductility change during creep.

The paper is [`part-8-growing-layer.pdf`](part-8-growing-layer.pdf). This page summarises it.

**Model.** Stiffness that forms in a strained material is assumed to be initially free of stress. The elastic law
therefore relates *rates*:

```math
S(t)\,\dot\sigma + \dot c + \dot m = \dot\varepsilon
```

$S(t)$ is the compliance, the inverse of the modulus in a bar, which does not increase. $c$ is the creep and plastic
strain, which is continuous in time, and $m$ the thermal strain or swelling. The law commonly used in finite element
programs is the total form, $S(t)\,\sigma + c + m = \varepsilon$, in which the stress changes with the modulus even
at constant strain.

If the material hardens, its back stress $X$ also follows the plastic strain $p$ in rate form, with a hardening modulus
$H(t)$ that does not decrease:

```math
\dot X = H(t)\,\dot p
```

For constant $H$ this reduces to $X = H p$.

**Dependencies in this repository.** [Part I](../part-1-elastic-follow-up) (comparison lemma, used in the proofs),
[Part III](../part-3-layer-damage) (a layer that hardens under load with a constant modulus) and
[Part VII](../part-7-bounding-creep-data) (bounds for constant moduli).

## Key results

### 1. Energy bounds for evolving properties

Consider two solutions $\sigma$, $\hat\sigma$ for one body with the same history of the stiffness, in any finite element
model with positive integration weights. Let $\mathcal W = \tfrac12\int x:S(t):x\,dV$ be the energy of their difference
$x = \hat\sigma - \sigma$. Growth of the stiffness does not increase it. Three results follow for a stiffness that
does not decrease:

- Let two histories of one component have the same loads, thermal strains and swelling, and an inelastic strain rate
  that is at each time a monotone function of the stress alone, which excludes hardening. Once their properties are
  the same, $\mathcal W$ does not increase. The result concerns the energy of the whole body: the strains, the damage
  and the stresses at a given position may still diverge.
- The bounds of Part VII on displacement and creep damage remain valid while the elastic and hardening moduli increase
  and the yield stress, the creep rate and the ductility vary arbitrarily. The bound on displacement then
  contains the mean of the initial and the final elastic displacement.
- A single steady stress field bounds the damage for *arbitrary kinetics* of the property change, if the load, the
  thermal strains and the swelling are steady. The bound is exact for a bar under a dead load with a power law.

**Evidence.** Proved in Lean (W1 to W9, W18 to W23). Computed for walls and a boiler tube.

### 2. Creep strain of a layer formed under load

The layer has the modulus $E_L$, its properties change simultaneously over its depth, and the bulk has the
modulus $E_B$. The section remains straight under the steady stress $P$. If the layer forms after load
application, its stress starts at $P$ and lies between $P$ and the steady-state value $s$, and its creep
strain does not exceed that of the same section without a layer:

```math
c_L \le \varepsilon - \varepsilon_0 \le t\,f_B(P)
```

The homogeneous assessment, which divides the creep strain of the uncarburised section by the minimum
ductility of the layer, is therefore conservative. The conditions are moduli that do not decrease, a bulk
whose creep rate $f_B$ depends on its stress alone and does not decrease with it, and a layer whose creep rate
does not exceed that of the bulk at equal stress. If the last condition is uncertain, the assessment with the
upper bound of the creep rate for both regions is conservative. The limit $s$ also requires that the creep
rate of the layer is at no time lower than that of the fully formed layer, whose creep rate does not decrease
with stress. For a layer that grows inwards with an arbitrary profile the creep strain at the surface also
does not exceed that of the uncarburised section, if at every stress the creep rate is lowest at the surface
and highest in the core, if the laws of these two do not decrease with stress and that of the core does not
change, and if the modulus is uniform and constant.

**Evidence.** Proved in Lean (W10 to W13, W16, W24, W26).

### 3. Excess creep strain of a pre-carburised layer

A pre-carburised layer is compared with a layer as in result 2 that forms under the same load, on the same
bulk with a constant modulus and with the same area fraction. The inelastic rate of the latter is at least
that of the fully formed layer, and its modulus does not exceed that of the fully formed layer. The inelastic
rate of the fully formed layer does not decrease with stress, and up to the stress $s$ it does not exceed the
creep rate of the adjacent bulk. The creep rate of the bulk depends on its stress alone, which excludes
primary creep. Then the stress of the pre-carburised layer is at no time lower, and its excess inelastic
strain is bounded by a fixed value that is independent of the duration of service and of the kinetics of the
other layer. For elastic loading this value is

```math
s\left(\frac1{E_B} - \frac1{E_L}\right)
```

The initial creep rate of a thin pre-carburised layer is $(E_L/E_B)^n$ times that of a layer formed
immediately after load application, which is 15 for Type 316H steel at 550 °C.

In a specimen loaded above the yield stress of the bulk, the bulk adjacent to a pre-carburised layer also
flows again while the layer relaxes. If the yield stress of the bulk increases with its plastic strain, this
adds at most the plastic strain that remains to be accumulated after load application. This contribution can
be the larger one.

**Evidence.** Proved in Lean (W14, W15, W25). The factor is computer algebra. The bars are computed in `paper/study.py`.

### 4. Computed creep damage: lower by a factor of 3.5 to 11

Creep damage of a layer of 0.25 mm after 250 000 hours at 550 °C:

| Component | Pre-carburised | Formed under load in 20 000 h | Formed under load, total form |
|---|---|---|---|
| Flat wall of 3 mm, straight, 100 MPa | 0.0013 | 0.00013 | 0.0013 |
| Flat wall of 3 mm, straight, 120 MPa | 0.0095 | 0.0016 | 0.0095 |
| Flank of a branched boiler tube, internal pressure 12.9 MPa | 0.0069 | 0.00085 | 0.0054 |

The formation time of the layer has a minor influence. The total form does not reproduce the difference.

**Evidence.** Computed in `paper/study.py` and `paper/tube.py`. CalculiX shows the discontinuity of the
stress, and none if the strain rate $-\dot S\,\sigma$ is added to the creep rate.

### 5. Proposed experimental test

After unloading, a layer formed under load is left in compression, whereas a pre-carburised layer is not. In a
section that remains straight and whose bulk has not crept, the residual stress is

```math
\sigma_{\text{res}} = -\frac{(1-\varphi)(E_L-E_B)}{\varphi E_L+(1-\varphi)E_B}\,P
```

with $\varphi$ the area fraction of the layer. No published test of this was identified.

## Limitations

- It is assumed that new stiffness forms free of stress. This has not been tested for a carburised layer.
- The back stress of a hardening material follows $\dot X = H(t)\,\dot p$. A program that evaluates $X = H(t)\,p$ is
  outside the scope of the theorems if $H$ changes, and the bounds can be violated by it.
- Results 2 and 3 are proved for steady tension in a section that remains straight. The creep rate of the bulk
  depends on its stress alone. For the tube these results are computed. They are for a layer whose properties
  change simultaneously over its depth. For a layer that grows inwards only the bound at the surface is
  proved, and only for a uniform and constant modulus. A layer that grows inwards with an increasing modulus
  is computed and not proved.
- Swelling of the layer is omitted from the numerical results. It would reduce the tension in the layer.
- The data for the layer are few: its creep rate is based on a single test.
- The bound for the tube is not sharp. For every creep rate within wide bands the damage of the layer formed
  under load is at most 0.26, and the largest damage found is 0.016.
- The elastic and hardening moduli do not decrease. Cracking, oxidation and damage that reduces the stiffness are not
  covered.

## In this folder

| Path | What it is |
|---|---|
| [`part-8-growing-layer.pdf`](part-8-growing-layer.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part8` |
| `numerics/` | The Python package `part8` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the study `study.py` with its `results.json`, the analyses of the tube `tube.py` with `tube.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation and formula in the code (written, and the page generated from it) |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
