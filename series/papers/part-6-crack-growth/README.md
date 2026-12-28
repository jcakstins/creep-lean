# Part VI: Creep crack growth under varying load

**Subject.** Type 316H stainless steel boiler components of the UK's advanced gas-cooled reactors are
carburised by the coolant. Creep cracks in them can grow under relaxing stresses, through material whose
ductility varies with depth, and in the vicinity of other cracks. This paper derives a general model of creep
crack growth up to fracture and applies it to a carburised layer.

The paper is [`part-6-crack-growth.pdf`](part-6-crack-growth.pdf). This page summarises it.

**Model.** A crack of depth $a$ grows at a rate determined by $C^\ast$ and by the creep ductility $\varepsilon_f$ at its
tip. $C^\ast$ is the creep power $p = \sigma\dot\varepsilon$ of the uncracked body at the location of the crack times a
driving length $R$, which contains the influence of the geometry:

```math
C^* = p(t)\,R(a), \qquad \dot a = \frac{D\,(C^*)^q}{\varepsilon_f(a)}
```

Fracture is assessed with the SINTAP/FITNET procedure.

**Dependencies in this repository.** [Part I](../part-1-elastic-follow-up) (relaxation dwell with Norton
creep, used in the proofs and the numerical work) and [Part II](../part-2-two-material-creep) (the published
test data). Creep damage before cracking is the subject of [Part III](../part-3-layer-damage), and stress
redistribution within a dwell that of [Part V](../part-5-cyclic-dwell).

## Key results

### 1. Growth load as the single variable of the load history

Let $g(a) = D R(a)^q/\varepsilon_f(a)$ contain the geometry and the material, and let $\Lambda$ denote the
growth load. Then

```math
\Lambda(t) = \int_0^t p^q\,d\tau, \qquad \int_{a_0}^{a(t)} \frac{dx}{g(x)} = \Lambda(t)
```

This holds for any history and any profile of ductility through the depth, with steps in either. The depth is
continuous in time.

**Evidence.** Proved in Lean, and checked by integration in time.

### 2. Ductility as a variable

The growth load that takes a crack from $a_0$ to $b$ is a weighted integral of the ductility over this range of depth:

```math
\Lambda(a_0 \to b) = \frac1D\int_{a_0}^{b} \frac{\varepsilon_f(x)}{R(x)^q}\,dx
```

- The growth load to a given depth is proportional to the ductility. Under a steady stress and a steady creep
  rate, so is the time.
- For growth to a given depth, one mean value represents the profile.
- A lower bound on the ductility gives an upper bound on the depth, irrespective of the variables on which the ductility
  depends: depth, stress, creep rate or time.

The theory therefore holds for any ductility, and an assumed value is conservative if it is a lower bound.

**Evidence.** Proved in Lean.

### 3. Bound for a relaxation dwell independent of the creep law

A dwell of duration $T$ starts at the stress $\sigma_0$ and relaxes with the constant follow-up factor $Z$. $E$ is the
elastic modulus. Then, for $0 < q \le 1$ and any creep rate that is not negative, as long as the stress does not become
compressive,

```math
\Lambda \le \left(\frac{Z\sigma_0^2}{2E}\right)^{q} T^{\,1-q}
```

For dwells of 10 to 100 000 h from 300 MPa, with a follow-up factor of 1 or 3 and a published creep law of
Type 316H steel, the bound is too high by a factor of two to three. The transient at the crack tip after an
elastic start adds a term, which is also bounded and is of similar magnitude for a shallow crack. For Norton
creep with a given exponent, the growth load of a given dwell is greatest at one relaxation ratio, so that the
cast with the highest creep rate is not always the most severe case.

**Evidence.** Proved in Lean, and checked against simulated dwells. The comparison with the published creep
law is computed.

### 4. Reduced growth rate without arrest in more ductile material

A crack arrests only if the growth rate decreases to zero. A step in ductility at the interface between layer
and bulk does not have this effect.

**Evidence.** Proved in Lean. In 18 of 23 published tests the deepest crack had penetrated the layer.

### 5. Driving length of closely spaced cracks

For equal cracks at the spacing $s$ in uniform material, with the creep exponent $n$ from 1 to 12,

```math
R \approx \min\left(3.95\,n^{0.46}\,a,\ \ \frac{n}{n+1}\,s\right)
```

At the creep exponent of this steel, 9.82, the $C^\ast$ of cracks closer than about eight times their depth is
governed by their spacing. Between its two limits the formula is too high, by at most 27 % for $n = 1$ and
9.82. Growth measured on a specimen with many cracks can therefore underestimate the growth of a single crack
in a component. At the spacings of the tests, a single crack 0.2 mm deep would grow 2.5 to 4.6 times as fast.

**Evidence.** Computed with finite elements in plane strain. The first term is a fit to them. The second follows from an
energy argument.

### 6. Comparison with 23 published tests on carburised Type 316H steel

In the 0.14 mm layers the depth of the deepest cracks increases linearly with the growth load, from 0.10 mm
for $q = 0.85$. For cracks with a far smaller initial depth, and with the growth constants and the ductility
of the literature, a brittle layer and closely spaced cracks together explain this, and neither does alone. A
single crack behind a brittle layer would agree equally well if the ductility of the bulk were 130 %, whereas
21 % is measured.

With the ductility treated as the unknown, each crack that has penetrated the layer implies a value for the
bulk. The median is 30 or 54 %, for the two spacings that the published crack count allows. No crack gives
less than 17 %, and there is no trend with creep rate. With a measured value of 21 % the predicted depths are
0.9 to 3.8 times the measured ones.

**Evidence.** Compared with tests. The implied values depend on the growth coefficient $D$ of the literature
and on cracks that start with the test. The mean crack depth is not predicted.

### 7. Limiting wall thickness for collapse before fracture

In uniform material the end of growth has less influence on the life than its start. If the growth function
$g$ does not decrease with depth, the fraction of the life beyond a given depth, expressed as growth load, is
at most the corresponding fraction of the length. In a wall that is restrained against rotation and is no
thicker than

```math
T^* = \frac1\pi\left(\frac{f(1)\,K_\mathrm{mat}}{m\,\sigma_y}\right)^{2}
```

the ligament collapses before the crack fractures, for cracks up to 0.8 of the wall thickness, and the
toughness has no influence on the life. For long cracks the limit load is still taken as that of a wall that
is restrained against rotation. Here $f(1)$ is the assessment curve at collapse, $\sigma_y$ the proof stress
and $m$ a number determined by the geometry. For a tube of Type 316H steel at 550 °C with an inner radius of
ten times the wall thickness, and half of the lowest toughness found for crept Type 316H steel:

| Crack | Limit $T^\ast$ | Limit $T^\ast$ with the proof stress increased by half |
|---|---|---|
| Ten times as long as deep | 28 mm | 14 mm |
| Axial, along the whole tube | 5.6 mm | 2.8 mm |

**Evidence.** Proved in Lean, with the length that describes the rotational restraint of the wall at a long
crack in a tube. The geometry factors of long cracks and the thicknesses are computed. The toughness was
measured at room temperature. Its reduction up to 550 °C was not found.

### 8. Fracture assessment with bulk properties for a layer of higher strength

Let a layer of depth $t_L$ carry $M$ times the stress of the bulk. Once a crack has penetrated it, the layer raises the
stress intensity factor by no more than a greater depth $a_e$ would:

```math
K \le Y\sigma\sqrt{\pi a_e}, \qquad a_e = \frac{(a+\delta)^2}{a}, \qquad \delta = V\,(M-1)\,t_L
```

Here $Y$ is the geometry factor at the actual depth $a$, and $V$ the factor for plasticity. For a crack much
deeper than the layer, $a_e$ exceeds $a$ by about $2\delta$. The layer no longer contributes to the limit
load. An assessment with bulk properties and the depth $a_e$ in $K$ is then conservative. A crack inside the
layer is taken to be as deep as the layer. The toughness of the layer is not required if the bulk can arrest a
crack of this depth.

**Evidence.** Proved in Lean for every weight function that does not decrease from the mouth of the crack to
its tip, and compared with finite elements. Deep cracks can violate this condition, and at smaller depths
where the wall can rotate. In a tube, one tabulated case exceeds the bound on the contribution of the
additional stress by 2 % at 0.8 of the wall thickness. For an axial crack along the whole tube an estimate
exceeds it by 3 % at half the wall thickness.

## Limitations

- The growth constants are for a wide range of metallic materials in plane stress. The finite element analyses
  are for plane strain.
- The cracks are a few grains deep at most, which is small for the use of $C^\ast$.
- Every crack is assigned a depth of 0.02 mm at time zero. The time to initiation is not modelled.
- Fatigue crack growth is omitted. The tests were performed in air and not in carbon dioxide.
- R5, R6 and RCC-MR were not available. Some of these results may already be known there.

## In this folder

The paper has **49 numbered statements, all proved in Lean 4** (G0 to G10, W1 to W8a, L1 to L6, F1 to F14a).
Each depends only on Lean's three standard axioms. Every theorem with a condition on a function or for all
times is applied in `Example.lean` to a case that is written out, so that its conditions can be met.

| Path | What it is |
|---|---|
| [`part-6-crack-growth.pdf`](part-6-crack-growth.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part6` |
| `numerics/` | The Python package `part6` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation, claim and formula of the code: Lean, computer algebra, tests, study. `links.md` is generated |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
