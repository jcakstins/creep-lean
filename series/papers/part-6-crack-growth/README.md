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

<!-- claim: growth-load -->
If the ductility and the driving length depend on depth only, the depth that a crack reaches by the growth law
from a given initial depth depends on the load history through a single scalar, the growth load. Steps of the
ductility with depth and jumps of the load are included. The growth load to a given depth is proportional to
the ductility, and one weighted mean of the ductility represents its profile down to that depth.
<!-- end of claim -->

**Evidence.** Proved in Lean, and checked by integration in time.

### 2. Ductility as a variable

The growth load that takes a crack from $a_0$ to $b$ is a weighted integral of the ductility over this range of depth:

```math
\Lambda(a_0 \to b) = \frac1D\int_{a_0}^{b} \frac{\varepsilon_f(x)}{R(x)^q}\,dx
```

<!-- claim: lower-bound -->
A lower bound on the ductility is conservative for the depth of a crack that grows by the growth law. If the
ductility is taken as a function of depth that is at no time above the actual ductility at the tip, the
calculated depth is at no time below the actual one, whatever the variables on which the actual ductility
depends. This holds for the same initial depth, driving length, constants $D$ and $q$, and creep power.
<!-- end of claim -->

**Evidence.** Proved in Lean.

### 3. Bound for a relaxation dwell independent of the creep law

A dwell of duration $T$ starts at the stress $\sigma_0$ and relaxes with the constant follow-up factor $Z$. $E$ is the
elastic modulus. The bound is

```math
\Lambda \le \left(\frac{Z\sigma_0^2}{2E}\right)^{q} T^{\,1-q}
```

<!-- claim: dwell-bound -->
In a dwell without a primary load, in which the stress relaxes with a constant follow-up factor and does not
become compressive, the growth load has an upper bound for $0 < q \le 1$ that is independent of the creep law.
After an elastic start the transient at the crack tip adds a second term. For $q < 1$ and a practically
constant crack depth this term is bounded as well, and it depends on the creep law through the creep exponent
only, if $C(t)$ is taken as the sum of its steady-state value and a term that decreases as $1 / t$.
<!-- end of claim -->

<!-- claim: dwell-accuracy -->
For dwells of 10 to 100 000 h from 300 MPa without a primary load, with a follow-up factor of 1 or 3,
$q = 0.85$ and a published creep law of Type 316H steel at 550 °C, the bound on the growth load is about two
to three times the computed growth load, without the transient at the crack tip. For a shallow crack and a
follow-up factor of 1 the term that bounds the transient is of similar magnitude.
<!-- end of claim -->

<!-- claim: worst-creep -->
For Norton creep with a given exponent $n > 1$, for $0 < q < 1$, and for dwells without a primary load and of
one initial stress, modulus, follow-up factor and duration, the growth load, without the transient at the
crack tip, is greatest at one relaxation ratio. Every other creep coefficient gives a smaller growth load, so
that the highest creep rate of a scatter band is not in every case the most severe one.
<!-- end of claim -->

**Evidence.** Proved in Lean, and checked against simulated dwells. The comparison with the published creep
law is computed.

### 4. Reduced growth rate without arrest in more ductile material

<!-- claim: arrest -->
If the ductility and the driving length depend on depth only, a step to a higher ductility at depth slows
creep crack growth by the growth law and does not arrest it. The crack passes any depth down to which the
growth function $g$, the growth rate per unit of growth load, stays above a positive value, once the growth
load is large enough.
<!-- end of claim -->

**Evidence.** Proved in Lean. In 18 of 23 published tests the deepest crack had penetrated the layer.

### 5. Driving length of closely spaced cracks

For equal cracks at the spacing $s$ in uniform material, with the creep exponent $n$ from 1 to 12,

```math
R \approx \min\left(3.95\,n^{0.46}\,a,\ \ \frac{n}{n+1}\,s\right)
```

Between its two limits the formula is too high, by at most 27 % for $n = 1$ and 9.82.

<!-- claim: spacing -->
For equal parallel cracks in uniform material and in plane strain, at the creep exponent of 9.82 of this
steel, the computed $C^\ast$ is governed by the crack spacing once this is less than about eight times the
depth. Growth measured on specimens with many cracks can therefore underestimate the growth of a single crack
in a component.
<!-- end of claim -->

<!-- claim: spacing-tests -->
At the spacings of the tests, 0.42 and 0.83 mm, and for $q = 0.85$, a single crack 0.2 mm deep would grow 2.5
to 4.6 times as fast as one in an array of equal cracks.
<!-- end of claim -->

<!-- claim: elastic-length -->
For a single shallow crack in uniform material and in plane strain, at a creep exponent of 9.82, the computed
driving length is 11.3 times the depth, against 3.95 times the depth from the elastic $K$ with the remote
stress. The estimate of $C^\ast$ from this elastic $K$ and the remote stress is then too low.
<!-- end of claim -->

**Evidence.** Computed with finite elements in plane strain. The first term is a fit to them. The second follows from an
energy argument.

### 6. Comparison with 23 published tests on carburised Type 316H steel

<!-- claim: tests-line -->
In 23 published tests on carburised Type 316H steel, the depth of the deepest cracks of the 0.14 mm layers
increases linearly with the growth load, which is taken for $q = 0.85$ and steady creep, from 0.10 mm. A crack
that has a far smaller initial depth and a growth function that does not decrease with depth, such as a single
crack in uniform material, does not follow such a line. With the ductilities and the growth constants of the
literature, a brittle layer and closely spaced cracks together explain it, and neither does alone.
<!-- end of claim -->

<!-- claim: tests-ductility -->
With the growth constants of the literature, steady creep in each test and equal cracks that start with the
test, the lowest bulk ductility that the measured depths imply is 0.17 as a strain, and the implied values
show no trend with creep rate. With a measured ductility of 0.21 the predicted depths of the deepest cracks
are 0.91 to 3.8 times the measured ones.
<!-- end of claim -->

A single crack behind a brittle layer would agree equally well if the ductility of the bulk were 130 %, whereas
21 % is measured. The median of the implied values is 30 or 54 %, for the two spacings that the published
crack count allows.

**Evidence.** Compared with tests. The implied values depend on the growth coefficient $D$ of the literature.
The mean crack depth is not predicted.

### 7. Limiting wall thickness for collapse before fracture

<!-- claim: life-share -->
If the growth function does not decrease with depth, the fraction of the life beyond a given depth, with the
life expressed as growth load, is at most the corresponding fraction of the length. For a crack in uniform
material that is shallow relative to the wall, with the driving length taken as the lesser of its limits for a
single crack and for closely spaced equal cracks, and for $q$ from 0 to 1, it is also at least the
corresponding fraction of the logarithm of the depth.
<!-- end of claim -->

<!-- claim: wall -->
In a homogeneous wall that is restrained against rotation and carries a uniform load stress without residual
or thermal stress, a crack does not fracture before the ligament yields if the wall is no thicker than a limit
$T^\ast$ that is proportional to the toughness $J$. This holds at every load and for cracks up to the greatest
relative depth for which the limit is evaluated, here 0.8 of the wall thickness. Of the toughness only a lower
bound is then required, to establish $T^\ast$.
<!-- end of claim -->

The limit is

```math
T^* = \frac1\pi\left(\frac{f(1)\,K_\mathrm{mat}}{m\,\sigma_y}\right)^{2}
```

Here $f(1)$ is the assessment curve at collapse, $K_\mathrm{mat}$ the toughness, $\sigma_y$ the proof stress
and $m$ a number determined by the geometry.

<!-- claim: wall-size -->
For a tube of Type 316H steel at 550 °C with a Young's modulus of 144 GPa, a proof stress of 189 MPa, a
homogeneous wall without residual or thermal stress, an inner radius of ten times the wall thickness, cracks
up to 0.8 of the wall thickness, the standard assessment curve and half of the lowest toughness found for
crept Type 316H steel, the limit $T^\ast$ is 28 mm for a crack ten times as long as deep and 5.6 mm for an
axial crack along the whole tube. If the proof stress has increased by half through hardening, the two limits
are 14 and 2.8 mm. The toughness was measured at room temperature, and the limit load of the axial crack is
taken as that of a wall that is restrained against rotation.
<!-- end of claim -->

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
deeper than the layer, $a_e$ exceeds $a$ by about $2\delta$.

<!-- claim: bulk-assessment -->
Once a crack has penetrated a layer of higher strength, the layer no longer contributes to the limit load, and
a fracture assessment with bulk properties is conservative if $K$ is evaluated with the depth
$a_e = (a + \delta)^2 / a$ and with the geometry factor of the actual depth $a$. For a sharp layer of the
depth $t_L$ that carries $M$ times the stress of the bulk, $\delta = V (M - 1) t_L$, where $V$ is the factor
for plasticity. The conditions are that the bulk stress is tensile and uniform over the depth of the crack,
that the additional stress of the layer does not increase with depth, that the weight function of the crack
does not decrease from the mouth to the tip, and that the proof stress is nowhere in the ligament below that
of the bulk.
<!-- end of claim -->

<!-- claim: layer-toughness -->
If an unstable crack arrests at the first depth at which $K$ times the dynamic factor is below the arrest
toughness, and the bulk meets this condition at the interface, a crack that becomes unstable in the layer
arrests at the interface or before. The toughness of the layer is then not required, and a crack in the layer
is taken to be as deep as the layer.
<!-- end of claim -->

<!-- claim: layer-properties -->
For a crack much shallower than the layer, and for creep of layer and bulk by power laws with the same
exponent $n$ and at the same creep rate, the bulk stress in the creep law of the bulk gives a $C^\ast$ that is
too low by the factor $k^{1 / n}$, and the bulk stress in the creep law of the layer gives one that is too low
by the factor $k^{1 + 1 / n}$. Here $k$ is the creep rate of the bulk over that of the layer at equal stress.
For $k = 22$ and $n = 9.82$ the two factors are 1.37 and 30.
<!-- end of claim -->

**Evidence.** Proved in Lean under these conditions, and compared with finite elements. Deep cracks can violate
the condition on the weight function, and so can shallower cracks where the wall can rotate. In a tube, one
tabulated case exceeds the bound on the contribution of the additional stress by 2 % at 0.8 of the wall
thickness. For an axial crack along the whole tube an estimate exceeds it by 3 % at half the wall thickness.

### 9. Life of a brittle layer

<!-- claim: layer-life -->
At a steady tensile stress and a steady creep rate, the fraction of its ductility that a layer of uniform
ductility has exhausted between the start of growth by the growth law and its penetration is independent of
the value of this ductility. For the stresses, creep rates and layers of the tests, $D = 3$ and $q = 0.85$,
and an initial depth of 0.02 mm, this fraction is 0.004 to 0.06. Under these conditions the life of the layer
is practically the time to initiation of the first crack.
<!-- end of claim -->

**Evidence.** The independence is proved in Lean. The values are computed for the conditions of the tests.

## Limitations

- The growth constants are for a wide range of metallic materials in plane stress. The finite element analyses
  are for plane strain.
- The cracks are a few grains deep at most, which is small for the use of $C^\ast$.
- The bound for a relaxation dwell is without a primary load. A primary stress continues to cause creep after
  the relaxation, and the growth load can then exceed the bound.
- The limiting wall thickness is for a homogeneous wall and the stress of the load alone.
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
| `claims.toml`, `claims.md` | The sentence that repeats each result, with every condition beside its Lean form. `claims.md` is generated |
| `reviews.toml` | The review of each result, sealed to its text and its Lean statement |
| `printed.md` | The paper as plain text (generated) |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
