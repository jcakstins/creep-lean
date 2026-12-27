# Part VI: Creep crack growth under varying load

**Question.** How deep does a creep crack grow when load, material and neighbouring cracks vary?

**Model.** A crack of depth $a$ grows at a rate set by $C^\ast$ and by the creep ductility $\varepsilon_f$ at
its tip. $C^\ast$ is the creep power $p = \sigma\dot\varepsilon$ at the place of the crack times a driving
length $R$, which holds the geometry:

```math
C^* = p(t)\,R(a), \qquad \dot a = \frac{D\,(C^*)^q}{\varepsilon_f(a)}
```

Fracture is judged with the SINTAP/FITNET procedure.

## Key results

### 1. The load history enters the depth through one number

Put $g(a) = D R(a)^q/\varepsilon_f(a)$ for the geometry and the material, and call $\Lambda$ the growth
load. Then

```math
\Lambda(t) = \int_0^t p^q\,d\tau, \qquad \int_{a_0}^{a(t)} \frac{dx}{g(x)} = \Lambda(t)
```

This holds for any history and any profile of ductility through the depth, with steps in either. The
depth is continuous in time.

**Evidence.** Proved in Lean, and checked by integration in time.

### 2. The ductility is a variable

The growth load that takes a crack from $a_0$ to $b$ is a weighted sum of the ductility over the depths
it passes:

```math
\Lambda(a_0 \to b) = \frac1D\int_{a_0}^{b} \frac{\varepsilon_f(x)}{R(x)^q}\,dx
```

- The growth load to a given depth is in proportion to the ductility. Under a steady stress and a steady creep rate, so
  is the time.
- For growth to a given depth, one mean value stands for the profile.
- A lower bound on the ductility gives an upper bound on the depth, whatever the ductility depends on:
  depth, stress, creep rate or time.

So the theory holds for any ductility, and an assumed value is safe if it is a lower bound.

**Evidence.** Proved in Lean.

### 3. A bound for a relaxation dwell that needs no creep law

A dwell of length $T$ starts at the stress $\sigma_0$ and relaxes with the constant follow-up factor $Z$.
$E$ is the elastic modulus. Then, for $0 < q \le 1$ and any creep rate that is not negative, as long as
the stress does not become compressive,

```math
\Lambda \le \left(\frac{Z\sigma_0^2}{2E}\right)^{q} T^{\,1-q}
```

For dwells of 10 to 100 000 h from 300 MPa, with a follow-up factor of 1 or 3 and a published creep law
of Type 316H the bound is two to three times too high. The transient at the crack tip after an elastic
start adds a term, which also has a bound and is of like size for a shallow crack. For Norton creep with
a given exponent, the growth load of a given dwell is greatest at one relaxation ratio, so the
fastest-creeping cast is not always the worst.

**Evidence.** Proved in Lean, and checked against simulated dwells. The comparison with the published
creep law is computed.

### 4. More ductile material at depth slows a crack and does not stop it

Only a growth rate that falls to zero stops a crack. A step in ductility at the edge of a layer does not.

**Evidence.** Proved in Lean. In 18 of 23 published tests the deepest crack had passed the layer.

### 5. Close neighbours take over from depth

For equal cracks at the spacing $s$ in uniform material, with the creep exponent $n$ from 1 to 12,

```math
R \approx \min\left(3.95\,n^{0.46}\,a,\ \ \frac{n}{n+1}\,s\right)
```

At the creep exponent of this steel, 9.82, cracks closer than about eight depths have a $C^\ast$ set by
their spacing. Between its two limits the formula is too high, by at most 27 % for $n = 1$ and 9.82. Growth
measured on a test piece with many cracks can therefore understate the growth of one crack in a component. At
the spacings of the tests, a crack 0.2 mm deep and alone would grow 2.5 to 4.6 times as fast.

**Evidence.** Computed with finite elements in plane strain. The first term is a fit to them. The second
follows from an energy argument.

### 6. Carburised Type 316H, against 23 published tests

In the 0.14 mm layers the depth of the deepest cracks rises in a straight line with the growth load, from
0.10 mm for $q = 0.85$. For cracks that start far shallower, and with the growth constants and the ductility of the
literature, a brittle layer and close neighbours together explain this, and neither does alone. One crack behind a
brittle layer would fit as well if the ductility of the bulk were 130 %, where 21 % is measured.

With the ductility left as the unknown, each crack past the layer implies a value for the bulk. The
median is 30 or 54 %, for the two spacings that the published crack count allows. No crack gives less
than 17 %, and there is no trend with creep rate. With a measured value of 21 % the predicted depths are
0.9 to 3.8 times the measured ones.

**Evidence.** Compared with tests. The implied values rest on the growth coefficient $D$ of the
literature and on cracks that start with the test. The mean crack is not predicted.

### 7. In uniform material the end of growth matters less than its start

If the growth function $g$ does not fall with depth, the share of the life beyond a given depth, counted
in growth load, is at most its share of the length. In a wall that cannot rotate and is no thicker than

```math
T^* = \frac1\pi\left(\frac{f(1)\,K_\mathrm{mat}}{m\,\sigma_y}\right)^{2}
```

the ligament collapses before the crack fractures, for cracks up to 0.8 of the wall, and the toughness has
no part in the life. For long cracks the limit load is still taken as that of a wall that cannot rotate. Here
$f(1)$ is the assessment curve at collapse, $\sigma_y$ the proof stress and $m$ a number set by the
geometry. For a tube of Type 316H at 550 °C with an inner radius of ten times the wall, and half of the
lowest toughness found for crept Type 316H:

| Crack | Limit $T^\ast$ | If the steel has hardened by half |
|---|---|---|
| Ten times as long as deep | 28 mm | 14 mm |
| Along the whole tube | 5.6 mm | 2.8 mm |

**Evidence.** Proved in Lean, with the length over which a tube holds its wall at a long crack. The
geometry factors of long cracks and the thicknesses are computed. The toughness was measured at room
temperature. How far it falls up to 550 °C was not found.

### 8. Fracture with a stronger layer can be assessed with bulk properties

Let a layer of depth $t_L$ carry $M$ times the stress of the bulk. Once a crack has crossed it, the layer
raises the stress intensity factor by no more than a greater depth $a_e$ would:

```math
K \le Y\sigma\sqrt{\pi a_e}, \qquad a_e = \frac{(a+\delta)^2}{a}, \qquad \delta = V\,(M-1)\,t_L
```

Here $Y$ is the geometry factor at the true depth $a$, and $V$ the factor for plasticity. For a crack much
deeper than the layer, $a_e$ is about $2\delta$ more than $a$. The layer no longer adds to the limit load. An
assessment with bulk properties and the depth $a_e$ in $K$ is then safe.
A crack inside the layer is taken to be as deep as the layer. The toughness of the layer is not needed if
the bulk can arrest a crack of this depth.

**Evidence.** Proved in Lean for every weight function that does not fall from the mouth of the crack to
its tip, and compared with finite elements. Deep cracks can break this condition, and sooner where the wall
can rotate. In a tube, one tabulated case exceeds the bound on the part of the extra stress by 2 % at 0.8 of
the wall. For a long crack along a tube an estimate exceeds it by 3 % at half the wall.

## Limits

- The growth constants are for a wide range of metals in plane stress. The finite elements are for plane
  strain.
- The cracks are a few grains deep at most, which is small for $C^\ast$.
- Every crack is given a depth of 0.02 mm at time zero. The time to form it is not modelled.
- Fatigue growth is left out. The tests were in air and not in carbon dioxide.
- R5, R6 and RCC-MR were not available. Some of these results may already be known there.

## In this folder

This part has **49 numbered statements, all proved in Lean 4** (G0 to G10, W1 to W8a, L1 to L6,
F1 to F14a). Each depends only on Lean's three standard axioms. Every theorem with a condition on a
function or for all times is applied in `Example.lean` to a case that is written out, so its conditions
can be met.

| Path | What it is |
|---|---|
| [`part-6-crack-growth.pdf`](part-6-crack-growth.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part6` |
| `numerics/` | The Python package `part6` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation, claim and formula of the code: Lean, computer algebra, tests, study. `links.md` is generated |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
