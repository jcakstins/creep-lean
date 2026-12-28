# Part VII: Creep damage bounds for a material scatter band

**Subject.** Creep rates of one steel scatter widely between tests. This scatter is commonly treated by two analyses, with the
slowest and the fastest creep data. This paper establishes the structures for which these two solutions bound the response
of every material within the scatter band, and derives bounds on displacement and creep damage for all other structures from
a single solution.

The paper is [`part-7-bounding-creep-data.pdf`](part-7-bounding-creep-data.pdf). This page summarises it.

**Model.** A structure is represented by points $i$, each with one stress $\sigma_i$ and one creep strain $c_i$.
The stresses follow from the load and from the creep strains through the elastic stiffness:

```math
\sigma_i = \sigma^{el}_i(t) + E_i\Big(\sum_j R_{ij}\,c_j - c_i\Big)
```

$R$ is the redistribution matrix, which gives the total strain that results from the creep strains. No creep law is assumed.
The creep rate at each point lies between two curves that do not decrease with stress, and within that band it may depend on
any variable: hardening, softening, time, the loading history, the cast.

Any finite element model in small strain has this form (I1), including a solid in three dimensions: each point
then has six entries, the volume change and five shears, each with one modulus.

For Norton creep with an exponent of at least 1 and loads and prescribed strains that are continuous in time, exactly one history
of stress and creep strain exists (R1 to R3). For discontinuous loads or prescribed strains, for creep rates that depend on the
history and for materials that yield, the existence of a history is assumed. The bounds apply to every history that satisfies the
equations.

**Dependencies in this repository.** None. The paper uses no result of the other parts.

## Verification of the results

Every result has a proof in Lean. Every equation is also derived step by step by computer algebra, in files that
can be read and rerun, and evaluated numerically. Where published tests exist, the result is compared with them.

| Result | Lean | Derivation in `numerics/symbolic/` | Computed | Tests |
|---|---|---|---|---|
| Existence and uniqueness of the history for continuous loads and prescribed strains, for Norton creep in any mesh | R | `history.py` | two integration methods | |
| Bounds from two solutions, structures with a single displacement | A, B | `one_displacement.py` | 120 materials without a creep law | tubes of two alloys |
| The same for a continuous body, without a mesh | G | `one_displacement.py` | none, a mesh is always used | |
| Thick-walled tube, from equilibrium to the formula for its bore stress | H | `tube.py` | long-term solutions against the formula | the formula against NASA's tables |
| Necessary and sufficient condition for two-solution bounds | C, D | none, a matrix argument | 300 random structures | |
| Section that is free to extend and bend; three fibres | E | `section.py` | creep exponents 1, 5 and 10 | none yet |
| Redistribution matrix of any finite element model | I | `one_displacement.py` | a solid of six tetrahedra | |
| Bound on a displacement from one solution, in any structure | J | `one_run.py` | a section, a plate with a hole and a branched steam pipe | none yet |
| The same for any finite element model: Hooke's law, any mesh, von Mises creep | K | `one_run.py`, Hooke's law only | the plate and the pipe, also computed with CalculiX | none yet |
| Bound on creep damage from one solution | J4, J8, K4a, K6, K7, M1 | `one_run.py` | the section, the pipe and a carburised wall | none yet |
| Derivation from equilibrium to the weak form of damage and its bound, for a body without a mesh | N | `weak_form.py` | none, a mesh is always used | |
| Bounds for yielding and hardening materials, from any residual stress | P | `yielding.py` | bars by hand, a wall under cyclic heating, a boiler tube also computed with CalculiX | none yet |
| Steady loads, and self-equilibrated stresses (thermal and weld stress) while the temperatures are steady | Q | `locked_in.py` | a plate with self-equilibrated stress, one dwell of a bar, a carburised wall with thermal stress | the spread of 15 relaxation tests against that of creep tests |
| Influence of a carburised layer: rule for its area fraction | O | `layer.py` | walls and a branched boiler tube | one creep test of a bar with a layer |
| Stress of a bar at fixed length, with delayed elastic strain | L | `held_bar.py` | hypothetical materials, and the known solution for Norton creep | 15 relaxation tests of a steel |
| Life, competing mechanisms and rejection by a test | F | none, no equation | | tubes of two alloys |

## Key results

### 1. Bounds on creep strain and damage from two solutions

The *slow solution* follows the lower curve of the band at every point and the *fast solution* the upper curve, both with
their sign. In compression the creep rate is negative, so that the fast solution takes the lowest creep rate there. If
$R_{ij} \ge 0$ for all $i \ne j$, up to a choice of positive direction at each point, then at every point and time

```math
c_i^{\mathrm{slow}}(t) \le c_i(t) \le c_i^{\mathrm{fast}}(t)
```

The load and the prescribed strains may vary and reverse. This covers structures with a single displacement: bars in parallel,
a shaft in torsion, a beam with a fixed neutral axis, and a long thick tube of incompressible material under pressure.
In these the displacement also lies between those of the two solutions. The result holds for the continuous wall of a tube or
depth of a beam, not only for a mesh, if the creep rates are bounded there.

**Damage.** The result concerns the creep strain. Damage is the integral of the magnitude of the creep rate, so it also
increases while the creep strain at a point decreases, and the highest creep rates throughout are then not necessarily the
most adverse case. They are the most adverse case if the load and the prescribed strains are steady, no stress is negative
initially and there is no creep at zero stress: then no stress becomes negative at any time, in any material in the band
(B5, B6). The minimum ductility must be used.

**Evidence.** Proved in Lean (A1, A2, B1, B2, B5, B6, G1, G2). For the tube the proof starts from its equations:
equilibrium, no change of volume, no axial strain and the von Mises flow rule (H1 to H5). The axial force of closed
ends satisfies the condition on the axial strain (H7). Computed for 120 materials without a creep law, in bars, a beam and a
tube, under steady and reversing load: all were within the bounds.

### 2. Necessary and sufficient condition for two-solution bounds

This result is for structures in which each point carries one stress. Positive directions can be chosen so that the two
solutions bound every material, under every load and for every band of curves that do not decrease with stress, **if and only
if** the structure is a set of independent structures with a single displacement each. The condition involves only the elastic
stiffness, so it can be evaluated for a finite element model before any creep analysis. For a solid, with several stress
components at each point, no such condition is available.

**Evidence.** Proved in Lean (C1, D3, D4, I1, I2). The underlying result on matrices, the form of a non-negative projection,
is classical (Flor 1969).

### 3. Increase of creep strain due to a lower creep rate elsewhere

Where creep at one point unloads another, a lower creep rate at the first gives a larger creep strain at the second, for some
time after loading. This holds for a steady load that stresses the first point in its positive direction, any creep law that
increases with stress, has a continuous slope and is zero at zero stress, and any amount of scatter. A beam section that is
free to extend and bend, with fibres at three or more depths, is always such a structure.

As an example, three equal fibres in tension, free to bend, creep in proportion to stress. The creep rate of one outer
fibre is $k$ times that of the others, $k < 1$. The stress in the opposite fibre tends to

```math
\frac{6}{5+k}
```

times the applied stress. For $k = 1/2$ the creep rate of this fibre is 9 % higher than for three fibres with the higher
creep rate. For a creep rate that is a power $n$ of the stress, the factor in the steady state is

```math
(1+x)^n, \qquad x = \frac{q-1}{1+2q}, \qquad q^n = \frac{2}{1+k}
```

which is above 1 for every $n > 0$ and every $0 \le k < 1$. For $n = 5$ the increase is 10 % for $k = 1/2$ and 16 % for
$k = 1/4$.

The magnitude of the effect depends on the point. In the section of six fibres of result 6, with exponent 5 and data within a
factor of 2, the most adverse material found has 1.03 times the strain of the fast solution at the most stressed face, and 1.5
times at the least stressed.

**Evidence.** Proved in Lean (D1, D2, E1) for the direction of the effect, and for the three fibres in linear
creep (E2) and in the steady state of any power law (E3). The values for six fibres are computed.

### 4. Bounds on life and rejection by a test

Each statement on life is for one mechanism: a creep strain at a point that reaches a limit, such as the
creep ductility. Where two solutions bound the creep strain:

- the life under that mechanism lies between the lives of the two solutions;
- one mechanism occurs before another in every material, if the slow solution has reached the first before the fast
  solution has reached the second;
- a strain measured outside the two solutions by more than the error of the measurement shows that one of the assumptions is
  wrong: the band, the geometry, the elastic moduli, the load, the initial state or the mechanism. No refitting inside the band
  can explain it.

**Evidence.** Proved in Lean (F1 to F3). These follow directly from result 1.

### 5. Comparison with published tests of tubes

NASA tested tubes of two alloys under internal pressure to failure and measured the increase of their diameter.
The band is derived from one set of tests, with no adjustment to the tubes with which it is compared: a power law fitted to
the creep rates, and the scatter that includes every test of that set.

| Band from | Tubes | Within the two solutions | Above the fast solution | Below the slow solution |
|---|---|---|---|---|
| 40 tests of Haynes 25 sheet | 38 of Haynes 25, temperature and stress within the range of the sheet tests | 37 | 1, by 3 % | 0 |
| the same | 28 of Haynes 25, outside the range of the sheet tests | 14 | 14, by up to 2.2 times | 0 |
| 18 thin tubes of N-155 | 11 thick tubes of N-155, all outside the range of the thin-tube tests | 9 | 2, by up to 10 % | 0 |

- **Within the range of the tests.** Uniaxial tests with their scatter, the equations of the tube and no
  other input gave a range that contains the bore strain of 37 of 38 tubes. The band of Haynes 25 is wide: its upper curve is 20
  times its lower curve. For N-155 the factor is 2.3.
- **Extrapolation.** The extrapolated band often failed, always on the same side. The 14 tubes all
  had a low bore stress, 26 to 43 MPa. Their creep rate was higher than that of any material in the band. The extrapolation of
  a single power law to low stress is non-conservative here. The tests do not reveal the cause.
- **Analysis of a short life.** One heat of Haynes 25 had 2.8 to 4.6 times the life of the
  other in the five pairs of tests at the same temperature and pressure. NASA attributed the difference to inclusions and
  grain size. The shorter life is the product of two effects: a creep rate 1.2 to 2.6 times higher, within the band
  wherever the band was measured except for one tube, and a strain at failure 1.5 to 2.3 times smaller. In 26 of its 53
  tubes that strain is below the lowest of all 40 sheet tests, 3.5 %. The sheet tests therefore predict the creep rate of this
  heat but not its creep ductility.

**Evidence.** Data: NASA [TM X-2346](https://ntrs.nasa.gov/citations/19710022667) and
[TN D-5195](https://ntrs.nasa.gov/citations/19690014353), in `numerics/src/part7/tube_tests.py`. The reduction of
the tests is H1, H4 and H6 in Lean; it reproduces the strains and stresses given in the reports. The comparison is
computed in `paper/study.py`.

### 6. Bounds from one solution for general structures

For most structures two solutions do not provide a bound. A bound of another kind follows from one solution. Let $P(u)$ be a
displacement, for example the mean over a loaded face, or the mean strain of a small region at a notch. The model is solved
once, with its own elastic moduli and prescribed strains and any creep law, under its load and a small additional load $k$ on
that displacement. This is the *trial solution*. At each integration point and time the **gap** between the trial solution
and the band is evaluated:

```math
\Phi = \max_{(x,\,y)\ \text{in the band}} (\hat\sigma - x) : (y - \hat r)
```

where $\hat\sigma$ and $\hat r$ are the stress and the creep rate of the trial solution, and $x$ and $y$ a pair of stress and
creep rate in the band. Then for **every** material in the band, with or without a creep law, under
loads that may vary and reverse,

```math
P(u) \le P(\hat u) - k f + \frac{1}{k} \int_0^T\!\int_V \Phi \,dV\,dt
  + \frac{1}{k} W(\hat\rho) - \int_V \sigma_P : \hat c(0) \,dV
```

Here $\sigma_P$ and $f$ are the elastic stress and the value of $P$ under its own unit load. The trial solution is not
a prediction and may start with a creep strain $\hat c(0)$. The last two terms are the contribution of this strain:
$W(\hat\rho)$ is the elastic energy of the residual stress that $\hat c(0)$ causes without load. They vanish if the trial
solution starts without creep strain. The same with $-P$ gives a lower bound.

- **Element type.** The bound holds for any mesh in one, two or three dimensions, with positive integration weights, Hooke's
  law and separate material data at each integration point (K1, K2, K5). The element enters only through its
  strain-displacement matrix.
- **Von Mises creep.** If the trial solution creeps without a change of volume, the gap over all tensors requires a search
  over two numbers only (K3). For bars, beams, shells and plane stress, in which some stresses are zero, the gap of three
  dimensions applies (K4).
- **Time steps.** If the band does not change in a step, the trial solution creeps at a constant rate and its stress
  changes linearly in time, the values of the gap at the ends of the step are sufficient, without loss of rigour (J3).
- **Sharpness.** The bound cannot be improved in general. For one linear creep law the best trial solution gives the exact
  displacement of any structure. For one bar under a steady stress and a band around a linear law the bound is exact for the
  whole band, if $k$ is chosen suitably (`one_run.py`).

**Damage.** The same argument bounds the creep damage by ductility exhaustion, as a mean over a region (J4, J8, K4a, K6,
K7, M1). A damage term is included in the gap, and the trial solution carries the load itself:

```math
\int_0^T\!\int_V g(\sigma, \dot c) \,dV\,dt \le \frac{1}{k}
  \Big( \int_0^T\!\int_V \Phi^g \,dV\,dt + W(\hat\rho) \Big),
\qquad
\Phi^g = \max_{(x,\,y)\ \text{in the band}} (\hat\sigma - x) : (y - \hat r) + k\, g(x, y)
```

The ductility may depend on stress and strain rate. Only a lower bound of it is used. If the material yields, the trial
solution must flow at the lowest yield stress and harden as the material does, and its plastic flow adds a term (result 11).

**Construction of the trial solution.** The initial creep strain makes the bound close, because a suitable trial solution can
then be given explicitly:

1. The model is solved for the middle of the band, and linear creep is solved once backwards in time (adjoint solution). This
   shows where creep increases $P$.
2. The trial solution is the first solution plus $k$ times the adjoint solution. It requires no further analysis, for any $k$.
3. To assess the sharpness, the material is assigned the upper creep rate where creep increases $P$ and the lower creep rate
   elsewhere, and the analysis is repeated two or three times. This gives the *most adverse material found*, which lies in the
   band.
4. For a wide band the bound is improved by numerical optimisation. Every trial solution gives a bound, so the optimisation may
   be stopped at any stage.

The following values are for exponent 5, normalised by the solution for the middle of the band. The most adverse material
found lies in the band, so that the largest value lies between the columns "Largest found" and "Bound":

| Structure | Quantity | Data within a factor of | Fast solution | Largest found | Bound | Bound above largest found |
|---|---|---|---|---|---|---|
| section of six fibres | strain, most stressed face | 2 | 1.64 | 1.68 | 1.69 | < 0.1 % |
| section of six fibres | strain, least stressed face | 2 | 1.23 | 1.79 | 1.90 | 6 % |
| section of six fibres | damage, least stressed fibre | 2 | 1.90 | 3.64 | 4.40 | 21 % |
| plate with a hole, 240 tetrahedra | extension of the loaded edge | 2 | 1.27 | 1.27 | 1.27 | < 0.1 % |
| plate with a hole, 240 tetrahedra | mean hoop strain at the hole | 2 | 1.29 | 1.33 | 1.37 | 4 % |

For the section the elastic stresses at the faces are 1.2 and 0.8 times the mean stress, and the time is that at which the mean
stress, held constant, gives a creep strain equal to its elastic strain at the reference rate.

**Branched steam pipe**, in three dimensions: X20Cr13 at 500 °C, 30 MPa for 5000 hours, a quarter of it in 5556
ten-node tetrahedra. Strains in percent, as means over a region:

| Quantity | Data within a factor of | Reference solution | Fast solution | Largest found | Bound | Bound above largest found |
|---|---|---|---|---|---|---|
| hoop strain at the corner | 1.2 | 0.873 | 0.959 | 0.993 | 1.036 | 4 % |
| accumulated creep strain at the corner | 1.2 | 0.807 | 0.896 | 0.930 | 1.013 | 9 % |
| hoop strain remote from the branch | 1.2 | 0.0729 | 0.0755 | 0.0758 | 0.0776 | 2 % |
| hoop strain at the corner | 2 | 0.873 | 1.283 | 1.447 | 1.746 | 21 % |
| accumulated creep strain at the corner | 2 | 0.807 | 1.231 | 1.399 | 1.962 | 40 % |
| hoop strain remote from the branch | 2 | 0.0729 | 0.0857 | 0.0873 | 0.102 | 17 % |

- **Fast solution.** It is non-conservative at the corner. The strain for a material in the band is up to 14 % larger.
- **Comparison with CalculiX.** CalculiX gives 0.87337 % for the reference solution at the corner, the present solver
  0.87341 %. All CalculiX solutions with distributions of the upper and the lower creep rate over the elements lie below the
  bounds. One ordinary CalculiX solution is also sufficient for a bound, which is less close.
- **Discretisation error.** Four meshes with 2642 to 33 473 elements were compared. The faces of
  the elements lie within 4 µm of the exact bore, on a radius of 80 mm. The strains at the corner of the mesh used are 0.7 to
  0.8 % below their extrapolated limits. The bound is for the finite element model and does not include this error.

**Evidence.** Proved in Lean (J1 to J8, K1 to K9, M1). In the numerical tests no material exceeded its bound: distributions of
the lowest and the highest creep rate that also change with time, and materials without a creep law, under steady and reversing
load, in a section and in a solid, with the present solver and with CalculiX.

### 7. Comparison with relaxation tests of X20Cr13 steel

In a relaxation test a bar is loaded and then held at a fixed length, and its stress decreases as it creeps. The band from
creep tests under constant load is used to bound this decrease. The laboratory that made these tests describes the relation
between the two types of test as very difficult. Its data are for one steel, X20Cr13 at 500 °C: four creep tests at 210 to
270 MPa, and tests of two further bars that were repeatedly loaded to 270 or 300 MPa and held, 15 relaxation tests in all.

**Limits.** The band is derived from the four creep tests alone: at each creep strain a power law in the stress, and
one factor, 3.9, that includes every test at every strain. Three extensions of the preceding results were required, all
proved:

- The band may depend on the creep strain, because the creep rate of this steel initially decreases with strain. Its limits
  are the highest and the lowest creep rate that the band permits at a later or an earlier strain, because the creep rate
  increases again after 0.4 % (L1, L2).
- After a reloading the elastic strain continues to increase for hours. This **delayed elastic strain** was also measured,
  as the contraction of the creep specimens after unloading. It is assumed to be a sum of parts that each tend to a multiple
  of the stress with a time constant of their own, and the stress is assumed not to increase after the reloading. It did not
  increase in any test. The delayed strain then adds at most what it adds in a creep test for the same step of stress, if the
  bar was held before the reloading so long that no part was still increasing (L3).
- As the stress decreases, delayed strain is also recovered, which maintains the stress. For each MPa by which the stress is
  below the highest that the bar has had, at most the delayed strain of a creep test for one MPa is recovered (L4). The upper
  limit is therefore higher than for creep alone (L2).

The hold before the reloading was not long enough in every test. According to a fit of such parts, a slow part was still
increasing at the reloading in 10 of the 13 tests. The effect is small: for a calculated bar with this history and the highest
creep rate of the band the stress is at most 0.002 MPa below the lower limit.

Of each relaxation test only the initial stress and the preceding history are used.

| Tests | Readings | Within limits, creep alone | Within limits, with delayed strain | Largest deviation | Decrease of stress |
|---|---|---|---|---|---|
| 6 from 270 MPa, after 1.5 to 22 h at that stress | 294 | 292 | 292 | 0.5 MPa | 55 to 79 MPa |
| 7 from 300 MPa, length fixed immediately after the reloading | 292 | 233 | 292 | none | 91 to 127 MPa |
| 2 first loadings | 92 | 81 | 81 | 3.8 MPa | 73 and 117 MPa |

- **Effect of the delayed strain.** With the delayed strain the band from creep tests bounded the relaxation after a reloading
  except for 2 of 586 readings. Without it the stress of the bars whose length was fixed immediately decreased faster than for
  any material in the band, by up to 7.7 MPa, in the first 9 minutes. No parameter was fitted to the relaxation tests.
- **Order of the analysis.** The band was fixed before the comparison. The delayed strain and the
  limits over earlier and later strains were added after the first comparison had failed for the bars whose length was fixed
  immediately.
- **First loadings.** They are outside the scope of the proof. Their delayed strain is counted as creep, because the creep
  curves contain it. They deviate from the limits only below 0.01 % creep strain, in the first 15 seconds. The creep tests were
  evaluated from 0.02 % on, so the band is extrapolated there.
- **Ability to reject the model.** If the creep before each test is neglected, 195 of the 586 readings of the 13 tests after a
  reloading are within the limits, and the largest deviation is 39 MPa.
- **Width of the limits.** The limits are 55 to 129 MPa apart at the end of a test after a reloading. One creep test at small
  strain determines the factor 3.9. With a factor of 2, chosen after the comparison, 577 of the 586 readings are within the
  limits and none deviates by more than 0.7 MPa. The middle of the band, with the mean delayed strain, is 0.7 to 9.1 MPa from
  the readings on average.
- **Scope.** The comparison does not test result 6. A bar at fixed length has a single displacement, so two solutions bound it.
  It tests the assumption common to results 1 and 6: that a band from creep tests is valid under another type of loading.

**Evidence.** Proved in Lean (L1 to L4). Data: D. Ripamonti, [Zenodo 14051050](https://zenodo.org/records/14051050), CC
BY 4.0, in `numerics/src/part7/x20.csv`. Five of the tests from 300 MPa end, in those files, with rows copied from the
tests from 270 MPa; the copied rows are omitted. The modulus, 183 GPa, is from [the paper of the same
laboratory](https://www.aimnet.it/la_metallurgia_italiana/2023/ottobre/4_Ripamonti.pdf). The comparison is computed in
`paper/study.py`.

### 8. Carburised wall with a layer of uncertain creep rate

In the author's thesis the creep rate of the carburised layer on Type 316H steel is 22 times lower than that of the bulk, on
the basis of one creep test. This value is also used in [Part III](../part-3-layer-damage) and
[Part IV](../part-4-graded-pipe). Here the creep rate of the layer is left open by a factor of nearly 2000, and that of the
bulk by a factor of 2 above and below its middle, which is an assumption. The wall is 3 mm thick with a layer of 0.25 mm. Mean
creep damage after 30 000 hours at 200 MPa, where the homogeneous assessment is that of a wall without a layer:

| Wall | Region | Homogeneous assessment, upper-bound rate | Upper-bound rates | Largest found | Bound |
|---|---|---|---|---|---|
| straight | layer | 0.679 | 0.717 | 0.717 | 0.759 |
| straight | opposite face | 0.196 | 0.195 | 0.195 | 0.201 |
| free to bend | layer | 0.679 | 0.711 | 0.893 | 0.918 |
| free to bend | opposite face | 0.196 | 0.197 | 0.280 | 0.288 |

- **Wall that is free to bend.** The fastest data are non-conservative. A layer with a low creep rate restrains the wall on its
  side, and the strain at the opposite face increases. The measured rate of the layer with the highest rate of the bulk already
  gives 0.262 there.
- **Wall that remains straight.** The upper-bound creep rates are the most adverse case for the damage: the wall has a single
  displacement and a steady load, and is initially in tension throughout (B5, B6).
- **Value of further tests.** If the creep rate of the layer were known within a factor of 2, its bound would decrease from 0.92
  to 0.38. The bound at the opposite face would remain almost unchanged. It can only be reduced by tests of the bulk.

**Evidence.** Computed in `paper/study.py`. The bound is an instance of J4 and M1. R5 itself was not available.

### 9. Weak form of creep damage

The theorem is also derived without a mesh, from the governing equations of a body. Equilibrium at each point,
$\nabla\cdot\sigma + f = 0$, is multiplied by a test displacement $v$ and integrated, which gives the weak form

```math
\int_\Omega \sigma : \varepsilon(v)\,dV = Q(v) \quad \text{for every } v
```

Damage is written in the same form with a weight $w \ge 0$ in place of $v$:

```math
D_w(T) = \int_\Omega w\,\omega(T)\,dV
       = \int_0^T\!\int_\Omega w\,\frac{\sqrt{2/3}\,\lVert\dot c\rVert}{\varepsilon_f}\,dV\,dt
```

Here $\dot c$ is the full tensor. At a point with one stress, the equivalent stress and strain are used, and
the rate is $\lvert\dot c\rvert$, without the factor.

The weak forms of the trial solution and of the actual solution are subtracted, which eliminates the load. With $v$ equal to
the rate of the displacement difference the unknown displacements are also eliminated. In the remaining energy balance the
work supplied by the gap limits the damage. The trial solution carries the load itself, $k > 0$ may be chosen freely, and the gap
is $\Phi^g$ of result 6 with the damage term $g = w\sqrt{2/3}\,\lVert\dot c\rVert/\varepsilon_f^{\min}$ for a ductility that is
nowhere below $\varepsilon_f^{\min}$. This gives

```math
D_w(T) \le \frac{1}{k}\Big(\int_0^T\!\int_\Omega \Phi^g\,dV\,dt + W(\hat\rho)\Big)
\quad \text{for every material in the band and every } w \ge 0
```

- **Finite elements.** The same statement holds with fewer test displacements and with sums over integration points. The
  bound is valid for the body if the trial solution is in equilibrium with the load at every point, and for the model if it is
  in equilibrium for the displacements of the mesh.
- **Displacements.** A displacement of a body is bounded if its unit load has a stress of finite energy. The displacement of a
  single point of a solid does not satisfy this condition; its mean over a small region does.

**Evidence.** Proved in Lean (N1 to N7).

### 10. Influence of a carburised layer

Carburisation changes four properties of the steel: modulus (157 to 205 GPa), yield stress (131 to 400 MPa), creep rate
(lower) and creep ductility (2.6 to 0.75 %).

**Rule for the area fraction.** A layer on one face takes the fraction $\varphi$ of the thickness of a flat wall under a mean
tension. At equal creep rate its stress is $m$ times that of the bulk, and $n$ is the creep exponent of both. In steady-state
creep the creep rate of the bulk, compared with that of a wall without a layer, is

- $(1+\varphi(m-1))^{-n}$ times as high if the wall is constrained to remain straight, so that the bulk is relieved;
- higher by the fraction $2n(m-1)\varphi$ at the opposite face, to the first order in $\varphi$, if the wall is free to bend,
  so that no moment acts. The third of the wall farthest from the layer creeps faster, the remainder more slowly. No *thin* layer
  in tension can relieve such a wall appreciably: by equilibrium alone, the stress somewhere in the bulk is at least
  $1-(\varphi/(1-\varphi))^2$ times the mean stress.

The creep data enter through $n(m-1)$. A creep test of a bar with the area fraction $\varphi_0$ of layer, whose creep rate is
$R$ times lower, gives this parameter as about $\ln R/\varphi_0$. Six published tests of carburised bars give 3.9 to 12.4. (A
seventh, with a layer of 0.034 mm, gives 56, which is not credible, and is excluded.) A layer therefore changes the creep of
the bulk by 10 % from an area fraction of 0.5 to 1.7 % if the wall is free to bend (mean over the sixth farthest from the
layer), and of 0.9 to 2.7 % if it remains straight.

**Damage of the layer.** At equal creep strain it is 3.5 times that of the bulk. This effect does not vanish at any small area
fraction. If the layer is omitted from the creep model, its damage can be calculated subsequently from the *total* strain of the
bulk, with the modulus and the creep law of the layer. The creep strain of the bulk divided by the ductility of the layer is not
sufficient, since the stiffer layer starts at a higher stress. If the layer creeps as fast as the bulk, its damage in a straight
wall is 4.2 times this estimate after 250 000 hours at 100 MPa and 1.1 times after 100 000 hours at 160 MPa (area fraction 0.25 %,
highest creep rate of the bulk). With the measured creep rate of the layer the estimate is conservative in both cases.

**Branched boiler tube** (Ø50.8 × 5.38 mm and Ø38.1 × 4.06 mm, 12.9 MPa, 550 °C, 250 000 hours, in 12 659
tetrahedra), with a layer of 0.25 mm on the outer surface, 5 to 7 % of the area. Mean creep damage with the reference creep
rates, for changes of individual properties of the layer:

| Property changed | Layer, flank of the branch | Bulk, edge of the bores |
|---|---|---|
| none | 0.0031 | 0.0077 |
| modulus | 0.0053 | 0.0077 |
| yield stress | 0.0037 | 0.0077 |
| creep rate | 0.00021 | 0.0077 |
| ductility | 0.0108 | 0.0077 |
| all four | 0.0069 | 0.0076 |
| all four, in a model without yielding | 0.0065 | 0.043 |

- **Layer depth.** Up to about 0.22 mm, 4.6 % of the area, the damage of the tube is highest in the layer at the flank. For
  deeper layers it is highest at the edge of the bores.
- **Magnitude of the damage.** The mean damage of these regions is small. For the reference creep rates it does not reach 1
  under steady pressure alone.
- **Bound for every creep rate in the band.** Mean damage:

| | Reference rates | Largest found | Bound |
|---|---|---|---|
| layer, flank of the branch | 0.0069 | 0.045 | 0.24 |
| bulk, edge of the bores | 0.0076 | 0.017 | 0.052 |

  With the minimum ductility no material in the band therefore reaches a mean damage of 1 in either region of this tube model under
  the steady pressure, although the creep rate of the layer is left open by a factor of nearly 2000. The bound is several times the
  largest value found.
- **Shut-downs.** They add plastic strain and almost no creep damage. At 1.3 times the pressure the bulk at the bores yields in
  every cycle. The plastic strain of five dwells is twice that of one, and the creep damage 1.004 times. Fatigue is not
  computed.
- **Comparison with CalculiX.** The plastic strain at the bores is 0.1041 % in both; over the whole tube it differs by 0.001 %.
  Without yielding, with the time integration error eliminated, both damages agree within 0.03 %. On a mesh with twice the
  elements the damage of the layer is 2 % higher and that at the bores 0.1 %.

**Evidence.** Proved in Lean (O1 to O4). Computed in `paper/study.py` and `paper/tube.py`. Tests: Eaton-Mckay et al. (2022),
*Journal of Nuclear Materials* 558, 153329, and the hollow bar of the thesis, in `numerics/src/part7/carburised_bars.py`.

### 11. Yielding, variable loading and self-equilibrated stress

**Yielding and hardening.** The material may yield and harden in every cycle, from any residual stress. Loads and thermal
strains may change in any way in which the plastic strain remains continuous in time. The work of the actual material on its
own plastic flow is at least that of any stress inside the yield surface (Hill 1948), so the flow only reduces the energy of
the difference and need not be known. The trial solution must keep its stress within the *lowest* yield surface,
$\lVert\mathrm{dev}\,\hat\eta\rVert \le R_{\min}$. A solution whose stress exceeds it, because the model does not yield, yields
too late or hardens too much, is not a valid trial solution for a material that yields. The trial solution may also flow, which
adds the term

```math
\zeta = R_{\max}\,\lVert\dot{\hat p}\rVert - \hat\eta : \dot{\hat p} \ \ge\ 0,
\qquad \hat\eta = \hat\sigma - H\hat p
```

This term is zero where the trial solution flows at the yield stress and this is known. The bound is that of result 9 with
$\Phi^g + \zeta$ in place of $\Phi^g$, and the energy of the difference between the two initial states in place of
$W(\hat\rho)$. For a displacement it is the bound of result 6 with $\Phi + \zeta$ in place of $\Phi$, the same energy in
place of $W(\hat\rho)$, and the difference between the initial inelastic strains (creep and plastic) of the trial solution
and of the material in place of $\hat c(0)$ (P1 to P9).

**Steady load.** While load, temperatures and band do not change, *any* stress that is in equilibrium with the load and lies
inside the yield surface gives a bound, without a creep analysis (Q1, Q5, Q6).

**Self-equilibrated stress**, such as thermal stress or the residual stress of a weld. In a body that carries no load, and
while the temperatures are steady, its creep work cannot exceed the energy stored initially. Heating and cooling supply
further energy. Whatever the creep law is, as long as the material creeps along its deviator (Q2, Q3, Q7, Q8),

```math
\int_0^T\!\int_\Omega \sigma:\dot c\,dV\,dt \le U_0,
\qquad \bar\varepsilon_c \le \frac{U_0}{S\,V_0} + T\,h(S)\ \ \text{for every stress } S
```

where $U_0$ is the initial elastic energy and energy of hardening, for the mean creep strain of a region of the
volume $V_0$, with the highest rate $h(S)$ of the band, which does not decrease with stress. This describes elastic follow-up
without an estimated factor $Z$.

**Time scaling.** One longer solution gives the result for every factor on the creep rate that is the same everywhere, under
steady loads and temperatures, for a creep rate that depends on the stress and not on time, does not decrease with stress, and
a steady yield value (Q4, Q9, R4).

**Numerical results.**

- **Influence of the scatter.** For a self-equilibrated stress it is much smaller once creep has relaxed most of the stress. For
  the steel of the thesis within a factor of 2, in one dwell of 10 000 hours from 200 MPa, the creep strain for the highest creep
  rate is 4.0 times that for the lowest under a dead load, 2.2 times with $Z = 3$ and 1.7 times at a fixed length. From 120 MPa it
  is still 3.8 times at a fixed length. The band from the creep tests of X20Cr13 behaves in the same way: its highest creep rate is
  15 times the lowest, and at a fixed length, without delayed strain, it gives creep strains that differ by factors of 1.4 to 3.8.
- **Sharpness of the bound with yielding.** If the yield stress is known, the bound for a wall under cyclic heating that yields
  at each start-up is 9 to 20 % above the most adverse material found. If the yield stress is known only within limits, it is
  less close: 48 % above for limits 5 % apart and creep rates within a factor of 1.5.
- **Thermal stress in a carburised wall.** Thermal tension of 50 MPa at the layer increases its damage from 0.0013 to 0.025, in
  a wall of 3 mm under 100 MPa. In steady operation the coolant is on the outside, the thermal stress of the layer is
  compressive, and the largest damage is at the opposite face.
- **Elastic shut-downs.** They have no appreciable influence in the case computed. With the reference creep rates the creep damage
  of 25 dwells equals that of one dwell of the same total time to within 0.1 %.

**Evidence.** Proved in Lean (P1 to P9, Q1 to Q9, R4). Computed in `paper/study.py`.

## Limitations

- **Finite element model.** The bound of result 6 is for the finite element model and not for the body that it represents. The
  discretisation error is additional. It is estimated by mesh refinement and not proved. The bound requires small strains,
  linear elasticity, positive integration weights, and loads that do not follow the displacements. Contact, buckling,
  large strains and hourglass stiffness added to an element are not covered.
- **Quantities bounded.** Displacements, and means of strain and of damage over a region, are bounded, but not the stress or a
  value at a point. The application to plane stress and shells that yield has not been derived. The hydrostatic stress is not
  limited by the band, so the minimum ductility over the possible stress states must be used.
- **Hardening.** It must be kinematic and in proportion to the plastic strain, with a known modulus that is constant in time.
  Hardening that saturates is not covered. Scatter in the yield stress makes the bound less close. Fatigue damage must be
  added separately.
- **Pre-carburised layer.** In the boiler tube the layer is present before loading. In service it forms under load, and
  according to the thesis its damage is then lower. An elastic modulus that changes with time is not covered.
- **Evaluation of the gap.** The gap is a maximum found by a numerical search, accurate to rounding but not itself checked in
  Lean.
- **Stress.** No useful bound on the stress is obtained. The two solutions also bound the stress (B3), but the limits can be
  far too wide: in the beam under steady load they are -17 and 19 where the materials computed gave 0.98 to 1.18. Damage that
  depends on stress, such as a time fraction or the growth of cavities, requires another theorem.
- **Two solutions: single stress at each point.** The bounds of result 1 and the condition of result 2 are proved only where
  the creep at a point depends on one stress. Result 6 has no such restriction. The incompressible tube is
  covered, because the distribution of its strains is fixed.
- **Tube tests.** Only the strain at failure was measured, so the creep rates are averages over the
  whole life, for the sheet as well. The theorem requires the band at every time. Strains reach 8 % at the outer surface,
  and the equations are for small strain. Different heats of an alloy are compared. The modulus is assumed, and
  has no influence.
- **Relaxation tests.** They are for two bars of one steel at one temperature. Four creep specimens give little information on
  the scatter between bars. The delayed strain is taken as constant 40 hours after the reloading. L3 assumes that it is
  linear in the stress; per MPa the four bars differ by a factor of 1.4 after 16 hours and by 3.8 after a minute.
- **Experimental validation.** No published test was identified of a structure for which two solutions do not provide a bound.
  Result 3 requires tests of beams that are free to extend and bend, with creep data for the same material.
- **General assumptions.** Strains are small and the elastic law is linear. The band must hold at the current stress, with
  curves that do not decrease with stress.
- **Most adverse material found.** It lies in the band, but it is not an upper bound. Result 6 is.
- **Novelty.** Whether the results are new is not settled. The following is known:
  - the comparison of cooperative systems is classical (Kamke, Müller);
  - Edelstein and Reichel (1980), *International Journal of Solids and Structures* 16, 107–118, give one equation for
    bending, torsion, cylinders and spheres in creep, and bounds on its solution for one known creep law;
  - Lone et al. (2026), [arXiv:2610.07151](https://arxiv.org/abs/2610.07151), replace one material law by a set of laws
    and bound the energy of a load step, without creep and without bounds on the strains.

  The two concepts on which result 6 is based are known, each for one known law:
  - a small additional load that acts on one displacement: the creep bounds of Martin, Leckie and Ponter (1960s and
    1970s), which have not been read in full;
  - an error measured by the violation of the constitutive law: Ladevèze (2006), *Comptes Rendus Mécanique* 334, 399–407,
    bounds the numerical error of finite elements for one known law of (visco)plasticity.

  Result 6 replaces the single law by a set of laws. No published source was identified that does this for creep.

A review by [Boyle
(2013)](https://strathprints.strath.ac.uk/47995/1/Boyle_JT_Pure_The_role_of_uncertainty_in_creep_mechanics_Jul_2013.pdf)
identified three substantial attempts to propagate creep scatter through a structure, all of them probabilistic. No published
source was identified that states when two solutions bound every material. Relevant sources not consulted: Reichel and
Edelstein (1980), the same journal, 16, 41–59, on damage; Edelstein (1991), in *Creep in Structures*; Elishakoff, Elisseeff and
Glegg (1994), *AIAA Journal* 32, 843–849, on the worst case over material scatter.

## Further work

None of the following is proved.

- **Sharpness at a notch with wide scatter.** It is not known how much of the remaining difference is due to the bound and how
  much to the most adverse material found.
- **Stress at a point**, and a proof for the discretisation error.
- **Further tests.** NASA's reports on tubes of Inconel 702 and René 41 also contain sheet data, and both state that the sheet
  tests do not predict the tubes. They can be separated into creep rate and failure strain in the same way.

## In this folder

| Path | What it is |
|---|---|
| [`part-7-bounding-creep-data.pdf`](part-7-bounding-creep-data.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part7` |
| `numerics/` | The Python package `part7` in `src/`, its unit tests in `tests/`, the derivations by computer algebra in `symbolic/` and the meshes of the pipe and the boiler tube in `mesh/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, the runs of the pipe and the boiler tube, `pipe.py` and `tube.py`, with their `pipe.json` and `tube.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation and formula in the code (written, and the page generated from it) |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
