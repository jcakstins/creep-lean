# Part VII: When is bounding creep data safe?

**Question.** Creep data scatter. A common way to allow for it is to run the structure with the slowest and
the fastest data. When do those two runs bound every material in between, and when do they not? Where they do
not, what does?

The paper is [`part-7-bounding-creep-data.pdf`](part-7-bounding-creep-data.pdf). This page is the short version.

**Model.** A structure is reduced to points $i$, each with one stress $\sigma_i$ and one creep strain $c_i$.
The stresses follow from the load and from the creep strains through the elastic stiffness:

```math
\sigma_i = \sigma^{el}_i(t) + E_i\Big(\sum_j R_{ij}\,c_j - c_i\Big)
```

$R$ is the redistribution matrix: the strain that the structure takes up when its points creep. No
creep law is assumed. The creep rate at each point lies between two curves that do not decrease with stress,
and inside that band it may depend on anything: hardening, softening, time, the past, the batch of steel.

Any finite element model in small strain has this form (I1), a solid in three dimensions included: each point
then has six entries, the volume change and five shears, each with one modulus.

For Norton creep with an exponent of at least 1 there is one history of stress and creep strain for every load that does
not jump, and only one (R1 to R3). For loads that jump, for creep rates that depend on the past, and for metal that yields,
that a history exists is assumed. The bounds are for every history that meets the equations.

This paper stands on its own. It uses no result of the earlier parts.

## How each result is checked

Every result has a proof in Lean. Every equation is also derived step by step by computer algebra, in files that
can be read and rerun, and computed. Where published tests exist, it is compared with them.

| Result | Lean | Derivation in `numerics/symbolic/` | Computed | Tests |
|---|---|---|---|---|
| A load that does not jump gives one history, for Norton creep in any mesh | R | `history.py` | two integration methods | |
| Two runs bound every material, structures with one displacement | A, B | `one_displacement.py` | 120 materials without a law | tubes of two alloys |
| The same for a continuous body, without a mesh | G | `one_displacement.py` | none, a mesh is always used | |
| A thick tube, from equilibrium to the formula for its bore stress | H | `tube.py` | long runs against the formula | the formula against NASA's tables |
| Nothing else is bounded by two runs | C, D | none, a matrix argument | 300 random structures | |
| A section that stretches and bends; three fibres | E | `section.py` | creep exponents 1, 5 and 10 | none yet |
| Any finite element model has a redistribution matrix | I | `one_displacement.py` | a solid of six tetrahedra | |
| One run bounds every material, in any structure | J | `one_run.py` | a section, a plate with a hole and a steam pipe with a branch | none yet |
| The same for any finite element model: Hooke's law, any mesh, von Mises creep | K | `one_run.py`, Hooke's law only | the plate and the pipe, also run by CalculiX | none yet |
| One run bounds the creep damage of every material | J4, J8, K4a, K6, K7, M1 | `one_run.py` | the section, the pipe and a carburised wall | none yet |
| From equilibrium to the weak form of damage and its bound, for a body without a mesh | N | `weak_form.py` | none, a mesh is always used | |
| The bound covers metal that yields and hardens, from any residual stress | P | `yielding.py` | bars by hand, a wall that is heated and cooled, a boiler tube also run by CalculiX | none yet |
| Steady loads, and locked-in stresses while the temperatures are steady: what thermal and weld stress can do | Q | `locked_in.py` | a plate with locked-in stress, one dwell of a bar, a carburised wall with thermal stress | the spread of 15 relaxation runs against that of creep tests |
| When a carburised layer matters: a rule for its share of the area | O | `layer.py` | walls and a boiler tube with a branch | one creep test of a bar with a layer |
| The stress of a bar held at a fixed length, with delayed elastic strain | L | `held_bar.py` | made-up materials, and the known solution for Norton creep | 15 relaxation runs of a steel |
| Life, competing mechanisms and rejection by a test | F | none, no equation | | tubes of two alloys |

## Key results

### 1. If creep never unloads another point, two runs bound every material

The *slow run* follows the lower curve of the band at every point and the *fast run* the upper curve, both with their sign.
In compression the creep rate is negative, so there the fast run takes the slow metal. If $R_{ij} \ge 0$ for all $i \ne j$,
up to a choice of positive direction at each point, then at every point and instant

```math
c_i^{\mathrm{slow}}(t) \le c_i(t) \le c_i^{\mathrm{fast}}(t)
```

The load may vary and reverse, and so may given strains. This covers structures with one displacement: bars in parallel,
a shaft in torsion, a beam with a fixed neutral axis, and a long thick tube of incompressible material under pressure.
In these the displacement lies between the two runs as well. The result holds for the continuous wall of a tube or depth
of a beam, not only for a mesh, if the creep rates are bounded there.

**Damage.** The result is about the creep strain. Damage adds up the size of the creep rate, so it also grows while a point
creeps back, and then everything fast is not always the worst case. It is the worst case if the load and the given strains are
steady, no stress is negative at the start and there is no creep without stress: then no stress ever becomes negative, in any
material in the band (B5, B6). The ductility must be the lowest.

**Evidence.** Proved in Lean (A1, A2, B1, B2, B5, B6, G1, G2). For the tube the proof starts from its equations:
equilibrium, no change of volume, no axial strain and the flow rule of von Mises (H1 to H5). The pull of closed
ends meets the condition on the axial strain (H7). Computed for 120 materials without a law, in bars, a beam and a
tube, under steady and reversing load: all stayed inside.

### 2. Nothing else is bounded by two runs

This is about structures in which each point carries one stress. Positive directions can be chosen so that two runs
bound every material, under every load and for every band of curves that do not decrease with stress, **exactly** when
the structure is a set of independent structures with one displacement each. The test needs only the elastic stiffness, so it
can be made on a finite element model before any creep run. For a solid, with several stresses at each point, there is no
such test.

**Evidence.** Proved in Lean (C1, D3, D4, I1, I2). The matrix fact behind it, the form of a non-negative projection, is
classical (Flor 1969).

### 3. A slower material can creep more

Where creep at one point unloads another, slow creep at the first gives more creep at the second, for some time after
loading. This holds for a steady load that stresses the first point in its positive direction, any creep law that increases
with stress, has a continuous slope and is zero at zero stress, and any amount of scatter. A beam section that can stretch and
bend, with fibres at three or more depths, is always such a structure.

An example by hand: three equal fibres in tension, free to bend, creep in proportion to stress. One outer
fibre creeps $k$ times as fast as the others, $k < 1$. The stress in the opposite fibre tends to

```math
\frac{6}{5+k}
```

times the applied stress. For $k = 1/2$ that is 9 % more creep than when all three creep fast. For a creep rate
that is a power $n$ of the stress, the steady state has the factor

```math
(1+x)^n, \qquad x = \frac{q-1}{1+2q}, \qquad q^n = \frac{2}{1+k}
```

which is above 1 for every $n > 0$ and every $0 \le k < 1$. For $n = 5$ it is 10 % more creep for $k = 1/2$ and 16 % for
$k = 1/4$.

How much it matters depends on the point. In a section of six fibres in tension with a little bending, with
exponent 5 and data within a factor of 2, the worst material found has 1.03 times the creep strain of the fast
run at the most stressed fibre, and 2.0 times at the least stressed.

**Evidence.** Proved in Lean (D1, D2, E1) for the direction of the effect, and for the three fibres in linear
creep (E2) and in the steady state of any power law (E3). The figures for six fibres are computed.

### 4. What a life claim and a test can say

A claim is made for one mechanism at a time: a creep strain at a point that reaches a limit, such as the
creep ductility. Where two runs bound the creep strain:

- the life under that mechanism lies between the lives of the two runs;
- one mechanism comes before another in every material, if the slow run has reached the first before the fast
  run has reached the second;
- a strain measured outside the two runs shows that one of the assumptions is wrong: the band, the geometry, the elastic
  moduli, the load, the start or the mechanism. No refitting inside the band can explain it.

**Evidence.** Proved in Lean (F1 to F3). These follow at once from result 1.

### 5. Against published tests of tubes

NASA tested tubes of two alloys under internal pressure until they failed, and measured how much they had grown.
The band comes from one set of tests, with no adjustment to the tubes it is compared with: a power law fitted to the
creep rates, and the scatter that takes in every test of that set.

| Band from | Tubes | Inside the two runs | Above the fast run | Below the slow run |
|---|---|---|---|---|
| 40 tests of Haynes 25 sheet | 38 of Haynes 25, temperature and stress among the sheet tests | 37 | 1, by 3 % | 0 |
| the same | 28 of Haynes 25, outside the sheet tests | 14 | 14, by up to 2.2 times | 0 |
| 18 thin tubes of N-155 | 11 thick tubes of N-155, all outside the thin-tube tests | 9 | 2, by up to 10 % | 0 |

What this shows, and what it does not:

- **Where the band was measured, it held.** Uniaxial tests with their scatter, the equations of the tube and no
  other input gave a range that contains the bore strain of 37 of 38 tubes. The band is wide: its fast curve is 20
  times its slow one.
- **Where it was extrapolated, it often failed, always on the same side.** The 14 tubes all
  had a low bore stress, 26 to 43 MPa. They crept faster than any material in the band can. Stretching one power law to low
  stress is unsafe here. The tests do not say why.
- **The two runs split a short life into its causes.** One heat of Haynes 25 lived 2.8 to 4.6 times longer than the
  other in the five pairs of tests at the same temperature and pressure. NASA put the difference down to inclusions and
  grain size. The shorter life is the product of two effects: creep 1.2 to 2.6 times faster, still inside the band
  wherever the band was measured but for one tube, and a strain at failure 1.5 to 2.3 times smaller. In 26 of its 53
  tubes that strain is below the least of all 40 sheet tests, 3.5 %. So the sheet predicts how fast this heat creeps but
  not how much creep it survives.

**Evidence.** Data: NASA [TM X-2346](https://ntrs.nasa.gov/citations/19710022667) and
[TN D-5195](https://ntrs.nasa.gov/citations/19690014353), in `numerics/src/part7/tube_tests.py`. The reduction of
the tests is H1, H4 and H6 in Lean; it reproduces the strains and stresses that the reports give. The comparison is
computed in `paper/study.py`.

### 6. One run bounds every material, in any structure

Two runs fail for most structures. One run of another kind does not. Choose a displacement $P(u)$, for example the mean
over a loaded face, or the mean strain of a small region at a notch. Run the model once, with any material, under its
load plus a small extra load $k$ on that displacement. At each integration point and instant measure the **gap** between
that run and the band:

```math
\Phi = \max_{(x,\,y)\ \text{in the band}} (\hat\sigma - x) : (y - \hat r)
```

where $\hat\sigma$ and $\hat r$ are the stress and the creep rate of the run, and $x$ and $y$ a stress and a creep rate
that the band allows together. Then for **every** material in the band, with a creep law or without one, under
loads that may vary and reverse,

```math
P(u) \le P(\hat u) - k f + \frac{1}{k} \int_0^T\!\int_V \Phi \,dV\,dt
  + \frac{1}{k} W(\hat\rho) - \int_V \sigma_P : \hat c(0) \,dV
```

Here $\sigma_P$ and $f$ are the elastic stress and the value of $P$ under its own unit load. The run is a tool, not
a prediction, so it may start with a creep strain $\hat c(0)$. The last two terms are what that costs: $W(\hat\rho)$ is the
elastic energy of the stress that $\hat c(0)$ leaves without load. They vanish for a run that starts from none. The
same with $-P$ gives a lower bound.

- **Any element.** It holds for any mesh in one, two or three dimensions, with positive integration weights, Hooke's law and
  its own material at each integration point (K1, K2, K5). The element enters only through its strain-displacement matrix.
- **Von Mises creep.** If the trial creeps without a change of volume, the gap over all tensors needs a search over two
  numbers only (K3). Bars, beams, shells and
  plane stress, which set some stresses to zero, take over the gap of three dimensions (K4).
- **Time steps cost no rigour.** If the band does not change in a step, the trial creeps at a constant rate and its stress
  changes linearly in time, the gap at the ends of the step is enough (J3).
- **It cannot be improved in general.** For one linear creep law the best run gives the exact displacement of any
  structure. For one bar under a steady stress and a band around a linear law the bound is exact for the whole band, if $k$
  is chosen well (`one_run.py`).

**Damage.** The same argument bounds the creep damage by ductility exhaustion, as a mean over a region (J4, J8, K4a, K6,
K7, M1). The harm that is done counts in the gap, and the run carries the load itself:

```math
\int_0^T\!\int_V g(\sigma, \dot c) \,dV\,dt \le \frac{1}{k}
  \Big( \int_0^T\!\int_V \Phi^g \,dV\,dt + W(\hat\rho) \Big),
\qquad
\Phi^g = \max_{(x,\,y)\ \text{in the band}} (\hat\sigma - x) : (y - \hat r) + k\, g(x, y)
```

The ductility may depend on stress and rate. Only a lower bound of it is used. If the metal yields, the run must flow at the
lowest yield stress and harden as the metal does, and its plastic flow adds a term (section 11).

**The recipe.** The start with creep strain is what makes the bound close, because a good run can then be written
down:

1. Run the model with the middle of the band. Run linear creep once backwards in time. This says where creep raises
   $P$.
2. The run of the bound is the first run plus $k$ times the backward run. It needs no further run, for any $k$.
3. To see how close it is, let the metal creep fast where that raises $P$ and slowly elsewhere, two or three times.
   This gives a bad material that exists.
4. For a wide band, improve the bound by minimisation. Every run gives a bound, so the search may stop at any time
   and is still safe.

How close it is, for exponent 5. The worst material found exists, so the largest value lies between the last two
columns:

| Structure | Quantity | Data within a factor of | Fast run | Worst material found | Bound | Bound above worst |
|---|---|---|---|---|---|---|
| section of six fibres | strain, most stressed face | 2 | 5.504 | 5.667 | 5.670 | < 0.1 % |
| section of six fibres | strain, least stressed face | 2 | 1.234 | 1.803 | 1.909 | 6 % |
| section of six fibres | damage, least stressed fibre | 2 | 0.488 | 0.934 | 1.128 | 21 % |
| plate with a hole, 240 tetrahedra | stretch of the loaded edge | 2 | 5.429 | 5.429 | 5.433 | < 0.1 % |
| plate with a hole, 240 tetrahedra | mean hoop strain at the hole | 2 | 3.243 | 3.328 | 3.445 | 4 % |

**A steam pipe with a branch**, in three dimensions: X20Cr13 at 500 °C, 30 MPa for 5000 hours, a quarter of it in 5556
tetrahedra of ten nodes. Strains in percent, as means over a region:

| Quantity | Data within a factor of | Middle run | Fast run | Worst material found | Bound | Bound above worst |
|---|---|---|---|---|---|---|
| hoop strain at the corner | 1.2 | 0.873 | 0.959 | 0.993 | 1.036 | 4 % |
| accumulated creep strain at the corner | 1.2 | 0.807 | 0.896 | 0.930 | 1.013 | 9 % |
| hoop strain far from the branch | 1.2 | 0.0729 | 0.0755 | 0.0758 | 0.0776 | 2 % |
| hoop strain at the corner | 2 | 0.873 | 1.283 | 1.447 | 1.746 | 21 % |
| accumulated creep strain at the corner | 2 | 0.807 | 1.231 | 1.399 | 1.962 | 40 % |
| hoop strain far from the branch | 2 | 0.0729 | 0.0857 | 0.0873 | 0.102 | 17 % |

- **The fast run is not safe at the corner.** A material in the band strains it up to 14 % more.
- **An independent program agrees.** CalculiX gives 0.87337 % for the middle run at the corner, our solver 0.87341 %. All
  its runs, with mixtures of fast and slow elements, stay below the bounds. One ordinary run of CalculiX is also enough for a
  bound, a looser one.
- **The mesh is fine enough, and its error is known.** Four meshes with 2642 to 33 473 elements were compared. The faces of
  the elements lie within 4 µm of the true bore, on a radius of 80 mm. The strains at the corner of the mesh used are 0.7 to
  0.8 % below their extrapolated limits. The bound is for the finite element model and does not include this error.

**Evidence.** Proved in Lean (J1 to J8, K1 to K9, M1). In the tests no material passed its bound: mixtures of fast and
slow that also change with time, and materials without a law, under steady and reversing load, in a section and in
a solid, by our solver and by CalculiX.

### 7. Against relaxation tests of a steel

A bar is stretched, then held at a fixed length, and its stress falls as it creeps. Can creep tests under constant
load say how far? The laboratory that made these tests calls the link between the two very difficult. Its data are
for one steel, X20Cr13 at 500 °C: four creep tests at 210 to 270 MPa, and two more bars that were loaded to 270 or
300 MPa and held, again and again, 15 runs in all.

**The limits.** The band comes from the four creep tests alone: at each creep strain a power law in the stress, and
one factor, 3.9, that takes in every test at every strain. Three things had to be added to the earlier results, all
proved:

- The band may depend on the creep strain, because this steel creeps ever more slowly at first. Its edges are the
  most and the least that the band allows at a later or an earlier strain, because after 0.4 % the creep speeds up
  again (L1, L2).
- After a reload the metal goes on stretching elastically for hours. This **delayed elastic strain** was measured
  too, as the contraction of the creep bars after unloading. Take it as a sum of parts that each tend to a multiple of the
  stress with a time constant of their own, and let the stress not rise after the reload. In no run did it rise. Then the
  delayed strain adds at most what it adds in a creep test for the same step of stress, if the bar has rested before the
  reload so long that no part was still growing (L3).
- As the stress falls, delayed strain also comes back, and holds the stress up. For each MPa by which the stress is below the
  highest that the bar has had, at most the delayed strain of a creep test for one MPa comes back (L4). With this the upper
  limit is higher than for creep alone (L2).

The rest was not long enough in every run. By a fit of such parts, a slow part was still growing at the reload in 10 of the 13
runs. It hardly matters: a calculated bar with this history on the fast edge of the band is at most 0.002 MPa below the
lower limit.

From each relaxation run only the first stress is used, and what the bar went through before it.

| Runs | Readings | Inside, creep alone | Inside, with delayed strain | Largest miss | Stress lost |
|---|---|---|---|---|---|
| 6 from 270 MPa, after 1.5 to 22 h at that stress | 294 | 292 | 292 | 0.5 MPa | 55 to 79 MPa |
| 7 from 300 MPa, held at once after the reload | 292 | 233 | 292 | none | 91 to 127 MPa |
| 2 first loadings | 92 | 81 | 81 | 3.8 MPa | 73 and 117 MPa |

What this shows, and what it does not:

- **Creep tests did bound relaxation, once delayed strain was counted.** Without it the bars that were held at once
  lost stress faster than any material in the band, by up to 7.7 MPa, in the first 9 minutes. No number was
  fitted to the relaxation runs.
- **The order in which this was found matters.** The band was fixed before the comparison. The delayed strain and the
  edges over earlier and later strains were added after the first comparison had failed for the bars held at once.
- **The first loadings are outside what is proved.** Their delayed strain is counted as creep, because the creep curves
  contain it. They leave the limits only below 0.01 % creep strain, in the first 15 seconds. The creep tests were read
  from 0.02 % on, so the band is extrapolated there.
- **The comparison can fail.** If the creep before each run is left out, 195 of the 586 readings of the 13 reloaded
  runs are inside, and the largest miss is 39 MPa.
- **The limits are wide**, 55 to 129 MPa apart at the end of a run after a reload. One creep test at small strain sets
  the factor 3.9. With a factor of 2, chosen after the fact, 577 of the 586 readings are inside and none misses by more
  than 0.7 MPa. The middle of the band, with the mean delayed strain, is 0.7 to 9.1 MPa from the readings on average.
- **It is no test of result 6.** A held bar has one displacement, so two runs bound it. It tests what results 1 and
  6 both start from: that a band from creep tests holds under another kind of loading.

**Evidence.** Proved in Lean (L1 to L4). Data: D. Ripamonti, [Zenodo 14051050](https://zenodo.org/records/14051050), CC
BY 4.0, in `numerics/src/part7/x20.csv`. Five of the runs from 300 MPa end, in those files, with rows copied from the
runs from 270 MPa; the copied rows are left out. The modulus, 183 GPa, is from [the paper of the same
laboratory](https://www.aimnet.it/la_metallurgia_italiana/2023/ottobre/4_Ripamonti.pdf). The comparison is computed in
`paper/study.py`.

### 8. A carburised wall whose layer is known from one test

The follow-up of the earlier parts. In the author's thesis the carburised layer on Type 316H steel creeps 22 times slower
than the metal, and this rests on one creep test. Here that rate is left open by a factor of nearly 2000, and the metal by a
factor of 2 either way, which is our assumption. The wall is 3 mm thick with a layer of 0.25 mm. Mean creep damage after
30 000 hours at 200 MPa:

| Wall | Part | Fast metal, no layer | Everything fast | Worst material found | Bound |
|---|---|---|---|---|---|
| stays straight | layer | 0.679 | 0.717 | 0.717 | 0.759 |
| stays straight | far face | 0.196 | 0.195 | 0.195 | 0.201 |
| free to bend | layer | 0.679 | 0.711 | 0.893 | 0.918 |
| free to bend | far face | 0.196 | 0.197 | 0.280 | 0.288 |

- **If the wall can bend, the fastest data are not safe.** A slow layer holds the wall back on its side and the far
  face is stretched. The measured rate of the layer over fast metal already gives 0.262 there.
- **The bound ranks tests before they are made.** With the layer known within a factor of 2, its bound falls from 0.92
  to 0.38. The bound at the far face hardly moves. It needs tests of the metal.

- **If the wall stays straight, everything fast is the worst case** for the damage: the wall has one displacement, a steady
  load, and starts in tension throughout (B5, B6).

**Evidence.** Computed in `paper/study.py`. The bound is an instance of J4 and M1. R5 itself was not available.

### 9. From equilibrium to the weak form of damage

The same theorem without a mesh, from the equations of a body. Balance at each point, $\nabla\cdot\sigma + f = 0$, is
multiplied by a test displacement $v$ and integrated, which gives the weak form

```math
\int_\Omega \sigma : \varepsilon(v)\,dV = Q(v) \quad \text{for every } v
```

Damage is put into the same form with a weight $w \ge 0$ in place of $v$:

```math
D_w(T) = \int_\Omega w\,\omega(T)\,dV
       = \int_0^T\!\int_\Omega w\,\frac{\sqrt{2/3}\,\lVert\dot c\rVert}{\varepsilon_f}\,dV\,dt
```

Here $\dot c$ is the whole tensor. At a point with one stress, count the equivalent
stress and strain. The rate is then $\lvert\dot c\rvert$, without the factor.

Subtract the weak forms of a trial and of the truth: the load is gone, and with $v$ the rate of the displacement
difference the unknown displacements are gone too. What is left is an energy balance, from which

```math
D_w(T) \le \frac{1}{k}\Big(\int_0^T\!\int_\Omega \Phi\,dV\,dt + W(\hat\rho)\Big)
\quad \text{for every material in the band and every } w \ge 0
```

- **The energy pays for the damage.** A material can do harm only as fast as the gap supplies work.
- **Finite elements are the same statement** with fewer test displacements and with sums over integration points. So the
  bound holds for the body if the trial balances the load at every point, and for the model if it does so for the mesh.
- **A displacement** is bounded in a body if its unit load has a stress of finite energy. The displacement of a single
  point of a solid is not of this kind, its mean over a small region is.

**Evidence.** Proved in Lean (N1 to N7).

### 10. When does a carburised layer matter?

Carburisation changes four properties of the steel: modulus (157 to 205 GPa), yield stress (131 to 400 MPa), creep rate
(slower) and creep ductility (2.6 to 0.75 %).

**The rule.** A layer on one face takes the share $\varphi$ of the thickness of a flat wall under a mean tension. At one creep
rate it carries $m$ times the stress of the metal, and $n$ is the creep exponent of both. In steady creep the metal creeps,
compared with a wall without a layer,

- $(1+\varphi(m-1))^{-n}$ times as fast if the wall is held straight: the layer protects it;
- faster by $2n(m-1)\varphi$ at the far face, to the first order in $\varphi$, if the wall is free to bend, so that no moment
  acts. The third of the wall farthest from the layer creeps faster, the rest more slowly. *No* layer in tension can protect
  such a wall: some metal carries at least $1-(\varphi/(1-\varphi))^2$ times the mean stress, by balance alone.

All creep data enters through $n(m-1)$, and a creep test of a bar with the share $\varphi_0$ of layer that creeps $R$
times more slowly gives it as about $\ln R/\varphi_0$. Six published tests of carburised bars give 3.9 to 12.4. (A
seventh, with a layer of 0.034 mm, gives 56, which is not credible, and is left out.) So a layer changes the creep of the
metal by 10 % once it takes 0.5 to 1.7 % of the area if the wall can bend (mean over the sixth farthest from the layer), and
0.9 to 2.7 % if it stays straight.

**The layer itself** takes 3.5 times the damage of the metal at one creep strain. No share is small enough for this to
vanish.

**A boiler tube with a branch** (Ø50.8 × 5.38 mm and Ø38.1 × 4.06 mm, 12.9 MPa, 550 °C, 250 000 hours, in 12 659
tetrahedra), with a layer of 0.25 mm outside, 5 to 7 % of the area. Mean creep damage with the usual creep rates, if only
one property of the layer changed:

| Changed | Layer, flank of the branch | Metal, edge of the bores |
|---|---|---|
| nothing | 0.0031 | 0.0077 |
| modulus | 0.0053 | 0.0077 |
| yield stress | 0.0037 | 0.0077 |
| creep rate | 0.00021 | 0.0077 |
| ductility | 0.0108 | 0.0077 |
| all four | 0.0069 | 0.0076 |
| all four, in a model without yield | 0.0065 | 0.043 |

- **Thin layers are the critical ones.** Up to about 0.22 mm, 4.6 % of the area, the layer at the flank is the most
  damaged place of the tube. For deeper layers it is the edge of the bores.
- **The damage is small.** Steady pressure alone does not crack this tube if the creep rates are the usual ones.
- **The bound settles it for every creep rate in the band.** Mean damage:

| | Usual rates | Worst material found | Bound |
|---|---|---|---|
| layer, flank of the branch | 0.0069 | 0.045 | 0.24 |
| metal, edge of the bores | 0.0076 | 0.017 | 0.052 |

  So no material in the band uses up the mean ductility of either place, although the layer's rate is open by a factor of
  nearly 2000. The bound is still several times the worst material found.
- **Shut-downs add plastic strain, not creep damage.** At 1.3 times the pressure the metal at the bores yields in every
  cycle. Five dwells do twice the plastic strain of one and 1.004 times the creep damage. Fatigue is not computed.
- **CalculiX agrees.** Plastic strain at the bores 0.1041 % in both; over the whole tube it differs by 0.001 %. Without
  yield, with the error of its time steps removed, both damages agree within 0.03 %. On a mesh with twice the elements
  the damage of the layer is 2 % higher and that at the bores 0.1 %.

**Evidence.** Proved in Lean (O1 to O4). Computed in `paper/study.py` and `paper/tube.py`. Tests: Eaton-Mckay et al. (2022),
*Journal of Nuclear Materials* 558, 153329, and the hollow bar of the thesis, in `numerics/src/part7/carburised_bars.py`.

### 11. Real loads: yield, start-ups and locked-in stress

**Yield and hardening.** The metal may yield and harden in every cycle, from any residual stress. Loads and thermal
strains may change in any way in which the plastic strain does not jump. The plastic flow of the true metal does at
least as much work as any stress inside the yield surface would (Hill 1948), so it only takes energy out of the
difference and need not be known. The trial must keep its stress within the *lowest* yield surface,
$\lVert\mathrm{dev}\,\hat\eta\rVert \le R_{\min}$. A run whose stress passes it, because the run does not yield, yields
too late or hardens too much, is no trial for metal that yields. The trial may flow too, and pays

```math
\zeta = R_{\max}\,\lVert\dot{\hat p}\rVert - \hat\eta : \dot{\hat p} \ \ge\ 0,
\qquad \hat\eta = \hat\sigma - H\hat p
```

which is zero where the trial flows at the yield stress and this is known. The bound is the one of result 9 with $\Phi +
\zeta$ in place of $\Phi$, and the energy between the two starts in place of $W(\hat\rho)$. It covers displacements too
(P1 to P9).

**A steady load.** While load, temperatures and band do not change, *any* stress that balances the load and lies inside the
yield surface gives a bound, without a creep run (Q1, Q5, Q6).

**A locked-in stress**, such as thermal stress or the residual stress of a weld, can only spend what it stores, in a
body that carries no load and while the temperatures are steady. Heating and cooling store energy anew. Whatever the
creep law is, as long as the metal creeps along its deviator (Q2, Q3, Q7, Q8),

```math
\int_0^T\!\int_\Omega \sigma:\dot c\,dV\,dt \le U_0,
\qquad \bar\varepsilon_c \le \frac{U_0}{S\,V_0} + T\,h(S)\ \ \text{for every stress } S
```

where $U_0$ is the elastic energy and the energy of hardening at the start, for the mean creep strain of a region of the
volume $V_0$, with the fastest rate $h(S)$ of the band, which does not decrease with stress. This is elastic follow-up without
an estimated factor $Z$.

**One longer run serves for every factor on the creep rate** that is the same everywhere, under steady loads and
temperatures, for a creep rate that depends on the stress and not on time, does not fall with stress, and a steady
yield value (Q4, Q9, R4).

What the numbers show:

- **The scatter in creep matters much less for a locked-in stress.** For the steel of the thesis within a factor of 2, one
  dwell of 10 000 hours from 200 MPa, the fastest metal creeps 4.0 times as much as the slowest under a dead load, 2.2 times
  with $Z = 3$ and 1.7 times at a fixed length. The tests of X20Cr13 say the same: the band of the creep tests is 15 times
  wide, and at a fixed length, without delayed strain, it allows creep strains that differ by 1.4 to 3.8 times.
- **The bound is close if the yield stress is known.** In a wall that is heated and cooled and yields at each start-up it is
  9 to 20 % above a material that exists. It is loose if the yield stress is known only within limits: 48 % above for limits
  5 % apart.
- **Thermal tension at a carburised layer raises its damage a lot**, from 0.0013 to 0.025 for 50 MPa, in a wall of 3 mm
  under 100 MPa. In steady running the hot gas is outside, the layer is pushed, and the damage moves to the bore.
- **Shut-downs that stay elastic do not count.** 25 dwells give the same creep damage as one of the same total time.

**Evidence.** Proved in Lean (P1 to P9, Q1 to Q9, R4). Computed in `paper/study.py`.

## Limits

- **The bound of result 6 is for the finite element model**, not for the body that the mesh stands for: the error of the
  mesh comes on top. That error is measured on finer meshes, not proved. The bound needs small strains, linear
  elasticity, integration weights that are positive, and loads that do not follow the displacements. Contact, buckling
  and large strains are outside. So is hourglass stiffness that is added to an element.
- **It bounds displacements, and means of strain and of damage over a region**, not the stress, nor a value at a point.
  How it applies to plane stress and shells that yield is not worked out. The hydrostatic stress is not limited by the
  band, so the ductility must be the lowest over the stress states that are possible.
- **Hardening must be in proportion to the plastic strain**, with a known modulus that does not change with time.
  Hardening that saturates is not covered. Scatter in the yield stress makes the bound loose. Fatigue damage must be
  added as before.
- **The boiler tube has its layer before it is loaded.** In service the layer forms under load, and the thesis shows that it
  then takes less damage. An elastic modulus that changes in time is not covered.
- **The gap is a maximum found by a search**, accurate to rounding but not itself checked in Lean.
- **Stress is not bounded usefully.** The two runs also bound the stress (B3), but the limits can be far too wide: in
  the beam under steady load they allow -17 to 19 where the materials computed gave 0.98 to 1.18. Damage that depends on
  stress, such as a time fraction or the growth of cavities, needs another theorem.
- **One stress at each point, for two runs.** The bounds of result 1 and the test of result 2 are proved only where
  the creep at a point depends on one stress. Result 6 has no such limit. The incompressible tube is
  covered, because its strains have one shape.
- **The tube tests are a coarse check.** Only the strain at failure was measured, so rates are averages over the
  whole life, for the sheet as well. The theorem needs the band at every instant. Strains reach 8 % at the outside,
  and the equations are for small strain. Different heats of an alloy are compared. The modulus is assumed, and
  does not matter.
- **The relaxation tests are two bars of one steel at one temperature.** Four creep bars show little of how much one
  bar differs from the next. The delayed strain is taken as constant 40 hours after the reload. L3 takes it as
  linear in the stress; per MPa the four bars differ by a factor of 1.4 after 16 hours and by 3.8 after a minute.
- **No test yet of a structure that two runs do not bound.** Result 3 needs tests of beams that stretch and bend,
  with creep data for the same material.
- Small strains and linear elasticity. The band must hold at the current stress, with curves that do not
  decrease with stress.
- The search for the worst material finds a material that exists. It is not an upper bound. Result 6 is.
- **Whether the results are new is not settled.** Known before, and to be cited:
  - the comparison of cooperative systems is classical (Kamke, Müller);
  - Edelstein and Reichel (1980), *International Journal of Solids and Structures* 16, 107–118, give one equation for
    bending, torsion, cylinders and spheres in creep, and bounds on its solution for one known creep law;
  - Lone et al. (2026), [arXiv:2610.07151](https://arxiv.org/abs/2610.07151), put a set of material laws in place of one
    and bound the energy of a load step, without creep and without bounds on the strains.

  For result 6 the two ideas behind it are known, each for one known law:
  - a small extra load that brings out one displacement: the creep bounds of Martin, Leckie and Ponter (1960s and
    1970s), still to be read in full;
  - an error measured by how far a run misses the law: Ladevèze (2006), *Comptes Rendus Mécanique* 334, 399–407,
    bounds the numerical error of finite elements for one known law of (visco)plasticity.

  A set of laws in place of one is what result 6 adds. No source read does that for creep.

A review by [Boyle
(2013)](https://strathprints.strath.ac.uk/47995/1/Boyle_JT_Pure_The_role_of_uncertainty_in_creep_mechanics_Jul_2013.pdf)
found three serious attempts to follow creep scatter through a structure, all by probability. No source read says when
two runs bound every material. Likely sources not read: Reichel and Edelstein (1980), the same journal, 16, 41–59, on
damage; Edelstein (1991), in *Creep in Structures*; Elishakoff, Elisseeff and Glegg (1994), *AIAA Journal* 32, 843–849,
on the worst case over material scatter.

## Open

Nothing in this section is proved.

- **Closer still at a notch with wide scatter.** Whether the rest of the distance is in the bound or in the worst
  material found is not known.
- **Stress at a point**, and a proof for the error of the mesh.
- **More tests.** NASA's reports on tubes of Inconel 702 and René 41 have sheet data too, and both say that sheet does
  not predict the tubes. They can be split into creep rate and failure strain in the same way.

## In this folder

| Path | What it is |
|---|---|
| [`part-7-bounding-creep-data.pdf`](part-7-bounding-creep-data.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part7` |
| `numerics/` | The Python package `part7` in `src/`, its unit tests in `tests/`, the derivations by computer algebra in `symbolic/` and the meshes of the pipe and the boiler tube in `mesh/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, the runs of the pipe and the boiler tube, `pipe.py` and `tube.py`, with their `pipe.json` and `tube.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
