# Part VII: When is bounding creep data safe?

**Question.** Creep data scatter. A common way to allow for it is to run the structure with the slowest and
the fastest data. When do those two runs bound every material in between, and when do they not? Where they do
not, what does?

**Model.** A structure is reduced to points $i$, each with one stress $\sigma_i$ and one creep strain $c_i$.
The stresses follow from the load and from the creep strains through the elastic stiffness:

```math
\sigma_i = \sigma^{el}_i(t) + E_i\Big(\sum_j R_{ij}\,c_j - c_i\Big)
```

$R$ is the redistribution matrix: the elastic strain that the structure takes up when its points creep. No
creep law is assumed. The creep rate at each point lies between two curves that do not decrease with stress,
and inside that band it may depend on anything: hardening, softening, time, the past, the batch of steel.

Any finite element model in small strain has this form (I1), a solid in three dimensions included: each point
then has several entries, one for each component of stress.

This paper stands on its own. It uses no result of the earlier parts.

## How each result is checked

Every result has a proof in Lean. Every equation is also derived step by step by computer algebra, in files that
can be read and rerun, and computed. Where published tests exist, it is compared with them.

| Result | Lean | Derivation in `numerics/symbolic/` | Computed | Tests |
|---|---|---|---|---|
| Two runs bound every material, structures with one displacement | A, B | `one_displacement.py` | 120 materials without a law | tubes of two alloys |
| The same for a continuous body, without a mesh | G | `one_displacement.py` | none, a mesh is always used | |
| A thick tube, from equilibrium to the formula for its bore stress | H | `tube.py` | long runs against the formula | the formula against NASA's tables |
| Nothing else is bounded by two runs | C, D | none, a matrix argument | 300 random structures | |
| A section that stretches and bends; three fibres | E | `section.py` | creep exponents 1, 5 and 10 | none yet |
| Any finite element model has a redistribution matrix | I | `one_displacement.py` | a solid of six tetrahedra | |
| One run bounds every material, in any structure | J | `one_run.py` | a section and a plate with a hole in three dimensions | none yet |
| The same for any finite element model: Hooke's law, any mesh, von Mises creep | K | `one_run.py`, Hooke's law only | the plate, 240 tetrahedra | none yet |
| The stress of a bar held at a fixed length, with delayed elastic strain | L | `held_bar.py` | made-up materials, and the known solution for Norton creep | 15 relaxation runs of a steel |
| Life, competing mechanisms and rejection by a test | F | none, no equation | | tubes of two alloys |

## Key results

### 1. If creep never unloads another point, two runs bound every material

If $R_{ij} \ge 0$ for all $i \ne j$, up to a choice of positive direction at each point, then at every point
and instant

```math
c_i^{\mathrm{slow}}(t) \le c_i(t) \le c_i^{\mathrm{fast}}(t)
```

The load may vary and reverse. This covers structures with one displacement: bars in parallel, a shaft in
torsion, a beam with a fixed neutral axis, and a long thick tube of incompressible material under pressure. In
these the displacement lies between the two runs as well. The result holds for the continuous wall of a tube or
depth of a beam, not only for a mesh.

**Evidence.** Proved in Lean (A1, A2, B1, B2, G1, G2). For the tube the proof starts from its equations:
equilibrium, no change of volume, no axial strain and the flow rule of von Mises (H1 to H5). Computed for 120
materials without a law, in bars, a beam and a tube, under steady and reversing load: all stayed inside.

### 2. Nothing else is bounded by two runs

Two runs bound every material under every load **exactly** when the structure is a set of independent
structures with one displacement each. The test needs only the elastic stiffness, so it can be made on a finite
element model before any creep run, if each point of the model carries one stress.

**Evidence.** Proved in Lean (C1, D3, D4, I1, I2). The matrix fact behind it, the form of a non-negative projection, is
classical (Flor 1969).

### 3. A slower material can creep more

Where creep at one point unloads another, slow creep at the first gives more creep at the second. This holds for
any increasing, smooth creep law and any amount of scatter. A beam section that can stretch and bend, with
three or more depths, is always such a structure.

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

which is above 1 for every $n$ and every $k < 1$. For $n = 5$ it is 10 % more creep for $k = 1/2$ and 16 % for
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
- a strain measured outside the two runs rejects the band, the geometry, the load or the mechanism. No
  refitting inside the band can explain it.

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
  other in the five pairs of tests at the same temperature and pressure. NASA put the difference down to inclusions and grain size. The shorter
  life is the product of two effects: creep 1.2 to 2.6 times faster, still inside the band wherever the band was
  measured but for one tube, and a strain at failure 1.5 to 2.3 times smaller. In 26 of its 53 tubes that strain is
  below the least of all 40 sheet tests, 3.5 %. So the sheet predicts how fast this heat creeps but not how much
  creep it survives.

**Evidence.** Data: NASA [TM X-2346](https://ntrs.nasa.gov/citations/19710022667) and
[TN D-5195](https://ntrs.nasa.gov/citations/19690014353), in `numerics/src/part7/tube_tests.py`. The reduction of
the tests is H1, H4 and H6 in Lean; it reproduces the strains and stresses that the reports give. The comparison is
computed in `paper/study.py`.

### 6. One run bounds every material, in any structure

Two runs fail for most structures. One run of another kind does not. Choose a displacement $P(u)$, for example
that of a loaded point or the strain at a notch. Run the model once, with any material, under its load plus a small
extra load $k$ on that displacement. At each integration point and instant measure the **gap** between that run and
the band:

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

- **Any element.** It holds for any mesh in one, two or three dimensions, with Hooke's law and its own material at
  each integration point (K1, K2, K5). The element enters only through its strain-displacement matrix.
- **Von Mises creep.** The gap over all tensors needs a search over two numbers only (K3). Bars, beams, shells and
  plane stress, which set some stresses to zero, take over the gap of three dimensions (K4).
- **Time steps cost no rigour.** With a constant rate over each step, the gap at its ends is enough (J3).
- **It cannot be improved in general.** For one linear creep law the best run gives the exact displacement of any
  structure, and for one bar the bound is exact for a whole band (`one_run.py`, steps 7, 8 and 11).

**The recipe.** The start with creep strain is what makes the bound close, because the best run can then be written
down:

1. Find a bad material: run it fast at some points and slow at others, then run linear creep once backwards in
   time, which says where creep raises $P$. Two or three rounds are enough.
2. The run of the bound is that material plus $k$ times the backward run. It needs no further run, for any $k$.
3. For a wide band, improve it by minimisation. For a fixed $k$ the bound is convex in the run. Every run gives a
   bound, so the search may stop at any time and is still safe.

How close it is, for exponent 5. The worst material found is a material that exists, so the truth lies between
the last two columns:

| Structure | Displacement | Data within a factor of | Fast run | Worst material found | Bound | Bound above worst |
|---|---|---|---|---|---|---|
| section of six fibres | most stressed face | 1.1 | 3.579 | 3.596 | 3.596 | < 0.1 % |
| section of six fibres | least stressed face | 1.1 | 1.027 | 1.084 | 1.084 | < 0.1 % |
| section of six fibres | most stressed face | 2 | 5.504 | 5.667 | 5.670 | 0.1 % |
| section of six fibres | least stressed face | 2 | 1.234 | 1.803 | 1.909 | 5.9 % |
| plate with a hole, 240 tetrahedra | loaded edge | 1.2 | 4.513 | 4.513 | 4.514 | < 0.1 % |
| plate with a hole, 240 tetrahedra | hoop strain at the hole | 1.2 | 4.825 | 4.973 | 5.037 | 1.3 % |
| plate with a hole, 240 tetrahedra | loaded edge | 2 | 5.429 | 5.429 | 5.433 | 0.1 % |
| plate with a hole, 240 tetrahedra | hoop strain at the hole | 2 | 5.870 | 6.536 | 7.090 | 8.5 % |

**Evidence.** Proved in Lean (J1 to J3, K1 to K5). In the tests no material passed its bound: mixtures of fast and
slow that also change with time, and materials without a law, under steady and reversing load, in a section and in
a solid.

### 7. Against relaxation tests of a steel

A bar is stretched, then held at a fixed length, and its stress falls as it creeps. Can creep tests under constant
load say how far? The laboratory that made these tests calls the link between the two very difficult. Its data are
for one steel, X20Cr13 at 500 °C: four creep tests at 210 to 270 MPa, and two more bars that were loaded to 270 or
300 MPa and held, again and again, 15 runs in all.

**The limits.** The band comes from the four creep tests alone: at each creep strain a power law in the stress, and
one factor, 3.9, that takes in every test at every strain. Two things had to be added to the earlier results, both
proved:

- The band may depend on the creep strain, because this steel creeps ever more slowly at first. Its edges are the
  most and the least that the band allows at a later or an earlier strain, because after 0.4 % the creep speeds up
  again (L1, L2).
- After a reload the metal goes on stretching elastically for hours. This **delayed elastic strain** was measured
  too, as the contraction of the creep bars after unloading. It adds at most what it adds in a creep test, if the
  stress does not rise (L3). In no run did it rise.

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
- **The first loadings leave the limits only below 0.01 % creep strain**, in the first 15 seconds. The creep tests
  were read from 0.02 % on, so the band is extrapolated there.
- **The comparison can fail.** If the creep before each run is left out, 82 of the 586 readings of the 13 reloaded
  runs are inside, and the largest miss is 62 MPa.
- **The limits are wide**, 46 to 115 MPa apart at the end of a run. One creep test at small strain sets the factor
  3.9. With a factor of 2, chosen after the fact, 577 of the 586 readings are inside and none misses by more than
  0.7 MPa. The middle of the band, with the mean delayed strain, is 0.7 to 9.1 MPa from the readings on average.
- **It is no test of result 6.** A held bar has one displacement, so two runs bound it. It tests what results 1 and
  6 both start from: that a band from creep tests holds under another kind of loading.

**Evidence.** Proved in Lean (L1 to L3). Data: D. Ripamonti,
[Zenodo 14051050](https://zenodo.org/records/14051050), CC BY 4.0, in `numerics/src/part7/x20.csv`. Five of the runs from
300 MPa end, in those files, with rows copied from the runs from 270 MPa; the copied rows are left out. The modulus,
183 GPa, is from [the paper of the same laboratory](https://www.aimnet.it/la_metallurgia_italiana/2023/ottobre/4_Ripamonti.pdf).
The comparison is computed in `paper/study.py`.

## Limits

- **The bound of result 6 is for the finite element model**, not for the body that the mesh stands for: the error of
  the mesh comes on top. It needs small strains, linear elasticity, integration weights that are positive, and
  loads that do not follow the displacements. Contact, buckling and large strains are outside. So is hourglass
  stiffness that is added to an element.
- **It bounds displacements, and strains that the displacements give**, not the stress or the damage at a point.
- **The gap is a maximum found by a search**, accurate to rounding but not itself checked in Lean.

- **Stress is not bounded usefully.** The two runs also bound the stress (B3), but far too widely: in the beam under
  steady load they allow -17 to 19 where the materials computed gave 0.98 to 1.18. Damage that depends on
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

  A review by [Boyle (2013)](https://strathprints.strath.ac.uk/47995/1/Boyle_JT_Pure_The_role_of_uncertainty_in_creep_mechanics_Jul_2013.pdf)
  found three serious attempts to follow creep scatter through a structure, all by probability. No source read
  says when two runs bound every material. Likely sources not read: Reichel and Edelstein (1980), the same journal, 16,
  41–59, on damage; Edelstein (1991), in *Creep in Structures*; Elishakoff, Elisseeff and Glegg (1994), *AIAA Journal*
  32, 843–849, on the worst case over material scatter.

## Open

Nothing in this section is proved.

- **Closer still at a notch with wide scatter.** Whether the rest of the distance is in the bound or in the worst
  material found is not known.
- **Stress and damage at a point**, and the error of the mesh.
- **More tests.** NASA's reports on tubes of Inconel 702 and René 41 have sheet data too, and both say that sheet does
  not predict the tubes. They can be split into creep rate and failure strain in the same way.

## In this folder

| Path | What it is |
|---|---|
| `lean/` | Definitions, theorems and proofs: the Lean library `Part7` |
| `numerics/` | The Python package `part7` in `src/`, its unit tests in `tests/` and the derivations by computer algebra in `symbolic/` |
| `paper/` | The numerical study `study.py` with its `results.json`. The text is not written yet |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
