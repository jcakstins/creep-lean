# Part VII: When is bounding creep data safe?

**Question.** Creep data scatter. A common way to allow for it is to run the structure with the slowest and
the fastest data. When do those two runs bound every material in between, and when do they not?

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

## Limits

- **Stress is not bounded usefully.** The two runs also bound the stress (B3), but far too widely: in the beam under
  steady load they allow -17 to 19 where the materials computed gave 0.98 to 1.18. Damage that depends on
  stress, such as a time fraction or the growth of cavities, needs another theorem.
- **One stress at each point.** I1 gives the equations of a solid in three dimensions, but the bounds and the test
  of result 2 are proved only where the creep at a point depends on one stress. The incompressible tube is
  covered, because its strains have one shape.
- **The tube tests are a coarse check.** Only the strain at failure was measured, so rates are averages over the
  whole life, for the sheet as well. The theorem needs the band at every instant. Strains reach 8 % at the outside,
  and the equations are for small strain. Different heats of an alloy are compared. The modulus is assumed, and
  does not matter.
- **No test yet of a structure that two runs do not bound.** Result 3 needs tests of beams that stretch and bend,
  with creep data for the same material.
- Small strains and linear elasticity. The band must hold at the current stress, with curves that do not
  decrease with stress.
- The search for the worst material finds a material that exists. It is not an upper bound.
- **Whether the results are new is not settled.** Known before, and to be cited:
  - the comparison of cooperative systems is classical (Kamke, Müller);
  - Edelstein and Reichel (1980), *International Journal of Solids and Structures* 16, 107–118, give one equation for
    bending, torsion, cylinders and spheres in creep, and bounds on its solution for one known creep law;
  - Lone et al. (2026), [arXiv:2610.07151](https://arxiv.org/abs/2610.07151), put a set of material laws in place of one
    and bound the energy of a load step, without creep and without bounds on the strains.

  A review by [Boyle (2013)](https://strathprints.strath.ac.uk/47995/1/Boyle_JT_Pure_The_role_of_uncertainty_in_creep_mechanics_Jul_2013.pdf)
  found three serious attempts to follow creep scatter through a structure, all by probability. No source read
  says when two runs bound every material. Likely sources not read: Reichel and Edelstein (1980), the same journal, 16,
  41–59, on damage; Edelstein (1991), in *Creep in Structures*; Elishakoff, Elisseeff and Glegg (1994), *AIAA Journal*
  32, 843–849, on the worst case over material scatter.

## Open: three dimensions and more tests

Nothing in this section is proved.

- **The worst material by an adjoint run.** Result 2 rules out "fast everywhere" for most structures. The
  replacement is fast at some points and slow at others, and an adjoint run, one linear run backwards in time,
  says which. For the section of six fibres this found a material at least as bad as the worst of all 64 mixtures
  of fast and slow, to within 0.1 %. The method does not use that the stress is one number, so it can be tried in
  three dimensions. A proved upper bound to go with it is missing.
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
