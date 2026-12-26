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

This paper stands on its own. It uses no result of the earlier parts.

## Key results

### 1. If creep never unloads another point, two runs bound every material

If $R_{ij} \ge 0$ for all $i \ne j$, up to a choice of positive direction at each point, then at every point
and instant

```math
c_i^{\mathrm{slow}}(t) \le c_i(t) \le c_i^{\mathrm{fast}}(t)
```

The load may vary and reverse. This covers structures with one displacement: bars in parallel, a shaft in
torsion, a beam with a fixed neutral axis, and a long tube of incompressible material under pressure. In these
the displacement lies between the two runs as well.

**Evidence.** Proved in Lean (A1, A2, B1, B2). Computed for 120 materials without a law, in bars, a beam and a
tube, under steady and reversing load: all stayed inside. That the tube has the form of B1 is shown in the
code, not in Lean.

### 2. Nothing else is bounded by two runs

Two runs bound every material under every load **exactly** when the structure is a set of independent
structures with one displacement each. The test needs only the elastic stiffness.

**Evidence.** Proved in Lean (C1, D3, D4). The matrix fact behind it, the form of a non-negative projection, is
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

times the applied stress. For $k = 1/2$ that is 9 % more creep than when all three creep fast. For creep
exponent 5 it is 10 %, and 16 % for $k = 1/4$.

How much it matters depends on the point. In a section of six fibres in tension with a little bending, with
exponent 5 and data within a factor of 2, the worst material found has 1.03 times the creep strain of the fast
run at the most stressed fibre, and 2.0 times at the least stressed.

**Evidence.** Proved in Lean (D1, D2, E1, E2) for the direction of the effect and the three fibres in linear
creep. The other figures are computed.

### 4. What a life claim and a test can say

A claim is made for one mechanism at a time: a creep strain at a point that reaches a limit, such as the
creep ductility. Where two runs bound the creep strain:

- the life under that mechanism lies between the lives of the two runs;
- one mechanism comes before another in every material, if the slow run has reached the first before the fast
  run has reached the second;
- a strain measured outside the two runs rejects the band, the geometry, the load or the mechanism. No
  refitting inside the band can explain it.

**Evidence.** Proved in Lean (F1 to F3). These follow at once from result 1.

## Limits

- **Stress is not bounded usefully.** The two runs also bound the stress, but far too widely: in the beam under
  steady load they allow -17 to 19 where the materials computed gave 0.98 to 1.18. Damage that depends on
  stress, such as a time fraction or the growth of cavities, needs another theorem.
- **One stress at each point.** Three dimensions are not covered. The incompressible tube is, because its
  strains have one shape.
- Small strains and linear elasticity. The band must hold at the current stress, with curves that do not
  decrease with stress.
- The search for the worst material finds a material that exists. It is not an upper bound.
- **Whether the results are new is not settled.** The comparison of cooperative systems is classical (Kamke,
  Müller). The use for creep was not found in the sources read. Two likely sources have not been read:
  Einarsson (1971), *Numerische Mathematik* 18, 267–288, and Edelstein and Reichel (1980), *International
  Journal of Solids and Structures* 16, 107–118.

## Open: three dimensions, finite elements and tests

Nothing in this section is proved.

- **Finite elements.** $R$ comes from the elastic stiffness of any finite element model. The test of result 2
  is then a calculation on that model, before any creep run.
- **The worst material by an adjoint run.** Result 2 rules out "fast everywhere" for most structures. The
  replacement is fast at some points and slow at others, and an adjoint run, one linear run backwards in time,
  says which. For the section of six fibres this found a material at least as bad as the worst of all 64 mixtures
  of fast and slow, to within 0.1 %. The method does not use that the stress is one number, so it can be tried in
  three dimensions. A proved upper bound to go with it is missing.
- **Tests.** The band comes from uniaxial data. A component or notched-bar test then either lies inside the
  range of the band or rejects an assumption, for each mechanism on its own.

## In this folder

| Path | What it is |
|---|---|
| `lean/` | Definitions, theorems and proofs: the Lean library `Part7` |
| `numerics/` | The Python package `part7` in `src/` and its unit tests in `tests/` |
| `paper/` | The numerical study `study.py` with its `results.json`. The text is not written yet |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
