# Part V: A carburised layer under cyclic loading with dwells

**Question.** How do the layer and the bulk share creep strain when the load is cycled with dwells?

**Model.** The section is a set of slices that share one strain. Each is elastic and perfectly plastic,
with its own yield stress $\sigma_y$ and creep law. The section is in series with an elastic structure,
which gives it the follow-up factor $Z$. It is cycled with a tensile dwell.

## Key results

### 1. Elastic follow-up acts on the whole section and not on the layer

The mean stress of the section is $S$ and its mean modulus $\overline E$. For any creep laws, the creep
strain of slice $i$ in a dwell is

```math
\varepsilon^c_i(t) = (Z-1)\,\frac{S(0) - S(t)}{\overline E} + \frac{\sigma_i(0) - \sigma_i(t)}{E_i}
```

The first term is the same for every slice. A layer that is loaded to a higher stress than the bulk
therefore does not receive the follow-up strain of its own stress. While every slice is in tension and
none creeps backwards, it exceeds the mean creep strain of the section, weighted by area and modulus, by
at most its own elastic strain at the start of the dwell, $\sigma_i(0)/E_i$, whatever $Z$ is. Each slice
relaxes with a follow-up factor of its own. If slices also yield in the dwell, the formula and the bound
hold for the creep strain and the plastic strain of the dwell together.

**Evidence.** Proved in Lean. The follow-up is derived from a structure in series.

### 2. A complete criterion for one strain-controlled dwell

Slice and bulk follow Norton's law with one creep exponent $n > 1$ and start in tension. The slice is $m$
times as stiff as the bulk and creeps $k$ times more slowly at the same stress.

```math
\text{the slice has at least the creep strain of the bulk for every dwell length} \iff
\frac{\sigma_{0,\mathrm{slice}}}{\sigma_{0,\mathrm{bulk}}} \ge \max\left(m, k^{1/n}\right)
```

```math
\text{it has at most the creep strain of the bulk for every dwell length} \iff
\frac{\sigma_{0,\mathrm{slice}}}{\sigma_{0,\mathrm{bulk}}} \le \min\left(m, k^{1/n}\right)
```

In words: the slice has at least the creep strain of the bulk for every dwell length exactly when it starts
with at least the creep rate and at least the elastic strain of the bulk. The creep rate decides short dwells
and the elastic strain long ones. From a start between the two limits the answer depends on the length of the
dwell. For $m < k^{1/n}$ the time at which the creep rates cross has a closed form. An internal report of 2014
states this balance in words, for the stress on loading against the creep strength.

**Evidence.** Proved in Lean. Sufficient conditions are also proved for other creep laws.

### 3. The dwells of a hard slice start lower each cycle

The strain is cycled with $Z = 1$, through the elastic stress range $R$ of the slice. The cycle returns a
slice to its yield stress only if $2\sigma_y \le R$. A harder slice does not yield again in tension, so the
cycle does not bring it back to its yield stress. Its start-of-dwell stress falls from cycle to cycle to

```math
\sigma_0^\infty = \max\left(0,\ \min(\sigma_y,\ R - \sigma_y)\right)
```

The highest start-of-dwell stress that any slice can keep is $R/2$. If the yield stress rises through
a layer of one modulus without a jump, from below $R/2$ to above it, the slice with $\sigma_y = R/2$ starts
highest, and not the surface. For one material this is the simple estimate that R5 is reported to use. Applying
it slice by slice to a hard layer was not found.

**Evidence.** Proved in Lean from the laws of perfect plasticity, for a first dwell that does not start in
compression and any creep law that is zero at zero stress, positive in tension and does not fall with
stress.

### 4. The strain ranges at which a layer changes sides

Results 2 and 3 together give, for the settled cycle with $Z = 1$ and dwells of any length, a slice that has
no more creep strain per cycle than the bulk up to $\Delta\varepsilon_1$ and at least as much from
$\Delta\varepsilon_2$ on:

```math
\frac{\Delta\varepsilon_1}{\varepsilon_{yB}} =
\frac{1}{m}\left(\frac{\sigma_y}{\sigma_{yB}} + \min\left(m, k^{1/n}\right)\right), \qquad
\frac{\Delta\varepsilon_2}{\varepsilon_{yB}} =
\frac{1}{m}\left(\frac{\sigma_y}{\sigma_{yB}} + \max\left(m, k^{1/n}\right)\right)
```

Here $\sigma_{yB}$ and $\varepsilon_{yB}$ are the yield stress and the yield strain of the bulk. The slice has
to be hard enough: $\sigma_y/\sigma_{yB}$ above $\max(m, k^{1/n})$ and not below
$2m - \min(m, k^{1/n})$. Between the two strain ranges the length of the dwell decides, for $n > 1$.

For the surface of a carburised layer of Type 316H, with the proof stresses of one published cast, the moduli of
the author's thesis (ratio 1.31), and the creep exponent and the slower creep of the layer from two other
sources:

| Total strain range | Surface of the layer against the bulk |
|---|---|
| Up to 0.40 % | No more creep strain, for every dwell length |
| 0.40 to 0.41 % | Depends on the dwell length |
| Above 0.41 % | At least as much creep strain, for every dwell length |

A layer with the modulus of the bulk would change at 0.48 % and 0.53 %, and the range of the moduli in the
thesis (ratios 1.12 to 1.52) moves 0.40 % to between 0.44 % and 0.35 %.

At a strain range of three bulk yield strains (0.39 %) the slices with the most creep strain lie under the
surface, if modulus and creep strength rise with the yield stress. All of this is for the settled cycle. The
first dwell is an exception: after a first loading from zero stress through the whole strain range it finds
the surface at its yield stress. For a dwell in which the bulk relaxes to 0.7 of its yield stress, the surface
then has 4.5 times the creep strain of the bulk. In a cycle about zero strain it has 2.5 times.

**Evidence.** The formula is proved in Lean. The numbers are computed from it and not tested.

## Limits

- No cyclic test data on carburised specimens were available.
- Perfect plasticity, with the proof stresses of first loading. The bulk hardens under cycling, which
  would change the strain ranges of result 4. With one hardening law, whose constants are assumed, the surface
  has the creep strain of the bulk already at 0.33 to 0.37 %.
- Creep strain, not damage. The layer is less ductile, so it can be ahead in damage while it is behind
  in creep strain.
- Results 3 and 4 are for strain control. With follow-up it is proved only that a start-of-dwell stress
  that repeats is the one above, for $\sigma_y \le R$ with $R$ taken on loading, if every dwell starts at
  the same strain of the section. The rest was computed.
- R5 was not available. Any of this may already be known.

## In this folder

This part has **48 numbered statements, all proved in Lean 4** (F0 to F9, H1 to H5b, K0 to K6a). Each depends only on Lean's three
standard axioms. Each statement with conditions on functions or for all times is applied in Lean to a
case that is written out in full.

| Path | What it is |
|---|---|
| [`part-5-cyclic-dwell.pdf`](part-5-cyclic-dwell.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part5`. `CyclicDwell`: a dwell with follow-up, a hard slice against the bulk, the rules of the cycle. `OneDwell`: where the follow-up comes from, and the complete criterion for one dwell. `PlasticCycle`: the cycle from the laws of plasticity, its steady state for creep, and where the layer is ahead or behind. `Example`: the statements applied to written-out cases |
| `numerics/` | The Python package `part5` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation, claim and module of the code: Lean, computer algebra, tests, study. `links.md` is generated |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
