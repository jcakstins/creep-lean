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

### 2. A criterion for one strain-controlled dwell

A slice has the modulus of the bulk and creeps $k$ times more slowly, with the creep exponent $n$. Both
start in tension. The slice has at least the creep strain of the bulk for every dwell length if

```math
\frac{\sigma_{0,\mathrm{slice}}}{\sigma_{0,\mathrm{bulk}}} \ge k^{1/n}
```

The slice may also be stiffer than the bulk, by up to the factor $k^{1/n}$. It has at most the creep
strain of the bulk if it starts no higher. For a slice with the modulus of the bulk, the answer between
the two depends on the length of the dwell, and the time at which the creep rates cross has a closed
form. An internal report of 2014 states this balance in words.

**Evidence.** Proved in Lean.

### 3. The dwells of a hard slice start lower each cycle

The strain is cycled through the elastic stress range $R$ with $Z = 1$. The cycle returns a slice to its
yield stress only if $2\sigma_y \le R$. A harder slice does not yield again in tension, so the cycle does
not bring it back to its yield stress. Its start-of-dwell stress falls from cycle to cycle to

```math
\sigma_0^\infty = \max\left(0,\ \min(\sigma_y,\ R - \sigma_y)\right)
```

The highest start-of-dwell stress that any slice can keep is $R/2$. If the yield stress rises through
the layer without a jump, from below $R/2$ to above it, the slice with $\sigma_y = R/2$ starts highest,
and not the surface. For one material this is the simple estimate that R5 is reported to use. Applying
it slice by slice to a hard layer was not found.

**Evidence.** Proved in Lean from the laws of perfect plasticity, for a first dwell that does not start in
compression and any creep law that is zero at zero stress, positive in tension and does not fall with
stress.

### 4. What this gives for carburised Type 316H

With the proof stresses of one published cast, and the creep exponent and the slower creep of the layer
from two other sources, and the modulus of the bulk taken for the layer as well, for the creep strain per
cycle at the surface of the layer:

| Total strain range | Surface of the layer against the bulk |
|---|---|
| Up to 0.48 % | No more creep strain, for every dwell length |
| 0.48 to 0.53 % | Depends on the dwell length |
| Above 0.53 % | At least as much creep strain, for every dwell length |

If the yield stress rises without a jump, the slice with the highest start-of-dwell stress lies under
the surface below a strain range of 0.71 %. A layer that is 1.31 times as stiff as the bulk, as in the
author's thesis, moves 0.48 % and 0.53 % to 0.40 % and 0.41 %.
All of this is for the settled cycle. The first dwells are an exception. At a strain range of three bulk
yield strains the first one finds the surface at its yield stress. For a dwell in which the bulk relaxes
to 0.7 of its yield stress, the surface then has 5.8 times the creep strain of the bulk.

**Evidence.** Computed from results 2 and 3. Not tested.

## Limits

- No cyclic test data on carburised specimens were available.
- Perfect plasticity, with the proof stresses of first loading. The bulk hardens under cycling, which
  would change the strain ranges of result 4.
- Creep strain, not damage. The layer is less ductile, so it can be ahead in damage while it is behind
  in creep strain.
- Results 3 and 4 are for strain control. With follow-up it is proved only that a start-of-dwell stress
  that repeats is the one above, for $\sigma_y \le R$ with $R$ taken on loading, if every dwell starts at
  the same strain of the section. The rest was computed.
- R5 was not available. Any of this may already be known.

## In this folder

This part has **44 numbered statements, all proved in Lean 4** (F0 to F9, H1 to H4e, K0 to K6). Each depends only on Lean's three
standard axioms. Each statement with conditions on functions or for all times is applied in Lean to a
case that is written out in full.

| Path | What it is |
|---|---|
| [`part-5-cyclic-dwell.pdf`](part-5-cyclic-dwell.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part5`. `CyclicDwell`: a dwell with follow-up, a hard slice against the bulk, the rules of the cycle. `OneDwell`: where the follow-up comes from, and the comparison in one dwell completed. `PlasticCycle`: the cycle from the laws of plasticity, its steady state for creep, and where the layer is ahead or behind. `Example`: the statements applied to written-out cases |
| `numerics/` | The Python package `part5` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation, claim and module of the code: Lean, computer algebra, tests, study. `links.md` is generated |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
