# Part V: A carburised layer under cyclic loading with dwells

**Subject.** Type 316H stainless steel boiler components of the UK's advanced gas-cooled reactors are
carburised by the coolant and are subjected to cyclic loading with dwells. This paper determines the
partition of creep strain between a fully formed carburised layer and the bulk, in one dwell and from cycle
to cycle, and the influence of elastic follow-up on it.

The paper is [`part-5-cyclic-dwell.pdf`](part-5-cyclic-dwell.pdf). This page summarises it.

**Model.** The section is a set of slices that share one strain. Each is elastic-perfectly plastic, with its
own modulus, yield stress $\sigma_y$ and creep law. The section is in series with an elastic structure, which
gives the elastic follow-up factor $Z$. It is cycled with a tensile dwell.

**Dependencies in this repository.** [Part I](../part-1-elastic-follow-up) (the dwell of a single material, the
closed form of Norton relaxation and its uniqueness, used in the proofs) and
[Part II](../part-2-two-material-creep) (parallel bars, and the material data).

## Key results

### 1. Elastic follow-up of a layered section

The mean stress of the section is $S$ and its mean modulus $\overline E$. For any creep laws, the creep
strain of slice $i$ in a dwell is

```math
\varepsilon^c_i(t) = (Z-1)\,\frac{S(0) - S(t)}{\overline E} + \frac{\sigma_i(0) - \sigma_i(t)}{E_i}
```

The first term is the same for every slice. The follow-up strain of a layer that is loaded to a higher stress
than the bulk is therefore not governed by its own stress. While every slice is in tension and none has a
negative creep rate, the creep strain of a slice exceeds the mean creep strain of the section, weighted by area
and modulus, by at most its elastic strain at the start of the dwell, $\sigma_i(0)/E_i$, for any $Z$. Each
slice relaxes with an individual follow-up factor. If slices also yield in the dwell, the formula and the bound
hold for the creep strain and the plastic strain of the dwell together.

**Evidence.** Proved in Lean. The follow-up is derived from a structure in series.

### 2. Criterion for a strain-controlled dwell

Slice and bulk follow Norton's law with one creep exponent $n > 1$ and start in tension. The slice has $m$
times the modulus of the bulk and a creep rate lower by a factor of $k$ at equal stress.

```math
\text{at least the creep strain of the bulk for every dwell length} \iff
\frac{\sigma_{0,\mathrm{slice}}}{\sigma_{0,\mathrm{bulk}}} \ge \max\left(m, k^{1/n}\right)
```

```math
\text{at most the creep strain of the bulk for every dwell length} \iff
\frac{\sigma_{0,\mathrm{slice}}}{\sigma_{0,\mathrm{bulk}}} \le \min\left(m, k^{1/n}\right)
```

The slice thus has at least the creep strain of the bulk for every dwell length if and only if it starts with
at least the creep rate and at least the elastic strain of the bulk. The initial creep rate governs short dwells
and the initial elastic strain long ones. For a start-of-dwell stress between the two limits the result depends
on the length of the dwell. For $m < k^{1/n}$ the time at which the creep rates cross is given in closed form. An
internal report of 2014 states this balance in words, for the stress on loading against the creep strength.

**Evidence.** Proved in Lean. Sufficient conditions are also proved for other creep laws.

### 3. Steady start-of-dwell stress

The strain is cycled with $Z = 1$, through the elastic stress range $R$ of the slice. The cycle returns a
slice to its yield stress only if $2\sigma_y \le R$. A slice of higher yield stress does not yield again in
tension, and its start-of-dwell stress decreases from cycle to cycle to

```math
\sigma_0^\infty = \max\left(0,\ \min(\sigma_y,\ R - \sigma_y)\right)
```

The highest steady start-of-dwell stress of any slice is $R/2$. If the yield stress increases through a layer
of uniform modulus without a discontinuity, from below $R/2$ to above it, the slice with $\sigma_y = R/2$ has the
highest start-of-dwell stress, and not the surface. For a single material this is the simple estimate that R5
is reported to use. No application of it to the individual slices of a hardened layer was identified.

**Evidence.** Proved in Lean from the laws of perfect plasticity, for a first dwell that does not start in
compression and any creep law that is zero at zero stress, positive in tension and does not decrease with
stress.

### 4. Limiting strain ranges

Results 2 and 3 are combined for the steady cycle with $Z = 1$ and dwells of any length. The creep strain per
cycle of a slice is at most that of the bulk up to $\Delta\varepsilon_1$ and at least that of the bulk from
$\Delta\varepsilon_2$ on:

```math
\frac{\Delta\varepsilon_1}{\varepsilon_{yB}} =
\frac{1}{m}\left(\frac{\sigma_y}{\sigma_{yB}} + \min\left(m, k^{1/n}\right)\right), \qquad
\frac{\Delta\varepsilon_2}{\varepsilon_{yB}} =
\frac{1}{m}\left(\frac{\sigma_y}{\sigma_{yB}} + \max\left(m, k^{1/n}\right)\right)
```

Here $\sigma_{yB}$ and $\varepsilon_{yB}$ are the yield stress and the yield strain of the bulk. The conditions
on the yield stress of the slice are that $\sigma_y/\sigma_{yB}$ is above $\max(m, k^{1/n})$ and not below
$2m - \min(m, k^{1/n})$. Between the two strain ranges the result depends on the length of the dwell, for
$n > 1$.

For the surface of a carburised layer of Type 316H at 550 °C, with the proof stresses and the creep exponent of
one published cast, and the moduli (ratio 1.31) and the creep rate factor of the author's thesis:

| Total strain range | Creep strain per steady cycle at the surface of the layer |
|---|---|
| Up to 0.40 % | At most that of the bulk, for every dwell length |
| 0.40 to 0.41 % | Dependent on the dwell length |
| Above 0.41 % | At least that of the bulk, for every dwell length |

For a layer with the modulus of the bulk the limits would be 0.48 % and 0.53 %, and the range of the moduli in
the thesis (ratios 1.12 to 1.52) moves 0.40 % to between 0.44 % and 0.35 %.

At a strain range of three bulk yield strains (0.39 %) the slices with the highest creep strain lie below the
surface, if modulus and creep strength increase with the yield stress. These results are for the steady cycle. The
first dwell is an exception: after a first loading from zero stress through the whole strain range it starts
with the surface at its yield stress. For a dwell in which the bulk relaxes to 0.7 of its yield stress, the
creep strain at the surface is then 4.5 times that of the bulk. In a cycle about zero strain it is 2.5 times.

**Evidence.** The formula is proved in Lean. The numbers are computed from it and have not been compared with a
test.

## Limitations

- No cyclic test data on carburised specimens were available.
- Perfect plasticity is assumed, with the proof stresses of first loading. The bulk hardens under cycling, which
  would change the strain ranges of result 4. With one hardening law, whose constants are assumed, the creep
  strain at the surface equals that of the bulk already at 0.33 to 0.37 %.
- The comparisons are of creep strain and not of damage. The layer has a lower ductility, so its damage can be
  higher than that of the bulk while its creep strain is lower.
- Results 3 and 4 are for strain control. With follow-up it is proved only that a start-of-dwell stress
  that repeats is the one above, for $\sigma_y \le R$ with $R$ taken on loading, if every dwell starts at
  the same strain of the section. The rest was computed.
- The layer is fully formed before the first cycle. Its growth during service is not modelled.
- R5 was not available, so any of these results may already be known.

## In this folder

The Lean library contains **48 numbered statements, all proved in Lean 4** (F0 to F9, H1 to H5b, K0 to K6a). Each depends only on Lean's three
standard axioms. Each statement with conditions on functions or for all times is applied in Lean to a
case that is written out in full.

| Path | What it is |
|---|---|
| [`part-5-cyclic-dwell.pdf`](part-5-cyclic-dwell.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part5`. `CyclicDwell`: a dwell with follow-up, the comparison of slice and bulk, the rules of the cycle. `OneDwell`: the derivation of the follow-up factor, and the criterion for one dwell. `PlasticCycle`: the cycle from the laws of plasticity, its steady state for creep, and the limiting strain ranges. `Example`: the statements applied to written-out cases |
| `numerics/` | The Python package `part5` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation, claim and module of the code: Lean, computer algebra, tests, study. `links.md` is generated |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
