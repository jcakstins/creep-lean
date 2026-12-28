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

<!-- claim: excess -->
In a dwell with elastic follow-up of a section whose slices share one strain, and in which no slice yields,
the creep strain of a slice is the sum of the follow-up strain of the section, which is the same for every
slice and proportional to the decrease of the mean stress, and the decrease of the elastic strain of the
slice. While every slice is in tension and no slice has a negative creep rate, the creep strain of a slice
exceeds the mean creep strain of the section, weighted by area and modulus, by at most the elastic strain of
the slice at the start of the dwell, for any follow-up factor. If slices also yield in the dwell, both results
hold for the sum of the creep strain and the plastic strain of the dwell.
<!-- end of claim -->

The mean stress of the section is $S$ and its mean modulus $\overline E$. The two terms of the creep strain of
slice $i$ in a dwell in which no slice yields are

```math
\varepsilon^c_i(t) = (Z-1)\,\frac{S(0) - S(t)}{\overline E} + \frac{\sigma_i(0) - \sigma_i(t)}{E_i}
```

<!-- claim: slice-factor -->
In a dwell with elastic follow-up in which the slices share one strain and no slice yields, a slice with a
positive creep rate has a follow-up factor of its own while its stress decreases. If the mean creep rate of
the section is not negative, this factor is between one and the factor $Z$ of the section for a slice whose
creep rate is at least the mean, and at least $Z$ for a slice that creeps more slowly. The stress of a slice
with a creep rate below $(1 - 1 / Z)$ times the mean increases.
<!-- end of claim -->

**Evidence.** Proved in Lean. The follow-up is derived from a structure in series.

### 2. Criterion for a strain-controlled dwell

<!-- claim: criterion -->
Let a slice and the bulk start a strain-controlled dwell in tension and follow Norton's law with a common
exponent $n > 1$, the slice with $m$ times the modulus of the bulk and a creep rate lower by a factor of $k$
at equal stress. The slice has at least the creep strain of the bulk for every dwell length if and only if it
starts with at least the creep rate and at least the elastic strain of the bulk, that is, with a stress of at
least $m$ times and at least $k^{1 / n}$ times that of the bulk. It has at most the creep strain of the bulk
for every dwell length if and only if neither its creep rate nor its elastic strain at the start exceeds that
of the bulk, that is, if it starts with a stress of at most $m$ times and at most $k^{1 / n}$ times that of
the bulk. If $m < k^{1 / n}$ and the slice starts below $k^{1 / n}$ times the stress of the bulk, its creep
rate is lower than that of the bulk up to a time that is given in closed form, and at least as high from then
on.
<!-- end of claim -->

In symbols, with $\sigma_{0,\mathrm{slice}}$ and $\sigma_{0,\mathrm{bulk}}$ for the stresses at the start of the
dwell:

```math
\text{at least the creep strain of the bulk for every dwell length} \iff
\frac{\sigma_{0,\mathrm{slice}}}{\sigma_{0,\mathrm{bulk}}} \ge \max\left(m, k^{1/n}\right)
```

```math
\text{at most the creep strain of the bulk for every dwell length} \iff
\frac{\sigma_{0,\mathrm{slice}}}{\sigma_{0,\mathrm{bulk}}} \le \min\left(m, k^{1/n}\right)
```

**Evidence.** Proved in Lean. Sufficient conditions are also proved for other creep laws in which the creep
rate depends on stress only. An internal report of 2014 states this balance in words, for the stress on loading
against the creep strength.

### 3. Steady start-of-dwell stress

<!-- claim: steady-start -->
Let a perfectly plastic slice be cycled under strain control through the elastic stress range $R$ with dwells
of one length, the first of which does not start in compression. Let its creep rate depend on stress only, be
zero at zero stress and positive in tension, and not decrease with stress, as in Norton creep. The
start-of-dwell stress of the slice then tends to the lower of its yield stress $\sigma_y$ and $R - \sigma_y$,
or to zero if this difference is negative. For $\sigma_y \ge R / 2$ it does not increase from the second dwell
on. The limit is at most $R / 2$, and equal to it only for $\sigma_y = R / 2$.
<!-- end of claim -->

In symbols:

```math
\sigma_0^\infty = \max\left(0,\ \min(\sigma_y,\ R - \sigma_y)\right)
```

For a single material this is the simple estimate that R5 is reported to use. No application of it to the
individual slices of a hardened layer was identified.

<!-- claim: repeated-start -->
If, with elastic follow-up, every dwell starts at the same strain of the section, and the start-of-dwell
stress of a perfectly plastic slice repeats from cycle to cycle with a positive inelastic strain in each
dwell, this stress is the lower of the yield stress $\sigma_y$ and $R - \sigma_y$, where $R$ is the elastic
stress range of the slice on loading.
<!-- end of claim -->

<!-- claim: below-surface -->
For Norton creep, perfect plasticity and cycles under strain control with dwells of one length, the highest
steady start-of-dwell stress of a layer of one modulus is below the surface, if the yield stress increases
continuously towards the surface from less than half the elastic stress range to more than half of it. The
same can hold for the creep strain: in a graded layer of Type 316H steel, whose modulus and creep strength are
assumed to increase linearly with the yield stress, the creep strain per steady cycle at a strain range of 3
bulk yield strains is 2.4 times that of the bulk in the slice with 1.75 times the yield stress of the bulk,
and 0.60 times at the surface, if the bulk relaxes to 0.7 of its yield stress in the dwell.
<!-- end of claim -->

**Evidence.** Proved in Lean from the laws of perfect plasticity, except the numbers of the last claim, which
are computed.

### 4. Limiting strain ranges

Results 2 and 3 are combined for the steady cycle.

<!-- claim: limits -->
Let a slice and the bulk be perfectly plastic and follow Norton's law with a common exponent $n > 1$. Let the
slice have $m$ times the modulus and $s$ times the yield stress of the bulk and a creep rate lower by a factor
of $k$ at equal stress, and let $c$ be the lower and $C$ the higher of $m$ and $k^{1 / n}$. In the steady
cycle under strain control with equal dwells, the creep strain per cycle of the slice is, for every dwell
length, at most that of the bulk up to a strain range of $(s + c) / m$ bulk yield strains if $s \ge 2 m - c$,
and at least that of the bulk from $(s + C) / m$ bulk yield strains on if $s \ge C$. Between the two strain
ranges the result depends on the dwell length if $s > C$.
<!-- end of claim -->

In symbols, with $\sigma_{yB}$ and $\varepsilon_{yB}$ for the yield stress and the yield strain of the bulk and
$\Delta\varepsilon_1$ and $\Delta\varepsilon_2$ for the two limiting strain ranges:

```math
\frac{\Delta\varepsilon_1}{\varepsilon_{yB}} =
\frac{1}{m}\left(\frac{\sigma_y}{\sigma_{yB}} + \min\left(m, k^{1/n}\right)\right), \qquad
\frac{\Delta\varepsilon_2}{\varepsilon_{yB}} =
\frac{1}{m}\left(\frac{\sigma_y}{\sigma_{yB}} + \max\left(m, k^{1/n}\right)\right)
```

For the surface of a carburised layer of Type 316H steel:

<!-- claim: limits-316h -->
Let layer and bulk be perfectly plastic and follow Norton's law with the common exponent 9.8, and let the
surface of the layer have 2.73 times the yield stress and 1.31 times the modulus of the bulk and a creep rate
lower by a factor of 22 at equal stress, as given for Type 316H steel by one published cast at 550 °C and by
the author's thesis. In the steady cycle under strain control with equal dwells, the creep strain per cycle at
the surface is then, for every dwell length, at most that of the bulk up to a strain range of 3.09 bulk yield
strains, and at least that of the bulk from 3.14 bulk yield strains on. In the first dwell it can be higher:
at a strain range of 3 bulk yield strains, and after a first loading from zero stress through the whole range,
it is 4.5 times that of the bulk if the bulk relaxes to 0.7 of its yield stress in the dwell.
<!-- end of claim -->

For this cast, with a yield strain of the bulk of 0.129 %, 3.09 and 3.14 bulk yield strains are 0.40 % and 0.41 %.

**Evidence.** The formula is proved in Lean. The numbers are computed from it and have not been compared with a
test.

## Limitations

- No cyclic test data on carburised specimens were available.
- Perfect plasticity is assumed, with the proof stresses of first loading. The bulk hardens under cycling, which
  would change the strain ranges of result 4. With one hardening law, whose constants are assumed, the creep
  strain per steady cycle at the surface equals that of the bulk already at 0.33 % and 0.37 %, for the two dwell
  lengths that were computed.
- The limiting strain ranges depend on the ratio of the moduli. Over the range given in the thesis, 1.12 to 1.52,
  the first one is between 0.44 % and 0.35 % for the cast of result 4.
- The comparisons are of creep strain and not of damage. The layer has a lower ductility, so its damage can be
  higher than that of the bulk while its creep strain is lower.
- Results 3 and 4 are for strain control, except the claim on a start-of-dwell stress that repeats. With elastic
  follow-up the convergence of the start-of-dwell stresses was only computed, and the limiting strain ranges
  do not apply.
- The layer is fully formed before the first cycle. Its growth during service is not modelled.
- R5 was not available, so any of these results may already be known.

## In this folder

The Lean library contains **48 numbered statements, all proved in Lean 4** (F0 to F9, H1 to H5b, K0 to K6a).
Each depends only on Lean's three standard axioms. Each statement with conditions on functions or for all
times is applied in Lean to a case that is written out in full.

| Path | What it is |
|---|---|
| [`part-5-cyclic-dwell.pdf`](part-5-cyclic-dwell.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part5`. `CyclicDwell`: a dwell with follow-up, the comparison of slice and bulk, the rules of the cycle. `OneDwell`: the derivation of the follow-up factor, and the criterion for one dwell. `PlasticCycle`: the cycle from the laws of plasticity, its steady state for creep, and the limiting strain ranges. `Example`: the statements applied to written-out cases |
| `numerics/` | The Python package `part5` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each result, equation, claim and module of the code: Lean, computer algebra, tests, study. `links.md` is generated |
| `claims.toml`, `claims.md` | The sentence that repeats each result, with every condition beside its Lean form. `claims.md` is generated |
| `reviews.toml` | The review of each result, sealed to its text and its Lean statement |
| `printed.md` | The paper as plain text (generated) |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
