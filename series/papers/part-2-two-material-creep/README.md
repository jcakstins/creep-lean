# Part II: Stress redistribution in two-material creep

**Subject.** Type 316H stainless steel boiler components of the UK's advanced gas-cooled reactors acquire a carburised
layer whose creep rate is lower than that of the bulk material. Under load, creep redistributes stress between the two
until a steady state is approached. This paper is about the creep strain and the stress of each material during this
redistribution, and for two materials also the creep damage, in comparison with their steady-state values.

The paper is [`part-2-two-material-creep.pdf`](part-2-two-material-creep.pdf). This page summarises it.

**Model.** Bars in parallel carry a constant load $P$ and have a common total strain $\varepsilon$. Bar $i$
has the modulus $E_i$, the area fraction $\varphi_i$, the stress $\sigma_i$, the creep strain $c_i$, the creep
law $f_i$ and a constant mismatch strain $m_i$. A carburised layer and its substrate are represented by two
bars, a graded layer by many.

```math
\frac{\sigma_i}{E_i} + c_i + m_i = \varepsilon, \qquad
\sum_i \varphi_i \sigma_i = P, \qquad \dot c_i = f_i(\sigma_i)
```

The creep strains are zero at the start and continuous in time, and the creep laws do not decrease with stress.

**Dependencies in this repository.** [Part I](../part-1-elastic-follow-up) (the definition of a dwell and the comparison
lemma, used in the proofs).

## Key results

### 1. Bounds on the creep strain of each bar

<!-- claim: bars -->
For any number of bars in parallel under a constant load that have a steady state, with creep rates that
depend on stress alone and do not decrease with it, the creep strain of each bar deviates from that of the
steady state at every instant by at most the spread of the elastic over-strains at the start of the dwell. The
elastic over-strain of a bar is the difference between its initial and its steady-state stress, divided by its
modulus. The increase of the total strain deviates from that of the steady state by at most the same spread,
and each stress from its steady-state value by at most the product of this spread and the modulus of the bar.
<!-- end of claim -->

In the steady state the stresses are $\sigma_i^\ast$ and the common creep rate is $\dot\varepsilon^\ast$. Let
$q_i = (\sigma_i(0) - \sigma_i^\ast)/E_i$ be the elastic over-strain of bar $i$ at the start, with $q_\mathrm{max}$ and
$q_\mathrm{min}$ the largest and smallest of them. In formulas, at every time $t$,

```math
q_i - q_\mathrm{max} \;\le\; c_i(t) - \dot\varepsilon^* t \;\le\; q_i - q_\mathrm{min}, \qquad
\left|\sigma_i(t) - \sigma_i^*\right| \le E_i\,(q_\mathrm{max} - q_\mathrm{min})
```

<!-- claim: spread -->
For two bars in parallel under a constant load that have a steady state, the spread of the elastic
over-strains at the start of the dwell is the difference between the initial and the steady-state stress of
the bar that sheds stress, divided by its modulus and multiplied by its own elastic follow-up factor. For any
number of bars the spread is unchanged when a bar is divided into slices with its material and its initial
state.
<!-- end of claim -->

For the published tests on pre-carburised Type 316H steel, with strengths of the layer inferred from those tests and a
modulus of the layer 1.31 times that of the bulk (a value of the thesis), the computed creep strain of the layer
remains within −0.04 to +0.15 % strain of that of the steady state. In these cases the stress of the layer after loading
is 2.0 and 2.7 times that of the bulk. For the range of 1.3 to 3.1 times given by single specimens, the bound for the
deeper layer is −0.14 to +0.18 %. With equal moduli the first range is −0.05 to +0.19 %.

An additional creep strain of approximately one elastic strain due to redistribution is a standard estimate. The present
result is an exact bound of that kind for each bar. The classical energy theorems bound the deflection of the whole body
and are tighter in some cases. For two bars the addition to known results is small.

**Evidence.** Proved in Lean. The first energy theorem for bars in parallel, by which the energy of the
stress difference does not increase, and the algebra that identifies the smaller bound for two bars are also proved. The
second energy theorem, on the deflection, is quoted from the book and not proved. The values for the tests are computed.

### 2. Single-point relaxation equation as a bound for each of two bars

<!-- claim: single-point -->
For two bars in parallel under a constant load that have a steady state, with creep rates that depend on
stress alone and do not decrease with it, the stress and the creep strain of each bar lie between those of the
steady state and those of the single-point relaxation equation with the steady-state stress of the bar as
primary stress and its own elastic follow-up factor. The same holds for its creep damage if the damage rate
depends on stress alone and does not decrease with it. For a bar in tension throughout the dwell, the
single-point equation is conservative and the steady state non-conservative if the bar sheds stress, and the
converse holds if it gains stress.
<!-- end of claim -->

For bar 2 the single-point equation has the follow-up factor $Z = 1 + \varphi_2 E_2/(\varphi_1 E_1)$, and its solution
is $\sigma_R$:

```math
\dot\sigma_R = -\frac{E_2}{Z}\left[f_2(\sigma_R) - f_2(\sigma_2^*)\right], \qquad
\sigma_R(0) = \sigma_2(0)
```

If bar 2 starts at or above $\sigma_2^\ast$, it sheds stress, and $\sigma_2^\ast \le \sigma_2(t) \le \sigma_R(t)$
throughout the dwell. If it starts at or below $\sigma_2^\ast$, it gains stress, and
$\sigma_R(t) \le \sigma_2(t) \le \sigma_2^\ast$.

**Evidence.** Proved in Lean. The numerical solution of the two-bar model satisfies the inequalities for stress and
creep strain in every computed case.

## Limitations

- The load is constant. The concern with carburisation in assessment is cyclic loading, which is considered in
  [Part V](../part-5-cyclic-dwell).
- The bars are uniaxial, the creep laws depend on stress alone, and cracking is excluded.
- The layers of the tests were carburised in the laboratory before loading. Most conditions were tested once.
- R5, R6 and several classical papers on creeping structures were not consulted. Both results may already be known.

## In this folder

The paper has **60 numbered statements, all proved in Lean 4**. Each depends only on Lean's three
standard axioms. Each theorem with conditions on functions or for all times is applied, directly or
through another theorem, to a structure that is written out, so its conditions can hold together.

| Path | What it is |
|---|---|
| [`part-2-two-material-creep.pdf`](part-2-two-material-creep.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part2`. `TwoBar`, `Approach` and `Mirror` for two bars (R, S, N, L), `Bars` and `Energy` for any number of bars (M, U), `Graded` for a graded layer against a uniform one (G), `Example` for structures that are written out |
| `numerics/` | The Python package `part2` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | The evidence for each result, equation and formula apart from the Lean statements. `links.md` is generated |
| `claims.toml`, `claims.md` | The sentence that repeats each result, with every condition beside its Lean form. `claims.md` is generated |
| `reviews.toml` | The review of each result, sealed to its text and its Lean statement |
| `faults.toml` | What readers found wrong, with the old words and the new |
| `printed.md` | The paper as plain text (generated) |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
