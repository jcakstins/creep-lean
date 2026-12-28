# Part II: Stress redistribution in two-material creep

**Subject.** Type 316H stainless steel boiler components of the UK's advanced gas-cooled reactors acquire a carburised
layer whose creep rate is lower than that of the bulk material. Under load, creep redistributes stress between the two
until a steady state is approached. This paper bounds the deviation of the creep strain and the stress of each material
from the steady-state values during this redistribution, and for two materials also the creep damage.

The paper is [`part-2-two-material-creep.pdf`](part-2-two-material-creep.pdf). This page summarises it.

**Model.** Bars in parallel carry a constant load $P$ and have a common total strain $\varepsilon$. Bar $i$ has the
modulus $E_i$, the area fraction $\varphi_i$, the stress $\sigma_i$, the creep strain $c_i$, the creep law $f_i$ and a
constant mismatch strain $m_i$. A carburised layer and its substrate are represented by two bars, a graded layer by many.

```math
\frac{\sigma_i}{E_i} + c_i + m_i = \varepsilon, \qquad
\sum_i \varphi_i \sigma_i = P, \qquad \dot c_i = f_i(\sigma_i)
```

The creep strains are zero at the start and continuous in time, and the creep laws do not decrease with stress.

**Dependencies in this repository.** [Part I](../part-1-elastic-follow-up) (the definition of a dwell and the comparison
lemma, used in the proofs).

## Key results

### 1. Bounds on the creep strain of each bar

In the steady state the stresses are $\sigma_i^\ast$ and the common creep rate is $\dot\varepsilon^\ast$. Let
$q_i = (\sigma_i(0) - \sigma_i^\ast)/E_i$ be the elastic over-strain of bar $i$ at the start, with $q_\mathrm{max}$ and
$q_\mathrm{min}$ the largest and smallest of them. Then at every time $t$

```math
q_i - q_\mathrm{max} \;\le\; c_i(t) - \dot\varepsilon^* t \;\le\; q_i - q_\mathrm{min}, \qquad
\left|\sigma_i(t) - \sigma_i^*\right| \le E_i\,(q_\mathrm{max} - q_\mathrm{min})
```

This holds for any creep law in which the rate depends on stress alone and does not decrease with it, any initial
stresses and any number of bars, if a steady state exists. For the published tests on pre-carburised Type 316H steel, with
layer properties inferred from those tests, the creep strain of the layer remains within −0.05 to +0.2 % strain of its
steady-state line. In these cases the stress of the layer after loading is 2.0 and 2.7 times that of the bulk. For the
range of 1.3 to 3.1 times given by single specimens, the bound for the deeper layer is −0.18 to +0.23 %.

An additional creep strain of approximately one elastic strain due to redistribution is a standard estimate. The present
result is an exact bound of that kind for each bar. The classical energy theorems bound the deflection of the whole body
and are tighter in some cases. For two bars the addition to known results is small.

**Evidence.** The bounds are proved in Lean. The first energy theorem for bars in parallel, by which the energy of the
stress difference does not increase, and the algebra that identifies the smaller bound for two bars are also proved. The
second energy theorem, on the deflection, is quoted from the book and not proved. The values for the tests are computed.

### 2. Single-point relaxation equation as a bound for each of two bars

Let bar 2 of two bars start above its steady-state stress $\sigma_2^\ast$, and let $\sigma_R$ solve the relaxation
equation of a single point with the follow-up factor $Z = 1 + \varphi_2 E_2/(\varphi_1 E_1)$ and the primary stress
$\sigma_2^\ast$:

```math
\dot\sigma_R = -\frac{E_2}{Z}\left[f_2(\sigma_R) - f_2(\sigma_2^*)\right], \qquad
\sigma_R(0) = \sigma_2(0)
```

Then $\sigma_2(t) \le \sigma_R(t)$ throughout the dwell for any creep law of bar 1 that does not decrease with stress. The
creep strain of bar 2 is bounded in the same way, and so is its creep damage if the damage rate does not decrease with
stress.

If bar 2 starts below $\sigma_2^\ast$ and gains load, the same equation is a lower bound and the steady state an upper
bound: $\sigma_R(t) \le \sigma_2(t) \le \sigma_2^\ast$.

**Evidence.** Proved in Lean. The numerical solution satisfies the bounds on stress and creep strain in every computed
case.

## Limitations

- The load is constant. The concern with carburisation in assessment is cyclic loading, which is considered in
  [Part V](../part-5-cyclic-dwell).
- The bars are uniaxial, the creep laws depend on stress alone, and cracking is excluded.
- The layers of the tests were carburised in the laboratory before loading. Most conditions were tested once.
- R5, R6 and several classical papers on bounds were not consulted. Both results may already be known.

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
| `links.md` | What stands behind each result, equation and formula apart from the Lean statements (generated from `links.toml`) |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
