# Part II: Stress redistribution in two-material creep

**Question.** How far does redistribution take the creep strain of each material from its steady
state?

**Model.** Bars in parallel share a constant load $P$ and one total strain $\varepsilon$. Bar $i$ has
its own modulus $E_i$, area fraction $\varphi_i$, stress $\sigma_i$, creep strain $c_i$, creep law
$f_i$ and fixed mismatch strain $m_i$. A carburised layer on its substrate is two such bars. A graded
layer is many.

```math
\frac{\sigma_i}{E_i} + c_i + m_i = \varepsilon, \qquad
\sum_i \varphi_i \sigma_i = P, \qquad \dot c_i = f_i(\sigma_i)
```

The creep strains are zero at the start and continuous in time, and the creep laws do not decrease with
stress.

## Key results

### 1. The creep strain of each bar stays within a fixed distance of its steady-state line

In the steady state the stresses are $\sigma_i^\ast$ and the common creep rate is $\dot\varepsilon^\ast$. Let
$q_i = (\sigma_i(0) - \sigma_i^\ast)/E_i$ be the elastic over-strain of bar $i$ at the start, with
$q_\mathrm{max}$ and $q_\mathrm{min}$ the largest and smallest of them. Then at every time $t$

```math
q_i - q_\mathrm{max} \;\le\; c_i(t) - \dot\varepsilon^* t \;\le\; q_i - q_\mathrm{min}, \qquad
\left|\sigma_i(t) - \sigma_i^*\right| \le E_i\,(q_\mathrm{max} - q_\mathrm{min})
```

This holds for any creep law in which the rate depends on stress alone and does not decrease with it, any
starting stresses and any number of bars, if a steady state exists. For the published tests on carburised
Type 316H, with layer properties inferred from those tests, the creep strain of the layer stays within
−0.05 to +0.2 % strain of its steady-state line. The cases have a layer with 2.0 and 2.7 times the
stress of the bulk after loading. With the 1.3 to 3.1 times that single specimens give, the range for the
deeper layer is −0.18 to +0.23 %.

It is a standard estimate that redistribution adds about an elastic strain. This is an exact bound of
that kind for each bar. The classical energy theorems bound the deflection of the whole body and are
tighter in some cases. For two bars the result adds little.

**Evidence.** The bounds are proved in Lean. So are the first energy theorem for bars in parallel, that
the energy of the stress difference never rises, and the algebra that says which bound is the smaller for
two bars. The second energy theorem, on the deflection, is quoted from the book and not proved. The
numbers for the tests are computed.

### 2. The single-point relaxation equation bounds each of two bars

Take two bars. Let bar 2 start above its steady-state stress $\sigma_2^\ast$. Solve the relaxation equation of one point
with the follow-up factor $Z = 1 + \varphi_2 E_2/(\varphi_1 E_1)$ and the primary stress $\sigma_2^\ast$:

```math
\dot\sigma_R = -\frac{E_2}{Z}\left[f_2(\sigma_R) - f_2(\sigma_2^*)\right], \qquad
\sigma_R(0) = \sigma_2(0)
```

Then $\sigma_2(t) \le \sigma_R(t)$ throughout, whatever the creep law of bar 1. The creep strain of bar 2
is bounded in the same way, and so is its damage if the damage rate does not fall with stress.

If bar 2 starts below $\sigma_2^\ast$ and gains load, the same equation is a lower bound and the steady
state an upper bound: $\sigma_R(t) \le \sigma_2(t) \le \sigma_2^\ast$.

**Evidence.** Proved in Lean. The solver's results meet the bounds in every computed case.

## Limits

- Constant load only. The concern with carburisation in assessment is cyclic loading, which
  [Part V](../part-5-cyclic-dwell) treats.
- Uniaxial bars, creep laws that depend on stress alone, and no cracks.
- The layers of the tests were carburised in the laboratory before loading. Most conditions were
  tested once.
- R5, R6 and several classical papers on bounds were not available. Both results may already be known.

## In this folder

This part has **60 numbered statements, all proved in Lean 4**. Each depends only on Lean's three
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
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
