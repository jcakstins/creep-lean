# Part I: Elastic follow-up and creep damage in a dwell

**Subject.** Creep damage of one stress relaxation dwell for a region that relaxes with elastic follow-up, and
the choice of creep law within a scatter band and of follow-up factor that is conservative.

The paper is [`part-1-elastic-follow-up.pdf`](part-1-elastic-follow-up.pdf). This page summarises it.

**Model.** One dwell of length $T$ is considered at one material point. The stress relaxes from $\sigma_0$ to
$\sigma_T$ by Norton creep with the elastic follow-up factor $Z$. Creep damage is evaluated by ductility
exhaustion, with a ductility that depends on strain rate and stress:

```math
\dot\sigma = -\frac{E}{Z}\,A\sigma^n, \qquad
d_c = \int_0^T \frac{\dot\varepsilon_c}{\varepsilon_f}\,dt, \qquad
\varepsilon_f = C\,\dot\varepsilon_c^{\,n_1}\,\sigma^{-m_1}
```

**Dependencies in this repository.** None.

## Key results

### 1. Master curve and maximum of the dwell damage

With $x = \sigma_T/\sigma_0$ and $q = 1 + m_1 - n n_1$,

```math
d_c = d_\mathrm{ref}\,\Phi(x), \qquad
\Phi(x) = \left(\frac{x^{1-n}-1}{n-1}\right)^{-n_1} \int_x^1 s^{q-1}\,ds
```

The reference damage $d_\mathrm{ref}$ is the follow-up strain $Z\sigma_0/E$ divided by the ductility at the
stress $\sigma_0$ and the strain rate $Z\sigma_0/(ET)$. It does not contain the creep coefficient $A$. For
$0 < n_1 < 1$ and $m_1 \ge 0$ the damage increases to a single maximum as $A$ increases and then decreases.
The maximum is at the only root $x^\ast$ between 0 and 1 of the first relation below. The second relation is
then a bound on the damage for any creep coefficient:

```math
x^q\left(1 - x^{n-1}\right) = n_1 (n-1) \int_x^1 s^{q-1}\,ds, \qquad
d_c \le \Phi(x^*)\,d_\mathrm{ref}
```

For $n = 8.2$, $n_1 = 0.28$ and $m_1 = 0$ the maximum is at $x^\ast = 0.45$, where $\Phi = 0.49$.

**Evidence.** Proved in Lean. The result cannot be confirmed by the published relaxation tests, because most of their
stress drop is due to primary creep, which is not included in it.

### 2. Conservative creep law for three types of ductility model

The scatter between casts is assumed to change $A$ and to leave the ductility constants unchanged. With $D$
the damage rate,

```math
A\,\frac{\partial d_c}{\partial A} = T\,D(\sigma_T) - n_1\,d_c
```

A higher creep rate advances the stress further along the same history, which adds the first term. It also increases a
rate-dependent ductility, which removes the second.

| Ductility model | Creep law with the greatest damage |
|---|---|
| Ductility depends on strain rate, $0 < n_1 < 1$ and $m_1 \ge 0$ | The law that relaxes the stress to $x^\ast \sigma_0$, which is not always that with the highest or the lowest creep rate |
| Ductility depends on stress only and does not increase with it, $n_1 = 0$ | Highest creep rate |
| Damage rate depends on stress only and does not decrease with it, $n_1 = 1$ | Lowest creep rate |

Constant-load tests on one cast cannot distinguish the three cases. The first row is therefore a property of
the ductility model and has not been demonstrated for the steel.

**Evidence.** Proved in Lean.

### 3. Effect of a non-relaxing mean stress

If part of the mean stress is held constant while the equivalent stress relaxes, the ratio of the two
increases, which reduces the ductility. For a multiaxial ductility factor that is exponential in this ratio,
the bound of result 1 is then lost if $n_1 \le 1$. If $n_1 < 1$ and a sufficient part of the mean stress is
held, the highest creep rate always gives the greatest damage. For $0 < n_1 < 1$ and $m_1 \ge 0$ this applies
from one critical value of the constraint, which depends on the exponents only.

**Evidence.** Proved in Lean. The critical values are computed.

### 4. Conditions for a conservative follow-up factor

For Norton creep with $n > 1$, no primary load and a ductility without shelves, a larger follow-up factor is
conservative exactly when $n_1 \le 1 + m_1/n$. For a creep law without strain hardening and no primary load,
the damage increases at most in proportion to $Z$. A larger factor is also conservative for primary and
secondary creep with strain hardening, if there is no primary load, the secondary stress exponent is at least
1 and does not exceed the primary one, $n_1 \le 1$ and $m_1 \ge 0$, for a ductility with constant shelves. For
a primary load, strain hardening and a rate-dependent ductility in combination it can be non-conservative. For
the public creep law of Type 316H steel the effect was below 1 % in the cases computed.

**Evidence.** Proved in Lean, with a counterexample for the combination in which the rule does not hold. The
magnitude of the effect is computed.

## Limitations

- One Norton exponent is assumed over the entire relaxation in results 1 to 3, and primary creep is not included.
- One material point and one dwell are considered. The start-of-dwell stress is an input.
- The lower-shelf ductility at 550 °C has not been measured. The values of damage depend on it. The values of
  $x^\ast$ and $\Phi(x^\ast)$ do not.
- In [Part III](../part-3-layer-damage) the cracking of a carburised layer was found to be insensitive to
  creep rate. If the ductility of the layer does not depend on strain rate and does not increase with stress,
  the highest creep rate gives the greatest damage in the layer.
- R5 and R6 were not available. The results were not found in the sources consulted, but any of them may
  already be known.

## In this folder

The paper has **104 numbered statements, all proved in Lean 4**. Each depends only on the three standard axioms of Lean.

| Path | What it is |
|---|---|
| [`part-1-elastic-follow-up.pdf`](part-1-elastic-follow-up.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part1`. `Defs` is the model and the file to audit. The statements, by topic: `Relaxation` (A to C), `Existence` (a dwell exists, A7), `PrimaryLoad` (D), `Damage` (E), `CreepScatter`, `ScatterBand` and `ScatterShelves` (F), `StrainHardening` and the files `Hardening*` (G), `Constraint` and `ConstraintThreshold` (H), `Records` (R). `Comparison` is the comparison principle used in most proofs, and `Example` applies each theorem with conditions on functions or for all times to a case that is written out |
| `numerics/` | The Python package `part1` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `numerics/checks/` | 288 numerical checks, one or more for each Lean statement. They share no code with the package, and the script fails if a statement has none |
| `modelling-review.md` | How each modelling choice was checked against public descriptions of R5 |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | The evidence for each equation, claim and function apart from the Lean statement |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
