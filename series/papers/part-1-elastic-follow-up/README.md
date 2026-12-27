# Part I: Elastic follow-up and creep damage in a dwell

**Question.** How much creep damage does one dwell do when a region relaxes with elastic
follow-up?

**Model.** One dwell of length $T$ at one material point. The stress relaxes from $\sigma_0$ to
$\sigma_T$ by Norton creep with the elastic follow-up factor $Z$. Creep damage is counted by
ductility exhaustion, with a ductility that depends on strain rate and stress:

```math
\dot\sigma = -\frac{E}{Z}\,A\sigma^n, \qquad
d_c = \int_0^T \frac{\dot\varepsilon_c}{\varepsilon_f}\,dt, \qquad
\varepsilon_f = C\,\dot\varepsilon_c^{\,n_1}\,\sigma^{-m_1}
```

## Key results

### 1. The damage of a dwell follows one curve, and the curve has one maximum

With $x = \sigma_T/\sigma_0$ and $q = 1 + m_1 - n n_1$,

```math
d_c = d_\mathrm{ref}\,\Phi(x), \qquad
\Phi(x) = \left(\frac{x^{1-n}-1}{n-1}\right)^{-n_1} \int_x^1 s^{q-1}\,ds
```

The reference damage $d_\mathrm{ref}$ is the follow-up strain $Z\sigma_0/E$ divided by the ductility
at the stress $\sigma_0$ and the strain rate $Z\sigma_0/(ET)$. It does not contain the creep coefficient $A$. For
$0 < n_1 < 1$ and $m_1 \ge 0$ the damage rises to a single maximum as $A$ increases and then
falls. The maximum is at the one root $x^\ast$ between 0 and 1 of the first relation below. The second is then a bound on
the damage for any creep coefficient:

```math
x^q\left(1 - x^{n-1}\right) = n_1 (n-1) \int_x^1 s^{q-1}\,ds, \qquad
d_c \le \Phi(x^*)\,d_\mathrm{ref}
```

For $n = 8.2$, $n_1 = 0.28$ and $m_1 = 0$ the maximum is at $x^\ast = 0.45$, where $\Phi = 0.49$.

**Evidence.** Proved in Lean. The published relaxation tests cannot confirm it, because most of
their stress drop is primary creep, which this result leaves out.

### 2. Which creep law gives the most damage depends on the ductility model

Suppose that scatter from cast to cast changes $A$ and leaves the ductility constants unchanged.
With $D$ the damage rate,

```math
A\,\frac{\partial d_c}{\partial A} = T\,D(\sigma_T) - n_1\,d_c
```

A faster creep law takes the stress further along the same history, which adds the first term. It
also raises a rate-dependent ductility, which removes the second.

| Ductility model | Worst creep law |
|---|---|
| Ductility depends on strain rate, $0 < n_1 < 1$ and $m_1 \ge 0$ | The one that relaxes the stress to $x^\ast \sigma_0$: not always the fastest or the slowest |
| Ductility depends on stress only and does not rise with it, $n_1 = 0$ | The fastest |
| Damage rate depends on stress only and does not fall with it, $n_1 = 1$ | The slowest |

Constant-load tests on one cast cannot tell the three apart. The first row is therefore a property of
the ductility model and has not been shown for the steel.

**Evidence.** Proved in Lean.

### 3. A mean stress that does not relax removes the bound

If part of the mean stress is held while the equivalent stress relaxes, the ratio of the two rises,
which lowers the ductility. The bound of result 1 is then lost if $n_1 \le 1$. If $n_1 < 1$ and enough of the mean
stress is held, the fastest creep law is always the worst. For $0 < n_1 < 1$ and $m_1 \ge 0$ this
begins at one critical value of the constraint, which the exponents alone set.

**Evidence.** Proved in Lean. The critical values are computed.

### 4. When a larger follow-up factor is the conservative choice

For Norton creep with $n > 1$, no primary load and a ductility without shelves it is conservative
exactly when $n_1 \le 1 + m_1/n$. For a creep law without strain hardening and no primary load, the
damage grows at most in proportion to $Z$. A
larger factor is still the conservative choice for primary and secondary creep with strain hardening,
if there is no primary load, the secondary stress exponent is at least 1 and not above the primary
one, $n_1 \le 1$ and $m_1 \ge 0$. With a primary load, strain hardening and a rate-dependent
ductility together it can fail. For the public creep law of Type 316H the effect was below 1 % in the
cases computed.

**Evidence.** Proved in Lean, with a counterexample for the case in which it fails. The size is
computed.

## Limits

- One Norton exponent over the whole relaxation in results 1 to 3, and no primary creep.
- One material point and one dwell. The stress at the start is an input.
- The lower-shelf ductility at 550 °C has not been measured. The sizes of damage depend on it. The
  values of $x^\ast$ and $\Phi(x^\ast)$ do not.
- [Part III](../part-3-layer-damage) finds the cracking of a carburised layer insensitive to creep
  rate. If its ductility does not depend on rate, the fastest law is the worst for the layer.
- R5 and R6 were not available. The results were not found in the sources read, but any of them may
  already be known.

## In this folder

This part has **104 numbered statements, all proved in Lean 4**. Each depends only on Lean's three
standard axioms.

| Path | What it is |
|---|---|
| [`part-1-elastic-follow-up.pdf`](part-1-elastic-follow-up.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part1`. `Defs` is the model and the file to audit. The statements, by topic: `Relaxation` (A to C), `Existence` (a dwell exists, A7), `PrimaryLoad` (D), `Damage` (E), `CreepScatter`, `ScatterBand` and `ScatterShelves` (F), `StrainHardening` and the files `Hardening*` (G), `Constraint` and `ConstraintThreshold` (H), `Records` (R). `Comparison` is the comparison principle that most proofs rest on, and `Example` applies each theorem with conditions on functions or for all times to a case that is written out |
| `numerics/` | The Python package `part1` in `src/`, its unit tests in `tests/`, and the computer algebra in `symbolic/` |
| `numerics/checks/` | 288 numerical checks, one or more for each Lean statement. They share no code with the package, and the script fails if a statement has none |
| `modelling-review.md` | How each modelling choice was checked against public descriptions of R5 |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean has it (generated) |
| `links.toml`, `links.md` | What stands behind each equation, claim and function apart from the Lean statement |
| `paper.toml` | Title, question and status |

Commands are in the [README of the series](../../README.md).
