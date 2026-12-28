# Part I: Elastic follow-up and creep damage in a dwell

**Subject.** Creep damage of one stress relaxation dwell for a region that relaxes with elastic follow-up, and
the choice of creep law within a scatter band and of follow-up factor.

The paper is [`part-1-elastic-follow-up.pdf`](part-1-elastic-follow-up.pdf). This page summarises it.

**Model.** One dwell of length $T$ is considered at one material point. The stress relaxes from $\sigma_0$ to
$\sigma_T$ by Norton creep with an exponent $n > 1$ and the elastic follow-up factor $Z$. Creep damage is evaluated by ductility
exhaustion, with a ductility that depends on strain rate and stress:

```math
\dot\sigma = -\frac{E}{Z}\,A\sigma^n, \qquad
d_c = \int_0^T \frac{\dot\varepsilon_c}{\varepsilon_f}\,dt, \qquad
\varepsilon_f = C\,\dot\varepsilon_c^{\,n_1}\,\sigma^{-m_1}
```

**Dependencies in this repository.** None.

## Key results

### 1. Master curve and maximum of the dwell damage

<!-- claim: master-curve -->
For Norton creep without a primary load and a power-law ductility without shelves, the damage of a dwell is
the product of a reference damage, which contains no creep coefficient, and a single curve of the relaxation
ratio. If also $0 < n_1 < 1$ and $m_1 \ge 0$, the curve has one maximum, and for every creep coefficient the
damage does not exceed this maximum times the reference damage.
<!-- end of claim -->

With $x = \sigma_T/\sigma_0$ and $q = 1 + m_1 - n n_1$,

```math
d_c = d_\mathrm{ref}\,\Phi(x), \qquad
\Phi(x) = \left(\frac{x^{1-n}-1}{n-1}\right)^{-n_1} \int_x^1 s^{q-1}\,ds
```

The reference damage $d_\mathrm{ref}$ is the follow-up strain $Z\sigma_0/E$ divided by the ductility at the
stress $\sigma_0$ and the strain rate $Z\sigma_0/(ET)$. The maximum is at the only root $x^\ast$ between 0 and
1 of

```math
x^q\left(1 - x^{n-1}\right) = n_1 (n-1) \int_x^1 s^{q-1}\,ds
```

For $n = 8.2$, $n_1 = 0.28$ and $m_1 = 0$ it is at $x^\ast = 0.45$, where $\Phi = 0.49$.

<!-- claim: bound -->
For Norton creep without a primary load, and for a power-law ductility between constant shelves with
$0 < n_1 < 1$ and $m_1 \ge 0$, the damage of a dwell is bounded before a creep coefficient is selected.
<!-- end of claim -->

**Evidence.** Proved in Lean. The values of $x^\ast$ and $\Phi(x^\ast)$ are computed. The published relaxation
tests do not confirm the result, because primary creep, which is not included in it, contributes to their
stress drop.

### 2. Conservative creep law for three types of ductility model

<!-- claim: conservative-law -->
For creep without strain hardening and without a primary load, and if only the creep coefficient scatters, the
creep law that is conservative depends on the ductility model. For a ductility that depends on stress only,
the highest creep rate is conservative. For a damage rate that depends on stress only and does not decrease
with it, as in a time-fraction rule, the lowest creep rate is conservative. For Norton creep and a power-law
ductility without shelves, with $0 < n_1 < 1$ and $m_1 \ge 0$, neither is conservative in every case.
<!-- end of claim -->

<!-- claim: one-cast -->
Under Norton creep, tests on one cast cannot distinguish these cases.
<!-- end of claim -->

In an assessment:

<!-- claim: law-on-a-shelf -->
If the ductility depends on stress only, or is on the same constant shelf throughout the dwell for every creep
law of the band, the highest creep rate is the conservative one in a band that is obtained by scaling of one
creep law without strain hardening, with or without a primary load.
<!-- end of claim -->

<!-- claim: law-in-transition -->
For Norton creep without a primary load and a power-law ductility without shelves, with $0 < n_1 < 1$ and
$m_1 \ge 0$, and if only the creep coefficient scatters, the highest creep rate of a band is conservative only
if it leaves the stress at the end of the dwell at or above $x^\ast \sigma_0$. Otherwise the conservative law
is the one that relaxes the stress to $x^\ast \sigma_0$, or, if every law of the band relaxes the stress
further, the one with the lowest creep rate. With a primary load this rule does not apply.
<!-- end of claim -->

**Evidence.** Proved in Lean, except the last sentence on a primary load, which rests on a computed case. The
scatter between casts is assumed to change the creep coefficient $A$ and to leave the ductility constants
unchanged.

### 3. Effect of a non-relaxing mean stress

<!-- claim: mean-stress -->
If a tensile part of the mean stress is held constant during a dwell of Norton creep without a primary load,
and the power-law ductility, without shelves, has a multiaxial factor that is exponential in the ratio of mean
to equivalent stress, the damage has no bound with respect to the creep coefficient for $n_1 \le 1$. For
$n_1 < 1$ the highest creep rate is conservative at and above a specified value of the held part.
<!-- end of claim -->

**Evidence.** Proved in Lean. The critical values are computed.

### 4. Conditions for a conservative follow-up factor

<!-- claim: follow-up -->
For Norton creep and a power-law ductility with constant shelves or of the R5 form, a larger follow-up factor
is conservative, with or without a primary load, if $n_1 \le 1 + m_1 / n$. For a ductility without shelves and
without a primary load it is conservative for $n > 1$ if and only if this condition holds.
<!-- end of claim -->

The R5 form is $\max(C\dot\varepsilon_c^{n_1}\sigma^{-m_1}, \min(\varepsilon_L, C_2\sigma^{-m_2}))$ with $C_2 > 0$ and
$m_2 \ge 0$, as quoted from R5 in public notes.

<!-- claim: in-proportion -->
For a creep law without strain hardening, and without a primary load, the damage of a dwell increases at most
in proportion to the follow-up factor.
<!-- end of claim -->

<!-- claim: strain-hardening -->
For creep at the larger of a primary rate $A \sigma^n / e^m$, with $e$ the creep strain and $m \ge 0$, and a
secondary rate $B \sigma^k$, and no primary load, a larger follow-up factor is conservative if $1 \le k \le n$
and the power-law ductility has constant shelves, $n_1 \le 1$ and $m_1 \ge 0$. With a primary load it is
conservative if the ductility depends on stress only and does not increase with it.
<!-- end of claim -->

<!-- claim: counterexample -->
With a primary load, strain hardening and a ductility that depends on strain rate in combination, a larger
follow-up factor can be non-conservative.
<!-- end of claim -->

For the public creep law of Type 316H steel this effect was below 1 % in the cases computed.

**Evidence.** Proved in Lean, with a counterexample for a primary load, strain hardening and a rate-dependent
ductility in combination. The magnitude of the effect for Type 316H steel is computed.

## Limitations

- One Norton exponent is assumed over the entire relaxation in results 1 to 3, and primary creep is not included.
- One material point and one dwell are considered. The start-of-dwell stress is an input.
- The lower-shelf ductility at 550 °C has not been measured. The values of damage depend on it. The values of
  $x^\ast$ and $\Phi(x^\ast)$ do not.
- In [Part III](../part-3-layer-damage) the cracking of a carburised layer was found to be insensitive to
  creep rate, which is the case of a ductility on a shelf.
- R5 and R6 were not available. Two results are known: the highest creep rate is conservative for a constant
  ductility, and the lowest one for a time-fraction rule. The others were not found in the sources consulted,
  but any of them may already be known.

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
| `claims.toml`, `claims.md` | The sentence that repeats each result, with every condition beside its Lean form. `claims.md` is generated |
| `reviews.toml` | The review of each result, sealed to its text and its Lean statement |
| `faults.toml` | What readers found wrong, with the old words and the new |
| `printed.md` | The paper as plain text (generated) |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
