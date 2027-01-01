# Part IX: Scatter of creep damage between casts

**Subject.** The scatter of creep damage between casts of a steel in a component under steady loads,
derived from the scatter of creep tests, with bounds for untested casts that assume no distribution,
and a comparison with tests on Type 304 stainless steel at 593 °C.

**Model.** A cast has `k` times the life and `y` times the ductility of a reference material at every
stress. Under steady loads its damage at time `T` is `D(y T / k) / y`, where `D` is the damage in the
same component made of the reference material.

## Key results

### 1. Damage between the ratios of life and ductility

If the mean damage rate at a position does not increase with time in the reference material, the
damages of two casts differ by a factor between the inverse ratio of their lives and the inverse ratio
of their ductilities.

`d ln D = -κ d ln k - (1 - κ) d ln y`, where the *weight of life* `κ` is the damage rate over the mean
damage rate so far. `κ = 1` at a constant damage rate and `κ < 1` where the damage rate is below its
mean so far, as in relaxation.

**Evidence.** Proved in Lean (G3, G4).

### 2. Scatter of the damage from the scatter of creep tests

With damage proportional to `t^κ`, the variance of `ln D` is
`κ² Var(ln k) + (1 - κ)² Var(ln y) + 2 κ (1 - κ) Cov(ln k, ln y)`.

The *redistribution time* is `t_red = σ_ref / (E v0(σ_ref))`, with the reference stress `σ_ref`, the
elastic modulus `E` and the creep rate `v0` of the reference material. If the creep and damage rates are
powers of the stress and the component is under loads alone (no thermal strains, prescribed displacements
or creep strain at time 0), the scatter at a given `t / t_red` is the same at every load level.

**Evidence.** Proved in Lean (G5, G7, G8). Computed for 18 casts of Type 304 steel: at the redistribution
time the scatter is lower than that of the life in a creep test at the bore of a tube, at a hole in a
plate and in a bar held at constant strain. In the tube and the plate, which carry a primary load, the
reduction is lost at later times. In the bar it increases.

### 3. Single strength of a cast

If the casts differ in one strength `S`, with `k = S^m` and `y = S^(m - n)` for the stress exponents `m`
of the life and `n` of the creep rate, the standard deviation of `ln D` is `|n (1 - κ) - m|` times that
of `ln S` for damage proportional to `t^κ`. It is zero at `κ = 1 - m / n`. In a bar held at constant
strain the sensitivity to strength tends to `m / (n - 1)` for `0 < m < n - 1`, against `-m` in a creep
test.

**Evidence.** Proved in Lean (H1 to H7). Measured: the ratio of the scatter of life to that of creep
rate is that of the exponents, but the ductility scatters more than the model predicts.

### 4. Untested casts without an assumed distribution

If `m` tested casts and one untested cast are exchangeable, and the mean damage rate at the positions
considered does not increase with time, the damage in any number of components made of the untested cast
exceeds the reference damage times the highest `max(1/k, 1/y)` of the tested casts with a probability of
at most `1 / (m + 1)`.

**Evidence.** Proved in Lean (A1 to A3, B1, B2, G6), and for varying loads with a trial solution
(C1 to C5) if the elastic constants do not vary with time.

### 5. Unknown dependence of creep rate and ductility

The highest failure probability over all dependences follows from one solution and is attained. For
continuous distributions a measured rank correlation `r` does not exclude it if
`2 p³ - 1 ≤ r ≤ 1 - 6 p (1 - p)`, with `p` the highest failure probability. This interval is
wide at low failure probabilities.

If creep strain and ductility are jointly lognormal, and the median of the creep strain is below the
median of the ductility, a positive correlation of their logarithms lowers the failure probability.
It is then conservative to neglect it. If the median of the creep strain is the higher one, the
correlation raises the failure probability.

**Evidence.** Proved in Lean (E1, D1 to D3 for the first paragraph, F1 and F2 for the second).

### 6. Comparison with tests

Of six comparisons four agree, some of them with little power because repeated tests scatter widely.
One, the ratio of the scatter of life to that of creep rate, was known beforehand. The comparison
with pressurised tubes fails: two of ten tubes exceed the bound derived from bars of other casts.

**Evidence.** Measured, against criteria that were written down beforehand in
`numerics/comparison-plan.md`.

## Limitations

- The two ratios of a cast are assumed to be the same at every stress. The tests support this between
  207 and 241 MPa for both ratios, and down to 69 MPa for the creep rate of three casts.
- Loads and temperature are steady, except for the bounds from a trial solution, which require elastic
  constants that do not vary with time.
- The mean damage rate at the position must not increase with time.
- With about 20 casts the bounds support a probability of 5 %, not lower ones.
- Damage is ductility exhaustion and does not affect the deformation. The material does not yield.

## In this folder

| Path | What it is |
|---|---|
| [`part-9-probabilistic-creep.pdf`](part-9-probabilistic-creep.pdf) | The paper |
| `lean/` | Definitions, theorems and proofs: the Lean library `Part9` |
| `numerics/` | The Python package `part9` in `src/`, its unit tests in `tests/`, the computer algebra in `symbolic/`, and the plan of the comparison with tests |
| `paper/` | The text in `sections/`, the numerical study `study.py` with its `results.json`, and `paper.py`, which typesets the paper |
| `statements.md` | Every numbered statement as Lean reads it (generated) |
| `links.toml` | What stands behind each result, equation and claim; `links.md` shows it |
| `reviews.toml` | Who compared each result with its Lean statement, and how |
| `faults.toml`, `readings.toml` | What readers found, and how many known faults they found |
| `printed.md` | The paper as plain text (generated) |
| `paper.toml` | Title, subject and status |

Commands are in the [README of the series](../../README.md).
