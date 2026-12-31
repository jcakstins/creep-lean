# Origin of the high stress exponent in dislocation creep of steels

**Draft.** Not a paper of the series. The theorems are proved in Lean 4. Four reviewers examined earlier versions (see Corrections). The present version is under review.

## Abstract

Pressure parts of Grade 91 and Type 316H steel in high-temperature steam service are assessed with creep equations in which the minimum creep rate depends on stress with an exponent n of about 10. Dislocations that interact only through their elastic fields, with a velocity proportional to the driving force, give n = 3. This work examines which material property causes the difference.
It combines scaling theorems, which are proved in Lean 4, with published creep data and a two-dimensional dislocation simulation. No conclusion uses a stress or a temperature outside the measured range.

1. **Necessary condition.** Under the scaling conditions of Theorem 1 with a force-proportional velocity, n = 3 unless the creep rate depends on at least one material strength or length besides the elastic modulus.
2. **Test without a diffusion energy.** Let n and the apparent activation energy Q be known at two stresses and one temperature. The ratio ΔQ/Δn is then the temperature dependence θ of the controlling strength, or a lower bound of it, for four classes of mechanism (Theorem 7). The activation energy of diffusion, the exponent of the matrix and the prefactor are not needed.
3. **Grade 91 steel, 550 to 675 °C.** In pipe, tubes and plates θ is 20, 47 and 42 kJ/mol, with a 95 % range that lies above the 6 kJ/mol of the elastic modulus in each case. An athermal obstacle strength proportional to the modulus describes the data significantly worse, and so does thermally activated bypass of such obstacles. The criterion was fixed before the data for tubes and plates were evaluated.
4. **Type 316H steel, 538 to 650 °C.** The data do not separate the temperature dependence of a strength from the activation energy of the rate-controlling process.

The strength or process that causes the high θ is not identified, and the value n ≈ 10 is not predicted.

| File | Content |
|---|---|
| [`StressExponent.lean`](StressExponent.lean) | Theorems 1 to 12, each with a numerical example |
| [`plan.md`](plan.md) | Criteria P1 to P9 of the comparison with data, with the state of knowledge when each was written, and their amendments |
| [`compare.py`](compare.py) | Evaluation of the data: all tables except Table 7 |
| [`two_speeds.py`](two_speeds.py), [`two_speeds.c`](two_speeds.c) | Dislocation simulation: Table 7 |
| [`data`](data) | Measured and published values with their sources |
| [`theory.html`](theory.html) | Summary with interactive figures |

## Definitions

R is the minimum creep rate, σ the applied stress, T the absolute temperature, μ the shear modulus and R_g the gas constant. The stress exponent is n = ∂ ln R/∂ ln σ, and the apparent activation energy at constant stress is Q = R_g T² ∂ ln R/∂T. The temperature dependence of a strength s(T) is expressed by

```math
\theta = -R_g T^2\,\frac{d\ln s}{dT}
```

A value of θ = 30 kJ/mol corresponds to a decrease of s by 0.47 % per kelvin at 600 °C. The value for the shear modulus is θ_μ. *Athermal* denotes an obstacle that is not overcome with the aid of thermal activation. *Bypass* denotes thermally activated passage of an obstacle.

## Theoretical results

**Theorem 1 (general form of the creep rate).** Let R be a function of σ > 0, μ > 0, strengths τ₁, τ₂, … and lengths l₁, l₂, …, and let m be a real number. Suppose that for every c > 0

- (a) multiplication of σ and all strengths by c and of all lengths by 1/c, at constant μ, multiplies R by c^(m+2);
- (b) multiplication of σ, μ and all strengths by c, at constant lengths, multiplies R by c^m.

Then

```math
R = \frac{\sigma^{m+2}}{\mu^2}\;F\!\left(\frac{\sigma\,l_1}{\mu},\ \frac{\sigma\,l_2}{\mu},\dots,\ \frac{\sigma}{\tau_1},\ \frac{\sigma}{\tau_2},\dots\right)
```

**Corollary.** Without a strength and without a length, R = A σ^(m+2)/μ² with a constant A, so that n = m + 2.

A velocity proportional to the driving force corresponds to m = 1 and n = 3. Condition (a) is Theorem 1 of the draft [`creep-exponent`](../creep-exponent/README.md), under the conditions given there. Condition (b) is an assumption. Both exclude processes with a fixed rate, such as nucleation at a constant frequency.
The Burgers vector b is constant and is not written, so that a length l is equivalent to a strength μb/l. A single mobility is a constant factor. With separate mobilities for glide and climb, F also depends on their ratio. A thermal stress k_BT/V with an activation volume V counts as a strength.

**Theorem 2 (sensitivities).** Let R = D(T) σ^k F(σ/s₁(T), σ/s₂(T), …), where ln F is differentiable as a function of the logarithms of its arguments, and D and all s_j are differentiable and positive. Let β_j = ∂ ln F/∂ ln(σ/s_j), let θ_j belong to s_j, and let Q_D be the activation energy of D(T). Then

```math
n = k + \sum_j \beta_j,\qquad Q = Q_D + \sum_j \beta_j\,\theta_j
```

**Theorem 3 (one strength).** Under the conditions of Theorem 2 with a single strength, for every F, Q − Q_D = θ (n − k).

**Theorem 4 (several strengths).** Under the conditions of Theorem 2, let n > k and β_j ≥ 0 for all j, so that an increase of a strength never increases the creep rate. Then (Q − Q_D)/(n − k) lies between the smallest and the largest θ_j of the strengths with β_j > 0.

**Theorem 5 (bypass).** Let R = A D(T) σ^k exp(−ΔG/(R_g T)) with ΔG = ŝ(T) v g(σ/ŝ(T)), where A and v are constants, g is differentiable, and θ belongs to the strength ŝ > 0 with R_g T + θ > 0. Then, for every g,

```math
\frac{\Delta G}{R_g T} = \frac{Q - Q_D - \theta\,(n-k)}{R_g T + \theta}
```

Bypass violates the condition of Theorem 4: the creep rate increases with the thermal stress k_BT/V, so that the β_j of this strength is negative.

**Theorem 6 (stress of equal rates).** Let two creep laws have the exponents n_a ≠ n_b and the activation energies Q_a and Q_b at a stress and temperature where their rates are equal. Let both ln R be differentiable in (ln σ, T), and let the stress of equal rates be differentiable in T. This stress has θ = (Q_b − Q_a)/(n_b − n_a).

**Theorem 7 (two stresses at one temperature).** Let n₁, Q₁ belong to the stress σ₁ and n₂, Q₂ to σ₂, at the same temperature.

- (a) *One strength.* Under the conditions of Theorem 3 at both stresses, Q₂ − Q₁ = θ (n₂ − n₁).
- (b) *Bypass.* Under the conditions of Theorem 5 at both stresses, with ΔG(σ₂) ≤ ΔG(σ₁), Q₂ − Q₁ ≤ θ (n₂ − n₁).
- (c) *Two parallel power laws.* Let R be the sum of two power laws with the exponents n_a ≠ n_b and the activation energies Q_a and Q_b. Then Q₂ − Q₁ = θ (n₂ − n₁), where θ belongs to their stress of equal rates (Theorem 6).
- (d) *Several strengths.* Under the conditions of Theorem 2 at both stresses, let n₂ > n₁, and let no β_j decrease from σ₁ to σ₂. Then at least one strength whose β_j increases has θ_j ≥ (Q₂ − Q₁)/(n₂ − n₁).

**Consequence.** For n₂ > n₁, the measured ratio (Q₂ − Q₁)/(n₂ − n₁) is a lower bound of the θ concerned in each of the four classes. It contains neither Q_D nor k, A, F or g. For bypass of obstacles with θ = θ_μ, Q increases by θ_μ (n₂ − n₁) at most. A larger measured increase excludes this mechanism for the pair of stresses.

**Auxiliary results.** Theorems 8 to 11 are elementary calculus or of limited use for the data. They are included because they delimit the forms that can produce a high exponent.

- **Theorem 8 (mean exponent).** Let R/σ^k take the positive values p₁ at σ₁ and p₂ at σ₂ > σ₁ > 0, and let n exist from σ₁ to σ₂. Then n = k + ln(p₂/p₁)/ln(σ₂/σ₁) at a stress between them. This is the mean of n over ln σ. It holds for a constant exponent as well and is no evidence of a transition.
- **Theorem 9 (unbounded distribution of strengths).** Let a region of strength s creep at the rate σ^k φ(s/σ), with a density of regions proportional to s^(β−1) for all s > 0. If ∫ u^(β−1) φ(u) du over u > 0 is finite and positive, the sum of the rates is proportional to σ^(k+β).
- **Theorem 10 (parallel mechanisms).** For a sum of finitely many rates with twice differentiable logarithms, n is the mean of the individual exponents weighted by the rates, and dn/d ln σ is the weighted mean of their derivatives plus the weighted variance of the exponents.
- **Theorem 11 (two known forms).** For R ∝ (σ − s)^k with k > 0 and 0 < s < σ, n = kσ/(σ − s) decreases with stress. For R ∝ σ^k sinh(σ/s) with s > 0, n = k + (σ/s) coth(σ/s) increases with stress.
- **Theorem 12 (bounded distribution of strengths).** Let s_m be the highest strength. At 0 < σ < s_m let the volume fraction p = (σ/s_m)^β, β > 0, creep at the rate σ^k and the remainder slower by a factor S > 1, at uniform stress. Then n = k + βw with w = p(1 − 1/S)/[p(1 − 1/S) + 1/S], so that k < n < k + β. For S > 2, n ≥ k + β/2 for s_m (S − 1)^(−1/β) ≤ σ < s_m.

## Method of evaluation

**Descriptions.** All tests of one heat or product are described by four functions. The activation energy Q₀ is free in each, so that no diffusion data are used.

- (i) Constant n and Q.
- (ii) One athermal strength proportional to the modulus: ln R = −Q₀/(R_gT) + Φ(ln σ − ln μ(T)).
- (iii) One strength with a constant, free θ: ln R = −Q₀/(R_gT) + Φ(ln σ − ln s(T)). A sum of two power laws has this form exactly, with s(T) as the stress of equal rates.
- (iv) Bypass of obstacles with a strength proportional to the modulus, with k = 3, a constant free A and a free function g.

Φ and g are polynomials of the second or third degree. For each description the degree with the lower AICc is used. AICc is the Akaike information criterion with the correction for small samples; a difference above 10 is taken as clear. The 95 % range of θ follows from the increase of the sum of squares (F-test with one degree of freedom).

**Selection.** Included are heats and products with at least 13 tests between 500 and 850 °C whose test temperatures share a range of stress with a neighbouring one. For Grade 91 this excludes 500 °C, where all tests lie above the stresses at 550 and 575 °C, and one test at 700 °C.

**Grade 91 data.** The minimum creep rates were read from Fig. 15 of the source [7]. The pipe is one heat. The tubes and plates comprise several heats that the figure does not distinguish. For tubes and plates only the filled markers were read (575, 625 and 675 °C), as fixed in P9. The reading error is about 3 % of the rate, small compared with the scatter of the tests.

## Results for Grade 91 steel and austenitic steels

**Table 1. Four descriptions with a free activation energy.** Difference in AICc from the best description, θ of description (iii) in kJ/mol with its 95 % range, and θ_μ. For heat HEDL2990 the lowest and the highest temperature are also omitted in turn.

<!-- curves -->
| Heat or product | T, °C | Tests | (i) | (ii) | (iii) | (iv) | θ in (iii) | 95 % range of θ | θ_μ |
|---|---|---|---|---|---|---|---|---|---|
| Grade 91, pipe | 550 to 650 | 33 | 80 | 9 | 0 | 22 | 20 | 13 to 26 | 5.9 |
| Grade 91, tube | 575 to 675 | 77 | 82 | 59 | 0 | 73 | 47 | 40 to 55 | 6.0 |
| Grade 91, plate | 575 to 625 | 29 | 23 | 12 | 0 | 16 | 42 | 27 to 57 | 5.9 |
| 316H, heat 55320, ref. 16 | 566 to 760 | 13 | 0 | 3 | 8 | 4 | - | not bounded | 4.6 |
| 316H, heat HEDL2990, ref. 16 | 538 to 760 | 39 | 27 | 11 | 0 | 26 | 24 | 14 to 31 | 4.4 |
| 316H, heat HEDL2990, ref. 16 | 593 to 760 | 30 | 35 | 0 | 2 | 8 | 7 | -11 to 21 | 4.8 |
| 316H, heat HEDL2990, ref. 16 | 538 to 649 | 32 | 1 | 3 | 0 | 10 | 22 | 8 to 38 | 4.1 |
| 316H, heat USS 373, ref. 16 | 593 to 816 | 16 | 0 | 4 | 9 | 4 | - | not bounded | 5.4 |
| A709, heat 58776, ref. 2 | 600 to 800 | 22 | 4 | 0 | 1 | 1 | 34 | -30 to 41 | 5.4 |
| 316H, heat C, ref. 39 | 550 to 650 | 32 | 0 | 3 | 5 | 3 | - | not bounded | 4.1 |
<!-- end of curves -->

**Table 2. θ of Grade 91 for subsets of the test temperatures,** in kJ/mol.

<!-- subsets -->
| Product | T, °C | Tests | θ | 95 % range of θ |
|---|---|---|---|---|
| pipe | 575, 625 | 12 | 24 | 9 to 36 |
| pipe | 550, 600, 650 | 21 | 20 | 8 to 29 |
| pipe | 550, 575, 600 | 19 | 32 | 18 to 41 |
| pipe | 600, 625, 650 | 21 | 20 | 9 to 31 |
| tube | 575, 625 | 72 | 51 | 43 to 59 |
| tube | 575, 675 | 35 | 44 | 25 to 52 |
<!-- end of subsets -->

- **Grade 91.** Description (iii) is the best for all three products. The 95 % range of θ lies above θ_μ in each, and also in each subset of Table 2. The strength, or the stress of equal rates of two parallel mechanisms, therefore decreases with temperature considerably faster than the modulus between 550 and 675 °C.
- **Excluded for Grade 91, within the four descriptions.** Constant n and Q, an athermal strength proportional to the modulus, and bypass of such obstacles. The difference in AICc between (ii) and (iii) is 9 for the pipe and more than 10 for tubes and plates.
- **Status of the evidence.** The result for the pipe was seen before criterion P9 was written and is exploratory. The results for tubes and plates are the test. The source is the same.
- **Magnitude.** The ranges of θ of the pipe and of the tubes do not overlap. No common value is given for the steel. The effect of the different heats and temperatures is not known.
- **Austenitic steels.** For four of the five heats θ is not bounded or its range includes θ_μ. For heat HEDL2990 the range lies above θ_μ, but not if the tests at 538 °C are omitted. These data do not determine whether a strength or the rate-controlling process has the high temperature dependence.

**Table 3. Exponents and activation energies in two ranges of stress.** Energies in kJ/mol. The fifth column is the ratio of Theorem 7. The values of Grade 91 are calculated from the fits of the source at 70 and 160 MPa, where tests at 600 °C exist, and are not independent of Table 1. The last column is the error of criterion P5.

<!-- ranges -->
| Material | T, °C | n and Q, lower range | n and Q, upper range | (Q₂ − Q₁)/(n₂ − n₁) | θ_μ | Error of P5 |
|---|---|---|---|---|---|---|
| 1.25Cr-0.5Mo steel | 510 to 620 | 4, 420 | 10, 670 | 42 | 5 | -109 |
| 316H, Kloc | 650 to 750 | 1, 140 | 7, 420 | 47 | 5 | +70 |
| P91, Kloc | 650 | 1, 133 | 12, 537 | 37 | 7 | +54 |
| Grade 91 tube, NIMS | 600 | 5.53, 528 | 13.6, 760 | 29 | 6 | -156 |
| Grade 91 plate, NIMS | 600 | 5.62, 520 | 11.5, 661 | 24 | 6 | -142 |
| Grade 91 pipe, NIMS | 600 | 7.16, 596 | 15.1, 730 | 17 | 6 | -180 |
| CrMnFeCoNi, Cao | 500 to 600 | 5.5, 268 | 11.4, 380 | 19 | - | +57 |
<!-- end of ranges -->

In all seven rows the range with the higher exponent has the higher activation energy, and the ratio exceeds θ_μ in the six rows of steels. The sources give no standard errors for n and Q, so that Table 3 supports Table 1 but is no separate proof. In P91 of Kloc, Q varies between 375 and 644 kJ/mol within the upper range, and its mean is used.

## Type 316H steel: dependence on the activation energy of diffusion

For each heat, n and Q are evaluated at the centre of the stress range common to two neighbouring test temperatures, from a power law at each temperature. Q is a finite difference over 50 to 56 K. Two further pairs with standard errors above 1 in n or 80 kJ/mol in Q are excluded.

**Table 4. Exponent, activation energy and θ = (Q − Q_D)/(n − 3) with Q_D = 280 kJ/mol [5].** The last column is the activation energy that the rate-controlling process requires if the strength is athermal and proportional to the modulus.

<!-- pairs -->
| Heat | T, °C | Common stress range, MPa | n | Q, kJ/mol | θ, kJ/mol | θ_μ, kJ/mol | Q_D required if θ = θ_μ, kJ/mol |
|---|---|---|---|---|---|---|---|
| HEDL2990, ref. 16 | 538 and 593 | 239 to 372 | 10.1 ± 0.5 | 502 ± 23 | 31 ± 4 | 3.7 | 476 ± 23 |
| HEDL2990, ref. 16 | 593 and 649 | 214 to 331 | 10.3 ± 0.3 | 477 ± 16 | 27 ± 2 | 4.3 | 445 ± 16 |
| C, ref. 39 | 550 and 600 | 216 to 300 | 10.7 ± 0.9 | 557 ± 41 | 36 ± 7 | 3.8 | 528 ± 41 |
| C, ref. 39 | 600 and 650 | 157 to 216 | 10.3 ± 0.6 | 515 ± 38 | 32 ± 6 | 4.4 | 483 ± 38 |
<!-- end of pairs -->

<!-- choices -->
With θ = θ_μ, one activation energy of 464 ± 12 kJ/mol is compatible with all pairs (χ² test, p = 0.23). For k between 2 and 4.5 and Q_D between 250 and 320 kJ/mol, θ lies between 19 and 50 kJ/mol.
<!-- end of choices -->

Within the forms of Theorems 3 to 5, three explanations are compatible with Table 4:

1. a strength with θ of about 30 kJ/mol, if the rate is controlled by self-diffusion with 280 kJ/mol;
2. an athermal strength proportional to the modulus, if the rate-controlling process has an activation energy of about 460 kJ/mol, for instance motion of jogged screw dislocations or drag of solutes;
3. bypass of obstacles proportional to the modulus.

<!-- activated -->
Example: ΔG = 155 kJ/mol · (ŝ/ŝ₀)(1 − σ/ŝ), with ŝ proportional to the modulus and ŝ = ŝ₀ = 850 MPa at 621 °C, gives n = 10.4, Q = 471 kJ/mol and (Q − 280)/(n − 3) = 26 kJ/mol at 300 MPa, although θ of this strength is only 4.3 kJ/mol.
<!-- end of activated -->

Two mechanisms with different diffusion coefficients, and strengths that depend on stress or time, are further possibilities. Theorem 7 discriminates between the first explanation and the other two if n varies with stress at constant temperature. In the present tests of Type 316H this variation is not significant (P1).

## Type 304 steel at 593 °C: variation of the exponent with stress

**Table 5. Exponents of four casts,** as received, between neighbouring measured stresses. The negative value is within the scatter of the tests.

<!-- low -->
| Cast | n between neighbouring stresses |
|---|---|
| 414 | 8.9 (117 to 207 MPa); 15.1 (207 to 241 MPa) |
| 796 | 3.1 (69 to 83 MPa); 10.3 (83 to 207 MPa); 1.0 (207 to 241 MPa) |
| 807 | 5.4 (69 to 110 MPa); 12.8 (110 to 207 MPa); 13.1 (207 to 241 MPa) |
| 845 | −9.9 (97 to 110 MPa); 13.2 (110 to 207 MPa); 18.5 (207 to 241 MPa) |
<!-- end of low -->

**Table 6. Exponents in three intervals of stress,** with one exponent for all casts and a separate rate level for each cast and condition. The first two rows contain as-received material only. ± denotes one standard error.

<!-- intervals -->
| Stress, MPa | Casts and conditions | Tests | n |
|---|---|---|---|
| 69 to 117 | 4 | 9 | 3.9 ± 2.1 |
| highest slow stress (83 to 117) to 207 | 3 | 7 | 11.5 ± 1.2 |
| 207 to 241 | 33 | 77 | 12.0 ± 0.9 |
| last minus first interval | | | 8.1 ± 2.2 (p = 0.01) |
<!-- end of intervals -->

The exponent is lower at 69 to 117 MPa than at 207 to 241 MPa. This comparison was made after the data had been seen. It rests on 9 tests at low stress, mainly on cast 807. An exponent measured at 207 to 241 MPa is therefore not confirmed for 69 to 117 MPa. The data do not show whether the exponent approaches a limit at either end.

## Dislocation simulation with an athermal strength

**Model.** Straight edge dislocations of both signs in a periodic cell interact elastically, glide, climb, multiply and annihilate, as in the draft `creep-exponent`. The mobility for glide and climb is reduced by a factor S as long as the magnitude of the total driving force per unit length does not exceed b s. All lengths scale with 1/σ, so that R/σ³ depends on σ/s and S only.

**Table 7. Simulated creep rate, in units of the simulation, and exponent between neighbouring stresses.** Mean of 32 simulations. ± denotes one standard error.

<!-- two speeds -->
| σ/s | S = 100: R/σ³ | n | S = 1000: R/σ³ | n | S = 3000: R/σ³ | n |
|---|---|---|---|---|---|---|
| 0.3 | 0.0065 |  | 0.00062 |  | 0.00022 |  |
| 0.4 | 0.0069 | 3.2 ± 0.1 | 0.00070 | 3.4 ± 0.1 | 0.00023 | 3.1 ± 0.1 |
| 0.5 | 0.010 | 4.9 ± 0.2 | 0.0012 | 5.3 ± 0.3 | 0.00035 | 4.9 ± 0.2 |
| 0.55 | 0.017 | 7.9 ± 0.7 | 0.0017 | 6.8 ± 0.8 | 0.00054 | 7.6 ± 0.7 |
| 0.6 | 0.034 | 11.3 ± 0.7 | 0.0037 | 12.1 ± 0.8 | 0.0012 | 12.1 ± 0.9 |
| 0.65 | 0.072 | 12.3 ± 0.8 | 0.012 | 17.2 ± 0.8 | 0.0037 | 17.3 ± 1.1 |
| 0.7 | 0.19 | 16.1 ± 0.9 | 0.054 | 23.8 ± 0.8 | 0.019 | 24.9 ± 1.2 |
| 0.75 | 0.30 | 9.7 ± 0.8 | 0.17 | 20.1 ± 1.8 | 0.11 | 28.7 ± 1.8 |
| 0.8 | 0.43 | 8.5 ± 0.5 | 0.38 | 15.0 ± 2.0 | 0.33 | 19.9 ± 2.1 |
| 0.9 | 0.52 | 4.6 ± 0.1 | 0.52 | 5.6 ± 0.4 | 0.51 | 6.7 ± 0.7 |
| 1 | 0.57 | 3.9 ± 0.1 | 0.57 | 4.0 ± 0.1 | 0.58 | 4.2 ± 0.1 |
| 1.25 | 0.65 | 3.6 ± 0.1 | 0.65 | 3.6 ± 0.0 | 0.65 | 3.5 ± 0.0 |
| 2 | 0.70 | 3.2 ± 0.0 | 0.70 | 3.2 ± 0.0 | 0.70 | 3.2 ± 0.0 |
| mean n, σ/s from 0.5 to 0.8 |  | 10.9 |  | 15.3 |  | 17.6 |
| mean n, σ/s from 0.3 to 1 |  | 6.7 |  | 8.7 |  | 9.6 |
<!-- end of two speeds -->

A single athermal strength gives n between 3 and 3.5 at both ends of the range and a maximum of 16 to 29 between σ/s = 0.65 and 0.8. The mean exponent over a factor of 3.3 in stress is 7 to 10, similar to the values for the casts in Table 5. The simulation shows that one strength is sufficient for a high exponent. It does not show that this is the mechanism in steel. The reduced mobility is prescribed and not derived.

**Table 8. Exponent of Theorem 12 with k = 3 and β = 7,** a distribution of strengths. This distribution has not been measured in steel. The data for Type 304 do not discriminate between a single strength and a distribution.

<!-- spread -->
| | σ = 0.1 s_m | σ = 0.2 s_m | σ = 0.3 s_m | σ = 0.4 s_m | σ = 0.5 s_m | σ = 0.7 s_m | σ = 1 s_m | mean of n from s_m/3.5 to s_m |
|---|---|---|---|---|---|---|---|---|
| S = 100 | 3.0 | 3.0 | 3.1 | 4.0 | 6.1 | 9.2 | 9.9 | 6.7 |
| S = 1000 | 3.0 | 3.1 | 4.3 | 7.3 | 9.2 | 9.9 | 10.0 | 8.4 |
| S = 10000 | 3.0 | 3.8 | 7.8 | 9.6 | 9.9 | 10.0 | 10.0 | 9.6 |
<!-- end of spread -->

## Outcome of the criteria

**Table 9. Criteria of [`plan.md`](plan.md).** P2, P3a and P8 require extrapolation and were withdrawn after review; P2 and P8 had failed before. P6 and P7 were written with knowledge of at least one result.

<!-- verdict -->
| Rule | Criterion | Result | Verdict |
|---|---|---|---|
| **P1** | Sign of dn/d ln σ within groups of tests at one temperature | Positive in 12 of 23 groups (p = 0.50). Weighted mean of (dn/d ln σ)/(n − 2): 0.49 ± 0.18, χ² per degree of freedom 2.6 | undecided |
| **P2** | Rate at 69 to 117 MPa from tests at 207 and 241 MPa | All three laws failed the criterion | withdrawn: extrapolation in stress |
| **P3a** | Q at n = 3 equal to that of self-diffusion | - | withdrawn: extrapolation in n |
| **P3b** | θ from creep and θ of the tensile strength agree within a factor of 2 | Ratios 4.2, 2.1, 4.4, 2.5 | fails |
| **P4** | The stress range with the higher n has the higher Q | 7 of 7 materials (p = 0.008); 4 of 4 sources (p = 0.06) | passes; not significant if each source is counted once |
| **P5** | Theorem 3 predicts Q of the lower range. Median error below 60 kJ/mol | 109 kJ/mol; 142 for the 5 materials with n ≥ 3 in both ranges | fails |
| **P6** | θ exceeds 3 θ_μ in Type 316H | 6.3 to 9.5 θ_μ. This result had been seen before the rule was written | satisfied, not an independent test |
| **P7** | Thermally activated obstacle: A independent of temperature within 3 standard errors | The two values of each heat differ by 1.3 (HEDL2990) and 1.3 (heat C) standard errors | not excluded |
| **P8** | Rate at the tensile strength equal to that of γ-iron | The rule failed | withdrawn: extrapolation in stress and temperature |
| **P9** | Lower limit of the 95 % range of θ above θ_μ in Grade 91 tubes and plates, with a free activation energy | tubes: 40 to 55 kJ/mol, θ_μ = 6.0 kJ/mol; plates: 25 to 57 kJ/mol, θ_μ = 5.9 kJ/mol | passes |
<!-- end of verdict -->

## Implications for assessment

- **Temperature extrapolation in Grade 91.** Because Q increases with stress, one activation energy does not describe creep at 70 MPa and at 160 MPa. A parametric equation with a single activation energy is not supported by these data between 550 and 675 °C.
- **Stress extrapolation in Type 304.** An exponent from tests above 200 MPa is not confirmed at 69 to 117 MPa.

## Limitations

- **Identity of the strength.** Candidates for a strength with θ of 20 to 50 kJ/mol are solute atmospheres that evaporate, precipitates that dissolve or coarsen, and the dislocation substructure. None was tested. The strengths of Theorems 2 to 7 depend on temperature only. If the microstructure at the minimum creep rate also depends on time, as in tempered martensite during long tests, θ contains the kinetics of this change.
- **Two mechanisms.** In Grade 91, description (iii) does not distinguish one strength from two parallel power laws.
- **Local theorem, finite range.** The theorems hold at one temperature. The evaluation assumes a constant θ and Q₀ over 50 to 100 K.
- **Value of n.** The value of about 10 is not derived.
- **Diffusion data.** Q_D = 280 kJ/mol in Table 4 is taken from a compilation. The temperature range of the original measurements was not verified. Tables 1 to 3 do not depend on it.
- **Other mechanisms at low stress.** The low-stress tests of the 316H steel of Kloc in Table 3 are partly primary creep, and both values n = 1 come from this author.
- **Units.** The data set lists the rates of references 35, 39 and 48 in % per hour. They agree with other tests only if they are read in 1/s, which is assumed. n, Q and θ are not affected. The original papers were not consulted.
- **Errors.** Standard errors and 95 % ranges are derived from the scatter of the tests, which are treated as independent. In tubes and plates several tests belong to the same heat, and differences between heats are not separated. Errors of the test temperature are not included.

## Relation to published work

The search comprised about 20 queries. Absence from the results does not establish novelty.

- **Known.** The cubic law [1]; the association of high n with high Q, and the explanation of most of the excess Q in 25Cr-35Ni steels by a friction stress that decreases with temperature [2]; relations with a threshold stress and the modulus from which a line between Q and n follows in one step [3]; the reduction of Q by normalisation with the tensile
  strength [4]; the slope of the boundary between two mechanisms, Theorem 6 [5]; the attribution of the excess Q in Type 316H to solutes, mainly molybdenum [6]; a threshold stress in Grade 91 that decreases strongly with temperature between 600 and 700 °C, and by which Q is reduced from 510 to 225 kJ/mol [8]. That threshold stress was obtained by extrapolation to a creep rate of zero and is not used here.
- **Not found.** Theorem 3 for an arbitrary F, Theorem 4, Theorem 7 as a test that does not need the activation energy of diffusion, its application to Grade 91, and the simulation.

## References

1. J. Weertman, J. Appl. Phys. 28 (1957) 362; M. Zaiser, S. Sandfeld, 2014, https://arxiv.org/abs/1404.0230
2. Y. Kondo, T. Matsuo, R. Tanaka, Tetsu-to-Hagané 71 (1985) 1002, https://doi.org/10.2355/tetsutohagane1955.71.8_1002
3. D. C. Dunand, A. M. Jansen, Acta Mater. 45 (1997) 4569, https://dunand.northwestern.edu/pdf/Dunand1997b.pdf
4. M. Whittaker, M. Evans, B. Wilshire, Mater. Sci. Eng. A 552 (2012) 145, https://doi.org/10.1016/j.msea.2012.05.023
5. H. J. Frost, M. F. Ashby, Deformation-Mechanism Maps, 1982, Table 8.1 (modulus and self-diffusion), https://defmech.engineering.dartmouth.edu
6. R. Sandström, Basic Modeling and Theory of Creep of Metallic Materials, 2024, https://doi.org/10.1007/978-3-031-49507-6
7. K. Kimura et al., Sci. Technol. Adv. Mater. Meth. 5 (2025), Fig. 15 and Table 9, https://mdr.nims.go.jp/filesets/cfcc2ec3-714f-4812-b293-52aa37b176a3/download
8. G. Potirniche et al., Final Report NEUP 09-835, University of Idaho, Section 2, https://www.osti.gov/servlets/purl/1110643

**Data.** Types 316H and A709: data set https://doi.org/10.24435/materialscloud:99-xr (CC BY 4.0), restricted to uniaxial tests of austenitic steels with a reported minimum creep rate; its reference 16 is https://doi.org/10.2172/711239. Tests listed twice are counted once. Type 304: `series/papers/part-9-probabilistic-creep/numerics/src/part9/steel.py`.
Tensile strength in P3b: ORNL-5285, equation 19, an equation for Type 316 in general and not for the two heats. Grade 91: `data/grade91.csv` (read from the figure) and `data/nims.csv` (fits of the source). Table 3: `data/literature.csv`.

**Published values not used in Table 3.** Types 304 and 316 fitted by ORNL (one Q by construction); 316H and 2.25Cr-1.6W steel with ranges of n and Q that the source does not pair; Type 316 at 600 to 800 °C, zirconium alloys, Pb, Mg, Zn and Ni (ranges separated by temperature or phase); P91 of 1997 (no n; Q decreases from 850 to 350 kJ/mol between 100 and 400 MPa, contrary to P4);
five further high-entropy alloys (values from a review, two of them with one Q for both ranges); hardmetals (Q after normalisation by the modulus); copper (no n at high stress); aluminium with Al₂O₃ particles (n not given for each stress).

## Corrections

**Before the first review.** A thermally activated obstacle was first proposed as the explanation of the high exponent; it failed P2. An agreement of the exponent calculated from the creep law of γ-iron with one cast was a coincidence (P8). 32 tests that the data set contains twice had been counted twice.

**First review** (two reviewers, theorems and data). No theorem was refuted, and all numbers were reproduced. Corrected were:

1. the exclusion of obstacles proportional to the modulus, stated without the condition that thermal activation does not contribute;
2. the application of Theorem 9 to regions with a constant reduction of the rate, for which its integral diverges;
3. a pair of temperatures without a common stress range, on which the exclusion of bypass had rested;
4. further extrapolations: the comparison with γ-iron, the activation energy of the Type 304 casts, Q at n = 3, and the prediction of slow tests from fast tests; a statement on molybdenum is withdrawn with them;
5. the outcome of P3, P4 and P6, reported too favourably;
6. the normalisation of the modulus (1810 K), and the unit of the rates of reference 35.

**Second review** (two other reviewers). No theorem was refuted. Corrected were:

7. the conclusion that the high exponent describes a transition between two regimes. It had been inferred from the rise of R/σ³, which only restates the mean exponent. It is withdrawn;
8. the conclusion on Type 316H, which holds only for the assumed activation energy of diffusion. A rate-controlling process with about 460 kJ/mol had not been named. Theorem 7, the free activation energy in Tables 1 and 2, and P9 replace this conclusion;
9. the values of θ of Grade 91 at the intersection of the two fits of the source. The source divides its data at 50 % of the 0.2 % proof stress, so that one fit was used outside its range. The evaluation at 200 MPa was also outside the tests of plate and pipe at 600 °C;
10. the statement that a single strength gives a narrower transition than that of the Type 304 casts;
11. missing conditions: β_j ≥ 0 and its violation by bypass, m = 1, σ < s_m in Theorem 12, an error-free curve in Theorem 8;
12. the description of all criteria as written in advance, although P6 and P7 had been tried on one case.


