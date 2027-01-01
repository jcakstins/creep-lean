# Tests for the origin of the high stress exponent in dislocation creep of steels

**Draft.** Not a paper of the series. The theorems are proved in Lean 4. Six independent reviewers examined successive versions. Their findings are listed in [`corrections.md`](corrections.md).

## Abstract

Pressure parts of Grade 91 and Type 316H steel in high-temperature steam service are assessed with creep equations in which the minimum creep rate depends on stress with an exponent n of about 10. Dislocations that interact only through their elastic fields, with a velocity proportional to the driving force, give n = 3. This work examines which material property causes the difference.
It combines scaling theorems, which are proved in Lean 4, with published creep data and a two-dimensional dislocation simulation. No conclusion uses a stress or a temperature outside the measured range.

1. **Necessary condition.** Under the scaling conditions of Theorem 1 with a force-proportional velocity, n = 3 unless the creep rate depends on at least one material strength or length besides the elastic modulus.
2. **Test without a diffusion energy.** Let n and the apparent activation energy Q be known at two stresses and one temperature. Under the conditions of Theorem 7, the ratio ΔQ/Δn is the temperature dependence θ of a strength or of the stress of equal rates of two mechanisms, or a lower bound of it. The activation energy of diffusion, the exponent of the matrix and the prefactor are not needed. If the strength decreases with the duration of the test, the ratio is not bounded by θ.
3. **Grade 91 steel, tubes from 575 to 675 °C and plates at 575 and 625 °C.** Within the forms examined, a single obstacle strength that is proportional to the modulus and constant during the test does not describe the minimum creep rates. This holds for an athermal strength and for thermally activated bypass whose activation free energy does not increase with stress. Three of the forms examined remain compatible with the data:
   a strength that depends on temperature only, with θ of 47 kJ/mol in tubes and 42 kJ/mol in plates, compared with 6 kJ/mol for the modulus; two parallel power laws; and a strength that is proportional to the modulus and decreases with the duration of the test. For one pipe, evaluated at 550 to 650 °C, the last form is the best of these, and the value of θ depends on the tests at 600 °C.
4. **Type 316H steel, 538 to 650 °C.** The data do not separate the temperature dependence of a strength from the activation energy of the rate-controlling process.

The strength or process that causes the large ratio ΔQ/Δn is not identified, and the value n ≈ 10 is not predicted.

| File | Content |
|---|---|
| [`StressExponent.lean`](StressExponent.lean) | Theorems 1 to 12, each with a numerical example |
| [`plan.md`](plan.md) | Criteria P1 to P9 of the comparison with data, with the state of knowledge when each was written, and their amendments |
| [`compare.py`](compare.py) | Evaluation of the data: all tables except Table 8 |
| [`two_speeds.py`](two_speeds.py), [`two_speeds.c`](two_speeds.c) | Dislocation simulation: Table 8 |
| [`data`](data) | Measured and published values with their sources |
| [`theory.html`](theory.html), [`theory.py`](theory.py) | Summary with interactive figures, and the program that inserts the data |
| [`corrections.md`](corrections.md) | Errors found in the reviews, and their correction |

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

- (e) *Strength that decreases with the duration of the test.* Let ln R = ln D(T) + k ln σ + Φ(ln σ − ln s), where ln s = ln s₀(T) + H(ln R + Q_c/(R_g T)), and let θ belong to s₀. The duration of a test is taken as inversely proportional to R, and Q_c is the activation energy of the change of the microstructure. Let β = Φ′ and η = H′ at the stress considered, and let n₀ = k + β and Q₀ = Q_D + βθ. Let R be a differentiable solution of this equation, let Φ, H, ln D and ln s₀ be differentiable, and let β ≥ 0 and η ≥ 0, so that the strength does not increase with the duration. Then (1 + βη) n = n₀ and (1 + βη)(Q − Q_c) = Q₀ − Q_c.
  If β is the same at both stresses and n₀ > 0, Q₂ − Q₁ = (Q₀ − Q_c)/n₀ · (n₂ − n₁).

n₀ and Q₀ are the exponent and the activation energy at constant microstructure, that is, for constant H.

**Consequence.** Let n₂ > n₁. In the classes (a) to (d), under the conditions stated for each, the measured ratio (Q₂ − Q₁)/(n₂ − n₁) is equal to θ or a lower bound of θ of a strength or, in (c), of the stress of equal rates. It contains neither Q_D nor k, A, F or g.
For bypass of obstacles with θ = θ_μ and ΔG(σ₂) ≤ ΔG(σ₁), Q increases by θ_μ (n₂ − n₁) at most. In class (e) the ratio is not bounded by θ. The example in Lean has θ = 6 kJ/mol and a ratio of 30 kJ/mol.

**Auxiliary results.** Theorems 8 to 11 are elementary calculus or of limited use for the data. They are included because they delimit the forms that can produce a high exponent.

- **Theorem 8 (mean exponent).** Let R/σ^k take the positive values p₁ at σ₁ and p₂ at σ₂ > σ₁ > 0, and let n exist from σ₁ to σ₂. Then n = k + ln(p₂/p₁)/ln(σ₂/σ₁) at a stress between them. This is the mean of n over ln σ. It holds for a constant exponent as well and is no evidence of a transition.
- **Theorem 9 (unbounded distribution of strengths).** Let a region of strength s creep at the rate σ^k φ(s/σ), with a density of regions proportional to s^(β−1) for all s > 0. If ∫ u^(β−1) φ(u) du over u > 0 is finite and positive, the sum of the rates is proportional to σ^(k+β).
- **Theorem 10 (parallel mechanisms).** For a sum of finitely many rates with twice differentiable logarithms, n is the mean of the individual exponents weighted by the rates, and dn/d ln σ is the weighted mean of their derivatives plus the weighted variance of the exponents.
- **Theorem 11 (two known forms).** For R ∝ (σ − s)^k with k > 0 and 0 < s < σ, n = kσ/(σ − s) decreases with stress. For R ∝ σ^k sinh(σ/s) with s > 0, n = k + (σ/s) coth(σ/s) increases with stress.
- **Theorem 12 (bounded distribution of strengths).** Let s_m be the highest strength. At 0 < σ < s_m let the volume fraction p = (σ/s_m)^β, β > 0, creep at the rate σ^k and the remainder slower by a factor S > 1, at uniform stress. Then n = k + βw with w = p(1 − 1/S)/[p(1 − 1/S) + 1/S], so that k < n < k + β. For S > 2, n ≥ k + β/2 for s_m (S − 1)^(−1/β) ≤ σ < s_m.

## Method of evaluation

**Descriptions.** All tests of one heat or product are described by four functions. The constant Q′, an activation energy at constant ratio of stress and strength, is free in each, so that no diffusion data are used.

- (i) Constant n and Q.
- (ii) One athermal strength proportional to the modulus: ln R = −Q′/(R_gT) + Φ(ln σ − ln μ(T)).
- (iii) One strength with a constant, free θ: ln R = −Q′/(R_gT) + Φ(ln σ − ln s(T)). A sum of two power laws has this form exactly, with s(T) as the stress of equal rates.
- (iv) Bypass of obstacles with a strength proportional to the modulus: ln R = c − Q′/(R_gT) + k ln σ − ΔG/(R_gT) with ΔG = μ(T) g(σ/μ(T)), a free k ≥ 0, a constant c, and a free function g that does not increase with stress within the data. Since μ(T) is linear in T, the constant term of g is not independent of c and Q′.

Φ and g are polynomials of the second or third degree. For each description the degree with the lower AICc is used. AICc is the Akaike information criterion with the correction for small samples; a difference above 10 is taken as clear. The 95 % range of θ follows from the increase of the sum of squares (F-test with one degree of freedom).

For Grade 91 a fifth description is added, because the source [7] attributes the behaviour at low stress to a change of the microstructure that is controlled by diffusion:

- (v) One strength proportional to the modulus that decreases with the duration of the test. This is class (e) of Theorem 7 with constant n₀ and ln s = ln μ(T) − a ln(1 + K exp(−Q_c/(R_gT))/R) + constant, where a ≥ 0 and K > 0 are constants. The activation energy at constant stress and microstructure is Q₀ = Q′ + n₀ θ_μ.

**Selection.** Included are heats and products with at least 13 tests between 500 and 850 °C whose test temperatures share a range of stress with a neighbouring one. For Grade 91 this excludes 500 °C, where the tests of each product lie above those at the next temperature evaluated. The only test of the pipe at 700 °C and the only test of the tubes at 725 °C are included in separate evaluations (Table 2).

**Grade 91 data.** The minimum creep rates were read from Fig. 15 of the source [7]. The pipe is one heat. The tubes and plates comprise several heats that the figure does not distinguish. For tubes only the filled markers at 575, 625, 675 and 725 °C were read, and for plates those at 575 and 625 °C. The open markers of these products at the other temperatures were not read. P9 prescribes the third degree for Φ, whereas Table 1 uses the degree with the lower AICc; the range of θ of the plates therefore differs slightly. All plates tested at 625 °C belong to the two stronger of four heats [7]. The reading error is about 3 % of the rate, small compared with the scatter of the tests.

## Results for Grade 91 steel and austenitic steels

**Table 1. Four descriptions with a free activation energy.** Difference in AICc from the best description, θ of description (iii) in kJ/mol with its 95 % range, and θ_μ. For heat HEDL2990 the lowest and the highest temperature are also omitted in turn.

<!-- curves -->
| Heat or product | T, °C | Tests | (i) | (ii) | (iii) | (iv) | θ in (iii) | 95 % range of θ | θ_μ |
|---|---|---|---|---|---|---|---|---|---|
| Grade 91, pipe | 550 to 650 | 33 | 80 | 9 | 0 | 18 | 20 | 13 to 26 | 5.9 |
| Grade 91, tube | 575 to 675 | 77 | 82 | 59 | 0 | 68 | 47 | 40 to 55 | 6.0 |
| Grade 91, plate | 575 to 625 | 29 | 23 | 12 | 0 | 19 | 42 | 27 to 57 | 5.9 |
| 316H, heat 55320, ref. 16 | 566 to 760 | 13 | 0 | 3 | 8 | 11 | - | not bounded | 4.6 |
| 316H, heat HEDL2990, ref. 16 | 538 to 760 | 39 | 27 | 11 | 0 | 18 | 24 | 14 to 31 | 4.4 |
| 316H, heat HEDL2990, ref. 16 | 593 to 760 | 30 | 35 | 0 | 2 | 5 | 7 | -11 to 21 | 4.8 |
| 316H, heat HEDL2990, ref. 16 | 538 to 649 | 32 | 1 | 3 | 0 | 6 | 22 | 8 to 38 | 4.1 |
| 316H, heat USS 373, ref. 16 | 593 to 816 | 16 | 0 | 4 | 9 | 9 | - | not bounded | 5.4 |
| A709, heat 58776, ref. 2 | 600 to 850 | 24 | 10 | 1 | 0 | 7 | - | not bounded | 5.6 |
| 316H, heat C, ref. 39 | 550 to 650 | 32 | 0 | 3 | 5 | 6 | - | not bounded | 4.1 |
<!-- end of curves -->

**Table 2. Grade 91: evaluation without the tests at one temperature,** and with the single test at a higher temperature. Energies in kJ/mol. Plates were evaluated at two temperatures only.

<!-- subsets -->
| Product | Tests | Number | AICc of (ii) minus (iii) | θ | 95 % range of θ |
|---|---|---|---|---|---|
| pipe | without 550 °C | 26 | +9 | 21 | 13 to 28 |
| pipe | without 575 °C | 28 | +7 | 20 | 12 to 27 |
| pipe | without 600 °C | 26 | -2 | 13 | 1 to 22 |
| pipe | without 625 °C | 26 | +4 | 20 | 10 to 28 |
| pipe | without 650 °C | 26 | +8 | 26 | 17 to 32 |
| pipe | with the single test at 700 °C | 34 | +5 | 17 | 9 to 24 |
| tube | without 575 °C | 47 | +7 | 49 | 30 to 66 |
| tube | without 625 °C | 35 | +5 | 44 | 25 to 52 |
| tube | without 675 °C | 72 | +43 | 51 | 43 to 59 |
| tube | with the single test at 725 °C | 78 | +43 | 41 | 34 to 49 |
<!-- end of subsets -->

**Table 3. Grade 91: activation energies required by descriptions (iii) and (v),** in kJ/mol.

<!-- remaining -->
| Product | Q_D of (iii) for k = 3, with 95 % range | AICc of (v) minus (iii) | n₀ in (v) | Q₀ in (v) | Q_c in (v) | (Q₀ − Q_c)/n₀ | Q_D of (v) for k = 3 |
|---|---|---|---|---|---|---|---|
| pipe | 490 (440 to 560) | -11 | 17 | 779 | 417 | 22 | 700 |
| tube | 375 (335 to 410) | +0 | 12 | 819 | 228 | 47 | 763 |
| plate | 340 (275 to 415) | +4 | 11 | 669 | 220 | 41 | 622 |
<!-- end of remaining -->

- **Excluded for tubes and plates, within the forms considered:** constant n and Q (i), a single athermal strength proportional to the modulus (ii), and bypass of such obstacles with an activation free energy that does not increase with stress (iv). Each has an AICc at least 12 above that of (iii).
- **Strength that depends on temperature only.** In description (iii) the 95 % range of θ lies above θ_μ for tubes and plates. For tubes this also holds if any one of the three temperatures is omitted, although the difference in AICc between (ii) and (iii) is then only 5 to 7 without 575 or 625 °C. In this description the strength, or the stress of equal rates of two parallel mechanisms, decreases with temperature considerably faster than the modulus.
- **Strength that decreases with the duration of the test.** Description (v) is equivalent to (iii) for tubes, slightly worse for plates and better for the pipe. For the pipe the difference exceeds 10. Its ratio (Q₀ − Q_c)/n₀ is close to the θ of description (iii): by Theorem 7 (a) and (e), both are the same ratio ΔQ/Δn. The minimum creep rates of tubes and plates do not separate the two descriptions.
- **Pipe.** The evidence is weaker. The difference between (ii) and (iii) is below 10. Without the 7 tests at 600 °C, θ_μ lies within the 95 % range and (ii) is the better description.
- **Activation energy.** For k = 3, descriptions (iii) and (v) both require a rate-controlling process with Q_D above the 251 kJ/mol of self-diffusion in ferrite [5]. A high θ alone therefore does not explain the activation energy of Grade 91.
- **Status of P9.** P9 was written before the individual tests of tubes and plates were read. Values of 43 and 39 kJ/mol, obtained from the fits of the source to the same tests, were known at that time. P9 is therefore not a blind test. The result for the pipe had been seen before.
- **Magnitude.** The ranges of θ of pipe and tubes do not overlap. No common value is given for the steel.
- **Austenitic steels.** For four of the five heats θ is not bounded or its range includes θ_μ. For heat HEDL2990 the range lies above θ_μ, but not if the tests at 538 °C are omitted. These data do not determine whether a strength or the rate-controlling process has the high temperature dependence.

**Influence of the heats.** <!-- heats -->
If the heats tested at 575 °C were stronger than those tested at 625 °C by 10 %, θ would be overestimated by 12 kJ/mol. For the lower limits of θ in Table 1 to result from θ_μ, the difference would have to be 31 % for the tubes and 18 % for the plates.
<!-- end of heats -->
All plates tested at 625 °C belong to the two stronger heats, so that this effect reduces rather than increases the θ of the plates.

**Table 4. Exponents and activation energies in two ranges of stress.** Energies in kJ/mol. The fifth column is the ratio of Theorem 7. The values of Grade 91 are calculated from the fits of the source at 70 and 160 MPa, where tests at 600 °C exist, and are not independent of Table 1. The last column is the error of criterion P5.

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

In all seven rows the range with the higher exponent has the higher activation energy, and the ratio exceeds θ_μ in the six rows of steels. The sources give no standard errors for n and Q, and in three rows the values of a range were determined over 100 to 110 K and not at one temperature, as Theorem 7 requires. In the fits of Grade 91, Q decreases slightly with stress within each range, which is a property of the Larson-Miller form; the positive ratio results from the different constants of the two fits. Table 4 is therefore an indication and no separate proof. In P91 of Kloc, Q varies between 375 and 644 kJ/mol within the upper range, and its mean is used.

## Type 316H steel: dependence on the activation energy of diffusion

For each heat with a designation, n and Q are evaluated at the centre of the stress range common to two neighbouring test temperatures, from a power law at each temperature. Q is a finite difference over 25 to 56 K. Each temperature has at least three stresses that span a factor of 1.25, and the temperatures differ by at least 20 K. Pairs with standard errors above 1 in n or 80 kJ/mol in Q are excluded, two each for Type 316H and alloy A709. The errors of θ include the correlation between n and Q.

**Table 5. Exponent, activation energy and θ = (Q − Q_D)/(n − 3) with Q_D = 280 kJ/mol [5].** The last column is the activation energy that the rate-controlling process requires if the strength is athermal and proportional to the modulus.

<!-- pairs -->
| Heat | T, °C | Common stress range, MPa | n | Q, kJ/mol | θ, kJ/mol | θ_μ, kJ/mol | Q_D required if θ = θ_μ, kJ/mol |
|---|---|---|---|---|---|---|---|
| 316H, heat HEDL2990, ref. 16 | 538 and 593 | 239 to 372 | 10.1 ± 0.5 | 502 ± 23 | 31 ± 3 | 3.7 | 476 ± 22 |
| 316H, heat HEDL2990, ref. 16 | 593 and 649 | 214 to 331 | 10.3 ± 0.3 | 477 ± 16 | 27 ± 2 | 4.3 | 445 ± 16 |
| 316H, heat C, ref. 39 | 550 and 600 | 216 to 300 | 10.7 ± 0.9 | 557 ± 41 | 36 ± 5 | 3.8 | 528 ± 39 |
| 316H, heat C, ref. 39 | 600 and 650 | 157 to 216 | 10.3 ± 0.6 | 515 ± 38 | 32 ± 4 | 4.4 | 483 ± 37 |
| A709, heat 58776, ref. 2 | 650 and 675 | 155 to 175 | 4.6 ± 0.8 | 378 ± 52 | 60 ± 28 | 4.9 | 370 ± 49 |
| A709, heat 58776, ref. 2 | 675 and 700 | 140 to 175 | 6.0 ± 0.5 | 493 ± 54 | 71 ± 16 | 5.2 | 477 ± 53 |
<!-- end of pairs -->

<!-- choices -->
With θ = θ_μ, one activation energy of 464 ± 12 kJ/mol is compatible with all pairs of Type 316H (χ² test, p = 0.20). For k between 2 and 4.5 and Q_D between 250 and 320 kJ/mol, θ lies between 19 and 50 kJ/mol.
<!-- end of choices -->

In alloy A709, n is lower and the errors of θ are larger. Within the forms of Theorems 3 to 5, three explanations are compatible with the pairs of Type 316H:

1. a strength with θ of about 30 kJ/mol, if the rate is controlled by self-diffusion with 280 kJ/mol;
2. an athermal strength proportional to the modulus, if the rate-controlling process has an activation energy of about 460 kJ/mol, for instance motion of jogged screw dislocations or drag of solutes;
3. bypass of obstacles proportional to the modulus. The pairs of Table 5 do not exclude it (P7). For heat HEDL2990 the range of 538 to 760 °C is unfavourable to it (Table 1).

<!-- activated -->
Example: ΔG = 155 kJ/mol · (ŝ/ŝ₀)(1 − σ/ŝ), with ŝ proportional to the modulus and ŝ = ŝ₀ = 850 MPa at 621 °C, gives n = 10.4, Q = 471 kJ/mol and (Q − 280)/(n − 3) = 26 kJ/mol at 300 MPa, although θ of this strength is only 4.3 kJ/mol.
<!-- end of activated -->

Two mechanisms with different diffusion coefficients, and strengths that depend on stress or time, are further possibilities. Theorem 7 discriminates between the first explanation and the other two if n varies with stress at constant temperature. In the present tests of Type 316H this variation is small. The only heat for which it gives a bounded θ is HEDL2990, and that value depends on the tests at 538 °C (Table 1).

## Type 304 steel at 593 °C: variation of the exponent with stress

**Table 6. Exponents of four casts,** as received, between neighbouring measured stresses. The negative value is within the scatter of the tests.

<!-- low -->
| Cast | n between neighbouring stresses |
|---|---|
| 414 | 8.9 (117 to 207 MPa); 15.1 (207 to 241 MPa) |
| 796 | 3.1 (69 to 83 MPa); 10.3 (83 to 207 MPa); 1.0 (207 to 241 MPa) |
| 807 | 5.4 (69 to 110 MPa); 12.8 (110 to 207 MPa); 13.1 (207 to 241 MPa) |
| 845 | −9.9 (97 to 110 MPa); 13.2 (110 to 207 MPa); 18.5 (207 to 241 MPa) |
<!-- end of low -->

**Table 7. Exponents in three intervals of stress,** with one exponent for all casts and a separate rate level for each cast and condition. The first two rows contain as-received material only. ± denotes one standard error.

<!-- intervals -->
| Stress, MPa | Casts and conditions | Tests | n |
|---|---|---|---|
| 69 to 117 | 4 | 9 | 3.9 ± 2.1 |
| highest slow stress (83 to 117) to 207 | 4 | 10 | 11.0 ± 0.7 |
| 207 to 241 | 33 | 77 | 12.0 ± 0.9 |
| 207 to 241, as received only | 16 | 36 | 13.8 ± 1.4 |
| 207 to 241, as received, the same four casts only | 4 | 9 | 11.1 ± 3.5 |
| 207 to 241, minus 69 to 117 | | | 8.1 ± 2.2 (p = 0.01) |
| 207 to 241, as received only, minus 69 to 117 | | | 9.9 ± 2.5 (p < 0.01) |
| 207 to 241, as received, the same four casts only, minus 69 to 117 | | | 7.1 ± 4.1 (p = 0.13) |
<!-- end of intervals -->

The exponent at 69 to 117 MPa is lower than that of all casts at 207 to 241 MPa. In the same four casts alone the difference is not significant. The comparison was made after the data had been seen. The low value rests on 9 tests, of which cast 414 has only one stress. A variation of the exponent with stress is therefore indicated but not established.

## Dislocation simulation with an athermal strength

**Model.** Straight edge dislocations of both signs in a square periodic cell with the side L interact elastically, glide, climb, multiply and annihilate, as in the draft `creep-exponent`. The mobility for glide and climb is reduced by a factor S as long as the magnitude of the total driving force per unit length, from the applied stress and from the other dislocations, for glide and climb together, does not exceed b s.
All lengths, which are the side of the cell, the annihilation distance, the mean glide distance between two multiplications and the initial width of a pair, are prescribed in proportion to 1/σ. Hence n = 3 for free dislocations is an input and not a result. R/σ³ depends on σ/s, S and the size of the cell. L is given in units of μb/[2π(1 − ν)σ].

**Table 8. Simulated creep rate R/σ³, in units of the simulation.** ± denotes one standard error. The column with the fine time step has a quarter of the usual time step.

<!-- two speeds -->
| σ/s | S = 100, L = 15 | S = 100, L = 15, fine time step | S = 100, L = 22 | S = 100, L = 30 | S = 1000, L = 15 | S = 1000, L = 22 |
|---|---|---|---|---|---|---|
| 0.3 | 0.00693 ± 0.00010 | 0.0068 ± 0.0001 | 0.0068 ± 0.0001 | 0.0068 ± 0.0001 | 0.000678 ± 0.000006 | 0.000701 ± 0.000006 |
| 0.4 | 0.0073 ± 0.0001 | 0.0072 ± 0.0002 | 0.0074 ± 0.0002 | 0.00730 ± 0.00006 | 0.00075 ± 0.00001 | 0.00073 ± 0.00001 |
| 0.5 | 0.0106 ± 0.0002 | 0.0105 ± 0.0004 | 0.0110 ± 0.0003 | 0.0115 ± 0.0003 | 0.00105 ± 0.00002 | 0.00111 ± 0.00002 |
| 0.55 | 0.0166 ± 0.0008 | 0.0138 ± 0.0008 | 0.022 ± 0.002 | 0.022 ± 0.002 | 0.00168 ± 0.00008 | 0.0023 ± 0.0003 |
| 0.6 | 0.034 ± 0.001 | 0.029 ± 0.002 | 0.054 ± 0.004 | 0.075 ± 0.005 | 0.0034 ± 0.0002 | 0.0084 ± 0.0007 |
| 0.65 | 0.074 ± 0.003 | 0.077 ± 0.004 | 0.174 ± 0.006 | 0.207 ± 0.004 | 0.0107 ± 0.0006 | 0.078 ± 0.002 |
| 0.7 | 0.194 ± 0.009 | 0.19 ± 0.01 | 0.294 ± 0.006 | 0.311 ± 0.004 | 0.051 ± 0.003 | 0.286 ± 0.002 |
| 0.75 | 0.304 ± 0.009 | 0.31 ± 0.02 | 0.38 ± 0.01 | 0.385 ± 0.005 | 0.20 ± 0.02 | 0.376 ± 0.004 |
| 0.8 | 0.415 ± 0.006 | 0.410 ± 0.009 | 0.447 ± 0.008 | 0.45 ± 0.01 | 0.35 ± 0.03 | 0.440 ± 0.005 |
| 0.9 | 0.516 ± 0.005 | 0.513 ± 0.006 | 0.545 ± 0.009 | 0.533 ± 0.008 | 0.528 ± 0.005 | 0.536 ± 0.007 |
| 1 | 0.576 ± 0.006 | 0.575 ± 0.007 | 0.588 ± 0.006 | 0.583 ± 0.002 | 0.576 ± 0.004 | 0.590 ± 0.005 |
| 1.25 | 0.649 ± 0.004 | 0.663 ± 0.006 | 0.651 ± 0.006 | 0.637 ± 0.007 | 0.650 ± 0.004 | 0.651 ± 0.005 |
| 2 | 0.701 ± 0.004 | 0.704 ± 0.006 | 0.693 ± 0.005 | 0.690 ± 0.008 | 0.706 ± 0.005 | 0.689 ± 0.008 |
| largest n (interval of σ/s) | 16 ± 1 (0.65 to 0.7) | 15 ± 1 (0.6 to 0.65) | 18 ± 1 (0.6 to 0.65) | 17 ± 1 (0.55 to 0.6) | 24 ± 1 (0.65 to 0.7) | 31 ± 1 (0.6 to 0.65) |
| mean n, σ/s from 0.3 to 1 | 6.7 | 6.7 | 6.7 | 6.7 | 8.6 | 8.6 |
<!-- end of two speeds -->

At σ/s up to 0.4 and from 0.9 the rates in the different cells agree within 7 %. In the steep range between them they depend on the size of the cell, and for S = 100 and σ/s = 0.6 they still increase from L = 22 to L = 30. The position of the steep range and the local exponents in it are therefore not converged.
The largest exponent between neighbouring stresses is 15 to 18 for S = 100 and 24 to 31 for S = 1000. The mean exponent from σ/s = 0.3 to 1 is 6.7 and 8.6. It does not depend on the size of the cell, because by Theorem 8 it is given by the rates at the two ends of this range.

The simulation shows that one athermal strength is sufficient for an exponent well above 3. It does not show that this is the mechanism in steel. The reduced mobility is prescribed and not derived, and the exponents are not compared with measured values.

**Table 9. Exponent of Theorem 12 with k = 3 and β = 7,** a distribution of strengths. This distribution has not been measured in steel. The data for Type 304 do not discriminate between a single strength and a distribution.

<!-- spread -->
| | σ = 0.1 s_m | σ = 0.2 s_m | σ = 0.3 s_m | σ = 0.4 s_m | σ = 0.5 s_m | σ = 0.7 s_m | σ = 1 s_m | mean of n from s_m/3.5 to s_m |
|---|---|---|---|---|---|---|---|---|
| S = 100 | 3.0 | 3.0 | 3.1 | 4.0 | 6.1 | 9.2 | 9.9 | 6.7 |
| S = 1000 | 3.0 | 3.1 | 4.3 | 7.3 | 9.2 | 9.9 | 10.0 | 8.4 |
| S = 10000 | 3.0 | 3.8 | 7.8 | 9.6 | 9.9 | 10.0 | 10.0 | 9.6 |
<!-- end of spread -->

## Outcome of the criteria

**Table 10. Criteria of [`plan.md`](plan.md).** P2, P3a and P8 require extrapolation and were withdrawn after review; P2 and P8 had failed before. P6 and P7 were written with knowledge of at least one result.

<!-- verdict -->
| Rule | Criterion | Result | Verdict |
|---|---|---|---|
| **P1** | Sign of dn/d ln σ within groups of tests at one temperature | Positive in 12 of 23 groups (p = 0.50). In named heats only: 8 of 14. Weighted mean of (dn/d ln σ)/(n − 2): 0.49 ± 0.18, χ² per degree of freedom 2.6 | undecided |
| **P2** | Rate at 69 to 117 MPa from tests at 207 and 241 MPa | All three laws failed the criterion | withdrawn: extrapolation in stress |
| **P3a** | Q at n = 3 equal to that of self-diffusion | - | withdrawn: extrapolation in n |
| **P3b** | θ from creep and θ of the tensile strength agree within a factor of 2 | Ratios 4.2, 2.1, 4.4, 2.5 | fails |
| **P4** | The stress range with the higher n has the higher Q | 7 of 7 materials (p = 0.008); 4 of 4 sources (p = 0.06) | passes; not significant if each source is counted once |
| **P5** | Theorem 3 predicts Q of the lower range. Median error below 60 kJ/mol | 109 kJ/mol; 142 for the 5 materials with n ≥ 3 in both ranges | fails |
| **P6** | θ exceeds 3 θ_μ in Type 316H | 6.3 to 9.5 θ_μ. This result had been seen before the rule was written | satisfied, not an independent test |
| **P7** | Thermally activated obstacle: A independent of temperature within 3 standard errors | The two values of each heat differ by 1.4 (HEDL2990) and 1.3 (heat C) standard errors | not excluded; low power, because of the large standard errors |
| **P8** | Rate at the tensile strength equal to that of γ-iron | The rule failed | withdrawn: extrapolation in stress and temperature |
| **P9** | Lower limit of the 95 % range of θ above θ_μ in Grade 91 tubes and plates, with a free activation energy | tubes: 40 to 55 kJ/mol, θ_μ = 6.0 kJ/mol; plates: 25 to 57 kJ/mol, θ_μ = 5.9 kJ/mol | passes; not a blind test, because 43 and 39 kJ/mol had been obtained from the fits of the source |
<!-- end of verdict -->

## Implications for assessment

- **Grade 91 tubes and plates, 575 to 675 °C.** A description of the minimum creep rate with one activation energy at constant stress for all stresses, as in the Orr-Sherby-Dorn parameter, corresponds to θ = 0 in description (iii). It lies outside the 95 % range of θ and is not supported by these data.
- **Separation of the remaining mechanisms.** Rapid changes of stress and temperature at constant microstructure would separate two of the remaining forms. If the strength follows the temperature without delay and does not depend on time, ΔQ/Δn has the value of Table 1. If a strength proportional to the modulus decreases with the duration of the test, n₀ and Q₀ are measured, and by Theorem 7 (a) any variation of them with stress satisfies ΔQ₀/Δn₀ = θ_μ.
- **Type 304 at 593 °C.** An exponent from tests above 200 MPa is not confirmed at 69 to 117 MPa. In the same four casts the difference of the exponents is not significant (p = 0.13).

## Limitations

- **Identity of the strength.** Candidates for a strength that depends on temperature only are solute atmospheres, and precipitates whose volume fraction follows the temperature. Coarsening of precipitates depends on time and belongs to class (e). The dislocation substructure also depends on stress. None was tested. The strengths of Theorems 2 to 6 and 7 (a) to (d) depend on temperature only.
- **Form of the softening.** Description (v) assumes one power law at constant microstructure, a duration inversely proportional to the creep rate, and one activation energy Q_c. Other forms were not tried. Its constants are known poorly for the plates, which were evaluated at two temperatures only.
- **Two mechanisms.** In Grade 91, description (iii) does not distinguish one strength from two parallel power laws.
- **Local theorem, finite range.** The theorems hold at one temperature. The evaluation assumes a constant θ and Q₀ over 50 to 100 K.
- **Value of n.** The value of about 10 is not derived.
- **Diffusion data.** Q_D = 280 kJ/mol in Table 5 is taken from a compilation. The temperature range of the original measurements was not verified. Tables 1 to 3 do not depend on it.
- **Other mechanisms at low stress.** The low-stress tests of the 316H steel of Kloc in Table 4 are partly primary creep, and both values n = 1 come from this author.
- **Units.** The data set lists the rates of references 35, 39 and 48 in % per hour. They agree with other tests only if they are read in 1/s, which is assumed. n, Q and θ are not affected. The original papers were not consulted.
- **Errors.** Standard errors and 95 % ranges are derived from the scatter of the tests, which are treated as independent. In tubes and plates several tests belong to the same heat, and differences between heats are not separated. If n differs between the heats, the 95 % range of θ of the tubes is too narrow, because 675 °C is represented by five tests only. Errors of the test temperature are not included.

## Relation to published work

The search comprised about 20 queries. Absence from the results does not establish novelty.

- **Known.** The cubic law [1]; the association of high n with high Q, and the explanation of most of the excess Q in 25Cr-35Ni steels by a friction stress that decreases with temperature [2]; relations with a threshold stress and the modulus from which a line between Q and n follows in one step [3]; the reduction of Q by normalisation with the tensile
  strength [4]; the slope of the boundary between two mechanisms, Theorem 6 [5]; the attribution of the excess Q in Type 316H to solutes, mainly molybdenum [6]; a threshold stress in Grade 91 that decreases strongly with temperature between 600 and 700 °C, and by which Q is reduced from 510 to 225 kJ/mol [8]. That threshold stress was obtained by extrapolation to a creep rate of zero and is not used here.
- **Not found.** Theorem 3 for an arbitrary F, Theorem 4, Theorem 7 as a test that does not need the activation energy of diffusion, its application to Grade 91, and the simulation. Softening during the test as the cause of the low strength of Grade 91 at low stress is known [7].

## References

1. J. Weertman, J. Appl. Phys. 28 (1957) 362; M. Zaiser, S. Sandfeld, 2014, https://arxiv.org/abs/1404.0230
2. Y. Kondo, T. Matsuo, R. Tanaka, Tetsu-to-Hagané 71 (1985) 1002, https://doi.org/10.2355/tetsutohagane1955.71.8_1002
3. D. C. Dunand, A. M. Jansen, Acta Mater. 45 (1997) 4569, https://dunand.northwestern.edu/pdf/Dunand1997b.pdf
4. M. Whittaker, M. Evans, B. Wilshire, Mater. Sci. Eng. A 552 (2012) 145, https://doi.org/10.1016/j.msea.2012.05.023
5. H. J. Frost, M. F. Ashby, Deformation-Mechanism Maps, 1982, Table 8.1 (modulus and self-diffusion), https://defmech.engineering.dartmouth.edu
6. R. Sandström, Basic Modeling and Theory of Creep of Metallic Materials, 2024, https://doi.org/10.1007/978-3-031-49507-6
7. K. Kimura et al., Sci. Technol. Adv. Mater. Meth. 5 (2025), Fig. 15 and Table 9, https://mdr.nims.go.jp/filesets/cfcc2ec3-714f-4812-b293-52aa37b176a3/download
8. G. Potirniche et al., Final Report NEUP 09-835, University of Idaho, Section 2, https://www.osti.gov/servlets/purl/1110643

**Data.** Types 316H and A709: data set https://doi.org/10.24435/materialscloud:99-xr (CC BY 4.0), restricted to uniaxial tests of austenitic steels with a reported minimum creep rate; its reference 16 is https://doi.org/10.2172/711239. Tests listed twice with the same time to rupture are counted once. Type 304: `series/papers/part-9-probabilistic-creep/numerics/src/part9/steel.py`.
Tensile strength in P3b: ORNL-5285, equation 19, an equation for Type 316 in general and not for the two heats. Grade 91: `data/grade91.csv` (read from the figure) and `data/nims.csv` (fits of the source). Table 4: `data/literature.csv`.

**Published values not used in Table 4.** Types 304 and 316 fitted by ORNL (one Q by construction); 316H and 2.25Cr-1.6W steel with ranges of n and Q that the source does not pair; Type 316 at 600 to 800 °C, zirconium alloys, Pb, Mg, Zn and Ni (ranges separated by temperature or phase); P91 of 1997 (no n; Q decreases from 850 to 350 kJ/mol between 100 and 400 MPa, contrary to P4);
five further high-entropy alloys (values from a review, two of them with one Q for both ranges); hardmetals (Q after normalisation by the modulus); copper (no n at high stress); aluminium with Al₂O₃ particles (n not given for each stress).

## Corrections

The corrections after each review are listed in [`corrections.md`](corrections.md).
