# Origin of the high stress exponent in dislocation creep of steels

**Draft.** Not a paper of the series and not sealed. Two reviewers examined an earlier version (see Corrections). The present version is under a second review.

## Abstract

The minimum creep rate of austenitic and ferritic steels in power-law creep is commonly described by a stress exponent n of about 10. Dislocations that interact only through their elastic fields, and whose velocity is proportional to the driving force, give n = 3. The origin of the difference is examined
by a scaling analysis of the creep rate, by published creep data for Types 304 and 316H stainless steel and Grade 91 steel, and by a discrete dislocation simulation. All theorems are proved in Lean 4. Every inference from data is restricted to the measured ranges of stress and temperature: no quantity is extrapolated.

1. **Necessary condition.** With a force-proportional velocity and the scaling conditions of Theorem 1, an exponent other than 3 requires at least one material strength or length in addition to the elastic modulus (Theorem 1). The excess n − 3 is the sensitivity of the creep rate to the ratios of the applied stress to these strengths (Theorem 2).
2. **The exponent is not a material constant.** In Type 304 at 593 °C the exponent is 3.9 ± 2.1 between 69 and 117 MPa and 12.0 ± 0.9 between 207 and 241 MPa. The high exponent describes a transition: in four casts the ratio of creep rate to σ³ rises by a factor of 180 to 7,200 within the measured range.
3. **Temperature dependence of the controlling strength.** If temperature acts only through diffusion and the strengths, at least one strength in two heats of Type 316H decreases with temperature 6.3 to 9.5 times faster than the elastic modulus, for k = 3 and an activation energy of diffusion of 280 kJ/mol. Athermal obstacles whose strength is proportional to the modulus are then
   excluded: they would require a diffusion activation energy of 445 to 528 kJ/mol.
4. **Admissible mechanisms.** Two classes remain: a strength that itself decreases with temperature, and thermally activated bypass of obstacles whose strength follows the modulus. The available data do not discriminate between them.

The value 10 is not derived for a given steel. It follows from the magnitude and the width of the transition, and neither is predicted here.

| File | Content |
|---|---|
| [`StressExponent.lean`](StressExponent.lean) | Theorems 1 to 11, each applied to a numerical case |
| [`plan.md`](plan.md) | Criteria of the comparison with data, with the state of knowledge when each was written, and their amendment |
| [`compare.py`](compare.py) | Evaluation of the data: Tables 1 to 5 and 7 to 9 |
| [`two_speeds.py`](two_speeds.py), [`two_speeds.c`](two_speeds.c) | Dislocation simulation: Table 6 |
| [`data`](data) | Measured and published values with their sources |
| [`theory.html`](theory.html) | Summary with interactive figures |

## Definitions

R is the minimum creep rate, σ the applied stress, T the absolute temperature, μ the shear modulus and R_g the gas constant. The stress exponent is n = ∂ ln R/∂ ln σ. The apparent activation energy at constant stress is Q = R_g T² ∂ ln R/∂T. The temperature dependence of a strength s(T) is expressed by

```math
\theta = -R_g T^2\,\frac{d\ln s}{dT}
```

A value of θ = 30 kJ/mol corresponds to a decrease of 0.47 % per kelvin at 600 °C. The value for the shear modulus is denoted θ_μ. It is 3.7 to 4.4 kJ/mol for austenitic stainless steel between 538 and 649 °C [5].

## Theoretical results

**Theorem 1 (general form of the creep rate).** Let R be a function of the applied stress σ > 0, the shear modulus μ > 0, strengths τ₁, τ₂, … and lengths l₁, l₂, …. Suppose that for every c > 0

- (a) multiplication of σ and all strengths by c and of all lengths by 1/c, at constant μ, multiplies R by c^(m+2);
- (b) multiplication of σ, μ and all strengths by c, at constant lengths, multiplies R by c^m.

Then

```math
R = \frac{\sigma^{m+2}}{\mu^2}\;F\!\left(\frac{\sigma\,l_1}{\mu},\ \frac{\sigma\,l_2}{\mu},\dots,\ \frac{\sigma}{\tau_1},\ \frac{\sigma}{\tau_2},\dots\right)
```

Condition (a) is Theorem 1 of the draft [`creep-exponent`](../creep-exponent/README.md) for elastically interacting dislocations, under the conditions given there. Condition (b) is an assumption of the present draft. A velocity proportional to the driving force corresponds to m = 1. The Burgers vector b is constant and is not written, so that a length l is equivalent to a strength μb/l.
A single mobility is a constant factor and is not written. With separate mobilities for glide and climb, F also depends on their ratio, which can vary with temperature. A thermal stress k_BT/V, with an activation volume V, counts as a strength.

**Corollary.** Under the conditions of Theorem 1 without a strength and without a length, R = A σ^(m+2)/μ² with a constant A, so that n = m + 2.

**Theorem 2 (sensitivities).** Let R = D(T) σ^k F(σ/s₁(T), σ/s₂(T), …), where ln F is differentiable as a function of the logarithms of its arguments, and D and all s_j are differentiable and positive. Let β_j = ∂ ln F/∂ ln(σ/s_j), let θ_j belong to s_j, and let Q_D be the activation energy of D(T). Then

```math
n = k + \sum_j \beta_j,\qquad Q = Q_D + \sum_j \beta_j\,\theta_j
```

**Theorem 3 (one strength).** Under the conditions of Theorem 2 with a single strength, for every function F,

```math
Q - Q_D = \theta\,(n - k)
```

**Theorem 4 (several strengths).** Under the conditions of Theorem 2, let n > k and β_j ≥ 0 for all j, so that an increase of a strength never increases the creep rate. Then

```math
\min_{\beta_j>0}\theta_j \;\le\; \frac{Q-Q_D}{n-k} \;\le\; \max_{\beta_j>0}\theta_j
```

Consequently at least one strength has a θ not below this ratio. Theorem 4 assumes that temperature acts only through D and the strengths. Thermally activated bypass of an obstacle is not covered and is the subject of Theorem 5.

**Theorem 5 (thermally activated bypass).** Let R = A D(T) σ^k exp(−ΔG/(R_g T)) with ΔG = ŝ(T) v g(σ/ŝ(T)), where A and v are constants, g is differentiable, and θ belongs to the strength ŝ > 0 with R_g T + θ > 0. Then, for every function g,

```math
\frac{\Delta G}{R_g T} = \frac{Q - Q_D - \theta\,(n-k)}{R_g T + \theta}
```

The values of n, Q and R at one stress and temperature therefore determine A. If the values obtained at different temperatures differ, a mechanism of this form with the assumed k, Q_D and θ is excluded.

**Theorem 6 (transition between two creep laws).** Let two creep laws have the exponents n₁ and n₂ ≠ n₁ and the activation energies Q₁ and Q₂ at a stress and temperature where their rates are equal. Let both ln R be differentiable in (ln σ, T), and let the stress of equal rates be differentiable in T. This stress then has

```math
\theta = \frac{Q_2 - Q_1}{n_2 - n_1}
```

This is the slope of a field boundary in a deformation-mechanism map, and it is known.

**Theorem 7 (mean exponent of a transition).** Let R/σ^k take the positive values p₁ at σ₁ and p₂ at σ₂ > σ₁ > 0, and let n exist at every stress from σ₁ to σ₂. Then there is a stress between them at which

```math
n = k + \frac{\ln(p_2/p_1)}{\ln(\sigma_2/\sigma_1)}
```

The right-hand side is the mean of n over ln σ. The maximum of n can be considerably higher. As an example, an increase of R/σ³ by a factor of 10,000 between 69 and 241 MPa implies n > 10 at some stress of this range.

**Theorem 8 (unbounded distribution of strengths).** Let a region of strength s creep at the rate σ^k φ(s/σ), and let the density of regions be proportional to s^(β−1) for all s > 0. If ∫ u^(β−1) φ(u) du over u > 0 is finite and positive, the sum of the rates is proportional to σ^(k+β), for every such function φ. If creep in strong regions is slower only by a constant factor, the integral diverges, and Theorem 11 applies instead.

**Theorem 9 (parallel mechanisms).** Let R be the sum of finitely many rates R_i with twice differentiable ln R_i. Then n is the mean of the exponents n_i weighted by the rates, and dn/d ln σ is the weighted mean of dn_i/d ln σ plus the weighted variance of the n_i. The exponent of a sum of power laws therefore never decreases with stress.

**Theorem 10 (threshold stress and thermal activation).** For R ∝ (σ − s)^k with k > 0 and 0 < s < σ, n = kσ/(σ − s), which decreases with stress. For R ∝ σ^k sinh(σ/s) with s > 0, n = k + (σ/s) coth(σ/s), which increases with stress.

**Theorem 11 (bounded distribution of strengths).** Let s_m be the highest strength. At a stress 0 < σ ≤ s_m let the volume fraction p = (σ/s_m)^β, β > 0, creep at the rate σ^k, and let the remainder creep slower by a factor S > 1. The mean rate is σ^k [p + (1 − p)/S], and

```math
n = k + \beta\,w,\qquad w = \frac{p\,(1-1/S)}{p\,(1-1/S) + 1/S}
```

Hence k < n < k + β, and n ≥ k + β/2 for σ ≥ s_m (S − 1)^(−1/β). For β = 7 and S = 10,000 the latter range extends over a factor of 3.7 in stress. For σ > s_m the whole volume creeps at the rate σ^k and n = k. The stress is assumed to be uniform.

**Remark.** Theorems 7 and 10 are elementary calculus. Theorems 2 and 3 are a short step from published relations (see Relation to published work). They are stated because the evaluation of the data rests on them.

**Interpretation.** By the corollary of Theorem 1, n = 3 for m = 1 in the absence of a strength and a length. The high exponent of steels is therefore evidence of a further strength or length, provided that conditions (a) and (b) hold. Theorem 7 gives the mean exponent of a transition from its magnitude and its width. Theorem 11 gives one constitutive form of such a transition.

**Table 1. Exponent of Theorem 11 with k = 3 and β = 7.**

<!-- spread -->
| | σ = 0.1 s_m | σ = 0.2 s_m | σ = 0.3 s_m | σ = 0.4 s_m | σ = 0.5 s_m | σ = 0.7 s_m | σ = 1 s_m | mean of n from s_m/3.5 to s_m |
|---|---|---|---|---|---|---|---|---|
| S = 100 | 3.0 | 3.0 | 3.1 | 4.0 | 6.1 | 9.2 | 9.9 | 6.7 |
| S = 1000 | 3.0 | 3.1 | 4.3 | 7.3 | 9.2 | 9.9 | 10.0 | 8.4 |
| S = 10000 | 3.0 | 3.8 | 7.8 | 9.6 | 9.9 | 10.0 | 10.0 | 9.6 |
<!-- end of spread -->

## Exponent of Type 304 at 593 °C

**Data.** Minimum creep rates of 20 casts, with slow tests at 69 to 117 MPa of up to 117,000 h. Table 2 contains the four casts tested in the as-received condition at three or more stresses.

**Table 2. Local and mean exponents of four casts.** Each exponent is evaluated between two measured stresses. By Theorem 7, n attains the mean value within the range. The negative exponent of cast 845 results from scatter between specimens.

<!-- low -->
| Cast | n between neighbouring stresses | Rise of rate/σ³ from the lowest to the highest stress | Mean n of the whole range |
|---|---|---|---|
| 414 | 8.9 (117 to 207 MPa); 15.1 (207 to 241 MPa) | 180 | 10.2 (117 to 241 MPa) |
| 796 | 3.1 (69 to 83 MPa); 10.3 (83 to 207 MPa); 1.0 (207 to 241 MPa) | 610 | 8.1 (69 to 241 MPa) |
| 807 | 5.4 (69 to 110 MPa); 12.8 (110 to 207 MPa); 13.1 (207 to 241 MPa) | 7,200 | 10.1 (69 to 241 MPa) |
| 845 | -9.9 (97 to 110 MPa); 13.2 (110 to 207 MPa); 18.5 (207 to 241 MPa) | 1,300 | 10.9 (97 to 241 MPa) |
<!-- end of low -->

**Table 3. Exponents in three intervals of stress,** with one exponent for all casts and a separate rate level for each cast and condition. The first two rows contain as-received material only. ± denotes one standard error.

<!-- intervals -->
| Stress, MPa | Casts and conditions | Tests | n |
|---|---|---|---|
| 69 to 117 | 4 | 9 | 3.9 ± 2.1 |
| highest slow stress (83 to 117) to 207 | 3 | 7 | 11.5 ± 1.2 |
| 207 to 241 | 33 | 77 | 12.0 ± 0.9 |
| last minus first interval | | | 8.1 ± 2.2 (p = 0.01) |
<!-- end of intervals -->

The exponent below 117 MPa is lower than that above 207 MPa. This comparison was made after the data had been seen and is descriptive. The preregistered sign test (P1, Table 9) is not decisive: within groups of tests at a single temperature, which are mostly tests at high stress, the exponent rises with stress in 12 of 23 groups.

**Implication for assessment.** An exponent measured at 207 to 241 MPa does not describe creep at 69 to 117 MPa in this steel. A creep law fitted at high stress is not supported by these data at the lower stress.

## Temperature dependence of the controlling strength in Type 316H

**Method.** For each heat, n and Q are evaluated at the centre of the stress range common to two neighbouring test temperatures. Each temperature is represented by a power law over its measured range. Pairs without a common stress range are excluded, and so are groups without an identified heat and pairs with a standard error above 1 in n or 80 kJ/mol in Q (two pairs).

**Table 4. Exponent, activation energy and θ = (Q − Q_D)/(n − 3) with Q_D = 280 kJ/mol.** The last but one column is the activation energy of diffusion that would be required if the controlling strength were proportional to the modulus and athermal. The last column is the prefactor of Theorem 5 for a strength proportional to the modulus.

<!-- pairs -->
| Heat | T, °C | Common stress range, MPa | n | Q, kJ/mol | θ, kJ/mol | θ_μ, kJ/mol | Q_D required if θ = θ_μ, kJ/mol | log₁₀ A |
|---|---|---|---|---|---|---|---|---|
| HEDL2990, ref. 16 | 538 and 593 | 239 to 372 | 10.1 ± 0.5 | 502 ± 23 | 31 ± 4 | 3.7 | 476 ± 23 | 8.3 ± 1.0 |
| HEDL2990, ref. 16 | 593 and 649 | 214 to 331 | 10.3 ± 0.3 | 477 ± 16 | 27 ± 2 | 4.3 | 445 ± 16 | 6.8 ± 0.6 |
| C, ref. 39 | 550 and 600 | 216 to 300 | 10.7 ± 0.9 | 557 ± 41 | 36 ± 7 | 3.8 | 528 ± 41 | 9.8 ± 1.6 |
| C, ref. 39 | 600 and 650 | 157 to 216 | 10.3 ± 0.6 | 515 ± 38 | 32 ± 6 | 4.4 | 483 ± 38 | 7.1 ± 1.4 |
<!-- end of pairs -->

- **By Theorem 4, at least one strength has a θ not below the value in the table, 27 to 36 kJ/mol or 6.3 to 9.5 θ_μ.** The conditions are: temperature acts only through one diffusion coefficient and through the strengths; k = 3; Q_D = 280 kJ/mol; an increase of a strength never increases the creep rate; and the microstructure at the minimum creep rate is the same at both temperatures.
- **Athermal obstacles with a strength proportional to the modulus are excluded under these conditions.** They would require Q_D of 445 to 528 kJ/mol. The published value for tracer diffusion of iron in Fe-17Cr-12Ni austenite is 280 kJ/mol [5].
- **The result is insensitive to k and Q_D** within the ranges of Table 5.
- **Thermally activated bypass of the same obstacles is not excluded.** The two values of A of each heat agree within 1.3 standard errors.

<!-- activated -->
Example: ΔG = 150 kJ/mol · (ŝ/ŝ₀)(1 − σ/ŝ), with ŝ proportional to the modulus and ŝ = ŝ₀ = 1000 MPa at 621 °C, gives n = 10.4, Q = 463 kJ/mol and (Q − 280)/(n − 3) = 25 kJ/mol at 365 MPa, although θ of this strength is only 4.3 kJ/mol.
<!-- end of activated -->

**Table 5. θ in kJ/mol of the four pairs for other values of k and Q_D.** θ/θ_μ is given in brackets.

<!-- choices -->
| Q_D, kJ/mol | k = 2 | k = 3 | k = 4.5 |
|---|---|---|---|
| 250 | 27 to 35 (6.3 to 9.4 θ_μ) | 31 to 40 (7.2 to 10.6 θ_μ) | 39 to 50 (9.1 to 13.1 θ_μ) |
| 280 | 24 to 32 (5.5 to 8.4 θ_μ) | 27 to 36 (6.3 to 9.5 θ_μ) | 34 to 45 (7.9 to 11.9 θ_μ) |
| 320 | 19 to 27 (4.4 to 7.2 θ_μ) | 22 to 31 (5.0 to 8.2 θ_μ) | 27 to 38 (6.3 to 10.1 θ_μ) |
<!-- end of choices -->

**Comparison with the tensile strength.** The tensile strength of Type 316 decreases more slowly than the strength that controls creep.

<!-- tensile -->
| Heat | T, °C | Tensile strength, MPa | θ of the tensile strength, kJ/mol | θ from creep, kJ/mol |
|---|---|---|---|---|
| HEDL2990 | 538 and 593 | 437 and 407 | 7 | 31 |
| HEDL2990 | 593 and 649 | 407 and 366 | 13 | 27 |
| C | 550 and 600 | 431 and 403 | 8 | 36 |
| C | 600 and 650 | 403 and 365 | 13 | 32 |
<!-- end of tensile -->

## Dislocation simulation with an athermal strength

**Model.** Straight edge dislocations of both signs in a periodic cell interact elastically, glide, climb and annihilate, as in the draft `creep-exponent`. The mobility of a dislocation is reduced by a factor S while the driving force per unit length does not exceed b s, and is unrestricted above. All lengths scale with 1/σ, so R/σ³ depends on σ/s and S only.

**Table 6. Simulated creep rate and exponent between neighbouring stresses.** ± denotes one standard error of 32 simulations.

<!-- two speeds -->
| σ/s | S = 100: R/σ³ | n | S = 1000: R/σ³ | n | S = 3000: R/σ³ | n |
|---|---|---|---|---|---|---|
| 0.3 | 0.0065 ± 0.0002 |  | 0.00062 ± 1e-05 |  | 0.00022 ± 5e-06 |  |
| 0.4 | 0.0069 ± 0.0002 | 3.2 ± 0.2 | 0.0007 ± 2e-05 | 3.4 ± 0.1 | 0.00023 ± 7e-06 | 3.1 ± 0.1 |
| 0.5 | 0.01 ± 0.0005 | 4.9 ± 0.2 | 0.0012 ± 7e-05 | 5.3 ± 0.3 | 0.00035 ± 1e-05 | 4.9 ± 0.2 |
| 0.55 | 0.017 ± 0.0008 | 7.9 ± 0.7 | 0.0017 ± 7e-05 | 6.8 ± 0.8 | 0.00054 ± 3e-05 | 7.6 ± 0.7 |
| 0.6 | 0.034 ± 0.001 | 11.3 ± 0.7 | 0.0037 ± 0.0002 | 12.1 ± 0.8 | 0.0012 ± 7e-05 | 12.1 ± 0.9 |
| 0.65 | 0.072 ± 0.003 | 12.3 ± 0.7 | 0.012 ± 0.0005 | 17.2 ± 0.8 | 0.0037 ± 0.0002 | 17.3 ± 1.1 |
| 0.7 | 0.19 ± 0.009 | 16.1 ± 0.9 | 0.054 ± 0.002 | 23.8 ± 0.9 | 0.019 ± 0.001 | 24.9 ± 1.2 |
| 0.75 | 0.3 ± 0.009 | 9.7 ± 0.8 | 0.17 ± 0.02 | 20.1 ± 1.8 | 0.11 ± 0.01 | 28.7 ± 1.9 |
| 0.8 | 0.43 ± 0.006 | 8.5 ± 0.5 | 0.38 ± 0.02 | 15.0 ± 2.0 | 0.33 ± 0.03 | 19.9 ± 2.2 |
| 0.9 | 0.52 ± 0.005 | 4.6 ± 0.1 | 0.52 ± 0.005 | 5.6 ± 0.4 | 0.51 ± 0.004 | 6.7 ± 0.7 |
| 1 | 0.57 ± 0.006 | 3.9 ± 0.1 | 0.57 ± 0.004 | 4.0 ± 0.1 | 0.58 ± 0.004 | 4.2 ± 0.1 |
| 1.25 | 0.65 ± 0.005 | 3.6 ± 0.1 | 0.65 ± 0.005 | 3.6 ± 0.0 | 0.65 ± 0.004 | 3.5 ± 0.0 |
| 2 | 0.7 ± 0.004 | 3.2 ± 0.0 | 0.7 ± 0.004 | 3.2 ± 0.0 | 0.7 ± 0.005 | 3.2 ± 0.0 |
| **mean n, σ/s from 0.5 to 0.8** |  | **10.9** |  | **15.3** |  | **17.6** |
<!-- end of two speeds -->

- The exponent approaches 3 at both ends and exceeds 20 in the transition for S = 1000 and 3000.
- The transition is completed for the most part between σ/s = 0.5 and 0.8. The spatial variation of the internal stress broadens it only to this extent.
- In this model a single strength therefore gives a transition that is narrower than that of the casts in Table 2, with a higher exponent. A distribution of strengths broadens it (Theorem 11, Table 1). The distribution with β = 7, for which n approaches 10, is a possibility and has not been measured. A single thermally activated strength can also give n = 10, for example R ∝ σ³ sinh(σ/s) at σ = 7 s (Theorem 10).

The reduced mobility is prescribed and not derived. The simulation is two-dimensional and has no units of a particular steel.

## Transition stress in other alloys

**Table 7. Exponent and activation energy in two stress ranges.** θ refers to the stress that separates them (Theorem 6), and no value of Q_D is needed. It is evaluated where the two published laws give the same rate, or from a measured transition stress. Energies in kJ/mol.

<!-- ranges -->
| Material | n and Q, lower range | n and Q, upper range | θ of the transition stress | θ_μ | Origin of θ | Error of P5 |
|---|---|---|---|---|---|---|
| 1.25Cr-0.5Mo steel | 4, 420 | 10, 670 | 42 | 5 | two power laws of the source | -109 |
| 316H, Kloc | 1, 140 | 7, 420 | 47 | 5 | two power laws of the source | +70 |
| P91, Kloc | 1, 133 | 12, 537 | - | 7 | Q varies within the upper range | +54 |
| Grade 91 tube, NIMS | 5.53, 528 | 14.56, 737 | 43 | 6 | two fits of the source, equal at 125 MPa | -171 |
| Grade 91 plate, NIMS | 5.62, 520 | 12.73, 642 | 39 | 6 | two fits of the source, equal at 108 MPa | -164 |
| Grade 91 pipe, NIMS | 7.16, 596 | 15.22, 706 | 33 | 6 | two fits of the source, equal at 127 MPa | -190 |
| CrMnFeCoNi, Cao | 5.5, 268 | 11.45, 380 | 31 | - | measured transition, 350 MPa at 500 °C and 200 MPa at 600 °C | +57 |
<!-- end of ranges -->

- In the six alloys for which θ can be evaluated it is 31 to 47 kJ/mol. For the five steels among them this is 5.7 to 8.6 θ_μ. The transition to the high exponent therefore occurs at a stress that decreases with temperature considerably faster than the modulus.
- This θ is a property of the two creep laws. It is the θ of an obstacle strength only if the transition occurs at a fixed ratio of stress to that strength. Under this condition athermal obstacles proportional to the modulus are excluded here as well. If the two ranges are independent mechanisms, no conclusion on obstacles follows.
- A single strength with k = 3 and the activation energy of self-diffusion does not describe both ranges (P5). In Grade 91 the activation energy in the lower range is 520 to 596 kJ/mol, 164 to 190 kJ/mol above the line of Theorem 3.

**Table 8. Four descriptions of all tests of one heat.** Difference in AICc from the best description. A difference above 10 is taken as clear. Heats with at least 13 tests between 500 and 850 °C are included. The third description has one more constant than the first two. For heat HEDL2990 the lowest and the highest temperature are also omitted in turn.

<!-- curves -->
| Heat | T, °C | Tests | n and Q constant | strength ∝ modulus | strength with its own θ | thermally activated, A constant |
|---|---|---|---|---|---|---|
| 316H, heat 55320, ref. 16 | 566 to 760 | 13 | 2 | 0 | 4 (θ = 22) | 6 |
| 316H, heat HEDL2990, ref. 16 | 538 to 760 | 39 | 25 | 91 | 0 (θ = 31) | 29 |
| 316H, heat HEDL2990, ref. 16 | 593 to 760 | 30 | 26 | 54 | 2 (θ = 29) | 0 |
| 316H, heat HEDL2990, ref. 16 | 538 to 649 | 32 | 2 | 75 | 0 (θ = 30) | 10 |
| 316H, heat USS 373, ref. 16 | 593 to 816 | 16 | 0 | 7 | 4 (θ = 29) | 4 |
| A709, heat 58776, ref. 2 | 600 to 800 | 22 | 0 | 21 | 4 (θ = 41) | 2 |
| 316H, heat C, ref. 39 | 550 to 650 | 32 | 0 | 44 | 3 (θ = 34) | 4 |
<!-- end of curves -->

A strength proportional to the modulus is excluded for three of the five heats. For the other two the tests do not discriminate. Constant n and Q describe four of the five heats as well as any other form. The preference for a strength with its own θ over thermal activation in heat HEDL2990 disappears when the tests at 538 °C are omitted.

## Outcome of the preregistered criteria

**Table 9. Criteria of [`plan.md`](plan.md).** P2, P3a and P8 require extrapolation and were withdrawn after the review. P2 and P8 had failed before they were withdrawn.

<!-- verdict -->
| Rule | Criterion | Result | Verdict |
|---|---|---|---|
| **P1** | Sign of dn/d ln σ within groups of tests at one temperature | Positive in 12 of 23 groups (p = 0.50). Weighted mean of (dn/d ln σ)/(n − 2): 0.49 ± 0.18, χ² per degree of freedom 2.6 | undecided |
| **P2** | Rate at 69 to 117 MPa from tests at 207 and 241 MPa | All three laws failed the criterion | withdrawn: extrapolation in stress |
| **P3a** | Q at n = 3 equal to that of self-diffusion | - | withdrawn: extrapolation in n |
| **P3b** | θ from creep and θ of the tensile strength agree within a factor of 2 | Ratios 4.2, 2.1, 4.4, 2.5 | fails |
| **P4** | The stress range with the higher n has the higher Q | 7 of 7 materials (p = 0.008); 4 of 4 sources (p = 0.06) | passes as written, not significant with one vote for each source |
| **P5** | Theorem 3 predicts Q of the lower range. Median error below 60 kJ/mol | 109 kJ/mol; 164 for the 5 materials with n ≥ 3 in both ranges | fails |
| **P6** | θ exceeds 3 θ_μ in Type 316H | 6.3 to 9.5 θ_μ. This result had been seen before the rule was written | satisfied, not an independent test |
| **P7** | Thermally activated obstacle: A independent of temperature within 3 standard errors | The two values differ by 1.3 (HEDL2990) and 1.3 (heat C) standard errors | not excluded |
| **P8** | Rate at the tensile strength equal to that of γ-iron | The rule failed | withdrawn: extrapolation in stress and temperature |
<!-- end of verdict -->

## Limitations

- **Identity of the strength.** A binding energy of 0.3 eV (30 kJ/mol) between solute atoms and dislocations gives the measured θ if the strength is proportional to the number of bound atoms and few sites are occupied. A decrease in the number of precipitates with temperature is another possibility. Neither was tested.
- **Value of n.** Theorem 7 expresses the mean exponent by the magnitude and the width of the transition. Neither is predicted.
- **Diffusion data.** Q_D = 280 kJ/mol is taken from a compilation [5]. The temperature range of the original diffusion measurements was not verified. If climb is controlled by dislocation-core diffusion or by solute diffusion, Q_D differs.
- **Microstructure.** The minimum creep rate is not a steady state of a constant microstructure. Precipitation and coarsening during tests of up to 117,000 h can contribute to the low exponent at low stress, and to θ.
- **Other mechanisms at low stress.** The low-stress tests of the 316H steel of Kloc in Table 7 are partly primary creep, and both values n = 1 come from this author. Grain-boundary sliding is suggested by the source of the 1.25Cr-0.5Mo data.
- **Small number of independent sources.** Table 4 contains two heats. Table 7 contains seven materials from four sources, and three of them are products of Grade 91 from one source.
- **Units.** The data set lists the rates of references 35, 39 and 48 in % per hour. They agree with other tests at the same stress and temperature only if they are read in 1/s, which is assumed. n, Q and θ are unaffected, and A is affected. The original papers were not consulted.
- **Errors.** Standard errors are derived from the scatter of the tests. Errors of the test temperature are not included.

## Relation to published work

The search comprised about 20 queries. Absence from the results does not establish novelty.

- **Known.** The cubic law [1]; the association of high n with high Q, and the explanation of most of the excess Q in 25Cr-35Ni steels by a friction stress that decreases with temperature [2]; relations with a threshold stress and the modulus from which a line between Q and n follows in one step [3]; the reduction of Q by normalisation with the tensile
  strength [4]; the slope of the boundary between two mechanisms, Theorem 6 [5]; the attribution of the excess Q in Type 316H to solutes, mainly molybdenum [6].
- **Not found.** Theorem 3 for an arbitrary function F, Theorem 4, Theorem 5 as a test of the prefactor, the comparison of θ between Tables 4 and 7, and the simulation.

## References

1. J. Weertman, J. Appl. Phys. 28 (1957) 362; M. Zaiser, S. Sandfeld, 2014, https://arxiv.org/abs/1404.0230
2. Y. Kondo, T. Matsuo, R. Tanaka, Tetsu-to-Hagané 71 (1985) 1002, https://doi.org/10.2355/tetsutohagane1955.71.8_1002
3. D. C. Dunand, A. M. Jansen, Acta Mater. 45 (1997) 4569, https://dunand.northwestern.edu/pdf/Dunand1997b.pdf
4. M. Whittaker, M. Evans, B. Wilshire, Mater. Sci. Eng. A 552 (2012) 145, https://doi.org/10.1016/j.msea.2012.05.023
5. H. J. Frost, M. F. Ashby, Deformation-Mechanism Maps, 1982, Table 8.1 (modulus and self-diffusion), https://defmech.engineering.dartmouth.edu
6. R. Sandström, Basic Modeling and Theory of Creep of Metallic Materials, 2024, https://doi.org/10.1007/978-3-031-49507-6

**Data.** Types 316H and 316L and alloy A709: data set https://doi.org/10.24435/materialscloud:99-xr (CC BY 4.0), restricted to uniaxial tests of austenitic steels with a reported minimum creep rate; its reference 16 is https://doi.org/10.2172/711239. Tests listed twice are counted once. Type 304: `series/papers/part-9-probabilistic-creep/numerics/src/part9/steel.py`.
Tensile strength: ORNL-5285, equation 19. Table 7: `data/literature.csv` and, for Grade 91, `data/nims.csv`.

**Published values not used in Table 7.** Types 304 and 316 fitted by ORNL (one Q by construction); 316H and 2.25Cr-1.6W steel with ranges of n and Q that the source does not pair; Type 316 at 600 to 800 °C, zirconium alloys, Pb, Mg, Zn and Ni (ranges separated by temperature or phase); P91 of 1997 (no n; Q decreases from 850 to 350 kJ/mol between 100 and 400 MPa, contrary to P4);
five further high-entropy alloys (values from a review, two of them with one Q for both ranges); hardmetals (Q after normalisation by the modulus); copper (no n at high stress); aluminium with Al₂O₃ particles (n not given for each stress).

## Corrections

**Before the review.**

1. A thermally activated obstacle was first proposed as the explanation of the high exponent. It failed criterion P2.
2. The exponent calculated from the creep law of γ-iron and the tensile strength agreed with one cast by coincidence (P8).
3. The data set contains 32 tests twice, which were at first counted twice.

**After two independent reviews.** One reviewer examined the theorems and one the evaluation of the data. No theorem was refuted, and all numbers were reproduced. The following was corrected.

4. The exclusion of obstacles proportional to the modulus had been stated without the condition that thermal activation does not contribute.
5. Theorem 8 had been applied to regions with a constant reduction of the rate, for which its integral diverges. Theorem 11 replaces it.
6. A pair of temperatures of heat HEDL2990 with a gap of 131 to 152 MPa between the stress ranges had been used. The exclusion of thermal activation rested on it and is withdrawn.
7. The comparison with γ-iron, the activation energy of the Type 304 casts, the value of Q at n = 3 and the prediction of slow tests from fast tests were extrapolations. They are withdrawn, and with them a statement on the role of molybdenum.
8. The criterion P3 had been reported as passed in part. P4 had counted three products from one source as independent. P6 had not been identified as known beforehand.
9. θ of the Grade 91 products and of CrMnFeCoNi had been evaluated away from the transition stress. The values 14 to 23 kJ/mol are replaced by 31 to 43 kJ/mol.
10. The modulus was normalised by the melting point of the steel and not by 1810 K as in the source. θ_μ had been about 10 % too high.
11. The rates of reference 35 are now read in 1/s. No table is affected except through A.
12. Several statements lacked conditions: s > 0 in Theorem 10, k in the example of Theorem 7, and the restriction of the simulation result to its own model.
