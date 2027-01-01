# Dependence of the creep exponent on composition, heat treatment and strength

Statistical analysis of <!-- =heats -->122<!-- = --> heats and <!-- =tests -->2,138<!-- = --> creep and
creep-rupture tests of 2.25Cr, 9Cr and 12Cr steels and Type 304 stainless steel. The creep exponent is
the slope of the logarithm of the creep rate, or of the reciprocal life, against the logarithm of the
stress. The analysis separates three causes of a difference in exponent between two tests: the stress
and the temperature, the strength of the heat, and a property of the heat that neither of these
describes.

The plan with the statements, the model and the criteria P19 to P23 was written before the exponents
were computed ([plan.md](plan.md)). Changes to it are listed [below](#changes-to-the-plan).

## Principal results

1. **Stress and temperature.** Within each of the four larger groups the exponent varies between tests
   by a factor of <!-- =ratio -->2 to 8<!-- = --> (5 % to 95 % quantiles). Stress and temperature alone, without any
   knowledge of the heat, determine <!-- =share -->63 to 78<!-- = --> % of the variance of its
   logarithm, and life (or creep rate) and temperature <!-- =lifeshare -->62 to 82<!-- = --> %. The
   exponent is that of the regression at the stress and temperature of each test.
2. **Strength.** For a composition left out of the fit, composition and heat treatment predict
   <!-- =s9 -->73<!-- = --> % of the variance of strength between heats for 9Cr steels,
   <!-- =s12 -->88<!-- = --> % for 12Cr steels and <!-- =s304 -->74<!-- = --> % for Type 304 at 593 °C.
   Other heats of the same grade are then usually still in the fit, and their mean alone predicts
   <!-- =g9 -->73<!-- = --> and <!-- =g12 -->79<!-- = --> % in the 9Cr and 12Cr groups. If a whole grade
   is left out, <!-- =o9 -->57<!-- = --> and <!-- =o12 -->20<!-- = --> % are predicted. Among the 12Cr
   steels with at least 0.1 % V, and for the 15 compositions of 2.25Cr steels, no predictive value was
   found.
3. **Exponent at equal life.** Heats of equal life still differ in exponent, with a standard deviation
   of <!-- =db2 -->9<!-- = --> % (2.25Cr), <!-- =db9 -->21<!-- = --> % (9Cr), <!-- =db12 -->30<!-- = -->
   % (12Cr) and <!-- =db304 -->15<!-- = --> % (Type 304, equal creep rate). Composition and treatment
   predict <!-- =b9all -->45 to 74<!-- = --> % of this variance for 9Cr steels and <!-- =b12all -->19 to 73<!-- = -->
   % for 12Cr steels, depending on the variant of the evaluation, and <!-- =ob9 -->23<!-- = --> and
   <!-- =ob12 -->50<!-- = --> % if a whole grade is left out.
4. **Single parameters.** Among the 9Cr steels with at least 0.1 % V, tungsten is associated with a
   higher exponent at equal life. Both methods of estimation give this result. The comparison was added
   after the data were seen, and tungsten is correlated there with silicon and molybdenum
   (<!-- =corW -->−0.70 to −0.69<!-- = -->). The 9Cr steels with vanadium have a higher exponent at equal life than
   those without in every planned variant. The size of this effect depends on the method
   (<!-- =b9V -->+11<!-- = --> % or <!-- =v1 -->+5<!-- = --> % per standard deviation), and it is not
   separated from the difference in strength.
5. **Basis of comparison.** An effect on the exponent can change sign with the quantity that is held
   equal. In the 12Cr steels the estimates for one standard deviation of vanadium are
   <!-- =a12V -->−12<!-- = --> % at equal stress, which is not established in every variant, and
   <!-- =b12V -->+15<!-- = --> % at equal life, which is not established.
6. **Number of quantities.** In the four larger groups one strength for each heat, constant in time,
   does not describe the difference between heats. At least one further quantity differs between heats.
   The data do not show whether it is a decrease of strength with time, a second mechanism of
   deformation, a threshold stress or damage.

## Definitions

- **Creep exponent** n: − ∂ ln t / ∂ ln σ at constant temperature, with the time to rupture t, or
  ∂ ln ε̇ᶜ / ∂ ln σ with the minimum creep rate ε̇ᶜ. The two are evaluated separately and not mixed.
- **Strength of a heat**: here the ratio of the stress at which the heat has a given life to the stress
  at which the average heat of the group has the same life. It is a ratio without dimension, and it can
  depend on the life.
- **Factor on strength**: a strength ratio that is the same at every life.
- **Factor on time**: a ratio of lives that is the same at every stress.
- **Exponent at equal stress, at equal life**: the exponents of two heats compared at the same stress,
  or at the stresses that give both heats the same life.

## Theorems

The theorems are proved in [`HeatFactors.lean`](HeatFactors.lean) without additional axioms. They are
stated for the creep rate at one temperature. For the life, 1/t replaces ε̇ᶜ.

1. **Factor on time.** On an interval of stress, the exponents of two heats are equal at equal stress if
   and only if their creep rates differ by one factor. (Condition: both rates are differentiable.)
2. **Factor on strength.** On an interval of creep rate that both heats reach, the exponents are equal
   at equal rate if and only if the stresses for equal rate differ by one factor. (Conditions: the
   stress is a continuous function of the rate, and the exponents exist and are not zero.)
3. **Both descriptions at once.** If the exponent does not decrease with stress, and a factor on
   strength other than 1 leaves the exponent at equal stress unchanged on an interval of ln σ at least
   as long as the logarithm of the factor, then the exponent is the same at all stresses of the
   interval. Without the first condition the statement is false: an exponent that is periodic in ln σ is
   a counterexample.
4. **Stronger heat.** Let a heat B differ from a heat A on an interval of stress only by a factor on
   strength S ≥ 1. If the exponent of A does not decrease with stress from the lower end of the interval
   divided by S to its upper end, the exponent of B at equal stress is not larger than that of A.
5. **Change of the strength ratio.** Under the conditions of Theorem 2 on continuity and on the
   exponents, the derivative of ln(s_B/s_A) with respect to ln ε̇ᶜ is 1/n_B − 1/n_A at equal rate, where
   s_A and s_B are the stresses at which the two heats creep with the rate ε̇ᶜ.

Theorem 5 states the meaning of the exponent at equal life. For one heat, 1/n is the relative decrease
of the rupture stress per unit of ln t. With constant exponents of 5 and 10 the rupture stress decreases
by 37 % and 21 % for each decade of life. This relation holds for every material and is no evidence of a
change of the material with time. An example without any change is

  ε̇ᶜ = (σ/S)¹² + 10⁻³ (σ/100 MPa)²

in relative units of ε̇ᶜ. For S = 150 MPa and S = 200 MPa the ratio of the stresses for equal rate is 1.33
at ε̇ᶜ = 1 and 1.21 at ε̇ᶜ = 10⁻³, where the exponents are 5.9 and 3.2.

## Data

<!-- groups -->
| Group | Heats | Compositions | Tests | Temperature, °C | Stress, MPa | Exponent, 5 % to 95 % (median) | Variance from stress and temperature | Variance from life (or rate) and temperature | Scatter of ln life or ln rate (repeated tests) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | 15 | 15 | 410 | 450 to 650 | 26 to 530 | 2.6 to 15.2 (5.5) | 76 % | 82 % | 0.39 (0.22) |
| 9Cr, life | 46 | 43 | 709 | 482 to 704 | 18 to 408 | 4.2 to 20.0 (9.0) | 78 % | 75 % | 0.38 (0.53) |
| 12Cr, life | 27 | 23 | 509 | 450 to 700 | 20 to 510 | 2.2 to 18.7 (8.0) | 63 % | 66 % | 0.49 (0.32) |
| 304 at 593 °C, rate | 17 | 17 | 175 | 593 | 35 to 345 | 7.4 to 15.8 (11.9) | 72 % | 62 % | 0.49 (0.46) |
| 2.25Cr-1Mo, rate | 8 | 8 | 174 | 454 to 649 | 21 to 545 | 1.7 to 12.8 (9.3) | 92 % | 78 % | 0.97 (0.98) |
| modified 9Cr-1Mo, rate | 9 | 9 | 161 | 427 to 650 | 74 to 436 | 0.8 to 32.9 (16.2) | 64 % | 79 % | 0.70 (0.36) |
<!-- /groups -->

The lives of the 2.25Cr, 9Cr and 12Cr steels are those of the compilation of Brun and Yoshida [1]. The
creep rates are those of the collection [creep-data](../creep-data), from [2] to [7]. A heat is one
composition with one heat treatment. The exponent is that of the regression at the stress and
temperature of each test. The last column compares the scatter of the regression with that of repeated
tests of one heat at one stress and temperature.

## Method

The logarithm of the life is a polynomial of the reduced stress and the temperature, common to all heats
of a group, with up to four constants for each heat: a factor on time k, a factor on strength m, a
departure of the activation energy q, and a relative departure of the exponent d. This is a nonlinear
mixed-effects regression. The heat constants are normally distributed, and their variances and
correlations are estimated by maximum likelihood ([`model.py`](model.py)).

- The strength and the exponent at equal life are m and d of the model with m, q and d. In this model
  equal reduced stress means equal life, apart from q.
- The exponent at equal stress is d of the model with k, q and d.
- The number of independent cases for an effect of composition is the number of compositions and not the
  number of tests. Effects are tested on the level of the compositions, with the error of each estimate
  ([`heatstats.py`](heatstats.py)).
- An effect is established (P21) if its t value exceeds the largest of all parameters in 95 % of 5,000
  random permutations, and if it reduces the error of prediction for compositions left out of the fit by
  at least 5 %.
- The planned variants are: lives from 100 h only, a polynomial of one degree more, and heats with at
  least 12 tests only.

## Results

### Factor on time and factor on strength (P19, P20)

<!-- factors -->
| Group | AICc, strength minus time, as planned (P19) | The same with an activation energy for each heat | Better single factor in the second comparison | Free exponent at equal life | Free exponent at equal stress | Free exponent beside both factors, independent (P20) | Free exponent beside both factors, correlated |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | −152 | −55 | strength | 39 (4) | 90 (3) | 96 (6) | 203 (13) |
| 9Cr, life | −69 | −4 | not distinguished | 190 (3) | 187 (5) | 0 (5) | 104 (13) |
| 12Cr, life | −121 | −98 | strength | 137 (5) | 151 (3) | 48 (2) | 110 (13) |
| 304 at 593 °C, rate | −4 | −4 | not distinguished | 19 (3) | 24 (4) | 22 (4) | 28 (11) |
| 2.25Cr-1Mo, rate | −4 | −6 | not distinguished | 2 (5) | 5 (4) | 2 (5) | 4 (13) |
| modified 9Cr-1Mo, rate | −27 | −25 | strength | 1 (5) | 18 (4) | 1 (5) | 9 (13) |
<!-- /factors -->

The second column is the difference of the information criterion AICc between the two single factors.
The following columns give twice the gain in the logarithm of the likelihood when the exponent of each
heat is free, and in brackets the value that is exceeded by chance in 1 % of cases (simulated; for the
last column from the χ² distribution).

- A factor on strength is the better single description in three of six groups, and no group favours a
  factor on time in the planned evaluation. In the 9Cr group the order is not stable: in two variants a
  factor on time is better by 18 and 19.
- A single factor does not describe the four larger groups. Their heats differ in exponent both at equal
  stress and at equal life.
- For modified 9Cr-1Mo steel, a single grade, a factor on strength is not rejected: no difference of
  exponents was found at equal creep rate, whereas they differ at equal stress. Nine heats do not prove
  that the exponents are equal. With a polynomial of one degree more and correlated heat constants a
  further difference is found, so that this result depends on the model.
- The two factors together do not describe the four larger groups if the heat constants may be
  correlated. With independent constants, as planned, the 9Cr group is an exception.

### Differences between heats and their prediction (P22)

<!-- spreads -->
| Group | Quantity | Standard deviation between heats | Detectable effect | Predicted, linear | Predicted, nonlinear | Linear, all variants | Largest possible | Mean of the other heats of the grade | Grade left out, linear |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | strength | 6 % | 5 % | 0.01 | 0.12 | −0.04 to 0.06 | 0.90 |  |  |
| 2.25Cr, life | exponent at equal stress | 10 % | 8 % | −0.14 | −0.03 | −0.14 to −0.09 | 0.92 |  |  |
| 2.25Cr, life | exponent at equal life | 9 % | 7 % | −0.05 | −0.19 | −0.10 to −0.00 | 0.85 |  |  |
| 9Cr, life | strength | 37 % | 20 % | 0.73 | 0.78 | 0.72 to 0.91 | 1.00 | 0.73 | 0.57 |
| 9Cr, life | exponent at equal stress | 13 % | 7 % | 0.20 | 0.23 | −0.07 to 0.22 | 0.88 | −0.04 | 0.12 |
| 9Cr, life | exponent at equal life | 21 % | 11 % | 0.54 | 0.63 | 0.45 to 0.74 | 0.93 | 0.46 | 0.23 |
| 12Cr, life | strength | 43 % | 30 % | 0.88 | 0.86 | 0.84 to 0.88 | 1.00 | 0.79 | 0.20 |
| 12Cr, life | exponent at equal stress | 19 % | 13 % | 0.73 | 0.68 | 0.61 to 0.73 | 0.94 | 0.64 | 0.26 |
| 12Cr, life | exponent at equal life | 30 % | 22 % | 0.73 | 0.71 | 0.19 to 0.73 | 0.96 | 0.57 | 0.50 |
| 304 at 593 °C, rate | strength | 12 % | 8 % | 0.74 | 0.74 | 0.74 to 0.76 | 0.97 |  |  |
| 304 at 593 °C, rate | exponent at equal stress | 14 % | 14 % | −0.05 | −0.11 | −0.05 to −0.03 | 0.57 |  |  |
| 304 at 593 °C, rate | exponent at equal life | 15 % | 15 % | 0.33 | 0.31 | 0.03 to 0.33 | 0.57 |  |  |
<!-- /spreads -->

"Predicted" is the fraction of the mean squared departure between compositions that is predicted for a
composition left out of the fit. Zero or less means no predictive value. "Largest possible" is the
fraction that the errors of the estimates permit. "Detectable effect" is the effect of one standard
deviation of a parameter that the evaluation finds with a probability of 80 %. A nonlinear regression
(Gaussian process) predicts no better than a linear one within the differences between the variants.

### Effects of single parameters (P21)

<!-- parameters -->
| Group | Parameter | Range | Standard deviation | strength | exponent at equal stress | exponent at equal life |
| --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | Al | 0.001 to 0.039 | 0.0095 | +5 % (once) | (−7 %) | (−6 %) |
| 9Cr, life | Si | 0.02 to 0.86 | 0.21 | **−21 %** | (0 %) | (−9 %) |
| 9Cr, life | P | 0.001 to 0.025 | 0.007 | **−17 %** | (+1 %) | (−6 %) |
| 9Cr, life | Cr | 8.32 to 10.5 | 0.55 | (+13 %) | −6 % (once) | (−2 %) |
| 9Cr, life | W | 0.01 to 3.93 | 0.88 | (+17 %) | (+3 %) | +12 % (once) |
| 9Cr, life | V | 0.01 to 0.24 | 0.09 | **+31 %** | (+3 %) | **+11 %** |
| 9Cr, life | B | 0.0003 to 0.004 | 0.00092 | (+15 %) | (+4 %) | +13 % (once) |
| 9Cr, life | normalising temperature | 899.9 to 1180 | 70 | **+33 %** | (0 %) | (+9 %) |
| 9Cr, life | tempering parameter | 17.53 to 22.32 | 1.2 | (−10 %) | +7 % (once) | (+4 %) |
| 9Cr, life | Mo + W/2 | 0.105 to 2.1 | 0.43 | **+21 %** | (0 %) | (+7 %) |
| 9Cr, life | N bound by V and Nb | 0.07143 to 7.995 | 1.9 | **+23 %** | (+3 %) | (+10 %) |
| 12Cr, life | C | 0.078 to 0.23 | 0.05 | (+11 %) | −12 % (once) | (−9 %) |
| 12Cr, life | Si | 0.04 to 0.53 | 0.14 | (−15 %) | (−7 %) | −23 % (once) |
| 12Cr, life | Mo | 0.04 to 2.04 | 0.65 | **+31 %** | (−11 %) | (+4 %) |
| 12Cr, life | W | 0.01 to 2.6 | 0.76 | **+36 %** | (−3 %) | +24 % (once) |
| 12Cr, life | Ni | 0.06 to 2 | 0.39 | (+17 %) | −11 % (once) | (−2 %) |
| 12Cr, life | V | 0.01 to 0.28 | 0.11 | **+48 %** | −12 % (once) | (+15 %) |
| 12Cr, life | normalising temperature | 919.9 to 1080 | 43 | **+44 %** | (−6 %) | +23 % (once) |
| 12Cr, life | Mo + W/2 | 0.045 to 2.045 | 0.71 | **+48 %** | −11 % (once) | (+15 %) |
| 12Cr, life | N bound by V and Nb | 0.2503 to 4.702 | 1.4 | **+33 %** | (−1 %) | +25 % (once) |
| 304 at 593 °C, rate | Nb | 0.001 to 0.02 | 0.0056 | **+10 %** | (+9 %) | (+12 %) |
| 304 at 593 °C, rate | tensile strength | 321 to 368.8 | 14 | **+10 %** | (+3 %) | (+8 %) |
<!-- /parameters -->

The last three columns give the change for an increase of the parameter by one standard deviation.
**Bold**: established in every planned variant that can be evaluated. "Once": established as planned,
but not in every variant. Brackets: not established. Contents are in mass %, the normalising temperature
in °C, the tempering parameter T (20 + log t) in 1,000 K with t in hours, the nitrogen bound by V and Nb
in mmol per 100 g, the tensile strength in MPa at 593 °C.

The parameters are correlated with each other. In the 9Cr group, vanadium, nitrogen, niobium and the
normalising temperature vary together (correlation coefficients <!-- =corV -->0.57 to 0.80<!-- = -->),
because modified grades differ from plain 9Cr-1Mo steel in all of them. In the 12Cr group the same holds
for V and Mo + W/2, and for W and the normalising temperature. The regression cannot assign an effect to
one of them.

Many of the contents in the source [1] are probably entered values and not analyses, such as 0.0003 % B,
0.01 % W and 0.01 % V, which occur in many heats.

An effect of grain size in Type 304 cannot be examined with these data. Most heats were tested in the
as-received and in the reannealed condition with different grain sizes, and the two are evaluated
together.

### Effects in the regression of the tests

<!-- onestep -->
| Group | Quantity | Parameter | Effect from the values of the heats | Effect in the regression of the tests | Twice the gain in ln likelihood (5 % limit 3.8) |
| --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | strength | Al | +5 % | +4 ± 1 % | 5.9 |
| 9Cr, life | strength | normalising temperature | +33 % | +26 ± 3 % | 40.5 |
| 9Cr, life | strength | V | +31 % | +23 ± 4 % | 22.8 |
| 9Cr, life | strength | Si | −21 % | −19 ± 3 % | 23.1 |
| 9Cr, life | strength | N bound by V and Nb | +23 % | +18 ± 4 % | 13.8 |
| 9Cr, life | strength | P | −17 % | −16 ± 3 % | 16.4 |
| 9Cr, life | strength | Mo + W/2 | +21 % | +14 ± 4 % | 7.8 |
| 9Cr, life | exponent at equal stress | tempering parameter | +7 % | +7 ± 1 % | 18.1 |
| 9Cr, life | exponent at equal stress | Cr | −6 % | −7 ± 1 % | 20.3 |
| 9Cr, life | exponent at equal life | B | +13 % | +6 ± 2 % | 8.7 |
| 9Cr, life | exponent at equal life | W | +12 % | +7 ± 2 % | 17.0 |
| 9Cr, life | exponent at equal life | V | +11 % | +5 ± 2 % | 3.5 |
| 9Cr, life, at least 0.1 % V | strength | Cr | +12 % | +11 ± 2 % | 14.7 |
| 9Cr, life, at least 0.1 % V | strength | W | +11 % | +17 ± 2 % | 21.0 |
| 9Cr, life, at least 0.1 % V | strength | Mo + W/2 | +10 % | +9 ± 3 % | 7.4 |
| 9Cr, life, at least 0.1 % V | exponent at equal stress | tempering parameter | +10 % | +8 ± 2 % | 14.9 |
| 9Cr, life, at least 0.1 % V | exponent at equal stress | Cr | −9 % | −6 ± 2 % | 6.5 |
| 9Cr, life, at least 0.1 % V | exponent at equal life | W | +13 % | +13 ± 2 % | 31.2 |
| 9Cr, life, at least 0.1 % V | exponent at equal life | B | +12 % | +5 ± 2 % | 4.8 |
| 12Cr, life | strength | V | +48 % | +30 ± 5 % | 22.2 |
| 12Cr, life | strength | Mo + W/2 | +48 % | +37 ± 5 % | 31.7 |
| 12Cr, life | strength | normalising temperature | +44 % | +32 ± 7 % | 7.5 |
| 12Cr, life | strength | W | +36 % | +16 ± 7 % | 1.4 |
| 12Cr, life | strength | N bound by V and Nb | +33 % | +8 ± 7 % | 0.2 |
| 12Cr, life | strength | Mo | +31 % | +24 ± 6 % | 15.5 |
| 12Cr, life | exponent at equal stress | C | −12 % | −9 ± 2 % | 17.6 |
| 12Cr, life | exponent at equal stress | V | −12 % | −12 ± 3 % | 9.8 |
| 12Cr, life | exponent at equal stress | Mo + W/2 | −11 % | −12 ± 3 % | 5.2 |
| 12Cr, life | exponent at equal stress | Ni | −11 % | −5 ± 3 % | 2.3 |
| 12Cr, life | exponent at equal life | N bound by V and Nb | +25 % | +23 ± 3 % | 21.4 |
| 12Cr, life | exponent at equal life | W | +24 % | +21 ± 4 % | 15.0 |
| 12Cr, life | exponent at equal life | Si | −23 % | −17 ± 3 % | 20.4 |
| 12Cr, life | exponent at equal life | normalising temperature | +23 % | +25 ± 4 % | 9.2 |
| 12Cr, life, at least 0.1 % V | exponent at equal stress | tempering parameter | +16 % | +18 ± 3 % | 18.3 |
| 304 at 593 °C, rate | strength | tensile strength | +10 % | +8 ± 1 % | 17.1 |
| 304 at 593 °C, rate | strength | Nb | +10 % | +9 ± 2 % | 11.4 |
<!-- /onestep -->

In the first method the strength and the exponent of each heat are estimated, and these values are
related to one parameter. In the second the parameter enters the regression of the tests. The second
method is more sensitive where heats with few tests have uncertain values. The two agree for most
effects. For vanadium in the 9Cr steels (exponent at equal life), for tungsten and bound nitrogen in the
12Cr steels (strength), and for nickel in the 12Cr steels (exponent at equal stress) the second method
does not confirm the effect at the 5 % level.

### Steels with vanadium only

This comparison was added after the data were seen. It contains the 9Cr and 12Cr steels with at least
0.1 % V.

<!-- grades -->
| Group | Parameter | strength | exponent at equal stress | exponent at equal life |
| --- | --- | --- | --- | --- |
| 9Cr, life | Si | −7 % (t = −2.4) | +3 % (t = 1.1) | −2 % (t = −0.5) |
| 9Cr, life | P | −5 % (t = −1.5) | −1 % (t = −0.4) | −6 % (t = −1.7) |
| 9Cr, life | Cr | +12 % (t = 4.1, established) | −9 % (t = −3.5, established) | −2 % (t = −0.5) |
| 9Cr, life | W | +11 % (t = 3.8, established) | +3 % (t = 0.9) | +13 % (t = 4.6, established) |
| 9Cr, life | V | −8 % (t = −2.9) | +3 % (t = 1.0) | −5 % (t = −1.4) |
| 9Cr, life | B | +7 % (t = 2.2) | +3 % (t = 1.1) | +12 % (t = 3.6, established) |
| 9Cr, life | normalising temperature | +2 % (t = 0.6) | −2 % (t = −0.6) | −1 % (t = −0.3) |
| 9Cr, life | tempering parameter | −6 % (t = −1.7) | +10 % (t = 4.4, established) | +8 % (t = 2.3) |
| 9Cr, life | Mo + W/2 | +10 % (t = 3.5, established) | −2 % (t = −0.6) | +7 % (t = 1.8) |
| 9Cr, life | N bound by V and Nb | −3 % (t = −0.9) | +2 % (t = 0.8) | −1 % (t = −0.1) |
| 12Cr, life | C | 0 % (t = −0.1) | −11 % (t = −2.5) | −14 % (t = −1.9) |
| 12Cr, life | Si | −3 % (t = −0.6) | −15 % (t = −3.5) | −21 % (t = −3.6) |
| 12Cr, life | Mo | −7 % (t = −1.7) | −3 % (t = −0.5) | −14 % (t = −1.9) |
| 12Cr, life | W | +13 % (t = 3.4) | +2 % (t = 0.4) | +17 % (t = 2.6) |
| 12Cr, life | Ni | −6 % (t = −1.2) | −9 % (t = −1.8) | −15 % (t = −2.2) |
| 12Cr, life | V | −11 % (t = −3.2) | −1 % (t = −0.2) | −12 % (t = −1.6) |
| 12Cr, life | normalising temperature | +14 % (t = 3.7) | +2 % (t = 0.3) | +14 % (t = 2.0) |
| 12Cr, life | tempering parameter | −2 % (t = −0.4) | +16 % (t = 4.6, established) | +20 % (t = 3.3) |
| 12Cr, life | Mo + W/2 | +1 % (t = 0.1) | −2 % (t = −0.4) | −5 % (t = −0.6) |
| 12Cr, life | N bound by V and Nb | +2 % (t = 0.4) | +13 % (t = 2.5) | +17 % (t = 2.4) |
<!-- /grades -->

The effects of vanadium, bound nitrogen, normalising temperature, silicon and phosphorus on strength are
not established among these steels, and that of vanadium has the opposite sign. In the whole groups
these parameters therefore reflect, at least in part, the difference between grades. Tungsten and
chromium retain an effect in the 9Cr steels: tungsten on strength and on the exponent at equal life,
chromium on strength and on the exponent at equal stress. The effect of the tempering parameter on the
exponent at equal stress is found in both groups. Within the 9Cr steels with vanadium, tungsten is
correlated with silicon and molybdenum (correlation coefficients <!-- =corW -->−0.70 to −0.69<!-- = -->).

### Strength of the heats and duration

<!-- durations -->
| Group | Series | Short life | Long life |
| --- | --- | --- | --- |
| 2.25Cr, life | 37 | 0.13 | 0.13 |
| 9Cr, life | 34 | 0.38 | 0.44 |
| 12Cr, life | 41 | 0.39 | 0.42 |
| 304 at 593 °C, rate | 5 | 0.10 | 0.16 |
<!-- /durations -->

The table gives the standard deviation of ln strength between heats at two lives: 300 h and 10,000 h,
and for Type 304 creep rates of 0.1 and 0.001 % per hour. Only series of one heat at one temperature
that contain both lives are used, and the values are interpolated between neighbouring tests. The heats
differ more at the long life in the 9Cr steels and in Type 304. In the 2.25Cr and 12Cr steels there is
hardly a difference. By Theorem 5 a strength ratio that changes with life and different exponents at
equal life are one and the same statement; the strength ratio of two heats can change although the
spread of the group does not.

### Independent data (P23)

Of the effects on life that are established in every variant, two can be examined in the creep rates of
modified 9Cr-1Mo steel, a group of nine heats. The effect of Mo + W/2 on strength has the same sign for
Mo (t = 2.1), and that of Si does not (t = 1.0, opposite sign). The effect of vanadium on the exponent
cannot be examined, because its content is known for too few heats with creep rates.

### Logistic regression

Logistic regression describes the probability of an outcome with two values. The exponent is a
continuous quantity, and the models above are therefore linear or nonlinear regressions. Logistic
regression was applied to one question with two outcomes: does the life of a heat fall below the common
curve at low stress, after its own strength and exponent are taken into account?

<!-- outcomes -->
| Group | Compositions with early loss of strength | Parameter with the largest score | Adjusted p value | Area under the curve, left out |
| --- | --- | --- | --- | --- |
| 2.25Cr, life | 5 of 15 | Mn | 0.88 | 0.04 |
| 9Cr, life | 9 of 43 | Mo + W/2 | 0.13 | 0.47 |
| 12Cr, life | 5 of 23 | Co | 0.45 | 0.27 |
| 304 at 593 °C, rate | 2 of 17 | tensile strength | 0.28 | 0.80 |
<!-- /outcomes -->

No parameter is related to this outcome. The area under the curve is 0.5 for a prediction without value.

## Interpretation

- **Position on the curve.** Most of the variation of the exponent within a group is given by the stress
  and the temperature, or by the life and the temperature. Neither pair is consistently the better one.
  Without the strength of a heat, its exponent at a given stress is known to within
  <!-- =da2 -->10<!-- = --> to <!-- =da12 -->19<!-- = --> % (one standard deviation between heats).
- **Strength.** Composition and heat treatment predict most of the variance of strength in three groups,
  mainly because they identify the grade. The exponent at equal stress is predicted well only for the
  12Cr steels. In the 9Cr steels several parameters have an established effect on strength and none of
  these has one on the exponent at equal stress.
- **Further quantity.** A description in which the stress enters only through the ratio to one strength
  of the heat, constant in time, is not sufficient for the 2.25Cr, 9Cr and 12Cr groups and Type 304 at
  593 °C. A theory of the exponent has to contain a second quantity that differs between heats. The
  regression does not identify it. A decrease of strength with time is one possibility. Two mechanisms
  of deformation with different exponents, a threshold stress, and a life governed by damage are others.
- **Vanadium.** The 9Cr steels with at least 0.1 % V tend to have a higher exponent at equal life than
  those with less. The latter include plain 9Cr-1Mo steel and steels with other contents of Mo and W.
  Most tests of the steels with vanadium have lives below 10,000 h, and the result does not extend to
  design lives. An early decrease of the creep strength of Grade 91 steel at long times has been
  reported in the literature and is not contradicted here.

## Changes to the plan

- Statement 3 of the plan is false as written there. It needs the condition that the exponent does not
  decrease with stress.
- The plan assumed independent heat constants. The first fits showed strong correlations, and the result
  depends on the origin of ln σ if they are neglected. Correlated constants were added, and the strength
  and the exponents are taken from the models with correlated constants. The planned test with
  independent constants is given beside it.
- The likelihood has several maxima. Fits from one starting point gave a larger model a smaller
  likelihood. Every fit now begins at several points. The likelihood was compared with importance
  sampling without linearisation. The two agree in the four larger groups as planned. For the full model
  of modified 9Cr-1Mo steel, which did not converge, they do not, and the exponents of this group are
  taken from the converged model with the lowest AICc.
- The separation into strength, exponent at equal stress and exponent at equal life was made after the
  first fits, because in the full model the exponents at equal stress and at equal life both depend on
  d, k and m together.
- With the model of the plan (k, m, q and d independent), the parameters that affect strength are mostly
  the same, and no parameter has an established effect on d in any group as planned.
- The comparison among steels with vanadium was added after the data were seen.
- The limit for the outcome of the logistic regression (one standard error) was set after the plan.
- In Type 304 only two heats have 12 tests, so that this variant is not evaluated.
- P19 was planned with one factor for each heat and nothing else. Table "Factor on time and factor on
  strength" gives this comparison and a second one in which each heat also has its own activation
  energy. The preference for a factor on strength in the 9Cr group is lost in the second.
- P20 was evaluated for the planned data set only and not for the variants.
- After the reviews one of two 9Cr heats with the same tests was removed, seven tests of Types 304 and
  316 given by two sources were recognised as duplicates, and aged and mill-annealed tests of Type 304
  were left out. The effect in the regression of the tests, the prediction for grades left out, the
  spread at two lives from interpolation, and the share of variance from life and temperature were
  added.

## Limitations

- The study is observational. The composition of the heats was not varied on purpose, and the parameters
  are correlated.
- Grades are not separated within the 9Cr and 12Cr groups, except by the comparison with vanadium.
- The source of the lives [1] does not state the original reports of each test, and its grain size is
  not given. Values that were interpolated by the producers may remain among the tests.
- The number of heats is small for the number of parameters: 15 to 47 heats and 15 to 22 parameters.
- The tests of each heat cover different ranges of stress and life. Heats with and without vanadium were
  tested in different ranges.
- The normal distribution of the heat constants is assumed.
- The common curve is a polynomial. At the lowest stresses of two heats of Type 304 its exponent is
  negative, which is not physical. The fitted exponent decreases with stress in part of the range of
  some heats of 2.25Cr steel and Type 304, so that the condition of Theorems 3 and 4 is not met there.
- No value is predicted outside the range of the tests, and no result is a basis for extrapolation.

## Known results and contribution

Known: models of creep by dislocation motion predict exponents of about 3 to 5, and much larger values
are often measured [10, p. 15]. The strength of Type 304 heats increases with tensile strength [2] and
with residual niobium [8]. These results are found again here with a different method and serve as a
check. For Grade 91, the correlation of life with segregation of chromium has been reported to become
stronger at low stress [9].

No published regression was identified that separates the effects of composition on strength from those
on the exponent, or that states the comparison at equal stress and at equal life. The search covered
titles and abstracts only and was not exhaustive.

## Files

Errors found in the reviews, and their correction, are listed in [`corrections.md`](corrections.md).

| File | Content |
|---|---|
| [`plan.md`](plan.md) | Statements, model and criteria before the evaluation |
| [`HeatFactors.lean`](HeatFactors.lean) | Theorems 1 to 5 with examples |
| [`groups.py`](groups.py) | Selection of the tests and the parameters |
| [`model.py`](model.py) | Mixed-effects regression |
| [`heatstats.py`](heatstats.py) | Permutation, left-out compositions, simulation, logistic regression |
| [`evaluate.py`](evaluate.py) | All groups and variants. Writes `results.json` |
| [`report.py`](report.py) | Writes the numbers into this page and into [`theory.html`](theory.html) |

Run [`../creep-data/fetch_map.py`](../creep-data/fetch_map.py), then `evaluate.py`, `report.py` and
[`draw.js`](draw.js), which writes the finished drawings into the page, so that they are visible without a script.
NumPy and SciPy are needed.

## References

1. F. Brun and T. Yoshida, MAP_DATA_CREEP_RUPTURE, Materials Algorithms Project, University of
   Cambridge, <https://www.phase-trans.msm.cam.ac.uk/map/data/materials/creeprupt-b.html>.
2. V. K. Sikka, M. K. Booker and C. R. Brinkman, ORNL-5285, 1977, doi 10.2172/7087796.
3. V. K. Sikka, H. E. McCoy, M. K. Booker and C. R. Brinkman, J. Pressure Vessel Technol. 97, 1975,
   243–251, doi 10.1115/1.3454303.
4. H. E. McCoy, ORNL/TM-12429.
5. R. L. Klueh, CONF-740606-9.
6. T. Asayama and Y. Tachibana, DOE/ID14712-5.
7. C. R. Brinkman, ORNL/TM-10504. The full references of [2] to [7] are in
   [`references.bib`](../creep-data/references.bib).
8. V. K. Sikka, A. J. Moorhead and C. R. Brinkman, Influence of small amounts of niobium on mechanical
   and corrosion properties of Type 304 stainless steel, ASTM, 1979, 69–102, doi 10.1520/STP38354S
   (abstract).
9. K. Sawada et al., Effect of initial microstructure on creep strength of ASME Grade T91 steel, ISIJ
   Int. 60, 2020, 382–391, doi 10.2355/isijinternational.ISIJINT-2019-358.
10. G. A. Webster, R. A. Ainsworth, High Temperature Component Life Assessment, Chapman & Hall, London,
    1994.