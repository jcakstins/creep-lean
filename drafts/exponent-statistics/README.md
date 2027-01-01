# Dependence of the creep exponent on composition, heat treatment and strength

Statistical analysis of <!-- =heats -->123<!-- = --> heats and <!-- =tests -->2,157<!-- = --> creep and creep-rupture tests
of 2.25Cr, 9Cr and 12Cr steels and Type 304 stainless steel. The creep exponent is the slope of the
logarithm of the creep rate, or of the reciprocal life, against the logarithm of the stress. The
analysis separates three causes of a difference in exponent between two tests: the stress and the
temperature, the strength of the heat, and a property of the heat that neither of these describes.

The plan with the statements, the model and the criteria P19 to P23 was written before the exponents
were computed ([plan.md](plan.md)). Changes to it are listed [below](#changes-to-the-plan).

## Principal results

1. **Stress and temperature.** Within each group the exponent varies between tests by a factor of
   <!-- =ratio -->3 to 15<!-- = --> (5 % to 95 % quantiles). Stress and temperature alone, without any knowledge of the heat,
   determine <!-- =share -->56 to 77<!-- = --> % of the variance of its logarithm.
2. **Strength.** Composition and heat treatment predict <!-- =s9 -->70<!-- = --> % of the variance of strength between
   heats for 9Cr steels, <!-- =s12 -->88<!-- = --> % for 12Cr steels and <!-- =s304 -->75<!-- = --> % for Type 304 at 593 °C, for
   compositions left out of the fit. For 2.25Cr steels they predict nothing.
3. **Exponent at equal life.** Heats of equal life still differ in exponent, with a standard deviation
   of <!-- =db2 -->9<!-- = --> % (2.25Cr), <!-- =db9 -->21<!-- = --> % (9Cr), <!-- =db12 -->30<!-- = --> % (12Cr) and <!-- =db304 -->15<!-- = --> %
   (Type 304, equal creep rate). Composition and treatment predict <!-- =b9all -->45 to 74<!-- = --> % of this variance for
   9Cr steels and <!-- =b12all -->19 to 73<!-- = --> % for 12Cr steels, depending on the variant of the evaluation.
4. **Single parameters.** One effect on the exponent at equal life is found in every planned variant:
   9Cr steels with vanadium have a higher exponent than those without. It is a difference between
   grades. Among the 9Cr steels with at least 0.1 % V, tungsten raises the exponent at equal life. This
   last comparison was added after the data were seen.
5. **Basis of comparison.** An effect on the exponent has no sign without a statement of what is held
   equal. In the 12Cr steels vanadium lowers the exponent at equal stress by <!-- =a12V -->−11<!-- = --> % per standard
   deviation and changes it by <!-- =b12V -->+16<!-- = --> % at equal life. Theorem 4 gives the reason for the first
   sign: a stronger heat is at a smaller fraction of its strength.

## Definitions

- **Creep exponent** n: − ∂ ln t / ∂ ln σ at constant temperature, with the time to rupture t, or
  ∂ ln R / ∂ ln σ with the minimum creep rate R. The two are evaluated separately and not mixed.
- **Strength of a heat**: here the ratio of the stress at which the heat has a given life to the stress
  at which the average heat of the group has the same life. It is a ratio without dimension, and it can
  depend on the life.
- **Factor on strength**: a strength ratio that is the same at every life.
- **Factor on time**: a ratio of lives that is the same at every stress.
- **Exponent at equal stress, at equal life**: the exponents of two heats compared at the same stress,
  or at the stresses that give both heats the same life.

## Theorems

The theorems are proved in [`HeatFactors.lean`](HeatFactors.lean) without additional axioms. They are
stated for the creep rate at one temperature. For the life, 1/t replaces R.

1. **Factor on time.** On an interval of stress, the exponents of two heats are equal at equal stress
   if and only if their creep rates differ by one factor. (Condition: both rates are differentiable.)
2. **Factor on strength.** On an interval of creep rate that both heats reach, the exponents are equal
   at equal rate if and only if the stresses for equal rate differ by one factor. (Conditions: the
   stress is a continuous function of the rate, and the exponents exist and are not zero.)
3. **Both descriptions at once.** If the exponent does not decrease with stress, and a factor on
   strength leaves the exponent at equal stress unchanged on an interval of ln σ at least as long as the
   logarithm of the factor, then the exponent is the same at all stresses of the interval. Without the
   first condition the statement is false: an exponent that is periodic in ln σ is a counterexample.
4. **Stronger heat.** If the exponent does not decrease with stress and a heat differs from another
   only by a factor on strength of at least 1, its exponent at equal stress is not larger.
5. **Change of the strength ratio.** The derivative of the logarithm of the strength ratio of two heats
   with respect to ln R is the difference of their reciprocal exponents at equal rate.

Theorem 5 gives the exponent at equal life a direct meaning. The reciprocal 1/n is the relative loss of
strength for an increase of ln t by 1. Two heats with n = 5 and n = 10 at equal life lose 20 % and 10 %.
A parameter that raises the exponent at equal life is therefore a parameter that slows the loss of
strength with time.

## Data

<!-- groups -->
| Group | Heats | Compositions | Tests | Temperature, °C | Stress, MPa | Exponent, 5 % to 95 % (median) | Variance from stress and temperature | Scatter of ln life or ln rate (repeated tests) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | 15 | 15 | 410 | 450 to 650 | 26 to 530 | 2.6 to 15.2 (5.5) | 76 % | 0.39 (0.22) |
| 9Cr, life | 47 | 44 | 718 | 482 to 704 | 18 to 408 | 4.1 to 20.0 (9.0) | 77 % | 0.38 (0.53) |
| 12Cr, life | 27 | 23 | 509 | 450 to 700 | 20 to 510 | 2.2 to 18.7 (8.0) | 63 % | 0.49 (0.32) |
| 304 at 593 °C, rate | 17 | 17 | 185 | 593 | 35 to 345 | 5.9 to 16.1 (11.9) | 71 % | 0.49 (0.45) |
| 2.25Cr-1Mo, rate | 8 | 8 | 174 | 454 to 649 | 21 to 545 | 2.4 to 16.7 (9.3) | 72 % | 0.97 (0.98) |
| modified 9Cr-1Mo, rate | 9 | 9 | 161 | 427 to 650 | 74 to 436 | 2.5 to 36.6 (14.4) | 56 % | 0.70 (0.36) |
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
| Group | AICc, strength minus time | P19: better single factor | Exponents equal at equal life? | Exponents equal at equal stress? | P20: described by both factors, independent? | Described by both factors, correlated? |
| --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | −55 | strength | 39 (4) | 90 (3) | 96 (6) | 203 (13) |
| 9Cr, life | −6 | not distinguished | 189 (4) | 187 (6) | 0 (4) | 102 (13) |
| 12Cr, life | −98 | strength | 137 (5) | 151 (3) | 48 (2) | 110 (13) |
| 304 at 593 °C, rate | −7 | not distinguished | 22 (2) | 21 (4) | 24 (3) | 31 (11) |
| 2.25Cr-1Mo, rate | −6 | not distinguished | 2 (5) | 5 (4) | 2 (5) | 4 (13) |
| modified 9Cr-1Mo, rate | −25 | strength | 1 (5) | 18 (4) | 1 (5) | 9 (13) |
<!-- /factors -->

The second column is the difference of the information criterion AICc between the two single factors.
The following columns give twice the gain in the logarithm of the likelihood when the exponent of each
heat is free, and in brackets the value that is exceeded by chance in 1 % of cases (simulated; for the
last column from the χ² distribution).

- A factor on strength is the better single description in three of six groups, and no group favours a
  factor on time as planned. In the 9Cr group the order is not stable: in two variants a factor on time
  is better by 18 and 19.
- A single factor does not describe the four larger groups. Their heats differ in exponent both at equal
  stress and at equal life.
- For modified 9Cr-1Mo steel, a single grade, a factor on strength is sufficient at equal creep rate
  while the exponents differ at equal stress. This is the case of Theorem 2. With a polynomial of one
  degree more and correlated heat constants a further difference is found, so that this result depends on
  the model.
- The two factors together do not describe the four larger groups if the heat constants may be
  correlated. With independent constants, as planned, the 9Cr group is an exception.

### Differences between heats and their prediction (P22)

<!-- spreads -->
| Group | Quantity | Standard deviation between heats | Detectable effect | Predicted, linear | Predicted, nonlinear | Linear, all variants | Largest possible |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2.25Cr, life | strength | 6 % | 7 % | 0.01 | 0.12 | −0.04 to 0.06 | 0.90 |
| 2.25Cr, life | exponent at equal stress | 10 % | 12 % | −0.14 | −0.03 | −0.14 to −0.09 | 0.92 |
| 2.25Cr, life | exponent at equal life | 9 % | 11 % | −0.05 | −0.19 | −0.10 to −0.00 | 0.85 |
| 9Cr, life | strength | 36 % | 23 % | 0.70 | 0.76 | 0.69 to 0.91 | 1.00 |
| 9Cr, life | exponent at equal stress | 13 % | 8 % | 0.21 | 0.26 | −0.07 to 0.23 | 0.88 |
| 9Cr, life | exponent at equal life | 21 % | 13 % | 0.50 | 0.63 | 0.45 to 0.74 | 0.93 |
| 12Cr, life | strength | 43 % | 40 % | 0.88 | 0.86 | 0.84 to 0.88 | 1.00 |
| 12Cr, life | exponent at equal stress | 19 % | 17 % | 0.73 | 0.68 | 0.61 to 0.73 | 0.94 |
| 12Cr, life | exponent at equal life | 30 % | 31 % | 0.73 | 0.71 | 0.19 to 0.73 | 0.96 |
| 304 at 593 °C, rate | strength | 12 % | 12 % | 0.75 | 0.75 | 0.75 | 0.97 |
| 304 at 593 °C, rate | exponent at equal stress | 13 % | 21 % | 0.02 | −0.03 | 0.02 to 0.04 | 0.54 |
| 304 at 593 °C, rate | exponent at equal life | 15 % | 22 % | 0.30 | 0.30 | 0.30 | 0.59 |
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
| 9Cr, life | Si | 0.02 to 0.86 | 0.2 | **−20 %** | (0 %) | (−9 %) |
| 9Cr, life | P | 0.001 to 0.025 | 0.007 | **−17 %** | (+1 %) | (−6 %) |
| 9Cr, life | Cr | 8.32 to 10.5 | 0.55 | (+12 %) | −6 % (once) | (−2 %) |
| 9Cr, life | W | 0.01 to 3.93 | 0.87 | (+17 %) | (+3 %) | +12 % (once) |
| 9Cr, life | V | 0.01 to 0.24 | 0.09 | **+30 %** | (+3 %) | **+12 %** |
| 9Cr, life | B | 0.0003 to 0.004 | 0.00097 | (+14 %) | (+3 %) | +12 % (once) |
| 9Cr, life | normalising temperature | 899.9 to 1180 | 69 | **+32 %** | (0 %) | (+10 %) |
| 9Cr, life | tempering parameter | 17.53 to 22.32 | 1.2 | (−10 %) | +7 % (once) | (+4 %) |
| 9Cr, life | Mo + W/2 | 0.105 to 2.1 | 0.43 | **+20 %** | (0 %) | (+7 %) |
| 9Cr, life | N bound by V and Nb | 0.07143 to 7.995 | 1.8 | **+23 %** | (+3 %) | (+9 %) |
| 12Cr, life | C | 0.078 to 0.23 | 0.05 | (+11 %) | −11 % (once) | (−8 %) |
| 12Cr, life | Si | 0.04 to 0.53 | 0.14 | (−15 %) | (−7 %) | −21 % (once) |
| 12Cr, life | Mo | 0.04 to 2.04 | 0.65 | **+31 %** | (−10 %) | (+4 %) |
| 12Cr, life | W | 0.01 to 2.6 | 0.76 | **+36 %** | (−3 %) | +27 % (once) |
| 12Cr, life | Ni | 0.06 to 2 | 0.39 | (+17 %) | −10 % (once) | (−2 %) |
| 12Cr, life | V | 0.01 to 0.28 | 0.11 | **+48 %** | −11 % (once) | (+16 %) |
| 12Cr, life | normalising temperature | 919.9 to 1080 | 43 | **+44 %** | (−6 %) | +25 % (once) |
| 12Cr, life | Mo + W/2 | 0.045 to 2.045 | 0.71 | **+48 %** | −10 % (once) | (+16 %) |
| 12Cr, life | N bound by V and Nb | 0.2503 to 4.702 | 1.4 | **+33 %** | (−1 %) | +28 % (once) |
| 304 at 593 °C, rate | Nb | 0.001 to 0.02 | 0.0056 | **+10 %** | (+9 %) | (+13 %) |
| 304 at 593 °C, rate | tensile strength | 321 to 368.8 | 14 | **+11 %** | (+3 %) | (+8 %) |
<!-- /parameters -->

The last three columns give the change for an increase of the parameter by one standard deviation.
**Bold**: established in every planned variant that can be evaluated. "Once": established as planned,
but not in every variant. Brackets: not established. Contents are in mass %, the normalising temperature
in °C, the tempering parameter T (20 + log t) in 1,000 K with t in hours, the nitrogen bound by V and Nb in
mmol per 100 g, the tensile strength in MPa at 593 °C.

The parameters are correlated with each other. In the 9Cr group, vanadium, nitrogen, niobium and the
normalising temperature vary together (correlation above 0.7), because modified grades differ from plain
9Cr-1Mo steel in all of them. In the 12Cr group the same holds for V and Mo + W/2, and for W and the
normalising temperature. The regression cannot assign an effect to one of them.

No effect of grain size was found for Type 304 (strength: t = <!-- =ts304grain -->−1.3<!-- = -->; exponent at equal rate:
t = <!-- =tb304grain -->−1.7<!-- = -->), nor of C + N (t = <!-- =ts304CN -->2.5<!-- = --> and <!-- =tb304CN -->0.3<!-- = -->). Effects
smaller than the detectable ones of the previous table are not excluded.

### Steels with vanadium only

This comparison was added after the data were seen. It contains the 9Cr and 12Cr steels with at least
0.1 % V.

<!-- grades -->
| Group | Parameter | strength | exponent at equal stress | exponent at equal life |
| --- | --- | --- | --- | --- |
| 9Cr, life | Si | −7 % (t = −2.6) | +3 % (t = 1.0) | −3 % (t = −0.7) |
| 9Cr, life | P | −6 % (t = −1.8) | −2 % (t = −0.6) | −7 % (t = −1.9) |
| 9Cr, life | Cr | +12 % (t = 4.3, established) | −8 % (t = −3.5, established) | −1 % (t = −0.4) |
| 9Cr, life | W | +11 % (t = 4.0, established) | +3 % (t = 1.0) | +14 % (t = 4.7, established) |
| 9Cr, life | V | −8 % (t = −2.8) | +3 % (t = 1.0) | −5 % (t = −1.4) |
| 9Cr, life | B | +5 % (t = 1.6) | +3 % (t = 0.9) | +10 % (t = 2.7) |
| 9Cr, life | normalising temperature | +2 % (t = 0.7) | −2 % (t = −0.6) | −1 % (t = −0.2) |
| 9Cr, life | tempering parameter | −5 % (t = −1.5) | +11 % (t = 4.5, established) | +9 % (t = 2.5) |
| 9Cr, life | Mo + W/2 | +11 % (t = 3.7, established) | −2 % (t = −0.5) | +7 % (t = 2.0) |
| 9Cr, life | N bound by V and Nb | −3 % (t = −1.0) | +2 % (t = 0.7) | −1 % (t = −0.3) |
| 12Cr, life | C | 0 % (t = −0.1) | −11 % (t = −2.5) | −13 % (t = −1.9) |
| 12Cr, life | Si | −3 % (t = −0.6) | −14 % (t = −3.5) | −19 % (t = −3.6) |
| 12Cr, life | Mo | −7 % (t = −1.7) | −3 % (t = −0.5) | −13 % (t = −1.9) |
| 12Cr, life | W | +13 % (t = 3.4) | +3 % (t = 0.4) | +19 % (t = 2.6) |
| 12Cr, life | Ni | −6 % (t = −1.2) | −9 % (t = −1.8) | −14 % (t = −2.2) |
| 12Cr, life | V | −11 % (t = −3.2) | −1 % (t = −0.2) | −11 % (t = −1.6) |
| 12Cr, life | normalising temperature | +14 % (t = 3.7) | +2 % (t = 0.3) | +16 % (t = 2.0) |
| 12Cr, life | tempering parameter | −2 % (t = −0.4) | +17 % (t = 4.6, established) | +22 % (t = 3.3) |
| 12Cr, life | Mo + W/2 | +1 % (t = 0.1) | −2 % (t = −0.4) | −5 % (t = −0.6) |
| 12Cr, life | N bound by V and Nb | +2 % (t = 0.4) | +14 % (t = 2.5) | +18 % (t = 2.4) |
<!-- /grades -->

The effects of vanadium, bound nitrogen and normalising temperature are absent among these steels. They
are differences between steels with and without vanadium. Tungsten and chromium retain an effect in the
9Cr steels: tungsten on strength and on the exponent at equal life, chromium on strength and on the
exponent at equal stress. The effect of the tempering parameter on the exponent at equal stress is found
in both groups.

### Strength of the heats and duration

<!-- durations -->
| Group | Short life | Middle | Long life |
| --- | --- | --- | --- |
| 2.25Cr, life | 3.05: 13 % | 1.01: 6 % | 0.31: 7 % |
| 9Cr, life | 2.36: 28 % | 1.16: 35 % | 0.43: 51 % |
| 12Cr, life | 3.16: 33 % | 1.15: 40 % | 0.33: 71 % |
| 304 at 593 °C, rate | 1.48: 8 % | 1.10: 11 % | 0.45: 23 % |
<!-- /durations -->

The table gives the standard deviation of ln strength between heats at the reduced stress of the 5 %
shortest, the median and the 5 % longest lives (reduced stress: percentage). In the 9Cr, 12Cr and
Type 304 groups the heats differ more at long life than at short life. By Theorem 5 this is the same
observation as the positive correlation of strength with the exponent at equal life.

### Independent data (P23)

Of the effects on life that are established in every variant, two can be examined in the creep rates of
modified 9Cr-1Mo steel, a group of nine heats. The effect of Mo + W/2 on strength has the same sign for Mo
(t = 2.1), and that of Si does not (t = 1.0, opposite sign). The effect of vanadium on the exponent cannot
be examined, because its content is known for too few heats with creep rates.

### Logistic regression

Logistic regression describes the probability of an outcome with two values. The exponent is a continuous
quantity, and the models above are therefore linear or nonlinear regressions. Logistic regression was
applied to one question with two outcomes: does the life of a heat fall below the common curve at low
stress, after its own strength and exponent are taken into account?

<!-- outcomes -->
| Group | Compositions with early loss of strength | Parameter with the largest score | Adjusted p value | Area under the curve, left out |
| --- | --- | --- | --- | --- |
| 2.25Cr, life | 5 of 15 | Mn | 0.88 | 0.04 |
| 9Cr, life | 9 of 44 | Mo + W/2 | 0.14 | 0.47 |
| 12Cr, life | 5 of 23 | Co | 0.45 | 0.27 |
| 304 at 593 °C, rate | 3 of 17 | tensile strength | 0.71 | 0.52 |
<!-- /outcomes -->

No parameter is related to this outcome. The area under the curve is 0.5 for a prediction without value.

## Interpretation

The exponent of a test is in the first place a measure of how far the stress is from the strength of the
heat at that temperature. Composition and heat treatment determine the strength, and through it the
exponent at a given stress. To this a second effect is added: heats differ in the rate at which the
strength decreases with time. Vanadium-containing 9Cr steels lose strength more slowly than plain 9Cr-1Mo
steel in the range of the tests. The regression does not show by which process. The effect is consistent
with precipitates of vanadium nitride that grow more slowly than carbides, but no microstructure was
evaluated here.

For the theory of the exponent this means that a description in which the stress enters only through the
ratio to one strength of the heat, constant in time, is not sufficient for these groups. The strength
ratio of two heats changes with life. A theory of the exponent has to contain the law by which the
strength decreases, and composition enters this law.

## Changes to the plan

- Statement 3 of the plan is false as written there. It needs the condition that the exponent does not
  decrease with stress.
- The plan assumed independent heat constants. The first fits showed strong correlations, and the result
  depends on the origin of ln σ if they are neglected. Correlated constants were added, and the strength
  and the exponents are taken from the models with correlated constants. The planned test with independent
  constants is given beside it.
- The likelihood has several maxima. Fits from one starting point gave a larger model a smaller
  likelihood. Every fit now begins at several points. The likelihood was confirmed by importance sampling
  without linearisation.
- The separation into strength, exponent at equal stress and exponent at equal life was made after the
  first fits, because d of the full model has no meaning of its own when it is correlated with k and m.
- With the model of the plan (k, m, q and d independent), the parameters that affect strength are mostly
  the same, and no parameter has an established effect on d in any group as planned.
- The comparison among steels with vanadium was added after the data were seen.
- The limit for the outcome of the logistic regression (one standard error) was set after the plan.
- In Type 304 only two heats have 12 tests, so that this variant is not evaluated.

## Limitations

- The study is observational. The composition of the heats was not varied on purpose, and the parameters
  are correlated.
- Grades are not separated within the 9Cr and 12Cr groups, except by the comparison with vanadium.
- The source of the lives [1] does not state the original reports of each test, and its grain size is not
  given. Values that were interpolated by the producers may remain among the tests.
- The number of heats is small for the number of parameters: 15 to 47 heats and 15 to 22 parameters.
- The tests of each heat cover different ranges of stress and life. Heats with and without vanadium were
  tested in different ranges.
- The normal distribution of the heat constants is assumed.
- No value is predicted outside the range of the tests, and no result is a basis for extrapolation.

## Known results and contribution

Known: the strength of Type 304 heats increases with tensile strength [2] and with residual niobium [8].
These results are found again here with a different method and serve as a check. For Grade 91, the
correlation of life with segregation of chromium has been reported to become stronger at low stress [9].

No published regression was identified that separates the effects of composition on strength from those
on the exponent, or that states the comparison at equal stress and at equal life. The search covered
titles and abstracts only and was not exhaustive.

## Files

| File | Content |
|---|---|
| [`plan.md`](plan.md) | Statements, model and criteria before the evaluation |
| [`HeatFactors.lean`](HeatFactors.lean) | Theorems 1 to 5 with examples |
| [`groups.py`](groups.py) | Selection of the tests and the parameters |
| [`model.py`](model.py) | Mixed-effects regression |
| [`heatstats.py`](heatstats.py) | Permutation, left-out compositions, simulation, logistic regression |
| [`evaluate.py`](evaluate.py) | All groups and variants. Writes `results.json` |
| [`report.py`](report.py) | Writes the numbers into this page and into [`theory.html`](theory.html) |

Run [`../creep-data/fetch_map.py`](../creep-data/fetch_map.py), then `evaluate.py` and `report.py`. NumPy and
SciPy are needed.

## References

1. F. Brun and T. Yoshida, MAP_DATA_CREEP_RUPTURE, Materials Algorithms Project, University of Cambridge,
   <https://www.phase-trans.msm.cam.ac.uk/map/data/materials/creeprupt-b.html>.
2. V. K. Sikka, M. K. Booker and C. R. Brinkman, ORNL-5285, 1977, doi 10.2172/7087796.
3. V. K. Sikka, H. E. McCoy, M. K. Booker and C. R. Brinkman, J. Pressure Vessel Technol. 97, 1975,
   243–251, doi 10.1115/1.3454303.
4. H. E. McCoy, ORNL/TM-12429.
5. R. L. Klueh, CONF-740606-9.
6. T. Asayama and Y. Tachibana, DOE/ID14712-5.
7. C. R. Brinkman, ORNL/TM-10504. The full references of [2] to [7] are in
   [`references.bib`](../creep-data/references.bib).
8. V. K. Sikka, A. J. Moorhead and C. R. Brinkman, Influence of small amounts of niobium on mechanical and
   corrosion properties of Type 304 stainless steel, ASTM, 1979, 69–102, doi 10.1520/STP38354S (abstract).
9. K. Sawada et al., Effect of initial microstructure on creep strength of ASME Grade T91 steel, ISIJ Int.
   60, 2020, 382–391, doi 10.2355/isijinternational.ISIJINT-2019-358.
