# Conclusions and the assumptions from which they follow

Each conclusion of [`README.md`](README.md) is a chain: assumptions, a theorem, and a number from the
data. Lean proves the step from the assumptions to the conclusion. It does not show that the steels meet an
assumption, or that a number of the program is right.

- **T1 to T24** are the theorems of [`StatisticalInference.lean`](StatisticalInference.lean).
- **H1 to H5** are the theorems of [`HeatFactors.lean`](HeatFactors.lean), which README.md calls Theorem 1 to
  Theorem 5.

## Assumptions

| | Assumption | Basis |
|---|---|---|
| A1 | The common curve is a polynomial of ln σ and 1/T with the stated terms, and every heat differs from it only by k, m, q and d | Choice of the plan. The degree was chosen from the same data. The exact test is given for three sets of terms, and the estimates for two degrees. Other functions were not tried |
| A2 | The scatter of ln t is independent between tests, normally distributed, and has one standard deviation in a group | The normal distribution of ln t at one stress and temperature agrees with repeated tests of 1Cr-1Mo-0.25V steel and with the scatter of Grade 91 (README.md, [11, 12]). Independence and the one standard deviation are assumed. The exact test is also given for a t distribution and for scatter that increases towards low stress |
| A3 | The constants of the heats are normally distributed and independent between heats | Assumed. Needed for P20 and for the standard deviations between heats. Not needed for the exact test and for the permutations |
| A4 | The life decreases with the reduced stress over the range of the tests | Not met by the regression at a few tests at the lowest stresses (README.md, limitations) |
| A5 | The programs find the largest likelihood, and its linear form is sufficiently accurate | Several starting points. The linear form was compared with importance sampling: for the four larger groups as planned the difference is at most <!-- =sampling -->2.7<!-- = --> in twice the logarithm |
| A6 | The constants of the simulation for P20 are exact, and the observed and the simulated ratio are the same function of the data | Approximation. The constants are estimated. The observed ratio comes from the nonlinear regression and the simulated ratios from the linear one |
| A7 | The ratio of the strengths of two heats is at most <!-- =strongest -->10<!-- = --> | The largest ratio of two estimated strengths is <!-- =widest -->5.3<!-- = --> |
| A8 | The smallest sum of squares of a pair of heats is found | One unknown ratio for each pair, a grid over the whole range and a local search. For the 2.25Cr and 12Cr steels with the planned curve a grid with a quarter of the step gave the same ratios. This check is not part of `evaluate.py` |
| A9 | If a parameter has no effect, an exchange of the tests between compositions of one grade does not change the joint distribution of the tests and of this parameter | Assumed. Violated if a parameter is related to the stresses and temperatures of the tests, to the producer or to the product form within a grade |
| A10 | The estimates do not depend on the order in which the compositions are numbered | By construction of the regression, if A5 is met |
| A11 | A new composition belongs to the same population as those in the data | By definition for a further composition of a grade in the data. Not for a new grade |
| A12 | The errors of the estimates are not correlated with the errors of the predictions | Assumed. All estimates share one common curve |
| A13 | The generator of random numbers draws independent values with the stated distribution | Assumed |

## Principal results

| Conclusion | Assumptions | Theorems | Number from the data | Restriction |
|---|---|---|---|---|
| 1. The exponent varies within a group by a factor of <!-- =ratio -->2 to 8<!-- = --> | A1, A5 | T1 (exponent of a heat) | Quantiles of the fitted exponents | Tests in the data |
| 1. Stress and temperature account for <!-- =share -->63 to 78<!-- = --> % of the variance of ln n, life and temperature for <!-- =lifeshare -->62 to 82<!-- = --> % | A1, A5 | T19 (the share lies between 0 and 1), T20 (a richer function of the same quantities gives no less) | Shares of a cubic polynomial | The share can contain a part that is due to the heats, because these were tested at different stresses (example after T19) |
| 2. One strength with the same ratio at all temperatures is rejected for 2.25Cr, 9Cr and 12Cr steels | A1, A2, A7, A8, A13 | T23, T24 | p = <!-- =p2hs -->0.001<!-- = -->, <!-- =p9hs -->0.002<!-- = --> and <!-- =p12hs -->0.001<!-- = --> | For 9Cr not with the curve of more terms (p = <!-- =p9hsmore -->1.000<!-- = -->) and not with a t distribution of the scatter (p = <!-- =p9hsheavy -->0.014<!-- = -->). The level of 1 % holds for each test by itself |
| 2. One strength with a ratio that may depend on temperature is rejected for 2.25Cr steels | as above | T24, with the temperature as the family | p = <!-- =p2ts -->0.001<!-- = --> | For 12Cr not rejected with the planned curve (p = <!-- =p12ts -->0.050<!-- = -->), only with that of fewer terms (p = <!-- =p12tsfewer -->0.001<!-- = -->). For 9Cr not rejected (p = <!-- =p9ts -->1.000<!-- = -->) |
| 2. One strength is rejected for Type 304 by P20 only | A1 to A3, A5, A6, A13 | T12, T13 | p = <!-- =pl304 -->0.002<!-- = -->, against p = <!-- =p304ts -->0.945<!-- = --> in the exact test | Depends on A3 and A6 |
| 3. At least one further quantity differs between heats, where one strength is rejected | as result 2 | H2, T3: one strength is sufficient if and only if d = 0. T7: a strength ratio that depends on temperature is outside the description with one ratio | as result 2 | The quantity can be a temperature dependence of the strength ratio, where only the description with the same ratio at all temperatures is rejected |
| 3. Both factors, free at each temperature, are not rejected | as result 2 | T24 | p ≥ <!-- =ptbmin -->0.770<!-- = --> | No proof that they are sufficient in general |
| 3. The data do not show what the quantity is | none | Example after T3, and the example below H5 | | |
| 4. Heats of equal life differ in exponent | A1 to A3, A5, A6, A13 | T1, T3, T13 | p ≤ <!-- =plmax -->0.002<!-- = --> | At the reference temperature, or for heats with q = 0. At other temperatures an equal reduced stress is not an equal life |
| 5. Tensile strength and niobium have an effect on the strength of Type 304 | A5, A9, A10, A13 | T22 (one grade, so that T10 gives the same), T11 | p ≤ <!-- =pUTS -->0.0004<!-- = --> and <!-- =pNb -->0.0004<!-- = -->, against <!-- =strict -->0.0033<!-- = --> | An association. The two parameters are correlated, and T18 applies |
| 5. No other effect is established | none | none | No other parameter meets the criteria in every variant at the level of the study | An effect that is not established can exist |
| 5. The effects of V, Mo and W cannot be examined | none | T22: the permutation leaves the grades unchanged | Less than <!-- =within -->50<!-- = --> % of the standard deviation lies within the grades | The value of <!-- =within -->50<!-- = --> % is a choice |
| 6. Composition and treatment predict <!-- =s9 -->73<!-- = -->, <!-- =s12 -->88<!-- = --> and <!-- =s304 -->74<!-- = --> % of the strength | A11 for a further composition | T14 (meaning of the fraction), T15, T16 | The fractions | Tests of the composition remain in the fit of the curves |
| 6. For a whole grade left out <!-- =o9 -->57<!-- = --> and <!-- =o12 -->20<!-- = --> % | A11 with the grades as units | T16. The example after T17 has a fraction of 1 for compositions and 0 for grades | The fractions | The reference is the mean of the other grades |
| 7. Prediction of the exponent at equal life | as result 6 | T14 to T16 | The fractions | The fraction refers to the estimates with their errors. T17 gives the largest expected value under A12 |
| 8. An effect can change sign with the quantity that is held equal | A4 | T6 | none | T6 proves that it can. No such case is established in the data |

## Interpretation

| Conclusion | Assumptions | Theorems | Restriction |
|---|---|---|---|
| Stress and temperature, or life and temperature, account for most of the variation of the exponent within a group | A1, A5 | T19 | Tests in the data. Shares as in result 1 |
| Without the strength of a heat, its exponent at the reference stress is known to within <!-- =da2 -->10<!-- = --> to <!-- =da12 -->19<!-- = --> % | A1, A3, A5 | T4 | At another stress the difference is multiplied by 1 + ln(σ/σ₀) n′/n |
| The mean of the other compositions of the grade predicts most of the strength in the 9Cr and 12Cr groups | A11 | T14, T16 | The result shows no cause |
| An equation for the life of these 2.25Cr heats needs a second quantity | as result 2 | T24 | Level of 1 % for each test |

## Statements of the method

| Statement | Theorem | Restriction |
|---|---|---|
| m is the logarithm of the strength, d the relative difference of the exponent at equal life | T1, T2 | m at the life that the average heat has at the reference stress. At another life the logarithm of the strength is m − y d/(1 + d), with the logarithm y of the reduced stress divided by σ₀ |
| In the model with k, q and d, d is the relative difference of the exponent at the reference stress | T4 | At another stress it can have the opposite sign |
| k and m replace each other if the exponent is constant | T5 | |
| The probability of any false declaration in the study is at most 5 % | T11, T22 | A9 in every group |
| The limit of P20 is exceeded with a probability of at most 1 % | T12, T13 | A6 |
| AICc differences | T21: for two models with the same number of constants the difference is that of the likelihoods | The limit of 10 is a convention without a probability |
| "Largest possible" | T17 | Expected value under A12 |
| "Detectable effect" | none | Normal approximation for the permutation criterion alone |
| Logistic regression | T9, T10 | Compositions of one grade are treated as exchangeable. No relation was established |

## Not proved

- The level of P20 with estimated constants.
- That the program finds the smallest sum of squares and the largest likelihood.
- That the ratio of two sums in "Predicted" estimates the ratio of the two expected losses. T16 holds for each
  loss by itself.
- The probability of 80 % of the detectable effect.
- The level of the exact test if the number of terms is chosen from the same data, and for the data set of lives
  from 100 h, whose tests are selected by their lives.
