# Conclusions and the assumptions from which they follow

Each conclusion of [`record.md`](record.md) is a chain: assumptions, a theorem, and a number from the
data. Lean proves the step from the assumptions to the conclusion. It does not show that the steels meet an
assumption, or that a number of the program is right.

- **T1 to T25** are theorems of [`StatisticalInference.lean`](StatisticalInference.lean). Their names are
  listed [below](#names-of-the-theorems).
- **H1 to H5** are the theorems of [`HeatFactors.lean`](HeatFactors.lean), which record.md calls Theorem 1 to
  Theorem 5.

## Assumptions

| | Assumption | Basis |
|---|---|---|
| A1 | The common curve is a polynomial of ln σ and 1/T with the stated terms | Choice of the plan. The degree was chosen from the same data. The exact test is given for three sets of terms. The tests with free constants and the estimates are given for two degrees, and P20 for two degrees in Type 304 only. Other functions were not tried |
| A2 | The scatter of ln t is independent between tests, normally distributed, and has one standard deviation in a group. The tests were not selected by their lives | The normal distribution of ln t at one stress and temperature agrees with repeated tests of 1Cr-1Mo-0.25V steel and with the scatter of Grade 91 (record.md, [11, 12]). Independence and the one standard deviation are assumed. The tests with free constants and the exact test are also given for a t distribution, and the exact test for scatter that increases towards low stress. The last part is not met for the lives: their source contains ruptured tests only. The influence is simulated for two assumptions (A14) |
| A3 | The constants k, m, q and d of a heat are jointly normally distributed with one covariance for the group, which can be of any kind, and are independent between heats | Assumed. Heats of one grade resemble each other, so that the independence is doubtful for the 9Cr and 12Cr groups, which consist of several grades. Needed for P19, P20 and the standard deviations between heats. Not needed for the tests with free constants, the exact test and the permutations |
| A4 | The life decreases with the reduced stress over the range of the tests | Not met by the regression at a few tests at the lowest stresses (record.md, limitations) |
| A5 | The programs find the smallest sum of squares and the largest likelihood. The linear form of the likelihood is sufficiently accurate for the estimates | Several starting points, and for the tests with free constants new first values until three rounds give no gain. For the four larger groups twice the logarithm of the linear form differs from that of a quadrature by at most <!-- =linear -->4.6<!-- = -->, and the standard deviations of m and d by at most <!-- =linearsd -->5<!-- = --> % |
| A6 | The constants of the simulation for P20 and for the tests with free constants are exact, and the observed and the simulated value are the same function of the data | Approximation. The constants are estimated. Both values come from the same function, which begins its search at the same places. Some of these places are the results for the observed data |
| A7 | The ratio of the strengths of two heats is at most <!-- =strongest -->10<!-- = --> | The largest ratio of two estimated strengths is <!-- =widestplanned -->4.8<!-- = --> as planned and <!-- =widest -->5.3<!-- = --> with one degree more, both in the 12Cr group |
| A8 | The smallest sum of squares of a pair of heats is found | One unknown ratio for each pair, a grid over the whole range and a local search. With a quarter of the step the ratios change by less than <!-- =gridmost -->10⁻¹⁰<!-- = --> |
| A9 | For a parameter that is not related to the values within a grade, an exchange of the tests between compositions of one grade does not change the joint distribution of the tests and of this parameter | Assumed. Violated if a parameter is related to the stresses and temperatures of the tests, to the producer or to the product form within a grade |
| A10 | The estimates do not depend on the order in which the compositions are numbered | By construction of the regression, if A5 is met |
| A11 | A new composition belongs to the same population as those in the data | By definition for a further composition of a grade in the data. Not for a new grade |
| A12 | The errors of the estimates are not correlated with the errors of the predictions | Assumed. All estimates share one common curve |
| A13 | The generator of random numbers draws independent values with the stated distribution | Assumed |
| A14 | Each life is observed only because it is below the longest life of its heat, or of its heat at its temperature | Two assumptions on tests that were stopped, for the simulation of missing long tests only. The true times are not known. The second is an extreme case |
| A15 | Every heat differs from the common curve only by k, m, q and d | Assumed for the values of strength and exponent. The tests of the descriptions do not need it. They examine whether k, m and q are sufficient. A strength ratio that depends on temperature violates it |

## Principal results

| Conclusion | Assumptions | Theorems | Number from the data | Restriction |
|---|---|---|---|---|
| 1. The exponent varies within a group by a factor of <!-- =ratio -->2 to 8<!-- = --> | A1, A5, A15 | T1 (exponent of a heat) | Quantiles of the fitted exponents | Tests in the data |
| 1. Stress and temperature account for <!-- =share -->63 to 78<!-- = --> % of the variance of ln n, life and temperature for <!-- =lifeshare -->61 to 82<!-- = --> % | A1, A5, A15 | T19 (the share lies between 0 and 1), T20 (a richer function of the same quantities gives no less) | Shares of a cubic polynomial | The share can contain a part that is due to the heats, because these were tested at different stresses (example after T19) |
| 2. Equal exponents at equal life (one factor on strength) and equal exponents at equal stress (one factor on time) are rejected in the four larger groups by the tests with free constants | A1, A2, A5, A6, A13 | H1, H2, T3, T12, T25 | p ≤ <!-- =pfsmax -->0.005<!-- = --> | Not planned. One value of each factor for all temperatures. With a t distribution of the scatter the factor on strength is not rejected for the 2.25Cr steels (p = <!-- =pf2sheavy -->0.015<!-- = -->). A rejection shows that one of the assumptions or the description is wrong |
| 2. The same for lives of which the long ones are missing | A1, A2 without its last part, A5, A6, A13, A14 | T12, T13 | p ≤ <!-- =pselsmax -->0.010<!-- = --> | The simulation covers the two cases of A14 only |
| 2. One factor on strength is rejected for 2.25Cr, 9Cr and 12Cr steels by the exact test | A1, A2, A7, A8, A13 | T23, T24 | p = <!-- =p2hs -->0.001<!-- = -->, <!-- =p9hs -->0.002<!-- = --> and <!-- =p12hs -->0.001<!-- = --> | For 9Cr not with the curve of more terms (p = <!-- =p9hsmore -->1.000<!-- = -->) and not with a t distribution of the scatter (p = <!-- =p9hsheavy -->0.014<!-- = -->). The level of 1 % holds for each test by itself |
| 2. One factor on time is rejected in the four larger groups by the exact test | A1, A2, A13 | T24 with the difference 0 | p = <!-- =p2ht -->0.001<!-- = -->, <!-- =p9ht -->0.001<!-- = -->, <!-- =p12ht -->0.001<!-- = --> and <!-- =p304tt -->0.001<!-- = --> | For 9Cr not with the curve of more terms (p = <!-- =p9htmore -->0.095<!-- = -->) |
| 2. For Type 304 the exact test does not reject one factor on strength | A1, A2, A7, A8, A13 | T24 | p = <!-- =p304ts -->0.294<!-- = --> | Power <!-- =w304ts -->0 / 31 / 82<!-- = --> % with a standard deviation of the exponents of 15 / 30 / 50 % |
| 3. One factor on strength with a value for each temperature is rejected for 2.25Cr steels | A1, A2, A7, A8, A13 | T24, with the temperature as the family | p = <!-- =p2ts -->0.001<!-- = --> | With a strength ratio of up to <!-- =strongest -->10<!-- = -->, for 12Cr p = <!-- =p12ts -->0.050<!-- = -->, and <!-- =p12tsfive -->0.005<!-- = --> with a ratio of up to 5, power <!-- =w12ts -->1 / 14 / 37<!-- = --> %. For 9Cr p = <!-- =p9ts -->1.000<!-- = -->, power <!-- =w9ts -->0 / 0 / 1<!-- = --> % |
| 4. Both factors together are rejected for 2.25Cr, 9Cr and 12Cr steels by the test with free constants | A1, A2, A5, A6, A13 | T12, T25 | p ≤ <!-- =pfbmax -->0.005<!-- = --> | Not planned. For Type 304 the result depends on the degree of the curve: p = <!-- =pf304b -->0.005<!-- = --> as planned and <!-- =pf304bmore -->0.020<!-- = --> with one degree more. With a t distribution of the scatter p = <!-- =pf304bheavy -->0.020<!-- = --> |
| 4. The same by the exact test for 2.25Cr and 12Cr steels | A1, A2, A7, A8, A13 | T24 | p = <!-- =p2hb -->0.001<!-- = --> and <!-- =p12hb -->0.001<!-- = --> | For 12Cr not with fewer terms (p = <!-- =p12hbfewer -->0.509<!-- = -->) or more terms (p = <!-- =p12hbmore -->0.430<!-- = -->). Not rejected for 9Cr (p = <!-- =p9hb -->1.000<!-- = -->) and Type 304 (p = <!-- =p304tb -->1.000<!-- = -->), where the power is low |
| 4. The same by P20 | A1 to A3, A5, A6, A13 | T12, T25 | p = <!-- =pi2 -->0.005<!-- = -->, <!-- =pi9 -->0.005<!-- = -->, <!-- =pi12 -->0.005<!-- = --> with independent and <!-- =pj2 -->0.005<!-- = -->, <!-- =pj9 -->0.005<!-- = -->, <!-- =pj12 -->0.005<!-- = --> with correlated constants | Planned with independent constants. These depend on the reference stress (`otherReferenceDiffers`) |
| 4. The same for lives of which the long ones are missing | A1, A2 without its last part, A5, A6, A13, A14 | T12, T13 | p ≤ <!-- =pselbmax -->0.005<!-- = --> | The simulation covers the two cases of A14 only |
| 4. At least one further quantity differs between the heats of 2.25Cr, 9Cr and 12Cr steels | A1, A2, A5, A6, A13 | T25: the value is improbable if the heats differ in nothing but k, m and q | as above | Not established for Type 304. The quantity can be a dependence of the strength on temperature: T7 gives such a heat, which k, m and q do not describe. It follows only if the curve and the scatter are as assumed |
| 4. The same within one class of composition, for 9Cr-1Mo-V steel and for 12Cr steel without Mo, V and W | A1, A2, A5, A6, A13. For the exact test A7 and A8 instead of A5 and A6 | T25, T24 | Free constants p ≤ <!-- =uVb -->0.005<!-- = --> and <!-- =uCb -->0.005<!-- = -->. Exact test p = <!-- =xVb -->0.959<!-- = --> and <!-- =xCb -->0.001<!-- = --> | The exact test confirms it for the 12Cr grade only, and not with more terms (p = <!-- =xmoreCb -->0.967<!-- = -->). The classes are wider than a specification. For the heats with a composition within the ranges of Grade 91 it is not established: p = <!-- =plannedGb -->0.010<!-- = --> as planned and <!-- =degreeGb -->0.045<!-- = --> with one degree more |
| 4. Within 9Cr-1Mo steel without 0.1 % V one factor on time is not rejected | A1, A2, A5, A6, A13 | T25 | p = <!-- =uminPt -->0.165<!-- = --> to <!-- =uPt -->0.240<!-- = -->, power <!-- =zPt -->100 / 100 / 100<!-- = --> % | <!-- =heatsP -->8<!-- = --> heats. A description that is not rejected is not proved. The power is a simulation for standard deviations of 15 / 30 / 50 %. For 5 / 10 % it is <!-- =zsPt -->61 / 97<!-- = --> % |
| 4. The data do not show what the quantity is | none | Example after T3, and the example below H5 | | |
| 5. The better single factor | A1 to A3, A5 | T21 | Differences of AICc | The limit of 10 is a convention without a probability |
| 6. Heats of equal life differ in exponent | A1, A2, A5, A6, A13. A3 and A15 for the standard deviations | T1, T3, T25 | p ≤ <!-- =pfsmax -->0.005<!-- = --> | At the reference temperature, or for heats with q = 0. At other temperatures an equal reduced stress is not an equal life |
| 7. Tensile strength and niobium are associated with the strength of Type 304 | A5, A9, A10, A13 | T22 (one grade, so that T10 gives the same), T11 | p ≤ <!-- =pUTS -->0.0006<!-- = --> and <!-- =pNb -->0.001<!-- = -->, against <!-- =strict -->0.0033<!-- = --> | No effect of the parameter itself is shown. The two parameters are correlated, and T18 applies |
| 7. No other association is established | none | none | No other parameter meets the criteria in every variant at the level of the study | An association that is not established can exist |
| 7. V, Mo and W cannot be examined with this test | none | T22: the permutation leaves the grades unchanged | Less than <!-- =within -->50<!-- = --> % of the standard deviation lies within the grades | The grades are defined by these elements, and the value of <!-- =within -->50<!-- = --> % is a choice. Both were set after the results were known |
| 8. Composition and heat treatment predict <!-- =s9 -->73<!-- = --> % (9Cr) and <!-- =s12 -->88<!-- = --> % (12Cr), and composition, grain size and tensile strength <!-- =s304 -->69<!-- = --> % (Type 304) of the differences in strength at the reference temperature | A11 for a further composition | T14 (meaning of the fraction), T15, T16 | The fractions | Tests of the composition remain in the fit of the curves. For Type 304 composition alone predicts <!-- =s304alone -->50<!-- = --> %. The 9Cr and 12Cr groups contain several grades. Within single grades <!-- =fpsV -->8<!-- = --> % (9Cr-1Mo-V), <!-- =fpsP -->77<!-- = --> % (9Cr-1Mo) and <!-- =fpsC -->33<!-- = --> % (12Cr without Mo, V and W) are predicted, and nothing for Grade 91 |
| 8. For a whole grade left out <!-- =o9 -->57<!-- = --> and <!-- =o12 -->20<!-- = --> % | A11 with the grades as units | T16. The example after T17 has a fraction of 1 for compositions and 0 for grades | The fractions | The reference is the mean of the other grades |
| 9. Prediction of the exponent at equal life | as result 8 | T14 to T16 | The fractions | The fraction refers to the estimates with their errors. T17 gives the largest expected value under A12 |
| 10. A difference of exponents can change sign with the quantity that is held equal | A4 | T6 | none | T6 proves that it can. No such case is established in the data |

## Interpretation

| Conclusion | Assumptions | Theorems | Restriction |
|---|---|---|---|
| Stress and temperature, or life and temperature, account for most of the variation of the exponent within a group | A1, A5, A15 | T19 | Tests in the data. Shares as in result 1 |
| Without the strength of a heat, its exponent at the reference stress is known to within <!-- =da2 -->10<!-- = --> to <!-- =da12 -->19<!-- = --> % | A1, A3, A5, A15 | T4 | At another stress the difference is multiplied by 1 + ln(σ/σ₀) n′/n |
| The mean of the other compositions of the grade predicts most of the strength in the 9Cr and 12Cr groups | A11 | T14, T16 | The result shows no cause |
| An equation for the life of the heats of 2.25Cr, 9Cr and 12Cr steels needs a further quantity | as result 4, or for the 2.25Cr heats as result 3 | T25, T24 | Under all assumptions of the test |

## Statements of the method

| Statement | Theorem | Restriction |
|---|---|---|
| m is the logarithm of the strength, d the relative difference of the exponent at equal life | T1, T2 | Both at the reference temperature, and m at the life that the average heat has at the reference stress. At another life the logarithm of the strength is m − y d/(1 + d), with the logarithm y of the reduced stress divided by σ₀ |
| In the model with k, q and d, d is the relative difference of the exponent at the reference stress | T4 | At another stress it can have the opposite sign |
| k and m replace each other if the exponent is constant | T5 | |
| The probability that the study declares any parameter that meets A9 is at most 5 % | T11, T22 | A parameter that is correlated within a grade with one that determines the values does not meet A9 |
| The limits of P20 and of the tests with free constants are exceeded with a probability of at most 1 % | T12, T25 | A1, A2 and A6, and A3 for P20, without an exponent of the heats |
| With independent constants P20 depends on the reference stress | `otherReference`, `otherReferenceDiffers` | |
| Power | none | Simulation with the stated alternatives. Another kind of difference between heats can have another power |
| AICc differences | T21: for two models with the same number of constants the difference is that of the likelihoods | The limit of 10 is a convention without a probability |
| "Largest possible" | T17 | Expected value under A12 |
| "Detectable slope" | none | Normal approximation for the permutation criterion alone |
| Logistic regression | T9, T10 | Compositions of one grade are treated as exchangeable. No relation was established |

## Not proved

- The level of P20 and of the tests with free constants with estimated constants, and with a degree of the
  curve that is chosen from the same data.
- The power of any test.
- That the program finds the smallest sum of squares and the largest likelihood.
- That the ratio of two sums in "Predicted" estimates the ratio of the two expected losses. T16 holds for each
  loss by itself.
- The probability of 80 % of the detectable slope.
- The level of the exact test if the number of terms is chosen from the same data, and for the data set of lives
  from 100 h, whose tests are selected by their lives.

## Names of the theorems

The numbers are those of this folder. The Lean files have the names only.

| Number | Name in Lean | Subject |
|---|---|---|
| H1 | `timeFactor` | factor on time |
| H2 | `strengthFactor` | factor on strength |
| H3 | `bothOnlyIfConstant` | both descriptions at once |
| H4 | `strongerNotLarger` | stronger heat |
| H5 | `strengthRatio` | change of the strength ratio |
| T1 | `equalLife` | equal life |
| T2 | `strengthAtLife` | strength at a given life |
| T3 | `oneStrengthIff` | one strength |
| T4 | `equalStress`, `equalStressSlope`, `timeIff` | equal stress; rate of the difference; factor on time |
| T5 | `constantExponent` | constant exponent |
| T6 | `signDependsOnBasis` | basis of comparison |
| T7 | `strengthWithTemperature` | strength that depends on temperature |
| T8 | `rankTest` | place among equals |
| T9 | `permutationTest` | random permutations |
| T10 | `familyError` | several parameters |
| T11 | `everyVariant`, `severalFamilies` | every variant and the further criterion; several families |
| T12 | `simulatedLimit` | simulated limit |
| T13 | `oneStrength` | one strength is sufficient |
| T14 | `shareIff` | predicted fraction |
| T15 | `shareOfVariance` | fraction of the variance |
| T16 | `newComposition` | new composition |
| T17 | `largestPossible` | largest possible fraction |
| T18 | `singleParameter` | one parameter at a time |
| T19 | `sharesOfVariance` | share of variance |
| T20 | `largerModel` | larger model |
| T21 | `aiccDifference` | AICc |
| T22 | `withinGrades` | effects within the grades |
| T23 | `testWithBounds` | test with bounds |
| T24 | `oneStrengthExact` | one strength is sufficient, exact test |
| T25 | `equalExponents` | no exponent of its own |
