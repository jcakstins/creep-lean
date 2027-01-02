# Errors found in the reviews, and their correction

Two independent reviewers examined the version of commit 20fbf7f: one the statistics and the data, one
the theorems and the wording. The corrected version has not been reviewed again.

| Error | Correction |
|---|---|
| "Composition enters the law by which the strength decreases." Different exponents at equal life do not show that a strength decreases with time | The further quantity is not identified. An example without any change of the material is given below Theorem 5 |
| "The exponent is in the first place a measure of how far the stress is from the strength." The program had computed that life and temperature determine the exponent no better than stress and temperature, and the text did not report it | Both shares are given, and the sentence was removed |
| Predictions for a composition left out were stated without the condition that other heats of its grade are in the fit | The mean of the other heats of the grade and the prediction for grades left out are given beside them |
| The effect of vanadium on the exponent at equal life was given from one of two methods only. The second gives about half of it | Both are in a table |
| Theorem 3 was printed without the condition that the factor differs from 1, and is false without it. Lean had the condition | Condition added |
| Theorem 4 assumed the factor and the increasing exponent at all stresses, and the text did not say so | Proved again for an interval, with the interval in the text |
| Theorem 5 was printed without its conditions and without the order of the difference | Added |
| The sign change of the effect of vanadium in 12Cr steels was presented as established and explained by Theorem 4, whose condition the 12Cr group does not meet | Stated as estimates, without the explanation |
| The absolute value of the fitted exponent was used, which hid negative values at the lowest stresses | Removed. The occurrence is stated in the limitations |
| The exponents of modified 9Cr-1Mo steel came from a fit that had not converged | The converged model with the lowest AICc is used |
| The spread of strength at long life was calculated from the model outside the tests of many heats | Interpolated between tests that contain both lives. The increase in the 12Cr steels disappears |
| Two 9Cr heats had the same tests. Tests of Type 304 from two sources were counted twice where the rate was rounded differently | One heat was removed, and the rule for duplicates in `creep-data` was corrected |
| "No effect of grain size", although the grain sizes of two conditions were averaged | The statement was withdrawn |
| Correlations of vanadium, nitrogen, niobium and temperature "above 0.7" | 0.58 to 0.79, now from the program |
| Vanadium nitride as a possible cause, without a source | Removed |
| The effects on the exponent were converted as if they were logarithms | Given as relative changes |

## Errors found by the check of every conclusion in Lean

For each conclusion of the version of commit 09676d8 the assumptions and the theorem were written down
([`assumptions.md`](assumptions.md)). The following statements did not follow. The corrected version has not been
reviewed by an independent reader.

| Error | Correction |
|---|---|
| Effects of single parameters were called established on the basis of a permutation between all compositions. If the values depend on the grade only, this test declares an effect in far more than 5 % of cases | Permutation within the grades. Of 22 rows of the former table two effects remain established, both on the strength of Type 304. The former table is given as a description |
| "Among the 9Cr steels with at least 0.1 % V, tungsten is associated with a higher exponent at equal life", "The 9Cr steels with vanadium have a higher exponent at equal life than those without", "Tungsten and chromium retain an effect in the 9Cr steels" | Removed. Vanadium, molybdenum and tungsten define the grades, so that their effects cannot be examined. None of the others is established |
| The level of 5 % was given without the number of tests to which it applies. With 15 pairs of group and quantity the probability of a false declaration was up to 75 % | The level for each pair is 5 %/15 |
| "One strength for each heat, constant in time, does not describe the difference between heats in the four larger groups" | The statement held for a strength ratio that is the same at all temperatures, normally distributed constants of the heats and known constants of the simulation. An exact test without the last two conditions confirms it for 2.25Cr and 12Cr steels, for 9Cr steels with the planned curve and normally distributed scatter, and not for Type 304. For a strength ratio that depends on temperature it is confirmed for 2.25Cr steels only |
| "The two factors together do not describe the four larger groups if the heat constants may be correlated" | With factors that may depend on temperature both together are not rejected in any group |
| The limit of the likelihood ratio was called the value that is exceeded by chance in 1 % of cases. It was the 99 % quantile of 200 simulated values, which is exceeded in up to 3/201 = 1.5 % | Fifth largest of 499 values, 5/500 = 1 % |
| Limits from the χ² distribution, for a variance at the edge of its range | Removed |
| "For a composition left out of the fit, composition and heat treatment predict 73 % of the variance of strength between heats for 9Cr steels" | The composition is left out of the regression on composition only, and the reference is the mean of the other compositions |
| "Stress and temperature alone, without any knowledge of the heat, determine 63 to 78 % of the variance" | The share is that of a cubic polynomial in the tests evaluated. It can contain a part that is due to the heats |
| "Without the strength of a heat, its exponent at a given stress is known to within 10 to 19 %" | At the reference stress only. Elsewhere the difference is multiplied by a factor that is given |
| "The strength and the exponent at equal life are m and d" without the life, the temperature and the stress for which this holds | Stated. In the equation of the page the reference stress was missing in the definition of the reduced stress |
| "In the 9Cr and 12Cr steels the heats of high strength tend to have the lower exponent at equal stress" | At the reference stress found for the 12Cr steels and not for the 9Cr steels |
| "No parameter is related to this outcome" | No relation was established |
| "Both methods of estimation give this result" was given as a support of the effect | It uses the same data and is no independent test |

## Errors found by an independent review of the whole study

A reader who had not taken part in the study examined the version of commit a83bba6, with programs of their
own. All findings were reproduced before they were corrected. The corrected version has not been reviewed
again. The old numbers are those of that version.

| Error | Correction |
|---|---|
| "A factor on time beside the factor on strength, both free at each temperature, is not rejected by the exact test in any group and with any of the five forms (p ≥ 0.770)." The test rejects this description hardly ever, also if the exponents of the heats differ by 50 %. The sentence did not say that P20 rejects both factors for 2.25Cr, 12Cr and Type 304 | The power of every test that does not reject is computed by `evaluate.py`. The statement was taken out of the results, and the test is said to give no information. The result of P20 for both factors is given instead |
| "One strength … for the 9Cr steels it is not rejected (p = 1.000)", "For Type 304 at one temperature the exact test does not reject it (p = 0.945)", without the power | The power stands beside both. The tests give no information at the differences of exponents that the regression finds |
| P19 and P20 were evaluated with independent constants of the heat, in the fits and in the simulated limits. The text said that correlations are estimated, and A3 named only the independence between heats | General covariance in both. A3 names it. The results with independent constants stand beside the others |
| "9Cr, life: not distinguished" (P19 with activation energies, difference of AICc −4), "The number of groups in which a factor on time is the better one is 0", "a factor on time is better in 2 of the four variants" | With correlated constants a factor on time is the better single factor for the 9Cr steels in every variant. This reverses the planned comparison (69 in favour of a factor on strength) |
| "9Cr, life: free exponent beside both factors (P20) 0.0 (4.7), p = 0.366" | With correlated constants P20 rejects both factors for the 9Cr steels too. The dependence on the correlation is stated in the result |
| "304 at 593 °C, rate: free exponent beside both factors (P20) 21.7 (4.0), p = 0.002", without the planned variants. With a curve of one degree more the two factors together describe these creep rates as well as a free exponent does | The likelihood ratio, its limit and its power are given for this variant. The description is not rejected there, and no further quantity is concluded for Type 304 |
| "A standard deviation of zero is rejected by P20 in each of the four groups", "The planned test P20 does (p = 0.002)" for Type 304. Both numbers belong to the comparison without a factor on time, which was not planned | P20 is the name of the planned test only. The two others are called tests of equal exponents at equal life and at equal stress, and are marked as not planned |
| "For modified 9Cr-1Mo steel … no difference of exponents was found at equal creep rate" | The p value with correlated constants is given instead |
| Tests of Type 304 that are given by ORNL-5285 and by the compilation of 1975 with another stress were counted twice, for heats 796, 926 and 414. The repair found more double tests that differ in the last digit or in the name of the heat: eight in the group of Type 304 at 593 °C, and others in Type 316 and at other temperatures | The table `creep-data` marks a test as repeated if heat, temperature, life and rate agree, whatever the stress is. `check.py` looks for such pairs. The values that could not be decided are evaluated in both ways |
| "Where one strength is rejected, at least one further quantity differs between heats", without conditions, and "needs a second quantity" for the 9Cr steels. For these steels the exact test does not reject a factor on time alone with an activation energy (p = 0.116) | The conclusion is bound to the assumptions of the test. The result for a factor on time is given for every group |
| "This is proved for a curve that is a polynomial of the stated degree and for independent, normally distributed scatter" | "With one standard deviation" and "tests not selected by their lives" added |
| "Exact test in pairs of heats, 122 heats" | 110 heats have enough tests for this test. The number comes from the program |
| "An equation for the creep life of the 2.25Cr steels needs …" | "Of these heats" |
| "An effect is established", "The probability of any false declaration in the whole study is at most 5 %". T22 gives no bound for a parameter that is correlated within a grade with one that determines the values | "Association". The bound holds for the parameters that are not related to the values within a grade |
| "m is the logarithm of the strength at the life that the average heat has at the reference stress", without the temperature. Result 6 had the same gap | "At the reference temperature" |
| "Rejected with the curve of fewer terms only" for the 12Cr steels. The table also has p = 0.001 for lives from 100 h | The selection by life violates the conditions of T24. The text says why this column does not count |
| The source of the lives contains ruptured tests only. Neither the assumptions nor the limitations named it | Named in both |
| "Their effects cannot be examined with these data" (V, Mo, W) | "With this test". The grades are defined by these elements |
| "Heat: one composition with one heat treatment", although the heats of Type 304 contain tests in two conditions | Definition by group |
| T24 was printed without the condition that the curve contains all lower powers of the reduced stress and the terms with constants of the heats. All curves used meet it | Condition added |
| Theorem 3: "other than 1", proved for a factor above 1 only | Proved for both |
| The limit for both factors rested on T12 only, because T13 contains no factor on time | T25 |
| A6: the observed ratio came from the nonlinear regression and the simulated ratios from its linear form | Both come from the nonlinear regression |
| "This check is not part of `evaluate.py`" (finer grid), and the result with a strength ratio of at most 5 without a program | Both are parts of `evaluate.py` |

## Errors found by a review of the textbook chapter

| Error | Correction |
|---|---|
| The likelihood ratio was summarised with "the distribution of the constants of the heats". That the heats are independent of each other stood in A3 only | Named in the results, in the method and in the table of assumptions. It is doubtful for the 9Cr and 12Cr groups |
| "The planned test rejects" both factors together. The test planned has independent constants and does not reject them for the 9Cr steels | "The likelihood ratio rejects", with the correlation named as a later change |
| "Equal exponents at equal life" without the temperature in result 6 and in the method | At the reference temperature, and at other temperatures for heats with q = 0 |
| T7 excluded a description with m and q only | The theorem excludes k, m and q |
