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
