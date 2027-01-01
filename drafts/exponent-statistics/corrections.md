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
