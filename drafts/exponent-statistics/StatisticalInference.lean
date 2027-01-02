module

public import StatisticalInference.Example

/-!
# Conclusions of the statistical analysis and the assumptions from which they follow

The files cover the steps of `model.py`, `heatstats.py` and `evaluate.py` that lead from the fitted
numbers to a statement in the text. `HeatFactors.lean` has the five theorems on two heats.
`assumptions.md` has one row for each statement of the text.

Proved here, each from the conditions that stand in the theorem:

* what the constants `m` and `d` of a heat mean at equal life and at equal stress (`equalLife` to
  `timeIff`), when `k` and `m` cannot be separated (`constantExponent`), what a change of the
  reference stress does to them (`otherReference`), and that the sign of an effect can depend on the
  basis of comparison (`signDependsOnBasis`). A strength that depends on temperature lies outside
  the tested description (`strengthWithTemperature`);
* the probability that the permutation test declares an effect where there is none (`rankTest` to
  `severalFamilies`), and the form of it that the text uses, with permutations within the grades
  (`withinGrades`);
* the probability that the value of a test exceeds the simulated limit although one strength and one
  activation energy for each heat are sufficient, for known constants (`simulatedLimit`,
  `oneStrength`), and the same with a factor on time beside them and with constants of a heat that
  are correlated in any way (`equalExponents`);
* the same for an exact test that needs neither known constants nor a distribution of the constants
  of the heats (`testWithBounds`, `oneStrengthExact`);
* what the predicted fraction says, for which new composition it holds, and what the errors of the
  estimates permit (`shareIff` to `largestPossible`);
* what the slope on one parameter contains (`singleParameter`), what the share of variance from
  stress and temperature says (`sharesOfVariance`), and the comparison of models (`largerModel`,
  `aiccDifference`).

Not proved, and not provable here:

* that the steels meet a condition: the common curve is a polynomial of the stated terms, the
  scatter of the tests is independent and has the distribution that is simulated;
* that the programs find the largest likelihood and the smallest sum of squares, and that their
  numbers are right;
* that the estimated constants of the simulation are good enough for `simulatedLimit`, `oneStrength`
  and `equalExponents`. They hold for known constants and for one function of the data. The program
  estimates the constants. `oneStrengthExact` has none of these conditions;
* that a test rejects if a description is wrong. The power is computed by simulation;
* any statement on a cause.

The files of the folder `StatisticalInference`:

* `Regression.lean`: what the constants of a heat mean.
* `Permutations.lean`: the test with random permutations.
* `SimulatedLimit.lean`: a limit from simulated data.
* `ExactTest.lean`: the exact test of one strength.
* `Prediction.lean`: prediction for compositions left out, correlated parameters, comparison of
  models.
* `Example.lean`: each theorem applied to a case in which all its conditions hold together.
-/
