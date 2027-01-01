module

public import StressExponentNotes.Example

/-!
# Relations behind the origin of the high stress exponent

These are steps that the textbook derives from the theorems of the drafts `creep-exponent` and
`stress-exponent`, and the numbers of its text. The names are those of the textbook: `σ` stress, `G`
shear modulus, `b` Burgers vector, `l` length, `s` strength, `T` temperature, `Rg` gas constant, `n`
stress exponent, `Q` apparent activation energy, `θ` temperature dependence of a strength. `x` is
the logarithm of the stress. A slope against the logarithm of a quantity is the derivative with
respect to its logarithm.

* `StressExponentNotes/ClassicalModel.lean`: the exponent and the activation energy of the classical
  model.
* `StressExponentNotes/Scaling.lean`: the change of scale of stress, length and strength.
* `StressExponentNotes/SumRule.lean`: the sum rule for the exponent, and laws that it applies to.
* `StressExponentNotes/Temperature.lean`: strengths that depend on temperature.
* `StressExponentNotes/StressDependence.lean`: exponents that depend on the stress.
* `StressExponentNotes/Example.lean`: the cases with numbers.
-/
