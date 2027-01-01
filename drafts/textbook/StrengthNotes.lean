module

public import StrengthNotes.Example

/-!
# Relations for the evaluation of creep and relaxation tests

These are steps that the textbook derives from the theorems of the drafts `stress-exponent` and
`strength-evolution`. `x` is the logarithm of the stress, `T` the temperature, `Rg` the gas
constant, `E` Young's modulus. `θ` is the temperature dependence of a strength: its logarithm has
the derivative `-θ/(Rg T²)`.

* `StrengthNotes/Temperature.lean`: creep rates at several temperatures on one curve.
* `StrengthNotes/RapidChange.lean`: the exponent after a rapid change of stress.
* `StrengthNotes/Relaxation.lean`: the rate of the stress in relaxation, and two relaxation tests.
* `StrengthNotes/Example.lean`: the cases with numbers.
-/
