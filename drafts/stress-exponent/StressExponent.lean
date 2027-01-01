module

public import StressExponent.Example

/-!
# The stress exponent and the activation energy of creep

`σ` is the stress, `T` the temperature, `Rg` the gas constant. The exponent `n` is the derivative of
the logarithm of the creep rate in the logarithm of the stress. The apparent activation energy is
`Q = Rg T² d(ln R)/dT` at a fixed stress.

* `StressExponent/GeneralForm.lean`: Theorem 1, and the velocity law of the simulation.
* `StressExponent/ActivationEnergy.lean`: Theorems 2 to 6, the exponent and the activation energy at
  one stress and temperature.
* `StressExponent/TwoStresses.lean`: Theorem 7, their change from one stress to another.
* `StressExponent/RapidChange.lean`: Theorems 13 and 14, a rapid change, a previous exposure and a
  strength that follows the stress.
* `StressExponent/StressDependence.lean`: Theorems 8 to 12, the exponent as a function of the
  stress.
* `StressExponent/Example.lean`: the cases with numbers.

Status: every statement is **proved** (no `sorry`).
-/
