module

public import Foundations.Example

/-!
# Foundations

Statements on the foundations in the textbook. Laws of the material are conditions of the theorems.
Their sources stand in the text. Powers with a real exponent are those of Mathlib. A derivative that
does not exist has the value 0, and so has a division by zero. The conditions exclude these cases
where the text speaks of a derivative or of a quotient.

* `Foundations/CreepLaw.lean`: the stress exponent of a creep law.
* `Foundations/StrongerHeat.lean`: the exponents of two heats of different strength.
* `Foundations/Evaluation.lean`: exponents from tests, and their errors.
* `Foundations/Temperature.lean`: the apparent activation energy.
* `Foundations/Life.lean`: the time to rupture, and the wall of a pipe.
* `Foundations/DislocationCreep.lean`: the creep rate of moving dislocations.
* `Foundations/CrackTipParameter.lean`: `C*` from the displacement rate.
* `Foundations/StressState.lean`: the creep law for a general state of stress.
* `Foundations/PathIntegral.lean`: the integral of `C*` around a rectangle.
* `Foundations/StationaryCrack.lean`: the field at a stationary crack, and the creep zone.
* `Foundations/GrowingCrack.lean`: the field at a growing crack.
* `Foundations/Example.lean`: the cases with numbers.
-/
