module

public import StrengthEvolution.Example

/-!
# Change of the strength during creep

The creep rate depends on the stress, the temperature and a state of the microstructure. The state
changes at a rate that depends on the same three. `x` is the logarithm of the stress, `f` that of
the creep rate.

* `StrengthEvolution/StateEquation.lean`: Theorems 1 to 3, any number of state variables.
* `StrengthEvolution/OneVariable.lean`: Theorems 4 and 5.
* `StrengthEvolution/CommonFactor.lean`: Theorems 6, 7 and 11, a common factor of all rates and the
  strength of the initial state.
* `StrengthEvolution/EqualState.lean`: Theorems 8 to 10, tests that reach the same stress.
* `StrengthEvolution/Example.lean`: the cases with numbers.

Status: every statement is **proved** (no `sorry`).
-/
