module

public import RuptureTimeScale.Example

/-!
# Time scales of creep and of rupture

`σ` is the stress, `T` the absolute temperature, `s(T)` a characteristic strength of the steel and
`y = σ/s(T)` the reduced stress. `Dc(T)` is a factor of the creep rate and `Ds(T)` a factor of every
rate of change of the microstructure. "One factor" means `Dc = Ds = D`. `r` is the minimum creep
rate, `tr` the time to rupture, and `v = 1/(R T)` with the gas constant `R`.

* `RuptureTimeScale/Steel.lean`: Statement A, one factor of all rates.
* `RuptureTimeScale/TwoFactors.lean`: Theorem D1, two factors in the law of a steel.
* `RuptureTimeScale/ApparentValues.lean`: Theorem A5, Statement B and Theorem D2, apparent exponents
  and activation energies.
* `RuptureTimeScale/Relation.lean`: Statement C, one Monkman-Grant relation and one factor.
* `RuptureTimeScale/Slope.lean`: Theorems D3 to D6, slopes in the Monkman-Grant diagram.
* `RuptureTimeScale/Example.lean`: the cases with numbers.

Status: every statement is **proved** (no `sorry`).
-/
