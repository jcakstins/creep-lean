module

public import CrackTipExponent.PathBounds
public import CrackTipExponent.SteadyGrowth
public import CrackTipExponent.Example

/-!
# Creep rate of a material point that approaches a crack tip

`t` is a parameter along the path of the material point, for example the time. `x` is the logarithm
of the stress, `y` the logarithm of the creep rate and `e` the creep strain. By Theorem 1 of the
draft on the strength evolution, `y' = n x' + c`, where `n` is the exponent at constant state and
`c` the rate of change of `y` in a creep test at constant stress in the same state. `S` is the
logarithm of the adapted creep rate as a function of `x`.

The files:

* `CrackTipExponent.PathBounds`: Theorems A, B and C, which bound the creep rate along the path.
* `CrackTipExponent.SteadyGrowth`: Theorem D for a field that moves with the tip, and linear
  adaptation with a group that varies along the path.
* `CrackTipExponent.Example`: every theorem applied to numbers.

Status: every statement is **proved** (no `sorry`).
-/
