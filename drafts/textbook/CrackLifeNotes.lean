module

public import CrackLifeNotes.BarSlopes
public import CrackLifeNotes.Bounds
public import CrackLifeNotes.CornerRules
public import CrackLifeNotes.CreepPower
public import CrackLifeNotes.EarlyCreep
public import CrackLifeNotes.Example
public import CrackLifeNotes.Mesh
public import CrackLifeNotes.MeshExample
public import CrackLifeNotes.OneStep
public import CrackLifeNotes.Steps
public import CrackLifeNotes.Triangle
public import CrackLifeNotes.TwoValues

/-!
# Guaranteed life of a body with cracks: supplement to `CrackLife`

`CrackLife` in `drafts/crack-life-bound` proves the bounds. These files prove the other
mathematical statements of the textbook on this subject: cases of equality, cases without a
condition, relations between quantities, and the exercises. The definitions of a growing crack, of
a body in equilibrium and of Norton creep are those of `CrackLife`.

* `OneStep`: when `Growth.one_step` is an equality, the best exponent, the exact time and two
  fronts.
* `Steps`: slopes that fall, and the error of the sum of `Growth.life`.
* `CreepPower`: the multiaxial Norton law, the minimum principle, two bars and plane strain.
* `BarSlopes`: the slopes of the bound in `bar_life` and the limit of many steps.
* `EarlyCreep`: the factor of early creep and the redistribution time in `Transient.life`.
* `Bounds`: a lower bound of the creep power from any motion, and a test of the energy balance.
* `Triangle`, `CornerRules`: integrals over one triangle from the values at its corners.
* `Mesh`, `TwoValues`: a mesh of triangles, and its two values of the creep power.
* `Example`, `MeshExample`: cases with numbers, and the exercises.
-/
