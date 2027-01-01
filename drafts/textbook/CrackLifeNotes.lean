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
# Guaranteed life of a body with cracks: supplement to Theorems 1 to 6

`CrackLife` in `drafts/crack-life-bound` proves Theorems 1 to 6. These files prove the other
mathematical statements of the textbook on this subject: cases of equality, cases without a
condition, relations between quantities, and the exercises. The definitions of a growing crack, of
a body in equilibrium and of Norton creep are those of `CrackLife`.

* `OneStep`: when Theorem 1 is an equality, the best exponent, the exact time and two fronts.
* `Steps`: slopes that fall, and the error of the sum of Theorem 2.
* `CreepPower`: the multiaxial Norton law, the minimum principle, two bars and plane strain.
* `BarSlopes`: the slopes of the bound in Theorem 4 and the limit of many steps.
* `EarlyCreep`: the factor of early creep and the redistribution time in Theorem 6.
* `Bounds`: a lower bound of the creep power from any motion, and a test of the energy balance.
* `Triangle`, `CornerRules`: integrals over one triangle from the values at its corners.
* `Mesh`, `TwoValues`: a mesh of triangles, and its two values of the creep power.
* `Example`, `MeshExample`: cases with numbers, and the exercises.
-/
