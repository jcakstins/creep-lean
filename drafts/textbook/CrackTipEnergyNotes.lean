module

public import CrackTipEnergyNotes.Steps
public import CrackTipEnergyNotes.PowerField
public import CrackTipEnergyNotes.StrainRatio
public import CrackTipEnergyNotes.Strip
public import CrackTipEnergyNotes.PolarBalance
public import CrackTipEnergyNotes.AntiplaneBalance
public import CrackTipEnergyNotes.PlaneBalance
public import CrackTipEnergyNotes.WeightedMean
public import CrackTipEnergyNotes.SquareRoot
public import CrackTipEnergyNotes.OpeningMode
public import CrackTipEnergyNotes.Example

/-!
# Energy balance at a growing crack tip: single steps and explicit fields

The theorems T1, T2 and T3 are in `crack-tip-energy/CrackTipEnergy.lean`, and the definitions of the
fields and of the flux come from there. These files prove what the textbook derives besides: the
energy balance between two circles in anti-plane shear and in the plane, the single steps of the
proof of T1 with their constants, the crack-type field with its exact flux, the fields that show
which conditions the theorems need (a strip of high stress for T1, the elastic crack in the opening
mode for T3), and the weighted mean of T3.

The tip lies at the origin, the crack on `y = 0`, `x < 0`, and the crack grows towards positive `x`
with the speed `v`. `G` is the shear modulus, `A` and `n` are the constant and the exponent of the
creep law.

The files:

* `CrackTipEnergyNotes.Steps`: the steps of the proof of T1 with their constants.
* `CrackTipEnergyNotes.PowerField`: a stress that is a power of the distance, and its flux.
* `CrackTipEnergyNotes.StrainRatio`: creep strain against elastic strain, and the exponent 3.
* `CrackTipEnergyNotes.Strip`: a field with finite dissipation and an unbounded flux.
* `CrackTipEnergyNotes.PolarBalance`: the balance of a vector field between two circles.
* `CrackTipEnergyNotes.AntiplaneBalance`, `CrackTipEnergyNotes.PlaneBalance`: the energy balances,
  and T3 without a condition on the flux.
* `CrackTipEnergyNotes.WeightedMean`: what the mean of T3 says about the flux.
* `CrackTipEnergyNotes.SquareRoot`, `CrackTipEnergyNotes.OpeningMode`: the elastic crack in the
  opening mode, for which T3 fails below `n = 3`.
* `CrackTipEnergyNotes.Example`: cases with numbers.

Status: every statement is **proved** (no `sorry`).
-/
