module

public import Part1.Comparison
public import Part1.Defs
public import Part1.Relaxation
public import Part1.PrimaryLoad
public import Part1.Damage
public import Part1.CreepScatter
public import Part1.ScatterBand
public import Part1.ScatterShelves
public import Part1.Records
public import Part1.StrainHardening
public import Part1.HardeningLimits
public import Part1.HardeningTwoStage
public import Part1.HardeningPrimaryLoad
public import Part1.HardeningPrimaryLoadGeneral
public import Part1.HardeningPrimaryLoadLimit
public import Part1.Constraint
public import Part1.ConstraintThreshold
public import Part1.Existence
public import Part1.Example

/-!
# Part I: stress relaxation with elastic follow-up, and the damage per dwell

Definitions: `Defs`. The basic facts: `Comparison` (two solutions compared), `Relaxation` (one dwell
and two dwells), `Existence` (a dwell has a history) and `PrimaryLoad` (relaxation towards the
stress of a primary load). Damage per dwell: `Damage`. Its change with the creep rate:
`CreepScatter` (Norton creep and the master curve), `ScatterBand`, `ScatterShelves` (the shelves of
the ductility), `Records` (relaxation records) and `Constraint`, `ConstraintThreshold` (a mean
stress that does not relax). Strain hardening: `StrainHardening`, `HardeningLimits`,
`HardeningTwoStage`, and with a primary load `HardeningPrimaryLoad`, `HardeningPrimaryLoadGeneral`,
`HardeningPrimaryLoadLimit`. `Example` applies the theorems to written-out dwells.
-/
