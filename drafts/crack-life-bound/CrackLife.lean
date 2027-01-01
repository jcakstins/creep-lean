module

public import CrackLife.Growth
public import CrackLife.CreepPower
public import CrackLife.Bar
public import CrackLife.HinderedBar
public import CrackLife.EarlyCreep
public import CrackLife.Transient
public import CrackLife.Example

/-!
# A guaranteed life for cracks in a creeping body



* `CrackLife.Growth`: cracks that grow by a power law of `C*`.
  `Growth.one_step`: the grown area against the time and the rise of the creep power.
  `Growth.life`: the same in steps. `steady_sharp`: `Growth.one_step` cannot be improved.
* `CrackLife.CreepPower`: the creep power of a cracked body as a least value, and Norton creep.
* `CrackLife.Bar`: a bar with cracks in one cross-section. `creepPower_bar_le`, `le_creepPower_bar`
  and `creepPower_bundle` bound its creep power, with `creepPower_mono` of the file before.
  `bar_life` is the guaranteed life of that bar.
* `CrackLife.HinderedBar`: `walled_life` and `partly_walled_life` are the same as `bar_life` for a
  bar whose contraction is hindered in one direction, fully or in part. `walled_life_free`: the
  estimates for free contraction are safe if it is hindered fully.
* `CrackLife.EarlyCreep`: `Early.life`: `Growth.life` for a growth law that is faster at
  the start.
* `CrackLife.Transient`: `Transient.life`: the same for the formula of R5 for `C(t)`.
  `Transient.sharp`: `Transient.life` cannot be improved. It is applied there.
* `CrackLife.Example`: cases with numbers. `bar_life` in all its forms is applied to a bundle of
  wires, and `Early.life` and `Transient.life` to a front with primary creep.

Status: every statement is **proved** (no `sorry`).
-/
