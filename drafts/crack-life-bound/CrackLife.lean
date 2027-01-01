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

`README.md` beside this file says in words what is proved here, what is assumed and what is not
known.

* `CrackLife.Growth`: cracks that grow by a power law of `C*`.
  `Growth.one_step` is Theorem 1, the grown area against the time and the rise of the creep power.
  `Growth.life` is Theorem 2, the same in steps. `steady_sharp`: Theorem 1 cannot be improved.
* `CrackLife.CreepPower`: the creep power of a cracked body as a least value, and Norton creep.
* `CrackLife.Bar`: a bar with cracks in one cross-section. `creepPower_bar_le`, `le_creepPower_bar`
  and `creepPower_bundle`, with `creepPower_mono` of the file before, are Theorem 3, and `bar_life`
  is Theorem 4, the guaranteed life of that bar.
* `CrackLife.HinderedBar`: `walled_life` and `partly_walled_life` are Theorem 4 for a bar whose
  contraction is hindered in one direction, fully or in part. `walled_life_free`: the estimates for
  free contraction are safe if it is hindered fully.
* `CrackLife.EarlyCreep`: `Early.life` is Theorem 5, Theorem 2 for a growth law that is faster at
  the start.
* `CrackLife.Transient`: `Transient.life` is Theorem 6, the same for the formula of R5 for `C(t)`.
  `Transient.sharp`: Theorem 6 cannot be improved. It is applied there.
* `CrackLife.Example`: cases with numbers. Theorem 4 in all its forms is applied to a bundle of
  wires, and Theorems 5 and 6 to a front with primary creep.

Status: every statement is **proved** (no `sorry`).
-/
