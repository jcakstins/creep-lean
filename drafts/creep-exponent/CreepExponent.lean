module

public import CreepExponent.Example

/-!
# An exact balance for the stress exponent of dislocation creep

`README.md` beside this file says in words what is proved here, what is assumed and what is not
known.

* `CreepExponent/History.lean`: the setting of a creep test, the law of the dislocations, a history,
  the creep rate.
* `CreepExponent/Zoom.lean`: a history made smaller and faster is a history at a higher stress
  (`IsHistory.zoom`).
* `CreepExponent/Balance.lean`: a higher stress does the same as longer lengths and lower strengths
  (`trade`, Theorem 1), the stress exponent `m + 2` (`natural`, Theorem 2), what a measured exponent
  says about lengths and strengths (`structure_pays`, Theorem 3), and the same for the exponents
  (`sum_rule`, Theorem 4).
* `CreepExponent/EdgeDislocation.lean`: velocities and slip scale for straight edge dislocations in
  an elastic crystal (`edges_covariant`). Glide against friction has `m = 1` (`friction_power`).
  Glide by thermal activation has `m = 0`, if the drag of climb is listed as a strength
  (`thermal_power`, `thermal_climb`).
* `CreepExponent/Wall.lean`: a wall of dislocations in which everything is known (`Wall.bulkRate`).
* `CreepExponent/Example.lean`: Theorems 1 to 4, each applied to a wall with numbers.

Status: every statement is **proved** (no `sorry`).
-/
