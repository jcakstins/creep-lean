module

public import Part5.CyclicDwell
public import Part5.Example
public import Part5.OneDwell
public import Part5.PlasticCycle

/-!
# Part V: A carburised layer under cyclic loading with dwells

A section is made of slices that share one strain. Each has its own modulus, yield stress and creep
law. The section is cycled with a tensile dwell, with or without elastic follow-up. How do the
slices share the creep strain?

* `Part5.CyclicDwell`: a dwell with follow-up, a hard slice against the bulk, the rules of the
  cycle.
* `Part5.OneDwell`: where the follow-up comes from, and the comparison in one dwell completed.
* `Part5.PlasticCycle`: the cycle from the laws of perfect plasticity, and its steady state.
* `Part5.Example`: sections, slices and cycles that meet the conditions of the theorems.

Status: every statement here is **proved** (no `sorry`). -/
