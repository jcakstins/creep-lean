module

public import Part8.Example
public import Part8.GrowingMetal
public import Part8.GrowingSolid
public import Part8.Instant
public import Part8.Layer

/-!
# Part VIII: Creep damage in a layer carburised in service

A body creeps under load while its surface hardens: the modulus, the yield stress, the creep rate
and the ductility change with time, and the hard layer grows inwards. Which of the bounds of Part
VII survive, and how much creep strain does such a layer take?

* `Part8.Instant`: a function that grows in jumps and slopes, bounded from each instant.
* `Part8.GrowingSolid`: a body whose stiffness grows, and what the bounds of Part VII become.
* `Part8.GrowingMetal`: metal that also yields, hardens and breaks, all changing with time.
* `Part8.Layer`: the creep strain and the damage of a layer in tension.
* `Part8.Example`: a section and a body that meet the conditions of the theorems.

Status: every statement here is **proved** (no `sorry`). -/
