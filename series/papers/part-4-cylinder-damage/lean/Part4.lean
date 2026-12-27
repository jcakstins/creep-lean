module

public import Part4.Cylinder
public import Part4.Example
public import Part4.Rings
public import Part4.Tube

/-!
# Part IV: Creep damage in a carburised cylinder

A long tube with closed ends is under internal pressure and creeps steadily. Its creep strength
varies with the radius: a carburised layer on the outer surface is stronger than the bulk. What does
the layer do to the stress state, to the creep rate and to the damage of the surface?

* `Part4.Cylinder`: the relations at one radius, and the stresses that follow from a given form.
* `Part4.Tube`: the steady state from the full equations, and the strain that a diameter records.
* `Part4.Rings`: a wall of rings, one uniform layer in place of many, multiaxial ductility factors
  in the wall, and the time to a given damage of the surface.
* `Part4.Example`: tubes that meet the conditions of the theorems.

Status: every statement here is **proved** (no `sorry`). -/
