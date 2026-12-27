module

public import Part6.Growth
public import Part6.Dwell
public import Part6.Layer
public import Part6.Fracture
public import Part6.Example

/-!
# Part VI: creep crack growth under varying load

* `Part6.Growth`: the growth law, the growth load and the resistance of the material (`G0` to
  `G10`).
* `Part6.Dwell`: the growth load of a relaxation dwell (`W1` to `W8`).
* `Part6.Layer`: depth laws, and a crack in a layer (`L1` to `L6`).
* `Part6.Fracture`: fracture at the end of growth (`F1` to `F14a`).
* `Part6.Example`: cracks, dwells and walls that are written out in full. Every theorem with a
  condition on a function or on all values of something is applied to one of them.

Status: every statement is **proved** (no `sorry`).
-/
