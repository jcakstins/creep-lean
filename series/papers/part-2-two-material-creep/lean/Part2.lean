module

public import Part2.Approach
public import Part2.Bars
public import Part2.Energy
public import Part2.Example
public import Part2.Graded
public import Part2.Mirror
public import Part2.TwoBar

/-!
# Part II: Stress redistribution in two-material creep

Bars of different metals share a load and one total strain, and each creeps by its own law. How far
does the redistribution of stress take the creep strain of each bar from its steady state?

* `Part2.TwoBar`: two bars, their one relaxation equation, and what bounds them.
* `Part2.Bars`: any number of bars, and the bound that the start sets for each of them.
* `Part2.Graded`: a graded layer cut into slices, against a uniform layer.
* `Part2.Approach`: the time constant, the allowance and the layer on a bulk.
* `Part2.Energy`: the energy theorems of Boyle and Spence for bars in parallel.
* `Part2.Mirror`: the mirror image of a structure, and the bar that gains stress.
* `Part2.Example`: structures written out that meet the conditions of the theorems.

Status: every statement here is **proved** (no `sorry`). -/
