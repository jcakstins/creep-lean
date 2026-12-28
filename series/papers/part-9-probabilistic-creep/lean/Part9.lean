module

public import Part9.Casts
public import Part9.Population
public import Part9.Component
public import Part9.Link
public import Part9.Factor
public import Part9.NormalLink
public import Part9.Scatter
public import Part9.Time
public import Part9.Strength
public import Part9.Example

/-!
# Part IX: Scatter of creep damage between casts

* `Casts`: the chance that the next casts lie above the tested ones.
* `Population`: a share of all casts with confidence, and why no rule promises more.
* `Component`: the damage of components made from an untested cast.
* `Link`: the failure probability when the link between creep rate and ductility is unknown.
* `Factor`: one analysis under steady load gives that probability.
* `NormalLink`: when a correlation between creep rate and ductility helps.
* `Scatter`: how a component passes on the scatter of the casts, from one analysis.
* `Time`: the scatter at every load, against the time over the redistribution time.
* `Strength`: one hidden strength for each cast, and what it predicts.
* `Example`: every statement applied to a case with numbers.
-/
