module

public import CrackTipExponentNotes.Excess
public import CrackTipExponentNotes.Adaptation
public import CrackTipExponentNotes.TipField
public import CrackTipExponentNotes.Example

/-!
# Chapter of the textbook on the stress exponent at a crack tip

These are the relations of the pages `crack-tip-exponent`, `path-theorems` and `adaptation-group`
that are not in `crack-tip-exponent/CrackTipExponent.lean`. `x` is the logarithm of the stress and
`y` that of the creep rate, `S` that of the adapted rate as a function of `x`, and `L = y - S` the
excess.

The files:

* `CrackTipExponentNotes.Excess`: the change of the excess along the path, and the cases in which
  Theorem A fails.
* `CrackTipExponentNotes.Adaptation`: linear adaptation, its solution and the mean exponent.
* `CrackTipExponentNotes.TipField`: the adaptation group in the field of a crack tip.
* `CrackTipExponentNotes.Example`: cases with numbers.

Status: every statement is **proved** (no `sorry`).
-/
