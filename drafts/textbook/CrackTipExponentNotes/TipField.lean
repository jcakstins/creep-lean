module

public import Mathlib

/-!
# The adaptation group in the field of a crack tip

The group compares the strain that removes the excess with the strain that a material point gets
while the stress rises (`group`). It is written out for the HRR field (`groupHRR`) and for a field
in which creep and elastic strain rates are of the same size (`groupElastic`).
-/

@[expose] public section

open Set Real

namespace CrackTipExponentNotes

/-- **Group.** At the distance `r` from a tip with the speed `v`, `ln σ` increases by `p v/(R r)`
per unit of creep strain, where `R` is the creep rate. The quotient of `h` and this number is
`h R r/(p v)`. -/
theorem group {h R r p v : ℝ} (hR : 0 < R) (hr : 0 < r) (hp : 0 < p) (hv : 0 < v) :
    h / (p * v / (R * r)) = h * R * r / (p * v) := by
  field_simp

/-- **Group in the HRR field.** The equivalent stress is `(C/(A I r))^(1/(n+1)) q`, the creep rate
`A σ^n`, and the power of the field `1/(n+1)`. -/
theorem groupHRR {h A n C I r q v σ : ℝ} (hA : 0 < A) (hn : 0 < n) (hC : 0 < C) (hI : 0 < I)
    (hr : 0 < r) (hq : 0 < q) (hv : 0 < v) (field : σ = (C / (A * I * r)) ^ (1 / (n + 1)) * q) :
    h * (A * σ ^ n) * r / (1 / (n + 1) * v) = h * (n + 1) * C * q ^ (n + 1) / (I * σ * v) := by
  have hb : 0 < C / (A * I * r) := by positivity
  have hσ : 0 < σ := by
    rw [field]
    positivity
  have n1 : n + 1 ≠ 0 := by positivity
  have e : σ ^ n * σ = C / (A * I * r) * q ^ (n + 1) := by
    rw [← rpow_add_one hσ.ne', field, mul_rpow (by positivity) hq.le, ← rpow_mul hb.le,
      one_div_mul_cancel n1, rpow_one]
  rw [eq_div_of_mul_eq hσ.ne' e]
  field_simp

/-- **Group where elastic and creep strain rates are of the same size.** The stress `σ` changes at
the rate `p v σ/r`, and the creep rate `R` is `ω` times the elastic strain rate. -/
theorem groupElastic {h R r p v σ E ω : ℝ} (hr : 0 < r) (hp : 0 < p) (hv : 0 < v) (hE : 0 < E)
    (hR : R = ω * (p * v * σ / r / E)) :
    R * r / (p * v) = ω * σ / E ∧ h * R * r / (p * v) = ω * h * σ / E := by
  subst hR
  constructor <;> field_simp

/-- **Rate of the stress.** At the distance `a - v t` ahead of the tip, `σ = s (a - v t)^(-p)`
changes at the rate `p v σ/r`. -/
theorem stressRate {a v p s t : ℝ} (ahead : 0 < a - v * t) :
    HasDerivAt (fun u => s * (a - v * u) ^ (-p))
      (p * v * (s * (a - v * t) ^ (-p)) / (a - v * t)) t := by
  have line : HasDerivAt (fun u => a - v * u) (-v) t := by
    simpa using ((hasDerivAt_id t).const_mul v).const_sub a
  refine ((line.rpow_const (Or.inl ahead.ne')).const_mul s).congr_deriv ?_
  rw [rpow_sub_one ahead.ne']
  field_simp

end CrackTipExponentNotes
