module

public import CrackTipExponent.PathBounds

/-!
# A field that moves with the tip

`perStress` has the creep strain that a material point gets per unit of `ln σ` while the tip comes
closer at a constant speed. In linear adaptation this strain gives a group that varies along the
path. `variableGroup` bounds the excess of the creep rate by the largest value of the group.
-/

@[expose] public section

open Set Real

namespace CrackTipExponent

/-- **Linear adaptation with a group that varies along the path.** The excess `L` changes by
`d - P L` per unit of `x = ln (σ/σ₀)`, and it is zero at the start. If the group `P` lies between 0
and `p` on the path, the excess divided by `X` lies between `d - d p X/2` and `d`. The mean exponent
is this value plus the exponent of the adapted rate. -/
theorem variableGroup {L P : ℝ → ℝ} {d p X : ℝ} (hX : 0 < X) (hd : 0 ≤ d)
    (hL : ∀ x ∈ Icc 0 X, HasDerivAt L (d - P x * L x) x) (start : L 0 = 0)
    (low : ∀ x ∈ Icc 0 X, 0 ≤ P x) (high : ∀ x ∈ Icc 0 X, P x ≤ p) :
    d - d * p * X / 2 ≤ L X / X ∧ L X / X ≤ d := by
  have sub : ∀ x ∈ Icc 0 X, Icc 0 x ⊆ Icc 0 X := fun x hx => Icc_subset_Icc le_rfl hx.2
  have pos : ∀ x ∈ Icc 0 X, 0 ≤ L x := fun x hx =>
    stays hx.1 (fun u hu => hL u (sub x hx hu)) start.ge fun u hu neg => by
      nlinarith [mul_nonneg (low u (sub x hx hu)) (neg_nonneg.2 neg.le)]
  have top : ∀ x ∈ Icc 0 X, L x ≤ d * x := fun x hx => by
    have := stays hx.1
      (fun u hu => ((hasDerivAt_id' u).const_mul d).sub (hL u (sub x hx hu))) (by simp [start])
      fun u hu _ => by nlinarith [mul_nonneg (low u (sub x hx hu)) (pos u (sub x hx hu))]
    simpa using this
  have deriv : ∀ u ∈ Icc 0 X, HasDerivAt (fun u => L u - (d * u - d * p * (u ^ 2 / 2)))
      (d - P u * L u - (d - d * p * u)) u := fun u hu =>
    ((hL u hu).sub (((hasDerivAt_id' u).const_mul d).sub
      (((hasDerivAt_pow 2 u).div_const 2).const_mul (d * p)))).congr_deriv (by
        push_cast
        ring)
  have bottom := stays hX.le deriv (by simp [start]) fun u hu _ => by
    have a := mul_le_mul (high u hu) (top u hu) (pos u hu) ((low u hu).trans (high u hu))
    linarith
  constructor
  · rw [le_div_iff₀ hX]
    linarith
  · rw [div_le_iff₀ hX]
    exact top X (right_mem_Icc.2 hX.le)

/-- **Theorem D (steadily moving field).** The field moves with the tip at the speed `v`. At the
distance `r` ahead of the tip the stress is `s r ^ (-p)`. A material point at the distance `a - v t`
from the tip has the creep strain `R r / (p v)` per unit of `ln σ`. -/
theorem perStress {a v p s R : ℝ} {t : ℝ} (hv : 0 < v) (hp : 0 < p) (hs : 0 < s)
    (ahead : 0 < a - v * t) :
    HasDerivAt (fun u => log (s * (a - v * u) ^ (-p))) (p * v / (a - v * t)) t ∧
      R / (p * v / (a - v * t)) = R * (a - v * t) / (p * v) := by
  constructor
  · have near : (fun u => log (s * (a - v * u) ^ (-p))) =ᶠ[nhds t]
        fun u => log s + -p * log (a - v * u) := by
      have : ∀ᶠ u in nhds t, 0 < a - v * u :=
        (by fun_prop : ContinuousAt (fun u => a - v * u) t).eventually (lt_mem_nhds ahead)
      filter_upwards [this] with u hu
      rw [log_mul hs.ne' (rpow_pos_of_pos hu _).ne', log_rpow hu]
    have line : HasDerivAt (fun u => a - v * u) (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub a
    have := ((line.log ahead.ne').const_mul (-p)).const_add (log s)
    exact (this.congr_of_eventuallyEq near).congr_deriv (by ring)
  · field_simp

end CrackTipExponent
