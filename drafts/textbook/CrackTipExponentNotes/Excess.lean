module

public import Mathlib

/-!
# The excess of the creep rate over the adapted rate

The excess changes with the stress and by creep at constant stress (`excess`). `bounds` gives its
limits, which gives bounds of the rate (`rates`, `inRates`). Its conditions fail for a law with a
second variable that follows the excess (`delay`) and during unloading (`unloading`).
-/

@[expose] public section

open Set Real

namespace CrackTipExponentNotes

/-- **Excess along the path.** The creep rate changes by the stress at constant state, with the
exponent `n`, and by creep at constant stress, at the rate `c`. The excess over the adapted rate
changes at the rate `(n - S') x' + c`. -/
theorem excess {x y S : ℝ → ℝ} {t x' n c S' : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y (n * x' + c) t) (hS : HasDerivAt S S' (x t)) :
    HasDerivAt (fun u => y u - S (x u)) ((n - S') * x' + c) t :=
  (hy.sub (hS.comp t hx)).congr_deriv (by ring)

/-- **Limits of the excess as limits of the rate.** `exp y` is the creep rate and `exp s` the
adapted rate. -/
theorem rates {y s B : ℝ} (low : 0 ≤ y - s) (high : y - s ≤ B) :
    exp s ≤ exp y ∧ exp y ≤ exp B * exp s := by
  rw [← exp_add, exp_le_exp, exp_le_exp]
  constructor <;> linarith

/-- **`bounds` for rates.** The same limits as in `CrackTipExponent.bounds`, for the exponential
functions: `exp x` is the stress, `exp y` the creep rate and `exp s` the adapted rate at the end,
`x₀` and `y₀` belong to the start. -/
theorem inRates {x y s x₀ y₀ N : ℝ} (low : s ≤ y) (high : y ≤ y₀ + N * (x - x₀)) :
    exp s ≤ exp y ∧ exp y ≤ exp y₀ * (exp x / exp x₀) ^ N := by
  rw [← exp_sub, ← exp_mul, ← exp_add, exp_le_exp, exp_le_exp]
  constructor <;> linarith

/-- **Hardening in linear adaptation.** If the excess is at most `M`, creep at constant stress
decreases `ln R` by at most `h M` per unit of creep strain. `e'` is the creep rate. -/
theorem hardening {h L M e' : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e') (hL : L ≤ M) :
    -(h * M * e') ≤ -(h * L * e') := by
  gcongr

/-- **Below the adapted rate.** A law with a second variable `z` that follows the excess:
`L' = d - P z`. When the excess reaches zero and `z` exceeds `d/P` there, the excess becomes
negative immediately afterwards, and the condition of `bounds` on creep below the adapted rate
fails. -/
theorem delay {L z : ℝ → ℝ} {d P x : ℝ} (zero : L x = 0) (hL : HasDerivAt L (d - P * z x) x)
    (more : d < P * z x) : ∀ᶠ u in nhdsWithin x (Ioi x), L u < 0 := by
  have s := hL.tendsto_slope.eventually (gt_mem_nhds (sub_neg.2 more))
  have sub : Ioi x ⊆ {x}ᶜ := fun u hu => ne_of_gt hu
  filter_upwards [s.filter_mono (nhdsWithin_mono x sub), self_mem_nhdsWithin] with u hu hx
  rwa [slope_def_field, div_lt_iff₀ (sub_pos.2 hx), zero_mul, zero, sub_zero] at hu

/-- **Unloading.** If the stress decreases, the contribution of the stress to the change of the
excess is not positive, and neither is that to the change of the distance from the upper limit of
`bounds`. The signs that the proof of `bounds` needs are missing for both limits. -/
theorem unloading {n N S' x' : ℝ} (hx : x' ≤ 0) (hn : S' ≤ n) (hN : n ≤ N) :
    (n - S') * x' ≤ 0 ∧ (N - n) * x' ≤ 0 :=
  ⟨mul_nonpos_of_nonneg_of_nonpos (by linarith) hx, mul_nonpos_of_nonneg_of_nonpos (by linarith) hx⟩

end CrackTipExponentNotes
