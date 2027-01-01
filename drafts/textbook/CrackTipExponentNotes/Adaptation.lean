module

public import Mathlib

/-!
# Linear adaptation and the mean exponent

In linear adaptation creep at constant stress removes the excess `L` in proportion to its size. Per
unit of `ln σ` the excess then changes by `d - P L`, with the difference `d` of the two exponents
and the group `P` (`adaptation`). The solution (`solution`) gives the mean exponent over an increase
of the stress (`meanExponent`), its limits (`meanLimits`) and a criterion with two lines
(`criterionHigh`, `criterionLow`).
-/

@[expose] public section

open Set Real

namespace CrackTipExponentNotes

/-- **Linear adaptation.** The exponents at constant state and of the adapted rate are `n` and `m`,
and creep at constant stress removes the excess at the rate `h L R`. Divided by the rate `p v/r` of
`ln σ`, the change of the excess is `(n - m) - Π L`. -/
theorem adaptation {n m h L R r p v : ℝ} (hr : 0 < r) (hp : 0 < p) (hv : 0 < v) :
    ((n - m) * (p * v / r) + -(h * L * R)) / (p * v / r) =
      (n - m) - h * R * r / (p * v) * L := by
  field_simp
  ring

/-- **Linear adaptation satisfies the conditions of Theorem A on creep at constant stress.** `R` is
the creep rate. -/
theorem linearLaw {h L R : ℝ} (hh : 0 ≤ h) (hR : 0 ≤ R) :
    (0 ≤ L → -(h * L * R) ≤ 0) ∧ (L < 0 → 0 ≤ -(h * L * R)) := by
  have q : 0 ≤ h * R := mul_nonneg hh hR
  exact ⟨fun l => by nlinarith, fun l => by nlinarith⟩

/-- **Solution.** Every function with `L' = d - P L` on `[0, X]` is the sum of a part that decays
and a part that approaches `d/P`. -/
theorem solution {L : ℝ → ℝ} {d P X : ℝ} (hP : P ≠ 0) (hX : 0 ≤ X)
    (hL : ∀ x ∈ Icc 0 X, HasDerivAt L (d - P * L x) x) :
    L X = L 0 * exp (-(P * X)) + d / P * (1 - exp (-(P * X))) := by
  have hd : ∀ x ∈ Icc 0 X, HasDerivAt (fun x => (L x - d / P) * exp (P * x)) 0 x := fun x hx => by
    have a := ((hL x hx).sub_const (d / P)).mul (((hasDerivAt_id' x).const_mul P).exp)
    refine a.congr_deriv ?_
    field_simp
    ring
  have e := constant_of_has_deriv_right_zero
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) X (right_mem_Icc.2 hX)
  simp only [mul_zero, exp_zero, mul_one] at e
  have : L X - d / P = (L 0 - d / P) * exp (-(P * X)) := by
    rw [← e, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  linarith

/-- **Approach.** The distance of the excess from `d/P` decreases by the factor `exp (-P X)`. -/
theorem approach {L₀ d P X : ℝ} :
    L₀ * exp (-(P * X)) + d / P * (1 - exp (-(P * X))) - d / P =
      (L₀ - d / P) * exp (-(P * X)) := by
  ring

/-- **Mean exponent.** `ln R` increases by `m X + L(X)` while `ln σ` increases by `X`, with
`L(0) = 0`. -/
theorem meanExponent {m d P X : ℝ} (hP : P ≠ 0) (hX : X ≠ 0) :
    (m * X + d / P * (1 - exp (-(P * X)))) / X = m + d * ((1 - exp (-(P * X))) / (P * X)) := by
  field_simp

/-- The fraction in the mean exponent lies between `1 - w/2` and the smaller of `1` and `1/w`. -/
theorem fraction {w : ℝ} (hw : 0 < w) :
    1 - w / 2 ≤ (1 - exp (-w)) / w ∧ (1 - exp (-w)) / w ≤ 1 ∧ (1 - exp (-w)) / w ≤ 1 / w := by
  have a : 1 - w ≤ exp (-w) := by linarith [add_one_le_exp (-w)]
  have b : exp (-w) ≤ 1 - w + w ^ 2 / 2 := by
    have q := quadratic_le_exp_of_nonneg hw.le
    have pos : 0 < 1 + w + w ^ 2 / 2 := by positivity
    rw [exp_neg]
    calc (exp w)⁻¹ ≤ (1 + w + w ^ 2 / 2)⁻¹ := inv_anti₀ pos q
      _ ≤ 1 - w + w ^ 2 / 2 := by
        rw [inv_le_iff_one_le_mul₀ pos]
        nlinarith [sq_nonneg w, sq_nonneg (w ^ 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hw]
    linarith
  · rw [div_le_one hw]
    linarith
  · gcongr
    linarith [exp_pos (-w)]

/-- **Limits of the mean exponent.** With `d ≥ 0` it lies between `m + d (1 - P X/2)` and the
smaller of `m + d` and `m + d/(P X)`. -/
theorem meanLimits {m d P X : ℝ} (hd : 0 ≤ d) (hP : 0 < P) (hX : 0 < X) :
    m + d * (1 - P * X / 2) ≤ m + d * ((1 - exp (-(P * X))) / (P * X)) ∧
      m + d * ((1 - exp (-(P * X))) / (P * X)) ≤ m + d ∧
      m + d * ((1 - exp (-(P * X))) / (P * X)) ≤ m + d / (P * X) := by
  obtain ⟨a, b, c⟩ := fraction (mul_pos hP hX)
  have a' := mul_le_mul_of_nonneg_left a hd
  have b' := mul_le_mul_of_nonneg_left b hd
  have c' := mul_le_mul_of_nonneg_left c hd
  rw [mul_one_div] at c'
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **First line of the criterion.** If the group exceeds ten times the difference `d` of the
exponents, the limit `d/P` of the excess is at most 0.1. A rate whose excess is at most 0.1 is at
most 11 % above the adapted rate. -/
theorem criterionHigh {d P L : ℝ} (hd : 0 ≤ d) (hP : 10 * d < P) (hL : L ≤ 0.1) :
    d / P ≤ 0.1 ∧ exp L ≤ 1.11 := by
  constructor
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · refine (exp_le_exp.2 hL).trans (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) ?_)
    calc exp (0.1 : ℝ) ^ 10 = exp 1 := by
          rw [← exp_natCast_mul]
          norm_num
      _ ≤ 2.7182818286 := exp_one_lt_d9.le
      _ ≤ 1.11 ^ 10 := by norm_num

/-- **Second line of the criterion.** With `P ≤ 0.1`, the mean exponent over an increase of `ln σ`
by at most 1 is less than that at constant state, `m + d`, by at most 5 % of `d`. -/
theorem criterionLow {m d P X : ℝ} (hd : 0 ≤ d) (hP : 0 < P) (hP' : P ≤ 0.1) (hX : 0 < X)
    (hX' : X ≤ 1) :
    (m + d) - 0.05 * d ≤ m + d * ((1 - exp (-(P * X))) / (P * X)) := by
  have a := (meanLimits (m := m) hd hP hX).1
  have b : P * X ≤ 0.1 := by nlinarith
  nlinarith

end CrackTipExponentNotes
