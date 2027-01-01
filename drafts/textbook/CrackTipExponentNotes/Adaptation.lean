module

public import CrackTipExponent.SteadyGrowth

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

/-- **First line of the criterion.** Per unit of `x = ln (σ/σ₀)` the excess changes by `d - P L`,
with a group `P` of at least ten times the difference `d` of the exponents on the whole path. If the
excess lies between 0 and 0.1 at the start, it does so on the whole path. The rate is then at most
11 % above the adapted rate, and the mean exponent over an increase of `ln σ` by `X` differs from
that of the adapted rate, `m`, by at most `0.1/X`. -/
theorem criterionHigh {L P : ℝ → ℝ} {m d X : ℝ} (hX : 0 < X) (hd : 0 ≤ d)
    (hL : ∀ x ∈ Icc 0 X, HasDerivAt L (d - P x * L x) x) (start : 0 ≤ L 0) (start' : L 0 ≤ 0.1)
    (high : ∀ x ∈ Icc 0 X, 10 * d ≤ P x) :
    (∀ x ∈ Icc 0 X, 0 ≤ L x ∧ L x ≤ 0.1 ∧ exp (L x) ≤ 1.11) ∧
      |(m * X + (L X - L 0)) / X - m| ≤ 0.1 / X := by
  have sub : ∀ x ∈ Icc 0 X, Icc 0 x ⊆ Icc 0 X := fun x hx => Icc_subset_Icc le_rfl hx.2
  have pos : ∀ x ∈ Icc 0 X, 0 ≤ L x := fun x hx =>
    CrackTipExponent.stays hx.1 (fun u hu => hL u (sub x hx hu)) start fun u hu neg => by
      nlinarith [high u (sub x hx hu)]
  have top : ∀ x ∈ Icc 0 X, L x ≤ 0.1 := fun x hx => by
    have := CrackTipExponent.stays hx.1 (fun u hu => (hL u (sub x hx hu)).const_sub 0.1)
      (by linarith) fun u hu _ => by nlinarith [high u (sub x hx hu)]
    linarith
  have factor : exp (0.1 : ℝ) ≤ 1.11 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) ?_
    calc exp (0.1 : ℝ) ^ 10 = exp 1 := by
          rw [← exp_natCast_mul]
          norm_num
      _ ≤ 2.7182818286 := exp_one_lt_d9.le
      _ ≤ 1.11 ^ 10 := by norm_num
  refine ⟨fun x hx => ⟨pos x hx, top x hx, (exp_le_exp.2 (top x hx)).trans factor⟩, ?_⟩
  have last := right_mem_Icc.2 hX.le
  rw [show (m * X + (L X - L 0)) / X - m = (L X - L 0) / X by field_simp; ring, abs_div,
    abs_of_pos hX]
  gcongr
  exact abs_le.2 ⟨by linarith [pos X last], by linarith [top X last]⟩

/-- **Second line of the criterion.** Per unit of `x = ln (σ/σ₀)` the excess changes by `d - P L`,
with a group `P` between 0 and 0.1 on the whole path, and it is zero at the start. The mean exponent
over an increase of `ln σ` by at most 1 is then at most that at constant state, `m + d`, and less
than it by at most 5 % of `d`. -/
theorem criterionLow {L P : ℝ → ℝ} {m d X : ℝ} (hX : 0 < X) (hX' : X ≤ 1) (hd : 0 ≤ d)
    (hL : ∀ x ∈ Icc 0 X, HasDerivAt L (d - P x * L x) x) (start : L 0 = 0)
    (low : ∀ x ∈ Icc 0 X, 0 ≤ P x) (high : ∀ x ∈ Icc 0 X, P x ≤ 0.1) :
    (m + d) - 0.05 * d ≤ (m * X + L X) / X ∧ (m * X + L X) / X ≤ m + d := by
  have a := CrackTipExponent.variableGroup hX hd hL start low high
  rw [add_div, mul_div_cancel_right₀ m hX.ne']
  exact ⟨by nlinarith [a.1], by linarith [a.2]⟩

end CrackTipExponentNotes
