module

public import Mathlib

/-!
# Relations between heats: factors on strength and on time

The theorems on two heats are in `exponent-statistics/HeatFactors.lean`, those on the regression in
`exponent-statistics/StatisticalInference.lean`. This file proves the remaining relations that the
pages `two-heats`, `equal-life` and `regression` print: the slope of the rupture stress, the change of
the stress for ten times the life, the Norton law, the exponential law, and two mechanisms in parallel.
-/

@[expose] public section

open Set Real

namespace HeatsNotes

/-- **Slope of the rupture stress.** `f` is the logarithm of the life as a function of the logarithm of
the stress. Its slope at the stress considered is `-n`, with `n ≠ 0`. `X` is the logarithm of the
rupture stress as a function of the logarithm `y` of the life, continuous on an interval. Then the slope
of `X` is `-1/n`. -/
theorem ruptureStressSlope {f X : ℝ → ℝ} {a b y n : ℝ} (hy : y ∈ Ioo a b)
    (hX : ContinuousOn X (Ioo a b)) (inv : ∀ y ∈ Ioo a b, f (X y) = y)
    (hf : HasDerivAt f (-n) (X y)) (hn : n ≠ 0) : HasDerivAt X (-(1 / n)) y := by
  have h := hf.of_local_left_inverse (hX.continuousAt (isOpen_Ioo.mem_nhds hy)) (neg_ne_zero.2 hn)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) inv)
  convert h using 1
  rw [inv_neg, one_div]

/-- **Ten times the life.** With a constant exponent `n > 0` the life is `A σ^(-n)`. If the stress `σ'`
gives ten times the life of the stress `σ`, then `σ' = σ / 10^(1/n)`. -/
theorem decade {A n σ σ' : ℝ} (hA : 0 < A) (hn : 0 < n) (hσ : 0 < σ) (hσ' : 0 < σ')
    (ten : A * σ' ^ (-n) = 10 * (A * σ ^ (-n))) : σ' = σ / 10 ^ (1 / n) := by
  have h1 : σ' ^ (-n) = 10 * σ ^ (-n) := by
    apply mul_left_cancel₀ hA.ne'; rw [ten]; ring
  have h2 : log σ' = log σ - 1 / n * log 10 := by
    have h := congrArg log h1
    rw [log_rpow hσ', log_mul (by norm_num) (rpow_pos_of_pos hσ _).ne', log_rpow hσ] at h
    field_simp
    linarith
  rw [← exp_log hσ', h2, exp_sub, exp_log hσ, rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
    mul_comm (log 10)]

/-- **Norton law.** A factor on strength `S` is the same as a factor on time `S^(-n)`. -/
theorem nortonBoth {σ σ₀ S n : ℝ} (hσ : 0 < σ) (h₀ : 0 < σ₀) (hS : 0 < S) :
    (σ / (S * σ₀)) ^ n = S ^ (-n) * (σ / σ₀) ^ n := by
  rw [show σ / (S * σ₀) = S⁻¹ * (σ / σ₀) by field_simp, mul_rpow (by positivity) (by positivity),
    inv_rpow hS.le, rpow_neg hS.le]

/-- **Exponential law, exponent.** For the creep rate `B exp(σ/s)` the stress exponent is `σ/s`. The
variable is the logarithm `x` of the stress. -/
theorem exponentialExponent {B s x : ℝ} (hB : B ≠ 0) :
    HasDerivAt (fun x => log (B * exp (exp x / s))) (exp x / s) x := by
  have e : (fun x => log (B * exp (exp x / s))) = fun x => log B + exp x / s := by
    funext x; rw [log_mul hB (exp_pos _).ne', log_exp]
  rw [e]
  exact ((hasDerivAt_exp x).div_const s).const_add _

/-- **Exponential law, two heats.** Two heats with the same constant `B` and the strengths `s` and `S s`
have the same creep rate if and only if the second has `S` times the stress of the first. The exponents
`σ/s` are then equal. -/
theorem exponentialStrength {B s S σA σB : ℝ} (hB : B ≠ 0) (hs : 0 < s) (hS : 0 < S) :
    (B * exp (σB / (S * s)) = B * exp (σA / s) ↔ σB = S * σA) ∧
    (σB = S * σA → σB / (S * s) = σA / s) := by
  have key : σB / (S * s) = σA / s ↔ σB = S * σA := by
    rw [div_eq_div_iff (by positivity) hs.ne']
    constructor
    · intro h; apply mul_right_cancel₀ hs.ne'; linarith
    · rintro rfl; ring
  exact ⟨⟨fun h => key.1 (exp_injective (mul_left_cancel₀ hB h)), fun h => by rw [key.2 h]⟩, key.2⟩

/-!
## Two mechanisms in parallel

The creep rate is `(σ/S)^p + c σ^q`. The page has `p = 12`, `q = 2` and `c = 10⁻³/(100 MPa)²`. Only
`S` differs between the heats.
-/

/-- **Exponent of two mechanisms.** The exponent is the mean of `p` and `q`, weighted with the shares of
the two terms in the creep rate. The variable is the logarithm of the stress. -/
theorem meanExponent {r₁ r₂ : ℝ → ℝ} {p q x : ℝ} (h₁ : HasDerivAt r₁ (p * r₁ x) x)
    (h₂ : HasDerivAt r₂ (q * r₂ x) x) (pos : r₁ x + r₂ x ≠ 0) :
    HasDerivAt (fun x => log (r₁ x + r₂ x)) ((p * r₁ x + q * r₂ x) / (r₁ x + r₂ x)) x :=
  (h₁.add h₂).log pos

/-- A power of the stress meets the condition of `meanExponent`. -/
lemma powerSlope (a k : ℝ) (p : ℕ) (x : ℝ) :
    HasDerivAt (fun x => a * (exp x / k) ^ p) (p * (a * (exp x / k) ^ p)) x := by
  have e : (fun x => a * (exp x / k) ^ p) = fun x => a / k ^ p * exp (p * x) := by
    funext x; rw [div_pow, ← exp_natCast_mul]; ring
  have e' : p * (a * (exp x / k) ^ p) = a / k ^ p * (exp (p * x) * (p * 1)) := by
    rw [div_pow, ← exp_natCast_mul]; ring
  rw [e, e']
  exact ((((hasDerivAt_id x).const_mul (p : ℝ)).exp).const_mul _)

/-- **Ratio of the stresses for equal creep rate.** Heat A has the strength `S` and heat B the strength
`ρ S` with `ρ ≥ 1`. The stresses `σ` of A and `q σ` of B give the same creep rate
`(σ/S)^12 + c σ²`. Then `q` lies between 1 and `ρ`. With `w = (σ/S)^12 / (c σ²)`, the ratio of the two
terms of heat A, `q² ≤ 1 + w` and `(q/ρ)^12 ≥ 1 - ρ²/w`. The ratio `q` therefore tends to 1 if the second
term governs (`w` small), and to `ρ` if the first one governs (`w` large). -/
theorem ratioOfStresses {S ρ c σ q : ℝ} (hS : 0 < S) (hρ : 1 ≤ ρ) (hc : 0 < c) (hσ : 0 < σ)
    (hq : 0 < q) (equal : (q * σ / (ρ * S)) ^ 12 + c * (q * σ) ^ 2 = (σ / S) ^ 12 + c * σ ^ 2) :
    (1 ≤ q ∧ q ≤ ρ) ∧ q ^ 2 ≤ 1 + (σ / S) ^ 12 / (c * σ ^ 2) ∧
      1 - ρ ^ 2 / ((σ / S) ^ 12 / (c * σ ^ 2)) ≤ (q / ρ) ^ 12 := by
  have hρ0 : 0 < ρ := by linarith
  set u := (σ / S) ^ 12 with hu
  set v := c * σ ^ 2 with hv
  have u0 : 0 < u := by positivity
  have v0 : 0 < v := by positivity
  have e : (q / ρ) ^ 12 * u + q ^ 2 * v = u + v := by
    rw [← equal, hu, hv]; field_simp
  have q1 : 1 ≤ q := by
    by_contra h
    push Not at h
    have a1 : q ^ 2 < 1 := pow_lt_one₀ hq.le h (by norm_num)
    have a2 : (q / ρ) ^ 12 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one hρ0).2 (by linarith))
    nlinarith
  have q2 : q ≤ ρ := by
    by_contra h
    push Not at h
    have a1 : 1 < (q / ρ) ^ 12 := one_lt_pow₀ ((one_lt_div hρ0).2 h) (by norm_num)
    have a2 : 1 ≤ q ^ 2 := one_le_pow₀ q1
    nlinarith
  refine ⟨⟨q1, q2⟩, ?_, ?_⟩
  · have a : 0 ≤ (q / ρ) ^ 12 * u := by positivity
    rw [← sub_le_iff_le_add', le_div_iff₀ v0]
    nlinarith
  · have a : q ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hq.le q2 2
    have b : ρ ^ 2 / (u / v) = ρ ^ 2 * v / u := by field_simp
    rw [b, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ u0]
    nlinarith

/-- **Change of the ratio and exponents.** For positive exponents at equal life, the relative strength of
heat B increases with the logarithm of the life, `1/nA - 1/nB > 0`, if and only if B has the higher
exponent. -/
theorem gainIff {nA nB : ℝ} (hA : 0 < nA) (hB : 0 < nB) : 0 < 1 / nA - 1 / nB ↔ nA < nB := by
  rw [sub_pos, one_div_lt_one_div hB hA]

/-! ## Examples with numbers -/

/-- The life `σ^(-5)`: exactly one stress gives ten times the life of the stress 100. By `decade` it is `100 / 10^(1/5)`. -/
theorem Example.decade_applied : ∃! σ : ℝ, 0 < σ ∧ 1 * σ ^ (-5 : ℝ) = 10 * (1 * 100 ^ (-5 : ℝ)) := by
  refine ⟨100 / 10 ^ (1 / (5 : ℝ)), ⟨by positivity, ?_⟩, fun σ ⟨hσ, ten⟩ => decade one_pos (by norm_num) (by norm_num) hσ ten⟩
  rw [div_rpow (by norm_num) (by positivity), ← rpow_mul (by norm_num), one_mul, one_mul]
  rw [show 1 / (5 : ℝ) * -5 = -1 by norm_num, rpow_neg_one]
  field_simp

/-- The logarithm of the life `-5 x` has the inverse `-y/5`, with the slope `-1/5`. -/
theorem Example.ruptureStressSlope_applied : HasDerivAt (fun y : ℝ => -y / 5) (-(1 / 5)) 1 :=
  ruptureStressSlope (f := fun x => -5 * x) (a := 0) (b := 2) ⟨one_pos, one_lt_two⟩ (by fun_prop)
    (fun y _ => by ring) (by simpa using (hasDerivAt_id (-1 / 5 : ℝ)).const_mul (-5)) (by norm_num)

/-- Exercise of the page: `s = 1`, `S = 1.25`, stress 5. The exponents at equal stress are 5 and 4. -/
theorem Example.factors_value : (5 : ℝ) / 1 = 5 ∧ (5 : ℝ) / (1.25 * 1) = 4 := by norm_num

/-- Equal shares of the exponents 12 and 2 give the exponent 7. -/
theorem Example.meanExponent_applied : HasDerivAt (fun x : ℝ => log (1 * (exp x / 1) ^ 12 + 1 * (exp x / 1) ^ 2)) 7 0 := by
  have h := meanExponent (p := (12 : ℕ)) (q := (2 : ℕ)) (powerSlope 1 1 12 0) (powerSlope 1 1 2 0)
    (by norm_num)
  convert h using 1
  norm_num

/-- Heat B has four times the strength of heat A. With `c = 4095/12288` and the stress 1 of heat A, the
stress of heat B for the same creep rate is 2, between 1 and 4. -/
theorem Example.ratioOfStresses_applied : (1 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 4 :=
  (ratioOfStresses (S := 1) (ρ := 4) (c := 4095 / 12288) (σ := 1) (q := 2) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num) (by norm_num)).1

end HeatsNotes
