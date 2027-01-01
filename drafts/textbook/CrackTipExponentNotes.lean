module

public import Mathlib

/-!
# Chapter of the textbook on the stress exponent at a crack tip

These are the relations of the pages `crack-tip-exponent`, `path-theorems` and `adaptation-group` that are not in `crack-tip-exponent/CrackTipExponent.lean`. `x` is the logarithm of the
stress and `y` that of the creep rate, `S` that of the adapted rate as a function of `x`, and `L = y - S` the excess.
-/

open Set Real

@[expose] public noncomputable section

namespace CrackTipExponentNotes

/-- **Excess along the path.** The creep rate changes by the stress at constant state, with the exponent `n`, and by creep at
constant stress, at the rate `c`. The excess over the adapted rate changes at the rate `(n - S') x' + c`. -/
theorem excess {x y S : ℝ → ℝ} {t x' n c S' : ℝ} (hx : HasDerivAt x x' t) (hy : HasDerivAt y (n * x' + c) t)
    (hS : HasDerivAt S S' (x t)) : HasDerivAt (fun u => y u - S (x u)) ((n - S') * x' + c) t :=
  (hy.sub (hS.comp t hx)).congr_deriv (by ring)

/-- **Limits of the excess as limits of the rate.** `exp y` is the creep rate and `exp s` the adapted rate. -/
theorem rates {y s B : ℝ} (low : 0 ≤ y - s) (high : y - s ≤ B) : exp s ≤ exp y ∧ exp y ≤ exp B * exp s :=
  ⟨exp_le_exp.2 (by linarith), by rw [← exp_add]; exact exp_le_exp.2 (by linarith)⟩

/-- **Theorem A for rates.** The same limits as in `CrackTipExponent.bounds`, for the exponential functions: `exp x` is the
stress, `exp y` the creep rate and `exp s` the adapted rate at the end, `x₀` and `y₀` belong to the start. -/
theorem inRates {x y s x₀ y₀ N : ℝ} (low : s ≤ y) (high : y ≤ y₀ + N * (x - x₀)) :
    exp s ≤ exp y ∧ exp y ≤ exp y₀ * (exp x / exp x₀) ^ N := by
  refine ⟨exp_le_exp.2 low, ?_⟩
  rw [← exp_sub, ← exp_mul, ← exp_add]
  exact exp_le_exp.2 (by linarith)

/-- **Group.** At the distance `r` from a tip with the speed `v`, `ln σ` increases by `p v/(R r)` per unit of creep strain,
where `R` is the creep rate. The quotient of `h` and this number is `h R r/(p v)`. -/
theorem group {h R r p v : ℝ} (hR : 0 < R) (hr : 0 < r) (hp : 0 < p) (hv : 0 < v) :
    h / (p * v / (R * r)) = h * R * r / (p * v) := by
  field_simp

/-- **Linear adaptation.** The exponents at constant state and of the adapted rate are `n` and `m`, and creep at constant stress
removes the excess at the rate `h L R`. Divided by the rate `p v/r` of `ln σ`, the change of the excess is `(n - m) - Π L`. -/
theorem adaptation {n m h L R r p v : ℝ} (hr : 0 < r) (hp : 0 < p) (hv : 0 < v) :
    ((n - m) * (p * v / r) + -(h * L * R)) / (p * v / r) = (n - m) - h * R * r / (p * v) * L := by
  field_simp
  ring

/-- **Linear adaptation satisfies the conditions of Theorem A on creep at constant stress.** `R` is the creep rate. -/
theorem linearLaw {h L R : ℝ} (hh : 0 ≤ h) (hR : 0 ≤ R) :
    (0 ≤ L → -(h * L * R) ≤ 0) ∧ (L < 0 → 0 ≤ -(h * L * R)) := by
  have q : 0 ≤ h * R := mul_nonneg hh hR
  exact ⟨fun l => by nlinarith, fun l => by nlinarith⟩

/-- **Solution.** Every function with `L' = d - P L` on `[0, X]` is the sum of a part that decays and a part that approaches
`d/P`. -/
theorem solution {L : ℝ → ℝ} {d P X : ℝ} (hP : P ≠ 0) (hX : 0 ≤ X)
    (hL : ∀ x ∈ Icc 0 X, HasDerivAt L (d - P * L x) x) :
    L X = L 0 * exp (-(P * X)) + d / P * (1 - exp (-(P * X))) := by
  have key : ∀ x ∈ Icc 0 X, (fun x => (L x - d / P) * exp (P * x)) x = (fun x => (L x - d / P) * exp (P * x)) 0 := by
    have hd : ∀ x ∈ Icc 0 X, HasDerivAt (fun x => (L x - d / P) * exp (P * x)) 0 x := fun x hx => by
      have a := ((hL x hx).sub_const (d / P)).mul (((hasDerivAt_id' x).const_mul P).exp)
      refine a.congr_deriv ?_
      field_simp
      ring
    exact constant_of_has_deriv_right_zero (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      fun x hx => (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt
  have e := key X (right_mem_Icc.2 hX)
  simp only [mul_zero, exp_zero, mul_one] at e
  have q : exp (P * X) * exp (-(P * X)) = 1 := by rw [← exp_add]; simp
  have : L X - d / P = (L 0 - d / P) * exp (-(P * X)) := by
    rw [← e, mul_assoc, q, mul_one]
  linarith

/-- **Approach.** The distance of the excess from `d/P` decreases by the factor `exp (-P X)`. -/
theorem approach {L₀ d P X : ℝ} :
    L₀ * exp (-(P * X)) + d / P * (1 - exp (-(P * X))) - d / P = (L₀ - d / P) * exp (-(P * X)) := by
  ring

/-- **Mean exponent.** `ln R` increases by `m X + L(X)` while `ln σ` increases by `X`, with `L(0) = 0`. -/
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
  · rw [le_div_iff₀ hw]; nlinarith
  · rw [div_le_one hw]; linarith
  · exact div_le_div_of_nonneg_right (by linarith [exp_pos (-w)]) hw.le

/-- **Limits of the mean exponent.** With `d ≥ 0` it lies between `m + d (1 - P X/2)` and the smaller of `m + d` and
`m + d/(P X)`. -/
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

/-- **First line of the criterion.** If the group exceeds ten times the difference `d` of the exponents, the limit `d/P` of the
excess is at most 0.1. A rate whose excess is at most 0.1 is at most 11 % above the adapted rate. -/
theorem criterionHigh {d P L : ℝ} (hd : 0 ≤ d) (hP : 10 * d < P) (hL : L ≤ 0.1) : d / P ≤ 0.1 ∧ exp L ≤ 1.11 := by
  constructor
  · rw [div_le_iff₀ (by linarith)]; linarith
  · have h : exp (0.1 : ℝ) ≤ 1.11 := by
      have e : exp (0.1 : ℝ) ^ 10 = exp 1 := by rw [← exp_natCast_mul]; norm_num
      by_contra! c
      have p := pow_lt_pow_left₀ c (by norm_num) (n := 10) (by norm_num)
      rw [e] at p
      have u := exp_one_lt_d9
      have : (2.7182818286 : ℝ) < 1.11 ^ 10 := by norm_num
      linarith
    exact (exp_le_exp.2 hL).trans h

/-- **Second line of the criterion.** With `P ≤ 0.1`, the mean exponent over an increase of `ln σ` by at most 1 is less than that
at constant state, `m + d`, by at most 5 % of `d`. -/
theorem criterionLow {m d P X : ℝ} (hd : 0 ≤ d) (hP : 0 < P) (hP' : P ≤ 0.1) (hX : 0 < X) (hX' : X ≤ 1) :
    (m + d) - 0.05 * d ≤ m + d * ((1 - exp (-(P * X))) / (P * X)) := by
  have a := (meanLimits (m := m) hd hP hX).1
  have b : P * X ≤ 0.1 := by nlinarith
  nlinarith

/-- **Hardening in linear adaptation.** If the excess is at most `M`, creep at constant stress decreases `ln R` by at most `h M`
per unit of creep strain. `e'` is the creep rate. -/
theorem hardening {h L M e' : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e') (hL : L ≤ M) : -(h * M * e') ≤ -(h * L * e') := by
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hh) he
  linarith

/-- **Group in the HRR field.** The equivalent stress is `(C/(A I r))^(1/(n+1)) q`, the creep rate `A σ^n`, and the power of the
field `1/(n+1)`. -/
theorem groupHRR {h A n C I r q v σ : ℝ} (hA : 0 < A) (hn : 0 < n) (hC : 0 < C) (hI : 0 < I) (hr : 0 < r) (hq : 0 < q)
    (hv : 0 < v) (field : σ = (C / (A * I * r)) ^ (1 / (n + 1)) * q) :
    h * (A * σ ^ n) * r / (1 / (n + 1) * v) = h * (n + 1) * C * q ^ (n + 1) / (I * σ * v) := by
  have hb : 0 < C / (A * I * r) := by positivity
  have hσ : 0 < σ := by rw [field]; positivity
  have n1 : n + 1 ≠ 0 := by positivity
  have e : σ ^ n * σ = C / (A * I * r) * q ^ (n + 1) := by
    rw [← rpow_add_one hσ.ne', field, mul_rpow (by positivity) hq.le, ← rpow_mul hb.le, one_div_mul_cancel n1, rpow_one]
  have e' : A * σ ^ n * r = C * q ^ (n + 1) / (I * σ) := by
    have : σ ^ n = C / (A * I * r) * q ^ (n + 1) / σ := by rw [← e]; field_simp
    rw [this]
    field_simp
  rw [show h * (A * σ ^ n) * r = h * (A * σ ^ n * r) by ring, e']
  field_simp

/-- **Group where elastic and creep strain rates are of the same size.** The stress `σ` changes at the rate `p v σ/r`, and the
creep rate `R` is `ω` times the elastic strain rate. -/
theorem groupElastic {h R r p v σ E ω : ℝ} (hr : 0 < r) (hp : 0 < p) (hv : 0 < v) (hE : 0 < E)
    (hR : R = ω * (p * v * σ / r / E)) :
    R * r / (p * v) = ω * σ / E ∧ h * R * r / (p * v) = ω * h * σ / E := by
  subst hR
  constructor <;> field_simp

/-- **Rate of the stress.** At the distance `a - v t` ahead of the tip, `σ = s (a - v t)^(-p)` changes at the rate `p v σ/r`. -/
theorem stressRate {a v p s t : ℝ} (ahead : 0 < a - v * t) :
    HasDerivAt (fun u => s * (a - v * u) ^ (-p)) (p * v * (s * (a - v * t) ^ (-p)) / (a - v * t)) t := by
  have line : HasDerivAt (fun u => a - v * u) (-v) t := by simpa using ((hasDerivAt_id t).const_mul v).const_sub a
  refine ((line.rpow_const (Or.inl ahead.ne')).const_mul s).congr_deriv ?_
  rw [rpow_sub_one ahead.ne']
  field_simp

/-- **Below the adapted rate.** A law with a second variable `z` that follows the excess: `L' = d - P z`. When the excess reaches
zero and `z` exceeds `d/P` there, the excess becomes negative immediately afterwards, and the
condition of Theorem A on creep below the adapted rate fails. -/
theorem delay {L z : ℝ → ℝ} {d P x : ℝ} (zero : L x = 0) (hL : HasDerivAt L (d - P * z x) x) (more : d < P * z x) :
    ∀ᶠ u in nhdsWithin x (Ioi x), L u < 0 := by
  have neg : d - P * z x < 0 := by linarith
  have s := hL.tendsto_slope.eventually (gt_mem_nhds neg)
  have sub : Ioi x ⊆ {x}ᶜ := fun u hu => ne_of_gt hu
  filter_upwards [s.filter_mono (nhdsWithin_mono x sub), self_mem_nhdsWithin] with u hu hx
  have hx : 0 < u - x := sub_pos.2 hx
  rw [slope_def_field, div_lt_iff₀ hx, zero_mul, zero] at hu
  linarith

/-- **Unloading.** If the stress decreases, the contribution of the stress to the change of the excess is not positive, and neither is
that to the change of the distance from the upper limit of Theorem A. The signs that the proof of Theorem A needs are missing for
both limits. -/
theorem unloading {n N S' x' : ℝ} (hx : x' ≤ 0) (hn : S' ≤ n) (hN : n ≤ N) : (n - S') * x' ≤ 0 ∧ (N - n) * x' ≤ 0 :=
  ⟨mul_nonpos_of_nonneg_of_nonpos (by linarith) hx, mul_nonpos_of_nonneg_of_nonpos (by linarith) hx⟩

/-- **Unloading, a case with numbers.** At constant state with the exponent 10 a rate starts at the adapted rate, whose exponent is 5.
After a decrease of `ln σ` by 1 it is below the adapted rate, and with `N = 11` above the upper limit of Theorem A. -/
theorem unloadingCase : (10 : ℝ) * (-1) < 5 * (-1) ∧ (11 : ℝ) * (-1) < 10 * (-1) := by norm_num

/-- **Example with invented values.** `Π = 0.2`, the exponents 10 and 5, and twice the stress give a mean exponent between 9.65
and 10. -/
theorem exampleMean : 9.65 ≤ 5 + 5 * ((1 - exp (-(0.2 * log 2))) / (0.2 * log 2)) ∧
    5 + 5 * ((1 - exp (-(0.2 * log 2))) / (0.2 * log 2)) ≤ 10 := by
  have l := log_two_lt_d9
  obtain ⟨a, b, -⟩ := meanLimits (m := 5) (d := 5) (P := 0.2) (X := log 2) (by norm_num) (by norm_num) (log_pos (by norm_num))
  exact ⟨by linarith, by linarith⟩

/-- **Exercise.** With `Π ≥ 14.5` the mean exponent is at most 5.5 when the stress is doubled and the exponents are 10 and 5. -/
theorem exerciseMean {P : ℝ} (hP : 14.5 ≤ P) : 5 + 5 * ((1 - exp (-(P * log 2))) / (P * log 2)) ≤ 5.5 := by
  have l := log_two_gt_d9
  have l0 : 0 < log 2 := log_pos (by norm_num)
  have hP0 : 0 < P := by linarith
  have c := (meanLimits (m := 5) (d := 5) (by norm_num) hP0 l0).2.2
  refine c.trans ?_
  have : 5 / (P * log 2) ≤ 0.5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The group of the example: `h = 100`, 300 MPa, 150,000 MPa and `ω = 1`. -/
theorem Example.elasticStrain_value : (1 : ℝ) * 100 * 300 / 150000 = 0.2 := by norm_num

/-- `solution` applied to numbers: the constant excess 1 satisfies `L' = 5 - 5 L`. -/
theorem Example.solution_applied : (1 : ℝ) = 1 * exp (-(5 * 2)) + 5 / 5 * (1 - exp (-(5 * 2))) :=
  solution (L := fun _ => 1) (d := 5) (P := 5) (X := 2) (by norm_num) (by norm_num) fun x _ =>
    (hasDerivAt_const x 1).congr_deriv (by norm_num)

/-- The logarithm of the stress rises at the rate 2. The exponent is 5 at constant state and 3 for the adapted rate. Creep at
constant stress removes the excess at 4 times its value. The excess is 0 at the start and approaches 1. -/
theorem Example.excess_applied : HasDerivAt (fun u : ℝ => 6 * u + (1 - exp (-(4 * u))) - 3 * (2 * u))
    ((5 - 3) * 2 + -(4 * (1 - exp (-(4 * 1))))) 1 :=
  excess (x := fun u => 2 * u) (y := fun u => 6 * u + (1 - exp (-(4 * u)))) (S := fun x => 3 * x)
    (((hasDerivAt_id' (1 : ℝ)).const_mul 2).congr_deriv (by norm_num))
    ((((hasDerivAt_id' (1 : ℝ)).const_mul 6).add (((hasDerivAt_id' (1 : ℝ)).const_mul 4).fun_neg.exp.const_sub 1)).congr_deriv
      (by ring))
    (((hasDerivAt_id' _).const_mul 3).congr_deriv (by norm_num))

/-- `delay` applied to numbers: `L = -x` with `d = 2`, `P = 8` and `z = 3/8` at `x = 0`. -/
theorem Example.delay_applied : ∀ᶠ u in nhdsWithin (0 : ℝ) (Ioi 0), -u < 0 :=
  delay (L := fun u => -u) (z := fun _ => 3 / 8) (d := 2) (P := 8) (by simp)
    ((hasDerivAt_neg' 0).congr_deriv (by norm_num)) (by norm_num)

end CrackTipExponentNotes
