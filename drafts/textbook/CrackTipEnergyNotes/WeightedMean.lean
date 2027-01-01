module

public import CrackTipEnergy.CutOff

/-!
# The weighted mean of the flux over the circles

Statement (a) of T3 is about the mean `ringMean` of the flux with a weight `κ`. This file shows what
such a mean says about a function and what it does not say.

* `cubic` is the weight of the graphs. Its total is 1 (`cubic_total`).
* A mean that tends to zero does not give a limit: `sin(1/ρ)` has none, and its mean tends to zero
  with every admissible weight (`ringMean_swing`).
* If a function is periodic in the logarithm of the distance, so is its mean. The mean then tends to
  zero only if it is zero at every radius (`ringMean_periodic`).
* A mean that tends to zero excludes an infinite limit (`no_infinite_limit`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

variable {κ κ₁ κ₂ : ℝ → ℝ} {H : ℝ}

/-- The weighted mean of a function `Φ` over the circles between `r/2` and `r`, as in T3. The weight
`κ` is a function of the square of the radius. -/
noncomputable def ringMean (κ Φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * Φ ρ

/-- The weight of the graphs, `c·((s - 1/4)(1 - s))³` between `1/4` and `1` and zero elsewhere, with
`c = 140·(4/3)^7`. -/
noncomputable def cubic (s : ℝ) : ℝ := 140 * (4 / 3) ^ 7 * max ((s - 1 / 4) * (1 - s)) 0 ^ 3

/-- A power from the second on makes the positive part of a number differentiable. -/
theorem max_pow_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ (k + 2)) ((k + 2) * max x 0 ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have : (fun t : ℝ => max t 0 ^ (k + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [max_eq_right (le_of_lt ht)]
      simp
    rw [max_eq_right h.le]
    simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero]
    rw [zero_pow (by omega)]
    simp only [sub_zero]
    have h1 : (fun t : ℝ => max t 0 ^ (k + 2)) =O[𝓝 0] fun t : ℝ => t ^ (k + 2) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self t) (abs_nonneg t)
    exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id (by omega))
  · have : (fun t : ℝ => max t 0 ^ (k + 2)) =ᶠ[𝓝 x] fun t => t ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [max_eq_left (le_of_lt ht)]
    rw [max_eq_left h.le]
    have := (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq this
    simpa using this

/-- It is an admissible weight of T3, nowhere negative. -/
theorem cubic_weight :
    IsWeight cubic
      (fun s => 140 * (4 / 3) ^ 7 * (3 * max ((s - 1 / 4) * (1 - s)) 0 ^ 2 * (5 / 4 - 2 * s)))
      (fun s => 140 * (4 / 3) ^ 7 *
        (3 * (2 * max ((s - 1 / 4) * (1 - s)) 0 * (5 / 4 - 2 * s)) * (5 / 4 - 2 * s)
          + 3 * max ((s - 1 / 4) * (1 - s)) 0 ^ 2 * (-2)))
      (140 * (4 / 3) ^ 7) ∧ ∀ s, 0 ≤ cubic s := by
  have hu : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s - 1 / 4) * (1 - s)) (5 / 4 - 2 * s) s :=
    fun s => by
      have := ((hasDerivAt_id' s).sub_const (1 / 4)).mul ((hasDerivAt_id' s).const_sub 1)
      convert this using 1
      ring
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 5 / 4 - 2 * s) (-2) s := fun s => by
    have := ((hasDerivAt_id' s).const_mul 2).const_sub (5 / 4)
    convert this using 1
    ring
  have hm : ∀ s : ℝ, max ((s - 1 / 4) * (1 - s)) 0 ≤ 9 / 64 := fun s =>
    max_le (by nlinarith [sq_nonneg (s - 5 / 8)]) (by norm_num)
  have hm0 : ∀ s : ℝ, 0 ≤ max ((s - 1 / 4) * (1 - s)) 0 := fun s => le_max_right _ _
  have hz : ∀ s : ℝ, s ∉ Ioo (1 / 4 : ℝ) 1 → max ((s - 1 / 4) * (1 - s)) 0 = 0 := fun s hs => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    refine max_eq_right ?_
    rcases hs with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have pos : ∀ s, 0 ≤ cubic s := fun s => by
    have := hm0 s
    unfold cubic
    positivity
  refine ⟨⟨fun s => ?_, fun s => ?_, fun s hs => ?_, fun s => ?_⟩, pos⟩
  · refine (((max_pow_deriv 1 _).comp s (hu s)).const_mul (140 * (4 / 3) ^ 7)).congr_deriv ?_
    push_cast
    ring
  · refine (((((max_pow_deriv 0 _).comp s (hu s)).const_mul 3).mul (hl s)).const_mul
      (140 * (4 / 3) ^ 7)).congr_deriv ?_
    push_cast
    simp only [Function.comp]
    ring
  · unfold cubic
    rw [hz s hs]
    norm_num
  · have h0 := hm0 s
    have h1 := hm s
    constructor
    · unfold cubic
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 (by linarith))
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 140 * (4 / 3) ^ 7)]
      refine mul_le_of_le_one_right (by positivity) ?_
      by_cases hs : s ∈ Ioo (1 / 4 : ℝ) 1
      · have h2 : |5 / 4 - 2 * s| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc 3 * max ((s - 1 / 4) * (1 - s)) 0 ^ 2 * |5 / 4 - 2 * s|
            ≤ 3 * (9 / 64) ^ 2 * (3 / 4) := by gcongr
          _ ≤ 1 := by norm_num
      · rw [hz s hs]
        norm_num

/-- The integral of a polynomial from its coefficients. -/
theorem integral_polynomial {k : ℕ} (c : Fin k → ℝ) (a b : ℝ) :
    ∫ s in a..b, ∑ i, c i * s ^ (i : ℕ) =
      ∑ i, c i * ((b ^ ((i : ℕ) + 1) - a ^ ((i : ℕ) + 1)) / ((i : ℕ) + 1)) := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (by fun_prop : Continuous fun s : ℝ => c i * s ^ (i : ℕ)).intervalIntegrable a b]
  simp

/-- Its total is 1 and its mean value of `s` is `5/8`. -/
theorem cubic_moments :
    ∫ s in (1 / 4 : ℝ)..1, cubic s = 1 ∧ ∫ s in (1 / 4 : ℝ)..1, s * cubic s = 5 / 8 := by
  have e : ∀ s ∈ uIcc (1 / 4 : ℝ) 1, cubic s =
      140 * (4 / 3) ^ 7 * ((s - 1 / 4) * (1 - s)) ^ 3 := fun s hs => by
    rw [uIcc_of_le (by norm_num)] at hs
    rw [cubic, max_eq_left (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2]))]
  constructor
  · have p : ∀ s ∈ uIcc (1 / 4 : ℝ) 1, cubic s = ∑ i : Fin 7, 140 * (4 / 3) ^ 7 *
        ![-(1 / 64), 15 / 64, -(87 / 64), 245 / 64, -(87 / 16), 15 / 4, -1] i * s ^ (i : ℕ) :=
      fun s hs => by
        rw [e s hs]
        simp [Fin.sum_univ_succ]
        ring
    rw [intervalIntegral.integral_congr p, integral_polynomial]
    simp [Fin.sum_univ_succ]
    norm_num
  · have p : ∀ s ∈ uIcc (1 / 4 : ℝ) 1, s * cubic s = ∑ i : Fin 8, 140 * (4 / 3) ^ 7 *
        ![0, -(1 / 64), 15 / 64, -(87 / 64), 245 / 64, -(87 / 16), 15 / 4, -1] i * s ^ (i : ℕ) :=
      fun s hs => by
        rw [e s hs]
        simp [Fin.sum_univ_succ]
        ring
    rw [intervalIntegral.integral_congr p, integral_polynomial]
    simp [Fin.sum_univ_succ]
    norm_num

theorem cubic_continuous : Continuous cubic := by
  unfold cubic
  fun_prop

theorem cubic_zero {s : ℝ} (hs : s ≤ 1 / 4) : cubic s = 0 :=
  (cubic_weight.1.zero s fun h => absurd h.1 (not_lt.2 hs)).1

/-- The mean at the radius `c·r` is the mean at `r` of the function stretched by `c`. -/
theorem ringMean_scale (κ Φ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    ringMean κ Φ (c * r) = ringMean κ (fun ρ => Φ (c * ρ)) r := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := r)
    (fun ρ => 2 * ρ / (c * r) ^ 2 * κ (ρ ^ 2 / (c * r) ^ 2) * Φ ρ) hc.ne'
  rw [mul_zero, smul_eq_mul] at h
  have h' : ringMean κ Φ (c * r) = c * (c⁻¹ * ringMean κ Φ (c * r)) := by field_simp
  rw [h', ringMean, ← h, ← intervalIntegral.integral_const_mul, ringMean]
  refine intervalIntegral.integral_congr fun ρ _ => ?_
  rw [show (c * ρ) ^ 2 / (c * r) ^ 2 = ρ ^ 2 / r ^ 2 by
    rw [mul_pow, mul_pow, mul_div_mul_left _ _ (by positivity)]]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · field_simp

/-- **A function that is periodic in the logarithm of the distance has a mean with the same
period.** So the mean tends to zero only if it is zero at every radius. -/
theorem ringMean_periodic (κ : ℝ → ℝ) {Φ : ℝ → ℝ} {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
    (hΦ : ∀ ρ, Φ (c * ρ) = Φ ρ) :
    (∀ r, ringMean κ Φ (c * r) = ringMean κ Φ r) ∧
    (Tendsto (ringMean κ Φ) (𝓝[>] 0) (𝓝 0) → ∀ r, 0 < r → ringMean κ Φ r = 0) := by
  have e : ∀ r, ringMean κ Φ (c * r) = ringMean κ Φ r := fun r => by
    rw [ringMean_scale κ Φ h0]
    simp only [hΦ]
  refine ⟨e, fun ht r hr => ?_⟩
  have ek : ∀ k : ℕ, ringMean κ Φ (c ^ k * r) = ringMean κ Φ r := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, e, ih]
  have l : Tendsto (fun k : ℕ => c ^ k * r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k =>
      mem_Ioi.2 (by positivity)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const r
  exact tendsto_nhds_unique ((tendsto_const_nhds).congr fun k => (ek k).symm) (ht.comp l)

/-- The derivative of `2ρ³/r²·κ(ρ²/r²)` with respect to `ρ`, where `κ₁` is the derivative of `κ`.
It is the factor that remains when the mean of `sin(1/ρ)` is integrated by parts. -/
noncomputable def partDeriv (κ κ₁ : ℝ → ℝ) (r ρ : ℝ) : ℝ :=
  6 * ρ ^ 2 / r ^ 2 * κ (ρ ^ 2 / r ^ 2) + 2 * ρ ^ 3 / r ^ 2 * (κ₁ (ρ ^ 2 / r ^ 2) * (2 * ρ / r ^ 2))

theorem partDeriv_deriv (hκ : IsWeight κ κ₁ κ₂ H) (r ρ : ℝ) :
    HasDerivAt (fun ρ => 2 * ρ ^ 3 / r ^ 2 * κ (ρ ^ 2 / r ^ 2)) (partDeriv κ κ₁ r ρ) ρ := by
  have a : HasDerivAt (fun ρ : ℝ => 2 * ρ ^ 3 / r ^ 2) (6 * ρ ^ 2 / r ^ 2) ρ :=
    (((hasDerivAt_pow 3 ρ).const_mul 2).div_const (r ^ 2)).congr_deriv (by push_cast; ring)
  have q : HasDerivAt (fun ρ : ℝ => ρ ^ 2 / r ^ 2) (2 * ρ / r ^ 2) ρ :=
    ((hasDerivAt_pow 2 ρ).div_const (r ^ 2)).congr_deriv (by push_cast; ring)
  have b : HasDerivAt (fun ρ : ℝ => κ (ρ ^ 2 / r ^ 2)) (κ₁ (ρ ^ 2 / r ^ 2) * (2 * ρ / r ^ 2)) ρ :=
    HasDerivAt.comp (h₂ := κ) (h := fun ρ : ℝ => ρ ^ 2 / r ^ 2) ρ (hκ.d₁ (ρ ^ 2 / r ^ 2)) q
  exact a.mul b

theorem partDeriv_le (hκ : IsWeight κ κ₁ κ₂ H) {r ρ : ℝ} (hr : 0 < r) (h0 : 0 < ρ) (h1 : ρ ≤ r) :
    |partDeriv κ κ₁ r ρ| ≤ 10 * H := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  have q1 : ρ ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ h0.le h1 2
  have q0 : 0 ≤ ρ ^ 2 / r ^ 2 := by positivity
  have k := hκ.bound (ρ ^ 2 / r ^ 2)
  have e : partDeriv κ κ₁ r ρ
      = 6 * (ρ ^ 2 / r ^ 2) * κ (ρ ^ 2 / r ^ 2) + 4 * (ρ ^ 2 / r ^ 2) ^ 2 * κ₁ (ρ ^ 2 / r ^ 2) := by
    unfold partDeriv
    generalize κ (ρ ^ 2 / r ^ 2) = a
    generalize κ₁ (ρ ^ 2 / r ^ 2) = b
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (6 * (ρ ^ 2 / r ^ 2)), abs_mul (4 * (ρ ^ 2 / r ^ 2) ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ 6 * (ρ ^ 2 / r ^ 2)),
    abs_of_nonneg (by positivity : 0 ≤ 4 * (ρ ^ 2 / r ^ 2) ^ 2)]
  have a1 : 6 * (ρ ^ 2 / r ^ 2) * |κ (ρ ^ 2 / r ^ 2)| ≤ 6 * 1 * H := by
    gcongr
    exact k.1
  have a2 : 4 * (ρ ^ 2 / r ^ 2) ^ 2 * |κ₁ (ρ ^ 2 / r ^ 2)| ≤ 4 * 1 * H := by
    gcongr
    · exact pow_le_one₀ q0 q1
    · exact k.2
  linarith

/-- The mean of `sin(1/ρ)`, integrated by parts. -/
theorem swing_parts (hκ : IsWeight κ κ₁ κ₂ H) {r : ℝ} (hr : 0 < r) :
    ringMean κ (fun ρ => sin (1 / ρ)) r = -∫ ρ in (r / 2)..r, partDeriv κ κ₁ r ρ * cos (1 / ρ) := by
  have hk := hκ.continuous
  have hc := hκ.continuous_deriv
  have hpos : ∀ ρ ∈ uIcc (r / 2) r, 0 < ρ := fun ρ hρ => by
    rw [uIcc_of_le (by linarith)] at hρ
    linarith [hρ.1]
  have hne : ∀ ρ ∈ uIcc (r / 2) r, ρ ≠ 0 := fun ρ hρ => (hpos ρ hρ).ne'
  have ck : Continuous fun ρ : ℝ => κ (ρ ^ 2 / r ^ 2) := by fun_prop
  have cs : ContinuousOn (fun ρ : ℝ => sin (1 / ρ)) (uIcc (r / 2) r) :=
    continuous_sin.comp_continuousOn (continuousOn_const.div continuousOn_id hne)
  have dv : ∀ ρ ∈ uIcc (r / 2) r, HasDerivAt (fun ρ => cos (1 / ρ)) (sin (1 / ρ) / ρ ^ 2) ρ :=
    fun ρ hρ => by
      have := (hasDerivAt_inv (hne ρ hρ)).cos
      simp only [one_div]
      exact this.congr_deriv (by ring)
  have cu' : Continuous (partDeriv κ κ₁ r) := by
    unfold partDeriv
    fun_prop
  have cv' : ContinuousOn (fun ρ => sin (1 / ρ) / ρ ^ 2) (uIcc (r / 2) r) :=
    cs.div (by fun_prop) fun x hx => pow_ne_zero 2 (hne x hx)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun ρ _ => partDeriv_deriv hκ r ρ) dv (cu'.intervalIntegrable _ _) cv'.intervalIntegrable
  rw [weight_zero hκ hr ⟨by positivity, le_rfl⟩, div_self (by positivity), (hκ.zero 1 (by simp)).1,
    mul_zero, mul_zero, zero_mul, zero_mul, sub_zero, zero_sub] at ibp
  have z : ∀ ρ ∈ Icc 0 (r / 2), 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * sin (1 / ρ) = 0 :=
    fun ρ hρ => by
      rw [weight_zero hκ hr hρ, mul_zero, zero_mul]
  have e0 : ∫ ρ in (0 : ℝ)..(r / 2), 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * sin (1 / ρ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun ρ hρ =>
      z ρ (by rwa [uIcc_of_le (by positivity)] at hρ)]
    simp
  have i0 : IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * sin (1 / ρ)) volume
      0 (r / 2) := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun ρ hρ => ?_
    rw [uIoc_of_le (by positivity)] at hρ
    exact (z ρ ⟨hρ.1.le, hρ.2⟩).symm
  have c1 : Continuous fun ρ : ℝ => 2 * ρ / r ^ 2 := by fun_prop
  have i1 : IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * sin (1 / ρ)) volume
      (r / 2) r := ((c1.mul ck).continuousOn.mul cs).intervalIntegrable
  rw [ringMean, ← intervalIntegral.integral_add_adjacent_intervals i0 i1, e0, zero_add, ← ibp]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  have := hpos ρ hρ
  generalize κ (ρ ^ 2 / r ^ 2) = a
  generalize sin (1 / ρ) = b
  field_simp

/-- **A mean that tends to zero does not give a limit of the function**: for `sin(1/ρ)` the mean is
at most `5·H·r`, for every admissible weight. -/
theorem ringMean_swing (hκ : IsWeight κ κ₁ κ₂ H) {r : ℝ} (hr : 0 < r) :
    |ringMean κ (fun ρ => sin (1 / ρ)) r| ≤ 5 * H * r := by
  have bd : ∀ ρ ∈ uIoc (r / 2) r, ‖partDeriv κ κ₁ r ρ * cos (1 / ρ)‖ ≤ 10 * H := fun ρ hρ => by
    rw [uIoc_of_le (by linarith)] at hρ
    have t := partDeriv_le hκ hr (by linarith [hρ.1]) hρ.2
    rw [norm_mul, norm_eq_abs, norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans t
  rw [swing_parts hκ hr, abs_neg, ← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const bd).trans_eq ?_
  rw [abs_of_pos (by linarith)]
  ring

/-- `sin(1/ρ)` is 1 and -1 at radii as small as wanted. -/
theorem swing_values {δ : ℝ} (hδ : 0 < δ) :
    (∃ ρ ∈ Ioo 0 δ, sin (1 / ρ) = 1) ∧ ∃ ρ ∈ Ioo 0 δ, sin (1 / ρ) = -1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have key : ∀ a : ℝ, 0 ≤ a → 0 < a + (k + 1 : ℕ) * (2 * π) ∧ 1 / (a + (k + 1 : ℕ) * (2 * π)) < δ :=
    fun a ha => by
      have h1 : (1 : ℝ) / δ < a + (k + 1 : ℕ) * (2 * π) := by
        push_cast
        have : (k : ℝ) ≤ k * (2 * π) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three])
        nlinarith [pi_pos]
      have h0 : 0 < a + (k + 1 : ℕ) * (2 * π) := (by positivity : (0 : ℝ) < 1 / δ).trans h1
      exact ⟨h0, (one_div_lt h0 hδ).2 h1⟩
  constructor
  · obtain ⟨a, b⟩ := key (π / 2) (by positivity)
    exact ⟨_, ⟨one_div_pos.2 a, b⟩, by rw [one_div_one_div, sin_add_nat_mul_two_pi, sin_pi_div_two]⟩
  · obtain ⟨a, b⟩ := key (3 * π / 2) (by positivity)
    refine ⟨_, ⟨one_div_pos.2 a, b⟩, ?_⟩
    rw [one_div_one_div, sin_add_nat_mul_two_pi, show 3 * π / 2 = π / 2 + π by ring, sin_add_pi,
      sin_pi_div_two]

/-- The same with a unit of length `ℓ`: the mean of `sin(ℓ/ρ)` is at most `5·H·r/ℓ`, and the
function is 1 and -1 at radii as small as wanted. -/
theorem ringMean_swing_length (hκ : IsWeight κ κ₁ κ₂ H) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ r, 0 < r → |ringMean κ (fun ρ => sin (ℓ / ρ)) r| ≤ 5 * H * (r / ℓ)) ∧
    ∀ δ, 0 < δ → (∃ ρ ∈ Ioo 0 δ, sin (ℓ / ρ) = 1) ∧ ∃ ρ ∈ Ioo 0 δ, sin (ℓ / ρ) = -1 := by
  have e : ∀ ρ : ℝ, 1 / (1 / ℓ * ρ) = ℓ / ρ := fun ρ => by
    rw [one_div, mul_inv, one_div, inv_inv, div_eq_mul_inv]
  constructor
  · intro r hr
    have h1 := ringMean_scale κ (fun ρ => sin (1 / ρ)) (one_div_pos.2 hℓ) r
    have h2 := ringMean_swing hκ (r := 1 / ℓ * r) (by positivity)
    rw [h1] at h2
    simp only [e] at h2
    rwa [one_div_mul_eq_div] at h2
  · intro δ hδ
    have key : ∀ c : ℝ, (∃ ρ ∈ Ioo 0 (δ / ℓ), sin (1 / ρ) = c) →
        ∃ ρ ∈ Ioo 0 δ, sin (ℓ / ρ) = c := by
      rintro c ⟨ρ, ⟨h1, h2⟩, h3⟩
      rw [lt_div_iff₀ hℓ] at h2
      refine ⟨ℓ * ρ, ⟨by positivity, by linarith⟩, ?_⟩
      rw [← h3, div_mul_cancel_left₀ hℓ.ne', one_div]
    obtain ⟨a, b⟩ := swing_values (δ := δ / ℓ) (by positivity)
    exact ⟨key 1 a, key (-1) b⟩

/-- **The mean of the worked example**: for the flux `π·ρ²` and the weight `cubic` it is
`5/8·π·r²`. -/
theorem cubic_mean {r : ℝ} (hr : 0 < r) :
    ringMean cubic (fun ρ => π * ρ ^ 2) r = 5 / 8 * (π * r ^ 2) := by
  have hc := cubic_continuous
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := r) (f := fun ρ => ρ ^ 2 / r ^ 2)
    (f' := fun ρ => 2 * ρ / r ^ 2) (g := fun s => π * r ^ 2 * (s * cubic s))
    (fun ρ _ => ((hasDerivAt_pow 2 ρ).div_const (r ^ 2)).congr_deriv (by push_cast; ring))
    (by fun_prop) (by fun_prop)
  have e : ringMean cubic (fun ρ => π * ρ ^ 2) r
      = ∫ ρ in (0 : ℝ)..r, ((fun s => π * r ^ 2 * (s * cubic s)) ∘ fun ρ => ρ ^ 2 / r ^ 2) ρ *
        (2 * ρ / r ^ 2) := by
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    simp only [Function.comp]
    generalize cubic (ρ ^ 2 / r ^ 2) = a
    field_simp
  have z : ∫ s in (0 : ℝ)..(1 / 4), s * cubic s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      simp only [cubic_zero hs.2, mul_zero]
  have i : ∀ a b : ℝ, IntervalIntegrable (fun s => s * cubic s) volume a b := fun a b =>
    (continuous_id.mul hc).intervalIntegrable a b
  rw [e, h, div_self (by positivity), zero_pow two_ne_zero, zero_div,
    intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add_adjacent_intervals
      (i 0 (1 / 4)) (i (1 / 4) 1), z, cubic_moments.2]
  ring

/-- The total of the weight `cubic` between 0 and 1 is 1. -/
theorem cubic_total : ∫ s in (0 : ℝ)..1, cubic s = 1 := by
  have hc := cubic_continuous
  have z : ∫ s in (0 : ℝ)..(1 / 4), cubic s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      exact cubic_zero hs.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 4))
    (hc.intervalIntegrable (1 / 4) 1), z, cubic_moments.1, zero_add]

/-- For a weight that is nowhere negative and has the total 1, a lower bound of the function on the
ring is a lower bound of its mean. -/
theorem ringMean_ge (hκ : IsWeight κ κ₁ κ₂ H) (h0 : ∀ s, 0 ≤ κ s) (h1 : ∫ s in (0 : ℝ)..1, κ s = 1)
    {Φ : ℝ → ℝ} {r a : ℝ} (hr : 0 < r)
    (hi : IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * Φ ρ) volume 0 r)
    (ha : ∀ ρ ∈ Ioo (r / 2) r, a ≤ Φ ρ) : a ≤ ringMean κ Φ r := by
  have cκ := hκ.continuous
  have cw : Continuous fun ρ : ℝ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) := by fun_prop
  have e : ∫ ρ in (0 : ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * a = a := by
    rw [intervalIntegral.integral_mul_const, weight_total hκ h1 hr, one_mul]
  rw [← e, ringMean]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hr.le
    ((cw.mul_const a).intervalIntegrable _ _) hi fun ρ hρ => ?_
  by_cases h2 : r / 2 < ρ
  · have hρ0 := hρ.1
    exact mul_le_mul_of_nonneg_left (ha ρ ⟨h2, hρ.2⟩) (mul_nonneg (by positivity) (h0 _))
  · rw [weight_zero hκ hr ⟨hρ.1.le, not_lt.1 h2⟩, mul_zero, zero_mul, zero_mul]

/-- **A mean that tends to zero excludes an infinite limit.** Suppose that for every admissible
weight the mean of `Φ` exists on small circles and tends to zero. This is statement (a) of T3 for
the energy flux. Then `Φ` tends neither to `+∞` nor to `-∞` at the tip. -/
theorem no_infinite_limit {Φ : ℝ → ℝ}
    (h : ∀ (κ κ₁ κ₂ : ℝ → ℝ) (H : ℝ), IsWeight κ κ₁ κ₂ H →
      (∀ᶠ r in 𝓝[>] 0, IntervalIntegrable
        (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * Φ ρ) volume 0 r) ∧
      Tendsto (ringMean κ Φ) (𝓝[>] 0) (𝓝 0)) :
    ¬ Tendsto Φ (𝓝[>] 0) atTop ∧ ¬ Tendsto Φ (𝓝[>] 0) atBot := by
  obtain ⟨m1, m2⟩ := h _ _ _ _ cubic_weight.1
  have low {Ψ : ℝ → ℝ} {r : ℝ} := ringMean_ge (Φ := Ψ) (r := r) (a := 1) cubic_weight.1
    cubic_weight.2 cubic_total
  constructor <;> intro hG
  · obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hG (Ici_mem_atTop (1 : ℝ)))
    obtain ⟨r, ⟨a1, a2⟩, a3⟩ :=
      (((m2.eventually (Iio_mem_nhds (zero_lt_one' ℝ))).and (Ioo_mem_nhdsGT hδ)).and m1).exists
    have b := low a2.1 a3 fun ρ hρ =>
      hs (⟨by linarith [hρ.1, a2.1], hρ.2.trans a2.2⟩ : ρ ∈ Ioo 0 δ)
    exact absurd a1 (not_lt.2 b)
  · obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hG (Iic_mem_atBot (-1 : ℝ)))
    obtain ⟨r, ⟨a1, a2⟩, a3⟩ := (((m2.eventually
      (Ioi_mem_nhds (neg_one_lt_zero (R := ℝ)))).and (Ioo_mem_nhdsGT hδ)).and m1).exists
    have e : ringMean cubic (fun ρ => -Φ ρ) r = -ringMean cubic Φ r := by
      simp only [ringMean, mul_neg, intervalIntegral.integral_neg]
    have i : IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * cubic (ρ ^ 2 / r ^ 2) * -Φ ρ) volume
        0 r := by
      simp only [mul_neg]
      exact a3.neg
    have b := low a2.1 i fun ρ hρ => by
      have : Φ ρ ≤ -1 := hs (⟨by linarith [hρ.1, a2.1], hρ.2.trans a2.2⟩ : ρ ∈ Ioo 0 δ)
      linarith
    rw [e] at b
    have : (-1 : ℝ) < ringMean cubic Φ r := a1
    linarith

end CrackTipNotes
