module

public import Foundations.CreepLaw

/-!
# Stress dependence of the exponent

Limits and values of the exponent for a threshold stress, for thermal activation, for two parallel
power laws, and for a bounded and an unbounded distribution of the strengths.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponentNotes

/-- **Threshold, high stress.** The exponent `k σ/(σ - s)` tends to `k`. -/
theorem thresholdLimit (k s : ℝ) : Tendsto (fun σ => k * σ / (σ - s)) atTop (𝓝 k) := by
  have h : Tendsto (fun σ => k + k * s / (σ - s)) atTop (𝓝 (k + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop s] with σ hσ
  have : σ - s ≠ 0 := (sub_pos.2 hσ).ne'
  field_simp; ring

/-- For `y > 0` the value of `y coth y` lies between `y` and `y + 1`. -/
theorem cothBounds {y : ℝ} (hy : 0 < y) :
    y < y * cosh y / sinh y ∧ y * cosh y / sinh y < y + 1 := by
  have p : 0 < sinh y := sinh_pos_iff.2 hy
  constructor
  · rw [lt_div_iff₀ p]; exact mul_lt_mul_of_pos_left (sinh_lt_cosh y) hy
  · rw [div_lt_iff₀ p]
    have e : cosh y - sinh y = exp (-y) := cosh_sub_sinh y
    have h : y * exp (-y) < sinh y := by
      rw [sinh_eq]
      have h1 : 2 * y + 1 < exp (2 * y) := add_one_lt_exp (by positivity)
      have h2 : exp y = exp (2 * y) * exp (-y) := by rw [← exp_add]; congr 1; ring
      have h3 := exp_pos (-y)
      rw [h2]; nlinarith
    nlinarith

/-- **Thermal activation, low and high stress.** The exponent `k + y coth y` tends to `k + 1` for
`y → 0` and grows without bound. -/
theorem sinhLimits (k : ℝ) : Tendsto (fun y => k + y * cosh y / sinh y) (𝓝[>] 0) (𝓝 (k + 1)) ∧
    Tendsto (fun y => k + y * cosh y / sinh y) atTop atTop := by
  constructor
  · simpa only [one_mul, mul_div_assoc] using (Foundations.lowStress 1).const_add k
  · refine tendsto_atTop_add_const_left _ _ (tendsto_atTop_mono' _ ?_ tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with y hy using (cothBounds hy).1.le

/-- **Two parallel power laws**, `A₁ σ^a + A₂ σ^c` with `a < c`. `w` is the share of the second. The
exponent is `a + w (c - a)`, lies between `a` and `c`, increases with the slope
`w (1 - w) (c - a)² > 0`, and tends to `a` at low and to `c` at high stress. -/
theorem twoPowers {A₁ A₂ a c : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) (h : a < c) :
    let r := fun x => A₁ * exp x ^ a + A₂ * exp x ^ c
    let w := fun x => A₂ * exp x ^ c / r x
    let n := fun x => a + w x * (c - a)
    (∀ x, HasDerivAt (fun x => log (r x)) (n x) x ∧ a < n x ∧ n x < c ∧
      HasDerivAt n (w x * (1 - w x) * (c - a) ^ 2) x ∧ 0 < w x * (1 - w x) * (c - a) ^ 2) ∧
      Tendsto n atBot (𝓝 a) ∧ Tendsto n atTop (𝓝 c) := by
  intro r w n
  have pa (x : ℝ) : 0 < A₁ * exp x ^ a := by positivity
  have pc (x : ℝ) : 0 < A₂ * exp x ^ c := by positivity
  have pr (x : ℝ) : 0 < r x := add_pos (pa x) (pc x)
  have hp (B p x : ℝ) : HasDerivAt (fun x => B * exp x ^ p) (p * (B * exp x ^ p)) x := by
    have e : (fun x => B * exp x ^ p) = fun x => B * exp (x * p) := by funext y; rw [← exp_mul]
    rw [e, ← exp_mul]
    exact ((((hasDerivAt_id' x).mul_const p).exp).const_mul B).congr_deriv (by ring)
  have dr (x : ℝ) : HasDerivAt r (a * (A₁ * exp x ^ a) + c * (A₂ * exp x ^ c)) x :=
    (hp A₁ a x).fun_add (hp A₂ c x)
  have w0 (x : ℝ) : 0 < w x := div_pos (pc x) (pr x)
  have w1 (x : ℝ) : w x < 1 := (div_lt_one (pr x)).2 (by simp only [r]; linarith [pa x])
  have hca : 0 < c - a := sub_pos.2 h
  have ew (x : ℝ) : w x = (1 + A₁ / A₂ * exp (-((c - a) * x)))⁻¹ := by
    simp only [w, r]
    have e : exp (-((c - a) * x)) = exp x ^ a / exp x ^ c := by
      rw [← exp_mul, ← exp_mul, ← exp_sub]
      congr 1
      ring
    have := pc x
    have := pa x
    have h3 : 0 < exp x ^ c := by positivity
    rw [e]
    field_simp
    ring
  refine ⟨fun x => ⟨?_, by nlinarith [w0 x, mul_pos (w0 x) hca],
    by nlinarith [w1 x, mul_pos (sub_pos.2 (w1 x)) hca], ?_,
    by have := w0 x; have := sub_pos.2 (w1 x); positivity⟩, ?_, ?_⟩
  · refine ((dr x).log (pr x).ne').congr_deriv ?_
    have := (pr x).ne'
    simp only [n, w]; field_simp; simp only [r]; ring
  · refine ((((hp A₂ c x).fun_div (dr x) (pr x).ne').mul_const (c - a)).const_add a).congr_deriv ?_
    have := (pr x).ne'
    simp only [w]; field_simp; simp only [r]; ring
  · have t : Tendsto (fun x => exp (-((c - a) * x))) atBot atTop :=
      tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot hca))
    have t' : Tendsto w atBot (𝓝 0) := by
      simp only [funext ew]
      exact (tendsto_atTop_add_const_left _ 1 (t.const_mul_atTop (div_pos h₁ h₂))).inv_tendsto_atTop
    simpa [n] using (t'.mul_const (c - a)).const_add a
  · have t : Tendsto (fun x => exp (-((c - a) * x))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hca))
    have t' : Tendsto w atTop (𝓝 1) := by
      simp only [funext ew]
      simpa using ((t.const_mul (A₁ / A₂)).const_add 1).inv₀ (by simp)
    simpa [n] using (t'.mul_const (c - a)).const_add a

/-- **Largest increase for two power laws.** `w (1 - w) d²` is at most `d²/4`, with equality only
for equal shares. -/
theorem largestIncrease {w d : ℝ} (hd : d ≠ 0) :
    w * (1 - w) * d ^ 2 ≤ d ^ 2 / 4 ∧ (w * (1 - w) * d ^ 2 = d ^ 2 / 4 ↔ w = 1 / 2) := by
  have p : 0 < d ^ 2 := by positivity
  have e : d ^ 2 / 4 - w * (1 - w) * d ^ 2 = (w - 1 / 2) ^ 2 * d ^ 2 := by ring
  refine ⟨by nlinarith [mul_nonneg (sq_nonneg (w - 1 / 2)) p.le], fun h => ?_, ?_⟩
  · have z : (w - 1 / 2) ^ 2 * d ^ 2 = 0 := by rw [← e, h, sub_self]
    have := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 z).resolve_right p.ne')
    linarith
  · rintro rfl; ring

/-- **Positive variance.** With positive shares and two different exponents the weighted variance of
the exponents is positive. -/
theorem variancePositive {I : Type*} [Fintype I] {w n : I → ℝ} (N : ℝ) (hw : ∀ i, 0 < w i) {i j : I}
    (h : n i ≠ n j) : 0 < ∑ i, w i * (n i - N) ^ 2 := by
  have z : n i ≠ N ∨ n j ≠ N := by by_contra! H; exact h (H.1.trans H.2.symm)
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)) ?_
  rcases z with z | z
  · exact ⟨i, Finset.mem_univ i, mul_pos (hw i) (sq_pos_of_ne_zero (sub_ne_zero.2 z))⟩
  · exact ⟨j, Finset.mem_univ j, mul_pos (hw j) (sq_pos_of_ne_zero (sub_ne_zero.2 z))⟩

/-- **Mean of the exponent over the logarithm of the stress.** `f` is the logarithm of the rate, `n`
its slope, continuous between the two stresses. The mean of `n` is the slope between the two end
points. -/
theorem meanExponent {f n : ℝ → ℝ} {x₁ x₂ : ℝ} (h : x₁ ≤ x₂)
    (hf : ∀ x ∈ Icc x₁ x₂, HasDerivAt f (n x) x) (hn : ContinuousOn n (Icc x₁ x₂)) :
    (∫ x in x₁..x₂, n x) / (x₂ - x₁) = (f x₂ - f x₁) / (x₂ - x₁) := by
  rw [← uIcc_of_le h] at hf hn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hn.intervalIntegrable]

/-- **Exponent of a single region.** In the example with `φ(y) = e^(-y)` and `k = 3` a region of the
strength `s` has the exponent `3 + s/σ`. It is 10 only at `σ = s/7`. -/
theorem regionExponent (s x : ℝ) :
    HasDerivAt (fun x => log (exp x ^ (3 : ℝ) * exp (-(s / exp x)))) (3 + s / exp x) x ∧
    (3 + s / exp x = 10 ↔ exp x = s / 7) := by
  constructor
  · have e : (fun x => log (exp x ^ (3 : ℝ) * exp (-(s / exp x)))) =
        fun x => 3 * x - s * exp (-x) := by
      funext x
      rw [log_mul (by positivity) (by positivity), log_exp, log_rpow (exp_pos x), log_exp, exp_neg]
      ring
    rw [e]
    refine (((hasDerivAt_id' x).const_mul 3).fun_sub
      (((hasDerivAt_neg x).exp).const_mul s)).congr_deriv ?_
    rw [exp_neg]; ring
  · have p := exp_pos x
    rw [← eq_sub_iff_add_eq', div_eq_iff p.ne', eq_div_iff (by norm_num)]
    constructor <;> intro h <;> linarith

/-- **Unbounded distribution, failure of the condition.** If the rate function `φ` is `q > 0` for
all ratios above `y₀`, the integral does not exist for `β > 0`. -/
theorem notIntegrable {φ : ℝ → ℝ} {β q y₀ : ℝ} (hβ : 0 < β) (hq : 0 < q) (h : ∀ y > y₀, φ y = q) :
    ¬IntegrableOn (fun y => y ^ (β - 1) * φ y) (Ioi 0) := by
  intro H
  have p : 0 < max y₀ 1 := lt_max_of_lt_right one_pos
  have a := (H.mono_set (Ioi_subset_Ioi p.le)).mul_const q⁻¹
  have b : IntegrableOn (fun y : ℝ => y ^ (β - 1)) (Ioi (max y₀ 1)) := by
    refine IntegrableOn.congr_fun a (fun y hy => ?_) measurableSet_Ioi
    have : y₀ < y := (le_max_left _ _).trans_lt hy
    simp only [h y this]
    field_simp
  have := (integrableOn_Ioi_rpow_iff p).1 b
  linarith

/-- **Volume fraction and rate of a bounded distribution.** The density of the strengths is
`β s^(β-1)/s_m^β` from 0 to `s_m`. Its integral up to `s_m` is 1, and up to the stress `σ` it is the
fraction `(σ/s_m)^β`. If regions with a strength below `σ` creep at the rate `σ^k` and the others at
`σ^k/S`, the sum of the rates is `σ^k (f + (1 - f)/S)`. -/
theorem boundedRate {β k S sm σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hs : 0 < sm) :
    let p := fun s : ℝ => β * s ^ (β - 1) / sm ^ β
    (∫ s in (0 : ℝ)..sm, p s) = 1 ∧ (∫ s in (0 : ℝ)..σ, p s) = (σ / sm) ^ β ∧
      (∫ s in (0 : ℝ)..σ, p s * σ ^ k) + (∫ s in σ..sm, p s * (σ ^ k / S))
        = σ ^ k * ((σ / sm) ^ β + (1 - (σ / sm) ^ β) / S) := by
  intro p
  have q : sm ^ β ≠ 0 := (rpow_pos_of_pos hs β).ne'
  have one (a b : ℝ) : (∫ s in a..b, p s) = (b ^ β - a ^ β) / sm ^ β := by
    have e : p = fun s => β / sm ^ β * s ^ (β - 1) := by funext s; simp only [p]; ring
    rw [e, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [one, zero_rpow hβ.ne', sub_zero, div_self q]
  · rw [one, zero_rpow hβ.ne', sub_zero, div_rpow hσ.le hs.le]
  · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, one, one,
      zero_rpow hβ.ne', sub_zero, div_rpow hσ.le hs.le]
    have : (sm ^ β - σ ^ β) / sm ^ β = 1 - σ ^ β / sm ^ β := by rw [sub_div, div_self q]
    rw [this]; ring

/-- **Bounded distribution as two power laws.** With the highest strength `s_m` the rate is the sum
of two power laws with the exponents `k` and `k + β`. -/
theorem boundedTwo {B k β S sm σ : ℝ} (hσ : 0 < σ) (hs : 0 < sm) :
    B * σ ^ k * ((σ / sm) ^ β + (1 - (σ / sm) ^ β) / S)
      = B / S * σ ^ k + B * (1 - 1 / S) * sm ^ (-β) * σ ^ (k + β) := by
  rw [div_rpow hσ.le hs.le, rpow_add hσ, rpow_neg hs.le]; ring

/-- **Two power laws as a bounded distribution.** For every sum of two power laws and every factor
`S > 1` there are a constant `B` and a highest strength `s_m` for which the bounded distribution has
the same rate. It describes a distribution for stresses below `s_m`. -/
theorem twoBounded {A₁ A₂ k β S : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) (hβ : 0 < β) (hS : 1 < S) :
    ∃ B > 0, ∃ sm > 0, ∀ σ > 0, A₁ * σ ^ k + A₂ * σ ^ (k + β) =
      B * σ ^ k * ((σ / sm) ^ β + (1 - (σ / sm) ^ β) / S) := by
  have hS0 : 0 < S := by linarith
  have q : 0 < A₁ * (S - 1) / A₂ := div_pos (mul_pos h₁ (by linarith)) h₂
  refine ⟨A₁ * S, by positivity, (A₁ * (S - 1) / A₂) ^ (1 / β), rpow_pos_of_pos q _, fun σ hσ => ?_⟩
  rw [boundedTwo hσ (rpow_pos_of_pos q _), ← rpow_mul q.le,
    show 1 / β * -β = -1 by field_simp, rpow_neg_one]
  have : S - 1 ≠ 0 := by linarith
  field_simp

/-- **Bounded distribution, increase of the exponent.** The exponent `k + β w` has the slope
`β² w (1 - w) > 0`. `x` and `μ` are the logarithms of the stress and of the highest strength. -/
theorem boundedIncrease {k β S μ x : ℝ} (hβ : 0 < β) (hS : 1 < S) :
    let p := fun x => exp (β * (x - μ))
    let w := fun x => p x * (1 - 1 / S) / (p x * (1 - 1 / S) + 1 / S)
    HasDerivAt (fun x => k + β * w x) (β ^ 2 * (w x * (1 - w x))) x ∧
    0 < β ^ 2 * (w x * (1 - w x)) := by
  intro p w
  have hS0 : 0 < S := by linarith
  have hi : 0 < 1 / S := by positivity
  have hj : 0 < 1 - 1 / S := by rw [sub_pos, div_lt_one hS0]; exact hS
  have hp : 0 < p x := exp_pos _
  have hd : 0 < p x * (1 - 1 / S) + 1 / S := by positivity
  have h1 : HasDerivAt p (p x * β) x := by
    simpa [p] using (((hasDerivAt_id x).sub_const μ).const_mul β).exp
  have hw : 0 < w x := by simp only [w]; positivity
  have hw1 : w x < 1 := by simp only [w]; rw [div_lt_one hd]; linarith
  have h2 := h1.mul_const (1 - 1 / S)
  refine ⟨(((h2.fun_div (h2.add_const (1 / S)) hd.ne').const_mul β).const_add k).congr_deriv ?_, ?_⟩
  · simp only [w]
    generalize p x = P at *
    generalize 1 - 1 / S = a at *
    generalize 1 / S = i at *
    field_simp
  · have := sub_pos.2 hw1; positivity

/-- **Range with at least half of the increase.** It begins at `s_m (S - 1)^(-1/β)`. This is below
`s_m` only for `S > 2`. Where the volume fraction is `1/(S - 1)`, the weight is one half. -/
theorem halfRange {β S sm : ℝ} (hβ : 0 < β) (hS : 1 < S) (hs : 0 < sm) :
    (sm * (S - 1) ^ (-1 / β) < sm ↔ 2 < S) ∧
      1 / (S - 1) * (1 - 1 / S) / (1 / (S - 1) * (1 - 1 / S) + 1 / S) = 1 / 2 := by
  have h1 : 0 < S - 1 := by linarith
  constructor
  · rw [mul_lt_iff_lt_one_right hs, neg_div, rpow_neg h1.le, inv_lt_one_iff₀]
    have hb : 0 < 1 / β := by positivity
    constructor
    · rintro (h | h)
      · exact absurd (rpow_pos_of_pos h1 _) (not_lt.2 h)
      · by_contra! H
        exact absurd h (not_lt.2 (rpow_le_one h1.le (by linarith) hb.le))
    · exact fun h => Or.inr (one_lt_rpow (by linarith) hb)
  · have e : 1 / (S - 1) * (1 - 1 / S) = 1 / S := by field_simp
    have : 0 < S := by linarith
    rw [e]; field_simp; norm_num

/-- **Threshold law and power law together**, `(u - 1)^3 + e u^10` with `u = σ/s > 1`: the
exponent. -/
theorem mixed {e s x : ℝ} (he : 0 ≤ e) (hs : 0 < s) (h : s < exp x) :
    HasDerivAt (fun x => log ((exp x / s - 1) ^ 3 + e * (exp x / s) ^ 10))
      ((3 * (exp x / s) * (exp x / s - 1) ^ 2 + 10 * e * (exp x / s) ^ 10) /
        ((exp x / s - 1) ^ 3 + e * (exp x / s) ^ 10)) x := by
  have u : 1 < exp x / s := (one_lt_div hs).2 h
  have p : 0 < (exp x / s - 1) ^ 3 + e * (exp x / s) ^ 10 := by have := sub_pos.2 u; positivity
  have d := (hasDerivAt_exp x).div_const s
  have d' := ((d.sub_const 1).fun_pow 3).fun_add ((d.fun_pow 10).const_mul e)
  refine (d'.log p.ne').congr_deriv ?_
  congr 1
  norm_num; ring

/-- `y coth y` has the value 7 for some `y` between 1 and 7. -/
theorem cothSeven : ∃ y : ℝ, 0 < y ∧ y * cosh y / sinh y = 7 := by
  have c : ContinuousOn (fun y : ℝ => y * cosh y / sinh y) (Icc 1 7) :=
    (continuous_id.mul continuous_cosh).continuousOn.div continuous_sinh.continuousOn
      fun y hy => (sinh_pos_iff.2 (one_pos.trans_le hy.1)).ne'
  have l := (cothBounds one_pos).2
  have r := (cothBounds (y := 7) (by norm_num)).1
  have l' : (1 : ℝ) + 1 ≤ 7 := by norm_num
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 7) c ⟨l.le.trans l', r.le⟩
  exact ⟨y, by linarith [hy.1], e⟩

/-- **The exponent 10 at one stress in every form**, with `k = 3`: a threshold, thermal activation,
the exponents 3 and 17 with equal rates, a bounded distribution with `β = 14` and `S = 3` at the
volume fraction 1/2, and an unbounded distribution with `β = 7`. -/
theorem everyForm {σ : ℝ} (hσ : 0 < σ) :
    (∃ s, 0 < s ∧ s < σ ∧ 3 * σ / (σ - s) = 10) ∧
    (∃ s, 0 < s ∧ 3 + σ / s * cosh (σ / s) / sinh (σ / s) = 10) ∧
    (∃ A > 0, 3 + A * σ ^ (17 : ℝ) / (σ ^ (3 : ℝ) + A * σ ^ (17 : ℝ)) * (17 - 3) = 10) ∧
    (∃ sm, σ < sm ∧ (σ / sm) ^ (14 : ℝ) = 1 / 2 ∧
      (3 : ℝ) + 14 * (1 / 2 * (1 - 1 / 3) / (1 / 2 * (1 - 1 / 3) + 1 / 3)) = 10) ∧
    (3 : ℝ) + 7 = 10 := by
  refine ⟨⟨0.7 * σ, by positivity, by linarith, ?_⟩, ?_, ⟨σ ^ (-14 : ℝ), by positivity, ?_⟩,
    ⟨2 ^ (1 / 14 : ℝ) * σ, ?_, ?_, by norm_num⟩, by norm_num⟩
  · rw [div_eq_iff (by linarith : σ - 0.7 * σ ≠ 0)]; ring
  · obtain ⟨y, p, e⟩ := cothSeven
    refine ⟨σ / y, by positivity, ?_⟩
    rw [div_div_cancel₀ hσ.ne', e]; norm_num
  · rw [← rpow_add hσ, show (-14 : ℝ) + 17 = 3 by norm_num]
    have : 0 < σ ^ (3 : ℝ) := by positivity
    field_simp; norm_num
  · exact lt_mul_of_one_lt_left hσ (one_lt_rpow (by norm_num) (by norm_num))
  · rw [mul_comm, ← div_div, div_self hσ.ne', one_div, inv_rpow (by positivity),
      ← rpow_mul (by norm_num)]
    norm_num

end StressExponentNotes
