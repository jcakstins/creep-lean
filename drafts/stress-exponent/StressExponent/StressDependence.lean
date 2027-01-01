module

public import Mathlib

/-!
# Dependence of the exponent on the stress at constant temperature

The mean exponent of a transition (Theorem 8), distributions of strengths (Theorems 9 and 12),
parallel mechanisms (Theorem 10), a threshold stress and thermal activation (Theorem 11).
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponent

/-- **Theorem 8.** Mean exponent of a transition. `f` is the logarithm of the rate as a function of
the logarithm of the stress. If the rate divided by `σ^k` is `p₁` at `σ₁` and `p₂` at `σ₂`, the
exponent attains `k + ln(p₂/p₁)/ln(σ₂/σ₁)` between them. -/
theorem passage {f : ℝ → ℝ} {k σ₁ σ₂ p₁ p₂ : ℝ} (h₁ : 0 < σ₁) (h : σ₁ < σ₂) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hf : ∀ x ∈ Icc (log σ₁) (log σ₂), DifferentiableAt ℝ f x)
    (e₁ : f (log σ₁) = log (p₁ * σ₁ ^ k)) (e₂ : f (log σ₂) = log (p₂ * σ₂ ^ k)) :
    ∃ x ∈ Ioo (log σ₁) (log σ₂), deriv f x = k + log (p₂ / p₁) / log (σ₂ / σ₁) := by
  have h₂ : 0 < σ₂ := h₁.trans h
  have hl : log σ₁ < log σ₂ := log_lt_log h₁ h
  obtain ⟨x, hx, e⟩ := exists_deriv_eq_slope f hl
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  refine ⟨x, hx, ?_⟩
  rw [e, e₁, e₂, log_mul hp₂.ne' (rpow_pos_of_pos h₂ k).ne', log_mul hp₁.ne'
    (rpow_pos_of_pos h₁ k).ne', log_rpow h₂, log_rpow h₁, log_div hp₂.ne' hp₁.ne',
    log_div h₂.ne' h₁.ne']
  have : log σ₂ - log σ₁ ≠ 0 := by linarith
  field_simp
  ring

/-- **Theorem 9.** Unbounded distribution of strengths. A region of strength `s` creeps at the rate
`σ^k φ(s/σ)`, and the density of regions is proportional to `s^(β-1)` for all `s > 0`. The sum of
the rates is proportional to `σ^(k + β)`. If the integral on the right diverges, both sides are 0 in
Lean and the statement is void. -/
theorem spread {k β : ℝ} (φ : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ s in Ioi (0 : ℝ), s ^ (β - 1) * (σ ^ k * φ (s / σ))
      = σ ^ (k + β) * ∫ u in Ioi (0 : ℝ), u ^ (β - 1) * φ u := by
  have h := integral_comp_mul_left_Ioi (fun s => s ^ (β - 1) * (σ ^ k * φ (s / σ))) 0 hσ
  rw [mul_zero, smul_eq_mul] at h
  have h' : ∫ s in Ioi (0 : ℝ), s ^ (β - 1) * (σ ^ k * φ (s / σ))
      = σ * ∫ u in Ioi (0 : ℝ), (σ * u) ^ (β - 1) * (σ ^ k * φ (σ * u / σ)) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  rw [h', ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu : (0 : ℝ) < u := hu
  rw [mul_rpow hσ.le hu.le, mul_div_cancel_left₀ _ hσ.ne', rpow_add hσ, rpow_sub_one hσ.ne']
  field_simp

/-- **Theorem 12.** Bounded distribution of strengths. `σ = exp x`, and `exp m` is the highest
strength. The fraction `p = (σ/exp m)^β` of the volume, for `x ≤ m`, creeps at the rate `σ^k` and
the remainder slower by the factor `S`. The exponent is `k + β w` with `0 < w < 1`, and at least
`k + β/2` above `exp m (S-1)^(-1/β)`. -/
theorem spreadPassage {k β S m x : ℝ} (hβ : 0 < β) (hS : 1 < S) :
    let p := fun x => exp (β * (x - m))
    let w := fun x => p x * (1 - 1 / S) / (p x * (1 - 1 / S) + 1 / S)
    (∀ y, p y + (1 - p y) / S = p y * (1 - 1 / S) + 1 / S) ∧
      HasDerivAt (fun x => k * x + log (p x + (1 - p x) / S)) (k + β * w x) x ∧
      k < k + β * w x ∧ k + β * w x < k + β ∧
      (m - log (S - 1) / β ≤ x → k + β / 2 ≤ k + β * w x) := by
  intro p w
  have hS0 : 0 < S := by linarith
  have hi : 0 < 1 / S := by positivity
  have hj : 0 < 1 - 1 / S := by rw [sub_pos, div_lt_one hS0]; exact hS
  have hp : 0 < p x := exp_pos _
  have e : ∀ y, p y + (1 - p y) / S = p y * (1 - 1 / S) + 1 / S := fun y => by ring
  have ha : 0 < p x * (1 - 1 / S) := mul_pos hp hj
  have hw : 0 < w x := by simp only [w]; positivity
  have hw1 : w x < 1 := by simp only [w]; rw [div_lt_one (by linarith)]; linarith
  refine ⟨e, ?_, by nlinarith, by nlinarith, fun h => ?_⟩
  · have h1 : HasDerivAt p (p x * β) x := by
      have := (((hasDerivAt_id x).sub_const m).const_mul β).exp
      simpa [p] using this
    have h2 := ((h1.mul_const (1 - 1 / S)).add_const (1 / S)).log (by linarith : _ ≠ (0 : ℝ))
    have h3 := ((hasDerivAt_id x).const_mul k).add h2
    rw [show (fun x => k * x + log (p x + (1 - p x) / S))
      = fun x => k * x + log (p x * (1 - 1 / S) + 1 / S) from funext fun y => by rw [e y]]
    convert h3 using 1
    · rfl
    · simp only [w]
      ring
  · have h1 : log (S - 1) * -1 ≤ β * (x - m) := by
      have := mul_le_mul_of_nonneg_left h hβ.le
      rw [mul_sub, mul_div_cancel₀ _ hβ.ne'] at this
      linarith
    have h2 : 1 / (S - 1) ≤ p x := by
      rw [one_div, ← exp_log (show 0 < S - 1 by linarith), ← exp_neg]
      exact exp_le_exp.2 (by linarith)
    have h3 : 1 / S ≤ p x * (1 - 1 / S) := by
      have := mul_le_mul_of_nonneg_right h2 hj.le
      have q : 1 / (S - 1) * (1 - 1 / S) = 1 / S := by
        have : S - 1 ≠ 0 := by linarith
        field_simp
      linarith
    have h4 : 1 / 2 ≤ w x := by
      simp only [w]
      rw [div_le_div_iff₀ two_pos (by linarith)]
      linarith
    nlinarith

/-- **Theorem 10.** Parallel mechanisms with the rates `exp (f i)`. The exponent is the mean of
their exponents, weighted by the rates. Its derivative is the weighted mean of their derivatives
plus the weighted variance of their exponents. -/
theorem parallel {I : Type*} [Fintype I] [Nonempty I] {f n c : I → ℝ → ℝ}
    (hf : ∀ i x, HasDerivAt (f i) (n i x) x) (hn : ∀ i x, HasDerivAt (n i) (c i x) x) (x : ℝ) :
    let w := fun i x => exp (f i x) / ∑ j, exp (f j x)
    let N := fun x => ∑ i, w i x * n i x
    HasDerivAt (fun x => log (∑ i, exp (f i x))) (N x) x ∧
      HasDerivAt N (∑ i, w i x * c i x + ∑ i, w i x * (n i x - N x) ^ 2) x := by
  intro w N
  have hZ : 0 < ∑ j, exp (f j x) := Finset.sum_pos (fun j _ => exp_pos _) Finset.univ_nonempty
  have hZ' : HasDerivAt (fun x => ∑ j, exp (f j x)) (∑ j, exp (f j x) * n j x) x := by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hf j x).exp
    exact this
  have eN : N = fun x => (∑ i, exp (f i x) * n i x) / ∑ j, exp (f j x) := by
    funext x
    simp only [N, w, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw : ∑ i, w i x = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hZ.ne'
  constructor
  · rw [eN]
    exact hZ'.log hZ.ne'
  · have h1 : HasDerivAt (fun x => ∑ i, exp (f i x) * n i x)
        (∑ i, (exp (f i x) * n i x * n i x + exp (f i x) * c i x)) x := by
      have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hf j x).exp).mul (hn j x)
      exact this
    have h2 := h1.div hZ' hZ.ne'
    have e1 : ∑ i, w i x * (n i x - N x) ^ 2 = ∑ i, w i x * n i x ^ 2 - N x ^ 2 := by
      have : ∀ i, w i x * (n i x - N x) ^ 2
          = w i x * n i x ^ 2 - 2 * N x * (w i x * n i x) + N x ^ 2 * w i x := fun i => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
      change _ - 2 * N x * N x + _ = _
      ring
    have e2 : ∑ i, w i x * n i x ^ 2 = (∑ i, exp (f i x) * n i x * n i x) / ∑ j, exp (f j x) := by
      simp only [w, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, w i x * c i x = (∑ i, exp (f i x) * c i x) / ∑ j, exp (f j x) := by
      simp only [w, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e : ∑ i, w i x * c i x + ∑ i, w i x * (n i x - N x) ^ 2
        = ((∑ i, (exp (f i x) * n i x * n i x + exp (f i x) * c i x)) * ∑ j, exp (f j x)
          - (∑ i, exp (f i x) * n i x) * ∑ j, exp (f j x) * n j x) / (∑ j, exp (f j x)) ^ 2 := by
      rw [e1, e2, e3, congrFun eN x, Finset.sum_add_distrib]
      field_simp
      ring
    rw [e, eN]
    exact h2

/-- **Theorem 11.** Threshold stress `s`: the exponent decreases with stress. `σ = exp x`. -/
theorem threshold {k s x : ℝ} (hk : 0 < k) (hs : 0 < s) (hx : s < exp x) :
    let n := fun x => k * exp x / (exp x - s)
    HasDerivAt (fun x => k * log (exp x - s)) (n x) x ∧
      HasDerivAt n (-(n x * (n x - k) / k)) x ∧ -(n x * (n x - k) / k) < 0 := by
  intro n
  have h0 : 0 < exp x - s := by linarith
  have h1 : HasDerivAt (fun x => exp x - s) (exp x) x := (hasDerivAt_exp x).sub_const s
  have e : n x - k = k * s / (exp x - s) := by
    simp only [n]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · convert (h1.log h0.ne').const_mul k using 1
    simp only [n]
    ring
  · have h2 := ((hasDerivAt_exp x).const_mul k).div h1 h0.ne'
    convert h2 using 1
    rw [e]
    simp only [n]
    field_simp
    ring
  · have : 0 < n x := by simp only [n]; positivity
    rw [e]
    have : 0 < n x * (k * s / (exp x - s)) / k := by positivity
    linarith

/-- **Theorem 11.** Thermal activation, `R ∝ σ^k sinh(σ/s)`: the exponent increases with stress. -/
theorem heat {k s x : ℝ} (hs : 0 < s) :
    let y := fun x => exp x / s
    let n := fun x => k + y x * cosh (y x) / sinh (y x)
    HasDerivAt (fun x => k * x + log (sinh (y x))) (n x) x ∧
      HasDerivAt n (y x * (cosh (y x) * sinh (y x) - y x) / sinh (y x) ^ 2) x ∧
      0 < y x * (cosh (y x) * sinh (y x) - y x) / sinh (y x) ^ 2 := by
  intro y n
  have hy : 0 < y x := div_pos (exp_pos x) hs
  have hp : 0 < sinh (y x) := sinh_pos_iff.2 hy
  have h1 : HasDerivAt y (y x) x := (hasDerivAt_exp x).div_const s
  refine ⟨?_, ?_, ?_⟩
  · have h2 := ((hasDerivAt_id x).const_mul k).add (h1.sinh.log hp.ne')
    rw [show n x = k * 1 + cosh (y x) * y x / sinh (y x) by simp only [n]; ring]
    exact h2
  · have h2 := ((h1.mul h1.cosh).div h1.sinh hp.ne').const_add k
    convert h2 using 1
    have := cosh_sq (y x)
    congr 1
    change _ = (y x * cosh (y x) + y x * (sinh (y x) * y x)) * sinh (y x)
      - y x * cosh (y x) * (cosh (y x) * y x)
    linear_combination (y x) ^ 2 * this
  · have h3 : y x < sinh (y x) := self_lt_sinh_iff.2 hy
    have h4 : 1 ≤ cosh (y x) := one_le_cosh _
    have : 0 < cosh (y x) * sinh (y x) - y x := by nlinarith
    positivity

end StressExponent
