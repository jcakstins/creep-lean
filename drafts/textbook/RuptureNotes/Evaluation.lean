module

public import Mathlib

/-!
# Evaluation of rupture tests

The coefficient of a regression by least squares and what it contains, the probability that all
results have one sign, and the conversion of a life to another temperature.
-/

open Set Real MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace RuptureNotes

/-- **Coefficient of a regression.** The values `y` lie on a plane with the slopes `a` in `x` and
`b` in `z`, apart from a curvature `g` and the scatter `e`. A sum with the weights `w` that gives 0
for a constant, 0 for `x` and 1 for `z` is then `b`, plus the same sum of the curvature and of the
scatter. By `leastSquares` the coefficient of `z` in ordinary least squares is such a sum. -/
theorem coefficient {ι : Type*} [Fintype ι] {w x z y g e : ι → ℝ} {c a b : ℝ}
    (constant : ∑ i, w i = 0) (first : ∑ i, w i * x i = 0) (second : ∑ i, w i * z i = 1)
    (plane : ∀ i, y i = c + a * x i + b * z i + g i + e i) :
    ∑ i, w i * y i = b + ∑ i, w i * g i + ∑ i, w i * e i := by
  have h (i : ι) : w i * y i =
      c * w i + a * (w i * x i) + b * (w i * z i) + w i * g i + w i * e i := by
    rw [plane i]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, constant, first, second]
  ring

/-- **Weights of ordinary least squares.** The tests do not all lie on one line `z = p + s x`. Then
weights that depend on `x` and `z` only exist, with the three properties of `coefficient`, such that
the coefficient `b` of every least-squares plane is the sum `∑ w y`. -/
theorem leastSquares {ι : Type*} [Fintype ι] {x z : ι → ℝ}
    (spread : ∀ p s : ℝ, ∃ i, z i ≠ p + s * x i) :
    ∃ w : ι → ℝ, ∑ i, w i = 0 ∧ ∑ i, w i * x i = 0 ∧ ∑ i, w i * z i = 1 ∧
      ∀ (y : ι → ℝ) (c a b : ℝ),
        (∀ c' a' b' : ℝ, ∑ i, (y i - (c + a * x i + b * z i)) ^ 2 ≤
          ∑ i, (y i - (c' + a' * x i + b' * z i)) ^ 2) →
        ∑ i, w i * y i = b := by
  let e : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  obtain ⟨v, hv, q, hq, split⟩ := (Submodule.span ℝ {e 1, e x}).exists_add_mem_mem_orthogonal (e z)
  obtain ⟨p, s, rfl⟩ := Submodule.mem_span_pair.1 hv
  have part : ∀ i, z i = p + s * x i + q i := fun i => by
    have := congrArg (fun f : EuclideanSpace ℝ ι => f i) split
    simpa [e] using this
  have one : ∑ i, q i = 0 := by
    have := hq (e 1) (Submodule.subset_span (by simp))
    simpa [e, PiLp.inner_apply] using this
  have first : ∑ i, q i * x i = 0 := by
    have := hq (e x) (Submodule.subset_span (by simp))
    simpa [e, PiLp.inner_apply] using this
  have pos : 0 < ∑ i, q i ^ 2 := by
    obtain ⟨i, hi⟩ := spread p s
    have : q i ≠ 0 := fun h => hi (by rw [part i, h, add_zero])
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have second : ∑ i, q i * z i = ∑ i, q i ^ 2 := by
    have : ∀ i, q i * z i = p * q i + s * (q i * x i) + q i ^ 2 := fun i => by rw [part i]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, one, first]
    ring
  refine ⟨fun i => (∑ j, q j ^ 2)⁻¹ * q i, by rw [← Finset.mul_sum, one, mul_zero], ?_, ?_,
    fun y c a b least => ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum, first, mul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum, second, inv_mul_cancel₀ pos.ne']
  have normal : ∑ i, q i * (y i - (c + a * x i + b * z i)) = 0 := by
    set r := ∑ i, q i * (y i - (c + a * x i + b * z i)) with hr
    have h := least (c - r / (∑ i, q i ^ 2) * p) (a - r / (∑ i, q i ^ 2) * s)
      (b + r / (∑ i, q i ^ 2))
    have move (i : ι) : (y i - (c - r / (∑ i, q i ^ 2) * p + (a - r / (∑ i, q i ^ 2) * s) * x i +
        (b + r / (∑ i, q i ^ 2)) * z i)) ^ 2 =
        (y i - (c + a * x i + b * z i)) ^ 2 -
          2 * (r / (∑ i, q i ^ 2)) * (q i * (y i - (c + a * x i + b * z i))) +
          (r / (∑ i, q i ^ 2)) ^ 2 * q i ^ 2 := by
      rw [part i]; ring
    simp only [move, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hr] at h
    have : 2 * (r / (∑ i, q i ^ 2)) * r - (r / (∑ i, q i ^ 2)) ^ 2 * ∑ i, q i ^ 2 =
        r ^ 2 / ∑ i, q i ^ 2 := by
      field_simp; ring
    have le : r ^ 2 / ∑ i, q i ^ 2 ≤ 0 := by linarith
    have : r ^ 2 ≤ 0 := by rwa [div_le_iff₀ pos, zero_mul] at le
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg r))
  have expand (i : ι) : q i * (y i - (c + a * x i + b * z i)) =
      q i * y i - c * q i - a * (q i * x i) - b * (q i * z i) := by ring
  simp only [expand, Finset.sum_sub_distrib, ← Finset.mul_sum, one, first, second] at normal
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ pos.ne']
  linarith

/-- **Regression with Young's modulus in place of the shear modulus.** In all tests `i` the moduli
have the same ratio `E = 2 (1 + ν) G`. If the plane `c + a ln (σ/G) + b z` has the least sum of
squares, so has the plane `c + a ln (2 (1 + ν)) + a ln (σ/E) + b z`: both slopes are the same. By
the first part both planes have the same value, and so the same residual, for every test. Weights
`w` with the sum 0 give the same sum for `ln (σ/E)` as for `ln (σ/G)`, so that the weights of
`coefficient` are also the same. -/
theorem sameModulus {ι : Type*} [Fintype ι] {σ E G y z : ι → ℝ} {ν c a b : ℝ} (hσ : ∀ i, 0 < σ i)
    (hG : ∀ i, 0 < G i) (hν : 0 < 1 + ν) (ratio : ∀ i, E i = 2 * (1 + ν) * G i)
    (least : ∀ c' a' b' : ℝ, ∑ i, (y i - (c + a * log (σ i / G i) + b * z i)) ^ 2 ≤
      ∑ i, (y i - (c' + a' * log (σ i / G i) + b' * z i)) ^ 2) :
    (∀ i, c + a * log (2 * (1 + ν)) + a * log (σ i / E i) + b * z i =
      c + a * log (σ i / G i) + b * z i) ∧
    (∀ c' a' b' : ℝ,
      ∑ i, (y i - (c + a * log (2 * (1 + ν)) + a * log (σ i / E i) + b * z i)) ^ 2 ≤
        ∑ i, (y i - (c' + a' * log (σ i / E i) + b' * z i)) ^ 2) ∧
    ∀ w : ι → ℝ, ∑ i, w i = 0 →
      ∑ i, w i * log (σ i / E i) = ∑ i, w i * log (σ i / G i) := by
  have h (i : ι) : log (σ i / E i) = log (σ i / G i) - log (2 * (1 + ν)) := by
    rw [ratio i, mul_comm (2 * (1 + ν)), ← div_div,
      log_div (div_pos (hσ i) (hG i)).ne' (by positivity)]
  refine ⟨fun i => by rw [h i]; ring, fun c' a' b' => ?_, fun w hw => ?_⟩
  · convert least (c' - a' * log (2 * (1 + ν))) a' b' using 4 with i _ i _
    · rw [h i]; ring
    · rw [h i]; ring
  · simp only [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul, sub_zero]

/-- **Signs of several results.** `E i` is the event that the result of the heat `i` is positive. If
the results are independent and none is positive with a probability above one half, all `k` are
positive with a probability of at most `(1/2)^k`. Nothing is assumed on the size or the law of the
errors. -/
theorem allPositive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ} {E : Fin k → Set Ω}
    (independent : iIndepSet E P) (half : ∀ i, P (E i) ≤ 1 / 2) : P (⋂ i, E i) ≤ (1 / 2) ^ k := by
  have h := independent.meas_biInter Finset.univ
  simp only [Finset.mem_univ, iInter_true] at h
  rw [h]
  simpa using Finset.prod_le_pow_card Finset.univ (fun i => P (E i)) (1 / 2) fun i _ => half i

/-- **Conversion of a life.** At constant `σ/s` the life is `exp (Q/(Rg T))` times a constant `c`.
The quotient of the lives at `T₁` and `T₂` is `exp (Q/Rg (1/T₁ - 1/T₂))`. -/
theorem conversion {c Q Rg T₁ T₂ : ℝ} (hc : c ≠ 0) :
    c * exp (Q / (Rg * T₁)) / (c * exp (Q / (Rg * T₂))) = exp (Q / Rg * (1 / T₁ - 1 / T₂)) := by
  rw [mul_div_mul_left _ _ hc, ← exp_sub]
  congr 1
  rw [div_mul_eq_div_div, div_mul_eq_div_div]
  ring

end RuptureNotes
