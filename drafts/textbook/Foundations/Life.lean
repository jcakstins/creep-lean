module

public import Mathlib

/-!
# Time to rupture and wall of a pipe

The Monkman-Grant relation with a Norton law: the product of creep rate and life, and the effect of
an error of the stress. The hoop stress of a pipe under internal pressure, and the effect of a
thinner wall.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Product of creep rate and life.** -/
theorem strainProduct {C m r t : ℝ} (hr : 0 < r) (mg : t = C * r ^ (-m)) :
    r * t = C * r ^ (1 - m) := by
  rw [mg, sub_eq_add_neg, rpow_add hr, rpow_one]; ring

/-- For `m < 1` the product of creep rate and life increases with the creep rate. -/
theorem strainProductIncreases {C m r₁ r₂ : ℝ} (hC : 0 < C) (hm : m < 1) (h₁ : 0 < r₁)
    (h : r₁ < r₂) : C * r₁ ^ (1 - m) < C * r₂ ^ (1 - m) :=
  mul_lt_mul_of_pos_left (rpow_lt_rpow h₁.le h (by linarith)) hC

/-- **Exponent of the life.** -/
theorem life {A C m n σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    C * (A * σ ^ n) ^ (-m) = C * A ^ (-m) * σ ^ (-(n * m)) := by
  rw [mul_rpow hA.le (by positivity), ← rpow_mul hσ.le]; ring_nf

/-- **Error of the life.** If the true stress is `1 + δ` times the assumed stress, the life is
`(1 + δ) ^ (-n m)` times the life for the assumed stress. -/
theorem lifeRatio {A C m n σ δ : ℝ} (hA : 0 < A) (hC : 0 < C) (hσ : 0 < σ) (hδ : -1 < δ) :
    C * (A * (σ * (1 + δ)) ^ n) ^ (-m) / (C * (A * σ ^ n) ^ (-m)) = (1 + δ) ^ (-(n * m)) := by
  have h : 0 < 1 + δ := by linarith
  rw [life hA (by positivity), life hA hσ, mul_rpow hσ.le h.le]
  field_simp

/-- **Small error.** The derivative of `(1 + δ) ^ (-N)` at `δ = 0` is `-N`. -/
theorem lifeSlope (N : ℝ) : HasDerivAt (fun δ : ℝ => (1 + δ) ^ (-N)) (-N) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := -N) (Or.inl (by simp))
  simpa using h

/-- **Linear rule.** For `N ≥ 0` the life is not shorter than the linear rule `1 - N δ` states. -/
theorem lifeBound {N δ : ℝ} (hN : 0 ≤ N) (hδ : -1 < δ) : 1 - N * δ ≤ (1 + δ) ^ (-N) := by
  have h : 0 < 1 + δ := by linarith
  have h1 : log (1 + δ) ≤ δ := by linarith [log_le_sub_one_of_pos h]
  rw [rpow_def_of_pos h]
  have := add_one_le_exp (log (1 + δ) * -N)
  nlinarith [mul_le_mul_of_nonneg_left h1 hN]

/-- **Hoop stress.** The pressure `p` acts on the inner surface of the upper half of a pipe with
the inner diameter `d`. Its upward part, summed over the half circle, is balanced by the mean
hoop stress `σ` in two cut surfaces of the width `w`. -/
theorem hoopStress {d p w σ : ℝ} (hw : 0 < w)
    (balance : 2 * w * σ = ∫ θ in (0 : ℝ)..π, p * sin θ * (d / 2)) : σ = p * d / (2 * w) := by
  rw [show (fun θ => p * sin θ * (d / 2)) = fun θ => (p * d / 2) * sin θ by funext θ; ring,
    intervalIntegral.integral_const_mul, integral_sin] at balance
  simp only [cos_zero, cos_pi] at balance
  rw [eq_div_iff (by positivity)]; linarith

/-- **Thinner wall.** With the creep rate `A σ ^ n`, a wall of the thickness `w'` in the place
of `w` changes the creep rate by the factor `(w / w') ^ n`. -/
theorem thinnerWall {A d n p w w' : ℝ} (hA : 0 < A) (hd : 0 < d) (hp : 0 < p) (hw : 0 < w)
    (hw' : 0 < w') :
    A * (p * d / (2 * w')) ^ n / (A * (p * d / (2 * w)) ^ n) = (w / w') ^ n := by
  rw [mul_div_mul_left _ _ hA.ne', ← div_rpow (by positivity) (by positivity)]
  congr 1; field_simp

end Foundations
