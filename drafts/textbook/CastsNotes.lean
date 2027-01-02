module

public import Part9.Strength

/-!
# Relations for the chapter on the scatter between casts

The theorems of the chapter are in `part-9-probabilistic-creep`. This file proves the short
relations that its pages print beside them: the weights of creep rate and ductility, the weight of
life with the least scatter, and the relation between life and creep rate for casts that differ in
one strength. -/

@[expose] public section

namespace CastsNotes

/-- **Weights of creep rate and ductility.** With the weight `κ` the logarithm of the damage falls
by `κ` times the change `a` of the logarithm of the life ratio plus `1 - κ` times the change `b` of
that of the ductility ratio. The creep rate ratio is the ductility ratio over the life ratio, so
that its logarithm changes by `b - a`. -/
theorem weights_of_rate (κ a b : ℝ) : -κ * a - (1 - κ) * b = κ * (b - a) - b := by ring

/-- **Least scatter.** `v` and `w` are the variances of the logarithms of life and ductility and `c`
is their covariance. Let the variance `v + w - 2 c` of the difference of the two logarithms be
positive. Then the variance of the logarithm of a damage that grows as the power `κ` of time is the
value at `(w - c) / (v + w - 2 c)` plus a square. If the covariance is negative this weight lies
between 0 and 1. -/
theorem least_scatter {v w c : ℝ} (h : 0 < v + w - 2 * c) :
    (∀ κ : ℝ, κ ^ 2 * v + (1 - κ) ^ 2 * w + 2 * κ * (1 - κ) * c =
      (v * w - c ^ 2) / (v + w - 2 * c) +
        (v + w - 2 * c) * (κ - (w - c) / (v + w - 2 * c)) ^ 2) ∧
    (0 ≤ v → 0 ≤ w → c < 0 →
      0 < (w - c) / (v + w - 2 * c) ∧ (w - c) / (v + w - 2 * c) < 1) := by
  refine ⟨fun κ => by field_simp; ring, fun hv hw hc => ⟨div_pos (by linarith) h, ?_⟩⟩
  rw [div_lt_one h]
  linarith

/-- **Life against creep rate for one strength.** The reference material creeps at the rate `A σ ^
n` and has the life `B σ ^ (-m)`. A cast of the strength `S` has the creep rate and the life of the
reference material at the stress `σ / S`. At every stress its life is `B` times the power `-m / n`
of its creep rate over `A`, whatever its strength. -/
theorem life_of_rate {A B n m S σ : ℝ} (hA : 0 < A) (hn : n ≠ 0) (hS : 0 < S) (hσ : 0 < σ) :
    B * (σ / S) ^ (-m) = B * (A * (σ / S) ^ n / A) ^ (-m / n) := by
  rw [mul_div_cancel_left₀ _ hA.ne', ← Real.rpow_mul (div_pos hσ hS).le]
  congr 2
  field_simp

end CastsNotes
