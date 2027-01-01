module

public import Mathlib

/-!
# Stress exponent at constant microstructure

What a mechanism says about the exponent: bypass of obstacles, a threshold stress, two
strengths with one law, the sum rule at low stress, and the line energy of dislocations.
-/

open Set Real Filter
open scoped Topology

@[expose] public noncomputable section

namespace OpenNotes

/-- **Bypass of obstacles of one strength.** The rate `σ^k exp(c σ)` has the exponent `n = k + c σ`,
which increases with stress: `dn/d ln σ = n - k`. -/
theorem bypass (k c x : ℝ) : HasDerivAt (fun x => k * x + c * exp x) (k + c * exp x) x ∧
    HasDerivAt (fun x => k + c * exp x) ((k + c * exp x) - k) x := by
  constructor
  · exact (((hasDerivAt_id' x).const_mul k).add ((hasDerivAt_exp x).const_mul c)).congr_deriv
      (by ring)
  · exact (((hasDerivAt_exp x).const_mul c).const_add k).congr_deriv (by ring)

/-- **Threshold stress, two reductions.** Before the change the stress is 1 and the threshold stress
`t`. The creep rate after a reduction by 20 %, relative to that before, is `u^k`, and after a
reduction by 30 % it is `(3u/2 - 1/2)^k`, where `u = (0.8 - t)/(1 - t)`. -/
theorem thresholdPair {t : ℝ} (ht : t ≠ 1) :
    (0.7 - t) / (1 - t) = 3 / 2 * ((0.8 - t) / (1 - t)) - 1 / 2 := by
  have : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  field_simp; ring

/-- **Two heats with one law and two strengths.** The creep rate at constant microstructure is
`D F(σ/s)` with an injective `F`. Two heats with the same rate at one temperature have the same
ratio `y = σ/s`. If their exponents are values `N y` of one function and their activation energies
are `QD + θ n`, the exponents are equal and the activation energies differ by `(θ₁ - θ₂) n`. -/
theorem equalRate {F N : ℝ → ℝ} {D y₁ y₂ QD θ₁ θ₂ n₁ n₂ Q₁ Q₂ : ℝ} (hD : D ≠ 0)
    (hF : Function.Injective F) (rates : D * F y₁ = D * F y₂) (h₁ : n₁ = N y₁) (h₂ : n₂ = N y₂)
    (e₁ : Q₁ = QD + θ₁ * n₁) (e₂ : Q₂ = QD + θ₂ * n₂) : n₁ = n₂ ∧ Q₁ - Q₂ = (θ₁ - θ₂) * n₁ := by
  have y : y₁ = y₂ := hF (mul_left_cancel₀ hD rates)
  have n : n₁ = n₂ := by rw [h₁, h₂, y]
  exact ⟨n, by rw [e₁, e₂, ← n]; ring⟩

/-- With the velocity exponent 1 and the stress exponent 1, the sum rule gives `-2` for the
exponents of the lengths less those of the strengths. -/
theorem lowStress {n m lengths strengths : ℝ} (rule : n + strengths - lengths = m + 2) (hm : m = 1)
    (hn : n = 1) : lengths - strengths = -2 := by
  linarith

/-- **Logarithm of the line energy.** If the creep rate contains the `j`-th power of `ln(G/σ)`, the
exponent changes by `-j/ln(G/σ)`. `g` is the logarithm of `G`, and `N` the exponent without this
factor. -/
theorem lineEnergy {N j g x : ℝ} (hx : x < g) :
    HasDerivAt (fun x => N * x + j * log (g - x)) (N - j / (g - x)) x := by
  have h : HasDerivAt (fun x => g - x) (-1) x := by simpa using (hasDerivAt_id' x).const_sub g
  refine (((hasDerivAt_id' x).const_mul N).add ((h.log (by linarith)).const_mul j)).congr_deriv ?_
  ring

end OpenNotes
