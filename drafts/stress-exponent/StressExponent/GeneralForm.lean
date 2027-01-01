module

public import Mathlib

/-!
# General form of the creep rate

The form that the creep rate has if it scales with the stress, the lengths and the strengths
(Theorem 1), and the velocity law of the simulation, which scales in this way.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponent

/-- **Theorem 1.** General form of the creep rate. `a`: the applied stress and all strengths are
multiplied by `c` and all lengths by `1/c`, at constant modulus. `b`: the applied stress, the
modulus and all strengths are multiplied by `c`, at constant lengths. -/
theorem form {K L : Type*} {R : ℝ → ℝ → (L → ℝ) → (K → ℝ) → ℝ} {m : ℝ}
    (a : ∀ c > 0, ∀ σ > 0, ∀ μ > 0, ∀ l τ, R (c * σ) μ (fun i => l i / c) (fun j => c * τ j)
      = c ^ (m + 2) * R σ μ l τ)
    (b : ∀ c > 0, ∀ σ > 0, ∀ μ > 0, ∀ l τ, R (c * σ) (c * μ) l (fun j => c * τ j)
      = c ^ m * R σ μ l τ)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (l : L → ℝ) (τ : K → ℝ) :
    R σ μ l τ = σ ^ (m + 2) / μ ^ 2 * R 1 1 (fun i => σ * l i / μ) (fun j => τ j / σ) := by
  have h1 := b μ hμ (σ / μ) (div_pos hσ hμ) 1 one_pos l (fun j => τ j / μ)
  have h2 := a (σ / μ) (div_pos hσ hμ) 1 one_pos 1 one_pos (fun i => σ * l i / μ)
    (fun j => τ j / σ)
  have e1 : (fun j => μ * (τ j / μ)) = τ := by funext j; field_simp
  have e2 : (fun i => σ * l i / μ / (σ / μ)) = l := by funext i; field_simp
  have e3 : (fun j => σ / μ * (τ j / σ)) = fun j => τ j / μ := by funext j; field_simp
  rw [e1, mul_one, mul_div_cancel₀ _ hμ.ne'] at h1
  rw [e2, e3, mul_one] at h2
  have e4 : μ ^ m * (σ / μ) ^ (m + 2) = σ ^ (m + 2) / μ ^ 2 := by
    have : (0 : ℝ) < μ ^ m := rpow_pos_of_pos hμ m
    rw [div_rpow hσ.le hμ.le, rpow_add hμ, rpow_two]
    field_simp
  rw [h1, h2, ← mul_assoc, e4]

/-- Theorem 1 without a material strength or length: the exponent is `m + 2`. -/
theorem noScale {R : ℝ → ℝ → (Empty → ℝ) → (Empty → ℝ) → ℝ} {m : ℝ}
    (a : ∀ c > 0, ∀ σ > 0, ∀ μ > 0, ∀ l τ, R (c * σ) μ (fun i => l i / c) (fun j => c * τ j)
      = c ^ (m + 2) * R σ μ l τ)
    (b : ∀ c > 0, ∀ σ > 0, ∀ μ > 0, ∀ l τ, R (c * σ) (c * μ) l (fun j => c * τ j)
      = c ^ m * R σ μ l τ) :
    ∃ A, ∀ σ > 0, ∀ μ > 0, ∀ l τ, R σ μ l τ = A * σ ^ (m + 2) / μ ^ 2 := by
  refine ⟨R 1 1 Empty.elim Empty.elim, fun σ hσ μ hμ l τ => ?_⟩
  rw [form a b hσ hμ l τ, Subsingleton.elim (fun i => σ * l i / μ) Empty.elim,
    Subsingleton.elim (fun j => τ j / σ) Empty.elim]
  ring

/-- Velocity of a dislocation with the driving force `F`, the mobility `M` and the Burgers vector
`b`. The mobility is reduced by the factor `S` while the driving force does not exceed `b s`. -/
def speed (M b S s F : ℝ) : ℝ := if |F| ≤ b * s then M * F / S else M * F

/-- The velocity law satisfies condition 1 of the draft `creep-exponent` with `m = 1`, with `s` as a
strength. `S` is dimensionless. -/
theorem speed_scales (M b S s F : ℝ) {c : ℝ} (hc : 0 < c) :
    speed M b S (c * s) (c * F) = c * speed M b S s F := by
  have : |c * F| ≤ b * (c * s) ↔ |F| ≤ b * s := by
    rw [abs_mul, abs_of_pos hc, mul_left_comm]
    exact mul_le_mul_iff_right₀ hc
  unfold speed
  simp only [this]
  split_ifs <;> ring

end StressExponent
