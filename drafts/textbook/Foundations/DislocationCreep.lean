module

public import Foundations.CreepLaw

/-!
# Dislocation creep

The creep rate and its exponent from the relation of Orowan, the density from the elastic
interaction and a law of the velocity, and the exponent of a creep rate that follows from a change
of scale.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Creep by moving dislocations.** Creep rate `r`, density `ρ` and velocity `v` are functions
of the stress. With the relation of Orowan, the density from the elastic interaction and a
velocity proportional to the power `m` of the stress, the creep rate is proportional to the
power `m + 2`. -/
theorem dislocations {b G M m α : ℝ} {r ρ v : ℝ → ℝ} (hb : 0 < b) (hG : 0 < G) (hα : 0 < α)
    (density₀ : ∀ σ > 0, 0 ≤ ρ σ) (orowan : ∀ σ > 0, r σ = ρ σ * b * v σ)
    (density : ∀ σ > 0, σ = α * G * b * √(ρ σ)) (velocity : ∀ σ > 0, v σ = M * b * σ ^ m) :
    ∀ σ > 0, r σ = M / (α ^ 2 * G ^ 2) * σ ^ (m + 2) := by
  intro σ hσ
  have h1 : ρ σ = σ ^ 2 / (α ^ 2 * G ^ 2 * b ^ 2) := by
    rw [eq_div_iff (by positivity)]
    have h := congrArg (· ^ 2) (density σ hσ)
    simp only [mul_pow, sq_sqrt (density₀ σ hσ)] at h
    rw [h]; ring
  rw [orowan σ hσ, h1, velocity σ hσ, rpow_add hσ, rpow_two]
  field_simp

/-- The exponent of the creep rate of `dislocations` is `m + 2`. -/
theorem dislocationExponent {b G M m α : ℝ} {r ρ v : ℝ → ℝ} (hb : 0 < b) (hG : 0 < G)
    (hα : 0 < α) (hM : 0 < M) (density₀ : ∀ σ > 0, 0 ≤ ρ σ) (orowan : ∀ σ > 0, r σ = ρ σ * b * v σ)
    (density : ∀ σ > 0, σ = α * G * b * √(ρ σ)) (velocity : ∀ σ > 0, v σ = M * b * σ ^ m) :
    ∀ σ > 0, exponent r σ = m + 2 := by
  intro σ hσ
  rw [exponent_congr (dislocations hb hG hα density₀ orowan density velocity) σ]
  exact norton (by positivity) hσ

/-- **Natural creep law.** For a velocity proportional to the stress the creep rate is
`M / (α² G²) σ³`, and the stress exponent is 3. -/
theorem cubic {b G M α : ℝ} {r ρ v : ℝ → ℝ} (hb : 0 < b) (hG : 0 < G) (hα : 0 < α) (hM : 0 < M)
    (density₀ : ∀ σ > 0, 0 ≤ ρ σ) (orowan : ∀ σ > 0, r σ = ρ σ * b * v σ)
    (density : ∀ σ > 0, σ = α * G * b * √(ρ σ)) (velocity : ∀ σ > 0, v σ = M * b * σ) :
    ∀ σ > 0, r σ = M / (α ^ 2 * G ^ 2) * σ ^ 3 ∧ exponent r σ = 3 := by
  intro σ hσ
  have vel : ∀ σ > 0, v σ = M * b * σ ^ (1 : ℝ) := by simpa using velocity
  constructor
  · rw [dislocations hb hG hα density₀ orowan density vel σ hσ,
      show (1 : ℝ) + 2 = (3 : ℕ) by norm_num, rpow_natCast]
  · rw [dislocationExponent hb hG hα hM density₀ orowan density vel σ hσ]; norm_num

/-- For a velocity proportional to the square of the stress the stress exponent is 4. The relation
between stress and density has to hold at every positive stress. With `b > 0` it then gives
a positive density and a positive product of `α` and `G`, so that these are no conditions of their
own. -/
theorem quartic {b G M α : ℝ} {r ρ v : ℝ → ℝ} (hb : 0 < b) (hM : 0 < M)
    (orowan : ∀ σ > 0, r σ = ρ σ * b * v σ) (density : ∀ σ > 0, σ = α * G * b * √(ρ σ))
    (velocity : ∀ σ > 0, v σ = M * b * σ ^ 2) : ∀ σ > 0, exponent r σ = 4 := by
  intro σ hσ
  have pos : ∀ σ > 0, 0 < α * G * b * √(ρ σ) := fun σ hσ => by rwa [← density σ hσ]
  have factor : 0 < α * G :=
    pos_of_mul_pos_left (pos_of_mul_pos_left (pos σ hσ) (sqrt_nonneg _)) hb.le
  have density₀ : ∀ σ > 0, 0 ≤ ρ σ := fun σ hσ =>
    (sqrt_pos.1 (pos_of_mul_pos_right (pos σ hσ) (by positivity))).le
  have vel : ∀ σ > 0, v σ = M * b * σ ^ (2 : ℝ) := by simpa using velocity
  rw [dislocationExponent (G := 1) hb one_pos factor hM density₀ orowan (by simpa using density)
    vel σ hσ]
  norm_num

/-- **Exponent of a power law that follows from a change of scale.** If the creep rate at
every positive stress is `R 1 σ ^ (m + 2)`, and if it is not zero at the stress 1, its stress
exponent is `m + 2`. This needs no condition on `σ`, because the definition of the exponent uses
positive stresses only. -/
theorem scalingExponent {R : ℝ → ℝ} {m : ℝ} (law : ∀ σ > 0, R σ = R 1 * σ ^ (m + 2))
    (h : R 1 ≠ 0) : ∀ σ, exponent R σ = m + 2 := by
  intro σ
  have e : (fun x => log (R (exp x))) = fun x => log (R 1) + (m + 2) * x := by
    funext x
    rw [law _ (exp_pos x), log_mul h (by positivity), log_rpow (exp_pos x), log_exp]
  rw [exponent, e]
  simp

end Foundations
