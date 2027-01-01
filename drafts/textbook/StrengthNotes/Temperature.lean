module

public import StressExponent.ActivationEnergy

/-!
# Creep rates at several temperatures on one curve

A strength whose temperature dependence `θ` is constant, the one curve that follows from it, two
parallel power laws on one curve, and the `θ` of a modulus.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthNotes

/-- A strength with a constant `θ` between `T₁` and `T₂` has the logarithm `constant + θ/(Rg T)`
there. -/
theorem strengthIntegral {s : ℝ → ℝ} {Rg θ T₁ T₂ : ℝ} (hR : Rg ≠ 0) (h₁ : 0 < T₁)
    (hs : ∀ T ∈ Icc T₁ T₂, HasDerivAt s (-θ / (Rg * T ^ 2)) T) :
    ∀ T ∈ Icc T₁ T₂, s T = s T₁ - θ / (Rg * T₁) + θ / (Rg * T) := by
  have p : ∀ T ∈ Icc T₁ T₂, T ≠ 0 := fun T h => (h₁.trans_le h.1).ne'
  have d : ∀ T ∈ Icc T₁ T₂, HasDerivAt (fun T => s T - θ / (Rg * T)) 0 T := fun T h => by
    simpa using (hs T h).fun_sub (StressExponent.inverse (-θ) hR (p T h))
  intro T h
  have := constant_of_has_deriv_right_zero (fun T h => (d T h).continuousAt.continuousWithinAt)
    (fun T h => (d T (Ico_subset_Icc_self h)).hasDerivWithinAt) T h
  linarith

/-- **One curve for all temperatures.** The creep rate is `D(T) σ^k F(σ/s(T))`, `d`, `s` and `F` are
the logarithms. The rate factor has the constant activation energy `QD` and the strength the
constant `θ` between `T₁` and `T₂`. Then the logarithm of the creep rate is `-(QD - k θ)/(Rg T)`
plus one function `Φ` of the ratio of stress and strength. -/
theorem oneCurve {d s F : ℝ → ℝ} {k Rg QD θ T₁ T₂ : ℝ} (hR : Rg ≠ 0) (h₁ : 0 < T₁)
    (hd : ∀ T ∈ Icc T₁ T₂, HasDerivAt d (QD / (Rg * T ^ 2)) T)
    (hs : ∀ T ∈ Icc T₁ T₂, HasDerivAt s (-θ / (Rg * T ^ 2)) T) :
    ∃ Φ : ℝ → ℝ, ∀ T ∈ Icc T₁ T₂, ∀ x,
      d T + k * x + F (x - s T) = -(QD - k * θ) / (Rg * T) + Φ (x - s T) := by
  refine ⟨fun u => k * u + F u + (d T₁ + QD / (Rg * T₁)) + k * (s T₁ - θ / (Rg * T₁)),
    fun T h x => ?_⟩
  have a := strengthIntegral hR h₁ hs T h
  have b := strengthIntegral (s := d) (θ := -QD) hR h₁ (fun T h => by simpa using hd T h) T h
  have e : -(QD - k * θ) / (Rg * T) = -(QD / (Rg * T)) + k * (θ / (Rg * T)) := by ring
  rw [e]
  simp only [neg_div] at b
  linear_combination b + k * a

/-- **Two parallel power laws on one curve.** Two power laws with the exponents `m₁ ≠ m₂` and the
activation energies `Q₁` and `Q₂` act in parallel. Their sum has the same form, with
`θ = (Q₂ - Q₁)/(m₂ - m₁)`. The strength is the stress at which both rates are equal. -/
theorem twoPowerLaws {A₁ A₂ Q₁ Q₂ m₁ m₂ Rg : ℝ} (hm : m₁ ≠ m₂) :
    ∃ (c : ℝ) (Φ : ℝ → ℝ), ∀ T,
      (∀ x, log (exp (A₁ - Q₁ / (Rg * T) + m₁ * x) + exp (A₂ - Q₂ / (Rg * T) + m₂ * x)) =
        -(Q₁ - m₁ * ((Q₂ - Q₁) / (m₂ - m₁))) / (Rg * T) +
          Φ (x - (c + (Q₂ - Q₁) / (m₂ - m₁) / (Rg * T)))) ∧
      A₁ - Q₁ / (Rg * T) + m₁ * (c + (Q₂ - Q₁) / (m₂ - m₁) / (Rg * T)) =
        A₂ - Q₂ / (Rg * T) + m₂ * (c + (Q₂ - Q₁) / (m₂ - m₁) / (Rg * T)) := by
  have p : m₂ - m₁ ≠ 0 := sub_ne_zero.2 hm.symm
  refine ⟨(A₁ - A₂) / (m₂ - m₁),
    fun u => A₁ + m₁ * ((A₁ - A₂) / (m₂ - m₁)) + log (exp (m₁ * u) + exp (m₂ * u)), fun T => ?_⟩
  set θ := (Q₂ - Q₁) / (m₂ - m₁) with hθ
  set c := (A₁ - A₂) / (m₂ - m₁) with hc
  have e₁ : θ * (m₂ - m₁) = Q₂ - Q₁ := div_mul_cancel₀ _ p
  have e₂ : c * (m₂ - m₁) = A₁ - A₂ := div_mul_cancel₀ _ p
  have same : A₁ - Q₁ / (Rg * T) + m₁ * (c + θ / (Rg * T)) =
      A₂ - Q₂ / (Rg * T) + m₂ * (c + θ / (Rg * T)) := by
    linear_combination -e₂ - e₁ / (Rg * T)
  refine ⟨fun x => ?_, same⟩
  have a : A₁ - Q₁ / (Rg * T) + m₁ * x =
      (A₁ - Q₁ / (Rg * T) + m₁ * (c + θ / (Rg * T))) + m₁ * (x - (c + θ / (Rg * T))) := by ring
  have b : A₂ - Q₂ / (Rg * T) + m₂ * x =
      (A₁ - Q₁ / (Rg * T) + m₁ * (c + θ / (Rg * T))) + m₂ * (x - (c + θ / (Rg * T))) := by
    rw [same]; ring
  rw [a, b, exp_add _ (m₁ * (x - _)), exp_add _ (m₂ * (x - _)), ← mul_add,
    log_mul (exp_pos _).ne' (by positivity), log_exp]
  ring

/-- **Temperature dependence of a modulus** that decreases linearly, `G = G₀ (1 - c (T - 300)/Tm)`.
Its `θ` is `Rg T² (c/Tm)/(1 - c (T - 300)/Tm)`. -/
theorem modulus {G₀ c Tm Rg T : ℝ} (hG : 0 < G₀) (hR : Rg ≠ 0) (hT : T ≠ 0)
    (hb : 0 < 1 - c * (T - 300) / Tm) :
    HasDerivAt (fun T => log (G₀ * (1 - c * (T - 300) / Tm)))
      (-(Rg * T ^ 2 * (c / Tm) / (1 - c * (T - 300) / Tm)) / (Rg * T ^ 2)) T := by
  have h := (((hasDerivAt_id' T).sub_const 300).const_mul c).div_const Tm
  refine (((h.const_sub 1).const_mul G₀).log (mul_pos hG hb).ne').congr_deriv ?_
  have : 1 - c * (T - 300) / Tm ≠ 0 := hb.ne'
  generalize 1 - c * (T - 300) / Tm = w at *
  field_simp

end StrengthNotes
