module

public import RuptureTimeScale.ApparentValues

/-!
# Slopes in the Monkman-Grant diagram

The slopes of the curves of tests in the diagram of `ln tr` against `ln r`, along temperature and
along stress, and what one relation for all tests says about the factors (Theorems D3 to D6).
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace RuptureTimeScale

/-- The slope of the line through two points of a curve `(F w, G w)` tends to the ratio of the
derivatives. -/
theorem secant {F G : ℝ → ℝ} {F' G' a : ℝ} (hF : HasDerivAt F F' a) (hG : HasDerivAt G G' a)
    (h : F' ≠ 0) : Tendsto (fun w => (G w - G a) / (F w - F a)) (𝓝[≠] a) (𝓝 (G' / F')) := by
  refine ((hasDerivAt_iff_tendsto_slope.1 hG).div (hasDerivAt_iff_tendsto_slope.1 hF) h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have : w - a ≠ 0 := sub_ne_zero.2 hw
  rw [Pi.div_apply, slope_def_field, slope_def_field]
  field_simp

/-- **Theorem D3 (slope along temperature).** With two factors, tests at different temperatures with
the same `σ/s(T)` lie in the diagram of `ln tr` against `ln r` on a curve with the slope `-Q₂/Q₁`.
The slope is the limit of that of the line through the tests at `1/(R v)` and `1/(R w)`. -/
theorem slopeTemperature {D₁ D₂ s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v Q₁ Q₂ : ℝ}
    (creep : Scaled D₁ s Φ r σ v) (life : Scaled D₂ s Θ (fun σ v => 1 / tr σ v) σ v)
    (hs : ContinuousAt s v) (h₁ : HasDerivAt (fun w => log (D₁ w)) (-Q₁) v)
    (h₂ : HasDerivAt (fun w => log (D₂ w)) (-Q₂) v) (hQ : Q₁ ≠ 0) :
    Tendsto (fun w => (log (tr (σ / s v * s w) w) - log (tr σ v))
      / (log (r (σ / s v * s w) w) - log (r σ v))) (𝓝[≠] v) (𝓝 (-(Q₂ / Q₁))) := by
  have a := constantRatio creep hs h₁
  have b := (constantRatio life hs h₂).fun_neg
  simp only [one_div, log_inv, neg_neg] at b
  have c := secant a b (neg_ne_zero.2 hQ)
  simp only [div_mul_cancel₀ _ creep.strength.self_of_nhds.ne', div_neg] at c
  exact c

/-- **Theorem D4 (slope along stress).** Tests at one temperature lie in the same diagram on a curve
with the slope `-nt/n`, where `n` and `nt` are the exponents of the creep rate and of `1/tr` at this
temperature. No activation energy is used. -/
theorem slopeStress {r tr : ℝ → ℝ → ℝ} {σ v n nt : ℝ} (hσ : 0 < σ)
    (a : HasDerivAt (fun x => log (r (exp x) v)) n (log σ))
    (b : HasDerivAt (fun x => log (1 / tr (exp x) v)) nt (log σ)) (hn : n ≠ 0) :
    Tendsto (fun x => (log (tr (exp x) v) - log (tr σ v)) / (log (r (exp x) v) - log (r σ v)))
      (𝓝[≠] (log σ)) (𝓝 (-(nt / n))) := by
  have c := b.fun_neg
  simp only [one_div, log_inv, neg_neg] at c
  have d := secant a c hn
  simp only [exp_log hσ, neg_div] at d
  exact d

/-- Theorem D4, constant stress. Tests at one stress and different temperatures lie on a curve with
the slope `-Qt/Q`, where `Q` and `Qt` are the apparent activation energies at constant stress. -/
theorem slopeConstantStress {r tr : ℝ → ℝ → ℝ} {σ v n Q nt Qt : ℝ} (a : Apparent r σ v n Q)
    (b : Apparent (fun σ v => 1 / tr σ v) σ v nt Qt) (hQ : Q ≠ 0) :
    Tendsto (fun w => (log (tr σ w) - log (tr σ v)) / (log (r σ w) - log (r σ v))) (𝓝[≠] v)
      (𝓝 (-(Qt / Q))) := by
  have c := b.heat.fun_neg
  simp only [one_div, log_inv, neg_neg] at c
  have d := secant a.heat c (neg_ne_zero.2 hQ)
  rwa [div_neg] at d

/-- If `r^m tr` is constant along a curve of tests, the derivatives of `ln r` and of `ln (1/tr)`
have the ratio `m`. -/
theorem alongCurve {F G : ℝ → ℝ} {m C F' G' a : ℝ} (hF : HasDerivAt (fun w => log (F w)) F' a)
    (hG : HasDerivAt (fun w => log (1 / G w)) G' a) (posF : ∀ᶠ w in 𝓝 a, 0 < F w)
    (posG : ∀ᶠ w in 𝓝 a, 0 < 1 / G w) (h : ∀ᶠ w in 𝓝 a, F w ^ m * G w = C) : G' = m * F' := by
  have e : (fun w => m * log (F w) - log (1 / G w)) =ᶠ[𝓝 a] fun _ => log C := by
    filter_upwards [posF, posG, h] with w f g c
    have g' : 0 < G w := one_div_pos.1 g
    rw [← c, log_mul (rpow_pos_of_pos f m).ne' g'.ne', log_rpow f, one_div, log_inv]
    ring
  have z := ((hF.const_mul m).sub hG).unique ((hasDerivAt_const a (log C)).congr_of_eventuallyEq e)
  linarith

/-- **Theorem D5 (one relation with one exponent).** With two factors, let `r^m tr = C` hold for the
tests near one stress and temperature that have the same `σ/s(T)`, and for those that have the same
temperature. Let `n` and `nt` be the exponents at constant temperature. Then `Q₂ = m Q₁` and
`nt = m n`. If `Q₁` and `n` are not zero, `Q₂/Q₁ = nt/n = m`. Apparent activation energies at
constant stress are not used and need not exist. -/
theorem oneExponent {D₁ D₂ s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v Q₁ Q₂ n nt m C : ℝ}
    (creep : Scaled D₁ s Φ r σ v) (life : Scaled D₂ s Θ (fun σ v => 1 / tr σ v) σ v)
    (hs : ContinuousAt s v) (h₁ : HasDerivAt (fun w => log (D₁ w)) (-Q₁) v)
    (h₂ : HasDerivAt (fun w => log (D₂ w)) (-Q₂) v)
    (a : HasDerivAt (fun x => log (r (exp x) v)) n (log σ))
    (b : HasDerivAt (fun x => log (1 / tr (exp x) v)) nt (log σ))
    (temperature : ∀ᶠ w in 𝓝 v, r (σ / s v * s w) w ^ m * tr (σ / s v * s w) w = C)
    (stress : ∀ᶠ x in 𝓝 (log σ), r (exp x) v ^ m * tr (exp x) v = C) :
    Q₂ = m * Q₁ ∧ nt = m * n ∧ (Q₁ ≠ 0 → n ≠ 0 → Q₂ / Q₁ = m ∧ nt / n = m) := by
  have sv := creep.strength.self_of_nhds
  -- the rates are positive along both curves
  have posT {D Φ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} (h : Scaled D s Φ r σ v) :
      ∀ᶠ w in 𝓝 v, 0 < r (σ / s v * s w) w := by
    filter_upwards [alongRatio (p := fun a w => r a w = D w * Φ (a / s w)) sv hs h.law, h.factor,
      h.strength] with w l d p
    rw [l, mul_div_cancel_right₀ _ p.ne']
    exact mul_pos d h.shape.self_of_nhds
  have posS {D Φ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} (h : Scaled D s Φ r σ v) :
      ∀ᶠ x in 𝓝 (log σ), 0 < r (exp x) v := by
    have c : ContinuousAt (fun x : ℝ => (exp x, v)) (log σ) := by fun_prop
    have c' : ContinuousAt (fun x : ℝ => exp x / s v) (log σ) := by fun_prop
    filter_upwards [c.eventually (by simpa [exp_log h.stress] using h.law),
      c'.eventually (by simpa [exp_log h.stress] using h.shape)] with x l p
    rw [l]
    exact mul_pos h.factor.self_of_nhds p
  have e₁ : -Q₂ = m * -Q₁ := alongCurve (constantRatio creep hs h₁) (constantRatio life hs h₂)
    (posT creep) (posT life) temperature
  have e₂ : nt = m * n := alongCurve a b (posS creep) (posS life) stress
  have e₃ : Q₂ = m * Q₁ := by linarith
  exact ⟨e₃, e₂, fun q z =>
    ⟨by rw [e₃, mul_div_cancel_right₀ _ q], by rw [e₂, mul_div_cancel_right₀ _ z]⟩⟩

/-- **Theorem D6 (one relation and one factor).** If the creep rate and `1/tr` have the same factor
with the activation energy `Q_D ≠ 0`, the relation of Theorem D5 has the exponent `m = 1`, and the
exponents `n` and `nt` are equal. -/
theorem oneFactorExponent {D s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v QD n nt m C : ℝ}
    (creep : Scaled D s Φ r σ v) (life : Scaled D s Θ (fun σ v => 1 / tr σ v) σ v)
    (hs : ContinuousAt s v) (hD : HasDerivAt (fun w => log (D w)) (-QD) v) (hQ : QD ≠ 0)
    (a : HasDerivAt (fun x => log (r (exp x) v)) n (log σ))
    (b : HasDerivAt (fun x => log (1 / tr (exp x) v)) nt (log σ))
    (temperature : ∀ᶠ w in 𝓝 v, r (σ / s v * s w) w ^ m * tr (σ / s v * s w) w = C)
    (stress : ∀ᶠ x in 𝓝 (log σ), r (exp x) v ^ m * tr (exp x) v = C) : m = 1 ∧ nt = n := by
  obtain ⟨e₁, e₂, -⟩ := oneExponent creep life hs hD hD a b temperature stress
  have m1 : m = 1 := mul_right_cancel₀ hQ (by linarith)
  exact ⟨m1, by rw [e₂, m1, one_mul]⟩

end RuptureTimeScale
