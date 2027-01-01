module

public import StressExponent.TwoStresses

/-!
# Rapid change of stress or temperature, and previous exposure

The exponent and the activation energy from a rapid change, the effect of a previous exposure
(Theorem 13), and a strength that depends on the ratio of the stress and a strength (Theorem 14).
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponent

/-- **Theorem 13 (a).** Rate after a rapid change, in the class of Theorem 7 (e). The strength keeps
the value that it had before the change, `H` at `L x T + Qc/(Rg T)`. The exponent from the rates
before and after the change is `(1 + β η) n` and the activation energy `(1 + β η) Q - β η Qc`, where
`n` and `Q` belong to the minimum creep rate. -/
theorem rapidChange {k : ℝ} {d s F H : ℝ → ℝ} {L : ℝ → ℝ → ℝ} {x T Rg QD Qc θ β η n Q : ℝ}
    (hR : Rg ≠ 0) (hT : T ≠ 0)
    (hx : ∀ᶠ y in 𝓝 x, L y T = d T + k * y + F (y - s T - H (L y T + Qc / (Rg * T))))
    (ht : ∀ᶠ t in 𝓝 T, L x t = d t + k * x + F (x - s t - H (L x t + Qc / (Rg * t))))
    (hF : HasDerivAt F β (x - s T - H (L x T + Qc / (Rg * T))))
    (hH : HasDerivAt H η (L x T + Qc / (Rg * T))) (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T)
    (hs : HasDerivAt s (-θ / (Rg * T ^ 2)) T) (h : Apparent L Rg x T n Q) :
    Apparent (fun y t => d t + k * y + F (y - s t - H (L x T + Qc / (Rg * T)))) Rg x T
      ((1 + β * η) * n) ((1 + β * η) * Q - β * η * Qc) := by
  obtain ⟨e₁, e₂⟩ := softening hR hT hx ht hF hH hd hs h
  set z := H (L x T + Qc / (Rg * T))
  rw [e₁, e₂]
  constructor
  · have a := (((hasDerivAt_id' x).const_mul k).const_add (d T)).add
      (HasDerivAt.comp (h := fun y => y - s T - z) x hF
        (((hasDerivAt_id' x).sub_const (s T)).sub_const z))
    exact a.congr_deriv (by ring)
  · have a := (hd.add_const (k * x)).add
      (HasDerivAt.comp (h := fun t => x - s t - z) T hF ((hs.const_sub x).sub_const z))
    exact a.congr_deriv (by ring)

/-- **Theorem 13 (b).** Previous exposure. At one stress and temperature, let the logarithm `g w` of
the rate not decrease with the exposure `w`, and let the duration `τ` of a test not increase with
its rate. A previous exposure `t ≥ 0` does not decrease the rate. -/
theorem exposure {g τ : ℝ → ℝ} {t L₀ L : ℝ} (hg : MonotoneOn g (Ioi 0)) (hτ : Antitone τ)
    (pos : ∀ y, 0 < τ y) (ht : 0 ≤ t) (h₀ : L₀ = g (τ L₀)) (h : L = g (t + τ L)) : L₀ ≤ L := by
  by_contra! lt
  have a : τ L₀ ≤ t + τ L := (hτ lt.le).trans (by linarith)
  have b := hg (pos L₀) (lt_of_lt_of_le (pos L₀) a) a
  rw [← h₀, ← h] at b
  exact absurd b (not_le.2 lt)

/-- **Theorem 13 (c).** Bound from tests with previous exposure, without a fit. `G x w` is the
logarithm of the rate at the stress `exp x` and the exposure `w`, and does not decrease with `w`. If
the exposure at the higher stress is not shorter than that at the lower stress, the exponent at the
constant exposure `w₁` is, at a stress between them, at most the exponent from the two rates. -/
theorem bound {G : ℝ → ℝ → ℝ} {x₁ x₂ w₁ w₂ L₁ L₂ : ℝ} (hx : x₁ < x₂) (hw : w₁ ≤ w₂)
    (hG : MonotoneOn (G x₂) (Icc w₁ w₂))
    (hd : ∀ x ∈ Icc x₁ x₂, DifferentiableAt ℝ (fun x => G x w₁) x) (h₁ : L₁ = G x₁ w₁)
    (h₂ : L₂ = G x₂ w₂) : ∃ x ∈ Ioo x₁ x₂, deriv (fun x => G x w₁) x ≤ (L₂ - L₁) / (x₂ - x₁) := by
  obtain ⟨x, m, e⟩ := exists_deriv_eq_slope (fun x => G x w₁) hx
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  refine ⟨x, m, ?_⟩
  rw [e, h₁, h₂]
  have := hG (left_mem_Icc.2 hw) (right_mem_Icc.2 hw) hw
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hx).le

/-- **Theorem 14.** Strength determined by the ratio of the stress and a strength `s(T)`, for
example through the dislocation substructure: its logarithm is `s + g (x - s)`. The exponent of the
minimum creep rate is `k + β (1 - γ)`, that after a rapid change of stress is `k + β`, and the
activation energy and the exponent of the minimum creep rate satisfy Theorem 3 with the `θ` of
`s`. -/
theorem substructure {k : ℝ} {d s F g : ℝ → ℝ} {x T Rg QD θ β γ n Q : ℝ} (hR : Rg ≠ 0) (hT : T ≠ 0)
    (hF : HasDerivAt F β (x - s T - g (x - s T))) (hg : HasDerivAt g γ (x - s T))
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt s (-θ / (Rg * T ^ 2)) T)
    (h : Apparent (fun x T => d T + k * x + F (x - s T - g (x - s T))) Rg x T n Q) :
    n = k + β * (1 - γ) ∧ HasDerivAt (fun y => d T + k * y + F (y - s T - g (x - s T))) (k + β) x ∧
      Q - QD = θ * (n - k) := by
  have a : HasDerivAt (fun u => F (u - g u)) (β * (1 - γ)) (x - s T) :=
    HasDerivAt.comp (h := fun u => u - g u) (x - s T) hF ((hasDerivAt_id' _).sub hg)
  refine ⟨?_, ?_, line (F := fun u => F (u - g u)) hR hT a.differentiableAt hd hs h⟩
  · have b := (((hasDerivAt_id' x).const_mul k).const_add (d T)).add
      (HasDerivAt.comp (h := fun y => y - s T) x a ((hasDerivAt_id' x).sub_const (s T)))
    have := h.stress.unique b
    linarith
  · have b := (((hasDerivAt_id' x).const_mul k).const_add (d T)).add (HasDerivAt.comp
      (h := fun y => y - s T - g (x - s T)) x hF (((hasDerivAt_id' x).sub_const (s T)).sub_const _))
    exact b.congr_deriv (by ring)

end StressExponent
