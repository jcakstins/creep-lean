module

public import StressExponent.ActivationEnergy

/-!
# Two stresses at one temperature

How the apparent activation energy changes with the stress exponent from one stress to another
(Theorem 7): one strength, bypass by thermal activation, two parallel mechanisms, several strengths,
and a strength that depends on the duration of the test.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponent

variable {K : Type*} [Fintype K]

/-- **Theorem 7 (a).** One strength, at the same temperature and at two stresses. The change of the
activation energy is `θ` times the change of the exponent, whatever `k`, `QD` and `F` are. -/
theorem twoStressesLine {k : ℝ} {d s F : ℝ → ℝ} {x₁ x₂ T Rg QD θ n₁ n₂ Q₁ Q₂ : ℝ} (hR : Rg ≠ 0)
    (hT : T ≠ 0) (hF₁ : DifferentiableAt ℝ F (x₁ - s T)) (hF₂ : DifferentiableAt ℝ F (x₂ - s T))
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt s (-θ / (Rg * T ^ 2)) T)
    (h₁ : Apparent (fun x T => d T + k * x + F (x - s T)) Rg x₁ T n₁ Q₁)
    (h₂ : Apparent (fun x T => d T + k * x + F (x - s T)) Rg x₂ T n₂ Q₂) :
    Q₂ - Q₁ = θ * (n₂ - n₁) := by
  linarith [line hR hT hF₁ hd hs h₁, line hR hT hF₂ hd hs h₂]

/-- **Theorem 7 (b).** Thermally activated bypass, at the same temperature and at two stresses. If
the activation free energy at `x₂` is not higher than at `x₁`, the change of the activation energy
is not above `θ` times the change of the exponent, whatever the prefactor, `k`, `Q₀` and `g` are. -/
theorem twoStressesBarrier {k a v : ℝ} {d S g : ℝ → ℝ} {x₁ x₂ T Rg Q₀ θ n₁ n₂ Q₁ Q₂ : ℝ}
    (hR : 0 < Rg) (hT : 0 < T) (hS : 0 < S T) (hθ : 0 < Rg * T + θ)
    (hg₁ : DifferentiableAt ℝ g (x₁ - log (S T))) (hg₂ : DifferentiableAt ℝ g (x₂ - log (S T)))
    (hd : HasDerivAt d (Q₀ / (Rg * T ^ 2)) T) (hs : HasDerivAt S (-θ * S T / (Rg * T ^ 2)) T)
    (h₁ : Apparent (fun x T => a + (d T + k * x) - S T * v * g (x - log (S T)) / (Rg * T))
      Rg x₁ T n₁ Q₁)
    (h₂ : Apparent (fun x T => a + (d T + k * x) - S T * v * g (x - log (S T)) / (Rg * T))
      Rg x₂ T n₂ Q₂)
    (hG : S T * v * g (x₂ - log (S T)) ≤ S T * v * g (x₁ - log (S T))) :
    Q₂ - Q₁ ≤ θ * (n₂ - n₁) := by
  have e₁ := barrier hR hT hS hθ hg₁ hd hs h₁
  have e₂ := barrier hR hT hS hθ hg₂ hd hs h₂
  have h : S T * v * g (x₂ - log (S T)) / (Rg * T) ≤ S T * v * g (x₁ - log (S T)) / (Rg * T) :=
    div_le_div_of_nonneg_right hG (by positivity)
  rw [e₁, e₂, div_le_div_iff_of_pos_right hθ] at h
  linarith

/-- Two parallel mechanisms: the exponent and the activation energy are means with the same
weight. -/
theorem sideBySide {f g : ℝ → ℝ → ℝ} {Rg x T nf Qf ng Qg : ℝ} (hf : Apparent f Rg x T nf Qf)
    (hg : Apparent g Rg x T ng Qg) :
    let w := exp (g x T) / (exp (f x T) + exp (g x T))
    0 < w ∧ w < 1 ∧ Apparent (fun x T => log (exp (f x T) + exp (g x T))) Rg x T
      (nf + w * (ng - nf)) (Qf + w * (Qg - Qf)) := by
  intro w
  have p : 0 < exp (f x T) + exp (g x T) := by positivity
  refine ⟨by positivity, (div_lt_one p).2 (by linarith [exp_pos (f x T)]), ?_, ?_⟩
  · convert (hf.stress.exp.add hg.stress.exp).log p.ne' using 1
    simp only [w, Pi.add_apply]
    field_simp
    ring
  · convert (hf.heat.exp.add hg.heat.exp).log p.ne' using 1
    simp only [w, Pi.add_apply]
    field_simp
    ring

/-- **Theorem 7 (c).** Two parallel power laws, with the exponents `nf ≠ ng` and the activation
energies `Qf` and `Qg`, at the same temperature and at two stresses. The change of the activation
energy is that of the exponent times the `θ` of Theorem 6, which belongs to the stress of equal
rates. -/
theorem twoStressesParallel {f g : ℝ → ℝ → ℝ} {Rg x₁ x₂ T nf Qf ng Qg n₁ n₂ Q₁ Q₂ : ℝ} (hR : Rg ≠ 0)
    (hT : T ≠ 0) (hn : nf ≠ ng) (hf₁ : Apparent f Rg x₁ T nf Qf) (hg₁ : Apparent g Rg x₁ T ng Qg)
    (hf₂ : Apparent f Rg x₂ T nf Qf) (hg₂ : Apparent g Rg x₂ T ng Qg)
    (h₁ : Apparent (fun x T => log (exp (f x T) + exp (g x T))) Rg x₁ T n₁ Q₁)
    (h₂ : Apparent (fun x T => log (exp (f x T) + exp (g x T))) Rg x₂ T n₂ Q₂) :
    Q₂ - Q₁ = (Qg - Qf) / (ng - nf) * (n₂ - n₁) := by
  obtain ⟨-, -, a₁⟩ := sideBySide hf₁ hg₁
  obtain ⟨-, -, a₂⟩ := sideBySide hf₂ hg₂
  have c : Rg * T ^ 2 ≠ 0 := by positivity
  have e₁ := h₁.stress.unique a₁.stress
  have e₂ := h₂.stress.unique a₂.stress
  have q₁ := (div_left_inj₀ c).1 (h₁.heat.unique a₁.heat)
  have q₂ := (div_left_inj₀ c).1 (h₂.heat.unique a₂.heat)
  have : ng - nf ≠ 0 := sub_ne_zero.2 hn.symm
  rw [e₁, e₂, q₁, q₂]
  field_simp
  ring

/-- **Theorem 7 (d).** Several strengths at one temperature. If no sensitivity falls from the first
stress to the second and the exponent rises, at least one strength has a `θ` not below the ratio of
the changes. -/
theorem twoStressesSeveral {k : ℝ} {d : ℝ → ℝ} {s : K → ℝ → ℝ} {G : (K → ℝ) → ℝ} {β₁ β₂ θ : K → ℝ}
    {x₁ x₂ T Rg QD n₁ n₂ Q₁ Q₂ : ℝ} (hR : Rg ≠ 0) (hT : T ≠ 0)
    (g₁ : Shares G β₁ fun j => x₁ - s j T) (g₂ : Shares G β₂ fun j => x₂ - s j T)
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T)
    (hs : ∀ j, HasDerivAt (s j) (-θ j / (Rg * T ^ 2)) T) (hβ : ∀ j, β₁ j ≤ β₂ j)
    (h₁ : Apparent (lnRate k d s G) Rg x₁ T n₁ Q₁) (h₂ : Apparent (lnRate k d s G) Rg x₂ T n₂ Q₂)
    (hn : n₁ < n₂) : ∃ j, β₁ j < β₂ j ∧ (Q₂ - Q₁) / (n₂ - n₁) ≤ θ j := by
  have c : Rg * T ^ 2 ≠ 0 := by positivity
  have e₁ := h₁.stress.unique (exponent g₁)
  have e₂ := h₂.stress.unique (exponent g₂)
  have q₁ := (div_left_inj₀ c).1 (h₁.heat.unique (energy g₁ hd hs))
  have q₂ := (div_left_inj₀ c).1 (h₂.heat.unique (energy g₂ hd hs))
  have en : n₂ - n₁ = ∑ j, (β₂ j - β₁ j) := by rw [Finset.sum_sub_distrib]; linarith
  have eq : Q₂ - Q₁ = ∑ j, (β₂ j - β₁ j) * θ j := by
    simp only [sub_mul, Finset.sum_sub_distrib]; linarith
  by_contra! H
  have pos : 0 < n₂ - n₁ := sub_pos.2 hn
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < β₂ i - β₁ i := by
    by_contra! H'
    exact absurd (Finset.sum_nonpos H') (by rw [← en]; exact not_le.2 pos)
  have lt : ∑ j, (β₂ j - β₁ j) * θ j < ∑ j, (β₂ j - β₁ j) * ((Q₂ - Q₁) / (n₂ - n₁)) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases (hβ j).eq_or_lt with h | h
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (H j h).le (sub_pos.2 h).le
    · exact mul_lt_mul_of_pos_left (H i (sub_pos.1 hi)) hi
  rw [← Finset.sum_mul, ← en, ← eq, mul_div_cancel₀ _ pos.ne'] at lt
  exact lt_irrefl _ lt

/-- **Theorem 7 (e), one stress.** One strength that depends on temperature and on the duration of
the test. Its logarithm is `s(T) + H(ln R + Qc/(Rg T))` with an increasing `H`, so that a slower
test and a test with more diffusion have a lower strength. `k + β` and `QD + β θ` are the exponent
and the activation energy at constant microstructure. -/
theorem softening {k : ℝ} {d s F H : ℝ → ℝ} {L : ℝ → ℝ → ℝ} {x T Rg QD Qc θ β η n Q : ℝ}
    (hR : Rg ≠ 0) (hT : T ≠ 0)
    (hx : ∀ᶠ y in 𝓝 x, L y T = d T + k * y + F (y - s T - H (L y T + Qc / (Rg * T))))
    (ht : ∀ᶠ t in 𝓝 T, L x t = d t + k * x + F (x - s t - H (L x t + Qc / (Rg * t))))
    (hF : HasDerivAt F β (x - s T - H (L x T + Qc / (Rg * T))))
    (hH : HasDerivAt H η (L x T + Qc / (Rg * T))) (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T)
    (hs : HasDerivAt s (-θ / (Rg * T ^ 2)) T) (h : Apparent L Rg x T n Q) :
    (1 + β * η) * n = k + β ∧ (1 + β * η) * Q = QD + β * θ + β * η * Qc := by
  have c : Rg * T ^ 2 ≠ 0 := by positivity
  have hc : HasDerivAt (fun t => Qc / (Rg * t)) (-Qc / (Rg * T ^ 2)) T := by
    simpa using inverse (-Qc) hR hT
  constructor
  · have a₁ : HasDerivAt (fun y => H (L y T + Qc / (Rg * T))) (η * n) x :=
      HasDerivAt.comp (h := fun y => L y T + Qc / (Rg * T)) x hH (h.stress.add_const _)
    have a₂ : HasDerivAt (fun y => y - s T - H (L y T + Qc / (Rg * T))) (1 - η * n) x :=
      ((hasDerivAt_id' x).sub_const (s T)).sub a₁
    have a₃ : HasDerivAt (fun y => F (y - s T - H (L y T + Qc / (Rg * T)))) (β * (1 - η * n)) x :=
      HasDerivAt.comp (h := fun y => y - s T - H (L y T + Qc / (Rg * T))) x hF a₂
    have a₄ : HasDerivAt (fun y => d T + k * y + F (y - s T - H (L y T + Qc / (Rg * T))))
        (k * 1 + β * (1 - η * n)) x :=
      (((hasDerivAt_id' x).const_mul k).const_add (d T)).add a₃
    have e := h.stress.unique (a₄.congr_of_eventuallyEq hx)
    linarith
  · have a₁ : HasDerivAt (fun t => H (L x t + Qc / (Rg * t)))
        (η * (Q / (Rg * T ^ 2) + -Qc / (Rg * T ^ 2))) T :=
      HasDerivAt.comp (h := fun t => L x t + Qc / (Rg * t)) T hH (h.heat.add hc)
    have a₂ : HasDerivAt (fun t => x - s t - H (L x t + Qc / (Rg * t)))
        (-(-θ / (Rg * T ^ 2)) - η * (Q / (Rg * T ^ 2) + -Qc / (Rg * T ^ 2))) T :=
      (hs.const_sub x).sub a₁
    have a₃ := HasDerivAt.comp (h := fun t => x - s t - H (L x t + Qc / (Rg * t))) T hF a₂
    have a₄ : HasDerivAt (fun t => d t + k * x + F (x - s t - H (L x t + Qc / (Rg * t))))
        (QD / (Rg * T ^ 2)
          + β * (-(-θ / (Rg * T ^ 2)) - η * (Q / (Rg * T ^ 2) + -Qc / (Rg * T ^ 2)))) T :=
      (hd.add_const (k * x)).add a₃
    have e := h.heat.unique (a₄.congr_of_eventuallyEq ht)
    have e' : Q / (Rg * T ^ 2) = (QD + β * (θ - η * (Q - Qc))) / (Rg * T ^ 2) := by
      rw [e]; ring
    have := (div_left_inj₀ c).1 e'
    linarith

/-- **Theorem 7 (e), two stresses.** If the exponent `k + β` and the activation energy `QD + β θ` at
constant microstructure are the same at both stresses, the ratio of the changes is
`(QD + β θ - Qc)/(k + β)`. It is not bounded by `θ`. -/
theorem twoStressesSoftening {k QD Qc θ β η₁ η₂ n₁ n₂ Q₁ Q₂ : ℝ} (hk : k + β ≠ 0)
    (h₁ : (1 + β * η₁) * n₁ = k + β ∧ (1 + β * η₁) * Q₁ = QD + β * θ + β * η₁ * Qc)
    (h₂ : (1 + β * η₂) * n₂ = k + β ∧ (1 + β * η₂) * Q₂ = QD + β * θ + β * η₂ * Qc) :
    Q₂ - Q₁ = (QD + β * θ - Qc) / (k + β) * (n₂ - n₁) := by
  have one {η n Q : ℝ} (h : (1 + β * η) * n = k + β ∧ (1 + β * η) * Q = QD + β * θ + β * η * Qc) :
      Q - Qc = (QD + β * θ - Qc) / (k + β) * n := by
    have p : 1 + β * η ≠ 0 := fun z => hk (by rw [← h.1, z, zero_mul])
    have a : (1 + β * η) * (Q - Qc) = QD + β * θ - Qc := by linarith [h.2]
    rw [div_mul_eq_mul_div, eq_div_iff hk, ← h.1]
    calc (Q - Qc) * ((1 + β * η) * n) = (1 + β * η) * (Q - Qc) * n := by ring
      _ = _ := by rw [a]
  linarith [one h₁, one h₂]

end StressExponent
