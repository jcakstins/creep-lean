module

public import Mathlib

/-!
# The stress exponent and the activation energy of creep

`σ` is the stress, `T` the temperature, `Rg` the gas constant. The exponent `n` is the derivative of
the logarithm of the creep rate in the logarithm of the stress. The apparent activation energy is
`Q = Rg T² d(ln R)/dT` at a fixed stress.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponent

/-! ## General form of the creep rate -/

/-- **Theorem 1.** General form of the creep rate. `a`: the applied stress and all strengths are multiplied by `c`
and all lengths by `1/c`, at constant modulus. `b`: the applied stress, the modulus and all strengths are
multiplied by `c`, at constant lengths. -/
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

/-! ## Stress exponent and activation energy -/

variable {K : Type*} [Fintype K]

/-- The logarithm of the rate `D(T) σ^k F(σ/s₁(T), …)`. `x` is the logarithm of the stress, `d`
that of `D`, `s` those of the strengths, and `G` is `ln F` as a function of the logarithms. -/
def lnRate (k : ℝ) (d : ℝ → ℝ) (s : K → ℝ → ℝ) (G : (K → ℝ) → ℝ) (x T : ℝ) : ℝ :=
  d T + k * x + G (fun j => x - s j T)

/-- `β j` is the sensitivity of the rate to `σ/s_j`, the partial derivative of `ln F`. -/
def Shares (G : (K → ℝ) → ℝ) (β : K → ℝ) (y : K → ℝ) : Prop :=
  HasFDerivAt G (∑ j, β j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j) y

/-- **Theorem 2.** Stress exponent: `k` plus the sum of the sensitivities. -/
theorem exponent {k : ℝ} {d : ℝ → ℝ} {s : K → ℝ → ℝ} {G : (K → ℝ) → ℝ} {β : K → ℝ} {x T : ℝ}
    (h : Shares G β fun j => x - s j T) :
    HasDerivAt (fun x => lnRate k d s G x T) (k + ∑ j, β j) x := by
  have h1 : HasDerivAt (fun x : ℝ => fun j => x - s j T) (fun _ => (1 : ℝ)) x :=
    hasDerivAt_pi.2 fun j => (hasDerivAt_id x).sub_const _
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun (x : ℝ) j => x - s j T) x h h1
  have h3 := (((hasDerivAt_id x).const_mul k).const_add (d T)).add h2
  have e : (∑ j, β j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j)
      (fun _ => (1 : ℝ)) = ∑ j, β j := by simp
  rw [e, mul_one] at h3
  exact h3

/-- **Theorem 2.** Apparent activation energy: that of `D` plus the sum of the sensitivities, each multiplied by the
`θ` of its strength, `θ = - Rg T² d(ln s)/dT`. -/
theorem energy {k : ℝ} {d : ℝ → ℝ} {s : K → ℝ → ℝ} {G : (K → ℝ) → ℝ} {β θ : K → ℝ}
    {x T Rg QD : ℝ} (h : Shares G β fun j => x - s j T)
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T)
    (hs : ∀ j, HasDerivAt (s j) (-θ j / (Rg * T ^ 2)) T) :
    HasDerivAt (fun T => lnRate k d s G x T) ((QD + ∑ j, β j * θ j) / (Rg * T ^ 2)) T := by
  have h1 : HasDerivAt (fun T : ℝ => fun j => x - s j T) (fun j => θ j / (Rg * T ^ 2)) T := by
    refine hasDerivAt_pi.2 fun j => ?_
    convert (hs j).const_sub x using 1
    ring
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun (T : ℝ) j => x - s j T) T h h1
  have h3 := (hd.add_const (k * x)).add h2
  have e : (∑ j, β j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) j)
      (fun j => θ j / (Rg * T ^ 2)) = (∑ j, β j * θ j) / (Rg * T ^ 2) := by
    simp [Finset.sum_div, mul_div_assoc]
  rw [e, ← add_div] at h3
  exact h3

/-- The apparent exponent and activation energy of a rate at one stress and temperature. -/
structure Apparent (f : ℝ → ℝ → ℝ) (Rg x T n Q : ℝ) : Prop where
  stress : HasDerivAt (fun x => f x T) n x
  heat : HasDerivAt (fun T => f x T) (Q / (Rg * T ^ 2)) T

/-- **Theorem 3.** One strength: the excess of the activation energy is `θ` times the excess of the
exponent, for every `F`. -/
theorem line {k : ℝ} {d s F : ℝ → ℝ} {x T Rg QD θ n Q : ℝ} (hR : Rg ≠ 0) (hT : T ≠ 0)
    (hF : DifferentiableAt ℝ F (x - s T)) (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T)
    (hs : HasDerivAt s (-θ / (Rg * T ^ 2)) T)
    (h : Apparent (fun x T => d T + k * x + F (x - s T)) Rg x T n Q) : Q - QD = θ * (n - k) := by
  obtain ⟨b, hb⟩ : ∃ b, HasDerivAt F b (x - s T) := ⟨_, hF.hasDerivAt⟩
  have h1 : HasDerivAt (fun x => d T + k * x + F (x - s T)) (k + b) x := by
    have := (((hasDerivAt_id x).const_mul k).const_add (d T)).add
      (HasDerivAt.comp (h := fun x => x - s T) x hb ((hasDerivAt_id x).sub_const (s T)))
    simp only [mul_one] at this
    exact this
  have h2 : HasDerivAt (fun T => d T + k * x + F (x - s T))
      (QD / (Rg * T ^ 2) + b * (θ / (Rg * T ^ 2))) T := by
    have := (hd.add_const (k * x)).add
      (HasDerivAt.comp (h := fun T => x - s T) T hb (hs.const_sub x))
    rw [neg_div, neg_neg] at this
    exact this
  have e1 := h.stress.unique h1
  have e2 := h.heat.unique h2
  have : Rg * T ^ 2 ≠ 0 := by positivity
  field_simp at e2
  rw [e1]
  linarith

/-- **Theorem 4.** Several strengths, none of which increases the rate when it increases. The ratio
`(Q - QD)/(n - k)` lies between the smallest and the largest `θ` of the strengths with a positive sensitivity. -/
theorem between {k : ℝ} {d : ℝ → ℝ} {s : K → ℝ → ℝ} {G : (K → ℝ) → ℝ} {β θ : K → ℝ}
    {x T Rg QD n Q : ℝ} (hR : Rg ≠ 0) (hT : T ≠ 0) (h : Shares G β fun j => x - s j T)
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T)
    (hs : ∀ j, HasDerivAt (s j) (-θ j / (Rg * T ^ 2)) T) (hβ : ∀ j, 0 ≤ β j)
    (ha : Apparent (lnRate k d s G) Rg x T n Q) (hn : k < n) :
    (∃ j, 0 < β j ∧ (Q - QD) / (n - k) ≤ θ j) ∧ ∃ j, 0 < β j ∧ θ j ≤ (Q - QD) / (n - k) := by
  have e1 : n = k + ∑ j, β j := ha.stress.unique (exponent h)
  have e2 := ha.heat.unique (energy (k := k) h hd hs)
  have h0 : Rg * T ^ 2 ≠ 0 := by positivity
  have e3 : Q = QD + ∑ j, β j * θ j := by field_simp at e2; exact e2
  have hp : 0 < n - k := by linarith
  have key : ∑ j, β j * (θ j - (Q - QD) / (n - k)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have : ∑ j, β j = n - k := by linarith
    rw [this, mul_div_cancel₀ _ hp.ne']
    linarith
  have some : ∃ j, 0 < β j := by
    by_contra hc
    push Not at hc
    have : ∑ j, β j ≤ 0 := Finset.sum_nonpos fun j _ => hc j
    linarith
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := some
    refine absurd key (ne_of_lt (Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩))
    · rcases (hβ j).eq_or_lt with h | h
      · simp [← h]
      · exact (mul_neg_of_pos_of_neg h (by linarith [hc j h])).le
    · exact mul_neg_of_pos_of_neg hi (by linarith [hc i hi])
  · by_contra hc
    push Not at hc
    obtain ⟨i, hi⟩ := some
    refine absurd key (ne_of_gt (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩))
    · rcases (hβ j).eq_or_lt with h | h
      · simp [← h]
      · exact (mul_pos h (by linarith [hc j h])).le
    · exact mul_pos hi (by linarith [hc i hi])

/-- **Theorem 5.** Thermally activated bypass with the activation free energy `ŝ(T) v g(σ/ŝ(T))` and the prefactor
`exp a · exp (d T) σ^k`. The activation free energy divided by `Rg T` is determined by the exponent and the
apparent activation energy, for every `g`. -/
theorem barrier {k a v : ℝ} {d S g : ℝ → ℝ} {x T Rg Q₀ θ n Q : ℝ} (hR : 0 < Rg) (hT : 0 < T)
    (hS : 0 < S T) (hθ : 0 < Rg * T + θ) (hg : DifferentiableAt ℝ g (x - log (S T)))
    (hd : HasDerivAt d (Q₀ / (Rg * T ^ 2)) T) (hs : HasDerivAt S (-θ * S T / (Rg * T ^ 2)) T)
    (h : Apparent (fun x T => a + (d T + k * x) - S T * v * g (x - log (S T)) / (Rg * T))
      Rg x T n Q) :
    S T * v * g (x - log (S T)) / (Rg * T) = (Q - Q₀ - θ * (n - k)) / (Rg * T + θ) := by
  obtain ⟨b, hb⟩ : ∃ b, HasDerivAt g b (x - log (S T)) := ⟨_, hg.hasDerivAt⟩
  have h1 : HasDerivAt (fun x => a + (d T + k * x) - S T * v * g (x - log (S T)) / (Rg * T))
      (k - S T * v * b / (Rg * T)) x := by
    have := ((((hasDerivAt_id x).const_mul k).const_add (d T)).const_add a).sub
      (((HasDerivAt.comp (h := fun x => x - log (S T)) x hb
        ((hasDerivAt_id x).sub_const (log (S T)))).const_mul (S T * v)).div_const (Rg * T))
    simp only [mul_one] at this
    exact this
  have hl : HasDerivAt (fun T => log (S T)) (-θ / (Rg * T ^ 2)) T := by
    convert hs.log hS.ne' using 1
    field_simp
  have h2 : HasDerivAt (fun T => a + (d T + k * x) - S T * v * g (x - log (S T)) / (Rg * T))
      (Q₀ / (Rg * T ^ 2) - ((-θ * S T / (Rg * T ^ 2) * v * g (x - log (S T))
        + S T * v * (b * -(-θ / (Rg * T ^ 2)))) * (Rg * T)
        - S T * v * g (x - log (S T)) * (Rg * 1)) / (Rg * T) ^ 2) T :=
    ((hd.add_const (k * x)).const_add a).sub
      (((hs.mul_const v).mul (HasDerivAt.comp (h := fun T => x - log (S T)) T hb
        (hl.const_sub x))).div ((hasDerivAt_id T).const_mul Rg) (by positivity))
  have e1 := h.stress.unique h1
  have e2 := h.heat.unique h2
  rw [eq_div_iff hθ.ne', e1]
  field_simp at e2 ⊢
  linarith

/-- `f` is the logarithm of a rate as a function of the logarithm of the stress and of the temperature. It
is differentiable at the point `p`, with the exponent `n` and the activation energy `Q`. -/
def Has (f : ℝ × ℝ → ℝ) (Rg n Q : ℝ) (p : ℝ × ℝ) : Prop :=
  HasFDerivAt f (n • ContinuousLinearMap.fst ℝ ℝ ℝ
    + (Q / (Rg * p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p

/-- **Theorem 6.** Two creep laws with equal rates at the stress `exp (X T)`, for every temperature near `T`. This
stress has `θ = (Q₂ - Q₁)/(n₂ - n₁)`. -/
theorem crossing {f g : ℝ × ℝ → ℝ} {X : ℝ → ℝ} {T Rg n₁ n₂ Q₁ Q₂ : ℝ}
    (hf : Has f Rg n₁ Q₁ (X T, T)) (hg : Has g Rg n₂ Q₂ (X T, T)) (hn : n₁ ≠ n₂)
    (hX : DifferentiableAt ℝ X T) (h : ∀ᶠ t in 𝓝 T, f (X t, t) = g (X t, t)) :
    HasDerivAt X (-((Q₂ - Q₁) / (n₂ - n₁)) / (Rg * T ^ 2)) T := by
  obtain ⟨v, hv⟩ : ∃ v, HasDerivAt X v T := ⟨_, hX.hasDerivAt⟩
  have hp : HasDerivAt (fun t => (X t, t)) (v, (1 : ℝ)) T := hv.prodMk (hasDerivAt_id T)
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t => (X t, t)) T hf hp
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun t => (X t, t)) T hg hp
  have e := h1.unique (h2.congr_of_eventuallyEq h)
  change n₁ * v + Q₁ / (Rg * T ^ 2) * 1 = n₂ * v + Q₂ / (Rg * T ^ 2) * 1 at e
  have hn' : n₂ - n₁ ≠ 0 := sub_ne_zero.2 hn.symm
  have : v = -((Q₂ - Q₁) / (n₂ - n₁)) / (Rg * T ^ 2) := by
    have e' : v * (n₂ - n₁) = -((Q₂ - Q₁) / (Rg * T ^ 2)) := by rw [sub_div]; linarith
    rw [eq_comm, neg_div, div_right_comm, ← neg_div, div_eq_iff hn', e']
  rwa [← this]

/-! ## Two stresses at one temperature -/

/-- **Theorem 7 (a).** One strength, at the same temperature and at two stresses. The change of the activation
energy is `θ` times the change of the exponent, whatever `k`, `QD` and `F` are. -/
theorem twoStressesLine {k : ℝ} {d s F : ℝ → ℝ} {x₁ x₂ T Rg QD θ n₁ n₂ Q₁ Q₂ : ℝ} (hR : Rg ≠ 0)
    (hT : T ≠ 0) (hF₁ : DifferentiableAt ℝ F (x₁ - s T)) (hF₂ : DifferentiableAt ℝ F (x₂ - s T))
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt s (-θ / (Rg * T ^ 2)) T)
    (h₁ : Apparent (fun x T => d T + k * x + F (x - s T)) Rg x₁ T n₁ Q₁)
    (h₂ : Apparent (fun x T => d T + k * x + F (x - s T)) Rg x₂ T n₂ Q₂) :
    Q₂ - Q₁ = θ * (n₂ - n₁) := by
  linarith [line hR hT hF₁ hd hs h₁, line hR hT hF₂ hd hs h₂]

/-- **Theorem 7 (b).** Thermally activated bypass, at the same temperature and at two stresses. If the activation
free energy at `x₂` is not higher than at `x₁`, the change of the activation energy is not above `θ` times the
change of the exponent, whatever the prefactor, `k`, `Q₀` and `g` are. -/
theorem twoStressesBarrier {k a v : ℝ} {d S g : ℝ → ℝ} {x₁ x₂ T Rg Q₀ θ n₁ n₂ Q₁ Q₂ : ℝ} (hR : 0 < Rg)
    (hT : 0 < T) (hS : 0 < S T) (hθ : 0 < Rg * T + θ) (hg₁ : DifferentiableAt ℝ g (x₁ - log (S T)))
    (hg₂ : DifferentiableAt ℝ g (x₂ - log (S T))) (hd : HasDerivAt d (Q₀ / (Rg * T ^ 2)) T)
    (hs : HasDerivAt S (-θ * S T / (Rg * T ^ 2)) T)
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

/-- Two parallel mechanisms: the exponent and the activation energy are means with the same weight. -/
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

/-- **Theorem 7 (c).** Two parallel power laws, with the exponents `nf ≠ ng` and the activation energies `Qf`
and `Qg`, at the same temperature and at two stresses. The change of the activation energy is that of the exponent
times the `θ` of Theorem 6, which belongs to the stress of equal rates. -/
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

/-- **Theorem 7 (d).** Several strengths at one temperature. If no sensitivity falls from the first stress to the
second and the exponent rises, at least one strength has a `θ` not below the ratio of the changes. -/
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

/-- **Theorem 7 (e), one stress.** One strength that depends on temperature and on the duration of the test. Its
logarithm is `s(T) + H(ln R + Qc/(Rg T))` with an increasing `H`, so that a slower test and a test with more
diffusion have a lower strength. `k + β` and `QD + β θ` are the exponent and the activation energy at constant
microstructure. -/
theorem softening {k : ℝ} {d s F H : ℝ → ℝ} {L : ℝ → ℝ → ℝ} {x T Rg QD Qc θ β η n Q : ℝ} (hR : Rg ≠ 0)
    (hT : T ≠ 0)
    (hx : ∀ᶠ y in 𝓝 x, L y T = d T + k * y + F (y - s T - H (L y T + Qc / (Rg * T))))
    (ht : ∀ᶠ t in 𝓝 T, L x t = d t + k * x + F (x - s t - H (L x t + Qc / (Rg * t))))
    (hF : HasDerivAt F β (x - s T - H (L x T + Qc / (Rg * T))))
    (hH : HasDerivAt H η (L x T + Qc / (Rg * T)))
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt s (-θ / (Rg * T ^ 2)) T)
    (h : Apparent L Rg x T n Q) :
    (1 + β * η) * n = k + β ∧ (1 + β * η) * Q = QD + β * θ + β * η * Qc := by
  have c : Rg * T ^ 2 ≠ 0 := by positivity
  have hc : HasDerivAt (fun t => Qc / (Rg * t)) (-Qc / (Rg * T ^ 2)) T := by
    have h := (hasDerivAt_inv hT).const_mul (Qc / Rg)
    have e : (fun t => Qc / (Rg * t)) = fun t => Qc / Rg * t⁻¹ := by
      funext t; rw [← div_eq_mul_inv, div_div]
    have e' : -Qc / (Rg * T ^ 2) = Qc / Rg * -(T ^ 2)⁻¹ := by field_simp
    rw [e, e']
    exact h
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

/-- **Theorem 7 (e), two stresses.** If the exponent `k + β` and the activation energy `QD + β θ` at constant
microstructure are the same at both stresses, the ratio of the changes is `(QD + β θ - Qc)/(k + β)`. It is not
bounded by `θ`. -/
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

/-! ## Rapid change of stress or temperature, and previous exposure -/

/-- **Theorem 13 (a).** Rate after a rapid change, in the class of Theorem 7 (e). The strength keeps the value that it
had before the change, `H` at `L x T + Qc/(Rg T)`. The exponent from the rates before and after the change is
`(1 + β η) n` and the activation energy `(1 + β η) Q - β η Qc`, where `n` and `Q` belong to the minimum creep rate. -/
theorem rapidChange {k : ℝ} {d s F H : ℝ → ℝ} {L : ℝ → ℝ → ℝ} {x T Rg QD Qc θ β η n Q : ℝ} (hR : Rg ≠ 0)
    (hT : T ≠ 0)
    (hx : ∀ᶠ y in 𝓝 x, L y T = d T + k * y + F (y - s T - H (L y T + Qc / (Rg * T))))
    (ht : ∀ᶠ t in 𝓝 T, L x t = d t + k * x + F (x - s t - H (L x t + Qc / (Rg * t))))
    (hF : HasDerivAt F β (x - s T - H (L x T + Qc / (Rg * T))))
    (hH : HasDerivAt H η (L x T + Qc / (Rg * T)))
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt s (-θ / (Rg * T ^ 2)) T)
    (h : Apparent L Rg x T n Q) :
    Apparent (fun y t => d t + k * y + F (y - s t - H (L x T + Qc / (Rg * T)))) Rg x T
      ((1 + β * η) * n) ((1 + β * η) * Q - β * η * Qc) := by
  obtain ⟨e₁, e₂⟩ := softening hR hT hx ht hF hH hd hs h
  set z := H (L x T + Qc / (Rg * T))
  rw [e₁, e₂]
  constructor
  · have a := (((hasDerivAt_id' x).const_mul k).const_add (d T)).add
      (HasDerivAt.comp (h := fun y => y - s T - z) x hF (((hasDerivAt_id' x).sub_const (s T)).sub_const z))
    exact a.congr_deriv (by ring)
  · have a := (hd.add_const (k * x)).add
      (HasDerivAt.comp (h := fun t => x - s t - z) T hF ((hs.const_sub x).sub_const z))
    exact a.congr_deriv (by ring)

/-- **Theorem 13 (b).** Previous exposure. At one stress and temperature, let the logarithm `g w` of the rate not
decrease with the exposure `w`, and let the duration `τ` of a test not increase with its rate. A previous exposure
`t ≥ 0` does not decrease the rate. -/
theorem exposure {g τ : ℝ → ℝ} {t L₀ L : ℝ} (hg : MonotoneOn g (Ioi 0)) (hτ : Antitone τ) (pos : ∀ y, 0 < τ y)
    (ht : 0 ≤ t) (h₀ : L₀ = g (τ L₀)) (h : L = g (t + τ L)) : L₀ ≤ L := by
  by_contra! lt
  have a : τ L₀ ≤ t + τ L := (hτ lt.le).trans (by linarith)
  have b := hg (pos L₀) (lt_of_lt_of_le (pos L₀) a) a
  rw [← h₀, ← h] at b
  exact absurd b (not_le.2 lt)

/-- **Theorem 13 (c).** Bound from tests with previous exposure, without a fit. `G x w` is the logarithm of the rate at
the stress `exp x` and the exposure `w`, and does not decrease with `w`. If the exposure at the higher stress is not
shorter than that at the lower stress, the exponent at the constant exposure `w₁` is, at a stress between them, at most
the exponent from the two rates. -/
theorem bound {G : ℝ → ℝ → ℝ} {x₁ x₂ w₁ w₂ L₁ L₂ : ℝ} (hx : x₁ < x₂) (hw : w₁ ≤ w₂) (hG : MonotoneOn (G x₂) (Icc w₁ w₂))
    (hd : ∀ x ∈ Icc x₁ x₂, DifferentiableAt ℝ (fun x => G x w₁) x) (h₁ : L₁ = G x₁ w₁) (h₂ : L₂ = G x₂ w₂) :
    ∃ x ∈ Ioo x₁ x₂, deriv (fun x => G x w₁) x ≤ (L₂ - L₁) / (x₂ - x₁) := by
  obtain ⟨x, m, e⟩ := exists_deriv_eq_slope (fun x => G x w₁) hx
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  refine ⟨x, m, ?_⟩
  rw [e, h₁, h₂]
  have := hG (left_mem_Icc.2 hw) (right_mem_Icc.2 hw) hw
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hx).le

/-- **Theorem 14.** Strength determined by the ratio of the stress and a strength `s(T)`, for example through the
dislocation substructure: its logarithm is `s + g (x - s)`. The exponent of the minimum creep rate is `k + β (1 - γ)`, that
after a rapid change of stress is `k + β`, and the activation energy and the exponent of the minimum creep rate satisfy
Theorem 3 with the `θ` of `s`. -/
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

/-! ## Dependence on stress at constant temperature -/

/-- **Theorem 8.** Mean exponent of a transition. `f` is the logarithm of the rate as a function of the logarithm of
the stress. If the rate divided by `σ^k` is `p₁` at `σ₁` and `p₂` at `σ₂`, the exponent attains
`k + ln(p₂/p₁)/ln(σ₂/σ₁)` between them. -/
theorem passage {f : ℝ → ℝ} {k σ₁ σ₂ p₁ p₂ : ℝ} (h₁ : 0 < σ₁) (h : σ₁ < σ₂) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (hf : ∀ x ∈ Icc (log σ₁) (log σ₂), DifferentiableAt ℝ f x)
    (e₁ : f (log σ₁) = log (p₁ * σ₁ ^ k)) (e₂ : f (log σ₂) = log (p₂ * σ₂ ^ k)) :
    ∃ x ∈ Ioo (log σ₁) (log σ₂), deriv f x = k + log (p₂ / p₁) / log (σ₂ / σ₁) := by
  have h₂ : 0 < σ₂ := h₁.trans h
  have hl : log σ₁ < log σ₂ := log_lt_log h₁ h
  obtain ⟨x, hx, e⟩ := exists_deriv_eq_slope f hl
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  refine ⟨x, hx, ?_⟩
  rw [e, e₁, e₂, log_mul hp₂.ne' (rpow_pos_of_pos h₂ k).ne', log_mul hp₁.ne'
    (rpow_pos_of_pos h₁ k).ne', log_rpow h₂, log_rpow h₁, log_div hp₂.ne' hp₁.ne',
    log_div h₂.ne' h₁.ne']
  have : log σ₂ - log σ₁ ≠ 0 := by linarith
  field_simp
  ring

/-- **Theorem 9.** Unbounded distribution of strengths. A region of strength `s` creeps at the rate `σ^k φ(s/σ)`, and
the density of regions is proportional to `s^(β-1)` for all `s > 0`. The sum of the rates is proportional to
`σ^(k + β)`. If the integral on the right diverges, both sides are 0 in Lean and the statement is void. -/
theorem spread {k β : ℝ} (φ : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ s in Ioi (0 : ℝ), s ^ (β - 1) * (σ ^ k * φ (s / σ))
      = σ ^ (k + β) * ∫ u in Ioi (0 : ℝ), u ^ (β - 1) * φ u := by
  have h := integral_comp_mul_left_Ioi (fun s => s ^ (β - 1) * (σ ^ k * φ (s / σ))) 0 hσ
  rw [mul_zero, smul_eq_mul] at h
  have h' : ∫ s in Ioi (0 : ℝ), s ^ (β - 1) * (σ ^ k * φ (s / σ))
      = σ * ∫ u in Ioi (0 : ℝ), (σ * u) ^ (β - 1) * (σ ^ k * φ (σ * u / σ)) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  rw [h', ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu : (0 : ℝ) < u := hu
  rw [mul_rpow hσ.le hu.le, mul_div_cancel_left₀ _ hσ.ne', rpow_add hσ, rpow_sub_one hσ.ne']
  field_simp

/-- **Theorem 12.** Bounded distribution of strengths. `σ = exp x`, and `exp m` is the highest strength. The fraction
`p = (σ/exp m)^β` of the volume, for `x ≤ m`, creeps at the rate `σ^k` and the remainder slower by the factor
`S`. The exponent is `k + β w` with `0 < w < 1`, and at least `k + β/2` above `exp m (S-1)^(-1/β)`. -/
theorem spreadPassage {k β S m x : ℝ} (hβ : 0 < β) (hS : 1 < S) :
    let p := fun x => exp (β * (x - m))
    let w := fun x => p x * (1 - 1 / S) / (p x * (1 - 1 / S) + 1 / S)
    (∀ y, p y + (1 - p y) / S = p y * (1 - 1 / S) + 1 / S) ∧
      HasDerivAt (fun x => k * x + log (p x + (1 - p x) / S)) (k + β * w x) x ∧
      k < k + β * w x ∧ k + β * w x < k + β ∧
      (m - log (S - 1) / β ≤ x → k + β / 2 ≤ k + β * w x) := by
  intro p w
  have hS0 : 0 < S := by linarith
  have hi : 0 < 1 / S := by positivity
  have hj : 0 < 1 - 1 / S := by rw [sub_pos, div_lt_one hS0]; exact hS
  have hp : 0 < p x := exp_pos _
  have e : ∀ y, p y + (1 - p y) / S = p y * (1 - 1 / S) + 1 / S := fun y => by ring
  have ha : 0 < p x * (1 - 1 / S) := mul_pos hp hj
  have hw : 0 < w x := by simp only [w]; positivity
  have hw1 : w x < 1 := by simp only [w]; rw [div_lt_one (by linarith)]; linarith
  refine ⟨e, ?_, by nlinarith, by nlinarith, fun h => ?_⟩
  · have h1 : HasDerivAt p (p x * β) x := by
      have := (((hasDerivAt_id x).sub_const m).const_mul β).exp
      simpa [p] using this
    have h2 := ((h1.mul_const (1 - 1 / S)).add_const (1 / S)).log (by linarith : _ ≠ (0 : ℝ))
    have h3 := ((hasDerivAt_id x).const_mul k).add h2
    rw [show (fun x => k * x + log (p x + (1 - p x) / S))
      = fun x => k * x + log (p x * (1 - 1 / S) + 1 / S) from funext fun y => by rw [e y]]
    convert h3 using 1
    · rfl
    · simp only [w]
      ring
  · have h1 : log (S - 1) * -1 ≤ β * (x - m) := by
      have := mul_le_mul_of_nonneg_left h hβ.le
      rw [mul_sub, mul_div_cancel₀ _ hβ.ne'] at this
      linarith
    have h2 : 1 / (S - 1) ≤ p x := by
      rw [one_div, ← exp_log (show 0 < S - 1 by linarith), ← exp_neg]
      exact exp_le_exp.2 (by linarith)
    have h3 : 1 / S ≤ p x * (1 - 1 / S) := by
      have := mul_le_mul_of_nonneg_right h2 hj.le
      have q : 1 / (S - 1) * (1 - 1 / S) = 1 / S := by
        have : S - 1 ≠ 0 := by linarith
        field_simp
      linarith
    have h4 : 1 / 2 ≤ w x := by
      simp only [w]
      rw [div_le_div_iff₀ two_pos (by linarith)]
      linarith
    nlinarith

/-- **Theorem 10.** Parallel mechanisms with the rates `exp (f i)`. The exponent is the mean of their exponents,
weighted by the rates. Its derivative is the weighted mean of their derivatives plus the weighted variance of
their exponents. -/
theorem parallel {I : Type*} [Fintype I] [Nonempty I] {f n c : I → ℝ → ℝ}
    (hf : ∀ i x, HasDerivAt (f i) (n i x) x) (hn : ∀ i x, HasDerivAt (n i) (c i x) x) (x : ℝ) :
    let w := fun i x => exp (f i x) / ∑ j, exp (f j x)
    let N := fun x => ∑ i, w i x * n i x
    HasDerivAt (fun x => log (∑ i, exp (f i x))) (N x) x ∧
      HasDerivAt N (∑ i, w i x * c i x + ∑ i, w i x * (n i x - N x) ^ 2) x := by
  intro w N
  have hZ : 0 < ∑ j, exp (f j x) := Finset.sum_pos (fun j _ => exp_pos _) Finset.univ_nonempty
  have hZ' : HasDerivAt (fun x => ∑ j, exp (f j x)) (∑ j, exp (f j x) * n j x) x := by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hf j x).exp
    exact this
  have eN : N = fun x => (∑ i, exp (f i x) * n i x) / ∑ j, exp (f j x) := by
    funext x
    simp only [N, w, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw : ∑ i, w i x = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hZ.ne'
  constructor
  · rw [eN]
    exact hZ'.log hZ.ne'
  · have h1 : HasDerivAt (fun x => ∑ i, exp (f i x) * n i x)
        (∑ i, (exp (f i x) * n i x * n i x + exp (f i x) * c i x)) x := by
      have := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hf j x).exp).mul (hn j x)
      exact this
    have h2 := h1.div hZ' hZ.ne'
    have e1 : ∑ i, w i x * (n i x - N x) ^ 2 = ∑ i, w i x * n i x ^ 2 - N x ^ 2 := by
      have : ∀ i, w i x * (n i x - N x) ^ 2
          = w i x * n i x ^ 2 - 2 * N x * (w i x * n i x) + N x ^ 2 * w i x := fun i => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
      change _ - 2 * N x * N x + _ = _
      ring
    have e2 : ∑ i, w i x * n i x ^ 2 = (∑ i, exp (f i x) * n i x * n i x) / ∑ j, exp (f j x) := by
      simp only [w, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e3 : ∑ i, w i x * c i x = (∑ i, exp (f i x) * c i x) / ∑ j, exp (f j x) := by
      simp only [w, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e : ∑ i, w i x * c i x + ∑ i, w i x * (n i x - N x) ^ 2
        = ((∑ i, (exp (f i x) * n i x * n i x + exp (f i x) * c i x)) * ∑ j, exp (f j x)
          - (∑ i, exp (f i x) * n i x) * ∑ j, exp (f j x) * n j x) / (∑ j, exp (f j x)) ^ 2 := by
      rw [e1, e2, e3, congrFun eN x, Finset.sum_add_distrib]
      field_simp
      ring
    rw [e, eN]
    exact h2

/-- **Theorem 11.** Threshold stress `s`: the exponent decreases with stress. `σ = exp x`. -/
theorem threshold {k s x : ℝ} (hk : 0 < k) (hs : 0 < s) (hx : s < exp x) :
    let n := fun x => k * exp x / (exp x - s)
    HasDerivAt (fun x => k * log (exp x - s)) (n x) x ∧
      HasDerivAt n (-(n x * (n x - k) / k)) x ∧ -(n x * (n x - k) / k) < 0 := by
  intro n
  have h0 : 0 < exp x - s := by linarith
  have h1 : HasDerivAt (fun x => exp x - s) (exp x) x := (hasDerivAt_exp x).sub_const s
  have e : n x - k = k * s / (exp x - s) := by
    simp only [n]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · convert (h1.log h0.ne').const_mul k using 1
    simp only [n]
    ring
  · have h2 := ((hasDerivAt_exp x).const_mul k).div h1 h0.ne'
    convert h2 using 1
    rw [e]
    simp only [n]
    field_simp
    ring
  · have : 0 < n x := by simp only [n]; positivity
    rw [e]
    have : 0 < n x * (k * s / (exp x - s)) / k := by positivity
    linarith

/-- **Theorem 11.** Thermal activation, `R ∝ σ^k sinh(σ/s)`: the exponent increases with stress. -/
theorem heat {k s x : ℝ} (hs : 0 < s) :
    let y := fun x => exp x / s
    let n := fun x => k + y x * cosh (y x) / sinh (y x)
    HasDerivAt (fun x => k * x + log (sinh (y x))) (n x) x ∧
      HasDerivAt n (y x * (cosh (y x) * sinh (y x) - y x) / sinh (y x) ^ 2) x ∧
      0 < y x * (cosh (y x) * sinh (y x) - y x) / sinh (y x) ^ 2 := by
  intro y n
  have hy : 0 < y x := div_pos (exp_pos x) hs
  have hp : 0 < sinh (y x) := sinh_pos_iff.2 hy
  have h1 : HasDerivAt y (y x) x := (hasDerivAt_exp x).div_const s
  refine ⟨?_, ?_, ?_⟩
  · have h2 := ((hasDerivAt_id x).const_mul k).add (h1.sinh.log hp.ne')
    rw [show n x = k * 1 + cosh (y x) * y x / sinh (y x) by simp only [n]; ring]
    exact h2
  · have h2 := ((h1.mul h1.cosh).div h1.sinh hp.ne').const_add k
    convert h2 using 1
    have := cosh_sq (y x)
    congr 1
    change _ = (y x * cosh (y x) + y x * (sinh (y x) * y x)) * sinh (y x)
      - y x * cosh (y x) * (cosh (y x) * y x)
    linear_combination (y x) ^ 2 * this
  · have h3 : y x < sinh (y x) := self_lt_sinh_iff.2 hy
    have h4 : 1 ≤ cosh (y x) := one_le_cosh _
    have : 0 < cosh (y x) * sinh (y x) - y x := by nlinarith
    positivity

/-! ## Velocity law of the simulation -/

/-- Velocity of a dislocation with the driving force `F`, the mobility `M` and the Burgers vector `b`. The mobility
is reduced by the factor `S` while the driving force does not exceed `b s`. -/
def speed (M b S s F : ℝ) : ℝ := if |F| ≤ b * s then M * F / S else M * F

/-- The velocity law satisfies condition 1 of the draft `creep-exponent` with `m = 1`, with `s` as a strength. `S` is
dimensionless. -/
theorem speed_scales (M b S s F : ℝ) {c : ℝ} (hc : 0 < c) :
    speed M b S (c * s) (c * F) = c * speed M b S s F := by
  have : |c * F| ≤ b * (c * s) ↔ |F| ≤ b * s := by
    rw [abs_mul, abs_of_pos hc, mul_left_comm]
    exact mul_le_mul_iff_right₀ hc
  unfold speed
  simp only [this]
  split_ifs <;> ring

/-! ## Cases with numbers: the conditions can be met -/

/-- A rate with one length and one strength. -/
def caseRate (σ μ : ℝ) (l τ : Unit → ℝ) : ℝ :=
  σ ^ (1 + 2 : ℝ) / μ ^ 2 * (σ * l () / μ * (σ / τ ()) ^ 2)

/-- Theorem 1 for it. -/
theorem Example.form_applied : caseRate 200 60000 (fun _ => 50) (fun _ => 300) = 200 ^ (1 + 2 : ℝ) / 60000 ^ 2
    * caseRate 1 1 (fun _ => 200 * 50 / 60000) (fun _ => 300 / 200) :=
  form (R := caseRate) (m := 1)
    (fun c hc σ hσ μ hμ l τ => by
      simp only [caseRate, mul_rpow hc.le hσ.le]
      rw [mul_div_mul_left _ _ hc.ne']
      field_simp)
    (fun c hc σ hσ μ hμ l τ => by
      simp only [caseRate, mul_rpow hc.le hσ.le, rpow_add hc, rpow_one, rpow_two]
      rw [mul_div_mul_left _ _ hc.ne']
      field_simp)
    (by norm_num) (by norm_num) _ _

private theorem inverse (Q : ℝ) {c T : ℝ} (hc : c ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T => -Q / (c * T)) (Q / (c * T ^ 2)) T := by
  have h := ((hasDerivAt_id T).const_mul c).fun_inv (mul_ne_zero hc hT)
  have e : Q / (c * T ^ 2) = -Q * (-(c * 1) / (c * T) ^ 2) := by field_simp
  rw [e]
  exact h.const_mul (-Q)

/-- `-Q/(Rg T)` with `Rg = 0.008314` kJ/(mol K). -/
theorem arrhenius (Q : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => -Q / (0.008314 * T)) (Q / (0.008314 * T ^ 2)) T :=
  inverse Q (by norm_num) hT

/-- A strength with `θ = 30` kJ/mol: its logarithm is `30/(Rg T)`. -/
theorem falling {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => 30 / (0.008314 * T)) (-30 / (0.008314 * T ^ 2)) T := by
  simpa using arrhenius (-30) hT

/-- Theorem 3. Self-diffusion with 280 kJ/mol and seven powers of the ratio of stress and strength. The
exponent is 10 and the activation energy 490 kJ/mol. -/
theorem lineCase : Apparent (fun x T => -280 / (0.008314 * T) + 3 * x
    + (fun u => 7 * u) (x - 30 / (0.008314 * T))) 0.008314 5 850 10 490 where
  stress := by
    have h := (((hasDerivAt_id (5 : ℝ)).const_mul 3).const_add (-280 / (0.008314 * 850))).add
      (((hasDerivAt_id (5 : ℝ)).sub_const (30 / (0.008314 * 850))).const_mul 7)
    rw [show (10 : ℝ) = 3 * 1 + 7 * 1 by norm_num]
    exact h
  heat := by
    have h := ((arrhenius 280 (T := 850) (by norm_num)).add_const (3 * 5)).add
      (((falling (T := 850) (by norm_num)).const_sub 5).const_mul 7)
    rw [show (490 : ℝ) / (0.008314 * 850 ^ 2) = 280 / (0.008314 * 850 ^ 2)
      + 7 * -(-30 / (0.008314 * 850 ^ 2)) by norm_num]
    exact h

theorem Example.line_applied : (490 : ℝ) - 280 = 30 * (10 - 3) :=
  line (by norm_num) (by norm_num) (by fun_prop) (arrhenius 280 (by norm_num))
    (falling (by norm_num)) lineCase

/-- Two strengths, one with `θ = 30` and one with `θ = 4`, with the shares 5 and 2. -/
def twoStrengths (j : Fin 2) (T : ℝ) : ℝ := ![30, 4] j / (0.008314 * T)

theorem twoStrengths_falls (j : Fin 2) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (twoStrengths j) (-(![30, 4] : Fin 2 → ℝ) j / (0.008314 * T ^ 2)) T := by
  have h := arrhenius (-(![30, 4] : Fin 2 → ℝ) j) hT
  rw [neg_neg] at h
  exact h

theorem twoShares (y : Fin 2 → ℝ) : Shares (fun y => 5 * y 0 + 2 * y 1) ![5, 2] y := by
  unfold Shares
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).const_mul 5).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).const_mul 2)
  have e : ∑ j, (![5, 2] : Fin 2 → ℝ) j • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) j = (5 : ℝ) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 0 + (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 1 := by simp [Fin.sum_univ_two]
  rw [e]
  exact h

/-- Theorems 2 and 4 for it: the ratio is 158/7, between 4 and 30. -/
theorem Example.between_applied : (∃ j : Fin 2, 0 < (![5, 2] : Fin 2 → ℝ) j ∧ ((438 : ℝ) - 280) / (10 - 3) ≤ ![30, 4] j) ∧
    ∃ j : Fin 2, 0 < (![5, 2] : Fin 2 → ℝ) j ∧ ![30, 4] j ≤ ((438 : ℝ) - 280) / (10 - 3) :=
  between (k := 3) (d := fun T => -280 / (0.008314 * T)) (s := twoStrengths) (x := 5) (T := 850)
    (Rg := 0.008314) (by norm_num) (by norm_num) (twoShares _) (arrhenius 280 (by norm_num))
    (fun j => twoStrengths_falls j (by norm_num)) (fun j => by fin_cases j <;> norm_num)
    { stress := by
        have h := exponent (k := 3) (d := fun T => -280 / (0.008314 * T)) (s := twoStrengths)
          (x := 5) (T := 850) (twoShares _)
        rw [show (10 : ℝ) = 3 + ∑ j, (![5, 2] : Fin 2 → ℝ) j by simp [Fin.sum_univ_two]; norm_num]
        exact h
      heat := by
        have h := energy (k := 3) (x := 5) (twoShares _) (arrhenius 280 (T := 850) (by norm_num))
          (fun j => twoStrengths_falls j (by norm_num))
        rw [show (438 : ℝ) = 280 + ∑ j, (![5, 2] : Fin 2 → ℝ) j * (![30, 4] : Fin 2 → ℝ) j by
          simp [Fin.sum_univ_two]; norm_num]
        exact h }
    (by norm_num)

/-- Theorem 5 at 850 K. The strength `exp (5/(Rg T))` has `θ = 5` kJ/mol. The barrier is proportional to it and to
strength over stress, and it is 14 kJ/mol high at this stress. -/
theorem Example.arrhenius_applied : (14 : ℝ) / (0.008314 * 850)
    = ((280 + 14 * (1 + 10 / (0.008314 * 850))) - 280 - 5 * ((3 + 14 / (0.008314 * 850)) - 3))
      / (0.008314 * 850 + 5) := by
  set y : ℝ := 10 / (0.008314 * 850) with hy
  have hS := (arrhenius (-5) (T := 850) (by norm_num)).exp
  have h := barrier (k := 3) (a := 2) (v := 14) (d := fun T => -280 / (0.008314 * T))
    (S := fun T => exp (5 / (0.008314 * T))) (g := fun u => exp (-u)) (x := y) (T := 850)
    (Rg := 0.008314) (Q₀ := 280) (θ := 5) (n := 3 + 14 / (0.008314 * 850))
    (Q := 280 + 14 * (1 + y)) (by norm_num) (by norm_num) (exp_pos _) (by norm_num)
    (by fun_prop) (arrhenius 280 (by norm_num))
    (by
      simp only [neg_neg] at hS
      convert hS using 1
      ring)
    { stress := by
        have h := (((hasDerivAt_id y).const_mul 3).const_add (-280 / (0.008314 * 850))).const_add 2
        have h' := (((hasDerivAt_id y).const_sub y).exp.const_mul (14 / (0.008314 * 850)))
        convert h.sub h' using 1
        · funext x
          simp only [log_exp, Pi.sub_apply, id]
          rw [show y - x = 5 / (0.008314 * 850) + -(x - 5 / (0.008314 * 850)) by rw [hy]; ring,
            exp_add]
          ring
        · simp
      heat := by
        have h := (((arrhenius 280 (T := 850) (by norm_num)).add_const (3 * y)).const_add 2)
        have h1 := ((arrhenius (-10) (T := 850) (by norm_num)).sub_const y).exp
        have h2 := (arrhenius (-14) (T := 850) (by norm_num)).mul h1
        convert h.sub h2 using 1
        · funext T
          simp only [log_exp, Pi.sub_apply, Pi.mul_apply, neg_neg]
          rw [show 10 / (0.008314 * T) - y
            = 5 / (0.008314 * T) + -(y - 5 / (0.008314 * T)) by ring, exp_add]
          ring
        · simp only [neg_neg]
          rw [← hy, sub_self, exp_zero, hy]
          norm_num }
  simp only [log_exp] at h
  rw [← h, show -(y - 5 / (0.008314 * 850)) = -(5 / (0.008314 * 850)) by rw [hy]; ring, exp_neg]
  field_simp

/-- A power law of creep: `n` powers of the stress and the activation energy `Q`. -/
theorem power_has (a n Q : ℝ) {p : ℝ × ℝ} (hT : p.2 ≠ 0) :
    Has (fun p => a + n * p.1 + -Q / (0.008314 * p.2)) 0.008314 n Q p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul n).const_add a
  exact h.add ((arrhenius Q hT).comp_hasFDerivAt p hasFDerivAt_snd)

/-- One strength with `θ = 30` and `F = u²`: the exponent and the activation energy at any stress. -/
theorem squareCase (y : ℝ) : Apparent (fun x T => -280 / (0.008314 * T) + 3 * x
    + (fun u => u ^ 2) (x - 30 / (0.008314 * T))) 0.008314 (30 / (0.008314 * 850) + y) 850
    (3 + 2 * y) (280 + 60 * y) where
  stress := by
    have h := (((hasDerivAt_id (30 / (0.008314 * 850) + y)).const_mul 3).const_add
      (-280 / (0.008314 * 850))).add
      (((hasDerivAt_id (30 / (0.008314 * 850) + y)).sub_const (30 / (0.008314 * 850))).pow 2)
    convert h using 1
    · rfl
    · simp
  heat := by
    have h := ((arrhenius 280 (T := 850) (by norm_num)).add_const
      (3 * (30 / (0.008314 * 850) + y))).add
      (((falling (T := 850) (by norm_num)).const_sub (30 / (0.008314 * 850) + y)).pow 2)
    convert h using 1
    simp only [add_sub_cancel_left]
    ring

/-- Theorem 7 (a) for it: the exponent rises from 5 to 7 and the activation energy from 340 to 400 kJ/mol. -/
theorem Example.twoStressesLine_applied : ((280 : ℝ) + 60 * 2) - (280 + 60 * 1) = 30 * ((3 + 2 * 2) - (3 + 2 * 1)) :=
  twoStressesLine (T := 850) (Rg := 0.008314) (s := fun T => 30 / (0.008314 * T))
    (F := fun u => u ^ 2) (by norm_num) (by norm_num) (by fun_prop) (by fun_prop) (arrhenius 280 (by norm_num)) (falling (by norm_num))
    (squareCase 1) (squareCase 2)

/-- An obstacle with the activation free energy `ŝ v - σ v`, `v = 2`, and a strength with `θ = 5`. The exponent rises
with the stress and the activation energy falls. -/
theorem linearBarrier (x : ℝ) : Apparent (fun x T => 0 + (-280 / (0.008314 * T) + 3 * x)
    - exp (5 / (0.008314 * T)) * 2 * (fun u => 1 - exp u) (x - log (exp (5 / (0.008314 * T))))
      / (0.008314 * T)) 0.008314 x 850 (3 + 2 * exp x / (0.008314 * 850))
    (280 + 2 * exp (5 / (0.008314 * 850)) * (1 + 5 / (0.008314 * 850)) - 2 * exp x) := by
  have e : ∀ x T : ℝ, 0 + (-280 / (0.008314 * T) + 3 * x)
      - exp (5 / (0.008314 * T)) * 2 * (1 - exp (x - log (exp (5 / (0.008314 * T)))))
        / (0.008314 * T)
      = -280 / (0.008314 * T) + 3 * x
        + (-2 / (0.008314 * T)) * exp (5 / (0.008314 * T)) + 2 * exp x / (0.008314 * T) := by
    intro x T
    rw [log_exp, exp_sub]
    field_simp
    ring
  constructor
  · simp only [e]
    have h := ((((hasDerivAt_id x).const_mul 3).const_add (-280 / (0.008314 * 850))).add_const
      ((-2 / (0.008314 * 850)) * exp (5 / (0.008314 * 850)))).add
      (((hasDerivAt_exp x).const_mul 2).div_const (0.008314 * 850))
    convert h using 1
    · rfl
    · ring
  · simp only [e]
    have a := arrhenius (-5) (T := 850) (by norm_num)
    have b := arrhenius (-(2 * exp x)) (T := 850) (by norm_num)
    simp only [neg_neg] at a b
    have h := (((arrhenius 280 (T := 850) (by norm_num)).add_const (3 * x)).add
      ((arrhenius 2 (T := 850) (by norm_num)).mul a.exp)).add b
    convert h using 1
    ring

/-- Theorem 7 (b) for it, at the stresses `1` and `exp 1`. -/
theorem Example.arrhenius_applied_2 : (280 + 2 * exp (5 / (0.008314 * 850)) * (1 + 5 / (0.008314 * 850)) - 2 * exp 1)
    - (280 + 2 * exp (5 / (0.008314 * 850)) * (1 + 5 / (0.008314 * 850)) - 2 * exp 0)
    ≤ 5 * ((3 + 2 * exp 1 / (0.008314 * 850)) - (3 + 2 * exp 0 / (0.008314 * 850))) := by
  have hS := (arrhenius (-5) (T := 850) (by norm_num)).exp
  refine twoStressesBarrier (k := 3) (a := 0) (v := 2) (d := fun T => -280 / (0.008314 * T))
    (S := fun T => exp (5 / (0.008314 * T))) (g := fun u => 1 - exp u) (T := 850) (Rg := 0.008314)
    (Q₀ := 280) (by norm_num) (by norm_num) (exp_pos _) (by norm_num) (by fun_prop)
    (by fun_prop) (arrhenius 280 (by norm_num)) ?_ (linearBarrier 0) (linearBarrier 1) ?_
  · simp only [neg_neg] at hS
    convert hS using 1
    ring
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : exp (0 - log (exp (5 / (0.008314 * 850)))) ≤ exp (1 - log (exp (5 / (0.008314 * 850)))) :=
      exp_le_exp.2 (by linarith)
    linarith

/-- Theorem 7 (e). The rate `exp Z - 230/(Rg T)` with `Z = 10 x + …` has a strength with the `θ` of a modulus,
6 kJ/mol, that decreases in slow tests. -/
def softRate (x T : ℝ) : ℝ :=
  exp (-488 / (0.008314 * T) + 10 * x - 7 * (6 / (0.008314 * T)) + 230 / (0.008314 * T)) - 230 / (0.008314 * T)

/-- Its strength law. -/
def softLaw (y : ℝ) : ℝ := (log y - y) / 7

theorem softRate_eq (x T : ℝ) : softRate x T = -488 / (0.008314 * T) + 3 * x
    + (fun u => 7 * u) (x - 6 / (0.008314 * T) - softLaw (softRate x T + 230 / (0.008314 * T))) := by
  simp only [softRate, softLaw, sub_add_cancel, log_exp]
  ring

theorem softLaw_deriv {y : ℝ} (hy : y ≠ 0) : HasDerivAt softLaw ((y⁻¹ - 1) / 7) y :=
  ((hasDerivAt_log hy).sub (hasDerivAt_id' y)).div_const 7

/-- At `Z = z < 0` its exponent is `10 exp z` and its activation energy `230 + 300 exp z`. -/
theorem softApparent {z : ℝ} {x : ℝ}
    (hz : -488 / (0.008314 * 850) + 10 * x - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850) = z) :
    Apparent softRate 0.008314 x 850 (10 * exp z) (230 + 300 * exp z) where
  stress := by
    have h := ((((hasDerivAt_id' x).const_mul 10).const_add (-488 / (0.008314 * 850))).sub_const
      (7 * (6 / (0.008314 * 850)))).add_const (230 / (0.008314 * 850))
    have h' := h.exp.sub_const (230 / (0.008314 * 850))
    rw [hz] at h'
    have e : (fun x => softRate x 850) = fun x => exp (-488 / (0.008314 * 850) + 10 * x
        - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850)) - 230 / (0.008314 * 850) := rfl
    rw [e, show 10 * exp z = exp z * (10 * 1) by ring]
    exact h'
  heat := by
    have a := arrhenius 488 (T := 850) (by norm_num)
    have b := arrhenius (-6) (T := 850) (by norm_num)
    have c := arrhenius (-230) (T := 850) (by norm_num)
    simp only [neg_neg] at b c
    have h' := (((a.add_const (10 * x)).sub (b.const_mul 7)).add c).exp.sub c
    have e : (fun T => softRate x T) = fun T => exp (-488 / (0.008314 * T) + 10 * x
        - 7 * (6 / (0.008314 * T)) + 230 / (0.008314 * T)) - 230 / (0.008314 * T) := rfl
    have v : exp (-488 / (0.008314 * 850) + 10 * x - 7 * (6 / (0.008314 * 850))
        + 230 / (0.008314 * 850)) = exp z := by rw [hz]
    rw [e]
    refine h'.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [v]
    ring

/-- Theorem 7 (e) at two stresses. The ratio is 30 kJ/mol, although the strength has the `θ` of 6 kJ/mol. -/
theorem Example.softening_applied {x₁ x₂ z₁ z₂ : ℝ}
    (h₁ : -488 / (0.008314 * 850) + 10 * x₁ - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850) = z₁)
    (h₂ : -488 / (0.008314 * 850) + 10 * x₂ - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850) = z₂) :
    (230 + 300 * exp z₂) - (230 + 300 * exp z₁) = (488 + 7 * 6 - 230) / (3 + 7) * (10 * exp z₂ - 10 * exp z₁) := by
  have one {x z : ℝ} (h : -488 / (0.008314 * 850) + 10 * x - 7 * (6 / (0.008314 * 850))
      + 230 / (0.008314 * 850) = z) := softening (k := 3) (d := fun T => -488 / (0.008314 * T))
    (s := fun T => 6 / (0.008314 * T)) (F := fun u => 7 * u) (H := softLaw) (L := softRate) (Qc := 230)
    (QD := 488) (θ := 6) (β := 7) (η := ((exp z)⁻¹ - 1) / 7) (Rg := 0.008314) (T := 850) (x := x)
    (by norm_num) (by norm_num) (Eventually.of_forall fun y => softRate_eq y 850)
    (Eventually.of_forall fun t => softRate_eq x t) (by simpa using (hasDerivAt_id' (𝕜 := ℝ) _).const_mul 7)
    (by
      have e : softRate x 850 + 230 / (0.008314 * 850) = exp z := by
        simp only [softRate, h]; ring
      rw [e]
      exact softLaw_deriv (exp_pos z).ne')
    (arrhenius 488 (by norm_num)) (by simpa using arrhenius (-6) (T := 850) (by norm_num)) (softApparent h)
  exact twoStressesSoftening (by norm_num) (one h₁) (one h₂)

/-- Theorem 13 (a). The steel of the example of Theorem 7 (e): after a rapid change the exponent is 10 and the
activation energy 530 kJ/mol at every stress. -/
theorem Example.rapidChange_applied {x z : ℝ} (h : -488 / (0.008314 * 850) + 10 * x - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850) = z) :
    Apparent (fun y t => -488 / (0.008314 * t) + 3 * y
      + (fun u => 7 * u) (y - 6 / (0.008314 * t) - softLaw (softRate x 850 + 230 / (0.008314 * 850))))
      0.008314 x 850 10 530 := by
  have a := rapidChange (k := 3) (d := fun T => -488 / (0.008314 * T)) (s := fun T => 6 / (0.008314 * T))
    (F := fun u => 7 * u) (H := softLaw) (L := softRate) (Qc := 230) (QD := 488) (θ := 6) (β := 7)
    (η := ((exp z)⁻¹ - 1) / 7) (Rg := 0.008314) (T := 850) (x := x)
    (by norm_num) (by norm_num) (Eventually.of_forall fun y => softRate_eq y 850)
    (Eventually.of_forall fun t => softRate_eq x t) (by simpa using (hasDerivAt_id' (𝕜 := ℝ) _).const_mul 7)
    (by
      have e : softRate x 850 + 230 / (0.008314 * 850) = exp z := by
        simp only [softRate, h]; ring
      rw [e]
      exact softLaw_deriv (exp_pos z).ne')
    (arrhenius 488 (by norm_num)) (by simpa using arrhenius (-6) (T := 850) (by norm_num)) (softApparent h)
  have p := (exp_pos z).ne'
  have e₁ : (1 + 7 * (((exp z)⁻¹ - 1) / 7)) * (10 * exp z) = 10 := by field_simp; ring
  have e₂ : (1 + 7 * (((exp z)⁻¹ - 1) / 7)) * (230 + 300 * exp z) - 7 * (((exp z)⁻¹ - 1) / 7) * 230 = 530 := by
    field_simp; ring
  exact ⟨a.stress.congr_deriv e₁, a.heat.congr_deriv (by rw [e₂])⟩

/-- Theorem 13 (b). The rate is proportional to the exposure. A previous exposure of 1.5 times the duration of the
test without exposure doubles the rate. -/
theorem Example.exposure_applied : (0 : ℝ) ≤ log 2 := by
  refine exposure (g := log) (τ := fun y => exp (-y)) (t := 3 / 2)
    (fun a ha b _ h => log_le_log ha h) (fun a b h => exp_le_exp.2 (neg_le_neg h)) (fun y => exp_pos _)
    (by norm_num) (by simp) ?_
  rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Theorem 13 (c). The exponent at constant exposure is 10. The bound from the two rates is `10 + log 2`. -/
theorem Example.bound_applied : ∃ x ∈ Ioo (0 : ℝ) 1, deriv (fun x => 10 * x + log 1) x ≤ (10 + log 2 - 0) / (1 - 0) :=
  bound (G := fun x w => 10 * x + log w) one_pos (by norm_num : (1 : ℝ) ≤ 2)
    (fun a ha b _ h => by simpa using log_le_log (lt_of_lt_of_le one_pos ha.1) h) (fun x _ => by fun_prop)
    (by simp) (by simp)

/-- Theorem 14. Half of a change of the stress is followed by the strength. The exponent is 6.5 for the minimum creep
rate and 10 after a rapid change, and the activation energy is `280 + 30 (6.5 - 3)`. -/
theorem followCase : Apparent (fun x T => -280 / (0.008314 * T) + 3 * x
    + (fun u => 7 * u) (x - 30 / (0.008314 * T) - (fun u => u / 2) (x - 30 / (0.008314 * T))))
    0.008314 5 850 (13 / 2) 385 where
  stress := by
    have u := (hasDerivAt_id (5 : ℝ)).sub_const (30 / (0.008314 * 850))
    have h := (((hasDerivAt_id (5 : ℝ)).const_mul 3).const_add (-280 / (0.008314 * 850))).add
      ((u.sub (u.div_const 2)).const_mul 7)
    rw [show (13 / 2 : ℝ) = 3 * 1 + 7 * (1 - 1 / 2) by norm_num]
    exact h
  heat := by
    have u := (falling (T := 850) (by norm_num)).const_sub 5
    have h := ((arrhenius 280 (T := 850) (by norm_num)).add_const (3 * 5)).add
      ((u.sub (u.div_const 2)).const_mul 7)
    rw [show (385 : ℝ) / (0.008314 * 850 ^ 2) = 280 / (0.008314 * 850 ^ 2)
      + 7 * (-(-30 / (0.008314 * 850 ^ 2)) - -(-30 / (0.008314 * 850 ^ 2)) / 2) by norm_num]
    exact h

theorem Example.substructure_applied : (13 / 2 : ℝ) = 3 + 7 * (1 - 1 / 2) ∧
    HasDerivAt (fun y : ℝ => -280 / (0.008314 * 850) + 3 * y
      + (fun u => 7 * u) (y - 30 / (0.008314 * 850) - (fun u => u / 2) (5 - 30 / (0.008314 * 850)))) (3 + 7) 5 ∧
    (385 : ℝ) - 280 = 30 * (13 / 2 - 3) :=
  substructure (k := 3) (d := fun T => -280 / (0.008314 * T)) (s := fun T => 30 / (0.008314 * T))
    (F := fun u => 7 * u) (g := fun u => u / 2) (x := 5) (T := 850) (Rg := 0.008314) (QD := 280) (θ := 30) (β := 7)
    (γ := 1 / 2) (n := 13 / 2) (Q := 385) (by norm_num) (by norm_num)
    (((hasDerivAt_id' _).const_mul 7).congr_deriv (by norm_num)) ((hasDerivAt_id' _).div_const 2)
    (arrhenius 280 (by norm_num)) (falling (by norm_num)) followCase

/-- A power law of creep with the exponent `n` and the activation energy `Q`. -/
theorem powerApparent (n Q x : ℝ) :
    Apparent (fun x T => n * x + -Q / (0.008314 * T)) 0.008314 x 850 n Q where
  stress := by simpa using ((hasDerivAt_id x).const_mul n).add_const (-Q / (0.008314 * 850))
  heat := (arrhenius Q (by norm_num)).const_add (n * x)

/-- Theorem 7 (c). Two power laws with the exponents 3 and 10 and 280 and 490 kJ/mol: at any two stresses the
activation energy changes by 30 kJ/mol for one unit of the exponent. -/
theorem Example.sideBySide_applied (x₁ x₂ : ℝ) : ∃ n₁ n₂ Q₁ Q₂ : ℝ,
    Apparent (fun x T => log (exp (3 * x + -280 / (0.008314 * T))
      + exp (10 * x + -490 / (0.008314 * T)))) 0.008314 x₁ 850 n₁ Q₁ ∧
    Apparent (fun x T => log (exp (3 * x + -280 / (0.008314 * T))
      + exp (10 * x + -490 / (0.008314 * T)))) 0.008314 x₂ 850 n₂ Q₂ ∧
    Q₂ - Q₁ = 30 * (n₂ - n₁) := by
  obtain ⟨-, -, a₁⟩ := sideBySide (powerApparent 3 280 x₁) (powerApparent 10 490 x₁)
  obtain ⟨-, -, a₂⟩ := sideBySide (powerApparent 3 280 x₂) (powerApparent 10 490 x₂)
  refine ⟨_, _, _, _, a₁, a₂, ?_⟩
  have h := twoStressesParallel (by norm_num) (by norm_num) (by norm_num) (powerApparent 3 280 x₁)
    (powerApparent 10 490 x₁) (powerApparent 3 280 x₂) (powerApparent 10 490 x₂) a₁ a₂
  rw [h]
  norm_num

/-- Two strengths with `θ = 30` and `θ = 4`, and a rate that is not a power of the first: `ln F = y₀² + 2 y₁`. -/
theorem mixedShares (y : Fin 2 → ℝ) : Shares (fun y => y 0 ^ 2 + 2 * y 1) ![2 * y 0, 2] y := by
  unfold Shares
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).const_mul 2)
  convert h using 1
  simp [Fin.sum_univ_two]

/-- Theorem 7 (d) for it. The exponent rises by 2 and the activation energy by 60 kJ/mol. -/
theorem Example.arrhenius_applied_3 : ∃ j : Fin 2, (![2 * 1, 2] : Fin 2 → ℝ) j < (![2 * 2, 2] : Fin 2 → ℝ) j ∧
    ((280 + ∑ j, (![2 * 2, 2] : Fin 2 → ℝ) j * (![30, 4] : Fin 2 → ℝ) j)
      - (280 + ∑ j, (![2 * 1, 2] : Fin 2 → ℝ) j * (![30, 4] : Fin 2 → ℝ) j))
      / ((3 + ∑ j, (![2 * 2, 2] : Fin 2 → ℝ) j) - (3 + ∑ j, (![2 * 1, 2] : Fin 2 → ℝ) j))
      ≤ (![30, 4] : Fin 2 → ℝ) j := by
  have g : ∀ y : ℝ, Shares (fun y => y 0 ^ 2 + 2 * y 1) (![2 * y, 2] : Fin 2 → ℝ)
      fun j => twoStrengths 0 850 + y - twoStrengths j 850 := fun y => by
    simpa using mixedShares fun j => twoStrengths 0 850 + y - twoStrengths j 850
  have d := arrhenius 280 (T := 850) (by norm_num)
  have s := fun j => twoStrengths_falls j (T := 850) (by norm_num)
  refine twoStressesSeveral (k := 3) (Rg := 0.008314) (by norm_num) (by norm_num) (g 1) (g 2) d s ?_
    ⟨exponent (g 1), energy (g 1) d s⟩ ⟨exponent (g 2), energy (g 2) d s⟩ ?_
  · intro j
    fin_cases j <;> norm_num
  · simp [Fin.sum_univ_two]

/-- Theorem 6. Exponents 3 and 10 with 280 and 490 kJ/mol. The stress of equal rates has `θ = 30` kJ/mol. -/
theorem Example.crossing_applied : HasDerivAt (fun T : ℝ => 30 / (0.008314 * T))
    (-((490 - 280) / (10 - 3)) / (0.008314 * 850 ^ 2)) 850 := by
  refine crossing (f := fun p => 0 + 3 * p.1 + -280 / (0.008314 * p.2))
    (g := fun p => 0 + 10 * p.1 + -490 / (0.008314 * p.2)) (power_has 0 3 280 (by norm_num))
    (power_has 0 10 490 (by norm_num)) (by norm_num) (falling (by norm_num)).differentiableAt
    (Eventually.of_forall fun t => ?_)
  simp only
  ring

/-- The corollary for `R = 2 σ³/μ²`. -/
theorem Example.noScale_applied : ∃ A : ℝ, ∀ σ > 0, ∀ μ > 0, ∀ _ _ : Empty → ℝ,
    2 * σ ^ (1 + 2 : ℝ) / μ ^ 2 = A * σ ^ (1 + 2 : ℝ) / μ ^ 2 := by
  refine noScale (R := fun σ μ _ _ => 2 * σ ^ (1 + 2 : ℝ) / μ ^ 2) (m := 1) ?_ ?_
  · intro c hc σ hσ μ _ _ _
    rw [mul_rpow hc.le hσ.le]
    ring
  · intro c hc σ hσ μ hμ _ _
    rw [mul_rpow hc.le hσ.le, rpow_add hc, rpow_one, rpow_two]
    field_simp

/-- Theorem 8 for the power law `R = σ¹⁰` from 69 to 241 MPa. The rate over `σ³` rises by the factor `(241/69)⁷`, which
is above 6000, although the exponent is the same everywhere. -/
theorem Example.passage_applied : (∃ x ∈ Set.Ioo (log 69) (log 241), deriv (fun x : ℝ => 10 * x) x
      = 3 + log ((241 : ℝ) ^ (7 : ℝ) / 69 ^ (7 : ℝ)) / log (241 / 69)) ∧
    (6000 : ℝ) < 241 ^ (7 : ℝ) / 69 ^ (7 : ℝ) := by
  refine ⟨passage (by norm_num) (by norm_num) (by positivity) (by positivity) (fun x _ => by fun_prop)
    ?_ ?_, ?_⟩
  · rw [← rpow_add (by norm_num), log_rpow (by norm_num)]
    norm_num
  · rw [← rpow_add (by norm_num), log_rpow (by norm_num)]
    norm_num
  · rw [show (7 : ℝ) = (7 : ℕ) by norm_num, rpow_natCast, rpow_natCast]
    norm_num

/-- Theorem 9 with `β = 7`: regions of strength `s` creep at the rate `σ³ exp(-s/σ)`, and their density is
proportional to `s⁶`. The sum is finite, `720 σ¹⁰`. -/
theorem Example.spread_applied {σ : ℝ} (hσ : 0 < σ) :
    ∫ s in Ioi (0 : ℝ), s ^ ((7 : ℝ) - 1) * (σ ^ (3 : ℝ) * exp (-(s / σ))) = 720 * σ ^ (10 : ℝ) := by
  have h := spread (k := 3) (β := 7) (fun u => exp (-u)) hσ
  have g := Real.Gamma_eq_integral (s := 7) (by norm_num)
  have f : Real.Gamma 7 = 720 := by
    rw [show (7 : ℝ) = (6 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [h, show ∫ u in Ioi (0 : ℝ), u ^ ((7 : ℝ) - 1) * exp (-u) = 720 by
    rw [← f, g]; simp only [mul_comm]]
  norm_num
  ring

/-- Theorem 12. `β = 7`, a reduction factor of 129 and a highest strength of 200 MPa. At 100 MPa the exponent is
at least 6.5 and below 10. -/
theorem Example.spreadPassage_applied : ∃ n : ℝ, HasDerivAt (fun x => 3 * x + log (exp (7 * (x - log 200))
    + (1 - exp (7 * (x - log 200))) / 129)) n (log 100) ∧ 6.5 ≤ n ∧ n < 10 := by
  obtain ⟨-, h, -, h1, h2⟩ := spreadPassage (k := 3) (β := 7) (S := 129) (m := log 200)
    (x := log 100) (by norm_num) (by norm_num)
  refine ⟨_, h, ?_, by linarith⟩
  have : log 200 - log (129 - 1) / 7 ≤ log 100 := by
    rw [show (129 - 1 : ℝ) = 2 ^ (7 : ℕ) by norm_num, log_pow,
      show (200 : ℝ) = 2 * 100 by norm_num, log_mul (by norm_num) (by norm_num)]
    push_cast
    linarith
  linarith [h2 this]

/-- Theorem 11 at 150 MPa. A threshold of 100 MPa with `k = 3` gives `n = 9`. -/
theorem Example.threshold_applied : HasDerivAt (fun x => 3 * log (exp x - 100)) 9 (log 150) := by
  have h := (threshold (k := 3) (s := 100) (x := log 150) (by norm_num) (by norm_num)
    (by rw [exp_log] <;> norm_num)).1
  simp only [exp_log (show (0 : ℝ) < 150 by norm_num)] at h
  convert h using 1
  norm_num

/-- Theorem 10. Two parallel mechanisms with the exponents 3 and 13 at equal rates: the exponent is 8. -/
theorem Example.parallel_applied : HasDerivAt (fun x => log (exp (3 * x) + exp (13 * x))) 8 0 := by
  have h := (parallel (f := fun (i : Fin 2) x => (![3, 13] : Fin 2 → ℝ) i * x)
    (n := fun i _ => (![3, 13] : Fin 2 → ℝ) i) (c := fun _ _ => 0)
    (fun i x => by simpa using (hasDerivAt_id x).const_mul ((![3, 13] : Fin 2 → ℝ) i))
    (fun i x => hasDerivAt_const x _) 0).1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  convert h using 1
  norm_num

/-- Theorem 10, the second statement, for the same mechanisms: the derivative of the exponent is 25, the variance of 3 and 13. -/
theorem Example.parallel_applied_2 : HasDerivAt (fun x => ∑ i : Fin 2, exp ((![3, 13] : Fin 2 → ℝ) i * x)
    / (∑ j : Fin 2, exp ((![3, 13] : Fin 2 → ℝ) j * x)) * (![3, 13] : Fin 2 → ℝ) i) 25 0 := by
  have h := (parallel (f := fun (i : Fin 2) x => (![3, 13] : Fin 2 → ℝ) i * x)
    (n := fun i _ => (![3, 13] : Fin 2 → ℝ) i) (c := fun _ _ => 0)
    (fun i x => by simpa using (hasDerivAt_id x).const_mul ((![3, 13] : Fin 2 → ℝ) i))
    (fun i x => hasDerivAt_const x _) 0).2
  convert h using 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Theorem 11 at 140 MPa. Thermal activation with a strength of 20 MPa and `k = 3`: `n` is above 10. -/
theorem Example.heat_applied : ∃ n : ℝ, HasDerivAt (fun x => 3 * x + log (sinh (exp x / 20))) n (log 140) ∧ 10 < n := by
  refine ⟨_, (heat (k := 3) (s := 20) (x := log 140) (by norm_num)).1, ?_⟩
  have e : exp (log 140) / 20 = 7 := by rw [exp_log (by norm_num)]; norm_num
  simp only [e]
  have h : 0 < sinh 7 := sinh_pos_iff.2 (by norm_num)
  have : 7 < 7 * cosh 7 / sinh 7 := by
    rw [lt_div_iff₀ h]
    linarith [sinh_lt_cosh 7]
  linarith

end StressExponent
