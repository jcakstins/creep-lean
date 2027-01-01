module

public import Mathlib

/-!
# Stress exponent and activation energy

The stress exponent and the apparent activation energy of a rate that depends on stress over
strength (Theorem 2), the relation between them for one strength and for several (Theorems 3 and 4)
and for the bypass of obstacles by thermal activation (Theorem 5), and the temperature dependence of
the stress of equal rates of two creep laws (Theorem 6).
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponent

variable {K : Type*} [Fintype K]

/-- The derivative of the logarithm of an Arrhenius factor, `-Q/(c T)`, in the temperature. Here `c`
is the gas constant. -/
theorem inverse (Q : ℝ) {c T : ℝ} (hc : c ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T => -Q / (c * T)) (Q / (c * T ^ 2)) T := by
  have h := ((hasDerivAt_id T).const_mul c).fun_inv (mul_ne_zero hc hT)
  have e : Q / (c * T ^ 2) = -Q * (-(c * 1) / (c * T) ^ 2) := by field_simp
  rw [e]
  exact h.const_mul (-Q)

/-- The logarithm of the rate `D(T) σ^k F(σ/s₁(T), …)`. `x` is the logarithm of the stress, `d`
that of `D`, `s` those of the strengths, and `G` is `ln F` as a function of the logarithms. -/
def lnRate (k : ℝ) (d : ℝ → ℝ) (s : K → ℝ → ℝ) (G : (K → ℝ) → ℝ) (x T : ℝ) : ℝ :=
  d T + k * x + G (fun j => x - s j T)

/-- `β j` is the sensitivity of the rate to `σ/s_j`, the partial derivative of `G = ln F` at the
point `y`. -/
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

/-- **Theorem 2.** Apparent activation energy: that of `D` plus the sum of the sensitivities, each
multiplied by the `θ` of its strength, `θ = - Rg T² d(ln s)/dT`. -/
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

/-- The apparent exponent `n` and activation energy `Q` of a rate at the stress `exp x` and the
temperature `T`. `f` is the logarithm of the rate as a function of the logarithm of the stress and
of the temperature, and `Rg` is the gas constant. -/
structure Apparent (f : ℝ → ℝ → ℝ) (Rg x T n Q : ℝ) : Prop where
  /-- The exponent `n` is the derivative in the logarithm of the stress. -/
  stress : HasDerivAt (fun x => f x T) n x
  /-- The activation energy `Q` is `Rg T²` times the derivative in the temperature. -/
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
`(Q - QD)/(n - k)` lies between the smallest and the largest `θ` of the strengths with a positive
sensitivity. -/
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

/-- **Theorem 5.** Thermally activated bypass with the activation free energy `ŝ(T) v g(σ/ŝ(T))` and
the prefactor `exp a · exp (d T) σ^k`. The activation free energy divided by `Rg T` is determined by
the exponent and the apparent activation energy, for every `g`. -/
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

/-- `f` is the logarithm of a rate as a function of the logarithm of the stress and of the
temperature. It is differentiable at the point `p`, with the exponent `n` and the activation energy
`Q`. -/
def Has (f : ℝ × ℝ → ℝ) (Rg n Q : ℝ) (p : ℝ × ℝ) : Prop :=
  HasFDerivAt f (n • ContinuousLinearMap.fst ℝ ℝ ℝ
    + (Q / (Rg * p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p

/-- **Theorem 6.** Two creep laws with equal rates at the stress `exp (X T)`, for every temperature
near `T`. This stress has `θ = (Q₂ - Q₁)/(n₂ - n₁)`. -/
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

end StressExponent
