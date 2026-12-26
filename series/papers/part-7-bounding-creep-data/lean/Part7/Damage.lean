module

public import Part7.Tensor

/-! # Creep damage by ductility exhaustion

Creep damage is the creep rate over the creep ductility, summed over time. The ductility may depend
on anything: the stress and its triaxiality, the creep rate, the temperature, the place, the time.
What an assessment knows is a value that it does not fall below. One run then bounds the damage of
any region of a structure, for every material in the band.

The metal may also yield. Plastic flow does at least as much work under the stress that causes it as
it would under any stress inside the yield surface. So it only takes energy out of the difference
between truth and trial, as long as the stresses of the trial stay below yield.

| Part | Content |
|---|---|
| M | one run bounds the damage by ductility exhaustion, also when the metal yields |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace Part7

variable {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {B : Solid ι U V}

/-- **M1 (one run bounds the damage by ductility exhaustion).** At point `i` the ductility `δ i t`
is at least `δmin i > 0`, and the damage grows at the rate `s * ‖r i t‖ / δ i t`: the equivalent
creep rate over the ductility, `s` being `√(2/3)` for tensors. The weights `w i ≥ 0` pick the region
and make the sum its mean damage. If the gap `Φ` of one trial run counts `k` times that harm with
the least ductility, the mean damage of the region is at most the total gap plus the energy of the
residual stress at the start of the trial, over `k`, in every material of the band. -/
theorem ductilityExhaustion_le {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k s : ℝ} {u u' : ℝ → U}
    {σ c r σ' c' r' : ι → ℝ → V} {M : ι → ℝ → Set (V × V)} {δ : ι → ℝ → ℝ} {δmin w : ι → ℝ}
    {Φ : ι → ℝ → ℝ} {ρ : ι → V} (hT : 0 ≤ T) (hk : 0 < k) (hs : 0 ≤ s) (hw : ∀ i, 0 ≤ w i)
    (hδ : ∀ i, 0 < δmin i) (hmin : ∀ i, ∀ t ∈ Ioo 0 T, δmin i ≤ δ i t)
    (h : B.IsHistory Q m T u σ c r) (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i t)
    (h' : B.IsRun Q m T u' σ' c' r') (hρ : B.IsResidual ρ fun i => c' i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun _ y => k * (w i * (s * ‖y‖ / δmin i))) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i * Φ i t) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * (w i * (s * ‖r i t‖ / δ i t))) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * (w i * (s * ‖r i t‖ / δ i t)) ≤
      ((∫ t in 0..T, ∑ i, B.φ i * Φ i t) + B.energy ρ) / k := by
  refine oneRun_damage (g := fun i t _ y => w i * (s * ‖y‖ / δ i t)) hT hk h hM h' hρ
    (fun i t ht p hp => ?_) hint hg
  have h1 : s * ‖p.2‖ / δ i t ≤ s * ‖p.2‖ / δmin i :=
    div_le_div_of_nonneg_left (mul_nonneg hs (norm_nonneg _)) (hδ i) (hmin i t ht)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hw i)) hk.le
  exact (add_le_add_right h2 _).trans (hΦ i t ht p hp)

/-- **M2 (plastic flow only helps).** Let the metal at `x` flow plastically at the rate `a`, without
a change of volume and in the direction of the deviator of `x`, and only if the size of that
deviator has reached the yield value `R`. A stress `σ` below yield does no more work on this flow
than `x` does. `R` is `√(2/3)` times the yield stress. The metal may be harder than `R`, or harden
as it flows. -/
theorem Tensor.inner_plastic_nonpos {σ x a : Tensor 3} {R : ℝ} (ha : trace a = 0)
    (hdir : ‖a‖ • dev x = ‖dev x‖ • a) (hyield : a = 0 ∨ R ≤ ‖dev x‖) (hσ : ‖dev σ‖ ≤ R) :
    ⟪σ - x, a⟫_ℝ ≤ 0 := by
  rcases hyield with rfl | h
  · simp
  · have h1 : ⟪dev x, a⟫_ℝ = ‖dev x‖ * ‖a‖ := inner_eq_norm_mul_iff_real.2 hdir
    rw [inner_sub_left, ← inner_dev (a := σ) ha, ← inner_dev (a := x) ha, h1]
    have h2 := real_inner_le_norm (dev σ) a
    nlinarith [norm_nonneg a, mul_le_mul_of_nonneg_right (hσ.trans h) (norm_nonneg a)]

/-- **M3 (one run bounds the creep damage of a metal that yields).** The inelastic strain rate `r`
of the true material is a creep rate `q`, which lies in the band with the stress, and a plastic rate
`a`. If the stress of the trial does no more work on the plastic flow than the true stress (`M2`),
the bound of `M1` holds for the damage of the creep strain, with the same gap. Nothing more has to
be known of the plastic flow. -/
theorem ductilityExhaustion_le_of_plastic {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {T k s : ℝ}
    {u u' : ℝ → U} {σ c q a σ' c' r' : ι → ℝ → V} {M : ι → ℝ → Set (V × V)} {δ : ι → ℝ → ℝ}
    {δmin w : ι → ℝ} {Φ : ι → ℝ → ℝ} {ρ : ι → V} (hT : 0 ≤ T) (hk : 0 < k) (hs : 0 ≤ s)
    (hw : ∀ i, 0 ≤ w i) (hδ : ∀ i, 0 < δmin i) (hmin : ∀ i, ∀ t ∈ Ioo 0 T, δmin i ≤ δ i t)
    (h : B.IsHistory Q m T u σ c fun i t => q i t + a i t)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, q i t) ∈ M i t)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ' i t - σ i t, a i t⟫_ℝ ≤ 0)
    (h' : B.IsRun Q m T u' σ' c' r') (hρ : B.IsResidual ρ fun i => c' i 0)
    (hΦ : ∀ i, ∀ t ∈ Ioo 0 T,
      HarmGapLE (M i t) (fun _ y => k * (w i * (s * ‖y‖ / δmin i))) (σ' i t) (r' i t) (Φ i t))
    (hint : IntegrableOn (fun t => ∑ i, B.φ i * Φ i t) (Icc 0 T))
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * (w i * (s * ‖q i t‖ / δ i t))) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * (w i * (s * ‖q i t‖ / δ i t)) ≤
      ((∫ t in 0..T, ∑ i, B.φ i * Φ i t) + B.energy ρ) / k := by
  refine oneRun_damage (M := fun i t => {(σ i t, q i t + a i t)})
    (g := fun i t _ _ => w i * (s * ‖q i t‖ / δ i t)) hT hk h (fun _ _ _ => rfl) h' hρ
    (fun i t ht p hp => ?_) hint hg
  rw [mem_singleton_iff.1 hp]
  have h1 : s * ‖q i t‖ / δ i t ≤ s * ‖q i t‖ / δmin i :=
    div_le_div_of_nonneg_left (mul_nonneg hs (norm_nonneg _)) (hδ i) (hmin i t ht)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hw i)) hk.le
  have h3 := hΦ i t ht _ (hM i t ht)
  have h4 := ha i t ht
  simp only [inner_sub_right, inner_add_right] at h3 h4 ⊢
  linarith

end Part7
