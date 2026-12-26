module

public import Part7.OneRun

/-! # Creep damage by ductility exhaustion

Creep damage is the creep rate over the creep ductility, summed over time. The ductility may depend
on anything: the stress and its triaxiality, the creep rate, the temperature, the place, the time.
What an assessment knows is a value that it does not fall below. One run then bounds the damage of
any region of a structure, for every material in the band.

| Part | Content |
|---|---|
| M | one run bounds the damage by ductility exhaustion |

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

end Part7
