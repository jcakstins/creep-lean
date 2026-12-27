module

public import Part7.Hardening

/-!
# Steady loads and locked-in stresses

Between two changes of load a structure creeps under a steady load and a steady thermal strain. Any
stress that balances the load is then a trial of `P1`, so one elastic run is enough for a bound.
Stresses that no load balances, such as thermal and weld residual stresses, can do no more creep
work than the energy that they store, whatever the creep law. The metal may yield and harden: its
hardening is the internal strain `α` of `P1`, which stores the energy `‖α‖² / 2`.

| Part | Content |
|---|---|
| Q | bounds for steady loads and locked-in stresses, and all creep rates from one longer run |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace Part7

variable {ι U V W : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {B : Solid ι U V}

/-- **Q1 (any balanced stress bounds the harm under a steady load).** `σ'` is any stress that
balances the steady load `Q`, for example the stress at plastic collapse. The metal starts from the
stress `σ 0` and the hardening `α 0`. It creeps at the rate `r` in the band, and on its plastic flow
the stress less the stress of the hardening does no less work than `σ'` would. Then for every
material in the band the harm in the time `T` is at most `T` times the gap of `σ'` with no creep,
plus the energy of the stress `σ 0 - σ'` and that of the hardening at the start, over `k`. -/
theorem harm_le_of_balanced {Q : U →ₗ[ℝ] ℝ} {m : ι → V} {T k : ℝ} {u : ℝ → U}
    {σ c r a : ι → ℝ → V} {α b : ι → ℝ → W} {σ' : ι → V} {M : ι → Set (V × V)}
    {g : ι → V → V → ℝ} {Φ : ι → ℝ} (hT : 0 < T) (hk : 0 < k)
    (h : B.IsRun (fun _ => Q) (fun i _ => m i) T u σ c fun i t => r i t + a i t)
    (hα : ∀ i, ContinuousOn (α i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (α i) (b i t) (Ioi t) t)
    (hM : ∀ i, ∀ t ∈ Ioo 0 T, (σ i t, r i t) ∈ M i)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ' i - σ i t, a i t⟫_ℝ + ⟪α i t, b i t⟫_ℝ ≤ 0)
    (hσ' : B.Balances σ' Q)
    (hΦ : ∀ i, HarmGapLE (M i) (fun x y => k * g i x y) (σ' i) 0 (Φ i))
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * g i (σ i t) (r i t)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * g i (σ i t) (r i t) ≤
      (T * (∑ i, B.φ i * Φ i) +
        ((B.energy fun i => σ i 0 - σ' i) + ∑ i, B.φ i * ‖α i 0‖ ^ 2 / 2)) / k := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  -- the trial keeps the stress `σ'` and the shape of the structure at the start
  have h' : B.IsRun (fun _ => Q) (fun i _ => m i) T (fun _ => u 0) (fun i _ => σ' i)
      (fun i _ => c i 0 + B.S i (σ i 0 - σ' i)) fun _ _ => 0 + 0 :=
    { equil := fun _ _ => hσ'
      compat := fun i _ _ => by
        rw [← h.compat i 0 h0, map_sub]
        abel
      cont := fun _ => continuousOn_const
      rate := fun i t _ => by simpa using hasDerivWithinAt_const t (Ioi t) _ }
  have hρ : B.IsResidual (fun i => σ' i - σ i 0)
      fun i => c i 0 + B.S i (σ i 0 - σ' i) - c i 0 := by
    refine ⟨fun v => ?_, 0, fun i => by simp [map_sub]⟩
    have h1 := hσ' v
    have h2 := h.equil 0 h0 v
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib, h1, h2]
    simp
  have h1 := oneRun_damage_of_internal (M := fun i _ => M i) (g := fun i _ => g i)
    (Φ := fun i _ => Φ i) (z := fun _ _ => 0) (α' := fun _ _ => 0) (b' := fun _ _ => 0) hT.le hk h
    hα hb h' (fun _ => continuousOn_const) (fun _ t _ => hasDerivWithinAt_const t _ _) hM
    (fun i t ht => by simpa [inner_neg_left] using ha i t ht)
    (fun _ _ _ => by simp) hρ (fun i _ _ => hΦ i) (by simp) hg
  have h2 : B.energy (fun i => σ' i - σ i 0) = B.energy fun i => σ i 0 - σ' i := by
    simp only [Solid.energy]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← neg_sub (σ i 0) (σ' i), map_neg, inner_neg_neg]
  simpa [h2] using h1

/-- **Q2 (locked-in stresses can only do the creep work that they store).** No load acts, so the
stresses balance themselves, as thermal stresses and weld residual stresses do. Whatever the creep
law, from point to point and in time, the work of the stresses on the creep is at most the energy at
the start: the elastic energy, and that of the hardening `α 0` that the metal already has. No band
is needed. -/
theorem creepWork_le_of_lockedIn {m : ι → V} {T : ℝ} {u : ℝ → U} {σ c r a : ι → ℝ → V}
    {α b : ι → ℝ → W} (hT : 0 < T)
    (h : B.IsRun (fun _ => 0) (fun i _ => m i) T u σ c fun i t => r i t + a i t)
    (hα : ∀ i, ContinuousOn (α i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (α i) (b i t) (Ioi t) t)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪α i t, b i t⟫_ℝ ≤ ⟪σ i t, a i t⟫_ℝ)
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * ⟪σ i t, r i t⟫_ℝ) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * ⟪σ i t, r i t⟫_ℝ ≤
      (B.energy fun i => σ i 0) + ∑ i, B.φ i * ‖α i 0‖ ^ 2 / 2 := by
  have h1 := harm_le_of_balanced (σ' := fun _ => 0) (M := fun _ => univ)
    (g := fun _ x y => ⟪x, y⟫_ℝ) (Φ := fun _ => 0) hT one_pos h hα hb (fun _ _ _ => mem_univ _)
    (fun i t ht => by simpa [inner_neg_left] using ha i t ht) (fun v => by simp)
    (fun _ _ _ => by simp) hg
  simpa using h1

/-- **Q3 (the creep strain that locked-in stresses can do).** No load acts. At a point where the
stress works on the creep rate `r` with less than `S i` per unit of creep, the creep rate is at most
`f i`: a slow metal below the stress `S i`. The creep strains, weighted by `S i`, then add up to at
most the energy at the start plus the time spent below `S i`. With `S i` the same stress in a region
and zero outside, the mean creep strain of the region is at most the energy of the whole body, over
the volume of the region and that stress, plus the creep in the time `T` at that stress. The stress
may be chosen freely. -/
theorem creepStrain_le_of_lockedIn {m : ι → V} {T : ℝ} {u : ℝ → U} {σ c r a : ι → ℝ → V}
    {α b : ι → ℝ → W} {S f : ι → ℝ} (hT : 0 < T) (hS : ∀ i, 0 ≤ S i) (hf : ∀ i, 0 ≤ f i)
    (h : B.IsRun (fun _ => 0) (fun i _ => m i) T u σ c fun i t => r i t + a i t)
    (hα : ∀ i, ContinuousOn (α i) (Icc 0 T))
    (hb : ∀ i, ∀ t ∈ Ioo 0 T, HasDerivWithinAt (α i) (b i t) (Ioi t) t)
    (ha : ∀ i, ∀ t ∈ Ioo 0 T, ⟪α i t, b i t⟫_ℝ ≤ ⟪σ i t, a i t⟫_ℝ)
    (hr : ∀ i, ∀ t ∈ Ioo 0 T, 0 ≤ ⟪σ i t, r i t⟫_ℝ)
    (hslow : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ i t, r i t⟫_ℝ < S i * ‖r i t‖ → ‖r i t‖ ≤ f i)
    (hg : IntegrableOn (fun t => ∑ i, B.φ i * (S i * ‖r i t‖)) (Icc 0 T)) :
    ∫ t in 0..T, ∑ i, B.φ i * (S i * ‖r i t‖) ≤
      T * (∑ i, B.φ i * (S i * f i)) +
        ((B.energy fun i => σ i 0) + ∑ i, B.φ i * ‖α i 0‖ ^ 2 / 2) := by
  have h1 := harm_le_of_balanced (σ' := fun _ => 0)
    (M := fun i => {p | 0 ≤ ⟪p.1, p.2⟫_ℝ ∧ (⟪p.1, p.2⟫_ℝ < S i * ‖p.2‖ → ‖p.2‖ ≤ f i)})
    (g := fun i _ y => S i * ‖y‖) (Φ := fun i => S i * f i) hT one_pos h hα hb
    (fun i t ht => ⟨hr i t ht, hslow i t ht⟩)
    (fun i t ht => by simpa [inner_neg_left] using ha i t ht) (fun v => by simp)
    (fun i p hp => ?_) hg
  · simpa using h1
  · simp only [zero_sub, sub_zero, inner_neg_left, one_mul]
    rcases le_or_gt (S i * ‖p.2‖) ⟪p.1, p.2⟫_ℝ with h2 | h2
    · linarith [mul_nonneg (hS i) (hf i)]
    · linarith [hp.1, mul_le_mul_of_nonneg_left (hp.2 h2) (hS i)]

/-- **Q4 (every creep rate from one longer run).** The loads are steady. A metal that creeps `l`
times as fast at every stress goes through the same states `l` times as soon: its history is the
given one, read at the time `l t`. Yield does not disturb this, because plastic flow has no time
scale of its own. -/
theorem Solid.IsRun.faster {Q : U →ₗ[ℝ] ℝ} {m : ι → V} {T l : ℝ} (hl : 0 < l) {u : ℝ → U}
    {σ c r : ι → ℝ → V} (h : B.IsRun (fun _ => Q) (fun i _ => m i) (l * T) u σ c r) :
    B.IsRun (fun _ => Q) (fun i _ => m i) T (fun t => u (l * t)) (fun i t => σ i (l * t))
      (fun i t => c i (l * t)) fun i t => l • r i (l * t) := by
  have hI : ∀ t ∈ Icc 0 T, l * t ∈ Icc 0 (l * T) := fun t ht =>
    ⟨mul_nonneg hl.le ht.1, mul_le_mul_of_nonneg_left ht.2 hl.le⟩
  have hO : ∀ t ∈ Ioo 0 T, l * t ∈ Ioo 0 (l * T) := fun t ht =>
    ⟨mul_pos hl ht.1, mul_lt_mul_of_pos_left ht.2 hl⟩
  refine ⟨fun t ht => h.equil _ (hI t ht), fun i t ht => h.compat i _ (hI t ht),
    fun i => (h.cont i).comp (by fun_prop) hI, fun i t ht => ?_⟩
  have h1 : HasDerivWithinAt (fun z => l * z) l (Ioi t) t := by
    simpa using ((hasDerivAt_id t).const_mul l).hasDerivWithinAt
  exact (h.rate i _ (hO t ht)).scomp t h1 fun z hz => mul_lt_mul_of_pos_left hz hl

/-- The damage of the faster metal at the time `T` is the damage of the given one at the time
`l T`. `D` is the damage rate, in proportion to the creep rate at every stress. -/
theorem damage_faster (D : ℝ → ℝ) {T l : ℝ} (hl : l ≠ 0) :
    ∫ t in 0..T, l * D (l * t) = ∫ t in 0..l * T, D t := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hl]
  simp [hl]

end Part7
