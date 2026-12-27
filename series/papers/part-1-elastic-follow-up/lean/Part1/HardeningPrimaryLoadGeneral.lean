module

public import Part1.HardeningPrimaryLoad
public import Part1.HardeningTwoStage

/-!
# Topic 1, Part G (continued) — primary load and strain hardening, without a separable law

`G8` and `G9` are for a creep law `a(σ)/c(e)`. The law of practice, the larger of a primary and a
secondary rate, is not of that form. `G12` and `G12a` replace separability by what the proof
needs: the creep rate and its excess over the rate at the stress of the primary load both fall,
or stay, as creep strain accumulates. `G12b` says that the law of practice has these properties.

The dwells are compared at equal creep strain, not at equal time. `θ(t)` is the time at which
dwell 2 has the creep strain that dwell 1 has at `t`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Part1

/-- **Inverting a creep strain.** A continuous, strictly increasing `ε` on `[0, T]` with
`ε 0 = 0` has a continuous, strictly increasing inverse. Where `ε` has a positive right
derivative, so has the inverse. -/
theorem exists_strain_inverse {ε ε' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h0 : ε 0 = 0)
    (hc : ContinuousOn ε (Icc 0 T)) (hm : StrictMonoOn ε (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivWithinAt ε (ε' t) (Ici t) t) (hp : ∀ t ∈ Ioo 0 T, 0 < ε' t) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ t ∈ Icc 0 T, θ (ε t) = t) ∧
      ∀ t ∈ Ioo 0 T, HasDerivWithinAt θ (1 / ε' t) (Ici (ε t)) (ε t) := by
  -- continued with slope 1 on both sides
  set H : ℝ → ℝ := fun t => ε (projIcc 0 T hT t) + (t - projIcc 0 T hT t) with hH
  have hHval : ∀ t ∈ Icc 0 T, H t = ε t := by
    intro t ht
    simp only [hH, projIcc_of_mem hT ht, sub_self, add_zero]
  have hHc : Continuous H := by
    have h1 : Continuous fun t => ε (projIcc 0 T hT t) :=
      hc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
        fun t => (projIcc 0 T hT t).property
    exact h1.add (continuous_id.sub (continuous_subtypeVal.comp continuous_projIcc))
  have hHm : StrictMono H := by
    intro x y hxy
    have h1 : projIcc 0 T hT x ≤ projIcc 0 T hT y := monotone_projIcc hT hxy.le
    have h2 : (projIcc 0 T hT y : ℝ) - projIcc 0 T hT x ≤ y - x := by
      simp only [coe_projIcc]
      rcases le_total T x with a | a <;> rcases le_total T y with b | b <;>
        rcases le_total 0 (min T x) with c | c <;> rcases le_total 0 (min T y) with d | d <;>
        simp_all <;> linarith
    rcases h1.eq_or_lt with h3 | h3
    · simp only [hH, h3]
      linarith
    · have h4 := hm (projIcc 0 T hT x).property (projIcc 0 T hT y).property h3
      simp only [hH]
      linarith
  have hHs : Function.Surjective H := by
    apply hHc.surjective
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop (ε T - T) tendsto_id)
      filter_upwards [eventually_ge_atTop T] with t ht
      simp only [hH, projIcc_of_right_le hT ht, id]
      linarith
    · refine tendsto_atBot_mono' atBot ?_ tendsto_id
      filter_upwards [eventually_le_atBot 0] with t ht
      simp only [hH, projIcc_of_le_left hT ht, h0, id]
      linarith
  set e := hHm.orderIsoOfSurjective H hHs with he
  have heH : ∀ t, e t = H t := fun t => rfl
  refine ⟨e.symm, e.symm.continuous, e.symm.strictMono, ?_, ?_⟩
  · intro t ht
    rw [← hHval t ht, ← heH, e.symm_apply_apply]
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hst : e.symm (ε t) = t := by rw [← hHval t ht', ← heH, e.symm_apply_apply]
    have hHd : HasDerivWithinAt H (ε' t) (Ici t) t := by
      refine (hd t ht).congr_of_eventuallyEq ?_ (hHval t ht')
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hs
      exact hHval s (Ioo_subset_Icc_self hs)
    -- slope of the inverse
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have h1 : Tendsto e.symm (𝓝[Ici (ε t) \ {ε t}] (ε t)) (𝓝[Ici t \ {t}] t) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have := e.symm.continuous.tendsto (ε t)
        rw [hst] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have h2 : ε t < y := lt_of_le_of_ne hy.1 (Ne.symm hy.2)
        have h3 : t < e.symm y := by
          rw [← hst]
          exact e.symm.strictMono h2
        exact ⟨h3.le, h3.ne'⟩
    have h4 := ((hasDerivWithinAt_iff_tendsto_slope.mp hHd).comp h1).inv₀ (hp t ht).ne'
    rw [one_div]
    refine h4.congr fun y => ?_
    simp only [Function.comp, slope_def_field, hst, inv_div]
    rw [← heH (e.symm y), e.apply_symm_apply, hHval t ht']

section

variable {E Z₁ Z₂ σss σ₀ ε₀ T : ℝ} {F : ℝ → ℝ → ℝ} {σ₁ σ₂ ε₁ ε₂ : ℝ → ℝ}

/-- The stress of a dwell with primary load never rises and never falls below that of the
primary load, for a creep rate that is non-decreasing in stress. -/
theorem shFloor_general_bounds {E Z : ℝ} {σ ε : ℝ → ℝ} (hg : 0 < E / Z) (hss : σss ≤ σ₀)
    (hFσ : ∀ e, ε₀ < e → Monotone fun s => F s e)
    (h : IsSHFloorDwell E Z F σss σ₀ ε₀ T σ ε) :
    (∀ t ∈ Icc 0 T, σss ≤ σ t) ∧ AntitoneOn σ (Icc 0 T) := by
  have hlow : ∀ t ∈ Icc 0 T, σss ≤ σ t := by
    apply comparison_open (u' := fun _ => 0) continuousOn_const
      (fun t _ => hasDerivWithinAt_const _ _ _) h.cont_stress h.deriv_stress
      (h.init_stress ▸ hss)
    intro t ht hlt
    have h1 : ε₀ < ε₀ + ε t := by linarith [h.pos t ⟨ht.1, ht.2.le⟩]
    have h2 := hFσ _ h1 hlt.le
    have h3 := mul_nonneg hg.le (sub_nonneg.mpr h2)
    simp only at h3
    linarith
  refine ⟨hlow, fun x hx y hy hxy => ?_⟩
  refine comparison_open (a := x) (b := y) (v := fun _ => σ x) (v' := fun _ => 0)
    (h.cont_stress.mono (Icc_subset_Icc hx.1 hy.2))
    (fun t ht => h.deriv_stress t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩) continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) le_rfl ?_ y ⟨hxy, le_rfl⟩
  intro t ht _
  have ht' : t ∈ Ioo 0 T := ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩
  have h1 : ε₀ < ε₀ + ε t := by linarith [h.pos t ⟨ht'.1, ht'.2.le⟩]
  have h2 := hFσ _ h1 (hlow t ⟨ht'.1.le, ht'.2.le⟩)
  have h3 := mul_nonneg hg.le (sub_nonneg.mpr h2)
  simp only at h3
  linarith

/-- The creep strain of a dwell with a positive creep rate rises strictly. -/
theorem shFloor_general_strictMono {E Z : ℝ} {σ ε : ℝ → ℝ}
    (h : IsSHFloorDwell E Z F σss σ₀ ε₀ T σ ε)
    (hr : ∀ t ∈ Ioo 0 T, 0 < F (σ t) (ε₀ + ε t)) : StrictMonoOn ε (Icc 0 T) := by
  have hmono : MonotoneOn ε (Icc 0 T) := by
    intro x hx y hy hxy
    exact comparison_open (a := x) (b := y) (u := fun _ => ε x) (u' := fun _ => 0)
      continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
      (h.cont_strain.mono (Icc_subset_Icc hx.1 hy.2))
      (fun t ht => h.deriv_strain t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩) le_rfl
      (fun t ht _ => (hr t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩).le) y ⟨hxy, le_rfl⟩
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hmono hx hy hxy.le) fun heq => ?_
  -- a constant strain would have a zero right derivative
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hxy
  have ht' : t ∈ Ioo 0 T := ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩
  have hconst : HasDerivWithinAt ε 0 (Ici t) t := by
    refine (hasDerivWithinAt_const t (Ici t) (ε x)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hs
      have hs' : s ∈ Icc 0 T := ⟨hx.1.trans hs.1.le, hs.2.le.trans hy.2⟩
      exact le_antisymm (heq ▸ hmono hs' hy hs.2.le) (hmono hx hs' hs.1.le)
    · have hs' := Ioo_subset_Icc_self ht'
      exact le_antisymm (heq ▸ hmono hs' hy ht.2.le) (hmono hx hs' ht.1.le)
  have := (uniqueDiffWithinAt_Ici t).eq_deriv _ (h.deriv_strain t ht') hconst
  exact (hr t ht').ne' this

/-- What `G12` asks of the creep law: non-decreasing in stress, positive from the stress of the
primary load on, and, with its excess over the rate at that stress, non-increasing in creep
strain. -/
structure FloorLaw (F : ℝ → ℝ → ℝ) (σss ε₀ : ℝ) : Prop where
  mono : ∀ e, ε₀ < e → Monotone fun s => F s e
  pos : ∀ e, ε₀ < e → 0 < F σss e
  anti : ∀ s, σss ≤ s → AntitoneOn (F s) (Ioi ε₀)
  excess_anti : ∀ s, σss ≤ s → AntitoneOn (fun e => F s e - F σss e) (Ioi ε₀)

/-- **G12c (a separable law).** A creep rate `a(σ)/c(e)`, with `a` continuous, non-decreasing and
positive at the stress of the primary load, and `c` continuous, positive and non-decreasing, has the
properties that `G12` asks for, and is continuous as `G12a` asks. -/
theorem separable_floorLaw {a c : ℝ → ℝ} (ha : Monotone a) (hac : Continuous a)
    (hass : 0 < a σss) (hc : ∀ e, ε₀ < e → 0 < c e) (hcm : MonotoneOn c (Ioi ε₀))
    (hcc : ContinuousOn c (Ioi ε₀)) :
    FloorLaw (fun s e => a s / c e) σss ε₀ ∧
      ContinuousOn (fun q : ℝ × ℝ => a q.1 / c q.2) (Ici σss ×ˢ Ioi ε₀) := by
  refine ⟨⟨fun e he x y hxy => div_le_div_of_nonneg_right (ha hxy) (hc e he).le,
    fun e he => div_pos hass (hc e he), fun s hs x hx y hy hxy =>
      div_le_div_of_nonneg_left (hass.le.trans (ha hs)) (hc x hx) (hcm hx hy hxy), ?_⟩, ?_⟩
  · intro s hs x hx y hy hxy
    simp only [← sub_div]
    exact div_le_div_of_nonneg_left (sub_nonneg.2 (ha hs)) (hc x hx) (hcm hx hy hxy)
  · exact (hac.comp continuous_fst).continuousOn.div
      (hcc.comp continuousOn_snd fun q hq => hq.2) fun q hq => (hc q.2 hq.2).ne'

/-- Dwell 2 read at the creep strain of dwell 1: as long as dwell 2 reaches that strain, it has
the higher stress there. -/
theorem shFloor_stress_le_at_strain (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hss : σss ≤ σ₀)
    (hF : FloorLaw F σss ε₀) (h₁ : IsSHFloorDwell E Z₁ F σss σ₀ ε₀ T σ₁ ε₁)
    (h₂ : IsSHFloorDwell E Z₂ F σss σ₀ ε₀ T σ₂ ε₂) {θ : ℝ → ℝ} (hθc : Continuous θ)
    (hθm : StrictMono θ) (hθ : ∀ t ∈ Icc 0 T, θ (ε₂ t) = t)
    (hθd : ∀ t ∈ Ioo 0 T, HasDerivWithinAt θ (1 / F (σ₂ t) (ε₀ + ε₂ t)) (Ici (ε₂ t)) (ε₂ t))
    {b : ℝ} (hbT : b ≤ T) (hb : ∀ t ∈ Icc 0 b, ε₁ t ≤ ε₂ T) (hT : 0 ≤ T) :
    (∀ t ∈ Ioo 0 b, θ (ε₁ t) ∈ Ioo 0 T ∧ ε₂ (θ (ε₁ t)) = ε₁ t ∧
      HasDerivWithinAt (fun t => θ (ε₁ t))
        (F (σ₁ t) (ε₀ + ε₁ t) / F (σ₂ (θ (ε₁ t))) (ε₀ + ε₁ t)) (Ici t) t) ∧
    ∀ t ∈ Icc 0 b, σ₁ t ≤ σ₂ (θ (ε₁ t)) := by
  have hg₁ : 0 < E / Z₁ := div_pos hE hZ₁
  have hg₂ : 0 < E / Z₂ := div_pos hE (hZ₁.trans_le hZ)
  have hgg : E / Z₂ ≤ E / Z₁ := div_le_div_of_nonneg_left hE.le hZ₁ hZ
  obtain ⟨hlow₁, -⟩ := shFloor_general_bounds hg₁ hss hF.mono h₁
  obtain ⟨hlow₂, -⟩ := shFloor_general_bounds hg₂ hss hF.mono h₂
  have hr₁ : ∀ t ∈ Ioo 0 T, 0 < F (σ₁ t) (ε₀ + ε₁ t) := fun t ht => by
    have he : ε₀ < ε₀ + ε₁ t := by linarith [h₁.pos t ⟨ht.1, ht.2.le⟩]
    exact (hF.pos _ he).trans_le (hF.mono _ he (hlow₁ t (Ioo_subset_Icc_self ht)))
  have hsm₁ := shFloor_general_strictMono h₁ hr₁
  have hθ0 : θ 0 = 0 := by
    have := hθ 0 ⟨le_rfl, hT⟩
    rwa [h₂.init_strain] at this
  have hθmem : ∀ t ∈ Icc 0 b, θ (ε₁ t) ∈ Icc 0 T := by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hbT⟩
    constructor
    · rw [← hθ0]
      apply hθm.monotone
      rw [← h₁.init_strain]
      exact hsm₁.monotoneOn ⟨le_rfl, hT⟩ ht' ht.1
    · rw [← hθ T ⟨hT, le_rfl⟩]
      exact hθm.monotone (hb t ht)
  have hback : ∀ t ∈ Icc 0 b, ε₂ (θ (ε₁ t)) = ε₁ t := fun t ht =>
    hθm.injective (hθ _ (hθmem t ht))
  have hin : ∀ t ∈ Ioo 0 b, θ (ε₁ t) ∈ Ioo 0 T := by
    intro t ht
    have hbI : b ∈ Icc 0 T := ⟨ht.1.le.trans ht.2.le, hbT⟩
    have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hbT⟩
    refine ⟨?_, ?_⟩
    · rw [← hθ0]
      exact hθm (h₁.pos t ⟨ht.1, htI.2⟩)
    · rw [← hθ T ⟨hT, le_rfl⟩]
      exact hθm ((hsm₁ htI hbI ht.2).trans_le (hb b ⟨hbI.1, le_rfl⟩))
  have hθ₁d : ∀ t ∈ Ioo 0 b, HasDerivWithinAt (fun t => θ (ε₁ t))
      (F (σ₁ t) (ε₀ + ε₁ t) / F (σ₂ (θ (ε₁ t))) (ε₀ + ε₁ t)) (Ici t) t := by
    intro t ht
    have ht' : t ∈ Icc 0 b := Ioo_subset_Icc_self ht
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le hbT⟩
    have h1 := hθd _ (hin t ht)
    rw [hback t ht'] at h1
    have hmap : MapsTo ε₁ (Ici t ∩ Icc 0 T) (Ici (ε₁ t)) := fun s hs =>
      hsm₁.monotoneOn (Ioo_subset_Icc_self htT) hs.2 hs.1
    have hnear : Icc 0 T ∈ 𝓝[Ici t] t :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds htT.1 htT.2)
    have h2 := (h1.comp t ((h₁.deriv_strain t htT).mono inter_subset_left) hmap)
    have h3 := h2.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnear)
    refine h3.congr_deriv ?_
    ring
  refine ⟨fun t ht => ⟨hin t ht, hback t (Ioo_subset_Icc_self ht), hθ₁d t ht⟩, ?_⟩
  have hc₁ : ContinuousOn (fun t => θ (ε₁ t)) (Icc 0 b) :=
    hθc.comp_continuousOn (h₁.cont_strain.mono (Icc_subset_Icc_right hbT))
  refine comparison_open (h₁.cont_stress.mono (Icc_subset_Icc_right hbT))
    (fun t ht => h₁.deriv_stress t ⟨ht.1, ht.2.trans_le hbT⟩)
    (v' := fun t => -(E / Z₂) * (F (σ₂ (θ (ε₁ t))) (ε₀ + ε₁ t) - F σss (ε₀ + ε₁ t)) *
      (F (σ₁ t) (ε₀ + ε₁ t) / F (σ₂ (θ (ε₁ t))) (ε₀ + ε₁ t)))
    (h₂.cont_stress.comp hc₁ hθmem) (fun t ht => ?_) ?_ ?_
  · have h1 := h₂.deriv_stress _ (hin t ht)
    rw [hback t (Ioo_subset_Icc_self ht)] at h1
    have hmap : MapsTo (fun t => θ (ε₁ t)) (Ici t ∩ Icc 0 T) (Ici (θ (ε₁ t))) := fun s hs =>
      hθm.monotone (hsm₁.monotoneOn ⟨ht.1.le, ht.2.le.trans hbT⟩ hs.2 hs.1)
    have hnear : Icc 0 T ∈ 𝓝[Ici t] t :=
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hbT))
    have h2 := (h1.comp t ((hθ₁d t ht).mono inter_subset_left) hmap)
    exact h2.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnear)
  · simp only [h₁.init_stress, h₁.init_strain, hθ0, h₂.init_stress, le_refl]
  · intro t ht hlt
    have ht' := Ioo_subset_Icc_self ht
    have he : ε₀ < ε₀ + ε₁ t := by linarith [h₁.pos t ⟨ht.1, ht.2.le.trans hbT⟩]
    have hp := hF.pos _ he
    have q2 := hF.mono _ he (hlow₂ _ (hθmem t ht'))
    have q12 := hF.mono _ he hlt.le
    simp only at q2 q12
    set r₁ := F (σ₁ t) (ε₀ + ε₁ t)
    set r₂ := F (σ₂ (θ (ε₁ t))) (ε₀ + ε₁ t)
    set r₀ := F σss (ε₀ + ε₁ t)
    have p2 : 0 < r₂ := hp.trans_le q2
    have p1 : 0 < r₁ := p2.trans_le q12
    have k1 : (r₂ - r₀) * (r₁ / r₂) ≤ r₁ - r₀ := by
      rw [← mul_div_assoc, div_le_iff₀ p2]
      nlinarith
    have k0 : 0 ≤ (r₂ - r₀) * (r₁ / r₂) := mul_nonneg (by linarith) (div_pos p1 p2).le
    have k2 := mul_le_mul hgg k1 k0 hg₁.le
    linarith

/-- **G12 (primary load and strain hardening, a law that need not be separable).** Let the creep
rate `F(σ, e)` be non-decreasing in stress and positive from the stress of the primary load on,
and let the rate and its excess over the rate at that stress be non-increasing in creep strain.
The creep strain and the stress are then at every instant non-decreasing in `Z`. -/
theorem shFloor_general_mono_Z (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hss : σss ≤ σ₀)
    (hF : FloorLaw F σss ε₀) (h₁ : IsSHFloorDwell E Z₁ F σss σ₀ ε₀ T σ₁ ε₁)
    (h₂ : IsSHFloorDwell E Z₂ F σss σ₀ ε₀ T σ₂ ε₂) :
    (∀ t ∈ Icc 0 T, ε₁ t ≤ ε₂ t) ∧ ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t := by
  rcases lt_or_ge T 0 with hT | hT
  · exact ⟨fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hT),
      fun t ht => absurd (ht.1.trans ht.2) (not_le.mpr hT)⟩
  have hg₁ : 0 < E / Z₁ := div_pos hE hZ₁
  have hg₂ : 0 < E / Z₂ := div_pos hE (hZ₁.trans_le hZ)
  have hgg : E / Z₂ ≤ E / Z₁ := div_le_div_of_nonneg_left hE.le hZ₁ hZ
  obtain ⟨hlow₁, -⟩ := shFloor_general_bounds hg₁ hss hF.mono h₁
  obtain ⟨hlow₂, hanti₂⟩ := shFloor_general_bounds hg₂ hss hF.mono h₂
  have hrate : ∀ {σ ε : ℝ → ℝ} {Z : ℝ}, IsSHFloorDwell E Z F σss σ₀ ε₀ T σ ε →
      (∀ t ∈ Icc 0 T, σss ≤ σ t) → ∀ t ∈ Ioo 0 T, 0 < F (σ t) (ε₀ + ε t) := by
    intro σ ε Z h hlow t ht
    have he : ε₀ < ε₀ + ε t := by linarith [h.pos t ⟨ht.1, ht.2.le⟩]
    exact (hF.pos _ he).trans_le (hF.mono _ he (hlow t (Ioo_subset_Icc_self ht)))
  have hsm₁ := shFloor_general_strictMono h₁ (hrate h₁ hlow₁)
  have hsm₂ := shFloor_general_strictMono h₂ (hrate h₂ hlow₂)
  obtain ⟨θ, hθc, hθm, hθ, hθd⟩ := exists_strain_inverse hT h₂.init_strain h₂.cont_strain hsm₂
    h₂.deriv_strain (hrate h₂ hlow₂)
  -- the strains are ordered as long as dwell 2 reaches the strain of dwell 1
  have hord : ∀ b, 0 ≤ b → b ≤ T → (∀ t ∈ Icc 0 b, ε₁ t ≤ ε₂ T) →
      ∀ t ∈ Icc 0 b, ε₁ t ≤ ε₂ t := by
    intro b _ hbT hb
    obtain ⟨hin, hs⟩ := shFloor_stress_le_at_strain hE hZ₁ hZ hss hF h₁ h₂ hθc hθm hθ hθd hbT hb hT
    refine comparison_open (h₁.cont_strain.mono (Icc_subset_Icc_right hbT))
      (fun t ht => h₁.deriv_strain t ⟨ht.1, ht.2.trans_le hbT⟩)
      (h₂.cont_strain.mono (Icc_subset_Icc_right hbT))
      (fun t ht => h₂.deriv_strain t ⟨ht.1, ht.2.trans_le hbT⟩)
      (by rw [h₁.init_strain, h₂.init_strain]) ?_
    intro t ht hlt
    have ht' := Ioo_subset_Icc_self ht
    have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hbT⟩
    have hlate : t ≤ θ (ε₁ t) := by
      have := hθm hlt
      rw [hθ t htT] at this
      exact this.le
    have h3 : σ₁ t ≤ σ₂ t :=
      (hs t ht').trans (hanti₂ htT (Ioo_subset_Icc_self (hin t ht).1) hlate)
    have e₁ : ε₀ < ε₀ + ε₁ t := by linarith [h₁.pos t ⟨ht.1, htT.2⟩]
    have e₂ : ε₀ < ε₀ + ε₂ t := by linarith [h₂.pos t ⟨ht.1, htT.2⟩]
    exact (hF.mono _ e₁ h3).trans (hF.anti _ (hlow₂ t htT) e₂ e₁ (by linarith))
  have hreach : ∀ t ∈ Icc 0 T, ε₁ t ≤ ε₂ T := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s, hs, hlt⟩ := hcon
    have h0 : ε₁ 0 ≤ ε₂ T := by
      rw [h₁.init_strain, ← h₂.init_strain]
      exact hsm₂.monotoneOn ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    obtain ⟨b, hb, hbe⟩ := intermediate_value_Icc hs.1
      (h₁.cont_strain.mono (Icc_subset_Icc_right hs.2)) ⟨h0, hlt.le⟩
    have hbT : b ∈ Icc 0 T := ⟨hb.1, hb.2.trans hs.2⟩
    have h1 := hord b hb.1 hbT.2 (fun t ht => hbe ▸
      hsm₁.monotoneOn ⟨ht.1, ht.2.trans hbT.2⟩ hbT ht.2) b ⟨hb.1, le_rfl⟩
    have hbs : b < s := lt_of_le_of_ne hb.2 fun h => by
      rw [h] at hbe
      linarith
    have h2 := hsm₂ hbT ⟨hT, le_rfl⟩ (hbs.trans_le hs.2)
    linarith
  have hstrain := hord T hT le_rfl hreach
  refine ⟨hstrain, ?_⟩
  refine comparison_open h₁.cont_stress h₁.deriv_stress h₂.cont_stress h₂.deriv_stress
    (by rw [h₁.init_stress, h₂.init_stress]) ?_
  intro t ht hlt
  have ht' := Ioo_subset_Icc_self ht
  have e₁ : ε₀ < ε₀ + ε₁ t := by linarith [h₁.pos t ⟨ht.1, ht.2.le⟩]
  have e₂ : ε₀ < ε₀ + ε₂ t := by linarith [h₂.pos t ⟨ht.1, ht.2.le⟩]
  have k1 := hF.excess_anti _ (hlow₂ t ht') e₁ e₂ (by linarith [hstrain t ht'])
  have k2 := hF.mono _ e₁ hlt.le
  have k0 := hF.mono _ e₂ (hlow₂ t ht')
  simp only at k0 k1 k2
  have k3 := mul_le_mul hgg (k1.trans (sub_le_sub_right k2 _)) (sub_nonneg.mpr k0) hg₁.le
  linarith

/-- **G12a (the same: ductility a function of stress only).** For the creep laws of `G12`, also
continuous, and a damage per unit creep strain `g = 1/ε_f` that is continuous, non-negative and
non-decreasing in stress between the stress of the primary load and the start stress, the damage
per dwell is non-decreasing in `Z`. -/
theorem shFloor_general_damage_mono_Z (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hss : σss ≤ σ₀)
    (hT : 0 ≤ T) (hF : FloorLaw F σss ε₀)
    (hFc : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Ici σss ×ˢ Ioi ε₀)) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Icc σss σ₀)) (hgc : ContinuousOn g (Icc σss σ₀)) (hg0 : 0 ≤ g σss)
    (h₁ : IsSHFloorDwell E Z₁ F σss σ₀ ε₀ T σ₁ ε₁)
    (h₂ : IsSHFloorDwell E Z₂ F σss σ₀ ε₀ T σ₂ ε₂) :
    ∫ t in (0 : ℝ)..T, g (σ₁ t) * F (σ₁ t) (ε₀ + ε₁ t)
      ≤ ∫ t in (0 : ℝ)..T, g (σ₂ t) * F (σ₂ t) (ε₀ + ε₂ t) := by
  have hg₁ : 0 < E / Z₁ := div_pos hE hZ₁
  have hg₂ : 0 < E / Z₂ := div_pos hE (hZ₁.trans_le hZ)
  obtain ⟨hstrain, -⟩ := shFloor_general_mono_Z hE hZ₁ hZ hss hF h₁ h₂
  -- each damage history: finite, with the damage rate as its right derivative
  have hist : ∀ {σ ε : ℝ → ℝ} {Z : ℝ}, 0 < E / Z → IsSHFloorDwell E Z F σss σ₀ ε₀ T σ ε →
      (∀ t ∈ Icc 0 T, σ t ∈ Icc σss σ₀) ∧ (∀ t ∈ Ioo 0 T, 0 < F (σ t) (ε₀ + ε t)) ∧
      ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, g (σ u) * F (σ u) (ε₀ + ε u)) (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivWithinAt (fun t => ∫ u in (0 : ℝ)..t, g (σ u) * F (σ u) (ε₀ + ε u))
        (g (σ t) * F (σ t) (ε₀ + ε t)) (Ici t) t) ∧
      ∀ x ∈ Icc 0 T, IntervalIntegrable (fun u => g (σ u) * F (σ u) (ε₀ + ε u)) volume x T := by
    intro σ ε Z hgZ h
    obtain ⟨hlow, hanti⟩ := shFloor_general_bounds hgZ hss hF.mono h
    have hmem : ∀ t ∈ Icc 0 T, σ t ∈ Icc σss σ₀ := fun t ht =>
      ⟨hlow t ht, h.init_stress ▸ hanti ⟨le_rfl, hT⟩ ht ht.1⟩
    have hr : ∀ t ∈ Ioo 0 T, 0 < F (σ t) (ε₀ + ε t) := fun t ht => by
      have he : ε₀ < ε₀ + ε t := by linarith [h.pos t ⟨ht.1, ht.2.le⟩]
      exact (hF.pos _ he).trans_le (hF.mono _ he (hlow t (Ioo_subset_Icc_self ht)))
    have hrc : ContinuousOn (fun t => F (σ t) (ε₀ + ε t)) (Ioc 0 T) :=
      hFc.comp ((h.cont_stress.mono Ioc_subset_Icc_self).prodMk
        (continuousOn_const.add (h.cont_strain.mono Ioc_subset_Icc_self)))
        fun t ht => ⟨hlow t (Ioc_subset_Icc_self ht), by
          have := h.pos t ht
          simp only [mem_Ioi, Pi.add_apply]
          linarith⟩
    have hgσ : ContinuousOn (fun t => g (σ t)) (Icc 0 T) := hgc.comp h.cont_stress hmem
    have hrint : IntegrableOn (fun t => F (σ t) (ε₀ + ε t)) (Ioc 0 T) volume :=
      intervalIntegral.integrableOn_deriv_right_of_nonneg h.cont_strain
        (fun x hx => (h.deriv_strain x hx).mono Ioi_subset_Ici_self) (fun x hx => (hr x hx).le)
    have hint : IntegrableOn (fun u => g (σ u) * F (σ u) (ε₀ + ε u)) (Ioc 0 T) volume := by
      refine Integrable.bdd_mul (c := g σ₀) hrint
        ((hgσ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      have hm := hmem t (Ioc_subset_Icc_self ht)
      rw [Real.norm_of_nonneg (hg0.trans (hg ⟨le_rfl, hss⟩ hm hm.1))]
      exact hg hm ⟨hss, le_rfl⟩ hm.2
    have hii : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, IntervalIntegrable
        (fun u => g (σ u) * F (σ u) (ε₀ + ε u)) volume x y := fun x hx y hy =>
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint).mono_set (by
        rw [uIcc_of_le hT]
        exact uIcc_subset_Icc hx hy)
    refine ⟨hmem, hr, ?_, ?_, fun x hx => hii x hx T ⟨hT, le_rfl⟩⟩
    · have := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
        (f := fun u => g (σ u) * F (σ u) (ε₀ + ε u)) (μ := volume) (by
          rw [uIcc_of_le hT]
          exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hint)
      rwa [uIcc_of_le hT] at this
    · intro t ht
      have hc : ContinuousOn (fun u => g (σ u) * F (σ u) (ε₀ + ε u)) (Ioo 0 T) :=
        (hgσ.mono Ioo_subset_Icc_self).mul (hrc.mono Ioo_subset_Ioc_self)
      exact (intervalIntegral.integral_hasDerivAt_right (hii 0 ⟨le_rfl, hT⟩ t
        (Ioo_subset_Icc_self ht)) (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hc.continuousAt (isOpen_Ioo.mem_nhds ht))).hasDerivWithinAt
  obtain ⟨hmem₁, hr₁, hQ₁c, hQ₁d, -⟩ := hist hg₁ h₁
  obtain ⟨hmem₂, hr₂, hQ₂c, hQ₂d, hQ₂i⟩ := hist hg₂ h₂
  have hsm₁ := shFloor_general_strictMono h₁ hr₁
  have hsm₂ := shFloor_general_strictMono h₂ hr₂
  obtain ⟨θ, hθc, hθm, hθ, hθd⟩ := exists_strain_inverse hT h₂.init_strain h₂.cont_strain hsm₂
    h₂.deriv_strain hr₂
  have hreach : ∀ t ∈ Icc 0 T, ε₁ t ≤ ε₂ T := fun t ht =>
    (hstrain t ht).trans (hsm₂.monotoneOn ht ⟨hT, le_rfl⟩ ht.2)
  obtain ⟨hin, hs⟩ :=
    shFloor_stress_le_at_strain hE hZ₁ hZ hss hF h₁ h₂ hθc hθm hθ hθd le_rfl hreach hT
  have hθ0 : θ 0 = 0 := by
    have := hθ 0 ⟨le_rfl, hT⟩
    rwa [h₂.init_strain] at this
  have hθmem : ∀ t ∈ Icc 0 T, θ (ε₁ t) ∈ Icc 0 T := fun t ht =>
    ⟨by
      rw [← hθ0]
      apply hθm.monotone
      rw [← h₁.init_strain]
      exact hsm₁.monotoneOn ⟨le_rfl, hT⟩ ht ht.1, by
      rw [← hθ T ⟨hT, le_rfl⟩]
      exact hθm.monotone (hreach t ht)⟩
  -- the damage of dwell 1 at `t` is at most that of dwell 2 at the same creep strain
  have key := comparison_open (v := fun t => ∫ u in (0 : ℝ)..θ (ε₁ t),
      g (σ₂ u) * F (σ₂ u) (ε₀ + ε₂ u))
    (v' := fun t => g (σ₂ (θ (ε₁ t))) * F (σ₂ (θ (ε₁ t))) (ε₀ + ε₂ (θ (ε₁ t))) *
      (F (σ₁ t) (ε₀ + ε₁ t) / F (σ₂ (θ (ε₁ t))) (ε₀ + ε₁ t)))
    hQ₁c hQ₁d (hQ₂c.comp (hθc.comp_continuousOn h₁.cont_strain) hθmem) (fun t ht => ?_)
    (by simp [h₁.init_strain, hθ0]) ?_ T ⟨hT, le_rfl⟩
  · refine key.trans ?_
    have hmem := hθmem T ⟨hT, le_rfl⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (((hQ₂i 0 ⟨le_rfl, hT⟩).mono_set (by
      rw [uIcc_of_le hT, uIcc_of_le hmem.1]
      exact Icc_subset_Icc_right hmem.2))) (hQ₂i _ hmem)]
    have : 0 ≤ ∫ u in θ (ε₁ T)..T, g (σ₂ u) * F (σ₂ u) (ε₀ + ε₂ u) := by
      rw [intervalIntegral.integral_of_le hmem.2]
      apply setIntegral_nonneg_of_ae_restrict
      have h1 : ∀ᵐ u ∂(volume.restrict (Ioc (θ (ε₁ T)) T)), u ∈ Ioo (θ (ε₁ T)) T := by
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [h1] with u hu
      have hu' : u ∈ Ioo 0 T := ⟨hmem.1.trans_lt hu.1, hu.2⟩
      have hm := hmem₂ u (Ioo_subset_Icc_self hu')
      exact mul_nonneg (hg0.trans (hg ⟨le_rfl, hss⟩ hm hm.1)) (hr₂ u hu').le
    linarith
  · obtain ⟨hio, -, hd⟩ := hin t ht
    have hmap : MapsTo (fun t => θ (ε₁ t)) (Ici t ∩ Icc 0 T) (Ici (θ (ε₁ t))) := fun s hs' =>
      hθm.monotone (hsm₁.monotoneOn (Ioo_subset_Icc_self ht) hs'.2 hs'.1)
    have hnear : Icc 0 T ∈ 𝓝[Ici t] t := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    have h2 := (hQ₂d _ hio).comp t (hd.mono inter_subset_left) hmap
    exact h2.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnear)
  · intro t ht _
    obtain ⟨hio, hback, -⟩ := hin t ht
    have ht' := Ioo_subset_Icc_self ht
    have p1 := hr₁ t ht
    have p2 := hr₂ _ hio
    rw [hback] at p2 ⊢
    have h1 := hg (hmem₁ t ht') (hmem₂ _ (Ioo_subset_Icc_self hio)) (hs t ht')
    rw [mul_assoc, mul_div_cancel₀ _ p2.ne']
    exact mul_le_mul_of_nonneg_right h1 p1.le

/-- **G12b (primary and secondary creep in one law).** The larger of a primary rate `A·σⁿ/e^m`
and a secondary rate `B·σ^k`, with `0 < k ≤ n` and `m ≥ 0`, has the properties that `G12` asks
for, and is continuous as `G12a` asks, for every stress `σss > 0` of the primary load. -/
theorem twoStageRate_floorLaw {A n m B k : ℝ} (hA : 0 < A) (hB : 0 < B) (hk : 0 < k) (hkn : k ≤ n)
    (hm : 0 ≤ m) (hσss : 0 < σss) (hε₀ : 0 ≤ ε₀) :
    FloorLaw (twoStageRate A n m B k) σss ε₀ ∧
      ContinuousOn (fun q : ℝ × ℝ => twoStageRate A n m B k q.1 q.2) (Ici σss ×ˢ Ioi ε₀) := by
  have hpA := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hpB := norton_properties (A := B) (n := k) hB.le hk
  have hem : ∀ e, ε₀ < e → 0 < e ^ m := fun e he => Real.rpow_pos_of_pos (hε₀.trans_lt he) m
  have hpos : ∀ s, σss ≤ s → 0 < norton A n s ∧ 0 < norton B k s := fun s hs => by
    have hs0 := hσss.trans_le hs
    rw [norton_of_nonneg hs0.le, norton_of_nonneg hs0.le]
    exact ⟨mul_pos hA (Real.rpow_pos_of_pos hs0 n), mul_pos hB (Real.rpow_pos_of_pos hs0 k)⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun e he x y hxy =>
      max_le_max (div_le_div_of_nonneg_right (hpA.1 hxy) (hem e he).le) (hpB.1 hxy)
  · exact fun e he => lt_max_of_lt_right (hpos σss le_rfl).2
  · intro s hs x hx y hy hxy
    exact max_le_max (div_le_div_of_nonneg_left (hpos s hs).1.le (hem x hx)
      (Real.rpow_le_rpow (hε₀.trans_lt hx).le hxy hm)) le_rfl
  · intro s hs x hx y hy hxy
    obtain ⟨a1, b1⟩ := hpos s hs
    obtain ⟨a0, b0⟩ := hpos σss le_rfl
    have ha : norton A n σss ≤ norton A n s := hpA.1 hs
    have hb : norton B k σss ≤ norton B k s := hpB.1 hs
    -- the primary rate rises with stress at least in the proportion of the secondary rate
    have hratio : norton A n σss * norton B k s ≤ norton A n s * norton B k σss := by
      have hs0 := hσss.trans_le hs
      rw [norton_of_nonneg hs0.le, norton_of_nonneg hs0.le, norton_of_nonneg hσss.le,
        norton_of_nonneg hσss.le]
      have h1 : s ^ n = s ^ (n - k) * s ^ k := by
        rw [← Real.rpow_add hs0]
        ring_nf
      have h2 : σss ^ n = σss ^ (n - k) * σss ^ k := by
        rw [← Real.rpow_add hσss]
        ring_nf
      have h3 : σss ^ (n - k) ≤ s ^ (n - k) := Real.rpow_le_rpow hσss.le hs (by linarith)
      have h4 := Real.rpow_pos_of_pos hs0 k
      have h5 := Real.rpow_pos_of_pos hσss k
      rw [h1, h2]
      have h6 : A * (σss ^ (n - k) * σss ^ k) * (B * s ^ k)
          = A * B * (σss ^ k * s ^ k) * σss ^ (n - k) := by ring
      have h7 : A * (s ^ (n - k) * s ^ k) * (B * σss ^ k)
          = A * B * (σss ^ k * s ^ k) * s ^ (n - k) := by ring
      rw [h6, h7]
      gcongr
    have hux := hem x hx
    have huy := hem y hy
    have huv : 1 / y ^ m ≤ 1 / x ^ m :=
      one_div_le_one_div_of_le hux (Real.rpow_le_rpow (hε₀.trans_lt hx).le hxy hm)
    have hu0 : 0 < 1 / y ^ m := one_div_pos.mpr huy
    simp only [twoStageRate]
    simp only [div_eq_mul_one_div (norton A n _)]
    set u := 1 / y ^ m
    set v := 1 / x ^ m
    set a := norton A n s
    set a' := norton A n σss
    set b := norton B k s
    set b' := norton B k σss
    have hv0 : 0 < v := hu0.trans_le huv
    have k1 : (a - a') * u ≤ (a - a') * v := mul_le_mul_of_nonneg_left huv (by linarith)
    have k2 : a' * u ≤ a' * v := mul_le_mul_of_nonneg_left huv a0.le
    have k3 : a * u ≤ a * v := mul_le_mul_of_nonneg_left huv a1.le
    rcases le_total (a' * v) b' with c1 | c1
    · -- at the stress of the primary load, secondary creep at both strains
      rw [max_eq_right c1, max_eq_right (k2.trans c1)]
      have := max_le_max_right b k3
      linarith
    · -- primary creep at strain `x`: then also at stress `s`
      have c2 : b ≤ a * v := by
        have h1 : b * b' ≤ a * v * b' := by nlinarith
        exact le_of_mul_le_mul_right h1 b0
      rw [max_eq_left c1, max_eq_left c2]
      rcases le_total (a * u) b with c3 | c3
      · rw [max_eq_right c3]
        have h1 : b' ≤ max (a' * u) b' := le_max_right _ _
        have h2 : a' * (b * v) ≤ a * (b' * v) := by nlinarith
        -- `b - b' ≤ (a - a') v`, since `b ≤ a v` and `b'/b ≥ a'/a`
        have h3 : a * (b - b') ≤ a * ((a - a') * v) := by
          have h4 : a' * b ≤ a * b' := hratio
          have h5 : (a - a') * b ≤ (a - a') * (a * v) :=
            mul_le_mul_of_nonneg_left c2 (by linarith)
          nlinarith
        have h6 := le_of_mul_le_mul_left h3 a1
        linarith
      · rw [max_eq_left c3]
        have h1 : a' * u ≤ max (a' * u) b' := le_max_left _ _
        linarith
  · have h1 : ContinuousOn (fun q : ℝ × ℝ => norton A n q.1 / q.2 ^ m) (Ici σss ×ˢ Ioi ε₀) := by
      refine (hpA.2.1.comp continuous_fst).continuousOn.div ?_ fun q hq => (hem q.2 hq.2).ne'
      exact continuousOn_snd.rpow_const fun q hq => Or.inr hm
    exact h1.sup (hpB.2.1.comp continuous_fst).continuousOn

end

end Part1
