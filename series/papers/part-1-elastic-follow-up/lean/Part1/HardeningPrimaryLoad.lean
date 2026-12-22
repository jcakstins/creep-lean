module

public import Part1.HardeningLimits

/-!
# Topic 1, Part G (continued) — primary load together with strain hardening

Practice uses both: the stress relaxes towards the stress `σss` of the primary load, and the
creep rate falls as creep strain builds up. For a separable law, creep rate `a(σ)/c(e)`, the
two rates in the relaxation equation are taken at the same creep strain:

    dε/dt = a(σ)/c(e),    dσ/dt = −(E/Z)·(a(σ) − a(σss))/c(e),    e = ε₀ + ε.

* `G8` the stress and the creep strain at every instant are non-decreasing in `Z`.
* `G9` so is the damage per dwell, when the ductility depends on stress only.
* `G10` with a ductility that depends on strain rate the damage can **fall** as `Z` rises, even
  for power laws. A dwell that stays at high stress uses up its primary creep quickly, at a
  high ductility. One that relaxes at once does the same creep strain slowly, at a low one.

The proof of `G8` and `G9` rests on an integral of the motion that is free of the hardening:
`(E/Z)·ε = Ψ(σ)` with `Ψ(s) = ∫_s^{σ₀} a/(a − a(σss))`. So at equal creep strain the dwell with
the larger `Z` has the higher stress.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Part1

/-- **Relaxation with a primary load and strain hardening.** `F σ e` is the creep rate at the
stress `σ` and the creep strain `e`, `σss` the stress of the primary load, and `ε₀` the creep
strain carried in (`0` for primary creep restarted). -/
structure IsSHFloorDwell (E Z : ℝ) (F : ℝ → ℝ → ℝ) (σss σ₀ ε₀ T : ℝ) (σ ε : ℝ → ℝ) : Prop where
  init_stress : σ 0 = σ₀
  init_strain : ε 0 = 0
  cont_stress : ContinuousOn σ (Icc 0 T)
  cont_strain : ContinuousOn ε (Icc 0 T)
  pos : ∀ t ∈ Ioc 0 T, 0 < ε t
  deriv_stress : ∀ t ∈ Ioo 0 T,
    HasDerivWithinAt σ (-(E / Z) * (F (σ t) (ε₀ + ε t) - F σss (ε₀ + ε t))) (Ici t) t
  deriv_strain : ∀ t ∈ Ioo 0 T, HasDerivWithinAt ε (F (σ t) (ε₀ + ε t)) (Ici t) t

/-- **F6c (the same stress history on a faster clock, with primary load and hardening).** If
`σ, ε` is a dwell of length `k·T` with primary load for the hardening law `F`, then `σ(k·t)`,
`ε(k·t)` is one of length `T` for the law `k·F`. -/
theorem shFloor_scaled_law_history {E Z σss σ₀ ε₀ T k : ℝ} {F : ℝ → ℝ → ℝ} {σ ε : ℝ → ℝ}
    (hk : 0 < k) (h : IsSHFloorDwell E Z F σss σ₀ ε₀ (k * T) σ ε) :
    IsSHFloorDwell E Z (fun s e => k * F s e) σss σ₀ ε₀ T (fun t => σ (k * t))
      (fun t => ε (k * t)) := by
  have hcont : ContinuousOn (fun t : ℝ => k * t) (Icc 0 T) :=
    (continuous_const.mul continuous_id).continuousOn
  have hmem : MapsTo (fun t : ℝ => k * t) (Icc 0 T) (Icc 0 (k * T)) := fun t ht =>
    ⟨mul_nonneg hk.le ht.1, mul_le_mul_of_nonneg_left ht.2 hk.le⟩
  have hin : ∀ t : ℝ, HasDerivWithinAt (fun t : ℝ => k * t) k (Ici t) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul k).hasDerivWithinAt
  have hmap : ∀ t : ℝ, MapsTo (fun t : ℝ => k * t) (Ici t) (Ici (k * t)) := fun t s hs =>
    mul_le_mul_of_nonneg_left hs hk.le
  have hio : ∀ t ∈ Ioo 0 T, k * t ∈ Ioo 0 (k * T) := fun t ht =>
    ⟨mul_pos hk ht.1, mul_lt_mul_of_pos_left ht.2 hk⟩
  refine ⟨by simp [h.init_stress], by simp [h.init_strain], h.cont_stress.comp hcont hmem,
    h.cont_strain.comp hcont hmem,
    fun t ht => h.pos _ ⟨mul_pos hk ht.1, mul_le_mul_of_nonneg_left ht.2 hk.le⟩, ?_, ?_⟩
  · intro t ht
    refine ((h.deriv_stress (k * t) (hio t ht)).comp t (hin t) (hmap t)).congr_deriv ?_
    ring
  · intro t ht
    refine ((h.deriv_strain (k * t) (hio t ht)).comp t (hin t) (hmap t)).congr_deriv ?_
    ring

section Separable

variable {E Z σss σ₀ ε₀ T : ℝ} {a c σ ε : ℝ → ℝ}

/-- The stress stays between the stress of the primary load and the start stress, and never
rises. -/
theorem shFloor_stress_bounds (hg : 0 < E / Z) (hss : σss ≤ σ₀) (ha : Monotone a)
    (hc : ∀ e, ε₀ < e → 0 < c e)
    (h : IsSHFloorDwell E Z (fun s e => a s / c e) σss σ₀ ε₀ T σ ε) :
    (∀ t ∈ Icc 0 T, σss ≤ σ t) ∧ AntitoneOn σ (Icc 0 T) := by
  have hlow : ∀ t ∈ Icc 0 T, σss ≤ σ t := by
    apply comparison_open (u' := fun _ => 0) continuousOn_const
      (fun t _ => hasDerivWithinAt_const _ _ _) h.cont_stress h.deriv_stress
      (h.init_stress ▸ hss)
    intro t ht hlt
    have h1 : 0 < c (ε₀ + ε t) := hc _ (by linarith [h.pos t ⟨ht.1, ht.2.le⟩])
    have h2 : a (σ t) / c (ε₀ + ε t) ≤ a σss / c (ε₀ + ε t) :=
      div_le_div_of_nonneg_right (ha hlt.le) h1.le
    have h3 := mul_nonneg hg.le (sub_nonneg.mpr h2)
    linarith
  refine ⟨hlow, fun x hx y hy hxy => ?_⟩
  refine comparison_open (a := x) (b := y) (v := fun _ => σ x) (v' := fun _ => 0)
    (h.cont_stress.mono (Icc_subset_Icc hx.1 hy.2))
    (fun t ht => h.deriv_stress t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩) continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) le_rfl ?_ y ⟨hxy, le_rfl⟩
  intro t ht _
  have ht' : t ∈ Ioo 0 T := ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩
  have h1 : 0 < c (ε₀ + ε t) := hc _ (by linarith [h.pos t ⟨ht'.1, ht'.2.le⟩])
  have h2 : a σss / c (ε₀ + ε t) ≤ a (σ t) / c (ε₀ + ε t) :=
    div_le_div_of_nonneg_right (ha (hlow t ⟨ht'.1.le, ht'.2.le⟩)) h1.le
  have h3 := mul_nonneg hg.le (sub_nonneg.mpr h2)
  linarith

/-- The creep strain never falls. -/
theorem shFloor_strain_mono (hg : 0 < E / Z) (hss : σss ≤ σ₀) (ha : Monotone a)
    (ha0 : 0 ≤ a σss) (hc : ∀ e, ε₀ < e → 0 < c e)
    (h : IsSHFloorDwell E Z (fun s e => a s / c e) σss σ₀ ε₀ T σ ε) :
    MonotoneOn ε (Icc 0 T) := by
  have hlow := (shFloor_stress_bounds hg hss ha hc h).1
  intro x hx y hy hxy
  refine comparison_open (a := x) (b := y) (u := fun _ => ε x) (u' := fun _ => 0)
    continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
    (h.cont_strain.mono (Icc_subset_Icc hx.1 hy.2))
    (fun t ht => h.deriv_strain t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩) le_rfl ?_ y
    ⟨hxy, le_rfl⟩
  intro t ht _
  have ht' : t ∈ Ioo 0 T := ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩
  have h1 : 0 < c (ε₀ + ε t) := hc _ (by linarith [h.pos t ⟨ht'.1, ht'.2.le⟩])
  exact div_nonneg (ha0.trans (ha (hlow t ⟨ht'.1.le, ht'.2.le⟩))) h1.le

/-- **The integral of the motion**, weighted by a function `g` of the stress. While the stress is
above the stress of the primary load, `∫₀ᵗ g(σ)·ε̇ = (Z/E)·∫_{σ(t)}^{σ₀} g·a/(a − a(σss))`. The
hardening has dropped out. -/
theorem shFloor_weighted_strain (hg : 0 < E / Z) (hss : σss ≤ σ₀) (ha : Monotone a)
    (hac : Continuous a) (hastrict : ∀ s, σss < s → a σss < a s) (ha0 : 0 ≤ a σss)
    (hc : ∀ e, ε₀ < e → 0 < c e) {g : ℝ → ℝ} (hgc : Continuous g)
    (hg0 : ∀ s, σss ≤ s → 0 ≤ g s)
    (h : IsSHFloorDwell E Z (fun s e => a s / c e) σss σ₀ ε₀ T σ ε) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hlt : σss < σ t) :
    IntervalIntegrable (fun u => g (σ u) * (a (σ u) / c (ε₀ + ε u))) volume 0 t ∧
    ∫ u in (0 : ℝ)..t, g (σ u) * (a (σ u) / c (ε₀ + ε u))
      = Z / E * ∫ x in (σ t)..σ₀, g x * (a x / (a x - a σss)) := by
  have hanti := (shFloor_stress_bounds hg hss ha hc h).2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have habove : ∀ u ∈ Icc 0 t, σss < σ u := fun u hu =>
    hlt.trans_le (hanti ⟨hu.1, hu.2.trans ht.2⟩ ht hu.2)
  have hψ : ContinuousOn (fun x => g x * (a x / (a x - a σss))) (Ioi σss) :=
    hgc.continuousOn.mul (hac.continuousOn.div (hac.continuousOn.sub continuousOn_const)
      fun x hx => (sub_pos.mpr (hastrict x hx)).ne')
  have h00 : σss < σ₀ := h.init_stress ▸ habove 0 ⟨le_rfl, ht.1⟩
  -- the primitive
  have hW : ∀ s, σss < s → HasDerivAt (fun s => ∫ x in s..σ₀, g x * (a x / (a x - a σss)))
      (-(g s * (a s / (a s - a σss)))) s := by
    intro s hs
    refine intervalIntegral.integral_hasDerivAt_left ?_
      ⟨Ioi σss, Ioi_mem_nhds hs, hψ.aestronglyMeasurable measurableSet_Ioi⟩
      ((hψ s hs).continuousAt (Ioi_mem_nhds hs))
    apply ContinuousOn.intervalIntegrable
    exact hψ.mono fun x hx => (lt_min hs h00).trans_le hx.1
  have hderiv : ∀ u ∈ Ioo 0 t, HasDerivWithinAt
      (fun u => Z / E * ∫ x in (σ u)..σ₀, g x * (a x / (a x - a σss)))
      (g (σ u) * (a (σ u) / c (ε₀ + ε u))) (Ioi u) u := by
    intro u hu
    have hu' : u ∈ Ioo 0 T := ⟨hu.1, hu.2.trans_le ht.2⟩
    have hs := habove u ⟨hu.1.le, hu.2.le⟩
    have h1 := ((hW (σ u) hs).comp_hasDerivWithinAt u (h.deriv_stress u hu')).const_mul (Z / E)
    refine (h1.congr_deriv ?_).mono Ioi_subset_Ici_self
    have h2 : 0 < c (ε₀ + ε u) := hc _ (by linarith [h.pos u ⟨hu'.1, hu'.2.le⟩])
    have h3 : a (σ u) - a σss ≠ 0 := (sub_pos.mpr (hastrict _ hs)).ne'
    have hEZ : Z / E * (E / Z) = 1 := by
      have hZ : Z ≠ 0 := by rintro rfl; simp at hg
      have hE : E ≠ 0 := by rintro rfl; simp at hg
      field_simp
    calc Z / E * (-(g (σ u) * (a (σ u) / (a (σ u) - a σss)))
          * (-(E / Z) * (a (σ u) / c (ε₀ + ε u) - a σss / c (ε₀ + ε u))))
        = (Z / E * (E / Z)) * (g (σ u) * (a (σ u) / (a (σ u) - a σss))
          * ((a (σ u) - a σss) / c (ε₀ + ε u))) := by ring
      _ = g (σ u) * (a (σ u) / c (ε₀ + ε u)) := by
          rw [hEZ, one_mul]
          field_simp
  have hcont : ContinuousOn (fun u => Z / E * ∫ x in (σ u)..σ₀, g x * (a x / (a x - a σss)))
      (Icc 0 t) := by
    refine continuousOn_const.mul ?_
    have h1 : ContinuousOn (fun s => ∫ x in s..σ₀, g x * (a x / (a x - a σss))) (Ioi σss) :=
      fun s hs => (hW s hs).continuousAt.continuousWithinAt
    exact h1.comp (h.cont_stress.mono (Icc_subset_Icc_right ht.2)) habove
  have hnonneg : ∀ u ∈ Ioo 0 t, 0 ≤ g (σ u) * (a (σ u) / c (ε₀ + ε u)) := by
    intro u hu
    have hs := (habove u ⟨hu.1.le, hu.2.le⟩).le
    have h2 : 0 < c (ε₀ + ε u) := hc _ (by linarith [h.pos u ⟨hu.1, hu.2.le.trans ht.2⟩])
    exact mul_nonneg (hg0 _ hs) (div_nonneg (ha0.trans (ha hs)) h2.le)
  have hint : IntervalIntegrable (fun u => g (σ u) * (a (σ u) / c (ε₀ + ε u))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact intervalIntegral.integrableOn_deriv_right_of_nonneg hcont hderiv hnonneg
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hderiv hint,
    h.init_stress, intervalIntegral.integral_same, mul_zero, sub_zero]

/-- The creep strain is the integral of its rate. -/
theorem shFloor_strain_integral (hg : 0 < E / Z) (hss : σss ≤ σ₀) (ha : Monotone a)
    (ha0 : 0 ≤ a σss) (hc : ∀ e, ε₀ < e → 0 < c e)
    (h : IsSHFloorDwell E Z (fun s e => a s / c e) σss σ₀ ε₀ T σ ε) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ T) :
    IntervalIntegrable (fun u => a (σ u) / c (ε₀ + ε u)) volume x y ∧
    ∫ u in x..y, a (σ u) / c (ε₀ + ε u) = ε y - ε x := by
  have hlow := (shFloor_stress_bounds hg hss ha hc h).1
  have hcont : ContinuousOn ε (Icc x y) := h.cont_strain.mono (Icc_subset_Icc hx hy)
  have hderiv : ∀ u ∈ Ioo x y,
      HasDerivWithinAt ε (a (σ u) / c (ε₀ + ε u)) (Ioi u) u := fun u hu =>
    (h.deriv_strain u ⟨hx.trans_lt hu.1, hu.2.trans_le hy⟩).mono Ioi_subset_Ici_self
  have hnonneg : ∀ u ∈ Ioo x y, 0 ≤ a (σ u) / c (ε₀ + ε u) := by
    intro u hu
    have hu' : u ∈ Ioo 0 T := ⟨hx.trans_lt hu.1, hu.2.trans_le hy⟩
    have h2 : 0 < c (ε₀ + ε u) := hc _ (by linarith [h.pos u ⟨hu'.1, hu'.2.le⟩])
    exact div_nonneg (ha0.trans (ha (hlow u ⟨hu'.1.le, hu'.2.le⟩))) h2.le
  have hint : IntervalIntegrable (fun u => a (σ u) / c (ε₀ + ε u)) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact intervalIntegral.integrableOn_deriv_right_of_nonneg hcont hderiv hnonneg
  exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy hcont hderiv hint⟩

end Separable

section Comparison

variable {E Z₁ Z₂ σss σ₀ ε₀ T : ℝ} {a c σ₁ ε₁ σ₂ ε₂ : ℝ → ℝ}

/-- At equal creep strain the dwell with the larger `Z` has the higher stress, whatever the
times at which the two reach it. -/
theorem shFloor_stress_le_of_strain_le (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂)
    (hss : σss ≤ σ₀) (ha : Monotone a) (hac : Continuous a)
    (hastrict : ∀ s, σss < s → a σss < a s) (ha0 : 0 ≤ a σss) (hc : ∀ e, ε₀ < e → 0 < c e)
    (h₁ : IsSHFloorDwell E Z₁ (fun s e => a s / c e) σss σ₀ ε₀ T σ₁ ε₁)
    (h₂ : IsSHFloorDwell E Z₂ (fun s e => a s / c e) σss σ₀ ε₀ T σ₂ ε₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (hle : ε₂ t₂ ≤ ε₁ t₁) :
    σ₁ t₁ ≤ σ₂ t₂ := by
  have hZ₂ := hZ₁.trans_le hZ
  have hg₁ : 0 < E / Z₁ := div_pos hE hZ₁
  have hg₂ : 0 < E / Z₂ := div_pos hE hZ₂
  obtain ⟨hlow₁, hanti₁⟩ := shFloor_stress_bounds hg₁ hss ha hc h₁
  obtain ⟨hlow₂, hanti₂⟩ := shFloor_stress_bounds hg₂ hss ha hc h₂
  by_contra hlt
  rw [not_le] at hlt
  -- a stress level strictly between the two
  obtain ⟨s, hs₂, hs₁⟩ := exists_between hlt
  have hsss : σss < s := (hlow₂ t₂ ht₂).trans_lt hs₂
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  have hs₀ : s ≤ σ₀ := hs₁.le.trans (h₁.init_stress ▸ hanti₁ h0 ht₁ ht₁.1)
  obtain ⟨u, hu, hus⟩ := intermediate_value_Icc' ht₂.1
    (h₂.cont_stress.mono (Icc_subset_Icc_right ht₂.2)) ⟨hs₂.le, by rwa [h₂.init_stress]⟩
  have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht₂.2⟩
  -- the creep strain at a stress, from the integral of the motion
  have hstrain : ∀ {Z : ℝ} {σ ε : ℝ → ℝ}, 0 < E / Z →
      IsSHFloorDwell E Z (fun s e => a s / c e) σss σ₀ ε₀ T σ ε → ∀ t ∈ Icc 0 T, σss < σ t →
      ε t = Z / E * ∫ x in (σ t)..σ₀, a x / (a x - a σss) := by
    intro Z σ ε hg h t ht hlt
    have h1 := (shFloor_weighted_strain hg hss ha hac hastrict ha0 hc (g := fun _ => 1)
      continuous_const (fun _ _ => zero_le_one) h ht hlt).2
    have h2 := (shFloor_strain_integral hg hss ha ha0 hc h le_rfl ht.1 ht.2).2
    simp only [one_mul] at h1
    rw [← h1, h2, h.init_strain, sub_zero]
  have e₁ := hstrain hg₁ h₁ t₁ ht₁ (hsss.trans hs₁)
  have e₂ := hstrain hg₂ h₂ u huT (hus.symm ▸ hsss)
  rw [hus] at e₂
  have hψ : ContinuousOn (fun x => a x / (a x - a σss)) (Ioi σss) :=
    hac.continuousOn.div (hac.continuousOn.sub continuousOn_const)
      fun x hx => (sub_pos.mpr (hastrict x hx)).ne'
  have hi : ∀ p q, σss < p → p ≤ q →
      IntervalIntegrable (fun x => a x / (a x - a σss)) volume p q := by
    intro p q hp hpq
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    exact hψ.mono fun x hx => hp.trans_le hx.1
  have hpos : ∀ x, σss < x → 0 < a x / (a x - a σss) := fun x hx =>
    div_pos (ha0.trans_lt (hastrict x hx)) (sub_pos.mpr (hastrict x hx))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hi s (σ₁ t₁) hsss hs₁.le)
    (hi (σ₁ t₁) σ₀ (hsss.trans hs₁) (h₁.init_stress ▸ hanti₁ h0 ht₁ ht₁.1))
  have hfirst : 0 < ∫ x in s..(σ₁ t₁), a x / (a x - a σss) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hi s _ hsss hs₁.le)
      (fun x hx => hpos x (hsss.trans hx.1)) hs₁
  have hsecond : 0 ≤ ∫ x in (σ₁ t₁)..σ₀, a x / (a x - a σss) :=
    intervalIntegral.integral_nonneg (h₁.init_stress ▸ hanti₁ h0 ht₁ ht₁.1)
      fun x hx => (hpos x ((hsss.trans hs₁).trans_le hx.1)).le
  have hr : Z₁ / E ≤ Z₂ / E := div_le_div_of_nonneg_right hZ hE.le
  have hr₂ : 0 < Z₂ / E := div_pos hZ₂ hE
  have h1 : ε₁ t₁ < ε₂ u := by
    rw [e₁, e₂]
    calc Z₁ / E * ∫ x in (σ₁ t₁)..σ₀, a x / (a x - a σss)
        ≤ Z₂ / E * ∫ x in (σ₁ t₁)..σ₀, a x / (a x - a σss) :=
          mul_le_mul_of_nonneg_right hr hsecond
      _ < _ := mul_lt_mul_of_pos_left (by linarith) hr₂
  have h2 : ε₂ u ≤ ε₂ t₂ := shFloor_strain_mono hg₂ hss ha ha0 hc h₂ huT ht₂ hu.2
  linarith

/-- **G8 (primary load and strain hardening: stress and creep strain).** For a separable creep
law `a(σ)/c(e)`, with `a` continuous, non-decreasing and above `a(σss) ≥ 0` at every stress above
that of the primary load, and `c` positive and non-decreasing, the creep strain and the stress
are at every instant non-decreasing in `Z`. -/
theorem shFloor_mono_Z (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hss : σss ≤ σ₀)
    (ha : Monotone a) (hac : Continuous a) (hastrict : ∀ s, σss < s → a σss < a s)
    (ha0 : 0 ≤ a σss) (hc : ∀ e, ε₀ < e → 0 < c e) (hcm : MonotoneOn c (Ioi ε₀))
    (h₁ : IsSHFloorDwell E Z₁ (fun s e => a s / c e) σss σ₀ ε₀ T σ₁ ε₁)
    (h₂ : IsSHFloorDwell E Z₂ (fun s e => a s / c e) σss σ₀ ε₀ T σ₂ ε₂) :
    (∀ t ∈ Icc 0 T, ε₁ t ≤ ε₂ t) ∧ ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t := by
  have hZ₂ := hZ₁.trans_le hZ
  have hg₁ : 0 < E / Z₁ := div_pos hE hZ₁
  have hg₂ : 0 < E / Z₂ := div_pos hE hZ₂
  have hgg : E / Z₂ ≤ E / Z₁ := div_le_div_of_nonneg_left hE.le hZ₁ hZ
  have hlow₁ := (shFloor_stress_bounds hg₁ hss ha hc h₁).1
  have hlow₂ := (shFloor_stress_bounds hg₂ hss ha hc h₂).1
  have hstrain : ∀ t ∈ Icc 0 T, ε₁ t ≤ ε₂ t := by
    apply comparison_open h₁.cont_strain h₁.deriv_strain h₂.cont_strain h₂.deriv_strain
      (by rw [h₁.init_strain, h₂.init_strain])
    intro t ht hlt
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hs := shFloor_stress_le_of_strain_le hE hZ₁ hZ hss ha hac hastrict ha0 hc h₁ h₂ ht' ht'
      hlt.le
    have he₁ : ε₀ < ε₀ + ε₁ t := by linarith [h₁.pos t ⟨ht.1, ht.2.le⟩]
    have he₂ : ε₀ < ε₀ + ε₂ t := by linarith [h₂.pos t ⟨ht.1, ht.2.le⟩]
    have hc12 : c (ε₀ + ε₂ t) ≤ c (ε₀ + ε₁ t) := hcm he₂ he₁ (by linarith)
    exact div_le_div₀ (ha0.trans (ha (hlow₂ t ht'))) (ha hs) (hc _ he₂) hc12
  refine ⟨hstrain, ?_⟩
  apply comparison_open h₁.cont_stress h₁.deriv_stress h₂.cont_stress h₂.deriv_stress
    (by rw [h₁.init_stress, h₂.init_stress])
  intro t ht hlt
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have he₁ : ε₀ < ε₀ + ε₁ t := by linarith [h₁.pos t ⟨ht.1, ht.2.le⟩]
  have he₂ : ε₀ < ε₀ + ε₂ t := by linarith [h₂.pos t ⟨ht.1, ht.2.le⟩]
  have hc12 : c (ε₀ + ε₁ t) ≤ c (ε₀ + ε₂ t) := hcm he₁ he₂ (by linarith [hstrain t ht'])
  have h1 : (a (σ₂ t) - a σss) / c (ε₀ + ε₂ t) ≤ (a (σ₁ t) - a σss) / c (ε₀ + ε₁ t) :=
    div_le_div₀ (sub_nonneg.mpr (ha (hlow₁ t ht'))) (by linarith [ha hlt.le]) (hc _ he₁) hc12
  have h2 : 0 ≤ (a (σ₂ t) - a σss) / c (ε₀ + ε₂ t) :=
    div_nonneg (sub_nonneg.mpr (ha (hlow₂ t ht'))) (hc _ he₂).le
  have h3 := mul_le_mul hgg h1 h2 hg₁.le
  rw [← sub_div, ← sub_div]
  linarith

/-- Damage beyond the stress of the primary load: with a weight `g` that vanishes there, the
integral of `g(σ)·ε̇` up to any instant at which the stress is still above that of the primary
load is at most the integral over the whole dwell with the larger `Z`. -/
theorem shFloor_excess_le (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hss : σss ≤ σ₀)
    (ha : Monotone a) (hac : Continuous a) (hastrict : ∀ s, σss < s → a σss < a s)
    (ha0 : 0 ≤ a σss) (hc : ∀ e, ε₀ < e → 0 < c e) (hcm : MonotoneOn c (Ioi ε₀))
    {g : ℝ → ℝ} (hg : Monotone g) (hgc : Continuous g) (hgss : g σss = 0)
    (h₁ : IsSHFloorDwell E Z₁ (fun s e => a s / c e) σss σ₀ ε₀ T σ₁ ε₁)
    (h₂ : IsSHFloorDwell E Z₂ (fun s e => a s / c e) σss σ₀ ε₀ T σ₂ ε₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hlt : σss < σ₁ t) :
    ∫ u in (0 : ℝ)..t, g (σ₁ u) * (a (σ₁ u) / c (ε₀ + ε₁ u))
      ≤ ∫ u in (0 : ℝ)..T, g (σ₂ u) * (a (σ₂ u) / c (ε₀ + ε₂ u)) := by
  have hZ₂ := hZ₁.trans_le hZ
  have hg₁ : 0 < E / Z₁ := div_pos hE hZ₁
  have hg₂ : 0 < E / Z₂ := div_pos hE hZ₂
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hgpos : ∀ s, σss ≤ s → 0 ≤ g s := fun s hs => hgss ▸ hg hs
  obtain ⟨hlow₂, hanti₂⟩ := shFloor_stress_bounds hg₂ hss ha hc h₂
  have hanti₁ := (shFloor_stress_bounds hg₁ hss ha hc h₁).2
  have hstrain := (shFloor_mono_Z hE hZ₁ hZ hss ha hac hastrict ha0 hc hcm h₁ h₂).1
  have hpos₁ : 0 ≤ ε₁ t := by
    have := shFloor_strain_mono hg₁ hss ha ha0 hc h₁ h0 ht ht.1
    rwa [h₁.init_strain] at this
  -- the instant at which the second dwell has the creep strain of the first
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc ht.1
    (h₂.cont_strain.mono (Icc_subset_Icc_right ht.2))
    ⟨by rwa [h₂.init_strain], hstrain t ht⟩
  have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
  have hs := shFloor_stress_le_of_strain_le hE hZ₁ hZ hss ha hac hastrict ha0 hc h₁ h₂ ht huT
    hue.le
  have hs₂ : σss < σ₂ u := hlt.trans_le hs
  have hs₀ : σ₂ u ≤ σ₀ := h₂.init_stress ▸ hanti₂ h0 huT hu.1
  -- the rest of the second dwell only adds
  have hrest : ∫ v in (0 : ℝ)..u, g (σ₂ v) * (a (σ₂ v) / c (ε₀ + ε₂ v))
      ≤ ∫ v in (0 : ℝ)..T, g (σ₂ v) * (a (σ₂ v) / c (ε₀ + ε₂ v)) := by
    have hint : IntervalIntegrable (fun v => g (σ₂ v) * (a (σ₂ v) / c (ε₀ + ε₂ v))) volume
        0 T := by
      refine (shFloor_strain_integral hg₂ hss ha ha0 hc h₂ le_rfl h0.2 le_rfl).1.continuousOn_mul ?_
      rw [uIcc_of_le h0.2]
      exact hgc.comp_continuousOn h₂.cont_stress
    refine intervalIntegral.integral_mono_interval le_rfl hu.1 huT.2 ?_ hint
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun v hv => ?_
    have hv' : v ∈ Icc 0 T := ⟨hv.1.le, hv.2⟩
    have h2 : 0 < c (ε₀ + ε₂ v) := hc _ (by linarith [h₂.pos v hv])
    exact mul_nonneg (hgpos _ (hlow₂ v hv'))
      (div_nonneg (ha0.trans (ha (hlow₂ v hv'))) h2.le)
  refine le_trans ?_ hrest
  -- both sides as integrals over stress
  have hone : ∀ {Z : ℝ} {σ ε : ℝ → ℝ}, 0 < E / Z →
      IsSHFloorDwell E Z (fun s e => a s / c e) σss σ₀ ε₀ T σ ε → ∀ t ∈ Icc 0 T, σss < σ t →
      ε t = Z / E * ∫ x in (σ t)..σ₀, a x / (a x - a σss) := by
    intro Z σ ε hg h t ht hlt
    have h1 := (shFloor_weighted_strain hg hss ha hac hastrict ha0 hc (g := fun _ => 1)
      continuous_const (fun _ _ => zero_le_one) h ht hlt).2
    have h2 := (shFloor_strain_integral hg hss ha ha0 hc h le_rfl ht.1 ht.2).2
    simp only [one_mul] at h1
    rw [← h1, h2, h.init_strain, sub_zero]
  have e₁ := hone hg₁ h₁ t ht hlt
  have e₂ := hone hg₂ h₂ u huT hs₂
  rw [(shFloor_weighted_strain hg₁ hss ha hac hastrict ha0 hc hgc hgpos h₁ ht hlt).2,
    (shFloor_weighted_strain hg₂ hss ha hac hastrict ha0 hc hgc hgpos h₂ huT hs₂).2]
  have hψ : ContinuousOn (fun x => a x / (a x - a σss)) (Ioi σss) :=
    hac.continuousOn.div (hac.continuousOn.sub continuousOn_const)
      fun x hx => (sub_pos.mpr (hastrict x hx)).ne'
  have hψ0 : ∀ x, σss < x → 0 ≤ a x / (a x - a σss) := fun x hx =>
    div_nonneg (ha0.trans (ha hx.le)) (sub_pos.mpr (hastrict x hx)).le
  have hi : ∀ p q, σss < p → p ≤ q →
      IntervalIntegrable (fun x => a x / (a x - a σss)) volume p q ∧
      IntervalIntegrable (fun x => g x * (a x / (a x - a σss))) volume p q := by
    intro p q hp hpq
    have hsub : uIcc p q ⊆ Ioi σss := by
      rw [uIcc_of_le hpq]
      exact fun x hx => hp.trans_le hx.1
    exact ⟨(hψ.mono hsub).intervalIntegrable,
      (hgc.continuousOn.mul (hψ.mono hsub)).intervalIntegrable⟩
  have s1 := intervalIntegral.integral_add_adjacent_intervals (hi _ _ hlt hs).1 (hi _ _ hs₂ hs₀).1
  have s2 := intervalIntegral.integral_add_adjacent_intervals (hi _ _ hlt hs).2 (hi _ _ hs₂ hs₀).2
  -- the weight is at most `g (σ₂ u)` below that stress and at least that above it
  have b1 : ∫ x in (σ₁ t)..(σ₂ u), g x * (a x / (a x - a σss))
      ≤ g (σ₂ u) * ∫ x in (σ₁ t)..(σ₂ u), a x / (a x - a σss) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs (hi _ _ hlt hs).2 ((hi _ _ hlt hs).1.const_mul _)
      fun x hx => mul_le_mul_of_nonneg_right (hg hx.2) (hψ0 x (hlt.trans_le hx.1))
  have b2 : g (σ₂ u) * ∫ x in (σ₂ u)..σ₀, a x / (a x - a σss)
      ≤ ∫ x in (σ₂ u)..σ₀, g x * (a x / (a x - a σss)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs₀ ((hi _ _ hs₂ hs₀).1.const_mul _)
      (hi _ _ hs₂ hs₀).2
      fun x hx => mul_le_mul_of_nonneg_right (hg hx.1) (hψ0 x (hs₂.trans_le hx.1))
  rw [hue, e₁, ← s1] at e₂
  rw [← s2]
  have hd : 0 ≤ Z₂ / E - Z₁ / E := sub_nonneg.mpr (div_le_div_of_nonneg_right hZ hE.le)
  have hz : 0 ≤ Z₁ / E := (div_pos hZ₁ hE).le
  have k1 := mul_le_mul_of_nonneg_left b1 hz
  have k2 := mul_le_mul_of_nonneg_left b2 hd
  set p := ∫ x in (σ₁ t)..(σ₂ u), a x / (a x - a σss)
  set r := ∫ x in (σ₂ u)..σ₀, a x / (a x - a σss)
  have k3 : Z₁ / E * (g (σ₂ u) * p) = (Z₂ / E - Z₁ / E) * (g (σ₂ u) * r) := by
    linear_combination g (σ₂ u) * e₂
  linarith

/-- **G9 (primary load and strain hardening: ductility a function of stress only).** For the
creep laws of `G8` and a damage per unit creep strain `g = 1/ε_f` that is continuous,
non-negative and non-decreasing in stress between the stress of the primary load and the start
stress, the damage per dwell is non-decreasing in `Z`. -/
theorem shFloor_damage_mono_Z_of_rate_independent (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂)
    (hss : σss ≤ σ₀) (hT : 0 ≤ T)
    (ha : Monotone a) (hac : Continuous a) (hastrict : ∀ s, σss < s → a σss < a s)
    (ha0 : 0 ≤ a σss) (hc : ∀ e, ε₀ < e → 0 < c e) (hcm : MonotoneOn c (Ioi ε₀))
    {g : ℝ → ℝ} (hg : MonotoneOn g (Icc σss σ₀)) (hgc : ContinuousOn g (Icc σss σ₀))
    (hg0 : 0 ≤ g σss)
    (h₁ : IsSHFloorDwell E Z₁ (fun s e => a s / c e) σss σ₀ ε₀ T σ₁ ε₁)
    (h₂ : IsSHFloorDwell E Z₂ (fun s e => a s / c e) σss σ₀ ε₀ T σ₂ ε₂) :
    ∫ t in (0 : ℝ)..T, g (σ₁ t) * (a (σ₁ t) / c (ε₀ + ε₁ t))
      ≤ ∫ t in (0 : ℝ)..T, g (σ₂ t) * (a (σ₂ t) / c (ε₀ + ε₂ t)) := by
  have hZ₂ := hZ₁.trans_le hZ
  have hg₁ : 0 < E / Z₁ := div_pos hE hZ₁
  have hg₂ : 0 < E / Z₂ := div_pos hE hZ₂
  obtain ⟨hlow₁, hanti₁⟩ := shFloor_stress_bounds hg₁ hss ha hc h₁
  obtain ⟨hlow₂, hanti₂⟩ := shFloor_stress_bounds hg₂ hss ha hc h₂
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  -- the excess of `g` over its value at the primary load, continued by constants
  set k : ℝ → ℝ := fun s => g (max σss (min σ₀ s)) - g σss with hk
  have hclamp : ∀ s, max σss (min σ₀ s) ∈ Icc σss σ₀ := fun s =>
    ⟨le_max_left _ _, max_le hss (min_le_left _ _)⟩
  have hkm : Monotone k := fun x y hxy =>
    sub_le_sub_right (hg (hclamp x) (hclamp y) (max_le_max_left _ (min_le_min_left _ hxy))) _
  have hkc : Continuous k :=
    (hgc.comp_continuous (by fun_prop) hclamp).sub continuous_const
  have hkss : k σss = 0 := by simp [hk, min_eq_right hss]
  have hkval : ∀ s ∈ Icc σss σ₀, g s = g σss + k s := by
    intro s hs
    simp [hk, min_eq_right hs.2, max_eq_right hs.1]
  -- split the damage into `g σss` times the creep strain and the excess
  have hsplit : ∀ {Z : ℝ} {σ ε : ℝ → ℝ}, 0 < E / Z →
      IsSHFloorDwell E Z (fun s e => a s / c e) σss σ₀ ε₀ T σ ε →
      ∫ t in (0 : ℝ)..T, g (σ t) * (a (σ t) / c (ε₀ + ε t))
        = g σss * ε T + ∫ t in (0 : ℝ)..T, k (σ t) * (a (σ t) / c (ε₀ + ε t)) := by
    intro Z σ ε hgZ h
    obtain ⟨hlow, hanti⟩ := shFloor_stress_bounds hgZ hss ha hc h
    obtain ⟨hint, hval⟩ := shFloor_strain_integral hgZ hss ha ha0 hc h le_rfl hT le_rfl
    have hint2 : IntervalIntegrable (fun t => k (σ t) * (a (σ t) / c (ε₀ + ε t))) volume 0 T := by
      refine hint.continuousOn_mul ?_
      rw [uIcc_of_le hT]
      exact hkc.comp_continuousOn h.cont_stress
    rw [h.init_strain, sub_zero] at hval
    rw [← hval, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint.const_mul _) hint2]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    have hs : σ t ∈ Icc σss σ₀ := ⟨hlow t ht, h.init_stress ▸ hanti h0 ht ht.1⟩
    simp only
    rw [hkval _ hs]
    ring
  rw [hsplit hg₁ h₁, hsplit hg₂ h₂]
  have hstrain := (shFloor_mono_Z hE hZ₁ hZ hss ha hac hastrict ha0 hc hcm h₁ h₂).1 T hTT
  refine add_le_add (mul_le_mul_of_nonneg_left hstrain hg0) ?_
  have key : ∀ t ∈ Icc 0 T, σss < σ₁ t → _ := fun t ht hlt =>
    shFloor_excess_le hE hZ₁ hZ hss ha hac hastrict ha0 hc hcm hkm hkc hkss h₁ h₂ ht hlt
  rcases (hlow₁ T hTT).lt_or_eq with hlt | heq
  · exact key T hTT hlt
  -- the first dwell reaches the stress of the primary load; take the first such instant
  have hclosed : IsClosed (Icc 0 T ∩ σ₁ ⁻¹' {σss}) :=
    h₁.cont_stress.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact (Icc 0 T ∩ σ₁ ⁻¹' {σss}) :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨b, ⟨hb, hbs⟩, hbmin⟩ := hcompact.exists_isLeast ⟨T, hTT, heq.symm⟩
  have hbs' : σ₁ b = σss := hbs
  have hint₁ : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T → IntervalIntegrable
      (fun t => k (σ₁ t) * (a (σ₁ t) / c (ε₀ + ε₁ t))) volume x y := by
    intro x y hx hxy hy
    refine (shFloor_strain_integral hg₁ hss ha ha0 hc h₁ hx hxy hy).1.continuousOn_mul ?_
    rw [uIcc_of_le hxy]
    exact hkc.comp_continuousOn (h₁.cont_stress.mono (Icc_subset_Icc hx hy))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint₁ 0 b le_rfl hb.1 hb.2)
    (hint₁ b T hb.1 hb.2 le_rfl)]
  have hzero : ∫ t in b..T, k (σ₁ t) * (a (σ₁ t) / c (ε₀ + ε₁ t)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_le hb.2] at ht
      have ht' : t ∈ Icc 0 T := ⟨hb.1.trans ht.1, ht.2⟩
      have hst : σ₁ t = σss := le_antisymm (hbs' ▸ hanti₁ hb ht' ht.1) (hlow₁ t ht')
      simp only
      rw [hst, hkss, zero_mul]
  rw [hzero, add_zero]
  rcases hb.1.eq_or_lt with hb0 | hb0
  · -- no relaxation at all
    rw [← hb0, intervalIntegral.integral_same]
    apply intervalIntegral.integral_nonneg hT
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · have h00 : σ₁ 0 = σss := by
        have := hbs'
        rwa [← hb0] at this
      rw [h₂.init_stress, ← h₁.init_stress, h00, hkss, zero_mul]
    · have h2 : 0 < c (ε₀ + ε₂ t) := hc _ (by linarith [h₂.pos t ⟨ht0, ht.2⟩])
      exact mul_nonneg (hkss ▸ hkm (hlow₂ t ht))
        (div_nonneg (ha0.trans (ha (hlow₂ t ht))) h2.le)
  · have hJ : ContinuousOn (fun y => ∫ t in (0 : ℝ)..y, k (σ₁ t) * (a (σ₁ t) / c (ε₀ + ε₁ t)))
        (Icc 0 b) := by
      have := intervalIntegral.continuousOn_primitive_interval' (hint₁ 0 b le_rfl hb.1 hb.2)
        (left_mem_uIcc)
      rwa [uIcc_of_le hb.1] at this
    have hbmem : b ∈ closure (Ico 0 b) := by
      rw [closure_Ico hb0.ne]
      exact ⟨hb.1, le_rfl⟩
    refine ContinuousWithinAt.closure_le
      (f := fun y => ∫ t in (0 : ℝ)..y, k (σ₁ t) * (a (σ₁ t) / c (ε₀ + ε₁ t)))
      (g := fun _ => ∫ t in (0 : ℝ)..T, k (σ₂ t) * (a (σ₂ t) / c (ε₀ + ε₂ t))) hbmem
      ((hJ b ⟨hb.1, le_rfl⟩).mono Ico_subset_Icc_self) continuousWithinAt_const ?_
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le.trans hb.2⟩
    refine key t ht' ((hlow₁ t ht').lt_of_ne fun h => ?_)
    exact absurd (hbmin ⟨ht', h.symm⟩) (not_le.mpr ht.2)

end Comparison

end Part1
