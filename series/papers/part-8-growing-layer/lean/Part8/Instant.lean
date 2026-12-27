module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-!
# A bound from what is seen at each instant

A quantity such as the elastic energy of a body whose stiffness grows need not be differentiable,
and it may jump down. At each instant `t` it has a companion: the same quantity with the stiffness
kept as it is at `t`. The companion is smooth at `t`, it lies above the quantity later and below it
before. That is enough to bound the growth of the quantity by the integral of the rates of its
companions.

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part8

/-- The bound below for a companion with a rate at the first instant too. -/
theorem sub_le_integral_of_companion_Ico {f φ d : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (heq : ∀ t ∈ Icc a b, G t t = f t)
    (hcont : ∀ t ∈ Icc a b, ContinuousWithinAt (G t) (Icc a b) t)
    (hafter : ∀ t ∈ Icc a b, ∀ z ∈ Icc a b, t ≤ z → f z ≤ G t z)
    (hbefore : ∀ t ∈ Icc a b, ∀ z ∈ Icc a b, z ≤ t → G t z ≤ f z)
    (hderiv : ∀ t ∈ Ico a b, HasDerivWithinAt (G t) (d t) (Ioi t) t)
    (hint : IntegrableOn φ (Icc a b)) (hd : ∀ t ∈ Ico a b, d t ≤ φ t) :
    f b - f a ≤ ∫ y in a..b, φ y := by
  refine le_of_forall_pos_le_add fun ε εpos => ?_
  -- a lower semicontinuous function above `φ` whose integral is hardly larger
  obtain ⟨φ', hlt, hlsc, hint', htop, hε⟩ := exists_lt_lowerSemicontinuous_integral_lt φ hint εpos
  set F : ℝ → ℝ := fun t => ∫ u in a..t, (φ' u).toReal with hF
  have hFc : ContinuousOn F (Icc a b) := by
    rw [← uIcc_of_le hab] at hint' ⊢
    exact intervalIntegral.continuousOn_primitive_interval hint'
  have hpart : ∀ {t u : ℝ}, a ≤ t → t ≤ u → u ≤ b →
      IntervalIntegrable (fun w => (φ' w).toReal) volume t u := fun h1 h2 h3 =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).2
      (IntegrableOn.mono_set hint' (Ioc_subset_Icc_self.trans (Icc_subset_Icc h1 h3)))
  -- the instants up to which the bound holds
  set s : Set ℝ := {t | ∀ z ∈ Icc a t, f z - f a ≤ F z} with hs
  have s_closed : IsClosed (s ∩ Icc a b) := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ Icc a b := isClosed_Icc.closure_subset_iff.2 inter_subset_right ht
    refine ⟨fun z hz => ?_, htI⟩
    rcases hz.2.lt_or_eq with hzt | rfl
    · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 ht (Ioi z) isOpen_Ioi hzt
      exact hw'.1 z ⟨hz.1, (mem_Ioi.1 hw).le⟩
    · by_cases h : ∃ w ∈ s ∩ Icc a b, z ≤ w
      · obtain ⟨w, hw, hzw⟩ := h
        exact hw.1 z ⟨hz.1, hzw⟩
      · push Not at h
        have h1 := ContinuousWithinAt.closure_le ht ((hcont z htI).mono inter_subset_right)
          (((hFc z htI).mono inter_subset_right).add_const (f a)) fun w hw =>
            (hbefore z htI w hw.2 (h w hw).le).trans (by linarith [hw.1 w ⟨hw.2.1, le_rfl⟩])
        rw [heq z htI] at h1
        linarith
  have main : Icc a b ⊆ s := by
    refine s_closed.Icc_subset_of_forall_exists_gt (fun z hz => ?_) fun t ht v htv => ?_
    · obtain rfl : z = a := le_antisymm hz.2 hz.1
      simp [hF]
    have htI : t ∈ Icc a b := Ico_subset_Icc_self ht.2
    obtain ⟨y, hdy, hyφ⟩ : ∃ y : ℝ, (d t : EReal) < y ∧ (y : EReal) < φ' t :=
      EReal.lt_iff_exists_real_btwn.1 ((EReal.coe_le_coe_iff.2 (hd t ht.2)).trans_lt (hlt t))
    -- just after `t` the integral grows faster than `y`
    have h1 : ∀ᶠ u in 𝓝[>] t, (u - t) * y ≤ ∫ w in t..u, (φ' w).toReal := by
      obtain ⟨p, q, ⟨hp, hq⟩, hpq⟩ :=
        mem_nhds_iff_exists_Ioo_subset.1 (hlsc.lowerSemicontinuousAt t _ hyφ)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hq ht.2.2)] with u hu
      have hub : u ≤ b := hu.2.le.trans (min_le_right _ _)
      have h2 : ∫ _ in t..u, y ≤ ∫ w in t..u, (φ' w).toReal := by
        refine intervalIntegral.integral_mono_ae_restrict hu.1.le intervalIntegrable_const
          (hpart ht.2.1 hu.1.le hub) ?_
        filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc ht.2.1 hub) le_rfl) htop,
          ae_restrict_mem measurableSet_Icc] with x hx hxI
        have h3 : (y : EReal) < φ' x :=
          hpq ⟨hp.trans_le hxI.1, hxI.2.trans_lt (hu.2.trans_le (min_le_left _ _))⟩
        rw [← EReal.coe_toReal hx.ne (hlt x).ne_bot] at h3
        exact (EReal.coe_lt_coe_iff.1 h3).le
      simpa using h2
    -- and `f` grows more slowly, as its companion does
    have h2 : ∀ᶠ u in 𝓝[>] t, f u - f t ≤ (u - t) * y := by
      filter_upwards [(hderiv t ht.2).limsup_slope_le' (notMem_Ioi.2 le_rfl)
        (EReal.coe_lt_coe_iff.1 hdy), Ioo_mem_nhdsGT ht.2.2] with u hu htu
      have h3 := mul_le_mul_of_nonneg_left hu.le (sub_pos.2 htu.1).le
      rw [← smul_eq_mul, sub_smul_slope, vsub_eq_sub, heq t htI] at h3
      linarith [hafter t htI u ⟨ht.2.1.trans htu.1.le, htu.2.le⟩ htu.1.le]
    obtain ⟨c, hc, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht.2.2).1 (h1.and h2)
    obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min (lt_min hc htv) ht.2.2)
    simp only [lt_min_iff] at hx2
    refine ⟨x, fun z hz => ?_, hx1, hx2.1.2.le⟩
    rcases le_or_gt z t with hzt | htz
    · exact ht.1 z ⟨hz.1, hzt⟩
    · obtain ⟨h3, h4⟩ := hsub ⟨htz, hz.2.trans_lt hx2.1.1⟩
      have h5 : F t + ∫ w in t..z, (φ' w).toReal = F z :=
        intervalIntegral.integral_add_adjacent_intervals (hpart le_rfl ht.2.1 ht.2.2.le)
          (hpart ht.2.1 htz.le (hz.2.trans hx2.2.le))
      linarith [ht.1 t ⟨ht.2.1, le_rfl⟩]
  have h1 := main (right_mem_Icc.2 hab) b (right_mem_Icc.2 hab)
  have h2 : F b ≤ (∫ y in a..b, φ y) + ε := by
    simp only [hF, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact hε.le
  exact h1.trans h2

/-- **W1 (growth seen from each instant).** At each instant `t` the function `f` has a companion `G
t` that agrees with it at `t`, is continuous there, lies above it later and below it before, and has
the rate `d t` at `t`. Then `f` grows by no more than the integral of any bound `φ` on the rates.
`f` itself may jump down at any number of instants. -/
theorem sub_le_integral_of_companion {f φ d : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (heq : ∀ t ∈ Icc a b, G t t = f t)
    (hcont : ∀ t ∈ Icc a b, ContinuousWithinAt (G t) (Icc a b) t)
    (hafter : ∀ t ∈ Icc a b, ∀ z ∈ Icc a b, t ≤ z → f z ≤ G t z)
    (hbefore : ∀ t ∈ Icc a b, ∀ z ∈ Icc a b, z ≤ t → G t z ≤ f z)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivWithinAt (G t) (d t) (Ioi t) t)
    (hint : IntegrableOn φ (Icc a b)) (hd : ∀ t ∈ Ioo a b, d t ≤ φ t) :
    f b - f a ≤ ∫ y in a..b, φ y := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  -- start a little later, and let the start tend to `a`
  have h1 : ∀ x ∈ Ioo a b, f b ≤ (∫ y in x..b, φ y) + G a x := fun x hx => by
    have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1.le
    have h2 := sub_le_integral_of_companion_Ico hx.2.le (fun t ht => heq t (hsub ht))
      (fun t ht => (hcont t (hsub ht)).mono hsub)
      (fun t ht z hz => hafter t (hsub ht) z (hsub hz))
      (fun t ht z hz => hbefore t (hsub ht) z (hsub hz))
      (fun t ht => hderiv t ⟨hx.1.trans_le ht.1, ht.2⟩) (hint.mono_set hsub)
      (fun t ht => hd t ⟨hx.1.trans_le ht.1, ht.2⟩)
    linarith [hafter a haI x (Ioo_subset_Icc_self hx) hx.1.le]
  have h2 : ContinuousWithinAt (fun x => (∫ y in x..b, φ y) + G a x) (Icc a b) a := by
    refine ContinuousWithinAt.add ?_ (hcont a haI)
    have h3 := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := φ)
      (a := a) (b := b) (by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at h3
    exact h3 a haI
  have h3 : a ∈ closure (Ioo a b) := by
    rw [closure_Ioo hlt.ne]
    exact haI
  have h4 := ContinuousWithinAt.closure_le h3 continuousWithinAt_const
    (h2.mono Ioo_subset_Icc_self) h1
  rw [heq a haI] at h4
  linarith

end Part8
