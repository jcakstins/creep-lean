module

public import CrackTipEnergy.Rotation

/-!
# The mean flux at a small radius

The part of the flux with the strains is integrable and small, the part with the rotation has the
integral zero. So the weighted mean of the flux over the circles between `r/2` and `r` is bounded by
the stress and the strain in the ring (`mean_flux_le`), and it vanishes with `r` for `n ≥ 3`
(`mean_flux_small`). Here the mean is an integral over the plane.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ} {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}
variable {t b C a : ℝ} {ψ : ℝ × ℝ → ℝ}

theorem measurable_annulus (r : ℝ) : MeasurableSet (annulus r) := by
  have : annulus r = {p : ℝ × ℝ | r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2} ∩
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < r ^ 2} := by
    ext p
    simp [annulus]
  rw [this]
  exact (measurableSet_lt measurable_const (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) measurable_const)

theorem measurable_cutoff (hκ : IsWeight κ κ₁ κ₂ H) (r : ℝ) :
    Measurable (w₁ κ r) ∧ Measurable (w₂ κ r) ∧ Measurable (w₁₁ κ κ₁ r) ∧ Measurable (w₁₂ κ₁ r) ∧
    Measurable (w₂₂ κ κ₁ r) := by
  have mκ := hκ.continuous.measurable
  have mκ₁ := hκ.continuous_deriv.measurable
  have ms : Measurable (sq r) := by
    unfold sq
    fun_prop
  unfold w₁ w₂ w₁₁ w₁₂ w₂₂
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

theorem measurable_fields (hc : IsPlaneCrack E ν A v n R F) :
    Measurable (F.energy E ν) ∧ Measurable F.uxx ∧ Measurable F.uxy ∧ Measurable F.uyx ∧
    Measurable F.uyy := by
  obtain ⟨n1, n2, n3, n4, -⟩ := hc.measurable
  refine ⟨?_, measurable_fderiv_apply_const ℝ F.ux (1, 0),
    measurable_fderiv_apply_const ℝ F.ux (0, 1), measurable_fderiv_apply_const ℝ F.uy (1, 0),
    measurable_fderiv_apply_const ℝ F.uy (0, 1)⟩
  unfold PlaneFields.energy PlaneFields.exx PlaneFields.eyy PlaneFields.ezz PlaneFields.exy
  fun_prop

theorem aemeasurable_force (d : RingData E ν F R r t b C a ψ) :
    AEMeasurable ψ (volume.restrict (annulus r)) := by
  have h1 : (annulus r ∩ {p : ℝ × ℝ | p.2 ≠ 0} : Set (ℝ × ℝ)) =ᵐ[volume] annulus r := by
    filter_upwards [ae_line] with p hp
    exact ⟨fun h => h.1, fun h => ⟨h, by simpa using hp⟩⟩
  rw [← Measure.restrict_congr_set h1]
  refine ContinuousOn.aemeasurable (fun p hp => ?_) ((measurable_annulus r).inter ?_)
  · have hrR : r ^ 2 < R ^ 2 := by nlinarith [d.hrR, d.hr]
    have := d.deriv p (by simpa using hp.2) ((mem_annulus.1 hp.1).2.trans hrR)
    exact this.continuousAt.continuousWithinAt
  · exact (measurableSet_eq_fun measurable_snd measurable_const).compl

theorem aemeasurable_strainPart (hκ : IsWeight κ κ₁ κ₂ H) (hc : IsPlaneCrack E ν A v n R F)
    (d : RingData E ν F R r t b C a ψ) :
    AEMeasurable (strainPart κ κ₁ E ν r F ψ) (volume.restrict (annulus r)) := by
  have mψ := aemeasurable_force d
  obtain ⟨m1, m2, m3, m4, m5⟩ := measurable_cutoff hκ r
  obtain ⟨u0, u1, u2, u3, u4⟩ := measurable_fields hc
  obtain ⟨n1, n2, n3, n4, -⟩ := hc.measurable
  have := m1.aemeasurable (μ := volume.restrict (annulus r))
  have := m2.aemeasurable (μ := volume.restrict (annulus r))
  have := m3.aemeasurable (μ := volume.restrict (annulus r))
  have := m4.aemeasurable (μ := volume.restrict (annulus r))
  have := m5.aemeasurable (μ := volume.restrict (annulus r))
  unfold strainPart
  fun_prop

/-- The integral of the bound of the strain over a square. -/
theorem strain_bound_integral (hr : 0 < r) (ha : -1 < a) :
    IntegrableOn (fun p : ℝ × ℝ => C + |p.2| ^ a) (Icc (-r) r ×ˢ Icc (-r) r) ∧
    ∫ p in Icc (-r) r ×ˢ Icc (-r) r, (C + |p.2| ^ a) = 4 * r * (r * C + r ^ (a + 1) / (a + 1)) := by
  have hrr : -r ≤ r := by linarith
  set e : ℝ → ℝ := fun y => C + |y| ^ a with he
  have eint : IntervalIntegrable e volume (-r) r :=
    intervalIntegrable_const.add (intervalIntegrable_abs_rpow ha _ _)
  have eval : ∫ y in Icc (-r) r, e y = 2 * (r * C + r ^ (a + 1) / (a + 1)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrr,
      intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_abs_rpow ha _ _),
      intervalIntegral.integral_const, integral_abs_rpow ha hr, smul_eq_mul]
    ring
  have eon : IntegrableOn e (Icc (-r) r) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hrr).1 eint
  constructor
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.comp_snd eon _
  · have h1 : (volume.restrict (Icc (-r) r)).real univ = 2 * r := by
      rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hrr]
      ring
    have h2 := integral_fun_snd (μ := volume.restrict (Icc (-r) r))
      (ν := volume.restrict (Icc (-r) r)) e
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, h1, eval, smul_eq_mul] at h2
    rw [h2]
    ring

/-- **Mean flux at a given radius**, bounded by the stress and the strain in the ring. -/
theorem mean_flux_le (hκ : IsWeight κ κ₁ κ₂ H) (hc : IsPlaneCrack E ν A v n R F)
    (d : RingData E ν F R r t b C a ψ) (ha : -1 < a) :
    Integrable (fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p) ∧
    |∫ p, 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p| ≤
      452 * H * t * (r * C + r ^ (a + 1) / (a + 1)) := by
  have hr := d.hr
  have ht := d.ht
  have hC := d.hC
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  have hHt : 0 ≤ H * t / r := by positivity
  obtain ⟨eS, eSval⟩ := strain_bound_integral (C := C) hr ha
  set S : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r with hS
  have QS : annulus r ⊆ S := by
    intro p hp
    have h2 := (mem_annulus.1 hp).2
    exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hr.le),
      abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hr.le)⟩
  have hae : ∀ᵐ p ∂(volume.restrict (annulus r)), p ∈ annulus r ∧ p.2 ≠ 0 :=
    (ae_restrict_mem (measurable_annulus r)).and (ae_restrict_of_ae ae_line)
  have eQ := (eS.mono_set QS).const_mul (113 * (H * t / r))
  have iN : IntegrableOn (strainPart κ κ₁ E ν r F ψ) (annulus r) := by
    refine eQ.mono' (aemeasurable_strainPart hκ hc d).aestronglyMeasurable ?_
    filter_upwards [hae] with p hp using strainPart_bound hκ d hp.2
  obtain ⟨m1, m2, m3, m4, m5⟩ := measurable_cutoff hκ r
  obtain ⟨u0, u1, u2, u3, u4⟩ := measurable_fields hc
  obtain ⟨n1, n2, n3, n4, -⟩ := hc.measurable
  have mix : ∀ p ∈ annulus r, p.2 ≠ 0 → ∀ x y : ℝ, |x| ≤ t → |y| ≤ t →
      |w₁ κ r p * x + w₂ κ r p * y| ≤ 4 * (H * t / r) := by
    intro p hp hp2 x y hx hy
    obtain ⟨c1, c2, -⟩ := cutoff_bound hκ hr p
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 2 * H / r * t + 2 * H / r * t := by gcongr
      _ = _ := by ring
  have iR : IntegrableOn (fun p => w₁ κ r p * F.energy E ν p
      - (w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p) (annulus r) := by
    have hm : Measurable (fun p => w₁ κ r p * F.energy E ν p
        - (w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p) := by fun_prop
    refine eQ.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hae] with p hp
    obtain ⟨b1, b2, b3, b4, -⟩ := d.size p hp.1 hp.2
    obtain ⟨s1, s2, s3, s4⟩ := d.strain p hp.1 hp.2
    obtain ⟨c1, c2, -⟩ := cutoff_bound hκ hr p
    have he0 : 0 ≤ |p.2| ^ a := by positivity
    calc _ ≤ |w₁ κ r p * F.energy E ν p|
          + |(w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p| := abs_sub _ _
        _ ≤ 2 * H / r * (5 / 2 * t * C) + 4 * (H * t / r) * (C + |p.2| ^ a) := by
          rw [abs_mul, abs_mul]
          have := mix p hp.1 hp.2 _ _ b1 b3
          gcongr
        _ = 9 * (H * t / r) * C + 4 * (H * t / r) * |p.2| ^ a := by ring
        _ ≤ 113 * (H * t / r) * C + 113 * (H * t / r) * |p.2| ^ a := by gcongr <;> norm_num
        _ = _ := by ring
  have iX : IntegrableOn (fun p => (w₁ κ r p * F.σxy p + w₂ κ r p * F.σyy p) * F.uyx p)
      (annulus r) := by
    have hu : IntegrableOn F.uyx (annulus r) :=
      (hc.integrable (r / 2) ⟨by positivity, by linarith [d.hrR]⟩).mono_set fun p hp => by
        have := mem_annulus.1 hp
        have hrR : r ^ 2 < R ^ 2 := by nlinarith [d.hrR]
        simp only [mem_ofPred_eq]
        exact ⟨by nlinarith, this.2.trans hrR⟩
    have hm : Measurable (fun p => w₁ κ r p * F.σxy p + w₂ κ r p * F.σyy p) := by fun_prop
    refine Integrable.bdd_mul (c := 4 * (H * t / r)) hu hm.aestronglyMeasurable ?_
    filter_upwards [hae] with p hp
    obtain ⟨b1, b2, b3, b4, -⟩ := d.size p hp.1 hp.2
    exact mix p hp.1 hp.2 _ _ b3 b2
  have iD : IntegrableOn (rotPart κ κ₁ r F ψ) (annulus r) := by
    refine ((iN.sub iR).add iX).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, strainPart, rotPart]
    ring
  have supp : ∀ {f : ℝ × ℝ → ℝ}, (∀ p ∉ annulus r, f p = 0) → Function.support f ⊆ annulus r :=
    fun hf p hp => by
      by_contra h
      exact hp (hf p h)
  have N0 : ∀ p ∉ annulus r, strainPart κ κ₁ E ν r F ψ p = 0 :=
    fun p hp => (parts_zero hκ hr ψ hp).1
  have D0 : ∀ p ∉ annulus r, rotPart κ κ₁ r F ψ p = 0 :=
    fun p hp => (parts_zero (E := E) (ν := ν) hκ hr ψ hp).2
  have iDS : IntegrableOn (rotPart κ κ₁ r F ψ) S :=
    ((integrableOn_iff_integrable_of_support_subset (supp D0)).1 iD).integrableOn
  have hDzero : ∫ p, rotPart κ κ₁ r F ψ p = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => D0 p fun h => hp (QS h))]
    exact integral_rotPart hκ hc d iDS
  have hf : (fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p)
      = fun p => strainPart κ κ₁ E ν r F ψ p - rotPart κ κ₁ r F ψ p := funext (flux_split ψ)
  have iN' := (integrableOn_iff_integrable_of_support_subset (supp N0)).1 iN
  have iD' := (integrableOn_iff_integrable_of_support_subset (supp D0)).1 iD
  rw [hf]
  refine ⟨iN'.sub iD', ?_⟩
  rw [integral_sub iN' iD', hDzero, sub_zero, ← setIntegral_eq_integral_of_forall_compl_eq_zero N0]
  calc |∫ p in annulus r, strainPart κ κ₁ E ν r F ψ p|
      ≤ ∫ p in annulus r, 113 * (H * t / r) * (C + |p.2| ^ a) := by
        have key : ∀ᵐ p ∂(volume.restrict (annulus r)),
            ‖strainPart κ κ₁ E ν r F ψ p‖ ≤ 113 * (H * t / r) * (C + |p.2| ^ a) := by
          filter_upwards [hae] with p hp using strainPart_bound hκ d hp.2
        exact norm_integral_le_of_norm_le eQ key
    _ ≤ ∫ p in S, 113 * (H * t / r) * (C + |p.2| ^ a) :=
        setIntegral_mono_set (eS.const_mul _) (ae_of_all _ fun p => by positivity)
          (Eventually.of_forall fun p hp => QS hp)
    _ = _ := by
      rw [integral_const_mul, eSval]
      field_simp
      ring

/-- **The mean flux vanishes at the tip** for `n ≥ 3`. -/
theorem mean_flux_small (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hκ : IsWeight κ κ₁ κ₂ H) (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, Integrable (fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p) ∧
      |∫ p, 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p| < η := by
  have hn1 : 0 < n + 1 := by linarith
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  obtain ⟨M, hM0, hM⟩ := plane_creep_bound h hc hA hv (by linarith) hR
  set a₀ := 1 - 2 * n / (n + 1) with ha₀
  set q := 2 / (n + 1) with hq
  have ha1 : a₀ + 1 = q := by
    rw [ha₀, hq]
    field_simp
    ring
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 2 := by
    rw [hq, div_le_div_iff₀ hn1 two_pos]
    linarith
  set ce := (1 + 2 * |ν|) / E with hce
  have hce0 : 0 ≤ ce := by positivity
  set B := 452 * H * (16 * ce + 4 * M + 4 / q) + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨δ, hδ, hs⟩ := h.scalar.small (by linarith) hR (ε := min 1 (η / (2 * B))) (by positivity)
  set ε := min 1 (η / (2 * B)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  refine ⟨min (min δ 1) (R / 2), by have := hδ.1; positivity, fun r hr => ?_⟩
  have hr0 := hr.1
  have hrδ : r < δ := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr1 : r < 1 := hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrR : r < R / 2 := hr.2.trans_le (min_le_right _ _)
  obtain ⟨ψ, b, d⟩ := exists_ringData h hc hE (by linarith) hR hM0 hM hr0 hrR
  obtain ⟨g1, g2⟩ := mean_flux_le hκ hc d (by linarith)
  refine ⟨g1, g2.trans_lt ?_⟩
  set t := T (r / 4) with ht
  have ht0 : 0 ≤ t := d.ht
  have htle : t ≤ 4 * ε * r ^ (-q) := by
    have h1 := hs (r / 4) ⟨by positivity, by linarith⟩
    have h2 : (r / 4) ^ (-q) ≤ 4 * r ^ (-q) := by
      rw [div_rpow hr0.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_inv_eq_mul,
        mul_comm]
      gcongr
      calc (4:ℝ) ^ q ≤ 4 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := rpow_one _
    calc t ≤ ε * (r / 4) ^ (-q) := h1
      _ ≤ ε * (4 * r ^ (-q)) := by gcongr
      _ = _ := by ring
  have p1 : r ^ (-q) * r ≤ 1 := by
    rw [← rpow_add_one hr0.ne']
    exact rpow_le_one hr0.le hr1.le (by linarith)
  have p2 : r ^ (-q) * r ^ (-q) * r ≤ 1 := by
    rw [← rpow_add hr0, ← rpow_add_one hr0.ne']
    exact rpow_le_one hr0.le hr1.le (by linarith)
  have p3 : r ^ (-q) * r ^ q = 1 := by rw [← rpow_add hr0, neg_add_cancel, rpow_zero]
  have k1 : t * r ≤ 4 * ε := by
    calc t * r ≤ 4 * ε * r ^ (-q) * r := by gcongr
      _ = 4 * ε * (r ^ (-q) * r) := by ring
      _ ≤ 4 * ε * 1 := by gcongr
      _ = _ := mul_one _
  have k2 : t * t * r ≤ 16 * ε := by
    calc t * t * r ≤ (4 * ε * r ^ (-q)) * (4 * ε * r ^ (-q)) * r := by gcongr
      _ = 16 * ε * ε * (r ^ (-q) * r ^ (-q) * r) := by ring
      _ ≤ 16 * ε * 1 * 1 := by gcongr
      _ = _ := by ring
  have k3 : t * r ^ q ≤ 4 * ε := by
    calc t * r ^ q ≤ 4 * ε * r ^ (-q) * r ^ q := by gcongr
      _ = 4 * ε * (r ^ (-q) * r ^ q) := by ring
      _ = _ := by rw [p3, mul_one]
  rw [ha1]
  calc 452 * H * t * (r * (ce * t + M) + r ^ q / q)
      = 452 * H * (ce * (t * t * r) + M * (t * r) + (t * r ^ q) / q) := by ring
    _ ≤ 452 * H * (ce * (16 * ε) + M * (4 * ε) + 4 * ε / q) := by gcongr
    _ = ε * (452 * H * (16 * ce + 4 * M + 4 / q)) := by ring
    _ ≤ ε * B := by
      gcongr
      rw [hB]
      linarith
    _ ≤ η / (2 * B) * B := by
      gcongr
      exact min_le_right _ _
    _ = η / 2 := by field_simp
    _ < η := by linarith

end GrowingCrack
