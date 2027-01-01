module

public import CreepExponent.History

/-!
# A history made smaller and faster

A history at one stress, made `c` times as small and `c ^ (m + 1)` times as fast, is a history at
`c` times the stress. The creep rates of the cell and of the material follow from it.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace CreepExponent

variable {E Ω ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Ω]

/-- A zoom by `c` and one by `1 / c` leave the setting as it was. -/
theorem Setting.zoom_inv (S : Setting ι κ) {c : ℝ} (hc : 0 < c) : (S.zoom c).zoom c⁻¹ = S := by
  cases S
  simp only [Setting.zoom, Setting.mk.injEq]
  refine ⟨by field_simp, by field_simp, by ext; field_simp, by ext; field_simp⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
/-- A picture `c` times as small and then `1 / c` times as small is the picture. -/
theorem shrink_inv {c : ℝ} (hc : 0 < c) (s : State E Ω) : shrink c⁻¹ (shrink c s) = s := by
  obtain ⟨a, b, w⟩ := s
  simp [shrink, smul_smul, hc.ne']

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
/-- The same in the other order. -/
theorem shrink_inv' {c : ℝ} (hc : 0 < c) (s : State E Ω) : shrink c (shrink c⁻¹ s) = s := by
  simpa using shrink_inv (inv_pos.2 hc) s

/-- To make a picture smaller is measurable, so that the probabilities of the states pass on to the
smaller pictures. -/
theorem measurable_shrink (c : ℝ) :
    Measurable (shrink c : State E Ω → State E Ω) := by
  refine measurable_fst.prodMk (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
  refine Measurable.of_eval fun i => ?_
  exact ((continuous_const_smul c⁻¹).measurable).comp
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))

/-- The history `x`, `c` times as small and `a` times as fast. Below `a` is `c ^ (m + 1)`. -/
def quick (c a : ℝ) (x : ℝ → State E Ω) (t : ℝ) : State E Ω := shrink c (x (a * t))

omit [BorelSpace E] in
/-- The strain rate of the faster history. -/
theorem strainRate_quick {A : Law E Ω ι κ} {m c : ℝ} (hA : A.Covariant m) (hc : 0 < c)
    (S : Setting ι κ) (a : ℝ) (x : ℝ → State E Ω) (t : ℝ) :
    strainRate A (S.zoom c) (quick c a x) t = c ^ (m + 2) * strainRate A S x (a * t) := by
  have h2 : c ^ (m + 2) = c ^ m * c ^ 2 := by
    rw [Real.rpow_add hc]; norm_num
  simp only [strainRate, quick, hA.velocity c hc, map_smul, smul_eq_mul, ← Finset.mul_sum]
  simp only [shrink, Setting.zoom, h2, div_pow]
  rcases eq_or_ne S.cell 0 with h | h
  · simp [h]
  · field_simp

omit [BorelSpace E] in
/-- The strain of the faster history is `c` times that of the first one at the corresponding
time. -/
theorem strain_quick {A : Law E Ω ι κ} {m c : ℝ} (hA : A.Covariant m) (hc : 0 < c)
    (S : Setting ι κ) (J : Set ℝ) (y x : ℝ → State E Ω) (t : ℝ) :
    strain A (S.zoom c) {t | c ^ (m + 1) * t ∈ J} (quick c (c ^ (m + 1)) y)
      (quick c (c ^ (m + 1)) x) t = c * strain A S J y x (c ^ (m + 1) * t) := by
  have ha : 0 < c ^ (m + 1) := Real.rpow_pos_of_pos hc _
  have h2 : c ^ (m + 2) = c * c ^ (m + 1) := by
    rw [show m + 2 = 1 + (m + 1) by ring, Real.rpow_add hc, Real.rpow_one]
  have motion : ∫ s in (0 : ℝ)..t, strainRate A (S.zoom c) (quick c (c ^ (m + 1)) x) s
      = c * ∫ s in (0 : ℝ)..c ^ (m + 1) * t, strainRate A S x s := by
    simp only [strainRate_quick hA hc, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun s => strainRate A S x s) ha.ne', smul_eq_mul,
      mul_zero, h2]
    field_simp
  have events : ∑ᶠ s ∈ {t | c ^ (m + 1) * t ∈ J} ∩ Icc 0 t,
      A.slip (S.zoom c) (quick c (c ^ (m + 1)) y s) (quick c (c ^ (m + 1)) x s) /
        (S.zoom c).cell ^ 2
      = ∑ᶠ s ∈ J ∩ Icc 0 (c ^ (m + 1) * t), c * (A.slip S (y s) (x s) / S.cell ^ 2) := by
    refine finsum_mem_eq_of_bijOn (fun s => c ^ (m + 1) * s) ⟨?_, ?_, ?_⟩ fun s _ => ?_
    · exact fun s hs => ⟨hs.1, mul_nonneg ha.le hs.2.1, mul_le_mul_of_nonneg_left hs.2.2 ha.le⟩
    · exact (mul_right_injective₀ ha.ne').injOn
    · refine fun s hs => ⟨(c ^ (m + 1))⁻¹ * s, ⟨?_, ?_, ?_⟩, ?_⟩
      · simpa [mul_inv_cancel_left₀ ha.ne'] using hs.1
      · exact mul_nonneg (inv_pos.2 ha).le hs.2.1
      · rw [inv_mul_le_iff₀ ha]; exact hs.2.2
      · simp [mul_inv_cancel_left₀ ha.ne']
    · simp only [quick, hA.slip c hc]
      simp only [Setting.zoom, div_pow]
      rcases eq_or_ne S.cell 0 with h | h
      · simp [h]
      · have := hc.ne'
        field_simp
  rw [strain, strain, motion, events, mul_add, ← smul_eq_mul (a := c) (b := finsum _),
    smul_finsum]
  congr 1
  refine finsum_congr fun s => ?_
  rw [smul_finsum]
  simp

omit [BorelSpace E] in
/-- **The picture stays the same.** A history at one stress, made `c` times as small and
`c ^ (m + 1)` times as fast, is a history at `c` times the stress. -/
theorem IsHistory.zoom {A : Law E Ω ι κ} {m c : ℝ} (hA : A.Covariant m) (hc : 0 < c)
    {S : Setting ι κ} {J : Set ℝ} {y x : ℝ → State E Ω} (h : IsHistory A S J y x) :
    IsHistory A (S.zoom c) {t | c ^ (m + 1) * t ∈ J} (quick c (c ^ (m + 1)) y)
      (quick c (c ^ (m + 1)) x) := by
  set a := c ^ (m + 1) with ha'
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have cont : Continuous fun t : ℝ => a * t := continuous_const.mul continuous_id
  have toR : ∀ t, Tendsto (fun s : ℝ => a * s) (𝓝[>] t) (𝓝[>] (a * t)) := fun t =>
    tendsto_nhdsWithin_iff.2 ⟨(cont.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_lt_mul_of_pos_left hs ha⟩
  have toL : ∀ t, Tendsto (fun s : ℝ => a * s) (𝓝[<] t) (𝓝[<] (a * t)) := fun t =>
    tendsto_nhdsWithin_iff.2 ⟨(cont.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_lt_mul_of_pos_left hs ha⟩
  refine ⟨fun T => ?_, fun t ht => ?_, fun t ht hJ => ?_, fun t ht hJ => ⟨?_, fun i hi => ?_⟩,
    fun t ht => ⟨?_, fun i hi => ?_⟩, fun t ht => ?_, fun T hT => ?_⟩
  · refine Finite.of_finite_image (f := fun t => a * t) ((h.finite (a * T)).subset ?_)
      (mul_right_injective₀ ha.ne').injOn
    rintro _ ⟨t, ⟨htJ, h0, hT⟩, rfl⟩
    exact ⟨htJ, by positivity, mul_le_mul_of_nonneg_left hT ha.le⟩
  · exact (mul_pos_iff_of_pos_left ha).1 (h.positive _ ht)
  · exact hA.calm c hc _ _ (h.calm _ (by positivity) hJ)
  · exact (cont.tendsto t).eventually (h.motion _ (by positivity) hJ).1
  · have h1 := (h.motion _ (by positivity) hJ).2 i hi
    have h2 : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    have h3 := (h1.scomp t h2).const_smul c⁻¹
    have e : c⁻¹ • a • A.velocity S (x (a * t)) i
        = A.velocity (S.zoom c) (quick c a x t) i := by
      rw [quick, hA.velocity c hc, smul_smul, ha', Real.rpow_add hc, Real.rpow_one]
      congr 1; field_simp
    rw [← e]; exact h3
  · exact (toR t).eventually (h.right _ (by positivity)).1
  · exact (((h.right _ (by positivity)).2 i hi).comp (toR t)).const_smul c⁻¹
  · obtain ⟨hb, h1, h2⟩ := h.jump _ ht
    exact ⟨hA.event c hc _ _ _ hb, (toL t).eventually h1,
      fun i hi => ((h2 i hi).comp (toL t)).const_smul c⁻¹⟩
  · have h1 := (h.integrable (a * T) (by positivity)).comp_mul_left (c := a)
    simp only [zero_div, mul_div_cancel_left₀ T ha.ne'] at h1
    exact (h1.const_mul (c ^ (m + 2))).congr fun t _ => (strainRate_quick hA hc S a x t).symm

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
/-- A history made smaller and faster, and then larger and slower, is the history. -/
theorem quick_inv {c : ℝ} (hc : 0 < c) (m : ℝ) (x : ℝ → State E Ω) :
    quick c (c ^ (m + 1)) (quick c⁻¹ (c⁻¹ ^ (m + 1)) x) = x := by
  funext t
  have : c⁻¹ ^ (m + 1) * (c ^ (m + 1) * t) = t := by
    rw [Real.inv_rpow hc.le]; field_simp [(Real.rpow_pos_of_pos hc (m + 1)).ne']
  simp [quick, this, shrink_inv' hc]

/-- The creep rate of a cell that is `c` times as small at `c` times the stress, with lengths `c`
times as short and strengths `c` times as high. -/
theorem CreepRate.zoom {A : Law E Ω ι κ} {m c r : ℝ} (hA : A.Covariant m) (hc : 0 < c)
    {S : Setting ι κ} (h : CreepRate A S r) : CreepRate A (S.zoom c) (c ^ (m + 2) * r) := by
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  have ha : 0 < c ^ (m + 1) := Real.rpow_pos_of_pos hc _
  rw [CreepRate, hA.start c hc]
  have emb : MeasurableEmbedding (shrink c : State E Ω → State E Ω) :=
    MeasurableEquiv.measurableEmbedding ⟨⟨shrink c, shrink c⁻¹, shrink_inv hc, shrink_inv' hc⟩,
      measurable_shrink c, measurable_shrink c⁻¹⟩
  rw [emb.ae_map_iff]
  filter_upwards [h] with s ⟨⟨J, w, x, hx, h0⟩, hall⟩
  refine ⟨⟨_, _, _, hx.zoom hA hc, by simp [quick, h0]⟩, fun K w' y hy hy0 => ?_⟩
  have hz := hy.zoom hA hc'
  rw [S.zoom_inv hc] at hz
  have hlim := hall _ _ _ hz (by simp [quick, hy0, shrink_inv hc])
  set z := quick c⁻¹ (c⁻¹ ^ (m + 1)) y
  set v := quick c⁻¹ (c⁻¹ ^ (m + 1)) w'
  set I := {t | c⁻¹ ^ (m + 1) * t ∈ K}
  have hyz : y = quick c (c ^ (m + 1)) z := (quick_inv hc m y).symm
  have hwv : w' = quick c (c ^ (m + 1)) v := (quick_inv hc m w').symm
  have hKI : K = {t | c ^ (m + 1) * t ∈ I} := by
    ext t
    have : c⁻¹ ^ (m + 1) * (c ^ (m + 1) * t) = t := by
      rw [Real.inv_rpow hc.le]; field_simp
    simp [I, this]
  have h1 : Tendsto (fun t : ℝ => c ^ (m + 1) * t) atTop atTop := tendsto_id.const_mul_atTop ha
  refine ((hlim.comp h1).const_mul (c ^ (m + 2))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h2 : c ^ (m + 2) = c * c ^ (m + 1) := by
    rw [show m + 2 = 1 + (m + 1) by ring, Real.rpow_add hc, Real.rpow_one]
  rw [hyz, hwv, hKI, strain_quick hA hc, h2]
  simp only [Function.comp]
  field_simp

omit [BorelSpace E] in
/-- A cell has one creep rate. -/
theorem CreepRate.unique {A : Law E Ω ι κ} {S : Setting ι κ} {r r' : ℝ} (h : CreepRate A S r)
    (h' : CreepRate A S r') : r = r' := by
  have := A.prob S
  obtain ⟨s, ⟨⟨J, y, x, hx, h0⟩, h1⟩, _, h2⟩ := (h.and h').exists
  exact tendsto_nhds_unique (h1 J y x hx h0) (h2 J y x hx h0)

omit [BorelSpace E] in
/-- A material has one creep rate. -/
theorem BulkRate.unique {A : Law E Ω ι κ} {σ r r' : ℝ} {l : ι → ℝ} {p : κ → ℝ}
    (h : BulkRate A σ l p r) (h' : BulkRate A σ l p r') : r = r' := by
  obtain ⟨f, hf, hr⟩ := h
  obtain ⟨g, hg, hr'⟩ := h'
  refine tendsto_nhds_unique hr (hr'.congr' ?_)
  filter_upwards [hf, hg] with L h1 h2 using h2.unique h1

/-- The creep rate of the material at `c` times the stress, with lengths `c` times as short and
strengths `c` times as high. -/
theorem BulkRate.zoom {A : Law E Ω ι κ} {m c σ r : ℝ} {l : ι → ℝ} {p : κ → ℝ}
    (hA : A.Covariant m) (hc : 0 < c) (h : BulkRate A σ l p r) :
    BulkRate A (c * σ) (fun i => l i / c) (fun k => c * p k) (c ^ (m + 2) * r) := by
  obtain ⟨f, hf, hr⟩ := h
  have h1 : Tendsto (fun L : ℝ => c * L) atTop atTop := tendsto_id.const_mul_atTop hc
  refine ⟨fun L => c ^ (m + 2) * f (c * L), ?_, (hr.comp h1).const_mul _⟩
  filter_upwards [h1.eventually hf] with L hL
  have := hL.zoom hA hc
  simpa [Setting.zoom, mul_div_cancel_left₀ L hc.ne'] using this

end CreepExponent
