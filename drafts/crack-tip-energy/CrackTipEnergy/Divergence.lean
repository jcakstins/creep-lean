module

public import Mathlib

/-!
# A divergence without net sum in a cut plane

The divergence theorem for a field that is differentiable off the line `y = 0`. If no flux jumps
over the line and the field vanishes on the edge of a square, the integral of its divergence over
the square is zero (`integral_div_eq_zero`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

theorem ae_line : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
  have : (volume : Measure (ℝ × ℝ)) (univ ×ˢ {0}) = 0 := by simp [Measure.volume_eq_prod]
  rw [ae_iff]
  convert this using 2
  ext p
  simp

theorem continuousAt_line {f : ℝ × ℝ → ℝ} {x y : ℝ} (h : ContinuousAt f (x, y)) :
    ContinuousAt (fun s => f (s, y)) x :=
  ContinuousAt.comp (f := fun s : ℝ => (s, y)) h (by fun_prop)

/-- No net divergence in the plane cut along `y = 0`, if nothing jumps over the cut. -/
theorem integral_div_eq_zero {K G D : ℝ × ℝ → ℝ} {K' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {L C : ℝ}
    (hL : 0 < L) (hK : ∀ p : ℝ × ℝ, p.2 ≠ 0 → HasFDerivAt K (K' p) p)
    (hG : ∀ p : ℝ × ℝ, p.2 ≠ 0 → HasFDerivAt G (G' p) p)
    (hD : ∀ p : ℝ × ℝ, p.2 ≠ 0 → K' p (1, 0) + G' p (0, 1) = D p)
    (hK0 : ∀ y, K (L, y) = 0 ∧ K (-L, y) = 0) (hG0 : ∀ x, G (x, L) = 0 ∧ G (x, -L) = 0)
    (hi : IntegrableOn D (Icc (-L) L ×ˢ Icc (-L) L)) (hC : ∀ p : ℝ × ℝ, p.2 ≠ 0 → |G p| ≤ C)
    (hj : ∀ x, x ≠ 0 → Tendsto (fun y => G (x, y) - G (x, -y)) (𝓝[>] 0) (𝓝 0)) :
    ∫ p in Icc (-L) L ×ˢ Icc (-L) L, D p = 0 := by
  set S : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc (-L) L with hS
  -- the integral over a rectangle that does not meet the line `y = 0`
  have rect : ∀ c d : ℝ, c ≤ d → -L ≤ c → d ≤ L → (∀ y ∈ Icc c d, y ≠ 0) →
      ∫ p in Icc (-L) L ×ˢ Icc c d, D p =
        (∫ x in (-L)..L, G (x, d)) - ∫ x in (-L)..L, G (x, c) := by
    intro c d hcd hc hd h0
    have hsub : Icc (-L) L ×ˢ Icc c d ⊆ S := prod_mono le_rfl (Icc_subset_Icc hc hd)
    have hm : MeasurableSet (Icc (-L) L ×ˢ Icc c d) := measurableSet_Icc.prod measurableSet_Icc
    have hprod : Icc ((-L, c) : ℝ × ℝ) (L, d) = Icc (-L) L ×ˢ Icc c d := (Icc_prod_Icc _ _ _ _).symm
    have hcongr : EqOn (fun p => K' p (1, 0) + G' p (0, 1)) D (Icc (-L) L ×ˢ Icc c d) :=
      fun p hp => hD p (h0 p.2 hp.2)
    have := integral_divergence_prod_Icc_of_hasFDerivAt_of_le K G K' G' (-L, c) (L, d)
      ⟨by simp only; linarith, hcd⟩
      (fun p hp => ((hK p (h0 p.2 (hprod ▸ hp).2)).continuousAt).continuousWithinAt)
      (fun p hp => ((hG p (h0 p.2 (hprod ▸ hp).2)).continuousAt).continuousWithinAt)
      (fun p hp => hK p (h0 p.2 (Ioo_subset_Icc_self hp.2)))
      (fun p hp => hG p (h0 p.2 (Ioo_subset_Icc_self hp.2)))
      (by rw [hprod]; exact ((hi.mono_set hsub).congr_fun hcongr.symm hm))
    rw [hprod, setIntegral_congr_fun hm hcongr] at this
    simpa [hK0] using this
  -- the plane without a strip of the height `2δ`
  have hcut : ∀ δ ∈ Ioo 0 L, ∫ p in S, {p : ℝ × ℝ | δ ≤ |p.2|}.indicator D p
      = -∫ x in (-L)..L, (G (x, δ) - G (x, -δ)) := by
    intro δ hδ
    have hGc : ∀ y : ℝ, y ≠ 0 → IntervalIntegrable (fun x => G (x, y)) volume (-L) L := fun y hy =>
      (continuous_iff_continuousAt.2 fun x =>
        continuousAt_line (hG (x, y) hy).continuousAt).intervalIntegrable _ _
    have hset : S ∩ {p : ℝ × ℝ | δ ≤ |p.2|} =
        Icc (-L) L ×ˢ Icc δ L ∪ Icc (-L) L ×ˢ Icc (-L) (-δ) := by
      ext ⟨x, y⟩
      simp only [hS, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq, mem_union, le_abs]
      have := hδ.1
      have := hδ.2
      constructor
      · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
        · exact Or.inl ⟨h1, h3, h2.2⟩
        · exact Or.inr ⟨h1, h2.1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith [h2.1], h2.2⟩, Or.inl h2.1⟩
        · exact ⟨⟨h1, h2.1, by linarith [h2.2]⟩, Or.inr (by linarith [h2.2])⟩
    have hm : MeasurableSet {p : ℝ × ℝ | δ ≤ |p.2|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hd : Disjoint (Icc (-L) L ×ˢ Icc δ L) (Icc (-L) L ×ˢ Icc (-L) (-δ)) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have := h1.2.1
      have := h2.2.2
      have := hδ.1
      simp only at *
      linarith
    rw [setIntegral_indicator hm, hset,
      setIntegral_union hd (measurableSet_Icc.prod measurableSet_Icc)
        (hi.mono_set (prod_mono le_rfl (Icc_subset_Icc (by linarith [hδ.1]) le_rfl)))
        (hi.mono_set (prod_mono le_rfl (Icc_subset_Icc le_rfl (by linarith [hδ.1])))),
      rect δ L hδ.2.le (by linarith [hδ.1]) le_rfl
        (fun y hy => (hδ.1.trans_le hy.1).ne'),
      rect (-L) (-δ) (by linarith [hδ.2]) le_rfl (by linarith [hδ.1])
        (fun y hy => ne_of_lt (by linarith [hδ.1, hy.2])),
      intervalIntegral.integral_sub (hGc δ hδ.1.ne') (hGc (-δ) (neg_ne_zero.2 hδ.1.ne'))]
    simp only [hG0, intervalIntegral.integral_zero]
    ring
  -- the strip shrinks to the line `y = 0`
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 L := Ioo_mem_nhdsGT hL
  have l1 : Tendsto (fun δ => ∫ p in S, {p : ℝ × ℝ | δ ≤ |p.2|}.indicator D p) (𝓝[>] 0)
      (𝓝 (∫ p in S, D p)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖D p‖) ?_ ?_ hi.norm ?_
    · exact Eventually.of_forall fun δ => hi.aestronglyMeasurable.indicator
        (measurableSet_le measurable_const (by fun_prop))
    · exact Eventually.of_forall fun δ => ae_of_all _ fun p => norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_of_ae ae_line] with p hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hp)] with δ hδ
      rw [indicator_of_mem]
      exact hδ.2.le
  have l2 : Tendsto (fun δ => -∫ x in (-L)..L, (G (x, δ) - G (x, -δ))) (𝓝[>] 0)
      (𝓝 (-∫ _x in (-L)..L, (0:ℝ))) := by
    refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * C) ?_ ?_
      intervalIntegrable_const ?_).neg
    · filter_upwards [hev] with δ hδ
      have hc : ∀ y : ℝ, y ≠ 0 → Continuous fun x => G (x, y) := fun y hy =>
        continuous_iff_continuousAt.2 fun x => continuousAt_line (hG (x, y) hy).continuousAt
      exact ((hc δ hδ.1.ne').sub (hc (-δ) (neg_ne_zero.2 hδ.1.ne'))).aestronglyMeasurable
    · filter_upwards [hev] with δ hδ
      refine ae_of_all _ fun x _ => ?_
      have a1 := hC (x, δ) hδ.1.ne'
      have a2 := hC (x, -δ) (by simpa using hδ.1.ne')
      exact (abs_sub _ _).trans (by linarith)
    · have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with x hx _ using hj x hx
  have := tendsto_nhds_unique (l1.congr' (hev.mono hcut)) l2
  simpa using this

end GrowingCrack
