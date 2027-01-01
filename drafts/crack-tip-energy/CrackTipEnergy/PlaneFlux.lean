module

public import CrackTipEnergy.MeanFlux

/-!
# The energy flux for loading in the plane (T3)

`planeFlux` is the energy that flows to the tip through a circle, `meanFlux` its weighted mean over
the circles between `r/2` and `r`. For `n ≥ 3` the mean vanishes at the tip
(`meanFlux_tendsto_zero`), a limit of the flux can only be zero (`planeFlux_limit_eq_zero`), and a
flux that does not increase towards the tip vanishes there (`planeFlux_tendsto_zero`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ} {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}

/-- The density on a circle of the energy that flows to the tip: `U n_x - n·σ·∂u/∂x`, times the
radius. -/
noncomputable def planeDensity (E ν : ℝ) (F : PlaneFields) (r θ : ℝ) : ℝ :=
  (F.energy E ν (r * cos θ, r * sin θ) * cos θ
    - (F.σxx (r * cos θ, r * sin θ) * cos θ + F.σxy (r * cos θ, r * sin θ) * sin θ) *
      F.uxx (r * cos θ, r * sin θ)
    - (F.σxy (r * cos θ, r * sin θ) * cos θ + F.σyy (r * cos θ, r * sin θ) * sin θ) *
      F.uyx (r * cos θ, r * sin θ)) * r

/-- The energy that flows to the tip through the circle of radius `r`, per unit length and width of
new crack. -/
noncomputable def planeFlux (E ν : ℝ) (F : PlaneFields) (r : ℝ) : ℝ :=
  ∫ θ in (-π)..π, planeDensity E ν F r θ

/-- The weighted mean of the flux over the circles between `r/2` and `r`. -/
noncomputable def meanFlux (E ν : ℝ) (F : PlaneFields) (κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ ρ in (0:ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ

/-- In polar coordinates the integral over the plane is the mean of the flux over the circles. -/
theorem polar_link (hr : 0 < r) (hκ : IsWeight κ κ₁ κ₂ H)
    (hi : Integrable (fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p)) :
    (∀ᵐ ρ : ℝ, 0 < ρ → κ (ρ ^ 2 / r ^ 2) ≠ 0 →
      IntervalIntegrable (planeDensity E ν F ρ) volume (-π) π) ∧
    IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ)
      volume 0 r ∧
    meanFlux E ν F κ r = ∫ p, 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p := by
  set f : ℝ × ℝ → ℝ := fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p with hf
  have hpp : -π ≤ π := by linarith [pi_pos]
  have form : ∀ ρ θ : ℝ, ρ * f (ρ * cos θ, ρ * sin θ) =
      2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeDensity E ν F ρ θ := by
    intro ρ θ
    have : sq r (ρ * cos θ, ρ * sin θ) = ρ ^ 2 / r ^ 2 := by
      simp only [sq]
      congr 1
      nlinarith [sin_sq_add_cos_sq θ]
    simp only [hf, this, fluxTerm, planeDensity]
    ring
  have target : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  have hpol : IntegrableOn
      (fun q : ℝ × ℝ => 2 * q.1 / r ^ 2 * κ (q.1 ^ 2 / r ^ 2) * planeDensity E ν F q.1 q.2)
      (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (s := polarCoord.target) (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn f).1 hi.integrableOn
    rw [target] at h1
    refine h1.congr_fun (fun q hq => ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    have hq0 : 0 < q.1 := hq.1
    simp only [det_fderivPolarCoordSymm, smul_eq_mul, abs_of_pos hq0]
    exact form q.1 q.2
  have hprod := hpol
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
  have inner : ∀ ρ : ℝ,
      ∫ θ in Ioo (-π) π, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeDensity E ν F ρ θ
      = 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ := by
    intro ρ
    rw [integral_const_mul, planeFlux, intervalIntegral.integral_of_le hpp,
      integral_Ioc_eq_integral_Ioo]
  have hout := hprod.integral_prod_left
  simp only [inner] at hout
  have vanish : ∀ ρ ∈ Ioi r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ = 0 := by
    intro ρ hρ
    have hρ' : r < ρ := hρ
    have : ρ ^ 2 / r ^ 2 ∉ Ioo (1 / 4 : ℝ) 1 := fun h => by
      have := h.2
      rw [div_lt_one (by positivity)] at this
      nlinarith
    rw [(hκ.zero _ this).1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (ae_restrict_iff' measurableSet_Ioi).1 hprod.prod_right_ae
    filter_upwards [h1] with ρ h2 hρ hk
    have h3 := h2 hρ
    have hc : 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) ≠ 0 := mul_ne_zero (by positivity) hk
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpp]
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc) _).1 h3
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact IntegrableOn.mono_set hout Ioc_subset_Ioi_self
  · rw [meanFlux, intervalIntegral.integral_of_le hr.le, ← integral_comp_polarCoord_symm f, target]
    have h1 : ∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π, q.1 • f (polarCoord.symm q)
        = ∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
            2 * q.1 / r ^ 2 * κ (q.1 ^ 2 / r ^ 2) * planeDensity E ν F q.1 q.2 :=
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ => form q.1 q.2
    rw [h1, Measure.volume_eq_prod,
      setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hpol)]
    simp only [inner]
    rw [← Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (IntegrableOn.mono_set hout Ioc_subset_Ioi_self)
      (IntegrableOn.mono_set hout (Ioi_subset_Ioi hr.le)),
      setIntegral_congr_fun measurableSet_Ioi vanish]
    simp

/-- **Theorem 3a.** The mean of the energy flux over the circles between `r/2` and `r` vanishes with
`r`. -/
theorem meanFlux_tendsto_zero (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hκ : IsWeight κ κ₁ κ₂ H) (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) :
    (∀ᶠ r in 𝓝[>] 0, IntervalIntegrable
      (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ) volume 0 r) ∧
      Tendsto (meanFlux E ν F κ) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · obtain ⟨δ, hδ, hs⟩ := mean_flux_small h hc hκ hE hA hv hn hR one_pos
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr using (polar_link hr.1 hκ (hs r hr).1).2.1
  · rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, hs⟩ := mean_flux_small h hc hκ hE hA hv hn hR hη
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [(polar_link hr.1 hκ (hs r hr).1).2.2, dist_zero_right, norm_eq_abs]
    exact (hs r hr).2

/-- A weight exists: a bump with integral one, positive for `3/8 < s < 7/8`. -/
theorem exists_weight :
    ∃ κ κ₁ κ₂ H, IsWeight κ κ₁ κ₂ H ∧ (∀ s, 0 ≤ κ s) ∧ ∫ s in (0:ℝ)..1, κ s = 1 ∧
      ∀ s ∈ Ioo (3 / 8 : ℝ) (7 / 8), κ s ≠ 0 := by
  let f : ContDiffBump (5 / 8 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set κ : ℝ → ℝ := f.normed volume with hκ
  have smooth : ContDiff ℝ 2 κ := f.contDiff_normed
  have d1 : Differentiable ℝ κ := smooth.differentiable (by norm_num)
  have sm1 : ContDiff ℝ 1 (deriv κ) := by
    have : ContDiff ℝ (1 + 1) κ := by simpa [one_add_one_eq_two] using smooth
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have d2 : Differentiable ℝ (deriv κ) := sm1.differentiable (by norm_num)
  have ts : tsupport κ = Metric.closedBall (5 / 8) (1 / 4) := f.tsupport_normed_eq
  have cs : HasCompactSupport κ := f.hasCompactSupport_normed
  obtain ⟨H₁, h1⟩ := cs.exists_bound_of_continuous d1.continuous
  obtain ⟨H₂, h2⟩ := cs.deriv.exists_bound_of_continuous d2.continuous
  have out : ∀ s, s ∉ Ioo (1 / 4 : ℝ) 1 → s ∉ tsupport κ := by
    intro s hs hs'
    rw [ts, Metric.mem_closedBall, Real.dist_eq, abs_le] at hs'
    exact hs ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have k0 : ∀ s, s ∉ Ioo (1 / 4 : ℝ) 1 → κ s = 0 := fun s hs =>
    image_eq_zero_of_notMem_tsupport (out s hs)
  refine ⟨κ, deriv κ, deriv (deriv κ), max H₁ H₂,
    { d₁ := fun s => (d1 s).hasDerivAt
      d₂ := fun s => (d2 s).hasDerivAt
      zero := fun s hs => ⟨k0 s hs, ?_⟩
      bound := fun s => ⟨(h1 s).trans (le_max_left _ _), (h2 s).trans (le_max_right _ _)⟩ },
    f.nonneg_normed, ?_, ?_⟩
  · exact image_eq_zero_of_notMem_tsupport fun h => out s hs (tsupport_deriv_subset h)
  · rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact f.integral_normed
    · intro s hs
      exact k0 s fun h => hs ⟨by linarith [h.1], h.2.le⟩
  · intro s hs
    have : s ∈ Function.support κ := by
      rw [hκ, f.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact this

/-- The mean lies between the bounds of the flux. -/
theorem meanFlux_between (hκ : IsWeight κ κ₁ κ₂ H) (h0 : ∀ s, 0 ≤ κ s)
    (h1 : ∫ s in (0 : ℝ)..1, κ s = 1) (hr : 0 < r)
    (hi : IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ)
      volume 0 r)
    {a b : ℝ} (hab : ∀ ρ ∈ Ioo (r / 2) r, a ≤ planeFlux E ν F ρ ∧ planeFlux E ν F ρ ≤ b) :
    a ≤ meanFlux E ν F κ r ∧ meanFlux E ν F κ r ≤ b := by
  have cκ := hκ.continuous
  have cw : Continuous fun ρ : ℝ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) := by fun_prop
  
  have point : ∀ ρ ∈ Ioo 0 r, 0 ≤ 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) ∧
      (ρ ∈ Ioo (r / 2) r ∨ 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) = 0) := by
    intro ρ hρ
    refine ⟨mul_nonneg (by have := hρ.1; positivity) (h0 _), ?_⟩
    rcases lt_or_ge (r / 2) ρ with hρ2 | hρ2
    · exact Or.inl ⟨hρ2, hρ.2⟩
    · exact Or.inr (by rw [weight_zero hκ hr ⟨hρ.1.le, hρ2⟩, mul_zero])
  have const : ∀ c : ℝ, ∫ ρ in (0:ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * c = c := fun c => by
    rw [intervalIntegral.integral_mul_const, weight_total hκ h1 hr, one_mul]
  constructor
  · rw [← const a]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hr.le
      ((cw.mul_const a).intervalIntegrable _ _) hi fun ρ hρ => ?_
    obtain ⟨p0, p1 | p1⟩ := point ρ hρ
    · exact mul_le_mul_of_nonneg_left (hab ρ p1).1 p0
    · rw [p1, zero_mul, zero_mul]
  · rw [← const b]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hr.le hi
      ((cw.mul_const b).intervalIntegrable _ _) fun ρ hρ => ?_
    obtain ⟨p0, p1 | p1⟩ := point ρ hρ
    · exact mul_le_mul_of_nonneg_left (hab ρ p1).2 p0
    · rw [p1, zero_mul, zero_mul]

/-- **Theorem 3b.** If the energy flux has a limit at the tip, the limit is zero. -/
theorem planeFlux_limit_eq_zero (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) {G : ℝ}
    (hG : Tendsto (planeFlux E ν F) (𝓝[>] 0) (𝓝 G)) : G = 0 := by
  obtain ⟨κ, κ₁, κ₂, H, hκ, h0, h1, -⟩ := exists_weight
  obtain ⟨m1, m2⟩ := meanFlux_tendsto_zero h hc hκ hE hA hv hn hR
  refine tendsto_nhds_unique (?_ : Tendsto (meanFlux E ν F κ) (𝓝[>] 0) (𝓝 G)) m2
  rw [Metric.tendsto_nhds] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hG (ε / 2) (by positivity))
  filter_upwards [m1, Ioo_mem_nhdsGT hδ] with r hi hr
  have := meanFlux_between (a := G - ε / 2) (b := G + ε / 2) hκ h0 h1 hr.1 hi fun ρ hρ => by
    have h2 := hs (⟨by linarith [hρ.1, hr.1], hρ.2.trans hr.2⟩ : ρ ∈ Ioo 0 δ)
    simp only [mem_ofPred_eq, Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **Theorem 3c.** If the energy flux does not increase towards the tip, it vanishes there. -/
theorem planeFlux_tendsto_zero (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R)
    (hm : MonotoneOn (planeFlux E ν F) (Ioo 0 R)) : Tendsto (planeFlux E ν F) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨κ, κ₁, κ₂, H, hκ, h0, h1, -⟩ := exists_weight
  obtain ⟨m1, m2⟩ := meanFlux_tendsto_zero h hc hκ hE hA hv hn hR
  have key : ∀ᶠ r in 𝓝[>] (0:ℝ), planeFlux E ν F (r / 2) ≤ meanFlux E ν F κ r ∧
      meanFlux E ν F κ r ≤ planeFlux E ν F r := by
    filter_upwards [m1, Ioo_mem_nhdsGT hR] with r hi hr
    refine meanFlux_between hκ h0 h1 hr.1 hi fun ρ hρ => ?_
    have half : r / 2 ∈ Ioo 0 R := ⟨half_pos hr.1, by linarith [hr.1, hr.2]⟩
    have mid : ρ ∈ Ioo 0 R := ⟨half.1.trans hρ.1, hρ.2.trans hr.2⟩
    exact ⟨hm half mid hρ.1.le, hm mid hr hρ.2.le⟩
  have dbl : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : 0 < r := hr
      simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' m2 (m2.comp dbl) (key.mono fun r hr => hr.2) ?_
  filter_upwards [dbl.eventually key] with r hr
  simpa using hr.1

/-- The flux is a true integral on almost every small circle. -/
theorem planeDensity_integrable (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) :
    ∃ δ > 0, ∀ᵐ ρ : ℝ, ρ ∈ Ioo 0 δ → IntervalIntegrable (planeDensity E ν F ρ) volume (-π) π := by
  obtain ⟨κ, κ₁, κ₂, H, hκ, -, -, h3⟩ := exists_weight
  obtain ⟨δ, hδ, hs⟩ := mean_flux_small h hc hκ hE hA hv hn hR one_pos
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have all : ∀ᵐ ρ : ℝ, ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 δ → 0 < ρ → κ (ρ ^ 2 / (q:ℝ) ^ 2) ≠ 0 →
      IntervalIntegrable (planeDensity E ν F ρ) volume (-π) π := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (q : ℝ) ∈ Ioo 0 δ
    · filter_upwards [(polar_link hq.1 hκ (hs q hq).1).1] with ρ h4 _ using h4
    · exact ae_of_all _ fun ρ h => absurd h hq
  filter_upwards [all] with ρ h4 hρ
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show 11 / 10 * ρ < 3 / 2 * ρ by linarith [hρ.1])
  have q0 : (0:ℝ) < q := by linarith [hρ.1]
  refine h4 q ⟨q0, by linarith [hρ.2]⟩ hρ.1 (h3 _ ⟨?_, ?_⟩)
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [hρ.1]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [hρ.1]

end GrowingCrack
