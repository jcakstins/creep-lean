module

public import CrackTipEnergy.MaterialLine

/-!
# Energy flux through a circle around the tip

`energyFlux` is the energy per unit area of new crack that flows through the circle of radius `r`.
Its creep part vanishes at the tip for every `n > 1` (`creep_part`). Its elastic part vanishes for
`n ≥ 3`, and with it the whole flux (T1, `energyFlux_tendsto_zero`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {A v n R μ : ℝ} {τ c : ℂ → ℂ} {T : ℝ → ℝ}

/-! ### the circle -/

/-- Step 4 of T1: the integral over the circle is at most `2π/p`. With `p = 2/(n+1)` this is
`π(n+1)`. -/
theorem sine_integral_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IntervalIntegrable (fun θ => |sin θ| ^ (p - 1)) volume (-π) π ∧
    ∫ θ in (-π)..π, |sin θ| ^ (p - 1) ≤ 2 * π / p := by
  have hπ := pi_pos
  set f : ℝ → ℝ := fun θ => |sin θ| ^ (p - 1) with hf
  have hm : Measurable f := (continuous_abs.comp continuous_sin).measurable.pow_const _
  -- the first quarter, where `sin θ ≥ 2θ/π`
  have hg : IntervalIntegrable (fun θ : ℝ => (2 / π * θ) ^ (p - 1)) volume 0 (π / 2) := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith)).const_mul
      ((2 / π) ^ (p - 1))).congr fun θ hθ => ?_
    rw [uIoc_of_le (by positivity)] at hθ
    exact (mul_rpow (by positivity) hθ.1.le).symm
  have hle : ∀ θ ∈ Ioc 0 (π / 2), ‖f θ‖ ≤ (2 / π * θ) ^ (p - 1) := by
    intro θ hθ
    have h1 := mul_le_sin hθ.1.le hθ.2
    have h0 : 0 < 2 / π * θ := mul_pos (by positivity) hθ.1
    rw [norm_eq_abs, abs_of_nonneg (by positivity), hf]
    exact rpow_le_rpow_of_nonpos h0 (h1.trans (le_abs_self _)) (by linarith)
  have q1 : IntervalIntegrable f volume 0 (π / 2) := by
    refine hg.mono_fun' hm.aestronglyMeasurable ?_
    rw [uIoc_of_le (by positivity)]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hle)
  have v1 : ∫ θ in (0 : ℝ)..(π / 2), f θ ≤ π / (2 * p) := by
    have h1 : ∫ θ in (0 : ℝ)..(π / 2), f θ ≤ ∫ θ in (0 : ℝ)..(π / 2), (2 / π * θ) ^ (p - 1) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) q1 hg fun θ hθ => ?_
      have := hle θ ⟨hθ.1, hθ.2.le⟩
      rwa [norm_eq_abs, abs_of_nonneg (by positivity)] at this
    refine h1.trans_eq ?_
    have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := π / 2)
      (fun u : ℝ => u ^ (p - 1)) (by positivity : (2 / π : ℝ) ≠ 0)
    rw [h2, mul_zero, show 2 / π * (π / 2) = 1 by field_simp,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, one_rpow, zero_rpow hp.ne', smul_eq_mul]
    field_simp
    ring
  -- the other quarters follow by reflection
  have s1 : ∀ θ, f (π - θ) = f θ := fun θ => by simp only [hf, sin_pi_sub]
  have s2 : ∀ θ, f (-θ) = f θ := fun θ => by simp only [hf, sin_neg, abs_neg]
  have q2 : IntervalIntegrable f volume (π / 2) π := by
    have := q1.comp_sub_left π
    simp only [s1] at this
    rw [show π - 0 = π by ring, show π - π / 2 = π / 2 by ring] at this
    exact this.symm
  have v2 : ∫ θ in (π / 2)..π, f θ = ∫ θ in (0 : ℝ)..(π / 2), f θ := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) f π
    simp only [s1] at this
    rw [this]
    congr 1 <;> ring
  have q3 := q1.trans q2
  have v3 := intervalIntegral.integral_add_adjacent_intervals q1 q2
  have q4 : IntervalIntegrable f volume (-π) 0 := by
    have := (IntervalIntegrable.iff_comp_neg).1 q3
    simp only [s2, neg_zero] at this
    exact this.symm
  have v4 : ∫ θ in (-π)..0, f θ = ∫ θ in (0 : ℝ)..π, f θ := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) f
    simp only [s2, neg_zero] at this
    exact this.symm
  have v5 := intervalIntegral.integral_add_adjacent_intervals q4 q3
  refine ⟨q4.trans q3, ?_⟩
  have total : 2 * π / p = 4 * (π / (2 * p)) := by
    field_simp
    ring
  rw [← v5, v4, ← v3, v2, total]
  linarith

theorem ae_sin_ne_zero : ∀ᵐ θ : ℝ, sin θ ≠ 0 := by
  have : {θ : ℝ | sin θ = 0}.Countable := by
    refine (countable_range (fun k : ℤ => (k : ℝ) * π)).mono (fun θ hθ => ?_)
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hθ
    exact ⟨k, hk⟩
  simpa [ae_iff] using this.measure_zero volume

/-- The point at the distance `r` from the tip, in the direction `θ`. -/
noncomputable def point (r θ : ℝ) : ℂ := ⟨r * cos θ, r * sin θ⟩

theorem norm_point {r θ : ℝ} (hr : 0 ≤ r) : ‖point r θ‖ = r := by
  have : ‖point r θ‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, point, Complex.normSq_mk]
    nlinarith [sin_sq_add_cos_sq θ]
  exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 this

theorem point_measurable (r : ℝ) : Measurable (point r) :=
  Complex.equivRealProdCLM.symm.continuous.measurable.comp
    (by fun_prop : Measurable fun θ : ℝ => (r * cos θ, r * sin θ))

/-! ### the creep part -/

/-- The part of the energy flux that contains the creep strain vanishes at the tip, for every
`n > 1`. -/
theorem creep_part (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c) (hA : 0 ≤ A)
    (hv : 0 < v) (hn : 1 < n) (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 δ, ∃ g : ℝ → ℝ, IntervalIntegrable g volume (-π) π ∧
      ∫ θ in (-π)..π, g θ ≤ η ∧
      ∀ θ ∈ Icc (-π) π, sin θ ≠ 0 → ‖τ (point r θ)‖ * ‖c (point r θ)‖ * r ≤ g θ := by
  have hn1 : 0 < n + 1 := by linarith
  set p := 2 / (n + 1) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    rw [hp, div_lt_one hn1]
    linarith
  have hq : 1 - 2 * n / (n + 1) = p - 1 := by
    rw [hp]
    field_simp
    ring
  have hJi := (sine_integral_le hp0 hp1.le).1
  set J := ∫ θ in (-π)..π, |sin θ| ^ (p - 1) with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => by
    positivity
  -- near the tip the creep strain is at most `M + |y|^(p-1)`, and the stress at most `ε·r^(-p)`
  obtain ⟨M, hM0, hM⟩ := creep_bound h hc hA hv hn hR (ε := 1) one_pos
  rw [hq] at hM
  obtain ⟨δ, hδ, hs⟩ := h.small hn hR (ε := η / (2 * π * M + J + 1)) (by positivity)
  refine ⟨min δ 1, ⟨lt_min hδ.1 one_pos, (min_le_left _ _).trans hδ.2⟩, fun r hr => ?_⟩
  set ε := η / (2 * π * M + J + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hr0 : 0 < r := hr.1
  have hrδ : r ≤ δ := hr.2.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hr.2.trans (min_le_right _ _)
  have hrR : r ≤ R := hrδ.trans hδ.2
  refine ⟨fun θ => ε * M + ε * |sin θ| ^ (p - 1),
    intervalIntegrable_const.add (hJi.const_mul _), ?_, fun θ hθ hsin => ?_⟩
  · rw [intervalIntegral.integral_add intervalIntegrable_const (hJi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, ← hJ, smul_eq_mul]
    calc (π - -π) * (ε * M) + ε * J = ε * (2 * π * M + J) := by ring
      _ ≤ ε * (2 * π * M + J + 1) := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      _ = η := by
          rw [hε]
          field_simp
  · have him : (point r θ).im ≠ 0 := mul_ne_zero hr0.ne' hsin
    have hnm : ‖point r θ‖ = r := norm_point hr0.le
    have b1 : ‖τ (point r θ)‖ ≤ ε * r ^ (-p) := by
      have := h.bound _ him (hnm.trans_le hrR)
      rw [hnm] at this
      exact this.trans (hs r ⟨hr0, hrδ⟩)
    have b2 : ‖c (point r θ)‖ ≤ M + r ^ (p - 1) * |sin θ| ^ (p - 1) := by
      have := hM _ him (hnm.trans_le hrR)
      rwa [one_mul, show (point r θ).im = r * sin θ from rfl, abs_mul, abs_of_pos hr0,
        mul_rpow hr0.le (abs_nonneg _)] at this
    have e1 : r ^ (-p) * r ≤ 1 := by
      rw [← rpow_add_one hr0.ne']
      exact rpow_le_one hr0.le hr1 (by linarith)
    have e2 : r ^ (-p) * r ^ (p - 1) * r = 1 := by
      rw [← rpow_add hr0, ← rpow_add_one hr0.ne', show -p + (p - 1) + 1 = 0 by ring, rpow_zero]
    calc ‖τ (point r θ)‖ * ‖c (point r θ)‖ * r
        ≤ (ε * r ^ (-p)) * (M + r ^ (p - 1) * |sin θ| ^ (p - 1)) * r := by gcongr
      _ = ε * M * (r ^ (-p) * r) + ε * |sin θ| ^ (p - 1) * (r ^ (-p) * r ^ (p - 1) * r) := by ring
      _ ≤ ε * M * 1 + ε * |sin θ| ^ (p - 1) * 1 := by
          rw [e2]
          gcongr
      _ = ε * M + ε * |sin θ| ^ (p - 1) := by ring

/-! ### the whole flux -/

/-- The energy that flows through the circle, per unit angle, at the point `(r, θ)`. -/
noncomputable def fluxDensity (μ : ℝ) (τ c : ℂ → ℂ) (r θ : ℝ) : ℝ :=
  (‖τ (point r θ)‖ ^ 2 / (2 * μ) * cos θ
    - ((τ (point r θ)).re * cos θ + (τ (point r θ)).im * sin θ)
      * ((τ (point r θ)).re / μ + (c (point r θ)).re)) * r

/-- **Energy flux.** The energy per unit area of new crack that flows through the circle of radius
`r` towards the tip: `∫ (U·n_x - τ_n·∂w/∂x) ds`. `U = |τ|²/(2μ)` is the elastic energy that the
material carries through the circle, `τ_n = τ·n` the traction on it, and `∂w/∂x = τ_x/μ + c_x` the
strain. The rate of displacement is `-v·∂w/∂x`. -/
noncomputable def energyFlux (μ : ℝ) (τ c : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (-π)..π, fluxDensity μ τ c r θ

theorem abs_normal_le (w : ℂ) (θ : ℝ) : |w.re * cos θ + w.im * sin θ| ≤ ‖w‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg w)
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (w.re * sin θ - w.im * cos θ), sin_sq_add_cos_sq θ]

/-- The flux per unit angle in terms of the amounts of the stress and of the creep strain. -/
theorem abs_fluxDensity_le (hμ : 0 < μ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    |fluxDensity μ τ c r θ| ≤ (3 / (2 * μ) * ‖τ (point r θ)‖ ^ 2
      + ‖τ (point r θ)‖ * ‖c (point r θ)‖) * r := by
  rw [fluxDensity, abs_mul, abs_of_nonneg hr]
  set w := τ (point r θ)
  set d := c (point r θ)
  have energy : |‖w‖ ^ 2 / (2 * μ) * cos θ| ≤ ‖w‖ ^ 2 / (2 * μ) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one θ)
  have strain : |w.re / μ + d.re| ≤ ‖w‖ / μ + ‖d‖ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (Complex.abs_re_le_norm d))
    rw [abs_div, abs_of_pos hμ]
    gcongr
    exact Complex.abs_re_le_norm w
  have work : |(w.re * cos θ + w.im * sin θ) * (w.re / μ + d.re)| ≤ ‖w‖ * (‖w‖ / μ + ‖d‖) := by
    rw [abs_mul]
    gcongr
    exact abs_normal_le w θ
  gcongr
  refine ((abs_sub _ _).trans (add_le_add energy work)).trans_eq ?_
  field_simp
  ring

/-- For `n ≥ 3` the flux density near the tip has a majorant with an integral as small as one
likes. -/
theorem fluxDensity_majorant (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c) (hμ : 0 < μ)
    (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ∃ G : ℝ → ℝ, IntervalIntegrable G volume (-π) π ∧
      ∫ θ in (-π)..π, G θ < η ∧
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ‖fluxDensity μ τ c r θ‖ ≤ G θ := by
  have hn1 : 0 < n + 1 := by linarith
  obtain ⟨δ₁, hδ₁, hcr⟩ := creep_part h hc hA hv (by linarith) hR (η := η / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hs⟩ := h.small (by linarith) hR (ε := √(η * μ / (4 * (2 * π)))) (by positivity)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁.1 hδ₂.1) one_pos, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hd := hr.2
  have hr1 : r ≤ δ₁ := (hd.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr2 : r ≤ δ₂ := (hd.le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr3 : r ≤ 1 := hd.le.trans (min_le_right _ _)
  have hrR : r ≤ R := hr1.trans hδ₁.2
  obtain ⟨g, hg, hgη, hgb⟩ := hcr r ⟨hr0, hr1⟩
  set E := η / (4 * (2 * π)) with hE
  -- the only use of `n ≥ 3`
  have hT2 : T r ^ 2 * r ≤ E * μ := by
    have h0 := h.nonneg ⟨hr0, hrR⟩
    have h1 := pow_le_pow_left₀ h0 (hs r ⟨hr0, hr2⟩) 2
    have hpw : (r ^ (-(2 / (n + 1)))) ^ 2 = r ^ (-(2 / (n + 1)) * (2 : ℕ)) := by
      rw [rpow_mul hr0.le, rpow_natCast]
    rw [mul_pow, sq_sqrt (by positivity), hpw] at h1
    have h2 : r ^ (-(2 / (n + 1)) * (2 : ℕ)) * r ≤ 1 := by
      rw [← rpow_add_one hr0.ne']
      refine rpow_le_one hr0.le hr3 ?_
      have : 2 / (n + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn1 two_pos]
        linarith
      push_cast
      linarith
    calc T r ^ 2 * r ≤ η * μ / (4 * (2 * π)) * r ^ (-(2 / (n + 1)) * (2 : ℕ)) * r := by gcongr
      _ = η * μ / (4 * (2 * π)) * (r ^ (-(2 / (n + 1)) * (2 : ℕ)) * r) := by ring
      _ ≤ η * μ / (4 * (2 * π)) * 1 := by gcongr
      _ = E * μ := by
          rw [hE]
          ring
  refine ⟨fun θ => 3 / 2 * E + g θ, intervalIntegrable_const.add hg, ?_, ?_⟩
  · rw [intervalIntegral.integral_add intervalIntegrable_const hg, intervalIntegral.integral_const,
      smul_eq_mul]
    have : (π - -π) * (3 / 2 * E) = 3 / 8 * η := by
      rw [hE]
      field_simp
      ring
    linarith
  · filter_upwards [ae_sin_ne_zero] with θ hsin hθ
    have him : (point r θ).im ≠ 0 := mul_ne_zero hr0.ne' hsin
    have hnm : ‖point r θ‖ = r := norm_point hr0.le
    have hτ := h.bound _ him (hnm.trans_le hrR)
    rw [hnm] at hτ
    have hw2 : ‖τ (point r θ)‖ ^ 2 * r ≤ E * μ := le_trans (by gcongr) hT2
    calc ‖fluxDensity μ τ c r θ‖
        ≤ (3 / (2 * μ) * ‖τ (point r θ)‖ ^ 2 + ‖τ (point r θ)‖ * ‖c (point r θ)‖) * r :=
          abs_fluxDensity_le hμ hr0.le θ
      _ = 3 / (2 * μ) * (‖τ (point r θ)‖ ^ 2 * r) + ‖τ (point r θ)‖ * ‖c (point r θ)‖ * r := by
          ring
      _ ≤ 3 / (2 * μ) * (E * μ) + g θ := by
          gcongr
          exact hgb θ ⟨hθ.1.le, hθ.2⟩ hsin
      _ = 3 / 2 * E + g θ := by field_simp

/-- **T1 (no energy for the tip).** Steady growth with power-law creep of exponent `n ≥ 3`, in which
the stress has an envelope of finite dissipation (`IsEnvelope`): the energy that flows through a
circle around the tip tends to zero with its radius. -/
theorem energyFlux_tendsto_zero (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) :
    Tendsto (energyFlux μ τ c) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, H⟩ := fluxDensity_majorant h hc hμ hA hv hn hR hη
  refine ⟨δ, hδ, fun {r} hr hd => ?_⟩
  have hr0 : 0 < r := hr
  rw [dist_zero_right, norm_eq_abs, abs_of_pos hr0] at hd
  obtain ⟨G, hG, hGη, hb⟩ := H r ⟨hr0, hd⟩
  rw [dist_zero_right]
  exact (intervalIntegral.norm_integral_le_of_norm_le (by linarith [pi_pos]) hb hG).trans_lt hGη

/-- Lean gives the integral of a function that is not integrable the value zero. T1 does not rest on
that: for measurable fields the flux density is integrable on every circle close enough to the
tip. -/
theorem fluxDensity_integrable (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) (hτm : Measurable τ)
    (hcm : Measurable c) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, IntervalIntegrable (fluxDensity μ τ c r) volume (-π) π := by
  obtain ⟨δ, hδ, H⟩ := fluxDensity_majorant h hc hμ hA hv hn hR one_pos
  refine ⟨δ, hδ, fun r hr => ?_⟩
  obtain ⟨G, hG, -, hb⟩ := H r hr
  have hp := point_measurable r
  have hm : Measurable (fluxDensity μ τ c r) := by
    unfold fluxDensity
    fun_prop
  refine hG.mono_fun' hm.aestronglyMeasurable ?_
  rw [uIoc_of_le (by linarith [pi_pos])]
  exact (ae_restrict_iff' measurableSet_Ioc).2 hb

end GrowingCrack
