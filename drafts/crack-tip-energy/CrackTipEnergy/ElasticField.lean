module

public import CrackTipEnergy.Flux

/-!
# The elastic field of a crack, and why T1 needs `n ≥ 3`

`fieldK` is the elastic field of a crack in anti-plane shear, and `creepOf` the creep strain that a
stress field leaves behind. For `1 < n < 3` this field meets every other condition of T1, and the
energy `K²/(2μ)` reaches the tip (T2, `energyFlux_tendsto_K`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {A v n R μ : ℝ} {τ c : ℂ → ℂ} {T : ℝ → ℝ}

/-! ### the creep strain of a stress field -/

/-- The creep strain that a stress field leaves behind, counted from the front of the disc of radius
`R`. -/
noncomputable def creepOf (A v n R : ℝ) (τ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (A / v : ℝ) • ∫ s in z.re..√(R ^ 2 - z.im ^ 2), (‖τ ⟨s, z.im⟩‖ ^ (n - 1) : ℝ) • τ ⟨s, z.im⟩

theorem creepOf_steady (hn : 1 ≤ n) (hτ : ∀ y : ℝ, y ≠ 0 → Continuous fun s : ℝ => τ ⟨s, y⟩) :
    IsSteadyCreep A v n R τ (creepOf A v n R τ) where
  flow x y hy _ := by
    have hq : Continuous fun s : ℝ => (‖τ ⟨s, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨s, y⟩ :=
      ((hτ y hy).norm.rpow_const fun _ => Or.inr (by linarith)).smul (hτ y hy)
    have := (intervalIntegral.integral_hasDerivAt_left (hq.intervalIntegrable x (√(R ^ 2 - y ^ 2)))
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).const_smul (A / v)
    rw [smul_neg, smul_smul] at this
    exact this
  entry := ⟨0, fun y _ _ => by simp [creepOf]⟩

theorem creepOf_measurable (hτ : Measurable τ) : Measurable (creepOf A v n R τ) := by
  have hq : Measurable fun w : ℂ × ℝ => (‖τ ⟨w.2, w.1.im⟩‖ ^ (n - 1) : ℝ) • τ ⟨w.2, w.1.im⟩ := by
    have : Measurable fun w : ℂ × ℝ => τ ⟨w.2, w.1.im⟩ :=
      hτ.comp (Complex.equivRealProdCLM.symm.continuous.measurable.comp
        (measurable_snd.prodMk (Complex.measurable_im.comp measurable_fst)))
    exact (this.norm.pow_const _).smul this
  -- each of the two integrals over an interval whose ends depend on `z`
  have part : ∀ {f g : ℂ → ℝ}, Measurable f → Measurable g → Measurable fun z : ℂ =>
      ∫ s in Ioc (f z) (g z), (‖τ ⟨s, z.im⟩‖ ^ (n - 1) : ℝ) • τ ⟨s, z.im⟩ := by
    intro f g hf hg
    have hS : MeasurableSet {w : ℂ × ℝ | f w.1 < w.2 ∧ w.2 ≤ g w.1} :=
      (measurableSet_lt (hf.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hg.comp measurable_fst))
    have := (hq.indicator hS).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    convert this.measurable using 1
    funext z
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  have hb : Measurable fun z : ℂ => √(R ^ 2 - z.im ^ 2) := by fun_prop
  exact ((part Complex.measurable_re hb).sub (part hb Complex.measurable_re)).const_smul (A / v)

/-! ### the directions of the field -/

/-- The angular form of the elastic field of a crack in anti-plane shear. -/
noncomputable def crackAngle (z : ℂ) : ℂ := ⟨-sin (z.arg / 2), cos (z.arg / 2)⟩

theorem norm_crackAngle (z : ℂ) : ‖crackAngle z‖ = 1 := by
  have h : ‖crackAngle z‖ ^ 2 = 1 := by
    rw [crackAngle, Complex.sq_norm, Complex.normSq_mk]
    nlinarith [sin_sq_add_cos_sq (z.arg / 2)]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem crackAngle_measurable : Measurable crackAngle := by
  have ha : Measurable fun z : ℂ => z.arg := Complex.measurable_arg
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    (by fun_prop : Measurable fun z : ℂ => (-sin (z.arg / 2), cos (z.arg / 2)))

/-- Off the line `y = 0` the direction changes continuously along a line `y = const`. -/
theorem crackAngle_continuous {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ => crackAngle ⟨x, y⟩ := by
  have ha : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ).arg := continuous_iff_continuousAt.2 fun x =>
    (Complex.continuousAt_arg (Or.inr hy)).comp (line_continuous y).continuousAt
  exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun x : ℝ =>
    (-sin ((⟨x, y⟩ : ℂ).arg / 2), cos ((⟨x, y⟩ : ℂ).arg / 2)))

theorem arg_point {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) : (point r θ).arg = θ := by
  have := Complex.arg_mul_cos_add_sin_mul_I hr hθ
  rwa [show (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) = point r θ by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [point, Complex.cos_ofReal_re, Complex.sin_ofReal_re]] at this

/-! ### the field -/

/-- The elastic crack-tip field of mode III with the stress intensity factor `K`. At the tip itself,
`z = 0`, Lean gives it the value 0. -/
noncomputable def fieldK (K : ℝ) (z : ℂ) : ℂ :=
  (K / √(2 * π * ‖z‖) : ℝ) • (⟨-sin (z.arg / 2), cos (z.arg / 2)⟩ : ℂ)

theorem norm_fieldK (K : ℝ) (z : ℂ) : ‖fieldK K z‖ = |K| / √(2 * π * ‖z‖) := by
  change ‖(K / √(2 * π * ‖z‖) : ℝ) • crackAngle z‖ = _
  rw [norm_smul, norm_crackAngle, mul_one, norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _)]

theorem fieldK_continuous (K : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Continuous fun s : ℝ => fieldK K ⟨s, y⟩ := by
  refine Continuous.smul (continuous_const.div
    (continuous_const.mul (line_continuous y).norm).sqrt fun s => ?_) (crackAngle_continuous hy)
  have : 0 < ‖(⟨s, y⟩ : ℂ)‖ := norm_pos_iff.2 (line_ne_zero hy s)
  exact (sqrt_pos.2 (mul_pos (by positivity) this)).ne'

theorem fieldK_measurable (K : ℝ) : Measurable (fieldK K) :=
  Measurable.smul (f := fun z : ℂ => K / √(2 * π * ‖z‖)) (by fun_prop) crackAngle_measurable

theorem fieldK_envelope (K : ℝ) (hR : 0 < R) (hn : n < 3) :
    IsEnvelope n R (fieldK K) (fun r => |K| / √(2 * π * r)) where
  anti x hx y hy hxy := by
    have := hx.1
    dsimp only
    gcongr
  bound z _ _ := (norm_fieldK K z).le
  finite := by
    have h0 : IntervalIntegrable (fun r : ℝ => (|K| / √(2 * π)) ^ (n + 1) * r ^ (-(n - 1) / 2))
        volume 0 R :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    refine h0.congr fun r hr => ?_
    rw [uIoc_of_le hR.le] at hr
    have hr0 := hr.1
    have e : √(2 * π * r) = √(2 * π) * r ^ (1 / 2 : ℝ) := by
      rw [sqrt_mul (by positivity), sqrt_eq_rpow r]
    rw [e, ← div_div, div_rpow (x := |K| / √(2 * π)) (by positivity) (by positivity),
      ← rpow_mul hr0.le, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    rw [eq_div_iff (by positivity), ← rpow_add hr0,
      show -(n - 1) / 2 + 1 / 2 * (n + 1) = 1 by ring, rpow_one]

theorem fieldK_point (K : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    fieldK K (point r θ) =
      ⟨-(K / √(2 * π * r)) * sin (θ / 2), K / √(2 * π * r) * cos (θ / 2)⟩ := by
  rw [fieldK, arg_point hr hθ, norm_point hr.le]
  apply Complex.ext <;> simp

/-! ### the energy that it brings to the tip -/

/-- **T2.** For `1 < n < 3` the same conditions admit a tip that takes up the energy `K²/(2μ)`. -/
theorem energyFlux_tendsto_K (K : ℝ) (hμ : 0 < μ) (hA : 0 ≤ A) (hv : 0 < v) (hR : 0 < R)
    (hn1 : 1 < n) (hn : n < 3) :
    IsEnvelope n R (fieldK K) (fun r => |K| / √(2 * π * r)) ∧
    IsSteadyCreep A v n R (fieldK K) (creepOf A v n R (fieldK K)) ∧
    Tendsto (energyFlux μ (fieldK K) (creepOf A v n R (fieldK K))) (𝓝[>] 0)
      (𝓝 (K ^ 2 / (2 * μ))) := by
  have h := fieldK_envelope (R := R) K hR hn
  have hc : IsSteadyCreep A v n R (fieldK K) (creepOf A v n R (fieldK K)) :=
    creepOf_steady hn1.le fun y hy => fieldK_continuous K hy
  refine ⟨h, hc, ?_⟩
  set c := creepOf A v n R (fieldK K) with hcdef
  have hcm : Measurable c := creepOf_measurable (fieldK_measurable K)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, hcr⟩ := creep_part h hc hA hv hn1 hR (η := η / 2) (by positivity)
  refine ⟨δ, hδ.1, fun {r} hr hd => ?_⟩
  have hr0 : 0 < r := hr
  rw [dist_zero_right, norm_eq_abs, abs_of_pos hr0] at hd
  obtain ⟨g, hg, hgη, hgb⟩ := hcr r ⟨hr0, hd.le⟩
  -- `d` is the creep part of the flux per unit angle, with the integral at most `η/2`
  set d : ℝ → ℝ := fun θ => ((fieldK K (point r θ)).re * cos θ + (fieldK K (point r θ)).im * sin θ)
    * (c (point r θ)).re * r with hdd
  have hdm : Measurable d := by
    have hp := point_measurable r
    have hK := fieldK_measurable K
    fun_prop
  have hdg : ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ‖d θ‖ ≤ g θ := by
    filter_upwards [ae_sin_ne_zero] with θ hs hθ
    refine le_trans ?_ (hgb θ ⟨hθ.1.le, hθ.2⟩ hs)
    rw [hdd, norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, norm_eq_abs, abs_of_pos hr0]
    gcongr
    · exact abs_normal_le _ θ
    · exact Complex.abs_re_le_norm _
  have hπ : -π ≤ π := by linarith [pi_pos]
  have hdi : IntervalIntegrable d volume (-π) π := by
    refine hg.mono_fun' hdm.aestronglyMeasurable ?_
    rw [uIoc_of_le hπ]
    exact (ae_restrict_iff' measurableSet_Ioc).2 hdg
  -- the elastic part has the same value in every direction
  have hdens : ∀ θ ∈ Ioc (-π) π, fluxDensity μ (fieldK K) c r θ = K ^ 2 / (4 * π * μ) - d θ := by
    intro θ hθ
    have hsq : (K / √(2 * π * r)) ^ 2 = K ^ 2 / (2 * π * r) := by
      rw [div_pow, sq_sqrt (by positivity)]
    have h1 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
      have := cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ θ two_ne_zero] at this
      linarith [sin_sq_add_cos_sq (θ / 2)]
    have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
      have := sin_two_mul (θ / 2)
      rwa [mul_div_cancel₀ θ two_ne_zero] at this
    have hnn : ‖fieldK K (point r θ)‖ ^ 2 = (K / √(2 * π * r)) ^ 2 := by
      rw [norm_fieldK, norm_point hr0.le, div_pow, div_pow, sq_abs]
    simp only [fluxDensity, hdd]
    rw [hnn, fieldK_point K hr0 hθ]
    dsimp only
    set k := K / √(2 * π * r)
    have hk : K ^ 2 / (4 * π * μ) = k ^ 2 * r / (2 * μ) := by
      rw [hsq]
      field_simp
      ring
    have h3 : -k * sin (θ / 2) * cos θ + k * cos (θ / 2) * sin θ = k * sin (θ / 2) := by
      rw [h1, h2]
      linear_combination (2 * k * sin (θ / 2)) * sin_sq_add_cos_sq (θ / 2)
    rw [hk, h3, h1]
    field_simp
    ring
  have hflux : energyFlux μ (fieldK K) c r = K ^ 2 / (2 * μ) - ∫ θ in (-π)..π, d θ := by
    have : energyFlux μ (fieldK K) c r = ∫ θ in (-π)..π, (K ^ 2 / (4 * π * μ) - d θ) :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ =>
        hdens θ (by rwa [uIoc_of_le hπ] at hθ))
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const hdi,
      intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    field_simp
    ring
  rw [hflux, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact ((intervalIntegral.norm_integral_le_of_norm_le hπ hdg hg).trans hgη).trans_lt (by linarith)

end GrowingCrack
