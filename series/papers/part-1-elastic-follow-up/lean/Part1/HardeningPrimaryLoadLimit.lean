module

public import Part1.HardeningPrimaryLoad

/-!
# Topic 1, Part G (continued) — a dwell in which more follow-up gives less damage

The counterexample announced in `HardeningPrimaryLoad.lean`. The creep rate is the power law
`σ²/e`, primary creep is restarted, and the ductility is proportional to the creep rate between
two shelves. Every condition of `G6a` holds, except that there is a primary load.

On the clock `τ` with `dτ = dt/e` the stress solves `dσ/dτ = −κ·(σ² − 1)`, `κ = E/Z`, whose
solution is `clockStress`, and the creep strain is `τ + (σ₀ − σ)/κ`. The two dwells are written
on that clock and brought back to time by inverting it.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Part1

/-- The stress on the clock: `dσ/dτ = −κ·(σ² − 1)` from `σ₀`. -/
noncomputable def clockStress (κ σ₀ τ : ℝ) : ℝ :=
  (1 + (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ))) /
    (1 - (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ)))

/-- The creep strain on the clock. -/
noncomputable def clockStrain (κ σ₀ τ : ℝ) : ℝ := τ + (σ₀ - clockStress κ σ₀ τ) / κ

theorem clockStress_den_pos {κ σ₀ τ : ℝ} (hκ : 0 < κ) (hσ₀ : 1 < σ₀) (hτ : 0 ≤ τ) :
    0 ≤ (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ)) ∧
    (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ)) < 1 := by
  have hq0 : 0 < (σ₀ - 1) / (σ₀ + 1) := div_pos (by linarith) (by linarith)
  have hq1 : (σ₀ - 1) / (σ₀ + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have he : Real.exp (-(2 * κ * τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * κ * τ := by positivity
    linarith
  have he0 := Real.exp_pos (-(2 * κ * τ))
  refine ⟨by positivity, ?_⟩
  calc (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ)) ≤ (σ₀ - 1) / (σ₀ + 1) * 1 :=
        mul_le_mul_of_nonneg_left he hq0.le
    _ < 1 := by linarith

theorem clockStress_zero {κ σ₀ : ℝ} (hσ₀ : 1 < σ₀) : clockStress κ σ₀ 0 = σ₀ := by
  have h1 : σ₀ + 1 ≠ 0 := by linarith
  have h2 : (1 - (σ₀ - 1) / (σ₀ + 1)) ≠ 0 := by
    rw [one_sub_div h1]
    exact (div_pos (by linarith) (by linarith)).ne'
  unfold clockStress
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one, div_eq_iff h2]
  field_simp
  ring

theorem clockStress_hasDerivAt {κ σ₀ τ : ℝ} (hκ : 0 < κ) (hσ₀ : 1 < σ₀) (hτ : 0 ≤ τ) :
    HasDerivAt (clockStress κ σ₀) (-κ * (clockStress κ σ₀ τ ^ 2 - 1)) τ := by
  have hd := (clockStress_den_pos hκ hσ₀ hτ).2
  have hne : 1 - (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ)) ≠ 0 := by linarith
  have hw : HasDerivAt (fun τ : ℝ => (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ)))
      (-(2 * κ) * ((σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ)))) τ := by
    refine (((hasDerivAt_id τ).const_mul (2 * κ)).neg.exp.const_mul
      ((σ₀ - 1) / (σ₀ + 1))).congr_deriv ?_
    simp only [id, mul_one, Pi.neg_apply]
    ring
  have h : HasDerivAt (clockStress κ σ₀) _ τ := (hw.const_add 1).div (hw.const_sub 1) hne
  refine h.congr_deriv ?_
  have hval : clockStress κ σ₀ τ = (1 + (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ))) /
    (1 - (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ))) := rfl
  rw [hval]
  generalize (σ₀ - 1) / (σ₀ + 1) * Real.exp (-(2 * κ * τ)) = u at hne
  field_simp
  ring

/-- On the clock the stress falls from `σ₀` towards 1 and stays above it. -/
theorem clockStress_bounds {κ σ₀ τ : ℝ} (hκ : 0 < κ) (hσ₀ : 1 < σ₀) (hτ : 0 ≤ τ) :
    1 ≤ clockStress κ σ₀ τ ∧ clockStress κ σ₀ τ ≤ σ₀ ∧
    (clockStress κ σ₀ τ - 1) * (1 - Real.exp (-(2 * κ * τ))) ≤ 2 * Real.exp (-(2 * κ * τ)) := by
  obtain ⟨h0, h1⟩ := clockStress_den_pos hκ hσ₀ hτ
  have hq0 : 0 < (σ₀ - 1) / (σ₀ + 1) := div_pos (by linarith) (by linarith)
  have hq1 : (σ₀ - 1) / (σ₀ + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have he : Real.exp (-(2 * κ * τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * κ * τ := by positivity
    linarith
  have he0 := Real.exp_pos (-(2 * κ * τ))
  set q := (σ₀ - 1) / (σ₀ + 1) with hq
  set w := Real.exp (-(2 * κ * τ))
  have hden : 0 < 1 - q * w := by linarith
  have hσq : σ₀ * (1 - q) = 1 + q := by
    rw [hq]
    field_simp
    ring
  have hval : clockStress κ σ₀ τ = (1 + q * w) / (1 - q * w) := rfl
  rw [hval]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hden]
    linarith
  · rw [div_le_iff₀ hden]
    have h2 : 0 ≤ q * (1 - w) := mul_nonneg hq0.le (by linarith)
    nlinarith [mul_nonneg h2 (by linarith : (0 : ℝ) ≤ 1 + σ₀)]
  · have h3 : (1 + q * w) / (1 - q * w) - 1 = 2 * (q * w) / (1 - q * w) := by
      field_simp
      ring
    rw [h3, div_mul_eq_mul_div, div_le_iff₀ hden]
    have h4 : 0 ≤ w * (1 - q) := mul_nonneg he0.le (by linarith)
    nlinarith [mul_nonneg h4 (by linarith : (0 : ℝ) ≤ 1)]

theorem clockStrain_bounds {κ σ₀ τ : ℝ} (hκ : 0 < κ) (hσ₀ : 1 < σ₀) (hτ : 0 ≤ τ) :
    τ ≤ clockStrain κ σ₀ τ ∧ clockStrain κ σ₀ τ ≤ τ + (σ₀ - 1) / κ := by
  obtain ⟨h1, h2, -⟩ := clockStress_bounds hκ hσ₀ hτ
  unfold clockStrain
  refine ⟨?_, ?_⟩
  · have := div_nonneg (sub_nonneg.mpr h2) hκ.le
    linarith
  · have := div_le_div_of_nonneg_right (by linarith : σ₀ - clockStress κ σ₀ τ ≤ σ₀ - 1) hκ.le
    linarith

theorem clockStrain_hasDerivAt {κ σ₀ τ : ℝ} (hκ : 0 < κ) (hσ₀ : 1 < σ₀) (hτ : 0 ≤ τ) :
    HasDerivAt (clockStrain κ σ₀) (clockStress κ σ₀ τ ^ 2) τ := by
  have h : HasDerivAt (clockStrain κ σ₀) _ τ :=
    (hasDerivAt_id τ).add (((clockStress_hasDerivAt hκ hσ₀ hτ).const_sub σ₀).div_const κ)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **Inverting a clock.** Let `g` be continuous on `[0, ∞)` with `g τ ≥ τ`. Then
`t = ∫₀^τ g` has a continuous inverse `θ`, with derivative `1/g(θ(t))` at every `t > 0`. -/
theorem exists_inverse_clock {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hge : ∀ τ, 0 ≤ τ → τ ≤ g τ) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ θ 0 = 0 ∧
      (∀ t, 0 < t → HasDerivAt θ (1 / g (θ t)) t) ∧
      ∀ τ, 0 ≤ τ → θ (∫ x in (0 : ℝ)..τ, g x) = τ := by
  -- continued to negative arguments so that the clock is a bijection of the real line
  set k : ℝ → ℝ := fun x => g (max x 0) with hk
  have hkc : Continuous k := hg.comp_continuous (by fun_prop) fun x => le_max_right x 0
  have hkval : ∀ x, 0 ≤ x → k x = g x := fun x hx => by simp [hk, max_eq_left hx]
  set G : ℝ → ℝ := fun τ => (∫ x in (0 : ℝ)..τ, k x) with hG
  have hGd : ∀ τ, HasDerivAt G (k τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable _ _)
      (hkc.stronglyMeasurableAtFilter _ _) hkc.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun τ => (hGd τ).continuousAt
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  set H : ℝ → ℝ := fun τ => if τ ≤ 0 then τ else G τ with hH
  have hHc : Continuous H := continuous_id.if_le hGc continuous_id continuous_const
    fun x hx => by rw [show x = 0 from hx, hG0]; rfl
  have hHneg : ∀ τ, τ ≤ 0 → H τ = τ := fun τ h => by simp [hH, h]
  have hHpos : ∀ τ, 0 ≤ τ → H τ = G τ := by
    intro τ h
    rcases h.eq_or_lt with rfl | h
    · simp [hH, hG0]
    · simp [hH, not_le.mpr h]
  have hGmono : StrictMonoOn G (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hGc.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [(hGd x).deriv, hkval x (le_of_lt hx)]
    exact lt_of_lt_of_le hx (hge x (le_of_lt hx))
  have hHmono : StrictMono H := by
    apply StrictMonoOn.Iic_union_Ici (a := 0)
    · intro x hx y hy hxy
      rwa [hHneg x hx, hHneg y hy]
    · intro x hx y hy hxy
      rw [hHpos x hx, hHpos y hy]
      exact hGmono hx hy hxy
  have hGlow : ∀ τ, 0 ≤ τ → τ ^ 2 / 2 ≤ G τ := by
    intro τ hτ
    have h1 : ∫ x in (0 : ℝ)..τ, x = τ ^ 2 / 2 := by
      rw [integral_id]
      ring
    rw [← h1]
    exact intervalIntegral.integral_mono_on hτ (continuous_id.intervalIntegrable _ _)
      (hkc.intervalIntegrable _ _) fun x hx => by
        rw [hkval x hx.1]
        exact hge x hx.1
  have hsurj : Function.Surjective H := by
    apply hHc.surjective
    · refine tendsto_atTop_mono' _ ?_ (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      rw [hHpos x (by linarith)]
      have := hGlow x (by linarith)
      simp only [id]
      nlinarith
    · refine tendsto_atBot_mono' _ ?_ (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      exact (hHneg x hx).le
  set e := hHmono.orderIsoOfSurjective H hsurj with he
  have hright : ∀ t, H (e.symm t) = t := fun t => e.apply_symm_apply t
  have hleft : ∀ τ, e.symm (H τ) = τ := fun τ => e.symm_apply_apply τ
  have hzero : e.symm 0 = 0 := by
    have := hleft 0
    rwa [hHneg 0 le_rfl] at this
  refine ⟨e.symm, e.symm.continuous, e.symm.strictMono, hzero, ?_, ?_⟩
  · intro t ht
    have hpos : 0 < e.symm t := by
      rw [← hzero]
      exact e.symm.strictMono ht
    have hgpos : 0 < g (e.symm t) := hpos.trans_le (hge _ hpos.le)
    have hd : HasDerivAt H (g (e.symm t)) (e.symm t) := by
      rw [← hkval _ hpos.le]
      refine (hGd _).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hpos] with x hx
      exact hHpos x hx.le
    rw [one_div]
    exact hd.of_local_left_inverse e.symm.continuous.continuousAt hgpos.ne'
      (Eventually.of_forall hright)
  · intro τ hτ
    have h1 : ∫ x in (0 : ℝ)..τ, g x = H τ := by
      rw [hHpos τ hτ]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hτ] at hx
      exact (hkval x hx.1).symm
    rw [h1, hleft]

/-- The creep law of the counterexample at the stress `s` and the creep strain `e`. -/
noncomputable def squareRate (s e : ℝ) : ℝ := norton 1 2 s / e ^ (1 : ℝ)

theorem squareRate_eq {s e : ℝ} (hs : 0 ≤ s) : squareRate s e = s ^ 2 / e := by
  unfold squareRate
  rw [norton_of_nonneg hs, one_mul, Real.rpow_one, Real.rpow_two]

/-- The dwell on its clock, brought back to time. -/
theorem squareRate_dwell {E Z σ₀ T : ℝ} (hg : 0 < E / Z) (hσ₀ : 1 < σ₀) {θ : ℝ → ℝ}
    (hθc : Continuous θ) (hθm : StrictMono θ) (hθ0 : θ 0 = 0)
    (hθd : ∀ t, 0 < t → HasDerivAt θ (1 / clockStrain (E / Z) σ₀ (θ t)) t) :
    IsSHFloorDwell E Z squareRate 1 σ₀ 0 T (fun t => clockStress (E / Z) σ₀ (θ t))
      (fun t => clockStrain (E / Z) σ₀ (θ t)) := by
  have hθpos : ∀ t, 0 < t → 0 < θ t := fun t ht => hθ0 ▸ hθm ht
  have hθnn : ∀ t, 0 ≤ t → 0 ≤ θ t := fun t ht => hθ0 ▸ hθm.monotone ht
  have hstrain : ∀ t, 0 < t → 0 < clockStrain (E / Z) σ₀ (θ t) := fun t ht =>
    (hθpos t ht).trans_le (clockStrain_bounds hg hσ₀ (hθpos t ht).le).1
  refine ⟨?_, ?_, ?_, ?_, fun t ht => hstrain t ht.1, ?_, ?_⟩
  · simp only [hθ0]
    exact clockStress_zero hσ₀
  · simp only [hθ0, clockStrain, clockStress_zero hσ₀, sub_self, zero_div, add_zero]
  · exact fun t ht => ((clockStress_hasDerivAt hg hσ₀ (hθnn t ht.1)).continuousAt.comp
      hθc.continuousAt).continuousWithinAt
  · exact fun t ht => ((clockStrain_hasDerivAt hg hσ₀ (hθnn t ht.1)).continuousAt.comp
      hθc.continuousAt).continuousWithinAt
  · intro t ht
    have h := (clockStress_hasDerivAt hg hσ₀ (hθnn t ht.1.le)).comp t (hθd t ht.1)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    have h1 := (clockStress_bounds hg hσ₀ (hθnn t ht.1.le)).1
    rw [squareRate_eq (by linarith), squareRate_eq zero_le_one, zero_add]
    ring
  · intro t ht
    have h := (clockStrain_hasDerivAt hg hσ₀ (hθnn t ht.1.le)).comp t (hθd t ht.1)
    refine (h.congr_deriv ?_).hasDerivWithinAt
    have h1 := (clockStress_bounds hg hσ₀ (hθnn t ht.1.le)).1
    rw [squareRate_eq (by linarith), zero_add]
    ring

/-- The damage rate of the counterexample: the ductility is the creep rate, held between a lower
shelf of 1 and an upper shelf of 100. -/
theorem squareRate_damage_bounds (r s : ℝ) :
    min r 1 ≤ r / smdeShelved 1 1 0 1 100 r s ∧ r / smdeShelved 1 1 0 1 100 r s ≤ r ∧
    r / smdeShelved 1 1 0 1 100 r s ≤ 1 + r / 100 := by
  have hval : smdeShelved 1 1 0 1 100 r s = max 1 (min 100 r) := by
    simp [smdeShelved, smde, Real.rpow_one]
  rw [hval]
  rcases le_total r 1 with h | h
  · rw [min_eq_left h, min_eq_right (by linarith : r ≤ 100), max_eq_left h, div_one]
    exact ⟨le_rfl, le_rfl, by linarith⟩
  · rw [min_eq_right h]
    rcases le_total r 100 with h' | h'
    · rw [min_eq_right h', max_eq_right h, div_self (by linarith)]
      exact ⟨le_rfl, h, by linarith⟩
    · rw [min_eq_left h', max_eq_right (by norm_num)]
      exact ⟨by linarith, by linarith, by linarith⟩

section Damage

variable {κ σ₀ T : ℝ} {θ : ℝ → ℝ}

/-- The creep rate and the damage rate of the dwell, integrable from any instant on. -/
theorem squareRate_integrable (hκ : 0 < κ) (hσ₀ : 1 < σ₀) (hθc : Continuous θ)
    (hθm : StrictMono θ) (hθ0 : θ 0 = 0)
    (hθd : ∀ t, 0 < t → HasDerivAt θ (1 / clockStrain κ σ₀ (θ t)) t) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) :
    IntervalIntegrable (fun t => squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t))) volume x y ∧
    ∫ t in x..y, squareRate (clockStress κ σ₀ (θ t)) (0 + clockStrain κ σ₀ (θ t))
      = clockStrain κ σ₀ (θ y) - clockStrain κ σ₀ (θ x) ∧
    IntervalIntegrable (fun t => squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t)) / smdeShelved 1 1 0 1 100 (squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t))) (clockStress κ σ₀ (θ t))) volume x y := by
  have hE : (0 : ℝ) < κ / 1 := by rwa [div_one]
  have hdw : IsSHFloorDwell κ 1 (fun s e => norton 1 2 s / e ^ (1 : ℝ)) 1 σ₀ 0 y
      (fun t => clockStress κ σ₀ (θ t)) (fun t => clockStrain κ σ₀ (θ t)) := by
    have := squareRate_dwell (E := κ) (Z := 1) (T := y) hE hσ₀ hθc hθm hθ0
      (by simpa only [div_one] using hθd)
    rw [div_one] at this
    exact this
  have hprop := norton_properties (A := 1) (n := 2) zero_le_one (by norm_num)
  obtain ⟨h1, h2⟩ := shFloor_strain_integral hE hσ₀.le hprop.1
    (by rw [norton_of_nonneg zero_le_one]; positivity)
    (fun e he => Real.rpow_pos_of_pos he 1) hdw hx hxy le_rfl
  have h1' : IntervalIntegrable (fun t => squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t))) volume x y := h1
  refine ⟨h1', h2, ?_⟩
  have hθnn : ∀ t, 0 ≤ t → 0 ≤ θ t := fun t ht => hθ0 ▸ hθm.monotone ht
  have hpos : ∀ t ∈ Ioc x y, 0 ≤ squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t)) := by
    intro t ht
    have ht0 : 0 ≤ t := hx.trans ht.1.le
    have hs := (clockStress_bounds hκ hσ₀ (hθnn t ht0)).1
    have he := (hθnn t ht0).trans (clockStrain_bounds hκ hσ₀ (hθnn t ht0)).1
    rw [squareRate_eq (by linarith), zero_add]
    positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy] at h1' ⊢
  refine h1'.mono' ?_ ?_
  · refine (h1'.aestronglyMeasurable.aemeasurable.div ?_).aestronglyMeasurable
    have hm : (fun t => smdeShelved 1 1 0 1 100 (squareRate (clockStress κ σ₀ (θ t))
        (0 + clockStrain κ σ₀ (θ t))) (clockStress κ σ₀ (θ t)))
        = fun t => max 1 (min 100 (squareRate (clockStress κ σ₀ (θ t))
          (0 + clockStrain κ σ₀ (θ t)))) := by
      funext t
      simp [smdeShelved, smde, Real.rpow_one]
    rw [hm]
    exact aemeasurable_const.max (aemeasurable_const.min h1'.aestronglyMeasurable.aemeasurable)
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht => ?_
    have hr := hpos t ht
    obtain ⟨b1, b2, -⟩ := squareRate_damage_bounds (squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t))) (clockStress κ σ₀ (θ t))
    rw [Real.norm_of_nonneg ((le_min hr zero_le_one).trans b1)]
    exact b2

/-- From the clock reading 1 on, the damage grows at least as fast as the clock. -/
theorem squareRate_damage_lower (hκ : 0 < κ) (hσ₀ : 1 < σ₀) (hθc : Continuous θ)
    (hθm : StrictMono θ) (hθ0 : θ 0 = 0)
    (hθd : ∀ t, 0 < t → HasDerivAt θ (1 / clockStrain κ σ₀ (θ t)) t) {b : ℝ} (hb : θ b = 1)
    (hbT : b ≤ T) :
    θ T - 1 ≤ ∫ t in (0 : ℝ)..T, squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t)) / smdeShelved 1 1 0 1 100 (squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t))) (clockStress κ σ₀ (θ t)) := by
  have hb0 : 0 < b := by
    rw [← hθm.lt_iff_lt, hθ0, hb]
    exact one_pos
  have hθnn : ∀ t, 0 ≤ t → 0 ≤ θ t := fun t ht => hθ0 ▸ hθm.monotone ht
  have hI := fun {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) =>
    squareRate_integrable hκ hσ₀ hθc hθm hθ0 hθd hx hxy
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI le_rfl hb0.le).2.2
    (hI hb0.le hbT).2.2]
  have hfirst : 0 ≤ ∫ t in (0 : ℝ)..b, squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t)) / smdeShelved 1 1 0 1 100 (squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t))) (clockStress κ σ₀ (θ t)) := by
    apply intervalIntegral.integral_nonneg hb0.le
    intro t ht
    have hs := (clockStress_bounds hκ hσ₀ (hθnn t ht.1)).1
    have he := (hθnn t ht.1).trans (clockStrain_bounds hκ hσ₀ (hθnn t ht.1)).1
    have hr : 0 ≤ squareRate (clockStress κ σ₀ (θ t)) (0 + clockStrain κ σ₀ (θ t)) := by
      rw [squareRate_eq (by linarith), zero_add]
      positivity
    exact (le_min hr zero_le_one).trans (squareRate_damage_bounds _ _).1
  have hclock : ContinuousOn (fun t => 1 / clockStrain κ σ₀ (θ t)) (Icc b T) := by
    intro t ht
    have ht0 : 0 < t := hb0.trans_le ht.1
    have hp : 0 < θ t := hθ0 ▸ hθm ht0
    exact (continuousAt_const.div ((clockStrain_hasDerivAt hκ hσ₀ hp.le).continuousAt.comp
      hθc.continuousAt) (hp.trans_le (clockStrain_bounds hκ hσ₀ hp.le).1).ne').continuousWithinAt
  have hint : IntervalIntegrable (fun t => 1 / clockStrain κ σ₀ (θ t)) volume b T := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hbT]
  have hval : ∫ t in b..T, 1 / clockStrain κ σ₀ (θ t) = θ T - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := θ) (fun t ht => ?_) hint, hb]
    rw [uIcc_of_le hbT] at ht
    exact hθd t (hb0.trans_le ht.1)
  have hsecond := intervalIntegral.integral_mono_on hbT hint (hI hb0.le hbT).2.2 (fun t ht => ?_)
  · linarith
  · have h1 : 1 ≤ θ t := hb ▸ hθm.monotone ht.1
    have hs := (clockStress_bounds hκ hσ₀ (by linarith : 0 ≤ θ t)).1
    have he : 1 ≤ clockStrain κ σ₀ (θ t) :=
      h1.trans (clockStrain_bounds hκ hσ₀ (by linarith)).1
    have he0 : 0 < clockStrain κ σ₀ (θ t) := by linarith
    have hr : squareRate (clockStress κ σ₀ (θ t)) (0 + clockStrain κ σ₀ (θ t))
        = clockStress κ σ₀ (θ t) ^ 2 / clockStrain κ σ₀ (θ t) := by
      rw [squareRate_eq (by linarith), zero_add]
    refine le_trans (le_min ?_ ?_) (squareRate_damage_bounds _ _).1
    · rw [hr]
      exact div_le_div_of_nonneg_right (by nlinarith) he0.le
    · rw [div_le_one he0]
      exact he

/-- Up to an instant `b` the damage is at most `b` plus a hundredth of the creep strain, and
after it at most the creep strain. -/
theorem squareRate_damage_upper (hκ : 0 < κ) (hσ₀ : 1 < σ₀) (hθc : Continuous θ)
    (hθm : StrictMono θ) (hθ0 : θ 0 = 0)
    (hθd : ∀ t, 0 < t → HasDerivAt θ (1 / clockStrain κ σ₀ (θ t)) t) {b : ℝ} (hb : 0 ≤ b)
    (hbT : b ≤ T) :
    ∫ t in (0 : ℝ)..T, squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t)) / smdeShelved 1 1 0 1 100 (squareRate (clockStress κ σ₀ (θ t))
      (0 + clockStrain κ σ₀ (θ t))) (clockStress κ σ₀ (θ t))
      ≤ b + clockStrain κ σ₀ (θ T) - 99 / 100 * clockStrain κ σ₀ (θ b) := by
  have hθnn : ∀ t, 0 ≤ t → 0 ≤ θ t := fun t ht => hθ0 ▸ hθm.monotone ht
  have hI := fun {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) =>
    squareRate_integrable hκ hσ₀ hθc hθm hθ0 hθd hx hxy
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI le_rfl hb).2.2 (hI hb hbT).2.2]
  have hstart : clockStrain κ σ₀ (θ 0) = 0 := by
    simp only [hθ0, clockStrain, clockStress_zero hσ₀, sub_self, zero_div, add_zero]
  have h1 := intervalIntegral.integral_mono_on hb (hI le_rfl hb).2.2
    ((intervalIntegrable_const (c := (1 : ℝ))).add ((hI le_rfl hb).1.div_const 100))
    fun t ht => (squareRate_damage_bounds _ _).2.2
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hI le_rfl hb).1.div_const 100),
    intervalIntegral.integral_div, (hI le_rfl hb).2.1, hstart] at h1
  have h2 := intervalIntegral.integral_mono_on hbT (hI hb hbT).2.2 (hI hb hbT).1
    fun t ht => (squareRate_damage_bounds _ _).2.1
  rw [(hI hb hbT).2.1] at h2
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
  linarith

end Damage

/-- **G10 (primary load and strain hardening: more follow-up can give less damage).** Creep rate
`σ²/e` with primary creep restarted, modulus 100, start stress 201, stress of the primary load 1,
dwell length 240, and a ductility equal to the creep rate between the shelves 1 and 100. With
`Z = 1` the damage is at least 19. With `Z = 10` it is less than 15. Without the primary load
`G6a` excludes this. -/
theorem shFloor_damage_not_mono_Z :
    ∃ σ₁ ε₁ σ₂ ε₂ : ℝ → ℝ,
      IsSHFloorDwell 100 1 (fun s e => norton 1 2 s / e ^ (1 : ℝ)) 1 201 0 240 σ₁ ε₁ ∧
      IsSHFloorDwell 100 10 (fun s e => norton 1 2 s / e ^ (1 : ℝ)) 1 201 0 240 σ₂ ε₂ ∧
      ∫ t in (0 : ℝ)..240, norton 1 2 (σ₂ t) / (0 + ε₂ t) ^ (1 : ℝ) /
          smdeShelved 1 1 0 1 100 (norton 1 2 (σ₂ t) / (0 + ε₂ t) ^ (1 : ℝ)) (σ₂ t) < 15 ∧
      19 ≤ ∫ t in (0 : ℝ)..240, norton 1 2 (σ₁ t) / (0 + ε₁ t) ^ (1 : ℝ) /
          smdeShelved 1 1 0 1 100 (norton 1 2 (σ₁ t) / (0 + ε₁ t) ^ (1 : ℝ)) (σ₁ t) := by
  have hσ : (1 : ℝ) < 201 := by norm_num
  have hclock : ∀ κ : ℝ, 0 < κ → ContinuousOn (clockStrain κ 201) (Ici 0) := fun κ hκ τ hτ =>
    (clockStrain_hasDerivAt hκ hσ hτ).continuousAt.continuousWithinAt
  have hint : ∀ κ : ℝ, 0 < κ → ∀ y, 0 ≤ y →
      IntervalIntegrable (clockStrain κ 201) volume 0 y := by
    intro κ hκ y hy
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy]
    exact (hclock κ hκ).mono fun x hx => hx.1
  have hlin : ∀ c y : ℝ, ∫ x in (0 : ℝ)..y, (x + c) = y ^ 2 / 2 + c * y := by
    intro c y
    rw [intervalIntegral.integral_add (f := fun x => x) (g := fun _ => c)
      (continuous_id.intervalIntegrable _ _)
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hup : ∀ κ : ℝ, 0 < κ → ∀ y, 0 ≤ y →
      ∫ x in (0 : ℝ)..y, clockStrain κ 201 x ≤ y ^ 2 / 2 + (201 - 1) / κ * y := by
    intro κ hκ y hy
    rw [← hlin]
    exact intervalIntegral.integral_mono_on hy (hint κ hκ y hy)
      ((continuous_id.add continuous_const).intervalIntegrable _ _)
      fun x hx => (clockStrain_bounds hκ hσ hx.1).2
  -- the first dwell, `E/Z = 100`
  have h100 : (0 : ℝ) < 100 / 1 := by norm_num
  obtain ⟨θ₁, c₁, m₁, z₁, d₁, i₁⟩ := exists_inverse_clock (hclock _ h100)
    fun τ hτ => (clockStrain_bounds h100 hσ hτ).1
  have hT₁ : 20 ≤ θ₁ 240 := by
    rw [← i₁ 20 (by norm_num)]
    apply m₁.monotone
    have := hup _ h100 20 (by norm_num)
    norm_num at this
    linarith
  have hb₁ := hup _ h100 1 (by norm_num)
  have low := squareRate_damage_lower (T := 240) h100 hσ c₁ m₁ z₁ d₁ (i₁ 1 zero_le_one)
    (by norm_num at hb₁ ⊢; linarith)
  -- the second dwell, `E/Z = 10`
  have h10 : (0 : ℝ) < 100 / 10 := by norm_num
  obtain ⟨θ₂, c₂, m₂, z₂, d₂, i₂⟩ := exists_inverse_clock (hclock _ h10)
    fun τ hτ => (clockStrain_bounds h10 hσ hτ).1
  have hT₂ : θ₂ 240 ≤ 49 / 5 := by
    rw [← i₂ (49 / 5) (by norm_num)]
    apply m₂.monotone
    -- the strain is at least `x + 20 + σ'/200`
    have hd : ∀ x ∈ uIcc (0 : ℝ) (49 / 5), HasDerivAt
        (fun x => x ^ 2 / 2 + 20 * x + clockStress (100 / 10) 201 x / 200)
        (x + 20 + -(100 / 10) * (clockStress (100 / 10) 201 x ^ 2 - 1) / 200) x := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      have := (((hasDerivAt_pow 2 x).div_const 2).add ((hasDerivAt_id x).const_mul 20)).add
        ((clockStress_hasDerivAt h10 hσ hx.1).div_const 200)
      refine this.congr_deriv ?_
      push_cast
      ring
    have hc : ContinuousOn (fun x => x + 20 + -(100 / 10) *
        (clockStress (100 / 10) 201 x ^ 2 - 1) / 200) (uIcc 0 (49 / 5)) := by
      intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      have := (clockStress_hasDerivAt h10 hσ hx.1).continuousAt
      exact (by fun_prop : ContinuousAt (fun x => x + 20 + -(100 / 10) *
        (clockStress (100 / 10) 201 x ^ 2 - 1) / 200) x).continuousWithinAt
    have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 49 / 5)
      hc.intervalIntegrable (hint _ h10 _ (by norm_num)) (fun x hx => ?_)
    · rw [hv, clockStress_zero hσ] at hm
      have := (clockStress_bounds h10 hσ (by norm_num : (0 : ℝ) ≤ 49 / 5)).1
      norm_num at hm this ⊢
      linarith
    · have := (clockStress_bounds h10 hσ hx.1).1
      unfold clockStrain
      norm_num at this ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr this) (sub_nonneg.mpr this)]
  have ha₂ := hup _ h10 (1 / 5) (by norm_num)
  have ha0 : 0 ≤ ∫ x in (0 : ℝ)..1 / 5, clockStrain (100 / 10) 201 x :=
    intervalIntegral.integral_nonneg (by norm_num)
      fun x hx => hx.1.trans (clockStrain_bounds h10 hσ hx.1).1
  have up := squareRate_damage_upper (T := 240) h10 hσ c₂ m₂ z₂ d₂ ha0
    (by norm_num at ha₂ ⊢; linarith)
  rw [i₂ (1 / 5) (by norm_num)] at up
  -- the stress has relaxed by the clock reading 1/5
  have hexp : Real.exp (-(2 * (100 / 10) * (1 / 5))) ≤ 1 / 16 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h4 : Real.exp (-(2 * (100 / 10) * (1 / 5))) = (Real.exp 1 ^ 4)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]
      norm_num
    rw [h4, one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith [pow_le_pow_left₀ (by norm_num) h2 4])
  have hs := clockStress_bounds h10 hσ (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hs1 : clockStress (100 / 10) 201 (1 / 5) - 1 ≤ 2 / 15 := by
    nlinarith [hs.1, hs.2.2]
  have hstrain : clockStrain (100 / 10) 201 (1 / 5) ≥ 20 := by
    unfold clockStrain
    norm_num at hs1 ⊢
    linarith
  have hend := (clockStrain_bounds h10 hσ (z₂ ▸ m₂.monotone (by norm_num : (0 : ℝ) ≤ 240) :
    0 ≤ θ₂ 240)).2
  refine ⟨_, _, _, _, squareRate_dwell h100 hσ c₁ m₁ z₁ d₁, squareRate_dwell h10 hσ c₂ m₂ z₂ d₂,
    lt_of_le_of_lt up ?_, le_trans ?_ low⟩
  · norm_num at ha₂ hend hstrain ⊢
    linarith
  · linarith

end Part1
