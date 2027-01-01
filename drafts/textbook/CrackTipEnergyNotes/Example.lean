module

public import CrackTipEnergy.Example
public import CrackTipEnergyNotes.AntiplaneBalance
public import CrackTipEnergyNotes.OpeningMode
public import CrackTipEnergyNotes.PlaneBalance
public import CrackTipEnergyNotes.StrainRatio
public import CrackTipEnergyNotes.Strip
public import CrackTipEnergyNotes.WeightedMean

/-!
# Cases with numbers

* `worked_example`, `Example.unbounded_flux_applied`: the crack-type field with a stress `r^(-1/4)`
  for `n = 5`, and with `r^(-3/5)` for `n = 2`.
* `Example.finite_dissipation_not_enough_applied`: the strip of high stress for `n = 4`.
* `parallel_balanced`, `uniform_shear`: fields that meet the conditions of the energy balances.
* `stretched`: an elastic field whose flux increases towards the tip.
* `Example.ringMean_swing_length_applied` and the two after it: means of `sin(2/ρ)`,
  `2 + sin(ln ρ)` and `sin(1/ρ)`.
* `Example.opening_limit_applied`: the elastic crack in the opening mode for `n = 2`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

/-! ### the crack-type field and the strip -/

/-- `n = 2` and the stress `r^(-3/5)`: conditions 1 to 3 hold, and the flux grows without bound. -/
theorem Example.unbounded_flux_applied :
    IsEnvelope 2 1 (powerField 1 (3 / 5)) (fun r => 1 * r ^ (-(3 / 5) : ℝ)) ∧
    Tendsto (energyFlux 1 (powerField 1 (3 / 5)) (frontCreep 1 1 2 (powerField 1 (3 / 5))))
      (𝓝[>] 0) atTop :=
  have h := unbounded_flux one_pos one_pos zero_le_one one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  ⟨h.1, h.2.2⟩

/-- **The worked example**: `n = 5`, `s = 1/4`, all constants one. Conditions 1 to 3 of T1 hold, the
integral of condition 3 is 2, and `Φ(r) = (π + C(5/4))·r^(1/2)`. -/
theorem worked_example :
    IsEnvelope 5 1 (powerField 1 (1 / 4)) (fun r => 1 * r ^ (-(1 / 4) : ℝ)) ∧
    IsSteadyCreep 1 1 5 1 (powerField 1 (1 / 4)) (frontCreep 1 1 5 (powerField 1 (1 / 4))) ∧
    ∫ r in (0 : ℝ)..1, (1 * r ^ (-(1 / 4) : ℝ)) ^ ((5 : ℝ) + 1) * r = 2 ∧
    ∀ r, 0 < r → energyFlux 1 (powerField 1 (1 / 4)) (frontCreep 1 1 5 (powerField 1 (1 / 4))) r
      = (π + creepConstant (5 / 4)) * r ^ (1 / 2 : ℝ) := by
  refine ⟨powerField_envelope one_pos (by norm_num) (by norm_num) (by norm_num) one_pos,
    frontCreep_steady one_pos (by norm_num) (by norm_num) one_pos, ?_, fun r hr => ?_⟩
  · have : ∫ r in (0 : ℝ)..1, (1 * r ^ (-(1 / 4) : ℝ)) ^ ((5 : ℝ) + 1) * r =
        ∫ r in (0 : ℝ)..1, r ^ (-(1 / 2) : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
      rw [uIoc_of_le zero_le_one] at hr
      rw [one_mul, ← rpow_mul hr.1.le, ← rpow_add_one hr.1.ne']
      norm_num
    rw [this, integral_rpow (Or.inl (by norm_num))]
    norm_num
  · rw [(power_flux one_pos one_pos (by norm_num) (by norm_num) hr).2]
    norm_num
    ring

/-- The case drawn in the book: `n = 4`, `a = 0.38`, `b = 0.18`. -/
theorem Example.finite_dissipation_not_enough_applied :
    Tendsto (energyFlux 1 (stripField 0.38 0.18) (frontCreep 1 1 4 (stripField 0.38 0.18)))
      (𝓝[>] 0) atTop :=
  (finite_dissipation_not_enough (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2.2.2

/-! ### the energy balance -/

/-- **The balance applied**: a unit stress parallel to the crack. The flux is `π·r²`, and the
dissipation per volume is 1, so that the balance says that the area of the ring is
`π·(r₂² - r₁²)`. -/
theorem parallel_balanced : IsBalancedCrack 1 (3 / 10) 1 1 5 2 parallel (fun p => p.1 / 2) where
  smooth p _ _ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold parallel <;> fun_prop
  horizontal p _ _ := by simp [parallel]
  vertical p _ _ := by simp [parallel]
  strain p _ _ := by
    obtain ⟨h1, h2, h3, h4⟩ := parallel_grad p
    rw [h1, h2, h3, h4]
    simp only [PlaneFields.exx, PlaneFields.eyy, PlaneFields.exy, parallel]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  flow x y _ _ := by
    have hm : parallel.mises (x, y) = 1 := by norm_num [PlaneFields.mises, parallel]
    have ix := hasDerivAt_id' x
    rw [hm, one_rpow]
    simp only [PlaneFields.mean, parallel]
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert ix.neg using 1
      norm_num
    · convert ix.div_const 2 using 1
      norm_num
    · convert hasDerivAt_const x (0:ℝ) using 1
      norm_num
    · convert ix.div_const 2 using 1
      norm_num
  thickness := Or.inl fun _ _ _ => rfl
  bounded r₁ _ := by
    refine ⟨3, fun p _ _ hp => ?_⟩
    have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_two : |p.1| ≤ 2)
    have hy := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) zero_le_two : |p.2| ≤ 2)
    rw [(parallel_grad p).1, (parallel_grad p).2.2.1]
    simp only [parallel]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · exact abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  faces r _ g hg := by
    rcases hg with rfl | rfl <;> simp [parallel]
  ahead r _ g hg := by
    have h1 : parallel.uxx = fun p => 1 - p.1 := funext fun p => (parallel_grad p).1
    have h2 : parallel.uyx = fun p => p.2 / 2 := funext fun p => (parallel_grad p).2.2.1
    have hc : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) := fun f hf h0 => by
      have := hf.tendsto 0
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    unfold pol
    rcases hg with rfl | rfl | rfl | rfl
    · simp [parallel]
    · simp [parallel]
    · rw [h1]
      exact hc _ (by fun_prop) (by simp)
    · rw [h2]
      exact hc _ (by fun_prop) (by simp)

/-- The flux of this field is larger on the larger circle. -/
theorem Example.parallel_applied :
    planeFlux 1 (3 / 10) parallel (1 / 2) ≤ planeFlux 1 (3 / 10) parallel 1 :=
  (plane_balance parallel_balanced one_pos zero_le_one one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2

/-- **T3 without a condition on the flux.** The unit stress parallel to the crack meets the
conditions of T3 and those of the energy balance in the disc of radius 1, so that the flux vanishes
at the tip. Its flux is `π·r²`, which shows the same. -/
theorem Example.planeFlux_tendsto_zero_of_balanced_applied :
    Tendsto (planeFlux 1 (3 / 10) parallel) (𝓝[>] 0) (𝓝 0) :=
  planeFlux_tendsto_zero_of_balanced parallel_envelope parallel_crack
    (parallel_balanced.mono zero_le_one one_le_two) one_pos zero_le_one one_pos (by norm_num)
    one_pos

/-- **The balance in anti-plane shear applied**: the uniform stress `τ_xz = 1`, parallel to the
crack front. -/
theorem uniform_shear : IsAntiplaneCrack 1 1 1 4 2 (fun _ => 1) (fun _ => 0) (fun p => -p.1)
    (fun _ => 0) where
  smooth p _ _ := ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  equilibrium p _ _ := by simp
  compatible p _ _ := by simp [fderiv_fst]
  creep p _ _ := by simp [fderiv_fst]
  bounded r₁ _ := by
    refine ⟨2, fun p _ _ hp => ?_⟩
    have hx : |p.1| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_two
    exact ⟨by norm_num, by norm_num, by rwa [abs_neg]⟩
  faces r _ := by simp
  ahead r _ := by
    refine ⟨by simp, ?_⟩
    have hf : Continuous fun h : ℝ => (1 / 1 + -(pol r h).1) - (1 / 1 + -(pol r (-h)).1) := by
      unfold pol
      fun_prop
    have := hf.tendsto 0
    simp only [neg_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds

/-- The flux of this field is larger on the larger circle. -/
theorem Example.antiplane_balance_applied :
    antiplaneFlux 1 (fun _ => 1) (fun _ => 0) (fun p => -p.1) (1 / 2) ≤
      antiplaneFlux 1 (fun _ => 1) (fun _ => 0) (fun p => -p.1) 1 :=
  (antiplane_balance uniform_shear one_pos zero_le_one one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2

/-! ### a flux that increases towards the tip -/

/-- **The condition of T3 (c) is not a consequence of conditions 1 to 6.** Elastic field without
creep: `u_x = x + x²/2`, `u_y = 0`, `E = 1`, `ν = 0`. -/
noncomputable def stretched : PlaneFields where
  σxx p := 1 + p.1
  σyy _ := 0
  σxy _ := 0
  σzz _ := 0
  cxx _ := 0
  cyy _ := 0
  cxy _ := 0
  ux p := p.1 + p.1 ^ 2 / 2
  uy _ := 0

theorem stretched_grad (p : ℝ × ℝ) :
    stretched.uxx p = 1 + p.1 ∧ stretched.uxy p = 0 ∧ stretched.uyx p = 0 ∧
    stretched.uyy p = 0 := by
  obtain ⟨x, y⟩ := p
  have d1 : DifferentiableAt ℝ stretched.ux (x, y) := by
    unfold stretched
    fun_prop
  have ix := hasDerivAt_id' x
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := fderiv_fst_eq d1 (ix.add ((ix.pow 2).div_const 2))
    rw [PlaneFields.uxx, this]
    ring
  · exact fderiv_snd_eq d1 (hasDerivAt_const y (x + x ^ 2 / 2))
  · simp [PlaneFields.uyx, stretched]
  · simp [PlaneFields.uyy, stretched]

/-- Conditions 1, 2, 4, 5 and 6 of T3 hold for it. Condition 3 holds with the envelope `T = 2`. -/
theorem stretched_crack :
    IsPlaneCrack 1 0 0 1 3 1 stretched ∧ ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 →
      |stretched.σxx p| ≤ 2 ∧ |stretched.σyy p| ≤ 2 ∧ |stretched.σxy p| ≤ 2 ∧
      |stretched.σzz p| ≤ 2 := by
  refine ⟨?_, fun p hp => ?_⟩
  · exact
    { smooth := fun p _ _ => by
        unfold stretched
        refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop
      equilibrium := fun p _ _ => by simp [stretched]
      strain := fun p _ _ => by
        obtain ⟨h1, h2, h3, h4⟩ := stretched_grad p
        rw [h1, h2, h3, h4]
        simp [PlaneFields.exx, PlaneFields.eyy, PlaneFields.exy, stretched]
      flow := fun x y _ _ => by
        simp only [stretched, zero_div, mul_zero, zero_mul, neg_zero]
        exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
      entry := ⟨0, fun y _ _ => by simp [stretched]⟩
      faces := fun x _ => by simp [stretched]
      ahead := fun x _ => by simp [stretched]
      bounded := fun r _ => by
        refine ⟨2, fun p _ _ hp => ?_⟩
        have hx := abs_le.1
          (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one : |p.1| ≤ 1)
        simp only [stretched]
        exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by norm_num⟩
      integrable := fun r _ => by
        have h1 : stretched.uyx = fun _ => 0 := funext fun p => (stretched_grad p).2.2.1
        rw [h1]
        exact integrableOn_zero
      measurable := by
        unfold stretched
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fun_prop }
  · have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one : |p.1| ≤ 1)
    simp only [stretched]
    exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num, by norm_num, by norm_num⟩

/-- Its flux is `-π·r²`: it increases towards the tip. -/
theorem stretched_flux (r : ℝ) : planeFlux 1 0 stretched r = -(π * r ^ 2) := by
  have h : ∀ θ, planeDensity 1 0 stretched r θ
      = -(r / 2) * cos θ - r ^ 2 * cos θ ^ 2 - r ^ 3 / 2 * cos θ ^ 3 := by
    intro θ
    rw [planeDensity, (stretched_grad _).1, (stretched_grad _).2.2.1]
    simp only [PlaneFields.energy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.ezz,
      PlaneFields.exy, stretched]
    ring
  have i1 : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-π) π := fun f hf =>
    hf.intervalIntegrable _ _
  simp only [planeFlux, h]
  rw [intervalIntegral.integral_sub (i1 _ (by fun_prop)) (i1 _ (by fun_prop)),
    intervalIntegral.integral_sub (i1 _ (by fun_prop)) (i1 _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_cos, integral_cos_pow_three]
  simp
  ring

/-- The envelope of the elastic field `stretched`: with `stretched_crack` and `stretched_flux` it
satisfies conditions 1 to 6 of T3 for `n = 3`, and its flux increases towards the tip. -/
theorem stretched_envelope : IsPlaneEnvelope 3 1 stretched (fun _ => 2) where
  anti := antitoneOn_const
  bound p _ hp := stretched_crack.2 p (by simpa using hp)
  finite := Continuous.intervalIntegrable (by fun_prop) _ _

/-- Horizontal equilibrium fails for the field `stretched`. -/
theorem stretched_force (p : ℝ × ℝ) :
    fderiv ℝ stretched.σxx p (1, 0) + fderiv ℝ stretched.σxy p (0, 1) = 1 := by
  have h1 : DifferentiableAt ℝ stretched.σxx (p.1, p.2) := by
    unfold stretched
    fun_prop
  have := fderiv_fst_eq h1 ((hasDerivAt_id' p.1).const_add 1)
  rw [show p = (p.1, p.2) from rfl, this]
  simp [stretched]

/-- **A rigid rotation has no strain**, and its rotation is any number `ω`. -/
theorem rigid_rotation (ω : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => -ω * q.2) p (1, 0) = 0 ∧
    fderiv ℝ (fun q : ℝ × ℝ => ω * q.1) p (0, 1) = 0 ∧
    fderiv ℝ (fun q : ℝ × ℝ => -ω * q.2) p (0, 1)
      + fderiv ℝ (fun q : ℝ × ℝ => ω * q.1) p (1, 0) = 0 ∧
    (fderiv ℝ (fun q : ℝ × ℝ => ω * q.1) p (1, 0)
      - fderiv ℝ (fun q : ℝ × ℝ => -ω * q.2) p (0, 1)) / 2 = ω := by
  obtain ⟨x, y⟩ := p
  have d1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => -ω * q.2) (x, y) := by fun_prop
  have d2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ω * q.1) (x, y) := by fun_prop
  have e1 := fderiv_fst_eq d1 (hasDerivAt_const x (-ω * y))
  have e2 := fderiv_snd_eq d2 (hasDerivAt_const y (ω * x))
  have e3 := fderiv_snd_eq d1 ((hasDerivAt_id' y).const_mul (-ω))
  have e4 := fderiv_fst_eq d2 ((hasDerivAt_id' x).const_mul ω)
  rw [e1, e2, e3, e4]
  exact ⟨rfl, rfl, by ring, by ring⟩

/-! ### the weighted mean -/

/-- The weight `cubic` and the function `sin (2/ρ)`. At the radius 1/10,000 its mean is below 0.27,
while the function is 1 and -1 at smaller distances. -/
theorem Example.ringMean_swing_length_applied :
    |ringMean cubic (fun ρ => sin (2 / ρ)) (1 / 10000)| < 0.27 ∧
    (∃ ρ ∈ Ioo 0 (1 / 10000), sin (2 / ρ) = 1) ∧ ∃ ρ ∈ Ioo 0 (1 / 10000), sin (2 / ρ) = -1 := by
  obtain ⟨a, b⟩ := ringMean_swing_length cubic_weight.1 two_pos
  exact ⟨(a _ (by norm_num)).trans_lt (by norm_num), b _ (by norm_num)⟩

/-- The function `2 + sin (ln ρ)` has the same values at all distances that differ by the factor
`exp (2 π)`. So has its mean with the weight `cubic`. The mean is at least 1 and does not tend to
zero. -/
theorem Example.ringMean_periodic_applied :
    (∀ r, ringMean cubic (fun ρ => 2 + sin (log ρ)) (exp (-(2 * π)) * r) =
      ringMean cubic (fun ρ => 2 + sin (log ρ)) r) ∧
    ¬ Tendsto (ringMean cubic fun ρ => 2 + sin (log ρ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, b⟩ := ringMean_periodic cubic (Φ := fun ρ => 2 + sin (log ρ)) (c := exp (-(2 * π)))
    (exp_pos _) (exp_lt_one_iff.2 (by linarith [pi_pos])) fun ρ => by
      rcases eq_or_ne ρ 0 with rfl | h
      · simp
      · rw [log_mul (exp_pos _).ne' h, log_exp, neg_add_eq_sub, sin_sub_two_pi]
  refine ⟨a, fun t => ?_⟩
  have hc := cubic_continuous
  have cw : Continuous fun ρ : ℝ => 2 * ρ / 1 ^ 2 * cubic (ρ ^ 2 / 1 ^ 2) := by fun_prop
  have mf : Measurable fun ρ : ℝ => 2 + sin (log ρ) := by fun_prop
  have i : IntervalIntegrable
      (fun ρ => 2 * ρ / 1 ^ 2 * cubic (ρ ^ 2 / 1 ^ 2) * (2 + sin (log ρ))) volume 0 1 := by
    refine ((cw.mul_const 3).intervalIntegrable 0 1).mono_fun
      (cw.measurable.mul mf).aestronglyMeasurable (Eventually.of_forall fun ρ => ?_)
    simp only [norm_mul _ (2 + sin (log ρ)), norm_mul _ (3 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_eq_abs, norm_eq_abs, abs_le, abs_of_pos three_pos]
    constructor <;> linarith [neg_one_le_sin (log ρ), sin_le_one (log ρ)]
  have low := ringMean_ge (a := 1) cubic_weight.1 cubic_weight.2 cubic_total one_pos i fun ρ _ => by
    linarith [neg_one_le_sin (log ρ)]
  linarith [b t 1 one_pos]

/-- The conditions of `no_infinite_limit` hold for `sin(1/ρ)`, a function without a limit. -/
theorem Example.no_infinite_limit_applied :
    ¬ Tendsto (fun ρ : ℝ => sin (1 / ρ)) (𝓝[>] 0) atTop ∧
    ¬ Tendsto (fun ρ : ℝ => sin (1 / ρ)) (𝓝[>] 0) atBot := by
  refine no_infinite_limit fun κ κ₁ κ₂ H hκ => ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have cκ := hκ.continuous
    have cw : Continuous fun ρ : ℝ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) := by fun_prop
    have mf : Measurable fun ρ : ℝ => sin (1 / ρ) := by fun_prop
    refine (cw.intervalIntegrable 0 r).mono_fun (cw.measurable.mul mf).aestronglyMeasurable
      (Eventually.of_forall fun ρ => ?_)
    exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _))
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    have t : Tendsto (fun r : ℝ => 5 * H * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (5 * H)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      (Eventually.of_forall fun r => abs_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using ringMean_swing hκ hr

/-! ### the bound of the flux -/

/-- `n = 3` and a unit stress without creep strain on the circle `r = 1/4`, so that `ε = 1/2` and
`M = 0`: the size of the flux is at most `2π + 3π/4`. -/
theorem Example.flux_le_applied :
    |energyFlux 1 (fun _ => 1) (fun _ => 0) (1 / 4)| ≤
      1 / 2 * (2 * π * 0 + π * (3 + 1)) + 3 * π / 1 * (1 / 4 * 1 ^ 2) := by
  refine flux_le one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl ?_
    (fun _ _ _ => by simp) fun _ _ _ => by simpa using by positivity
  have e : (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, rpow_intCast]; norm_num
  rw [e, ← rpow_mul two_pos.le]
  norm_num

/-! ### the crack in the opening mode -/

/-- `n = 2`, `ν = 0.3`, `E = K = R = 1`: the limit is 0.91. -/
theorem Example.opening_limit_applied :
    Tendsto (planeFlux 1 0.3 (openingField 1 0.3 (1 / √(2 * π)))) (𝓝[>] 0) (𝓝 0.91) := by
  have := (opening_limit (E := 1) (ν := 0.3) (v := 1) (n := 2) one_pos one_pos one_lt_two
    (by norm_num) one_pos).2.2
  norm_num at this ⊢
  exact this

end CrackTipNotes
