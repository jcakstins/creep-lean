module

public import CrackTipEnergy.ElasticField
public import CrackTipEnergy.PlaneFlux

/-!
# Fields that meet the conditions of the theorems

* `Example.bound_applied`: T1 for a stress `r^(-1/4)` that is infinite at the tip, with `n = 5`.
* `Example.weaker`: a field with the directions of the elastic one and the stress `r^(-1/4)`, for
  `fluxDensity_integrable` with `n = 3`.
* `parallel`: a unit stress parallel to the crack, in plane stress with `n = 5`. Its flux is `π·r²`
  (`parallel_flux`). T3b and T3c are applied to it.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

/-- **T1 applied**: `n = 5`, all constants one, and a stress `r^(-1/4)` that is infinite at the
tip. -/
theorem Example.bound_applied :
    ∃ (τ c : ℂ → ℂ) (T : ℝ → ℝ), IsEnvelope 5 1 τ T ∧ IsSteadyCreep 1 1 5 1 τ c ∧
      (∀ z, ‖τ z‖ = ‖z‖ ^ (-(1 / 4) : ℝ)) ∧ Tendsto (energyFlux 1 τ c) (𝓝[>] 0) (𝓝 0) := by
  have h : IsEnvelope 5 1 (fun z => ((‖z‖ ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * Complex.I)
      (fun r => r ^ (-(1 / 4) : ℝ)) :=
    { anti := fun x hx y _ hxy => rpow_le_rpow_of_nonpos hx.1 hxy (by norm_num)
      bound := fun z _ _ => by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs,
          abs_of_nonneg (by positivity)]
      finite := by
        refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).congr
            fun r hr => ?_
        rw [uIoc_of_le zero_le_one] at hr
        rw [← rpow_mul hr.1.le, ← rpow_add_one hr.1.ne']
        norm_num }
  have hc : IsSteadyCreep 1 1 5 1 _ (creepOf 1 1 5 1 fun z =>
    ((‖z‖ ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * Complex.I) :=
    creepOf_steady (by norm_num) fun y hy => by
      refine (Complex.continuous_ofReal.comp
        ((line_continuous y).norm.rpow_const fun s => Or.inl ?_)).mul continuous_const
      exact norm_ne_zero_iff.2 (line_ne_zero hy s)
  refine ⟨_, _, _, h, hc, fun z => ?_,
    energyFlux_tendsto_zero h hc one_pos zero_le_one one_pos (by norm_num) one_pos⟩
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- A mode III field with the directions of the elastic field and a weaker rise of the stress at the
tip, `r ^ (-1/4)`. The faces of the crack are free. The field is not in equilibrium, which
`fluxDensity_integrable` does not ask for. -/
noncomputable def Example.weaker (z : ℂ) : ℂ := (‖z‖ ^ (1 / 4 : ℝ)) • fieldK √(2 * π) z

/-- `fluxDensity_integrable` applied to this field and its creep strain, with all constants one. The
exponent `n = 3` is the smallest that the theorem allows. The elastic field itself does not meet the
conditions there. -/
theorem Example.fluxDensity_integrable_applied :
    (∀ z, ‖Example.weaker z‖ = ‖z‖ ^ (-(1 / 4) : ℝ)) ∧
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, IntervalIntegrable
      (fluxDensity 1 Example.weaker (creepOf 1 1 3 1 Example.weaker) r) volume (-π) π := by
  have nm : ∀ z, ‖Example.weaker z‖ = ‖z‖ ^ (-(1 / 4) : ℝ) := fun z => by
    rw [Example.weaker, norm_smul, norm_fieldK, abs_of_nonneg (sqrt_nonneg _),
      sqrt_mul (x := 2 * π) (by positivity), norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel_left₀ (by positivity)]
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h, zero_rpow (by norm_num), zero_rpow (by norm_num), zero_mul]
    · rw [sqrt_eq_rpow, ← rpow_neg h.le, ← rpow_add h]
      norm_num
  have ms : Measurable Example.weaker := (measurable_norm.pow_const _).smul (fieldK_measurable _)
  have env : IsEnvelope 3 1 Example.weaker (fun r => r ^ (-(1 / 4) : ℝ)) :=
    { anti := fun x hx y _ hxy => rpow_le_rpow_of_nonpos hx.1 hxy (by norm_num)
      bound := fun z _ _ => (nm z).le
      finite := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun r hr => ?_
        rw [uIoc_of_le zero_le_one] at hr
        rw [← rpow_mul hr.1.le, ← rpow_add_one hr.1.ne']
        norm_num }
  have cr : IsSteadyCreep 1 1 3 1 Example.weaker (creepOf 1 1 3 1 Example.weaker) :=
    creepOf_steady (by norm_num) fun y hy =>
      ((line_continuous y).norm.rpow_const fun s => Or.inr (by norm_num)).smul
        (fieldK_continuous _ hy)
  exact ⟨nm, fluxDensity_integrable env cr one_pos zero_le_one one_pos le_rfl one_pos
      ms (creepOf_measurable ms)⟩

/-- A case with numbers: `n = 5`, `E = A = v = R = 1`, `ν = 3/10`, plane stress, a unit stress
parallel to the crack. -/
noncomputable def parallel : PlaneFields where
  σxx _ := 1
  σyy _ := 0
  σxy _ := 0
  σzz _ := 0
  cxx p := -p.1
  cyy p := p.1 / 2
  cxy _ := 0
  ux p := p.1 - p.1 ^ 2 / 2 - p.2 ^ 2 / 4
  uy p := p.2 * (p.1 / 2 - 3 / 10)

theorem parallel_grad (p : ℝ × ℝ) :
    parallel.uxx p = 1 - p.1 ∧ parallel.uxy p = -p.2 / 2 ∧ parallel.uyx p = p.2 / 2 ∧
    parallel.uyy p = p.1 / 2 - 3 / 10 := by
  obtain ⟨x, y⟩ := p
  have d1 : DifferentiableAt ℝ parallel.ux (x, y) := by
    unfold parallel
    fun_prop
  have d2 : DifferentiableAt ℝ parallel.uy (x, y) := by
    unfold parallel
    fun_prop
  have ix := hasDerivAt_id' x
  have iy := hasDerivAt_id' y
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := fderiv_fst_eq d1 ((ix.sub ((ix.pow 2).div_const 2)).sub_const (y ^ 2 / 4))
    rw [PlaneFields.uxx, this]
    ring
  · have := fderiv_snd_eq d1 (((iy.pow 2).div_const 4).const_sub (x - x ^ 2 / 2))
    rw [PlaneFields.uxy, this]
    ring
  · have := fderiv_fst_eq d2 (((ix.div_const 2).sub_const (3 / 10)).const_mul y)
    rw [PlaneFields.uyx, this]
    ring
  · have := fderiv_snd_eq d2 (iy.mul_const (x / 2 - 3 / 10))
    rw [PlaneFields.uyy, this]
    ring

theorem parallel_envelope : IsPlaneEnvelope 5 1 parallel fun _ => 1 where
  anti := antitoneOn_const
  bound p _ _ := by simp [parallel]
  finite := by simp

theorem parallel_crack : IsPlaneCrack 1 (3 / 10) 1 1 5 1 parallel where
  smooth p _ _ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold parallel; fun_prop)
  equilibrium p _ _ := by simp [parallel]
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
    refine ⟨?_, ?_, ?_⟩
    · convert ix.neg using 1
      norm_num
    · convert ix.div_const 2 using 1
      norm_num
    · convert hasDerivAt_const x (0:ℝ) using 1
      norm_num
  entry := by
    refine ⟨1, fun y _ _ => ?_⟩
    have h0 := sqrt_nonneg (1 ^ 2 - y ^ 2)
    have h1 : √(1 ^ 2 - y ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith [sq_nonneg y])
    simp only [parallel, abs_neg, abs_zero, zero_le_one, and_true]
    rw [abs_of_nonneg h0, abs_of_nonneg (by positivity)]
    exact ⟨h1, (half_le_self h0).trans h1⟩
  faces x _ := by simp [parallel]
  ahead x _ := by
    have h1 : Tendsto (fun y : ℝ => y * (x / 2 - 3 / 10) - -y * (x / 2 - 3 / 10)) (𝓝[>] 0)
        (𝓝 0) := by
      have : Continuous fun y : ℝ => y * (x / 2 - 3 / 10) - -y * (x / 2 - 3 / 10) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ⟨by simp [parallel], h1⟩
  bounded r _ := by
    refine ⟨2, fun p _ _ hp => ?_⟩
    have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one : |p.1| ≤ 1)
    have hy := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) zero_le_one : |p.2| ≤ 1)
    simp only [parallel]
    refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [abs_mul]
    have h1 : |p.2| ≤ 1 := abs_le.2 hy
    have h2 : |p.1 / 2 - 3 / 10| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc |p.2| * |p.1 / 2 - 3 / 10| ≤ 1 * 1 := by gcongr
      _ ≤ 2 := by norm_num
  integrable r _ := by
    have h1 : parallel.uyx = fun p => p.2 / 2 := funext fun p => (parallel_grad p).2.2.1
    rw [h1]
    have c : Continuous fun p : ℝ × ℝ => p.2 / 2 := by fun_prop
    refine (c.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) 1)).mono_set
      fun p hp => ?_
    simp only [mem_ofPred_eq] at hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one)
      (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) zero_le_one)
  measurable := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold parallel; fun_prop)

theorem parallel_flux (r : ℝ) : planeFlux 1 (3 / 10) parallel r = π * r ^ 2 := by
  have h : ∀ θ, planeDensity 1 (3 / 10) parallel r θ = r ^ 2 * cos θ ^ 2 - r / 2 * cos θ := by
    intro θ
    have hU : parallel.energy 1 (3 / 10) (r * cos θ, r * sin θ) = 1 / 2 := by
      norm_num [PlaneFields.energy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.ezz,
        PlaneFields.exy, parallel]
    rw [planeDensity, hU, (parallel_grad _).1, (parallel_grad _).2.2.1]
    simp only [parallel]
    ring
  simp only [planeFlux, h]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_cos]
  simp
  ring

/-- **T3b applied.** The flux of the example has a limit. -/
theorem Example.parallel_applied :
    ∃ G, Tendsto (planeFlux 1 (3 / 10) parallel) (𝓝[>] 0) (𝓝 G) ∧ G = 0 := by
  have h : Tendsto (planeFlux 1 (3 / 10) parallel) (𝓝[>] 0) (𝓝 (π * 0 ^ 2)) := by
    have : Continuous fun r : ℝ => π * r ^ 2 := by fun_prop
    exact ((this.tendsto 0).mono_left nhdsWithin_le_nhds).congr fun r => (parallel_flux r).symm
  exact ⟨_, h, planeFlux_limit_eq_zero parallel_envelope parallel_crack one_pos zero_le_one one_pos
    (by norm_num) one_pos h⟩

/-- **T3c applied.** The flux of the example does not increase towards the tip. -/
theorem Example.parallel_applied_2 : Tendsto (planeFlux 1 (3 / 10) parallel) (𝓝[>] 0) (𝓝 0) :=
  planeFlux_tendsto_zero parallel_envelope parallel_crack one_pos zero_le_one one_pos (by norm_num)
    one_pos fun a ha b _ hab => by
      rw [parallel_flux, parallel_flux]
      have := ha.1
      gcongr

end GrowingCrack
