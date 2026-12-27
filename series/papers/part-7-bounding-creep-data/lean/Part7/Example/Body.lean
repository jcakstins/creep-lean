module

public import Part7.Example.Metal
public import Part7.WeakForm

/-!
# The same points as a body

The statements with integrals over a body (N2 to N4, P8, P9, Q6 to Q8), applied to a body of two
halves that behave as the two elements of `Mesh` and `Metal`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Module
open scoped InnerProductSpace ENNReal

namespace Part7.Example

/-! ### The same points as a body, with integrals in place of sums (N, P, Q)

The body has two halves of the volume 1/2 each. A field is a number for each half times `shear`. -/

/-- The volume of the two halves. -/
noncomputable def halves : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count

instance : IsFiniteMeasure halves := ⟨by
  rw [halves, smul_apply, smul_eq_mul, Measure.count_apply_finite _ finite_univ]
  exact ENNReal.mul_lt_top (by simp) (by simp)⟩

theorem halves_ae {p : Fin 2 → Prop} (h : ∀ᵐ i ∂halves, p i) (i : Fin 2) : p i := by
  rw [halves, Measure.ae_ennreal_smul_measure_eq (by simp), Measure.ae_count_iff] at h
  exact h i

theorem halves_integral (f : Fin 2 → ℝ) : ∫ i, f i ∂halves = (f 0 + f 1) / 2 := by
  rw [halves, integral_smul_measure, integral_count, Fin.sum_univ_two, smul_eq_mul]
  norm_num
  ring

theorem halves_integrable (f : Fin 2 → ℝ) : Integrable f halves := .of_finite

/-- The field that is `shear` in the half `i` and zero in the other. -/
noncomputable def half (i : Fin 2) : Lp (Tensor 3) 2 halves :=
  (MemLp.of_discrete (f := fun j => if j = i then shear else 0) (p := 2)).toLp

/-- The field with the numbers `x` in the two halves. -/
noncomputable def field (x : Fin 2 → ℝ) : Lp (Tensor 3) 2 halves := x 0 • half 0 + x 1 • half 1

theorem field_apply (x : Fin 2 → ℝ) (i : Fin 2) : field x i = x i • shear := by
  refine halves_ae (p := fun i => field x i = x i • shear) ?_ i
  filter_upwards [Lp.coeFn_add (x 0 • half 0) (x 1 • half 1), Lp.coeFn_smul (x 0) (half 0),
    Lp.coeFn_smul (x 1) (half 1), (MemLp.of_discrete (μ := halves) (p := 2)
      (f := fun j : Fin 2 => if j = 0 then shear else 0)).coeFn_toLp,
    (MemLp.of_discrete (μ := halves) (p := 2)
      (f := fun j : Fin 2 => if j = 1 then shear else 0)).coeFn_toLp] with j h1 h2 h3 h4 h5
  rw [field, h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, half, half, h4, h5]
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp

theorem field_ext {f g : Lp (Tensor 3) 2 halves} (h : ∀ i, f i = g i) : f = g :=
  Lp.ext (Eventually.of_forall h)

theorem field_deriv {x x' : Fin 2 → ℝ → ℝ} (h : ∀ i t, HasDerivAt (x i) (x' i t) t) (t : ℝ) :
    HasDerivAt (fun t => field fun i => x i t) (field fun i => x' i t) t :=
  ((h 0 t).smul_const (half 0)).add ((h 1 t).smul_const (half 1))

theorem field_sub (x y : Fin 2 → ℝ) : field x - field y = field fun i => x i - y i := by
  simp only [field, sub_smul]
  abel

theorem field_add (x y : Fin 2 → ℝ) : field x + field y = field fun i => x i + y i := by
  simp only [field, add_smul]
  abel

/-- A body of two halves that one displacement shears, with the modulus 5/4 and Poisson's ratio 1/4,
as in the mesh `pair`. -/
noncomputable def block : Body (Fin 2) ℝ (Tensor 3) halves where
  S _ := LinearMap.toContinuousLinearMap (Tensor.hooke (5 / 4) (1 / 4))
  strain := LinearMap.toSpanSingleton ℝ _ (field fun _ => 1)
  s := pair.s 0
  C := ‖LinearMap.toContinuousLinearMap (Tensor.hooke (d := 3) (5 / 4) (1 / 4))‖
  s_pos := pair.s_pos 0
  meas := aestronglyMeasurable_const
  bounded := .of_forall fun _ => le_rfl
  symm := .of_forall fun _ => pair.symm 0
  coercive := .of_forall fun _ => pair.coercive 0

theorem block_S (i : Fin 2) (x : ℝ) : block.S i (x • shear) = x • shear := hooke_shear x

theorem block_strain (v : ℝ) (i : Fin 2) : block.strain v i = v • shear := by
  have h1 : block.strain v = field fun _ => v := by
    simp [block, field, smul_add]
  rw [h1, field_apply]

theorem block_balances {x : Fin 2 → ℝ} {q : ℝ} (hx : x 0 + x 1 = 2 * q) :
    block.Balances (field x) (load q) := fun v => by
  simp only [field_apply, block_strain, inner_line norm_shear, halves_integral, load,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  linear_combination v / 2 * hx

theorem block_energy (x : Fin 2 → ℝ) : block.energy (field x) = (x 0 ^ 2 + x 1 ^ 2) / 4 := by
  simp only [Body.energy, field_apply, block_S, inner_line norm_shear, halves_integral]
  ring

theorem block_residual {x e : Fin 2 → ℝ} {v : ℝ} (hx : x 0 + x 1 = 0) (he : ∀ i, x i + e i = v) :
    block.IsResidual (field x) (field e) := by
  refine ⟨?_, v, .of_forall fun i => ?_⟩
  · have h1 := block_balances (x := x) (q := 0) (by rw [hx, mul_zero])
    rwa [load, zero_smul] at h1
  · rw [field_apply, field_apply, block_S, block_strain, ← add_smul, he]

/-- Functions of time that balance the load and fit together make a run of the body. -/
theorem block_run {Q w : ℝ → ℝ} {s c r : Fin 2 → ℝ → ℝ} (hs : ∀ t, s 0 t + s 1 t = 2 * Q t)
    (hw : ∀ i t, s i t + c i t = w t) (hc : ∀ i t, HasDerivAt (c i) (r i t) t) (T : ℝ) :
    block.IsRun (fun t => load (Q t)) (fun _ => 0) T w (fun t => field fun i => s i t)
      (fun t => field fun i => c i t) fun t => field fun i => r i t where
  equil t _ := block_balances (hs t)
  compat t _ := by
    filter_upwards [Lp.coeFn_zero (Tensor 3) 2 halves] with i h
    rw [h, Pi.zero_apply, add_zero, field_apply, field_apply, block_S, block_strain, ← add_smul, hw]
  cont _ _ := (field_deriv hc _).continuousAt.continuousWithinAt
  rate _ _ := (field_deriv hc _).hasDerivWithinAt

theorem field_zero : field (fun _ => 0) = 0 := by simp [field]

theorem block_history (T : ℝ) : block.IsHistory (fun _ => load 1) (fun _ => 0) T
    (strain₂ 1 (1 / 2)) (fun t => field fun i => stress₂ 1 (1 / 2) i t)
    (fun t => field fun i => creep₂ 1 (1 / 2) i t)
    fun t => field fun i => rate₂ 1 (1 / 2) i t where
  toIsRun := block_run (balance₂ 1 (1 / 2)) (fit₂ 1 (1 / 2)) (creep₂_deriv 1 (1 / 2)) T
  start := by simp only [creep₂_start, field_zero]

theorem block_trial (q T : ℝ) : block.IsRun (fun _ => load q) (fun _ => 0) T (fun t => q + t / 2)
    (fun _ => field fun _ => q) (fun t => field fun _ => t / 2) fun _ => field fun _ => 1 / 2 :=
  block_run (Q := fun _ => q) (w := fun t => q + t / 2) (s := fun _ _ => q) (c := fun _ t => t / 2)
    (r := fun _ _ => 1 / 2) (fun _ => by ring) (fun _ _ => rfl)
    (fun _ t => (hasDerivAt_id' t).div_const 2) T

theorem block_still {ρ : Lp (Tensor 3) 2 halves} {e : ℝ → Fin 2 → ℝ} (hρ : ρ = field fun _ => 0)
    (h : ∀ i, e 0 i = 0) : block.IsResidual ρ (field (e 0)) := by
  rw [hρ]
  exact block_residual (add_zero 0) fun i => by rw [h, add_zero]

theorem block_unit : block.Balances (field fun _ => 1) LinearMap.id := by
  have h1 := block_balances (x := fun _ => 1) (q := 1) (by norm_num)
  rwa [show load 1 = LinearMap.id from one_smul ℝ _] at h1

/-- The conditions of `N2` hold. The body has the bound of the mesh. -/
theorem displacement_of_body {T : ℝ} (hT : 0 ≤ T) :
    5 / 4 + T / 2 - fading T / 4 ≤ 1 + 11 * T / 4 := by
  have htrial := block_trial (1 + 1) T
  simp only [← load_add] at htrial
  have h := Body.oneRun_bounds (P := LinearMap.id) (uP := 1) (k := 1) (Φ := fun _ _ => 9 / 4)
    (ρ := field fun _ => 0) (M := fun _ _ => shearBand) hT one_pos block_unit
    (.of_forall fun i => by rw [field_apply, block_S, block_strain]) (block_history T)
    (fun t ht => .of_forall fun i => by
      rw [field_apply, field_apply]
      exact pair_band ht.1.le i)
    htrial
    (block_still (e := fun t _ => t / 2) rfl fun _ => zero_div 2)
    (fun t _ => .of_forall fun i => by
      rw [field_apply, field_apply]
      exact shearBand_gap ⟨by norm_num, by norm_num⟩)
    (fun _ _ => halves_integrable _) continuous_const.integrableOn_Icc
  simp only [halves_integral, block_energy, field_apply, inner_line norm_shear, LinearMap.id_apply,
    strain₂, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

/-- A continuous function of the time in each half can be integrated over the body and the time. -/
theorem halves_time {f : ℝ → Fin 2 → ℝ} (hf : ∀ i, Continuous fun t => f t i) (T : ℝ) :
    Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 T)).prod halves) := by
  have h1 : Continuous (Function.uncurry f) := continuous_prod_of_discrete_right.2 hf
  have h2 := (h1.continuousOn (s := Icc 0 T ×ˢ (univ : Set (Fin 2)))).integrableOn_compact
    (μ := volume.prod halves) (isCompact_Icc.prod isCompact_univ)
  have h3 := h2.mono_set (Set.prod_mono Ioc_subset_Icc_self (subset_refl univ))
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h3

/-- The weight 1 on the first half and 0 on the other. -/
theorem firstHalf (i : Fin 2) : 0 ≤ (![1, 0] : Fin 2 → ℝ) i ∧ (![1, 0] : Fin 2 → ℝ) i ≤ 1 := by
  revert i
  exact Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩

/-- The gap with the harm in the first half alone. -/
theorem firstHalf_harm {s : ℝ} (hs : s ∈ Icc (1 / 2) (5 / 2)) (i : Fin 2) :
    HarmGapLE shearBand (fun _ y => 1 * ((![1, 0] : Fin 2 → ℝ) i * (1 * ‖y‖ / 1))) (s • shear)
      ((1 / 2 : ℝ) • shear) (11 / 4) := fun p hp => by
  refine le_trans ?_ (shearBand_harm hs p hp)
  have h1 := mul_le_mul_of_nonneg_right (firstHalf i).2 (by positivity : 0 ≤ 1 * ‖p.2‖ / 1)
  linarith

theorem block_band {t : ℝ} (ht : 0 ≤ t) : ∀ᵐ i ∂halves,
    (field (fun i => stress₂ 1 (1 / 2) i t) i, field (fun i => rate₂ 1 (1 / 2) i t) i) ∈
      shearBand := .of_forall fun i => by
  rw [field_apply, field_apply]
  exact pair_band ht i

/-- The conditions of `N4` hold, and with them those of `N3`. The weight 1 on the first half and 0
on the other asks for the damage of the first half alone. The ductility falls with time from 2 to
its lower limit 1. -/
theorem damage_of_body {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in 0..T, rate₂ 1 (1 / 2) 0 t / (1 + fading t)) / 2 ≤ 11 * T / 4 := by
  have hc : ∀ i, Continuous fun t => (![1, 0] : Fin 2 → ℝ) i *
      (1 * ‖field (fun i => rate₂ 1 (1 / 2) i t) i‖ / (1 + fading t)) := fun i => by
    simp only [field_apply]
    refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
    have : 0 < fading t := Real.exp_pos _
    linarith
  have h := Body.weakDamage_le (k := 1) (s := 1) (w := ![1, 0]) (δ := fun _ t => 1 + fading t)
    (δmin := fun _ => 1) (Φ := fun _ _ => 11 / 4) (ρ := field fun _ => 0)
    (M := fun _ _ => shearBand) hT one_pos zero_le_one (fun i => (firstHalf i).1) (fun _ => one_pos)
    (fun _ t ht => by linarith [(fading_mem ht.1.le).1]) (block_history T)
    (fun t ht => block_band ht.1.le) (block_trial 1 T)
    (block_still (e := fun t _ => t / 2) rfl fun _ => zero_div 2)
    (fun t _ => .of_forall fun i => by
      rw [field_apply, field_apply]
      exact firstHalf_harm ⟨by norm_num, by norm_num⟩ i)
    (fun _ _ => halves_integrable _) continuous_const.integrableOn_Icc
    (fun _ _ => halves_integrable _)
    (halves_time hc T)
  have h1 : ∀ t ∈ uIcc 0 T, 1 * ‖field (fun i => rate₂ 1 (1 / 2) i t) 0‖ / (1 + fading t) =
      rate₂ 1 (1 / 2) 0 t / (1 + fading t) := fun t ht => by
    rw [uIcc_of_le hT] at ht
    have h2 := rate₂_mem ht.1 0
    rw [field_apply, norm_line norm_shear, abs_of_nonneg (by linarith), one_mul]
  simp only [halves_integral, block_energy, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul] at h
  simp only [one_mul] at h1
  rw [intervalIntegral.integral_congr h1] at h
  linarith

/-- The conditions of `N7` hold. The mean creep strain of the two halves is the displacement at the
end less the elastic one, which is 1. -/
theorem displacement_as_harm_of_body {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in 0..T, (rate₂ 1 (1 / 2) 0 t + rate₂ 1 (1 / 2) 1 t) / 2 =
      strain₂ 1 (1 / 2) T - 1 := by
  have hc : Continuous fun t => (rate₂ 1 (1 / 2) 0 t + rate₂ 1 (1 / 2) 1 t) / 2 := by fun_prop
  have h := (block_history T).displacement_eq (P := LinearMap.id) (uP := 1) hT block_unit
    (.of_forall fun i => by rw [field_apply, block_S, block_strain])
    (by
      simp only [field_apply, inner_line norm_shear, halves_integral, one_mul]
      exact hc.integrableOn_Icc)
  have h0 : ∫ i, ⟪field (fun _ => 1) i, (0 : Lp (Tensor 3) 2 halves) i⟫_ℝ ∂halves = 0 := by
    rw [← field_zero]
    simp only [field_apply, inner_line norm_shear, halves_integral]
    norm_num
  rw [h0] at h
  simp only [field_apply, inner_line norm_shear, halves_integral, one_mul, load,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, add_zero] at h
  exact h

/-- The metal of `metalM`, as a body. -/
theorem block_metal {T : ℝ} (hT : T ≤ 1) :
    block.IsMetalRun Tensor.dev (fun _ => 1) (fun i _ => yieldM i) (fun t => load (1 + 3 * t / 2))
      (fun _ => 0) T (fun t => 1 + 5 * t / 2 + t ^ 2 / 4) (fun t => field fun i => stressM i t)
      (fun t => field fun i => creepM i t) (fun t => field fun _ => (1 + t) / 2)
      (fun t => field fun i => plasticM i t) fun _ => field flowM where
  toIsRun := by
    simp only [field_add]
    exact block_run (fun t => by
      simp [stressM]
      ring) fitM creepM_deriv T
  contp := fun _ _ => (field_deriv plasticM_deriv _).continuousAt.continuousWithinAt
  ratep := fun _ _ => (field_deriv plasticM_deriv _).hasDerivWithinAt
  flows t ht := .of_forall fun i => by
    have h1 := flowsM ⟨ht.1.le, ht.2.le.trans hT⟩ i
    simp only [field_apply]
    exact flowsAt_line norm_shear dev_shear shearW h1.1 h1.2.1 h1.2.2

/-- The trial of `trialM`, as a body. -/
theorem block_metal_trial (k T : ℝ) :
    block.IsTrialRun Tensor.dev (fun _ => 1) (fun _ _ => 3 / 4)
      (fun t => load (1 + 3 * t / 2) + k • LinearMap.id) (fun _ => 0) T
      (fun t => 5 / 4 + 2 * k + 7 * t / 2) (fun t => field fun _ => 1 + 3 * t / 2 + k)
      (fun t => field fun _ => 1 / 4 + k + 2 * t) (fun _ => field fun _ => 1 / 2)
      (fun t => field fun _ => 1 / 4 + k + 3 * t / 2) fun _ => field fun _ => 3 / 2 := by
  have h1 := trialM pair_along dev_shear shearW k T
  have h2 : ∀ (_ : Fin 2) t, HasDerivAt (fun t : ℝ => 1 / 4 + k + 3 * t / 2) (3 / 2) t :=
    fun _ t => ((((hasDerivAt_id' t).const_mul 3).div_const 2).const_add
      (1 / 4 + k)).congr_deriv (by ring)
  have h3 : ∀ (_ : Fin 2) t, HasDerivAt (fun t : ℝ => 1 / 4 + k + 2 * t) (1 / 2 + 3 / 2) t :=
    fun _ t => (((hasDerivAt_id' t).const_mul 2).const_add (1 / 4 + k)).congr_deriv (by norm_num)
  simp only [load_add]
  refine ⟨?_, fun _ _ => (field_deriv h2 _).continuousAt.continuousWithinAt,
    fun _ _ => (field_deriv h2 _).hasDerivWithinAt, fun t ht => .of_forall fun i => ?_⟩
  · simp only [field_add]
    exact block_run (fun _ => by ring) (fun _ _ => by ring) h3 T
  · simp only [field_apply]
    exact h1.flows i t ht

theorem block_modulus : IsModulus halves (fun _ => (1 : ℝ)) 1 :=
  ⟨aestronglyMeasurable_const, .of_forall fun _ => zero_le_one, .of_forall fun _ => le_rfl⟩

theorem block_yield : ∀ᵐ i ∂halves, yieldM i ∈ Icc (3 / 4) (yieldMax i) := .of_forall yieldM_mem

theorem block_metal_band {t : ℝ} (ht : t ∈ Icc 0 1) : ∀ᵐ i ∂halves,
    (field (fun i => stressM i t) i, field (fun _ => (1 + t) / 2) i) ∈ shearBand :=
  .of_forall fun i => by
    obtain ⟨h1, h2, h3⟩ := bandM ht i
    have h4 : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
    rw [field_apply, field_apply]
    refine mem_shearBand ?_ ?_ (mul_nonneg h1 h4) <;> rwa [abs_of_nonneg h1, abs_of_nonneg h4]

theorem block_metal_start (q : ℝ) : block.IsResidual (field fun _ => 0)
    (field (fun _ => q) - field fun i => creepM i 0) := by
  rw [field_sub]
  refine block_residual (v := q) (add_zero 0) ?_
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [creepM, plasticM]

/-- What the plastic flow of the trial costs, over the body. -/
theorem block_cost {x p : ℝ} (h : x - p = 3 / 4) :
    ∫ i, flowCost 1 (yieldMax i) (field (fun _ => x) i) (field (fun _ => p) i)
      (field (fun _ => 3 / 2) i) ∂halves = 33 / 16 := by
  simp only [field_apply, costM norm_shear h, halves_integral]
  norm_num

theorem block_hardening (q : ℝ) :
    ∫ i, 1 * ‖(field (fun _ => q) - field fun i => plasticM i 0) i‖ ^ 2 ∂halves = q ^ 2 := by
  simp only [field_sub, field_apply, norm_line norm_shear, halves_integral, sq_abs]
  simp [plasticM]

/-- The conditions of `P8` hold. The body has the bound of the bars in `displacement_of_yielding`.
-/
theorem displacement_of_yielding_body {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    1 + 5 * T / 2 + T ^ 2 / 4 ≤ 13 / 4 + 7 * T / 2 - 1 + 69 * T / 16 + (25 / 32 - 5 / 4) := by
  have hcost : ∀ t, ∫ i, (9 / 4 : ℝ) ∂halves + ∫ i, flowCost 1 (yieldMax i)
      (field (fun _ => 1 + 3 * t / 2 + 1) i) (field (fun _ => 1 / 4 + 1 + 3 * t / 2) i)
        (field (fun _ => 3 / 2) i) ∂halves = 69 / 16 := fun t => by
    rw [block_cost (by ring), halves_integral]
    norm_num
  have h := Body.oneRun_bounds_of_yielding (P := LinearMap.id) (uP := 1) (Φ := fun _ _ => 9 / 4)
    (Rmin := fun _ _ => 3 / 4) (Rmax := fun i _ => yieldMax i) (M := fun _ _ => shearBand) hT
    one_pos block_unit (.of_forall fun i => by rw [field_apply, block_S, block_strain])
    block_modulus (fun _ _ => block_yield) (block_metal hT1)
    (fun t ht => block_metal_band ⟨ht.1.le, ht.2.le.trans hT1⟩) (block_metal_trial 1 T)
    (block_metal_start _) (fun t ht => .of_forall fun i => ?_) (fun _ _ => halves_integrable _)
    (fun _ _ => halves_integrable _) ?_
  · simp only [hcost, block_hardening, block_energy] at h
    simp only [field_sub, field_apply, inner_line norm_shear, halves_integral, LinearMap.id_apply,
      intervalIntegral.integral_const, smul_eq_mul] at h
    simp only [creepM, plasticM, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linarith
  · rw [field_apply, field_apply]
    exact shearBand_gap ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [hcost]
    exact continuous_const.integrableOn_Icc

/-- The conditions of `P9` hold. The weight 1 on the first half and 0 on the other asks for the
damage of the first half alone, whose metal flows. -/
theorem damage_of_yielding_body {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    (T / 2 + T ^ 2 / 4) / 4 ≤ 77 * T / 16 + 1 / 32 := by
  have hc : ∀ i, Continuous fun t : ℝ => (![1, 0] : Fin 2 → ℝ) i *
      (1 * ‖field (fun _ => (1 + t) / 2) i‖ / 2) := fun i => by
    simp only [field_apply]
    fun_prop
  have hcost : ∀ t, ∫ i, (11 / 4 : ℝ) ∂halves + ∫ i, flowCost 1 (yieldMax i)
      (field (fun _ => 1 + 3 * t / 2 + 0) i) (field (fun _ => 1 / 4 + 0 + 3 * t / 2) i)
        (field (fun _ => 3 / 2) i) ∂halves = 77 / 16 := fun t => by
    rw [block_cost (by ring), halves_integral]
    norm_num
  have htrial := block_metal_trial 0 T
  simp only [zero_smul, add_zero (load _)] at htrial
  have h := Body.weakDamage_le_of_yielding (k := 1) (s := 1) (w := ![1, 0]) (δ := fun _ _ => 2)
    (δmin := fun _ => 1) (Φ := fun _ _ => 11 / 4) (Rmin := fun _ _ => 3 / 4)
    (Rmax := fun i _ => yieldMax i) (M := fun _ _ => shearBand) hT one_pos zero_le_one
    (fun i => (firstHalf i).1) (fun _ => one_pos) (fun _ _ _ => one_le_two) block_modulus
    (fun _ _ => block_yield) (block_metal hT1)
    (fun t ht => block_metal_band ⟨ht.1.le, ht.2.le.trans hT1⟩) htrial (block_metal_start _)
    (fun t ht => .of_forall fun i => ?_) (fun _ _ => halves_integrable _)
    (fun _ _ => halves_integrable _) ?_ (fun _ _ => halves_integrable _) (halves_time hc T)
  · have h1 : ∀ t ∈ uIcc 0 T, 1 * ‖((1 + t) / 2) • shear‖ / 2 = 1 / 2 * ((1 + t) / 2) :=
      fun t ht => by
        rw [uIcc_of_le hT] at ht
        rw [norm_line norm_shear, abs_of_nonneg (by linarith [ht.1])]
        ring
    simp only [hcost, block_hardening, block_energy] at h
    simp only [field_apply, halves_integral, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      add_zero, one_mul (∫ _ in _.._, _), intervalIntegral.integral_const, smul_eq_mul] at h
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul,
      creepM_integral] at h
    linarith
  · rw [field_apply, field_apply]
    exact firstHalf_harm ⟨by linarith [ht.1], by linarith [ht.2]⟩ i
  · simp only [hcost]
    exact continuous_const.integrableOn_Icc

/-! ### The body under a steady load and with a locked-in stress -/

/-- The history of `metal₂`, as a body. -/
theorem block_metal₂ {H R P A T : ℝ}
    (hR : ∀ i, ∀ t ∈ Ioo 0 T, |stress₂ P A i t - H * past P A i| ≤ R) :
    block.IsMetalRun Tensor.dev (fun _ => H) (fun _ _ => R) (fun _ => load P) (fun _ => 0) T
      (strain₂ P A) (fun t => field fun i => stress₂ P A i t)
      (fun t => field fun i => creep₂ P A i t) (fun t => field fun i => rate₂ P A i t)
      (fun _ => field (past P A)) fun _ => field fun _ => 0 where
  toIsRun := by
    simp only [field_add, add_zero]
    exact block_run (balance₂ P A) (fit₂ P A) (creep₂_deriv P A) T
  contp := continuousOn_const
  ratep t _ := by
    rw [field_zero]
    exact hasDerivWithinAt_const t _ _
  flows t ht := .of_forall fun i => by
    simp only [field_apply]
    exact flowsAt_line norm_shear dev_shear shearW (hR i t ht) (by rw [zero_mul]) (Or.inl rfl)

theorem shearBand_rest_half (i : Fin 2) : HarmGapLE shearBand
    (fun _ y => 1 * ((![1, 0] : Fin 2 → ℝ) i * (1 * ‖y‖ / 1))) ((1 : ℝ) • shear) 0 1 :=
  fun p hp => by
    refine le_trans ?_ (shearBand_rest p hp)
    have h1 := mul_le_mul_of_nonneg_right (firstHalf i).2 (by positivity : 0 ≤ 1 * ‖p.2‖ / 1)
    linarith

theorem halves_continuous {f : ℝ → Fin 2 → ℝ} (hf : ∀ i, Continuous fun t => f t i) (T : ℝ) :
    IntegrableOn (fun t => ∫ i, f t i ∂halves) (Icc 0 T) := by
  simp only [halves_integral]
  exact (((hf 0).add (hf 1)).div_const 2).integrableOn_Icc

/-- The conditions of `Q6` hold: the damage of the first half, whose creep is the faster. The start
is that of the bars in `harm_of_steady_load`. -/
theorem damage_of_steady_body {T : ℝ} (hT : 0 < T) :
    (T / 2 + 3 / 2 * (1 - fading T)) / 2 ≤ T + 1 / 4 := by
  have hc : ∀ i, Continuous fun t : ℝ => (![1, 0] : Fin 2 → ℝ) i *
      (1 * ‖field (fun i => rate₂ 1 1 i t) i‖ / 1) := fun i => by
    simp only [field_apply]
    fun_prop
  have h := Body.weakDamage_le_of_balanced (k := 1) (s := 1) (w := ![1, 0]) (δmin := fun _ => 1)
    (Γ := fun _ => 1) (N := fun _ => shearBand) (σ₀ := field fun _ => 1) hT one_pos block_modulus
    (block_metal₂ (H := 1) (R := 2) (P := 1) (A := 1) fun i t ht => (steady_mem ht.1.le i).1)
    (block_balances (by norm_num)) (fun _ _ => .of_forall fun i => ?_)
    (fun t ht => .of_forall fun i => ?_) (.of_forall fun i => ?_) (halves_integrable _)
    (fun _ _ => halves_integrable _) (halves_time hc T)
  · have h1 : ∀ t ∈ uIcc 0 T, 1 * |rate₂ 1 1 0 t| / 1 = rate₂ 1 1 0 t := fun t ht => by
      rw [uIcc_of_le hT.le] at ht
      have h2 := steady_mem ht.1 0
      rw [abs_of_nonneg (by linarith)]
      ring
    simp only [field_sub, block_energy] at h
    simp only [field_apply, halves_integral, norm_line norm_shear, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, one_mul (∫ _ in _.._, _)] at h
    rw [intervalIntegral.integral_congr h1,
      integral_closed (creep₂_deriv 1 1 0) (rate₂_cont _ _ _)] at h
    norm_num [creep₂, stress₂, past, fading_zero] at h
    linarith
  · rw [field_apply, dev_shear, norm_line norm_shear]
    norm_num
  · obtain ⟨-, h2, h3⟩ := steady_mem ht.1.le i
    rw [field_apply, field_apply]
    have h4 : 0 ≤ rate₂ 1 1 i t := by linarith
    have h5 : 0 ≤ stress₂ 1 1 i t := by linarith
    refine mem_shearBand ?_ ?_ (mul_nonneg h5 h4) <;> rwa [abs_of_nonneg h4, abs_of_nonneg h5]
  · rw [field_apply]
    exact shearBand_rest_half i

theorem locked_rate (t : ℝ) : stress₂ 0 1 0 t = fading t ∧ stress₂ 0 1 1 t = -fading t ∧
    rate₂ 0 1 0 t = fading t ∧ rate₂ 0 1 1 t = -(fading t / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [stress₂, rate₂, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> ring

theorem locked_block (T : ℝ) : block.IsMetalRun Tensor.dev (fun _ => 1 / 2) (fun _ _ => 3 / 2)
    (fun _ => 0) (fun _ => 0) T (strain₂ 0 1) (fun t => field fun i => stress₂ 0 1 i t)
    (fun t => field fun i => creep₂ 0 1 i t) (fun t => field fun i => rate₂ 0 1 i t)
    (fun _ => field (past 0 1)) fun _ => field fun _ => 0 := by
  have h1 := block_metal₂ (H := 1 / 2) (R := 3 / 2) (P := 0) (A := 1) (T := T)
    fun i t ht => (locked_mem ht.1.le i).1
  rwa [show load 0 = 0 from zero_smul ℝ _] at h1

theorem halves_modulus : IsModulus halves (fun _ => (1 / 2 : ℝ)) (1 / 2) :=
  ⟨aestronglyMeasurable_const, .of_forall fun _ => by norm_num, .of_forall fun _ => le_rfl⟩

/-- The energy that the locked-in stress and the hardening store at the start. -/
theorem locked_energy : block.energy (field fun i => stress₂ 0 1 i 0) +
    (∫ i, 1 / 2 * ‖field (past 0 1) i‖ ^ 2 ∂halves) / 2 = 3 / 4 := by
  simp only [block_energy, field_apply, halves_integral, norm_line norm_shear, sq_abs]
  norm_num [stress₂, past, fading_zero]

theorem locked_work (T : ℝ) : IntegrableOn (fun t => ∫ i, ⟪field (fun i => stress₂ 0 1 i t) i,
    field (fun i => rate₂ 0 1 i t) i⟫_ℝ ∂halves) (Icc 0 T) :=
  halves_continuous (fun i => by
    simp only [field_apply, inner_line norm_shear]
    fun_prop) T

/-- The conditions of `Q7` hold. The locked-in stress does the creep work `(1 - fading T ^ 2) / 2`
of the energy 3/4 that is stored at the start. -/
theorem creepWork_of_locked_body {T : ℝ} (hT : 0 < T) : (1 - fading T ^ 2) / 2 ≤ 3 / 4 := by
  have h := Body.creepWork_le_of_lockedIn hT halves_modulus (locked_block T) (locked_work T)
  have h1 : ∀ t, (stress₂ 0 1 0 t * rate₂ 0 1 0 t + stress₂ 0 1 1 t * rate₂ 0 1 1 t) / 2 =
      2 / 3 * fading t ^ 2 := fun t => by
    obtain ⟨h2, h3, h4, h5⟩ := locked_rate t
    rw [h2, h3, h4, h5]
    ring
  rw [locked_energy] at h
  simp only [field_apply, inner_line norm_shear, halves_integral, h1] at h
  rw [integral_closed (F := fun t => -(1 / 2 * fading t ^ 2))
    (fun t => (((fading_deriv t).pow 2).const_mul (1 / 2)).neg.congr_deriv (by
      simp
      ring)) (by fun_prop), fading_zero] at h
  linarith

theorem halves_first (f : Fin 2 → ℝ) : ∫ i in {0}, f i ∂halves = f 0 / 2 := by
  rw [← integral_indicator (measurableSet_singleton 0), halves_integral]
  simp

/-- The conditions of `Q8` hold, with the sizes of von Mises. The region is the first half. Its
creep strain is at most `3 / (2 S) + 2 S T / 3` for every stress `S`. -/
theorem creepStrain_of_locked_body {T S : ℝ} (hT : 0 < T) (hS : 0 < S) :
    √(2 / 3) * (3 / 2 * (1 - fading T)) ≤ 3 / (2 * S) + T * (2 / 3 * S) := by
  have hs : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √(2 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hvol : halves.real {0} = 1 / 2 := by
    have h1 := halves_first fun _ => 1
    rwa [setIntegral_const, smul_eq_mul, mul_one] at h1
  have hc : ∀ i, Continuous fun t => √(2 / 3) * ‖field (fun i => rate₂ 0 1 i t) i‖ := fun i => by
    simp only [field_apply]
    fun_prop
  have h := Body.creepStrain_le_of_lockedIn (f := fun x => 2 / 3 * x) (s := √(2 / 3)) (S := S)
    (Z := {0}) hT hs0 hS (fun x _ y _ hxy => by linarith) (by positivity) halves_modulus
    (by rw [hvol]; norm_num) (measure_ne_top _ _) (locked_block T)
    (fun t ht => .of_forall fun i => ?_) (fun _ _ => (halves_integrable _).integrableOn) ?_
    (locked_work T)
  · have h1 : ∀ t ∈ uIcc 0 T, √(2 / 3) * ‖field (fun i => rate₂ 0 1 i t) 0‖ =
        √(2 / 3) * (3 / 2) * (2 / 3 * fading t) := fun t ht => by
      rw [uIcc_of_le hT.le] at ht
      rw [field_apply, norm_line norm_shear, (locked_rate t).2.2.1,
        abs_of_nonneg (fading_mem ht.1).1]
      ring
    rw [locked_energy, hvol, halves_first, intervalIntegral.integral_congr h1,
      intervalIntegral.integral_const_mul, fading_integral] at h
    rw [show 3 / (2 * S) = 3 / 4 / (S * (1 / 2)) by field_simp; norm_num]
    linarith
  · obtain ⟨-, -, h3, h4⟩ := locked_mem ht.1.le i
    rw [field_apply, field_apply, dev_shear, inner_line norm_shear, norm_line norm_shear,
      norm_line norm_shear, ← abs_mul, abs_of_nonneg h4]
    refine ⟨rfl, ?_⟩
    have h5 : 2 / 3 * (|stress₂ 0 1 i t| / √(2 / 3)) = √(2 / 3) * |stress₂ 0 1 i t| := by
      rw [← mul_div_assoc, div_eq_iff hs0.ne']
      linear_combination -|stress₂ 0 1 i t| * hs
    rw [h5]
    exact mul_le_mul_of_nonneg_left h3 hs0.le
  · have h1 := halves_time hc T
    refine h1.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

end Part7.Example
