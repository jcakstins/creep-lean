module

public import Part7.Example.TwoBars
public import Part7.Damage
public import Part7.Existence

/-!
# A mesh of two elements, and the gap of a trial in closed form

The statements on one run (J, K, M) and on the history of a mesh (R), applied to two elements of
which one creeps three times more slowly than the other.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Module
open scoped InnerProductSpace ENNReal

namespace Part7.Example

/-! ## Two points in parallel, as bars, as a mesh and as a body

The two points have half of the volume each and share one displacement. Every field here is a number
times one stress `n` of the size 1. With `n = 1` the points are bars, and with `n = shear` they are
points of metal in shear. -/

/-- The load `q` on the one displacement. -/
noncomputable def load (q : ℝ) : ℝ →ₗ[ℝ] ℝ := q • LinearMap.id

theorem load_add (p q : ℝ) : load p + q • LinearMap.id = load (p + q) := by
  rw [load, load, add_smul]

section line
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : V} {B : Solid (Fin 2) ℝ V}

/-- Two points in parallel whose stresses lie along `n`, with the elastic modulus 1. -/
structure Along (B : Solid (Fin 2) ℝ V) (n : V) : Prop where
  unit : ‖n‖ = 1
  share : ∀ i, B.φ i = 1 / 2
  elastic : ∀ i (x : ℝ), B.S i (x • n) = x • n
  strain : ∀ i (v : ℝ), B.Y i v = v • n

theorem inner_line (hn : ‖n‖ = 1) (x y : ℝ) : ⟪x • n, y • n⟫_ℝ = x * y := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

theorem norm_line (hn : ‖n‖ = 1) (x : ℝ) : ‖x • n‖ = |x| := by
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs]

theorem Along.balances (h : Along B n) {x : Fin 2 → ℝ} {q : ℝ} (hx : x 0 + x 1 = 2 * q) :
    B.Balances (fun i => x i • n) (load q) := fun v => by
  simp only [Fin.sum_univ_two, h.share, h.strain, inner_line h.unit, load, LinearMap.smul_apply,
    LinearMap.id_apply, smul_eq_mul]
  linear_combination v / 2 * hx

theorem Along.energy (h : Along B n) (x : Fin 2 → ℝ) :
    B.energy (fun i => x i • n) = (x 0 ^ 2 + x 1 ^ 2) / 4 := by
  simp only [Solid.energy, Fin.sum_univ_two, h.share, h.elastic, inner_line h.unit]
  ring

theorem Along.residual (h : Along B n) {x e : Fin 2 → ℝ} {v : ℝ} (hx : x 0 + x 1 = 0)
    (he : ∀ i, x i + e i = v) : B.IsResidual (fun i => x i • n) fun i => e i • n := by
  refine ⟨?_, v, fun i => by rw [h.elastic, h.strain, ← add_smul, he]⟩
  have h1 := h.balances (x := x) (q := 0) (by rw [hx, mul_zero])
  rwa [load, zero_smul] at h1

/-- Functions of time that balance the load and fit together make a run. -/
theorem Along.run (h : Along B n) {Q w : ℝ → ℝ} {s c r : Fin 2 → ℝ → ℝ}
    (hs : ∀ t, s 0 t + s 1 t = 2 * Q t) (hw : ∀ i t, s i t + c i t = w t)
    (hc : ∀ i t, HasDerivAt (c i) (r i t) t) (T : ℝ) :
    B.IsRun (fun t => load (Q t)) (fun _ _ => 0) T w (fun i t => s i t • n) (fun i t => c i t • n)
      fun i t => r i t • n where
  equil t _ := h.balances (hs t)
  compat i t _ := by rw [h.elastic, h.strain, add_zero, ← add_smul, hw]
  cont i := fun t _ => ((hc i t).smul_const n).continuousAt.continuousWithinAt
  rate i t _ := ((hc i t).smul_const n).hasDerivWithinAt

/-- The unit load on the displacement gives the stress `n` and the displacement 1. -/
theorem Along.unit_load (h : Along B n) : B.Balances (fun _ => (1 : ℝ) • n) LinearMap.id := by
  have h1 := h.balances (x := fun _ => 1) (q := 1) (by norm_num)
  rwa [show load 1 = LinearMap.id from one_smul ℝ _] at h1

theorem Along.unit_fit (h : Along B n) (i : Fin 2) : B.S i ((1 : ℝ) • n) = B.Y i 1 := by
  rw [h.elastic, h.strain]

end line

/-- Two bars side by side with the elastic modulus 1. -/
noncomputable def bars : Solid (Fin 2) ℝ ℝ where
  φ _ := 1 / 2
  S _ := LinearMap.id
  Y _ := LinearMap.id
  s _ := 1
  φ_pos _ := by norm_num
  s_pos _ := one_pos
  symm _ _ _ := rfl
  coercive _ x := by
    rw [one_mul, LinearMap.id_apply, real_inner_self_eq_norm_sq]

theorem bars_along : Along bars 1 :=
  ⟨by simp, fun _ => rfl, fun _ _ => rfl, fun _ v => by simp [bars]⟩

/-- A stress in shear of the size 1. -/
noncomputable def shear : Tensor 3 := EuclideanSpace.single (0, 1) 1

theorem norm_shear : ‖shear‖ = 1 := by simp [shear]

theorem trace_shear : Tensor.trace shear = 0 := by simp [Tensor.trace, shear, Fin.sum_univ_three]

theorem dev_shear (x : ℝ) : Tensor.dev (x • shear) = x • shear :=
  Tensor.dev_of_trace (by rw [map_smul, trace_shear, smul_zero])

theorem hooke_shear (x : ℝ) : Tensor.hooke (5 / 4) (1 / 4) (x • shear) = x • shear := by
  rw [Tensor.hooke_apply, map_smul, trace_shear, smul_zero, zero_smul, smul_zero, sub_zero]
  norm_num

/-- The strain of an element that is sheared by its one displacement. -/
noncomputable def shearStrain : ℝ →ₗ[ℝ] Tensor 3 := LinearMap.toSpanSingleton ℝ (Tensor 3) shear

theorem shearStrain_held (v : ℝ) (h : ∀ _ : Fin 2, shearStrain v = 0) : v = 0 := by
  have h1 := h 0
  rw [shearStrain, LinearMap.toSpanSingleton_apply] at h1
  exact (smul_eq_zero.1 h1).resolve_right fun h2 => by simpa [h2] using norm_shear

/-- A mesh of two elements that are sheared by one displacement, with the modulus 5/4 and Poisson's
ratio 1/4. -/
noncomputable def pair : Solid (Fin 2) ℝ (Tensor 3) :=
  mesh (fun _ => 1 / 2) (fun _ => 5 / 4) (fun _ => 1 / 4) (fun _ => shearStrain)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) fun _ => by norm_num

theorem pair_along : Along pair shear :=
  ⟨norm_shear, fun _ => rfl, fun _ => hooke_shear, fun _ v => by
    simp [pair, mesh, shearStrain]⟩

/-! ### The bands -/

/-- The band of two bars: the creep rate lies between a third of the stress and the stress. -/
def barBand : Set (ℝ × ℝ) := {p | p.1 / 3 ≤ p.2 ∧ p.2 ≤ p.1}

/-- The same band for tensors. -/
noncomputable def shearBand : Set (Tensor 3 × Tensor 3) :=
  Tensor.misesBand (fun x => x / 3) fun x => x

theorem mem_shearBand {x y : ℝ} (h : |x| / 3 ≤ |y|) (h' : |y| ≤ |x|) (h0 : 0 ≤ x * y) :
    (x • shear, y • shear) ∈ shearBand := by
  refine ⟨by rw [map_smul, trace_shear, smul_zero], ?_, ?_⟩
  · rw [dev_shear, norm_line norm_shear, norm_line norm_shear]
    exact ⟨h, h'⟩
  · rw [dev_shear, norm_line norm_shear, norm_line norm_shear, smul_smul, smul_smul]
    congr 1
    rcases mul_nonneg_iff.1 h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg h2, mul_comm]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2]
      ring

/-- The gap of the band at the stress `s` and the creep rate 1/2. -/
theorem gap_half {s x y : ℝ} (hs : s ∈ Icc (3 / 2) (7 / 2)) (h : x / 3 ≤ y) (h' : y ≤ x) :
    (s - x) * (y - 1 / 2) ≤ 9 / 4 := by
  rcases le_total x s with h1 | h1
  · have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right h' (1 / 2)) (sub_nonneg.2 h1)
    nlinarith [sq_nonneg (s + 1 / 2 - 2 * x), hs.1, hs.2]
  · have h2 : (s - x) * (y - 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (by linarith [hs.1])
    linarith

/-- The gap of the band at the stress 1 and no creep, with the creep rate as harm. -/
theorem gap_rest {x y : ℝ} (h : x / 3 ≤ y) (h' : y ≤ x) : (1 - x) * y + y ≤ 1 := by
  have h1 : 0 ≤ y := by linarith
  rcases le_total x 2 with h2 | h2
  · nlinarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.2 h2), sq_nonneg (x - 1)]
  · nlinarith [mul_nonneg h1 (sub_nonneg.2 h2)]

theorem barBand_gap {s : ℝ} (hs : s ∈ Icc (3 / 2) (7 / 2)) : GapLE barBand s (1 / 2) (9 / 4) :=
  fun p hp => by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
    exact gap_half hs hp.1 hp.2

theorem barBand_harm {s : ℝ} (hs : s ∈ Icc (1 / 2) (5 / 2)) :
    HarmGapLE barBand (fun _ y => 1 * |y|) s (1 / 2) (11 / 4) := fun p hp => by
  have h1 := gap_half (s := s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hp.1 hp.2
  have h2 : 0 ≤ p.2 := by linarith [hp.1, hp.2]
  beta_reduce
  rw [RCLike.inner_apply, conj_trivial, abs_of_nonneg h2]
  linarith

theorem barBand_rest : HarmGapLE barBand (fun _ y => 1 * |y|) 1 0 1 := fun p hp => by
  have h2 : 0 ≤ p.2 := by linarith [hp.1, hp.2]
  beta_reduce
  rw [RCLike.inner_apply, conj_trivial, abs_of_nonneg h2]
  linarith [gap_rest hp.1 hp.2]

/-- The conditions of `K3` hold in shear. -/
theorem shearBand_gap {s : ℝ} (hs : s ∈ Icc (3 / 2) (7 / 2)) :
    GapLE shearBand (s • shear) ((1 / 2 : ℝ) • shear) (9 / 4) := by
  refine Tensor.gapLE_mises (by rw [map_smul, trace_shear, smul_zero]) fun p hp y hy h => ?_
  rw [dev_shear, smul_smul, smul_smul, ← add_smul, norm_line norm_shear, inner_line norm_shear,
    abs_of_nonneg (by have := hs.1; positivity)]
  linarith [gap_half hs h.1 h.2]

/-- The conditions of `K6` hold in shear, with the creep rate as harm. -/
theorem shearBand_harm {s : ℝ} (hs : s ∈ Icc (1 / 2) (5 / 2)) :
    HarmGapLE shearBand (fun _ y => 1 * (1 * (1 * ‖y‖ / 1))) (s • shear) ((1 / 2 : ℝ) • shear)
      (11 / 4) := by
  refine Tensor.harmGapLE_mises (g := fun _ y => 1 * (1 * (1 * y / 1)))
    (by rw [map_smul, trace_shear, smul_zero]) fun p hp y hy h => ?_
  rw [dev_shear, smul_smul, smul_smul, ← add_smul, norm_line norm_shear, inner_line norm_shear,
    abs_of_nonneg (by have := hs.1; positivity)]
  linarith [gap_half (s := s + 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩ h.1 h.2]

theorem shearBand_rest :
    HarmGapLE shearBand (fun _ y => 1 * (1 * (1 * ‖y‖ / 1))) ((1 : ℝ) • shear) 0 1 := by
  refine Tensor.harmGapLE_mises (g := fun _ y => 1 * (1 * (1 * y / 1))) (map_zero _)
    fun p hp y hy h => ?_
  rw [dev_shear, smul_smul, smul_zero, add_zero, norm_line norm_shear, inner_zero_right,
    abs_of_nonneg (by positivity)]
  linarith [gap_rest h.1 h.2]

/-! ### One run bounds the displacement and the damage of a mesh (J, K, M) -/

/-- The two elements creep in the band, one as fast as the band allows, one as slowly. -/
theorem pair_history (T : ℝ) : pair.IsHistory (fun _ => load 1) (fun _ _ => 0) T
    (strain₂ 1 (1 / 2)) (fun i t => stress₂ 1 (1 / 2) i t • shear)
    (fun i t => creep₂ 1 (1 / 2) i t • shear) fun i t => rate₂ 1 (1 / 2) i t • shear where
  toIsRun := pair_along.run (balance₂ 1 (1 / 2)) (fit₂ 1 (1 / 2)) (creep₂_deriv 1 (1 / 2)) T
  start i := by rw [creep₂_start, zero_smul]

theorem pair_band {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    (stress₂ 1 (1 / 2) i t • shear, rate₂ 1 (1 / 2) i t • shear) ∈ shearBand := by
  obtain ⟨h1, h2, h3⟩ := rate₂_mem ht i
  have h4 : 0 ≤ rate₂ 1 (1 / 2) i t := by linarith
  refine mem_shearBand ?_ ?_ (mul_nonneg h1 h4) <;> rwa [abs_of_nonneg h1, abs_of_nonneg h4]

/-- The trial: a steady stress `s i` with the creep rate 1/2 in both elements. -/
theorem steady_trial {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : V}
    {B : Solid (Fin 2) ℝ V} (h : Along B n) {s : Fin 2 → ℝ} {q : ℝ} (hs : s 0 + s 1 = 2 * q)
    (T : ℝ) : B.IsRun (fun _ => load q) (fun _ _ => 0) T (fun t => q + t / 2) (fun i _ => s i • n)
      (fun i t => (q - s i + t / 2) • n) fun _ _ => (1 / 2 : ℝ) • n :=
  h.run (fun _ => hs) (fun i t => by ring)
    (fun i t => ((hasDerivAt_id' t).div_const 2).const_add (q - s i)) T

/-- A trial that starts without inelastic strain starts without a residual stress. -/
theorem energy_eq_zero {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {B : Solid ι U V} {ρ e : ι → V}
    (h : B.IsResidual ρ e) (he : ∀ i, e i = 0) : B.energy ρ = 0 := by
  obtain ⟨h1, v, hv⟩ := h
  have h2 : ∀ i, ⟪B.S i (ρ i), ρ i⟫_ℝ = ⟪ρ i, B.Y i v⟫_ℝ := fun i => by
    rw [← hv i, he, add_zero, real_inner_comm]
  simp only [Solid.energy, h2, h1 v, LinearMap.zero_apply, zero_div]

/-- The conditions of `K5` hold, and with them those of `J1` and `K2`. The trial carries the load 2,
which is the load 1 and the extra load 1. The strain of the mesh is at most `1 + 11 T / 4`. -/
theorem displacement_of_mesh {T : ℝ} (hT : 0 ≤ T) :
    5 / 4 + T / 2 - fading T / 4 ≤ 1 + 11 * T / 4 := by
  obtain ⟨uP, σP, hP, hPc, -, h⟩ := mesh_oneRun_bounds (φ := fun _ : Fin 2 => 1 / 2)
    (E := fun _ => 5 / 4) (ν := fun _ => 1 / 4) (Y := fun _ => shearStrain)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    shearStrain_held LinearMap.id
  have hrun : pair.IsRun (fun _ => load 1 + (1 : ℝ) • LinearMap.id) (fun _ _ => 0) T
      (fun t => 2 + t / 2) (fun _ _ => (2 : ℝ) • shear) (fun _ t => (2 - 2 + t / 2 : ℝ) • shear)
      fun _ _ => (1 / 2 : ℝ) • shear := by
    rw [load_add, one_add_one_eq_two]
    exact steady_trial pair_along (s := fun _ => 2) (by norm_num) T
  obtain ⟨ρ, hρ, h1⟩ := h hT one_pos (pair_history T) (fun i t ht => pair_band ht.1.le i) hrun
    (fun _ _ _ => shearBand_gap ⟨by norm_num, by norm_num⟩) (by simp)
  -- the trial starts without a residual stress
  have h2 := energy_eq_zero hρ fun _ => by simp
  -- the unit load gives the displacement 1
  have h3 : uP = 1 := by
    have h4 : ∀ i, σP i = uP • shear := fun i => by
      have h5 : pair.S i (σP i - uP • shear) = 0 := by
        rw [map_sub, pair_along.elastic, sub_eq_zero]
        exact (hPc i).trans (by simp [shearStrain])
      have h6 := pair.coercive i (σP i - uP • shear)
      rw [h5, inner_zero_left] at h6
      have h7 := nonpos_of_mul_nonpos_right h6 (pair.s_pos i)
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm h7 (sq_nonneg _))))
    have h5 := (pair_along.balances (x := fun _ => uP) (q := uP) (by ring)) 1
    have h6 := hP 1
    simp only [h4] at h6
    simpa [load] using h5.symm.trans h6
  rw [h2, h3] at h1
  simp [strain₂] at h1
  linarith

theorem harm_cont : Continuous fun t => ∑ i : Fin 2,
    (1 / 2 : ℝ) * (1 * (1 * ‖rate₂ 1 (1 / 2) i t • shear‖ / 1)) := by
  fun_prop

/-- The creep strain of the two elements, each with its share of the volume. -/
theorem harm_eq {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in 0..T, ∑ i : Fin 2, (1 / 2 : ℝ) * (1 * (1 * ‖rate₂ 1 (1 / 2) i t • shear‖ / 1)) =
      T / 2 + 1 / 4 * (1 - fading T) := by
  have h1 : ∀ t ∈ uIcc 0 T, ∑ i : Fin 2,
      (1 / 2 : ℝ) * (1 * (1 * ‖rate₂ 1 (1 / 2) i t • shear‖ / 1)) =
      1 / 2 * rate₂ 1 (1 / 2) 0 t + 1 / 2 * rate₂ 1 (1 / 2) 1 t := fun t ht => by
    rw [uIcc_of_le hT] at ht
    have h2 : ∀ i, |rate₂ 1 (1 / 2) i t| = rate₂ 1 (1 / 2) i t := fun i => by
      have h3 := rate₂_mem ht.1 i
      exact abs_of_nonneg (by linarith)
    simp only [Fin.sum_univ_two, norm_line norm_shear, h2]
    ring
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, creep₂_integral, creep₂_integral, (creep₂_eq T).1,
    (creep₂_eq T).2]
  ring

/-- The conditions of `K9` hold, and with them those of `J4`. The trial carries the load 1 itself.
With the creep strain as harm, its mean in the mesh is at most `11 T / 4`. -/
theorem harm_of_mesh {T : ℝ} (hT : 0 ≤ T) : T / 2 + 1 / 4 * (1 - fading T) ≤ 11 * T / 4 := by
  obtain ⟨ρ, hρ, h1⟩ := mesh_oneRun_damage (φ := fun _ : Fin 2 => 1 / 2)
    (E := fun _ => 5 / 4) (ν := fun _ => 1 / 4) (Y := fun _ => shearStrain)
    (g := fun _ _ _ y => 1 * (1 * ‖y‖ / 1)) (Φ := fun _ _ => 11 / 4)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    shearStrain_held hT one_pos (pair_history T) (fun i t ht => pair_band ht.1.le i)
    (steady_trial pair_along (s := fun _ => 1) (by norm_num) T)
    (fun _ _ _ => shearBand_harm ⟨by norm_num, by norm_num⟩) (by simp) harm_cont.integrableOn_Icc
  have h2 := energy_eq_zero hρ fun _ => by simp
  rw [harm_eq hT, h2] at h1
  norm_num at h1
  linarith

/-- The stresses 3/2 and 1/2 of a trial that starts with a residual stress. -/
noncomputable def uneven : Fin 2 → ℝ := ![3 / 2, 1 / 2]

theorem uneven_mem (i : Fin 2) : uneven i ∈ Icc (1 / 2) (5 / 2) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> norm_num [uneven]

/-- The conditions of `M1` hold. The ductility is 2 and its lower limit 1. The trial starts with a
residual stress of 1/2 one way and the other, which stores the energy 1/8. -/
theorem damage_of_mesh {T : ℝ} (hT : 0 ≤ T) :
    (T / 2 + 1 / 4 * (1 - fading T)) / 2 ≤ 11 * T / 4 + 1 / 8 := by
  have h1 := ductilityExhaustion_le (B := pair) (s := 1) (w := fun _ => 1) (δ := fun _ _ => 2)
    (δmin := fun _ => 1) (Φ := fun _ _ => 11 / 4) hT one_pos zero_le_one (fun _ => zero_le_one)
    (fun _ => one_pos) (fun _ _ _ => one_le_two) (pair_history T)
    (fun i t ht => pair_band ht.1.le i)
    (steady_trial pair_along (s := uneven) (q := 1) (by norm_num [uneven]) T)
    (pair_along.residual (x := fun i => uneven i - 1) (v := 0) (by norm_num [uneven])
      fun i => by ring) (fun i _ _ => shearBand_harm (uneven_mem i)) (by simp)
    (Continuous.integrableOn_Icc (by fun_prop))
  have h2 : ∀ t, ∑ i, pair.φ i * (1 * (1 * ‖rate₂ 1 (1 / 2) i t • shear‖ / 2)) =
      1 / 2 * ∑ i : Fin 2, (1 / 2 : ℝ) * (1 * (1 * ‖rate₂ 1 (1 / 2) i t • shear‖ / 1)) :=
    fun t => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pair_along.share]
      ring
  simp only [h2, intervalIntegral.integral_const_mul, harm_eq hT] at h1
  have h3 : pair.energy (fun i => (uneven i - 1) • shear) = 1 / 8 :=
    (pair_along.energy _).trans (by norm_num [uneven])
  rw [h3] at h1
  norm_num [Fin.sum_univ_two, pair_along.share] at h1
  linarith

/-! ### The history of a mesh, and the gap in closed form (R, J, K) -/

/-- The conditions of `R3` hold, and with them those of `R1` and `R2`: the mesh of two elements,
one of which creeps three times more slowly, has a history up to the time 1, and in every history
the stress of the slower element ends at `3/2 - exp (-2/3) / 2`. -/
theorem history_of_mesh :
    (∃ u σ c, pair.IsHistory (fun _ => load 1) (fun _ _ => 0) 1 u σ c
      fun i t => Tensor.norton (![1, 1 / 3] i) 1 (σ i t)) ∧
    ∀ u σ c, pair.IsHistory (fun _ => load 1) (fun _ _ => 0) 1 u σ c
      (fun i t => Tensor.norton (![1, 1 / 3] i) 1 (σ i t)) →
        σ 1 1 = (3 / 2 - Real.exp (-(2 / 3)) / 2) • shear := by
  obtain ⟨u, σ, c, h, h'⟩ := mesh_exists_history (φ := fun _ : Fin 2 => 1 / 2)
    (E := fun _ => 5 / 4) (ν := fun _ => 1 / 4) (Y := fun _ => shearStrain) (T := 1)
    (Q := fun _ => load 1) (m := fun _ _ => 0) (A := fun i _ => ![1, 1 / 3] i) (n := fun _ => 1)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    shearStrain_held zero_le_one (fun _ => continuousOn_const) (fun _ => continuousOn_const)
    (fun _ => continuousOn_const)
    (fun i _ _ => by
      revert i
      exact Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩) fun _ => le_rfl
  have h1 : (fun i t => Tensor.norton (![1, 1 / 3] i) 1 (stress₂ 1 (1 / 2) i t • shear)) =
      fun i t => rate₂ 1 (1 / 2) i t • shear := by
    funext i t
    rw [Tensor.norton, powerLaw, dev_shear, sub_self, Real.rpow_zero, mul_one, smul_smul]
    congr 1
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [rate₂, stress₂]
    ring
  have h2 := pair_history 1
  rw [← h1] at h2
  refine ⟨⟨u, σ, c, h⟩, fun u' σ' c' h3 => ?_⟩
  rw [(h' _ _ _ h3 1 ⟨zero_le_one, le_rfl⟩ 1).1, ← (h' _ _ _ h2 1 ⟨zero_le_one, le_rfl⟩ 1).1]
  congr 1
  simp [stress₂, fading]
  ring

/-- The conditions of `J3` hold. For the creep rate `y = x` the trial that rises from the stress 1
to the stress 2 at the creep rate 1 has the gaps 0 and 1/4 at the ends, so at most 1/8 halfway. The
gap there is 1/16. -/
theorem halfway (x : ℝ) : (3 / 2 - x) * (x - 1) ≤ 1 / 8 := by
  have h0 : GapLE {p : ℝ × ℝ | p.2 = p.1} 1 1 0 := fun p hp => by
    rw [mem_ofPred_eq] at hp
    rw [RCLike.inner_apply, conj_trivial, hp]
    nlinarith [sq_nonneg (p.1 - 1)]
  have h1 : GapLE {p : ℝ × ℝ | p.2 = p.1} 2 1 (1 / 4) := fun p hp => by
    rw [mem_ofPred_eq] at hp
    rw [RCLike.inner_apply, conj_trivial, hp]
    nlinarith [sq_nonneg (p.1 - 3 / 2)]
  have h2 := h0.convex h1 (a := 1 / 2) ⟨by norm_num, by norm_num⟩ (x, x) rfl
  rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, smul_eq_mul] at h2
  norm_num at h2
  linarith

/-- The conditions of `J6` and `K8` hold for the creep rate `x ^ 3`, in a bar and in shear: a trial
at the stress 2 that creeps at the rate 8 has no gap. -/
theorem cube_no_gap {x : ℝ} (hx : 0 ≤ x) : (x ^ 3 - 8) * (2 - x) ≤ 0 ∧
    ⟪(2 : ℝ) • shear - x • shear, x ^ 3 • shear - (8 : ℝ) • shear⟫_ℝ ≤ 0 := by
  constructor
  · have h := gapLE_curve (f := fun x => x ^ 3) (Odd.strictMono_pow (by decide)).monotone 2
      (x, x ^ 3) rfl
    norm_num at h
    exact h
  · have h1 : ∀ y : ℝ, 0 ≤ y →
        (y • shear, y ^ 3 • shear) ∈ Tensor.misesBand (fun x => x ^ 3) fun x => x ^ 3 :=
      fun y hy => by
      refine ⟨by rw [map_smul, trace_shear, smul_zero], ?_, ?_⟩
      · rw [dev_shear, norm_line norm_shear, norm_line norm_shear, abs_of_nonneg hy,
          abs_of_nonneg (pow_nonneg hy 3)]
        exact ⟨le_rfl, le_rfl⟩
      · rw [dev_shear, norm_line norm_shear, norm_line norm_shear, abs_of_nonneg hy,
          abs_of_nonneg (pow_nonneg hy 3), smul_smul, smul_smul, mul_comm]
    have h2 := h1 2 zero_le_two
    norm_num at h2
    exact Tensor.gapLE_mises_curve (fun a ha b _ hab => pow_le_pow_left₀ ha hab 3) h2 _ (h1 x hx)

/-- The conditions of `J7` hold for the creep rate `y = x` with the creep rate as harm. The stress
of the trial rises from 1 to 3 in two steps of the time 1, with the creep rates 1 and 2. The
trapezoidal sum is 17/4, and there is a bound of the gap at every instant whose integral it is. -/
theorem two_steps : ∃ Φ : ℝ → ℝ, (∀ t ∈ Ico (0 : ℝ) 1, ∀ x, (1 + t - x) * (x - 1) + x ≤ Φ t) ∧
    (∀ t ∈ Ico (1 : ℝ) 2, ∀ x, (1 + t - x) * (x - 2) + x ≤ Φ t) ∧
    ∫ t in 0..2, Φ t = 17 / 4 := by
  have hgap : ∀ s r : ℝ, HarmGapLE {p : ℝ × ℝ | p.2 = p.1} (fun _ y => y) s r
      (((s + r + 1) / 2) ^ 2 - s * r) := fun s r p hp => by
    rw [mem_ofPred_eq] at hp
    rw [RCLike.inner_apply, conj_trivial, hp]
    nlinarith [sq_nonneg (p.1 - (s + r + 1) / 2)]
  obtain ⟨Φ, h1, -, h2⟩ := HarmGapLE.trapezoid (N := 2) (τ := fun k => (k : ℝ))
    (M := fun _ => {p : ℝ × ℝ | p.2 = p.1}) (g := fun _ _ y => y) (σ := fun k => (k : ℝ) + 1)
    (r := fun k => (k : ℝ) + 1) Nat.strictMono_cast (fun k _ => hgap _ _) fun k _ => hgap _ _
  refine ⟨Φ, fun t ht x => ?_, fun t ht x => ?_, ?_⟩
  · have h3 := h1 0 two_pos t (by simpa using ht) (x, x) rfl
    rw [RCLike.inner_apply, conj_trivial] at h3
    norm_num at h3
    linarith
  · have h3 := h1 1 one_lt_two t (by norm_num; exact ht) (x, x) rfl
    rw [RCLike.inner_apply, conj_trivial] at h3
    norm_num at h3
    linarith
  · norm_num [Finset.sum_range_succ] at h2
    exact h2

/-- The conditions of `K4` hold: a bar whose stress is a shear stress of the band `shearBand`. The
gap in three dimensions at the stress 2 and the creep rate 1/2 is the gap of the bar. -/
theorem gap_in_bar {x y : ℝ} (h : x / 3 ≤ y) (h' : y ≤ x) : (y - 1 / 2) * (2 - x) ≤ 9 / 4 := by
  have h1 := gapLE_reduced (M := shearBand) (LinearMap.toSpanSingleton ℝ (Tensor 3) shear)
    (innerₛₗ ℝ shear) (fun w v => by
      rw [LinearMap.toSpanSingleton_apply, real_inner_smul_left, innerₛₗ_apply_apply,
        RCLike.inner_apply, conj_trivial, mul_comm]) (σ := 2) (r := (1 / 2 : ℝ) • shear)
    (shearBand_gap ⟨by norm_num, by norm_num⟩)
  have h0 : 0 ≤ y := by linarith
  have h2 := h1 (x, y) ⟨y • shear, by
    refine mem_shearBand (x := x) ?_ ?_ (mul_nonneg (h0.trans h') h0) <;>
      rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans h')], by
    rw [innerₛₗ_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_shear]
    ring⟩
  rw [RCLike.inner_apply, conj_trivial, innerₛₗ_apply_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_shear] at h2
  linarith

/-- The conditions of `K4a` hold for the same bar with the size of its creep rate as harm. This is
nowhere more than the size of the full creep rate, so the bar has the gap of `shearBand`. -/
theorem harm_gap_in_bar {x y : ℝ} (h : x / 3 ≤ y) (h' : y ≤ x) :
    (y - 1 / 2) * (2 - x) + y ≤ 11 / 4 := by
  have h1 := harmGapLE_reduced (M := shearBand) (g := fun _ q => 1 * (1 * (1 * ‖q‖ / 1)))
    (g' := fun _ z => |z|) (LinearMap.toSpanSingleton ℝ (Tensor 3) shear)
    (innerₛₗ ℝ shear) (fun w v => by
      rw [LinearMap.toSpanSingleton_apply, real_inner_smul_left, innerₛₗ_apply_apply,
        RCLike.inner_apply, conj_trivial, mul_comm])
    (fun _ q _ => by
      have h2 := abs_real_inner_le_norm shear q
      rw [norm_shear] at h2
      rw [innerₛₗ_apply_apply]
      linarith) (σ := 2) (r := (1 / 2 : ℝ) • shear)
    (shearBand_harm ⟨by norm_num, by norm_num⟩)
  have h0 : 0 ≤ y := by linarith
  have h2 := h1 (x, y) ⟨y • shear, by
    refine mem_shearBand (x := x) ?_ ?_ (mul_nonneg (h0.trans h') h0) <;>
      rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans h')], by
    rw [innerₛₗ_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_shear]
    ring⟩
  rw [RCLike.inner_apply, conj_trivial, innerₛₗ_apply_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_shear] at h2
  simp only [abs_of_nonneg h0] at h2
  linarith

/-- The conditions of `K7` hold. For the creep rate `y = x`, the trial at the stress 2 with the
creep rate 1 has the gap 1/4, and no smaller number is a gap. -/
theorem gap_is_quarter {Φ : ℝ} : HarmGapLE (Tensor.misesBand id id) (fun _ _ => 0)
    ((2 : ℝ) • shear) ((1 : ℝ) • shear) Φ ↔ 1 / 4 ≤ Φ := by
  rw [Tensor.harmGapLE_mises_iff (g := fun _ _ => 0)
    (by rw [map_smul, trace_shear, smul_zero])]
  have h1 : ∀ y : ℝ, 0 ≤ y → ‖y • Tensor.dev ((2 : ℝ) • shear) + y • (1 : ℝ) • shear‖ - y * y -
      ⟪(2 : ℝ) • shear, (1 : ℝ) • shear⟫_ℝ + 0 = 1 / 4 - (y - 3 / 2) ^ 2 := fun y hy => by
    rw [dev_shear, smul_smul, smul_smul, ← add_smul, norm_line norm_shear, inner_line norm_shear,
      abs_of_nonneg (by linarith)]
    ring
  constructor
  · intro h
    have h2 := h (3 / 2) (by norm_num) (3 / 2) (by norm_num) ⟨le_rfl, le_rfl⟩
    rw [h1 _ (by norm_num)] at h2
    linarith
  · intro h p hp y _ hy
    have h2 : y = p := le_antisymm hy.2 hy.1
    rw [h2, h1 p hp]
    linarith [sq_nonneg (p - 3 / 2)]

end Part7.Example
