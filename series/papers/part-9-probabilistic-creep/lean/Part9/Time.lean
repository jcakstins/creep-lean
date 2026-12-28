module

public import Part9.Scatter

/-!
# Time relative to the redistribution time

Metals that creep along a power law have no time scale of their own: the load, the modulus and the
creep rate of a component only stretch the time of its history. The **redistribution time** is the
time in which a bar under a reference stress gathers a creep strain equal to its elastic strain.
Read against the time over the redistribution time, the scatter of the casts is the same at every
load.

| Part | Content |
|---|---|
| G | the scatter at every level of the load |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace Part9

/-- The time in which a bar under the constant stress `s` gathers a creep strain equal to its
elastic strain. `E` is the modulus and `A * s ^ n` the creep rate. -/
noncomputable def redistributionTime (E A n s : ℝ) : ℝ := s / E / (A * s ^ n)

variable {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- The component `B` made of a metal with `η` times the modulus and the same Poisson's ratio. -/
noncomputable def stiffer (B : Part7.Solid ι U V) {η : ℝ} (hη : 0 < η) : Part7.Solid ι U V where
  φ := B.φ
  S i := η⁻¹ • B.S i
  Y := B.Y
  s i := η⁻¹ * B.s i
  φ_pos := B.φ_pos
  s_pos i := mul_pos (inv_pos.2 hη) (B.s_pos i)
  symm i x y := by simp [real_inner_smul_left, real_inner_smul_right, B.symm]
  coercive i x := by
    rw [LinearMap.smul_apply, real_inner_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (B.coercive i x) (inv_pos.2 hη).le

/-- The history of a component at another load. The load is `l` times as high, the modulus is `η`
times as high, and the thermal strains, which include any prescribed strains, are `l / η` times as
large.
The stresses are `l` times those of the first component at the time `g t`, and the creep strains
`l / η` times, also at the time 0. -/
theorem run_at_level {B : Part7.Solid ι U V} {Q : U →ₗ[ℝ] ℝ} {m : ι → V} {T l η g : ℝ}
    (hη : 0 < η) (hg : 0 < g) {u : ℝ → U} {σ c r : ι → ℝ → V}
    (h : B.IsRun (fun _ => Q) (fun i _ => m i) (g * T) u σ c r) :
    (stiffer B hη).IsRun (fun _ => l • Q) (fun i _ => (l / η) • m i) T
      (fun t => (l / η) • u (g * t)) (fun i t => l • σ i (g * t))
      (fun i t => (l / η) • c i (g * t)) fun i t => (l / η * g) • r i (g * t) := by
  have h1 := h.faster hg
  refine ⟨fun t ht v => ?_, fun i t ht => ?_, fun i => (h1.cont i).const_smul _, fun i t ht => ?_⟩
  · have h2 := h1.equil t ht v
    simp only [stiffer, real_inner_smul_left, LinearMap.smul_apply, smul_eq_mul] at h2 ⊢
    rw [← h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h2 := h1.compat i t ht
    simp only [stiffer, LinearMap.smul_apply, map_smul] at h2 ⊢
    rw [← h2, smul_smul, smul_add, smul_add, show l * η⁻¹ = l / η by ring]
  · rw [mul_smul]
    exact (h1.rate i t ht).const_smul (l / η)

/-- Damage that is positive at every positive time is continuous from the time 0 on. -/
theorem continuous_of_pos {D r : ℝ → ℝ} (hD : ∀ T, D T = ∫ t in 0..T, r t)
    (h : ∀ x, 0 < x → 0 < D x) : Continuous fun x => D (max x 0) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 : 0 < |x| + 1 := by positivity
  have h2 : IntervalIntegrable r volume 0 (|x| + 1) := by
    by_contra h3
    have h4 := h _ h1
    rw [hD, intervalIntegral.integral_undef h3] at h4
    exact h4.false
  have h3 : ContinuousOn D (uIcc 0 (|x| + 1)) := by
    simpa only [← hD] using
      intervalIntegral.continuousOn_primitive_interval' h2 left_mem_uIcc
  have h4 : ContinuousOn (fun x => D (max x 0)) (Iic (|x| + 1)) :=
    h3.comp (by fun_prop) fun z hz => by
      rw [uIcc_of_le h1.le]
      exact ⟨le_max_right _ _, max_le hz h1.le⟩
  exact h4.continuousAt (Iic_mem_nhds (by linarith [le_abs_self x]))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **G8 (the scatter at every load).** The creep rate of the reference metal at every point grows
as the power `n` of the stress, and the damage rate as the power `m`. A component has been analysed
under steady loads. `D` is the damage at the point `i`. A second component of the same shape
carries `l` times the load and has `η` times the modulus and the same Poisson's ratio. Its thermal
strains, which include any prescribed strains, and its creep strains at the time 0 are `l / η` times
those of the first. Its metal creeps `a` times as fast and is damaged `b` times as fast at the same
stress.
`T'` is a time of the second component and `T` one of the first, and both are the same multiple of
the redistribution time at a reference stress in proportion to the load.

* The second component has the stresses of the first at the time `T`, times `l`. They belong to a
  history that follows the creep law of its metal.
* The weight of life is the same in both.
* The damage of every cast in the second component is a fixed number times its damage in the first,
  and this number is the same for all casts.
* So the variance of the logarithm of the damage of random casts is the same in both. -/
theorem same_scatter {B : Part7.Solid ι U V} {Q : U →ₗ[ℝ] ℝ} {θ : ι → V} {u : ℝ → U}
    {σ c : ι → ℝ → V} {f : ι → V → V} {w : V → ℝ} {n m l η a b E A s T T' : ℝ}
    (hl : 0 < l) (hη : 0 < η) (ha : 0 < a) (hb : 0 < b) (hE : 0 < E) (hA : 0 < A) (hs : 0 < s)
    (hf : ∀ i x (q : ℝ), 0 < q → f i (q • x) = q ^ n • f i x)
    (hw : ∀ x (q : ℝ), 0 < q → w (q • x) = q ^ m * w x)
    (h : ∀ T, B.IsRun (fun _ => Q) (fun i _ => θ i) T u σ c fun i t => f i (σ i t)) (i : ι)
    {D D' : ℝ → ℝ} (hD : ∀ T, D T = ∫ t in 0..T, w (σ i t))
    {g : ℝ} (hg : g = l ^ (n - 1) * η * a)
    (hD' : ∀ T, D' T = ∫ t in 0..T, b * w (l • σ i (g * t)))
    (hT : T' / redistributionTime (η * E) (a * A) n (l * s) = T / redistributionTime E A n s) :
    (∀ T, (stiffer B hη).IsRun (fun _ => l • Q) (fun i _ => (l / η) • θ i) T
      (fun t => (l / η) • u (g * t)) (fun i t => l • σ i (g * t))
      (fun i t => (l / η) • c i (g * t)) fun i t => a • f i (l • σ i (g * t))) ∧
    g * T' = T ∧
    rateRatio D' T' = rateRatio D T ∧
    (∃ C, 0 < C ∧ D' T' = C * D T ∧
      ∀ k y, castDamage D' T' k y = C * castDamage D T k y) ∧
    ((∀ x, 0 < x → 0 < D x) → 0 < T → ∀ k y : Ω → ℝ, (∀ ω, 0 < k ω) →
      (∀ ω, 0 < y ω) → Measurable k → Measurable y → IsProbabilityMeasure μ →
      Var[fun ω => Real.log (castDamage D' T' (k ω) (y ω)); μ] =
        Var[fun ω => Real.log (castDamage D T (k ω) (y ω)); μ]) := by
  have hln : l ^ n = l ^ (n - 1) * l := by
    rw [← Real.rpow_add_one hl.ne', sub_add_cancel]
  have hg0 : 0 < g := hg ▸ by positivity
  have h1 : g * T' = T := by
    have h2 := Real.rpow_pos_of_pos hs n
    have h3 := Real.rpow_pos_of_pos hl (n - 1)
    rw [redistributionTime, redistributionTime, Real.mul_rpow hl.le hs.le, hln] at hT
    field_simp at hT
    rw [hg]
    linarith
  have h2 : ∀ x, D' x = b * l ^ m / g * D (g * x) := fun x => by
    rw [hD', hD, ← Part7.damage_faster (fun t => w (σ i t)) hg0.ne',
      ← intervalIntegral.integral_const_mul]
    congr 1
    ext t
    rw [hw _ _ hl]
    field_simp
  have hC : 0 < b * l ^ m / g := by positivity
  have h3 : ∀ k y, castDamage D' T' k y = b * l ^ m / g * castDamage D T k y := fun k y => by
    rw [castDamage, castDamage, h2, ← h1, mul_left_comm g, mul_div_assoc]
  refine ⟨fun x => ?_, h1, ?_, ⟨_, hC, by rw [h2, h1], h3⟩, fun h0 hT0 k y hk hy hkm hym _ => ?_⟩
  · have h4 := run_at_level (l := l) hη hg0 (h (g * x))
    refine ⟨h4.equil, h4.compat, h4.cont, fun j t ht => ?_⟩
    have h5 := h4.rate j t ht
    rwa [show (l / η * g) • f j (σ j (g * t)) = a • f j (l • σ j (g * t)) by
      rw [hf _ _ _ hl, smul_smul, hln, hg]
      congr 1
      field_simp] at h5
  · rw [rateRatio, rateRatio, show D' = fun x => b * l ^ m / g * D (g * x) from funext h2,
      deriv_const_mul_field, deriv_comp_mul_left, h1, smul_eq_mul, ← h1]
    field_simp
  · simp_rw [h3]
    have h4 : ∀ ω, Real.log (b * l ^ m / g * castDamage D T (k ω) (y ω)) =
        Real.log (b * l ^ m / g) + Real.log (castDamage D T (k ω) (y ω)) := fun ω => by
      have h5 := h0 (y ω / k ω * T) (mul_pos (div_pos (hy ω) (hk ω)) hT0)
      exact Real.log_mul hC.ne' (div_pos h5 (hy ω)).ne'
    have h6 : ∀ ω, D (y ω / k ω * T) = D (max (y ω / k ω * T) 0) := fun ω => by
      rw [max_eq_left (mul_pos (div_pos (hy ω) (hk ω)) hT0).le]
    simp_rw [h4]
    refine variance_const_add
      (Real.measurable_log.comp (Measurable.div ?_ hym)).aestronglyMeasurable _
    simp_rw [h6]
    exact (continuous_of_pos hD h0).measurable.comp ((hym.div hkm).mul_const T)

end Part9
