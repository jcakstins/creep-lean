module

public import Part7.Example.Mesh
public import Part7.Metal

/-!
# Two bars and a mesh that creep, yield and harden

The statements on yield (P) and on steady loads and locked-in stresses (Q), applied to the two
points of `Mesh`, and the statement that such a metal has one history at the most (R4).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Module
open scoped InnerProductSpace ENNReal

namespace Part7.Example

/-! ### Metal that creeps, yields and hardens under a growing load (P, Q9, R4)

The mean stress grows as `1 + 3 t / 2`. The first point yields at 1 and flows all the time. The
second yields at 3 and does not. Both harden with the modulus 1 and creep at the rate `(1 + t) / 2`,
which lies in the band up to the time 1. The metal of the first may yield anywhere from 3/4 to 5/4,
and that of the second from 3/4 to 3. -/

/-- The stresses of the two points. -/
noncomputable def stressM : Fin 2 → ℝ → ℝ := ![fun t => 1 + t, fun t => 1 + 2 * t]
/-- The plastic strains. -/
noncomputable def plasticM : Fin 2 → ℝ → ℝ := ![fun t => t, fun _ => 0]
/-- The rates of the plastic strain. -/
noncomputable def flowM : Fin 2 → ℝ := ![1, 0]
/-- The yield stresses of the metal. -/
noncomputable def yieldM : Fin 2 → ℝ := ![1, 3]
/-- The highest yield stresses of the band of metals. -/
noncomputable def yieldMax : Fin 2 → ℝ := ![5 / 4, 3]

/-- The strain of the metal that is not elastic: the creep strain and the plastic strain. -/
noncomputable def creepM (i : Fin 2) (t : ℝ) : ℝ := t / 2 + t ^ 2 / 4 + plasticM i t

theorem fitM (i : Fin 2) (t : ℝ) : stressM i t + creepM i t = 1 + 5 * t / 2 + t ^ 2 / 4 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [stressM, creepM, plasticM] <;> ring

theorem plasticM_deriv (i : Fin 2) (t : ℝ) : HasDerivAt (plasticM i) (flowM i) t := by
  revert i
  exact Fin.forall_fin_two.2 ⟨hasDerivAt_id' t, hasDerivAt_const t 0⟩

theorem creepM_deriv (i : Fin 2) (t : ℝ) :
    HasDerivAt (creepM i) ((1 + t) / 2 + flowM i) t :=
  ((((hasDerivAt_id' t).div_const 2).add (((hasDerivAt_id' t).pow 2).div_const 4)).add
    (plasticM_deriv i t)).congr_deriv (by
      simp
      ring)

theorem yieldM_mem (i : Fin 2) : yieldM i ∈ Icc (3 / 4) (yieldMax i) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> norm_num [yieldM, yieldMax]

theorem bandM {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin 2) :
    0 ≤ stressM i t ∧ stressM i t / 3 ≤ (1 + t) / 2 ∧ (1 + t) / 2 ≤ stressM i t := by
  obtain ⟨h1, h2⟩ := ht
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [stressM, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The plastic flow of the metal, as numbers: the size of the stress less the back stress, the
direction of the flow, and where it flows. -/
theorem flowsM {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin 2) :
    |stressM i t - 1 * plasticM i t| ≤ yieldM i ∧
    0 ≤ flowM i * (stressM i t - 1 * plasticM i t) ∧
      (flowM i = 0 ∨ yieldM i ≤ |stressM i t - 1 * plasticM i t|) := by
  obtain ⟨h1, h2⟩ := ht
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h3 : stressM 0 t - 1 * plasticM 0 t = 1 := by
      simp [stressM, plasticM]
    rw [h3]
    norm_num [yieldM, flowM]
  · have h3 : stressM 1 t - 1 * plasticM 1 t = 1 + 2 * t := by
      simp [stressM, plasticM]
    rw [h3, abs_of_nonneg (by linarith)]
    refine ⟨?_, ?_, Or.inl rfl⟩
    · change 1 + 2 * t ≤ 3
      linarith
    · rw [show flowM 1 = 0 from rfl, zero_mul]

section line
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : V} {B : Solid (Fin 2) ℝ V}
  {D : V → V}

/-- Plastic flow along `n`, from conditions on numbers. -/
theorem flowsAt_line (hn : ‖n‖ = 1) (hD : ∀ x : ℝ, D (x • n) = x • n)
    (hw : ∀ y (a : ℝ), ⟪D y, a • n⟫_ℝ = ⟪y, a • n⟫_ℝ) {H R x p a : ℝ} (hbelow : |x - H * p| ≤ R)
    (halong : 0 ≤ a * (x - H * p)) (hyields : a = 0 ∨ R ≤ |x - H * p|) :
    FlowsAt D H R (x • n) (p • n) (a • n) := by
  have h1 : D (x • n - H • p • n) = (x - H * p) • n := by rw [smul_smul, ← sub_smul, hD]
  refine ⟨fun y => hw y a, by rwa [h1, norm_line hn], ?_, ?_⟩
  · rw [h1, norm_line hn, norm_line hn, smul_smul, smul_smul]
    congr 1
    rcases mul_nonneg_iff.1 halong with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [abs_of_nonneg h2, abs_of_nonneg h3, mul_comm]
    · rw [abs_of_nonpos h2, abs_of_nonpos h3]
      ring
  · rw [h1, norm_line hn]
    exact hyields.imp_left fun h2 => by rw [h2, zero_smul]

theorem trialFlowsAt_line (hn : ‖n‖ = 1) (hD : ∀ x : ℝ, D (x • n) = x • n)
    (hw : ∀ y (a : ℝ), ⟪D y, a • n⟫_ℝ = ⟪y, a • n⟫_ℝ) {H R x p a : ℝ} (hbelow : |x - H * p| ≤ R) :
    TrialFlowsAt D H R (x • n) (p • n) (a • n) :=
  ⟨fun y => hw y a, by rwa [smul_smul, ← sub_smul, hD, norm_line hn]⟩

theorem flowCost_line (hn : ‖n‖ = 1) (H R x p a : ℝ) :
    flowCost H R (x • n) (p • n) (a • n) = R * |a| - (x - H * p) * a := by
  rw [flowCost, smul_smul, ← sub_smul, norm_line hn, inner_line hn]

theorem runM (h : Along B n) (T : ℝ) :
    B.IsRun (fun t => load (1 + 3 * t / 2)) (fun _ _ => 0) T (fun t => 1 + 5 * t / 2 + t ^ 2 / 4)
      (fun i t => stressM i t • n) (fun i t => creepM i t • n)
      fun i t => ((1 + t) / 2) • n + flowM i • n := by
  simp only [← add_smul]
  exact h.run (fun t => by
    simp [stressM]
    ring) fitM creepM_deriv T

/-- **The metal is a run in full**, in bars, in a mesh and in any two points in parallel. -/
theorem metalM (h : Along B n) (hD : ∀ x : ℝ, D (x • n) = x • n)
    (hw : ∀ y (a : ℝ), ⟪D y, a • n⟫_ℝ = ⟪y, a • n⟫_ℝ) {T : ℝ} (hT : T ≤ 1) :
    B.IsMetalRun D (fun _ => 1) (fun i _ => yieldM i) (fun t => load (1 + 3 * t / 2)) (fun _ _ => 0)
      T (fun t => 1 + 5 * t / 2 + t ^ 2 / 4) (fun i t => stressM i t • n)
      (fun i t => creepM i t • n) (fun _ t => ((1 + t) / 2) • n) (fun i t => plasticM i t • n)
      fun i _ => flowM i • n where
  toIsRun := runM h T
  contp i := fun _ _ => ((plasticM_deriv i _).smul_const n).continuousAt.continuousWithinAt
  ratep i _ _ := ((plasticM_deriv i _).smul_const n).hasDerivWithinAt
  flows i _ ht :=
    have h1 := flowsM ⟨ht.1.le, ht.2.le.trans hT⟩ i
    flowsAt_line h.unit hD hw h1.1 h1.2.1 h1.2.2

/-- The trial with the extra load `k`. Both points have the same stress. They creep at the rate 1/2
and flow at the rate 3/2, which keeps the stress less the back stress at 3/4. -/
theorem trialM (h : Along B n) (hD : ∀ x : ℝ, D (x • n) = x • n)
    (hw : ∀ y (a : ℝ), ⟪D y, a • n⟫_ℝ = ⟪y, a • n⟫_ℝ) (k T : ℝ) :
    B.IsTrialRun D (fun _ => 1) (fun _ _ => 3 / 4)
      (fun t => load (1 + 3 * t / 2) + k • LinearMap.id) (fun _ _ => 0) T
      (fun t => 5 / 4 + 2 * k + 7 * t / 2)
      (fun _ t => (1 + 3 * t / 2 + k) • n) (fun _ t => (1 / 4 + k + 2 * t) • n)
      (fun _ _ => (1 / 2 : ℝ) • n) (fun _ t => (1 / 4 + k + 3 * t / 2) • n)
      fun _ _ => (3 / 2 : ℝ) • n := by
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => 1 / 4 + k + 3 * t / 2) (3 / 2) t := fun t =>
    ((((hasDerivAt_id' t).const_mul 3).div_const 2).const_add (1 / 4 + k)).congr_deriv (by ring)
  have h2 : ∀ t, HasDerivAt (fun t : ℝ => 1 / 4 + k + 2 * t) (1 / 2 + 3 / 2) t := fun t =>
    (((hasDerivAt_id' t).const_mul 2).const_add (1 / 4 + k)).congr_deriv (by norm_num)
  have h3 := h.run (Q := fun t => 1 + 3 * t / 2 + k) (w := fun t => 5 / 4 + 2 * k + 7 * t / 2)
    (s := fun _ t => 1 + 3 * t / 2 + k) (c := fun _ t => 1 / 4 + k + 2 * t)
    (r := fun _ _ => 1 / 2 + 3 / 2) (fun _ => by ring) (fun _ _ => by ring) (fun _ => h2) T
  simp only [add_smul (1 / 2 : ℝ) (3 / 2) n] at h3
  simp only [load_add]
  exact
    { h3 with
      contp := fun _ _ _ => ((h1 _).smul_const n).continuousAt.continuousWithinAt
      ratep := fun _ t _ => ((h1 t).smul_const n).hasDerivWithinAt
      flows := fun _ t _ => trialFlowsAt_line h.unit hD hw (le_of_eq (by
        rw [show 1 + 3 * t / 2 + k - 1 * (1 / 4 + k + 3 * t / 2) = 3 / 4 by ring]
        norm_num)) }

/-- The trial without an extra load. -/
theorem trialM₀ (h : Along B n) (hD : ∀ x : ℝ, D (x • n) = x • n)
    (hw : ∀ y (a : ℝ), ⟪D y, a • n⟫_ℝ = ⟪y, a • n⟫_ℝ) (T : ℝ) :
    B.IsTrialRun D (fun _ => 1) (fun _ _ => 3 / 4) (fun t => load (1 + 3 * t / 2)) (fun _ _ => 0) T
      (fun t => 5 / 4 + 7 * t / 2) (fun _ t => (1 + 3 * t / 2) • n) (fun _ t => (1 / 4 + 2 * t) • n)
      (fun _ _ => (1 / 2 : ℝ) • n) (fun _ t => (1 / 4 + 3 * t / 2) • n)
      fun _ _ => (3 / 2 : ℝ) • n := by
  have h1 := trialM h hD hw 0 T
  simpa only [zero_smul, add_zero, mul_zero] using h1

end line

/-- The trial and the metal start without a residual stress between them. -/
theorem startM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : V}
    {B : Solid (Fin 2) ℝ V} (h : Along B n) (q : ℝ) :
    B.IsResidual (fun _ => (0 : ℝ) • n) fun i => q • n - creepM i 0 • n := by
  simp only [← sub_smul]
  refine h.residual (x := fun _ => 0) (v := q) (add_zero 0) ?_
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [creepM, plasticM]

/-- What the plastic flow of the trial costs in the two points. -/
theorem costM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : V} (hn : ‖n‖ = 1)
    {x p : ℝ} (h : x - p = 3 / 4) (i : Fin 2) :
    flowCost 1 (yieldMax i) (x • n) (p • n) ((3 / 2 : ℝ) • n) = ![3 / 4, 27 / 8] i := by
  rw [flowCost_line hn, one_mul, h, abs_of_nonneg (by norm_num)]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> norm_num [yieldMax]

theorem creepM_integral (T : ℝ) : ∫ t in 0..T, (1 + t) / 2 = T / 2 + T ^ 2 / 4 := by
  rw [integral_closed (F := fun t => t / 2 + t ^ 2 / 4) (fun t =>
    (((hasDerivAt_id' t).div_const 2).add (((hasDerivAt_id' t).pow 2).div_const 4)).congr_deriv (by
      simp
      ring)) (by fun_prop)]
  ring

theorem barsD (x : ℝ) : id (x • (1 : ℝ)) = x • 1 := rfl

theorem barsW (y a : ℝ) : ⟪id y, a • (1 : ℝ)⟫_ℝ = ⟪y, a • 1⟫_ℝ := rfl

theorem barsM {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin 2) :
    (stressM i t • (1 : ℝ), ((1 + t) / 2) • (1 : ℝ)) ∈ barBand := by
  simpa [barBand] using (bandM ht i).2

/-- The gap of the trial with the cost of its flow, over the two points. -/
theorem gapM (Φ T : ℝ) :
    ∫ _ in 0..T, ∑ i : Fin 2, (1 / 2 : ℝ) * (Φ + ![3 / 4, 27 / 8] i) = T * (Φ + 33 / 16) := by
  rw [intervalIntegral.integral_const, Fin.sum_univ_two, smul_eq_mul, sub_zero]
  congr 1
  norm_num
  ring

/-- The energy of the hardening between the two starts. -/
theorem startM_energy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : V}
    (hn : ‖n‖ = 1) (q : ℝ) :
    ∑ i : Fin 2, (1 / 2 : ℝ) * (1 * ‖q • n - plasticM i 0 • n‖ ^ 2) / 2 = q ^ 2 / 2 := by
  have h1 : ∀ i, plasticM i 0 = 0 := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  simp only [h1, zero_smul, sub_zero, norm_line hn, sq_abs, Fin.sum_univ_two]
  ring

/-- The conditions of `P6` hold in two bars, and with them those of `P1`. The harm is the creep
strain. The trial starts with the plastic strain 1/4 in both bars, which stores the energy 1/32. -/
theorem harm_of_yielding {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    T / 2 + T ^ 2 / 4 ≤ 77 * T / 16 + 1 / 32 := by
  have hcost : ∀ (t : ℝ) (i : Fin 2), flowCost 1 (yieldMax i) ((1 + 3 * t / 2) • (1 : ℝ))
      ((1 / 4 + 3 * t / 2) • 1) ((3 / 2 : ℝ) • 1) = ![3 / 4, 27 / 8] i := fun t =>
    costM bars_along.unit (by ring)
  have hharm : ∀ t ∈ uIcc 0 T, ∑ _ : Fin 2, (1 / 2 : ℝ) * |((1 + t) / 2) • (1 : ℝ)| = (1 + t) / 2 :=
    fun t ht => by
      rw [uIcc_of_le hT] at ht
      rw [Fin.sum_univ_two, smul_eq_mul, mul_one, abs_of_nonneg (by linarith [ht.1])]
      ring
  have h := oneRun_damage_of_yielding (g := fun _ _ _ y => |y|) (Φ := fun _ _ => 11 / 4)
    (Rmax := fun i _ => yieldMax i) (M := fun _ _ => barBand) hT one_pos (fun _ => zero_le_one)
    (fun i _ _ => yieldM_mem i) (metalM bars_along barsD barsW hT1)
    (fun i t ht => barsM ⟨ht.1.le, ht.2.le.trans hT1⟩ i) (trialM₀ bars_along barsD barsW T)
    (startM bars_along _) (fun _ t ht => ?_) ?_ (Continuous.integrableOn_Icc (by fun_prop))
  · simp only [hcost, bars_along.share, gapM, bars_along.energy, startM_energy bars_along.unit] at h
    rw [intervalIntegral.integral_congr hharm, creepM_integral] at h
    linarith
  · have h1 := barBand_harm (s := 1 + 3 * t / 2)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa using h1
  · simp only [hcost]
    exact Continuous.integrableOn_Icc (by fun_prop)

/-- The conditions of `P7` hold in two bars, and with them those of `P2`. The trial carries the
extra load 1. -/
theorem displacement_of_yielding {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    1 + 5 * T / 2 + T ^ 2 / 4 ≤ 13 / 4 + 7 * T / 2 - 1 + 69 * T / 16 + (25 / 32 - 5 / 4) := by
  have hcost : ∀ (t : ℝ) (i : Fin 2), flowCost 1 (yieldMax i) ((1 + 3 * t / 2 + 1) • (1 : ℝ))
      ((1 / 4 + 1 + 3 * t / 2) • 1) ((3 / 2 : ℝ) • 1) = ![3 / 4, 27 / 8] i := fun t =>
    costM bars_along.unit (by ring)
  have h := oneRun_bounds_of_yielding (P := LinearMap.id) (uP := 1) (Φ := fun _ _ => 9 / 4)
    (Rmax := fun i _ => yieldMax i) (M := fun _ _ => barBand) hT one_pos
    bars_along.unit_load bars_along.unit_fit (fun _ => zero_le_one)
    (fun i _ _ => yieldM_mem i) (metalM bars_along barsD barsW hT1)
    (fun i t ht => barsM ⟨ht.1.le, ht.2.le.trans hT1⟩ i) (trialM bars_along barsD barsW 1 T)
    (startM bars_along _) (fun _ t ht => ?_) ?_
  · have h2 : ∀ i, creepM i 0 = 0 := Fin.forall_fin_two.2 ⟨by simp [creepM, plasticM],
      by simp [creepM, plasticM]⟩
    simp only [hcost, bars_along.share, gapM, bars_along.energy, startM_energy bars_along.unit] at h
    simp only [h2, zero_smul, sub_zero, inner_line bars_along.unit, Fin.sum_univ_two] at h
    norm_num at h
    linarith
  · have h1 := barBand_gap (s := 1 + 3 * t / 2 + 1)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa using h1
  · simp only [hcost]
    exact Continuous.integrableOn_Icc (by fun_prop)

theorem shearW (y : Tensor 3) (a : ℝ) : ⟪Tensor.dev y, a • shear⟫_ℝ = ⟪y, a • shear⟫_ℝ :=
  Tensor.inner_dev (by rw [map_smul, trace_shear, smul_zero])

/-- The conditions of `P4` hold in the mesh, and with them those of `P3` and `P3a`. The creep damage
with the ductility 2, whose lower limit is 1, is half of the creep strain. -/
theorem damage_of_yielding {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) :
    (T / 2 + T ^ 2 / 4) / 2 ≤ 77 * T / 16 + 1 / 32 := by
  have hcost : ∀ (t : ℝ) (i : Fin 2), yieldMax i * ‖(3 / 2 : ℝ) • shear‖ -
      ⟪(1 + 3 * t / 2) • shear - (1 : ℝ) • (1 / 4 + 3 * t / 2) • shear, (3 / 2 : ℝ) • shear⟫_ℝ =
        ![3 / 4, 27 / 8] i := fun t => costM norm_shear (by ring)
  have hharm : ∀ t ∈ uIcc 0 T,
      ∑ _ : Fin 2, (1 / 2 : ℝ) * (1 * (1 * ‖((1 + t) / 2) • shear‖ / 2)) = 1 / 2 * ((1 + t) / 2) :=
    fun t ht => by
      rw [uIcc_of_le hT] at ht
      rw [Fin.sum_univ_two, norm_line norm_shear, abs_of_nonneg (by linarith [ht.1])]
      ring
  have hrun := metalM pair_along dev_shear shearW hT1
  have htrial := trialM₀ pair_along dev_shear shearW T
  have h := ductilityExhaustion_le_of_yielding (s := 1) (w := fun _ => 1) (δ := fun _ _ => 2)
    (δmin := fun _ => 1) (Φ := fun _ _ => 11 / 4) (H := fun _ => 1) (R := fun i _ => yieldM i)
    (Rmin := fun _ _ => 3 / 4) (Rmax := fun i _ => yieldMax i) (M := fun _ _ => shearBand) hT
    one_pos zero_le_one (fun _ => zero_le_one) (fun _ => one_pos) (fun _ _ _ => one_le_two)
    (fun _ => zero_le_one) (fun i _ _ => yieldM_mem i) hrun.toIsRun
    (fun i =>
      { cont := hrun.contp i
        rate := hrun.ratep i
        volume := fun t _ => by rw [map_smul, trace_shear, smul_zero]
        below := fun t ht => (hrun.flows i t ht).below
        along := fun t ht => (hrun.flows i t ht).along
        yields := fun t ht => (hrun.flows i t ht).yields })
    (fun i t ht => ?_) htrial.toIsRun htrial.contp htrial.ratep
    (fun _ _ _ => by rw [map_smul, trace_shear, smul_zero])
    (fun i t ht => (htrial.flows i t ht).below) (startM pair_along _) (fun _ t ht => ?_) ?_
    (Continuous.integrableOn_Icc (by fun_prop))
  · simp only [hcost, pair_along.share, gapM, pair_along.energy, startM_energy norm_shear] at h
    rw [intervalIntegral.integral_congr hharm, intervalIntegral.integral_const_mul,
      creepM_integral] at h
    linarith
  · obtain ⟨h1, h2, h3⟩ := bandM ⟨ht.1.le, ht.2.le.trans hT1⟩ i
    have h4 : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
    refine mem_shearBand ?_ ?_ (mul_nonneg h1 h4) <;> rwa [abs_of_nonneg h1, abs_of_nonneg h4]
  · exact shearBand_harm ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · simp only [hcost]
    exact Continuous.integrableOn_Icc (by fun_prop)

/-- The conditions of `R4` hold: every history of the metal in the two bars, from the same start,
has the stress 3 in the second bar at the time 1, and the creep and plastic strains are those
above. The creep law is linear in the stress, and at the second bar it changes with time. -/
theorem history_of_yielding : stressM 1 1 = 3 ∧ ∀ u' σ' c' p' a',
    bars.IsMetalRun id (fun _ => 1) (fun i _ => yieldM i) (fun t => load (1 + 3 * t / 2))
      (fun _ _ => 0) 1 u' σ' c' (fun i t => (1 + t) / (2 * stressM i t) * σ' i t) p' a' →
    (∀ i, c' i 0 = 0) → (∀ i, p' i 0 = 0) →
      σ' 1 1 = 3 ∧ p' 0 1 = 1 ∧ c' 0 1 = 7 / 4 := by
  refine ⟨by norm_num [stressM], fun u' σ' c' p' a' h' hc hp => ?_⟩
  have h1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < stressM i t := fun i t ht => by
    linarith [(bandM ht i).2.2, ht.1]
  have h2 : bars.IsMetalRun id (fun _ => 1) (fun i _ => yieldM i) (fun t => load (1 + 3 * t / 2))
      (fun _ _ => 0) 1 (fun t => 1 + 5 * t / 2 + t ^ 2 / 4) (fun i t => stressM i t • 1)
      (fun i t => creepM i t • 1) (fun i t => (1 + t) / (2 * stressM i t) * (stressM i t • 1))
      (fun i t => plasticM i t • 1) fun i _ => flowM i • (1 : ℝ) := by
    have h3 := metalM bars_along barsD barsW le_rfl
    refine { h3 with rate := fun i t ht => (h3.rate i t ht).congr_deriv ?_ }
    have h4 := (h1 i t (Ioo_subset_Icc_self ht)).ne'
    simp only [smul_eq_mul, mul_one]
    field_simp
  have h3 := h2.unique (f := fun i t x => (1 + t) / (2 * stressM i t) * x) (fun i t ht x y => ?_)
    (fun _ => zero_le_one) h' (fun i => ?_) (fun i => ?_) 1 ⟨zero_le_one, le_rfl⟩
  · refine ⟨(h3 1).1.trans (by norm_num [stressM]), ((h3 0).2 one_pos).1.trans (by simp [plasticM]),
      ((h3 0).2 one_pos).2.trans (by norm_num [creepM, plasticM])⟩
  · have h4 := h1 i t (Ioo_subset_Icc_self ht)
    have h5 : 0 ≤ (1 + t) / (2 * stressM i t) := div_nonneg (by linarith [ht.1]) (by linarith)
    rw [← mul_sub, RCLike.inner_apply, conj_trivial, mul_left_comm]
    exact mul_nonneg h5 (mul_self_nonneg _)
  · rw [hc]
    revert i
    exact Fin.forall_fin_two.2 ⟨by simp [creepM, plasticM], by simp [creepM, plasticM]⟩
  · rw [hp]
    revert i
    exact Fin.forall_fin_two.2 ⟨by simp [plasticM], by simp [plasticM]⟩

/-! ### Steady loads and locked-in stresses (Q, J8) -/

/-- The plastic strain that the points kept from the past. It holds the locked-in stress. -/
noncomputable def past (P A : ℝ) : Fin 2 → ℝ := ![P / 2 - A, A - P / 2]

theorem past_eq (P A : ℝ) (i : Fin 2) : creep₂ P A i 0 = past P A i := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [creep₂, past, fading_zero]

section line
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : V} {B : Solid (Fin 2) ℝ V}
  {D : V → V}

theorem run₂ (h : Along B n) (P A T : ℝ) : B.IsRun (fun _ => load P) (fun _ _ => 0) T
    (strain₂ P A) (fun i t => stress₂ P A i t • n) (fun i t => creep₂ P A i t • n)
    fun i t => rate₂ P A i t • n + (0 : ℝ) • n := by
  simp only [zero_smul, add_zero]
  exact h.run (balance₂ P A) (fit₂ P A) (creep₂_deriv P A) T

/-- Two points that have flowed in the past, and now creep only. -/
theorem metal₂ (h : Along B n) (hD : ∀ x : ℝ, D (x • n) = x • n)
    (hw : ∀ y (a : ℝ), ⟪D y, a • n⟫_ℝ = ⟪y, a • n⟫_ℝ) {H R P A T : ℝ}
    (hR : ∀ i, ∀ t ∈ Ioo 0 T, |stress₂ P A i t - H * past P A i| ≤ R) :
    B.IsMetalRun D (fun _ => H) (fun _ _ => R) (fun _ => load P) (fun _ _ => 0) T
      (strain₂ P A) (fun i t => stress₂ P A i t • n) (fun i t => creep₂ P A i t • n)
      (fun i t => rate₂ P A i t • n) (fun i _ => past P A i • n) fun _ _ => (0 : ℝ) • n where
  toIsRun := run₂ h P A T
  contp i := continuousOn_const
  ratep i t _ := by simpa using hasDerivWithinAt_const t (Ioi t) (past P A i • n)
  flows i t ht := flowsAt_line h.unit hD hw (hR i t ht) (by rw [zero_mul]) (Or.inl rfl)

end line

/-- Under the mean stress 1 the bars start 1/2 away from it, one above and one below. -/
theorem steady_mem {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    |stress₂ 1 1 i t - 1 * past 1 1 i| ≤ 2 ∧
      stress₂ 1 1 i t / 3 ≤ rate₂ 1 1 i t ∧ rate₂ 1 1 i t ≤ stress₂ 1 1 i t := by
  obtain ⟨h1, h2⟩ := fading_mem ht
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp only [stress₂, past, rate₂, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The creep strain of the first point is that of the elastic start and `1 - fading t` more. -/
theorem steady_integral (T : ℝ) :
    ∫ t in 0..T, (1 / 2 * rate₂ 1 1 0 t + 1 / 2 * rate₂ 1 1 1 t) =
      T / 2 + 1 / 2 * (1 - fading T) := by
  rw [integral_closed (F := fun t => 1 / 2 * creep₂ 1 1 0 t + 1 / 2 * creep₂ 1 1 1 t) (fun t =>
    ((creep₂_deriv 1 1 0 t).const_mul (1 / 2)).add ((creep₂_deriv 1 1 1 t).const_mul (1 / 2)))
    (by fun_prop)]
  simp only [creep₂, fading_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The conditions of `Q5` hold in two bars, and with them those of `Q1`. The metal has the plastic
strains 1/2 and -1/2 from the past. The balanced stress 1 needs no creep run. It gives the bound
`T + 1/4` for the creep strain. -/
theorem harm_of_steady_load {T : ℝ} (hT : 0 < T) :
    T / 2 + 1 / 2 * (1 - fading T) ≤ T + 1 / 4 := by
  have hharm : ∀ t ∈ uIcc 0 T, ∑ i : Fin 2, (1 / 2 : ℝ) * |rate₂ 1 1 i t • (1 : ℝ)| =
      1 / 2 * rate₂ 1 1 0 t + 1 / 2 * rate₂ 1 1 1 t := fun t ht => by
    rw [uIcc_of_le hT.le] at ht
    have h1 : ∀ i, |rate₂ 1 1 i t| = rate₂ 1 1 i t := fun i => by
      have h2 := steady_mem ht.1 i
      exact abs_of_nonneg (by linarith)
    simp only [Fin.sum_univ_two, smul_eq_mul, mul_one, h1]
  have h := (metal₂ bars_along barsD barsW (H := 1) (R := 2) (P := 1) (A := 1) (T := T)
    fun i t ht => (steady_mem ht.1.le i).1).harm_le_of_balanced (σ₀ := fun _ => (1 : ℝ) • 1)
    (N := fun _ => barBand) (g := fun _ _ y => |y|) (Γ := fun _ => 1) hT one_pos
    (fun _ => zero_le_one) (bars_along.balances (x := fun _ => 1) (by norm_num))
    (fun _ _ _ => by simp) (fun i t ht => by simpa [barBand] using (steady_mem ht.1.le i).2)
    (fun _ => by simpa using barBand_rest) (Continuous.integrableOn_Icc (by fun_prop))
  simp only [← sub_smul, bars_along.share, bars_along.energy, norm_line bars_along.unit] at h
  rw [intervalIntegral.integral_congr hharm, steady_integral] at h
  norm_num [stress₂, past, fading_zero] at h
  linarith

/-- Without a load the bars start from the stresses 1 and -1. -/
theorem locked_mem {t : ℝ} (ht : 0 ≤ t) (i : Fin 2) :
    |stress₂ 0 1 i t - 1 / 2 * past 0 1 i| ≤ 3 / 2 ∧ |stress₂ 0 1 i t| / 3 ≤ |rate₂ 0 1 i t| ∧
      |rate₂ 0 1 i t| ≤ |stress₂ 0 1 i t| ∧ 0 ≤ stress₂ 0 1 i t * rate₂ 0 1 i t := by
  obtain ⟨h1, h2⟩ := fading_mem ht
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h3 : stress₂ 0 1 0 t = fading t := by simp [stress₂]
    have h4 : rate₂ 0 1 0 t = fading t := by simp [rate₂]
    have h5 : past 0 1 0 = -1 := by simp [past]
    rw [h3, h4, h5, abs_of_nonneg h1]
    refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, le_rfl, mul_nonneg h1 h1⟩ <;> linarith
  · have h3 : stress₂ 0 1 1 t = -fading t := by simp [stress₂]
    have h4 : rate₂ 0 1 1 t = -(fading t / 3) := by
      simp [rate₂]
      ring
    have h5 : past 0 1 1 = 1 := by simp [past]
    have h6 : 0 ≤ fading t / 3 := by linarith
    rw [h3, h4, h5, abs_neg, abs_neg, abs_of_nonneg h1, abs_of_nonneg h6, neg_mul_neg]
    refine ⟨abs_le.2 ⟨?_, ?_⟩, le_rfl, ?_, mul_nonneg h1 ?_⟩ <;> linarith

theorem fading_integral (T : ℝ) : ∫ t in 0..T, 2 / 3 * fading t = 1 - fading T := by
  rw [integral_closed (F := fun t => -fading t)
    (fun t => (fading_deriv t).neg.congr_deriv (by ring)) (by fun_prop), fading_zero]
  ring

/-- The conditions of `Q3` hold in the two bars without a load, and with them those of `Q1`. The
limit is taken at the stress 1/2. The energy at the start is 1/2 in the bars and 1/4 in their
hardening. -/
theorem creepStrain_of_locked {T : ℝ} (hT : 0 < T) :
    1 / 2 * (1 - fading T) ≤ T / 4 + 3 / 4 := by
  have h := creepStrain_le_of_lockedIn (B := bars) (S := fun _ => 1 / 2) (f := fun _ => 1 / 2)
    (α := fun i _ => √(1 / 2) • past 0 1 i) (b := fun _ _ => 0) (m := fun _ => 0)
    (σ := fun i t => stress₂ 0 1 i t • 1) (r := fun i t => rate₂ 0 1 i t • 1)
    (a := fun _ _ => (0 : ℝ) • 1) hT (fun _ => by norm_num) (fun _ => by norm_num)
    (by simpa [load] using run₂ bars_along 0 1 T) (fun _ => continuousOn_const)
    (fun i t _ => hasDerivWithinAt_const t _ _) (fun _ _ _ => by simp)
    (fun i t ht => by
      rw [inner_line bars_along.unit]
      exact (locked_mem ht.1.le i).2.2.2)
    (fun i t ht h1 => ?_) (Continuous.integrableOn_Icc (by fun_prop))
  · have h1 : ∀ t ∈ uIcc 0 T, ∑ i, bars.φ i * (1 / 2 * ‖rate₂ 0 1 i t • (1 : ℝ)‖) =
        1 / 2 * (2 / 3 * fading t) := fun t ht => by
      rw [uIcc_of_le hT.le] at ht
      have h2 := (fading_mem ht.1).1
      have h3 : rate₂ 0 1 0 t = fading t := by simp [rate₂]
      have h4 : rate₂ 0 1 1 t = -(fading t / 3) := by
        simp [rate₂]
        ring
      simp only [Fin.sum_univ_two, norm_line bars_along.unit, bars_along.share]
      rw [h3, h4, abs_neg, abs_of_nonneg h2, abs_of_nonneg (by linarith)]
      ring
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul, fading_integral,
      bars_along.energy] at h
    simp only [bars_along.share, Fin.sum_univ_two, stress₂, past, fading_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith
  · obtain ⟨-, h2, h3, h4⟩ := locked_mem ht.1.le i
    rw [inner_line bars_along.unit, norm_line bars_along.unit, ← abs_of_nonneg h4, abs_mul] at h1
    rw [norm_line bars_along.unit]
    exact h3.trans (lt_of_mul_lt_mul_right h1 (abs_nonneg _)).le

/-- The conditions of `Q9` hold, and with them those of `Q4`: the locked-in history, read at the
time `3 t`, is a history of bars that creep three times as fast. The stress of the first bar at the
time 1 is that of the slower bars at the time 3. -/
theorem faster_bars : ∃ u σ c p a, bars.IsMetalRun id (fun _ => 1 / 2) (fun _ _ => 3 / 2)
    (fun _ => load 0) (fun _ _ => 0) 1 u σ c (fun i t => ![3, 1] i * σ i t) p a ∧
      σ 0 1 = Real.exp (-2) := by
  have h1 := metal₂ bars_along barsD barsW (H := 1 / 2) (R := 3 / 2) (P := 0) (A := 1) (T := 3 * 1)
    fun i t ht => (locked_mem ht.1.le i).1
  have h2 := h1.faster (l := 3) (T := 1) (e := fun _ => 0) three_pos
  have h3 : (fun i t => (3 : ℝ) • rate₂ 0 1 i (3 * t) • (1 : ℝ)) =
      fun i t => ![3, 1] i * (stress₂ 0 1 i (3 * t) • (1 : ℝ)) := by
    funext i t
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp [rate₂, stress₂]
    · simp [rate₂, stress₂]
      ring
  rw [h3] at h2
  refine ⟨_, _, _, _, _, h2, ?_⟩
  norm_num [stress₂, fading]

/-- The conditions of `J8` hold: the work of the unit load on the creep of the two bars is their
displacement, less the elastic one, which is 1. -/
theorem displacement_as_harm {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in 0..T, (1 / 2 * rate₂ 1 (1 / 2) 0 t + 1 / 2 * rate₂ 1 (1 / 2) 1 t) =
      5 / 4 + T / 2 - fading T / 4 - 1 := by
  have h1 : bars.IsHistory (fun _ => load 1) (fun _ _ => 0) T (strain₂ 1 (1 / 2))
      (fun i t => stress₂ 1 (1 / 2) i t • 1) (fun i t => creep₂ 1 (1 / 2) i t • 1)
      fun i t => rate₂ 1 (1 / 2) i t • 1 :=
    { toIsRun := bars_along.run (balance₂ 1 (1 / 2)) (fit₂ 1 (1 / 2)) (creep₂_deriv 1 (1 / 2)) T
      start := fun i => by rw [creep₂_start, zero_smul] }
  have h2 := h1.displacement_eq (P := LinearMap.id) (uP := 1) hT bars_along.unit_load
    bars_along.unit_fit (Continuous.integrableOn_Icc (by fun_prop))
  simp only [bars_along.share, inner_line bars_along.unit, Fin.sum_univ_two, one_mul] at h2
  rw [h2]
  simp only [load, strain₂, inner_zero_right, mul_zero, add_zero, LinearMap.id_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

end Part7.Example
