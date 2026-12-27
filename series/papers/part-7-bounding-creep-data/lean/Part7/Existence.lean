module

public import Part7.Tensor
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Every load gives one creep history

The bounds of this part compare a trial with the true history of a structure. Here it is shown that
this history exists and that there is only one, for a structure of finitely many points in one, two
or three dimensions whose supports hold it, and for creep laws such as Norton's.

| Part | Content |
|---|---|
| R | a history exists, it is the only one, and Norton creep has the properties that this needs |

The proof is the usual one for such equations. The creep law is first cut off at a high stress, so
that the theorem of Picard and Lindelöf gives a history for the whole time. The elastic energy of
the difference to the elastic stresses then shows that the stress never reaches the cut.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology Metric Module
open scoped InnerProductSpace NNReal

namespace Part7

/-! ## A creep law that is cut off at a high stress -/

section cut
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The factor that brings a stress above the size `R` back to that size. -/
noncomputable def cutFactor (R : ℝ) (x : V) : ℝ := R / max R ‖x‖

/-- The stress `x`, brought back to the size `R` if it is larger. -/
noncomputable def cut (R : ℝ) (x : V) : V := cutFactor R x • x

variable {R : ℝ}

omit [NormedSpace ℝ V] in
theorem cutFactor_pos (hR : 0 < R) (x : V) : 0 < cutFactor R x :=
  div_pos hR (hR.trans_le (le_max_left _ _))

omit [NormedSpace ℝ V] in
theorem cutFactor_le_one (hR : 0 < R) (x : V) : cutFactor R x ≤ 1 :=
  (div_le_one (hR.trans_le (le_max_left _ _))).2 (le_max_left _ _)

theorem norm_cut_le (hR : 0 < R) (x : V) : ‖cut R x‖ ≤ R := by
  have h1 : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
  rw [cut, norm_smul, Real.norm_of_nonneg (cutFactor_pos hR x).le, cutFactor, div_mul_eq_mul_div,
    div_le_iff₀ h1]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

theorem cut_eq_self (hR : 0 < R) {x : V} (hx : ‖x‖ ≤ R) : cut R x = x := by
  rw [cut, cutFactor, max_eq_left hx, div_self hR.ne', one_smul]

theorem norm_cut_sub_le (hR : 0 < R) (x y : V) : ‖cut R x - cut R y‖ ≤ 2 * ‖x - y‖ := by
  have hx : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
  have hy : 0 < max R ‖y‖ := hR.trans_le (le_max_left _ _)
  have h1 : cut R x - cut R y = cutFactor R x • (x - y) + (cutFactor R x - cutFactor R y) • y := by
    simp only [cut]
    module
  have h2 : |max R ‖y‖ - max R ‖x‖| ≤ ‖x - y‖ := by
    rw [norm_sub_rev]
    refine (abs_max_sub_max_le_max R ‖y‖ R ‖x‖).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact abs_norm_sub_norm_le y x
  have h3 : cutFactor R x - cutFactor R y =
      cutFactor R x * ((max R ‖y‖ - max R ‖x‖) / max R ‖y‖) := by
    simp only [cutFactor]
    field_simp
  have h4 : |cutFactor R x - cutFactor R y| * ‖y‖ ≤ ‖x - y‖ := by
    rw [h3, abs_mul, abs_of_pos (cutFactor_pos hR x), abs_div, abs_of_pos hy, mul_assoc,
      div_mul_eq_mul_div]
    refine (mul_le_of_le_one_left (by positivity) (cutFactor_le_one hR x)).trans ?_
    rw [div_le_iff₀ hy]
    exact mul_le_mul h2 (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)
  calc ‖cut R x - cut R y‖ ≤ ‖cutFactor R x • (x - y)‖ + ‖(cutFactor R x - cutFactor R y) • y‖ := by
        rw [h1]
        exact norm_add_le _ _
    _ = cutFactor R x * ‖x - y‖ + |cutFactor R x - cutFactor R y| * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (cutFactor_pos hR x).le, Real.norm_eq_abs]
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (cutFactor_le_one hR x) (norm_nonneg _)) h4
    _ = 2 * ‖x - y‖ := by ring

theorem continuous_cut (hR : 0 < R) : Continuous (cut R : V → V) :=
  (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using norm_cut_sub_le hR x y).continuous

/-- A creep law under which more stress never means less creep still slows down at most by what it
does at a lower stress `z`, when it is cut off. -/
theorem neg_inner_cut_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {R C : ℝ}
    {f : W → W} (hR : 0 < R) (hf : ∀ x y, 0 ≤ ⟪f x - f y, x - y⟫_ℝ) {z x : W}
    (hC : ∀ y : W, ‖y‖ ≤ ‖z‖ → ‖f y‖ ≤ C) : -⟪x, f (cut R (z + x))⟫_ℝ ≤ C * ‖x‖ := by
  set a := cutFactor R (z + x) with ha
  have ha0 : 0 < a := cutFactor_pos hR _
  have h1 := hf (a • (z + x)) (a • z)
  have h2 : a • (z + x) - a • z = a • x := by module
  rw [h2, real_inner_smul_right, inner_sub_left] at h1
  have h3 : 0 ≤ ⟪f (a • (z + x)), x⟫_ℝ - ⟪f (a • z), x⟫_ℝ := nonneg_of_mul_nonneg_right h1 ha0
  have h4 : ‖f (a • z)‖ ≤ C := hC _ (by
    rw [norm_smul, Real.norm_of_nonneg ha0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutFactor_le_one hR _))
  have h5 := (abs_le.1 (abs_real_inner_le_norm (f (a • z)) x)).1
  have h6 := mul_le_mul_of_nonneg_right h4 (norm_nonneg x)
  rw [real_inner_comm, cut, ← ha]
  linarith

end cut

/-- A differential equation whose right side is bounded and Lipschitz has a solution for the whole
time. -/
theorem exists_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → E → E} {T : ℝ} {K L : ℝ≥0} (hT : 0 ≤ T) (hlip : ∀ t ∈ Icc 0 T, LipschitzWith K (g t))
    (hcont : ∀ x, ContinuousOn (fun t => g t x) (Icc 0 T))
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, ‖g t x‖ ≤ L) :
    ∃ c : ℝ → E, c 0 = 0 ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt c (g t (c t)) (Icc 0 T) t := by
  have h1 : IsPicardLindelof g (⟨0, left_mem_Icc.2 hT⟩ : Icc 0 T) (0 : E) (L * ⟨T, hT⟩) 0 L K :=
    { lipschitzOnWith := fun t ht => (hlip t ht).lipschitzOnWith
      continuousOn := fun x _ => hcont x
      norm_le := fun t ht x _ => hbound t ht x
      mul_max_le := by
        simp only [sub_zero, max_eq_left hT, sub_self, NNReal.coe_zero]
        exact le_rfl }
  exact h1.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Two strains with the same start and the same rates are the same. -/
theorem eq_of_same_rate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {T : ℝ} {c c' r : ℝ → V} (hc : ContinuousOn c (Icc 0 T)) (hc' : ContinuousOn c' (Icc 0 T))
    (hr : ∀ t ∈ Ioo 0 T, HasDerivWithinAt c (r t) (Ioi t) t)
    (hr' : ∀ t ∈ Ioo 0 T, HasDerivWithinAt c' (r t) (Ioi t) t) (h0 : c' 0 = c 0) :
    ∀ t ∈ Icc 0 T, c' t = c t := fun t ht => by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    ((hc'.sub hc).mono (Icc_subset_Icc_right ht.2)) (f' := fun _ => 0)
    (fun z hz => ((hr' z ⟨hz.1, hz.2.trans_le ht.2⟩).sub
      (hr z ⟨hz.1, hz.2.trans_le ht.2⟩)).congr_deriv (sub_self _)) (by simp)
  simp only [intervalIntegral.integral_zero, Pi.sub_apply, h0, sub_self, sub_zero] at h1
  exact sub_eq_zero.1 h1.symm

section
variable {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- In a supported structure the stresses depend linearly on the load and on the strains that the
points have on their own. -/
theorem Solid.exists_solver (B : Solid ι U V) (hB : ∀ u, (∀ i, B.Y i u = 0) → u = 0) :
    ∃ (A : (U →ₗ[ℝ] ℝ) →ₗ[ℝ] ι → V) (R : (ι → V) →ₗ[ℝ] ι → V), ∀ Q e,
      B.Balances (A Q + R e) Q ∧ ∃ u, ∀ i, B.S i ((A Q + R e) i) + e i = B.Y i u := by
  let F : (ι → V) × U →ₗ[ℝ] (U →ₗ[ℝ] ℝ) × (ι → V) :=
    { toFun := fun p => (∑ i, B.φ i • (innerₛₗ ℝ (p.1 i)).comp (B.Y i),
        fun i => B.Y i p.2 - B.S i (p.1 i))
      map_add' := fun p q => by
        ext i
        · simp [LinearMap.sum_apply, mul_add, Finset.sum_add_distrib]
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
          abel
      map_smul' := fun a p => by
        ext i
        · simp [LinearMap.sum_apply, Finset.mul_sum, mul_left_comm]
        · simp [smul_sub] }
  have hF : ∀ p v, (F p).1 v = ∑ i, B.φ i * ⟪p.1 i, B.Y i v⟫_ℝ := fun p v => by
    simp [F, LinearMap.sum_apply]
  have hsurj : Function.Surjective F := fun ⟨Q, e⟩ => by
    obtain ⟨σ, u, h1, h2⟩ := B.exists_state hB Q e
    refine ⟨(σ, u), Prod.ext (LinearMap.ext fun v => ?_) (funext fun i => ?_)⟩
    · rw [hF]
      exact h1 v
    · change B.Y i u - B.S i (σ i) = e i
      rw [← h2]
      abel
  have hrank : finrank ℝ ((ι → V) × U) = finrank ℝ ((U →ₗ[ℝ] ℝ) × (ι → V)) := by
    have h1 : finrank ℝ (U →ₗ[ℝ] ℝ) = finrank ℝ U := Subspace.dual_finrank_eq (K := ℝ) (V := U)
    rw [finrank_prod, finrank_prod, h1, add_comm]
  let F' := LinearEquiv.ofBijective F
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hsurj, hsurj⟩
  let G := F'.symm
  have hG : ∀ p, F (G p) = p := fun p => F'.apply_symm_apply p
  refine ⟨LinearMap.fst ℝ _ _ ∘ₗ G.toLinearMap ∘ₗ LinearMap.inl ℝ _ _,
    LinearMap.fst ℝ _ _ ∘ₗ G.toLinearMap ∘ₗ LinearMap.inr ℝ _ _, fun Q e => ?_⟩
  have h1 : (G (Q, 0)).1 + (G (0, e)).1 = (G (Q, e)).1 := by
    rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  change B.Balances ((G (Q, 0)).1 + (G (0, e)).1) Q ∧
    ∃ u, ∀ i, B.S i (((G (Q, 0)).1 + (G (0, e)).1) i) + e i = B.Y i u
  rw [h1]
  refine ⟨fun v => ?_, (G (Q, e)).2, fun i => ?_⟩
  · rw [← hF, hG]
  · have h2 := congrFun (congrArg Prod.snd (hG (Q, e))) i
    change B.Y i (G (Q, e)).2 - B.S i ((G (Q, e)).1 i) = e i at h2
    rw [← h2]
    abel

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
/-- The elastic energy that the stresses `ρ` without a load share with those of the strains `e'` is
minus the work of `ρ` on `e'`. -/
theorem Solid.residual_work (B : Solid ι U V) {ρ ρ' e' : ι → V} {w' : U} (h : B.Balances ρ 0)
    (hw' : ∀ i, B.S i (ρ' i) + e' i = B.Y i w') :
    ∑ i, B.φ i * ⟪B.S i (ρ i), ρ' i⟫_ℝ = -∑ i, B.φ i * ⟪ρ i, e' i⟫_ℝ := by
  have h1 := h w'
  simp only [← hw', inner_add_right, mul_add, Finset.sum_add_distrib, LinearMap.zero_apply] at h1
  simp only [B.symm]
  linarith

omit [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
/-- The energy limits the stress of every point. -/
theorem Solid.norm_le_of_energy [AddCommGroup U] [Module ℝ U] (B : Solid ι U V) {x : ι → V} {v : ℝ}
    (hv : 0 ≤ v) (h : B.energy x ≤ v ^ 2) (i : ι) : ‖x i‖ ≤ (1 + 2 / (B.φ i * B.s i)) * v := by
  have h1 : 0 < B.φ i * B.s i := mul_pos (B.φ_pos i) (B.s_pos i)
  have h2 : 0 < 2 / (B.φ i * B.s i) := div_pos two_pos h1
  have h3 : B.φ i * B.s i * ‖x i‖ ^ 2 ≤ 2 * v ^ 2 := by
    have h4 : ∀ j, 0 ≤ B.φ j * ⟪B.S j (x j), x j⟫_ℝ := fun j => mul_nonneg (B.φ_pos j).le
      ((mul_nonneg (B.s_pos j).le (sq_nonneg _)).trans (B.coercive j _))
    have h5 := Finset.single_le_sum (fun j _ => h4 j) (Finset.mem_univ i)
    have h6 := mul_le_mul_of_nonneg_left (B.coercive i (x i)) (B.φ_pos i).le
    simp only [Solid.energy] at h
    linarith
  have h4 : ‖x i‖ ^ 2 ≤ 2 / (B.φ i * B.s i) * v ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    linarith
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h4.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- **R1 (every load gives a creep history).** The structure has finitely many points, in one, two
or three dimensions, and its supports hold it. The load `Q` and the mismatch strain `m` are
continuous in time. The creep rate `f i t σ` of point `i` is continuous in time and stress, more
stress never means less creep, and on every bounded set of stresses it is Lipschitz: the law of
Norton with an exponent of at least 1 is an example (`R3`). It may change with time. Then the
structure has a creep history for the whole time. -/
theorem Solid.exists_history (B : Solid ι U V) (hB : ∀ u, (∀ i, B.Y i u = 0) → u = 0) {T : ℝ}
    (hT : 0 ≤ T) {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V} {f : ι → ℝ → V → V}
    (hQ : ∀ v, ContinuousOn (fun t => Q t v) (Icc 0 T)) (hm : ∀ i, ContinuousOn (m i) (Icc 0 T))
    (hf : ∀ i, ContinuousOn (fun p : ℝ × V => f i p.1 p.2) (Icc 0 T ×ˢ univ))
    (hlip : ∀ i R, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K (f i t) (closedBall 0 R))
    (hmono : ∀ i, ∀ t ∈ Icc 0 T, ∀ x y, 0 ≤ ⟪f i t x - f i t y, x - y⟫_ℝ) :
    ∃ u σ c, B.IsHistory Q m T u σ c fun i t => f i t (σ i t) := by
  obtain ⟨A, R, hAR⟩ := B.exists_solver hB
  -- the elastic stresses, which are continuous in time and so bounded
  let z : ι → ℝ → V := fun i t => (A (Q t) + R fun i => m i t) i
  have hz : ∀ i, ContinuousOn (z i) (Icc 0 T) := by
    let b := finBasis ℝ U
    have h1 : ∀ t, A (Q t) = ∑ k, Q t (b k) • A (b.coord k) := fun t => by
      conv_lhs => rw [← b.sum_dual_apply_smul_coord (Q t)]
      simp only [map_sum, map_smul]
    have h2 : ContinuousOn (fun t => A (Q t) + R fun i => m i t) (Icc 0 T) := by
      simp only [h1]
      refine (continuousOn_finsetSum _ fun k _ => (hQ (b k)).smul continuousOn_const).add ?_
      exact R.continuous_of_finiteDimensional.comp_continuousOn (continuousOn_pi.2 hm)
    exact fun i => (continuous_apply i).comp_continuousOn h2
  have hz' : ∀ i, ∃ C, ∀ t ∈ Icc 0 T, ‖z i t‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (hz i)
  choose Z hZ using hz'
  -- the creep rates at the elastic stresses and below them
  have hcomp : ∀ i C, ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x : V, ‖x‖ ≤ C → ‖f i t x‖ ≤ M := fun i C => by
    have h1 : IsCompact (Icc 0 T ×ˢ closedBall (0 : V) C) :=
      isCompact_Icc.prod (isCompact_closedBall 0 C)
    obtain ⟨M, hM⟩ := h1.exists_bound_of_continuousOn
      ((hf i).mono (prod_mono_right (subset_univ _)))
    exact ⟨max M 0, le_max_right _ _, fun t ht x hx =>
      (hM (t, x) ⟨ht, by simpa using hx⟩).trans (le_max_left _ _)⟩
  -- the highest stress `C` that the structure can reach, and the law cut off there
  choose M hM₀ hM using fun i => hcomp i (Z i)
  let q : ι → ℝ := fun i => 1 + 2 / (B.φ i * B.s i)
  have hq : ∀ i, 0 < q i := fun i =>
    add_pos one_pos (div_pos two_pos (mul_pos (B.φ_pos i) (B.s_pos i)))
  let κ := ∑ i, B.φ i * (M i * q i) + 1
  have hκ : 0 < κ := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ =>
    mul_nonneg (B.φ_pos i).le (mul_nonneg (hM₀ i) (hq i).le)) one_pos
  let C := ∑ i, (|Z i| + q i * (κ * T + 1)) + 1
  have hterm : ∀ i, 0 ≤ |Z i| + q i * (κ * T + 1) := fun i =>
    add_nonneg (abs_nonneg _) (mul_nonneg (hq i).le (by positivity))
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hterm i) one_pos
  let g : ℝ → (ι → V) → ι → V := fun t c i => f i t (cut C (z i t + R c i))
  obtain ⟨c, hc₀, hc⟩ : ∃ c : ℝ → ι → V, c 0 = 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt c (g t (c t)) (Icc 0 T) t := by
    choose K hK using fun i => hlip i C
    choose L hL₀ hL using fun i => hcomp i C
    have hR : ∀ e e' i, ‖R e i - R e' i‖ ≤ ‖R.toContinuousLinearMap‖ * ‖e - e'‖ := fun e e' i => by
      have h1 := (norm_le_pi_norm (R (e - e')) i).trans (R.toContinuousLinearMap.le_opNorm (e - e'))
      rwa [map_sub] at h1
    refine exists_solution (K := (∑ i, K i) * (2 * ‖R.toContinuousLinearMap‖₊))
      (L := ⟨∑ i, L i, Finset.sum_nonneg fun i _ => hL₀ i⟩) hT
      (fun t ht => LipschitzWith.of_dist_le_mul fun e e' => ?_)
      (fun e => continuousOn_pi.2 fun i => ?_) fun t ht e => ?_
    · simp only [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have h1 := (hK i t ht).dist_le_mul _ (by simpa using norm_cut_le hC (z i t + R e i)) _
        (by simpa using norm_cut_le hC (z i t + R e' i))
      simp only [dist_eq_norm] at h1
      have h2 := norm_cut_sub_le hC (z i t + R e i) (z i t + R e' i)
      rw [add_sub_add_left_eq_sub] at h2
      have h3 : (K i : ℝ) ≤ ∑ i, (K i : ℝ) :=
        Finset.single_le_sum (fun j _ => (K j).coe_nonneg) (Finset.mem_univ i)
      push_cast
      calc _ ≤ (K i : ℝ) * ‖cut C (z i t + R e i) - cut C (z i t + R e' i)‖ := h1
        _ ≤ (∑ i, (K i : ℝ)) * (2 * (‖R.toContinuousLinearMap‖ * ‖e - e'‖)) :=
          mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left (hR e e' i) zero_le_two))
            (norm_nonneg _) (Finset.sum_nonneg fun j _ => (K j).coe_nonneg)
        _ = _ := by ring
    · exact (hf i).comp (continuousOn_id.prodMk
        ((continuous_cut hC).comp_continuousOn ((hz i).add continuousOn_const)))
          fun t ht => ⟨ht, mem_univ _⟩
    · refine (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).2 fun i => ?_
      exact (hL i t ht _ (norm_cut_le hC _)).trans
        (Finset.single_le_sum (fun j _ => hL₀ j) (Finset.mem_univ i))
  -- the stresses `R (c t)` that the creep strains add, and their elastic energy
  have hres : ∀ e, B.Balances (R e) 0 ∧ ∃ w, ∀ i, B.S i (R e i) + e i = B.Y i w := fun e => by
    simpa using hAR 0 e
  have hx : ∀ t ∈ Icc 0 T, ∀ i,
      HasDerivWithinAt (fun t => R (c t) i) (R (g t (c t)) i) (Icc 0 T) t := fun t ht =>
    hasDerivWithinAt_pi.1 ((R.toContinuousLinearMap.hasFDerivAt).comp_hasDerivWithinAt t (hc t ht))
  have hW : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => B.energy (R (c t)))
      (-∑ i, B.φ i * ⟪R (c t) i, g t (c t) i⟫_ℝ) (Icc 0 T) t := fun t ht => by
    obtain ⟨w, hw⟩ := (hres (g t (c t))).2
    rw [← B.residual_work (hres (c t)).1 hw]
    have h1 : HasDerivWithinAt (fun t => ∑ i, B.φ i * ⟪B.S i (R (c t) i), R (c t) i⟫_ℝ)
        (∑ i, B.φ i * (⟪B.S i (R (c t) i), R (g t (c t)) i⟫_ℝ +
          ⟪B.S i (R (g t (c t)) i), R (c t) i⟫_ℝ)) (Icc 0 T) t :=
      HasDerivWithinAt.fun_sum fun i _ => ((((B.S i).toContinuousLinearMap.hasFDerivAt
        ).comp_hasDerivWithinAt t (hx t ht i)).inner ℝ (hx t ht i)).const_mul _
    refine (h1.div_const 2).congr_deriv ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [B.symm i (R (g t (c t)) i), real_inner_comm (B.S i (R (c t) i))]
    ring
  -- it stays below a curve that does not depend on where the law was cut
  have hbound : ∀ t ∈ Icc 0 T, B.energy (R (c t)) ≤ (κ * t + 1) ^ 2 := by
    refine image_le_of_deriv_right_lt_deriv_boundary' (B' := fun t => 2 * (κ * t + 1) * κ)
      (fun t ht => (hW t ht).continuousWithinAt) (fun t ht => ((hW t (Ico_subset_Icc_self ht)
        ).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))) ?_ (by fun_prop) (fun t _ => ?_)
      fun t ht heq => ?_
    · simp [hc₀, Solid.energy]
    · have h1 : HasDerivAt (fun t : ℝ => κ * t + 1) κ t := by
        simpa using ((hasDerivAt_id t).const_mul κ).add_const 1
      exact ((h1.pow 2).congr_deriv (by ring)).hasDerivWithinAt
    · have htI := Ico_subset_Icc_self ht
      have hv : 0 < κ * t + 1 := by nlinarith [ht.1]
      have h1 : ∀ i, -(B.φ i * ⟪R (c t) i, g t (c t) i⟫_ℝ) ≤
          B.φ i * (M i * q i) * (κ * t + 1) := fun i => by
        have h2 := neg_inner_cut_le hC (hmono i t htI) (z := z i t) (x := R (c t) i) (C := M i)
          fun y hy => hM i t htI y (hy.trans (hZ i t htI))
        have h3 := h2.trans (mul_le_mul_of_nonneg_left
          (B.norm_le_of_energy hv.le heq.le i) (hM₀ i))
        have h4 := mul_le_mul_of_nonneg_left h3 (B.φ_pos i).le
        linarith
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      rw [← Finset.sum_mul, Finset.sum_neg_distrib] at h2
      have h3 : (∑ i, B.φ i * (M i * q i)) * (κ * t + 1) < κ * (κ * t + 1) :=
        mul_lt_mul_of_pos_right (lt_add_one _) hv
      nlinarith [mul_pos hκ hv]
  -- so the law was never cut, and the solution is a history
  have hself : ∀ t ∈ Icc 0 T, ∀ i, cut C (z i t + R (c t) i) = z i t + R (c t) i := fun t ht i => by
    refine cut_eq_self hC ?_
    have h1 := B.norm_le_of_energy (by nlinarith [ht.1]) (hbound t ht) i
    have h2 : q i * (κ * t + 1) ≤ q i * (κ * T + 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith [ht.2]) (hq i).le
    have h3 := Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
    have h4 := (hZ i t ht).trans (le_abs_self _)
    have h5 := norm_add_le (z i t) (R (c t) i)
    simp only [C, q] at h2 h3 ⊢
    linarith
  have hstate : ∀ t, ∃ u, ∀ i, B.S i (z i t + R (c t) i) + c t i + m i t = B.Y i u := fun t => by
    obtain ⟨u, hu⟩ := (hAR (Q t) ((fun i => m i t) + c t)).2
    refine ⟨u, fun i => ?_⟩
    rw [← hu i, map_add R]
    simp only [z, Pi.add_apply, add_assoc]
    rw [add_comm (c t i)]
  choose u hu using hstate
  refine ⟨u, fun i t => z i t + R (c t) i, fun i t => c t i,
    { equil := fun t _ => ?_
      compat := fun i t _ => hu t i
      cont := fun i t ht => (continuous_apply i).continuousAt.comp_continuousWithinAt
        (hc t ht).continuousWithinAt
      rate := fun i t ht => ?_
      start := fun i => by rw [hc₀]; rfl }⟩
  · have h1 := (hAR (Q t) ((fun i => m i t) + c t)).1
    rw [map_add R, ← add_assoc] at h1
    exact h1
  · have h1 := hasDerivWithinAt_pi.1 (hc t (Ioo_subset_Icc_self ht)) i
    simp only [g, hself t (Ioo_subset_Icc_self ht)] at h1
    exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨ht.1.le, ht.2⟩)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
/-- Two runs of one structure under the same load, from the same start, have the same stress if at
no point the difference of the stresses does work on the difference of the rates. -/
theorem Solid.IsRun.stress_unique {B : Solid ι U V} {T : ℝ} {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V}
    {u u' : ℝ → U} {σ σ' c c' r r' : ι → ℝ → V} (h : B.IsRun Q m T u σ c r)
    (h' : B.IsRun Q m T u' σ' c' r') (h0 : ∀ i, c' i 0 = c i 0)
    (hwork : ∀ i, ∀ t ∈ Ioo 0 T, ⟪σ' i t - σ i t, r i t - r' i t⟫_ℝ ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ i, σ' i t = σ i t := by
  have hbal : ∀ t ∈ Icc 0 T, B.Balances (fun i => σ' i t - σ i t) ((0 : ℝ) • 0) := fun t ht v => by
    have h1 := h.equil t ht v
    have h2 := h'.equil t ht v
    simp only [inner_sub_left, mul_sub, Finset.sum_sub_distrib, h1, h2]
    simp
  have hfit : ∀ i, ∀ t ∈ Icc 0 T,
      B.S i (σ' i t - σ i t) + (c' i t - c i t) = B.Y i (u' t - u t) := fun i t ht => by
    rw [map_sub, map_sub, ← h.compat i t ht, ← h'.compat i t ht]
    abel
  -- the energy of the difference starts at zero and never grows
  intro t ht i
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 := B.energy_growth_le (G := fun _ => 0) ht.1 (fun z hz => hbal z (hsub hz))
    (fun i z hz => hfit i z (hsub hz)) (fun i => ((h'.cont i).sub (h.cont i)).mono hsub)
    (fun i z hz => (h'.rate i z ⟨hz.1, hz.2.trans_le ht.2⟩).sub
      (h.rate i z ⟨hz.1, hz.2.trans_le ht.2⟩))
    (fun z hz => Finset.sum_nonpos fun i _ => by
      rw [neg_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (B.φ_pos i).le (hwork i z ⟨hz.1, hz.2.trans_le ht.2⟩))
    MeasureTheory.integrableOn_zero
  have h2 : ∀ i, σ' i 0 - σ i 0 = 0 := fun i => by
    have h4 : ∀ j, B.S j (σ' j 0 - σ j 0) = B.Y j (u' 0 - u 0) := fun j => by
      simpa [h0] using hfit j 0 h0T
    have h5 := B.stress_sub_le (P := 0) (k := 0) (x := fun _ => 0) (e := fun _ => 0)
      (e' := fun _ => 0) (v := 0) (fun v => by simp) (hbal 0 h0T) (by simp)
      (fun j => by rw [add_zero, h4 j]) i
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Finset.sum_const_zero] at h5
    have h6 := nonpos_of_mul_nonpos_right h5 (mul_pos (B.φ_pos i) (B.s_pos i))
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _)))
  have h3 : B.energy (fun i => σ' i 0 - σ i 0) = 0 := by simp [Solid.energy, h2]
  rw [h3] at h1
  have h4 := B.norm_le_of_energy (v := 0) (x := fun i => σ' i t - σ i t) le_rfl
    (by simpa using h1) i
  rw [mul_zero] at h4
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)

omit [FiniteDimensional ℝ U] in
/-- **R2 (there is only one).** Two histories of one structure under the same load and mismatch
strain, with the same creep law, in which more stress never means less creep, have the same stress
and the same creep strain at every instant. -/
theorem Solid.IsHistory.unique {B : Solid ι U V} {T : ℝ} {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → V}
    {f : ι → ℝ → V → V} {u u' : ℝ → U} {σ σ' c c' : ι → ℝ → V}
    (hmono : ∀ i, ∀ t ∈ Ioo 0 T, ∀ x y, 0 ≤ ⟪f i t x - f i t y, x - y⟫_ℝ)
    (h : B.IsHistory Q m T u σ c fun i t => f i t (σ i t))
    (h' : B.IsHistory Q m T u' σ' c' fun i t => f i t (σ' i t)) :
    ∀ t ∈ Icc 0 T, ∀ i, σ' i t = σ i t ∧ c' i t = c i t := by
  have hσ := h.toIsRun.stress_unique h'.toIsRun (fun i => by rw [h.start, h'.start])
    fun i t ht => by
      have h1 := hmono i t ht (σ' i t) (σ i t)
      rw [real_inner_comm, ← neg_sub (f i t (σ i t)), inner_neg_right] at h1
      linarith
  exact fun t ht i => ⟨hσ t ht i, eq_of_same_rate (h.cont i) (h'.cont i) (h.rate i)
    (fun z hz => by
      rw [← hσ z (Ioo_subset_Icc_self hz) i]
      exact h'.rate i z hz) (by rw [h.start, h'.start]) t ht⟩

end

/-! ## Norton creep -/

section norton
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {A n : ℝ}

/-- **A power law.** The rate has the direction of `x`, and `A` times its size to the power `n` as
its size. -/
noncomputable def powerLaw (A n : ℝ) (x : W) : W := (A * ‖x‖ ^ (n - 1)) • x

theorem continuous_powerLaw (hn : 1 ≤ n) : Continuous (powerLaw A n : W → W) :=
  (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr (by linarith))).smul
    continuous_id

/-- More stress never means less creep. -/
theorem powerLaw_monotone (hA : 0 ≤ A) (hn : 1 ≤ n) (x y : W) :
    0 ≤ ⟪powerLaw A n x - powerLaw A n y, x - y⟫_ℝ := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a ^ (n - 1) * a ≤ b ^ (n - 1) * b := fun a b ha hab =>
    mul_le_mul (Real.rpow_le_rpow ha hab (by linarith)) hab ha (Real.rpow_nonneg (ha.trans hab) _)
  have h2 : 0 ≤ (‖x‖ ^ (n - 1) * ‖x‖ - ‖y‖ ^ (n - 1) * ‖y‖) * (‖x‖ - ‖y‖) := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (h1 _ _ (norm_nonneg _) h))
        (sub_nonpos.2 h)
    · exact mul_nonneg (sub_nonneg.2 (h1 _ _ (norm_nonneg _) h)) (sub_nonneg.2 h)
  have h3 := mul_le_mul_of_nonneg_left (real_inner_le_norm x y)
    (add_nonneg (Real.rpow_nonneg (norm_nonneg x) (n - 1))
      (Real.rpow_nonneg (norm_nonneg y) (n - 1)))
  have h4 : ⟪powerLaw A n x - powerLaw A n y, x - y⟫_ℝ = A * (‖x‖ ^ (n - 1) * ‖x‖ ^ 2 +
      ‖y‖ ^ (n - 1) * ‖y‖ ^ 2 - (‖x‖ ^ (n - 1) + ‖y‖ ^ (n - 1)) * ⟪x, y⟫_ℝ) := by
    simp only [powerLaw, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring
  rw [h4]
  exact mul_nonneg hA (by linarith)

/-- A power falls no faster than its base, or `p` times as fast. -/
theorem rpow_sub_mul_le {p a b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (hab : b ≤ a) :
    (a ^ p - b ^ p) * b ≤ max 1 p * a ^ p * (a - b) := by
  rcases (hb.trans hab).eq_or_lt with ha | ha
  · obtain rfl : b = 0 := le_antisymm (ha ▸ hab) hb
    simp [← ha]
  have h1 : b = a * (b / a) := by field_simp
  have h2 : b / a ∈ Icc 0 1 := ⟨div_nonneg hb ha.le, (div_le_one ha).2 hab⟩
  set q := b / a
  have h3 : 1 - q ^ p ≤ max 1 p * (1 - q) := by
    rcases le_total 1 p with h | h
    · have h4 := one_add_mul_self_le_rpow_one_add (s := q - 1) (by linarith [h2.1]) h
      rw [add_sub_cancel] at h4
      rw [max_eq_right h]
      linarith
    · have h4 := Real.self_le_rpow_of_le_one h2.1 h2.2 h
      rw [max_eq_left h]
      linarith
  have h4 : 0 ≤ 1 - q ^ p := sub_nonneg.2 (Real.rpow_le_one h2.1 h2.2 hp)
  have h5 : (1 - q ^ p) * q ≤ max 1 p * (1 - q) := (mul_le_of_le_one_right h4 h2.2).trans h3
  rw [h1, Real.mul_rpow ha.le h2.1]
  calc _ = a ^ p * a * ((1 - q ^ p) * q) := by ring
    _ ≤ a ^ p * a * (max 1 p * (1 - q)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- A power law is Lipschitz on every bounded set of stresses. -/
theorem powerLaw_lipschitz (hA : 0 ≤ A) (hn : 1 ≤ n) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (powerLaw A n : W → W) (closedBall 0 R) := by
  have hp : 0 ≤ n - 1 := by linarith
  refine ⟨(A * ((1 + max 1 (n - 1)) * |R| ^ (n - 1))).toNNReal,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [mem_closedBall_zero_iff] at hx hy
  -- let `y` be the smaller stress
  wlog h : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this y hy x hx (le_of_not_ge h)
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  have h1 : powerLaw A n x - powerLaw A n y =
      A • (‖x‖ ^ (n - 1) • (x - y) + (‖x‖ ^ (n - 1) - ‖y‖ ^ (n - 1)) • y) := by
    simp only [powerLaw]
    module
  have h2 : ‖x‖ ^ (n - 1) ≤ |R| ^ (n - 1) :=
    Real.rpow_le_rpow (norm_nonneg _) (hx.trans (le_abs_self _)) hp
  have h3 := rpow_sub_mul_le hp (norm_nonneg y) h
  have h4 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  have h5 : 0 ≤ ‖x‖ ^ (n - 1) := Real.rpow_nonneg (norm_nonneg _) _
  have h6 : 0 ≤ max 1 (n - 1) := zero_le_one.trans (le_max_left _ _)
  rw [h1, norm_smul, Real.norm_of_nonneg hA, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hA
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h5, Real.norm_of_nonneg
    (sub_nonneg.2 (Real.rpow_le_rpow (norm_nonneg _) h hp))]
  calc _ ≤ ‖x‖ ^ (n - 1) * ‖x - y‖ + max 1 (n - 1) * ‖x‖ ^ (n - 1) * ‖x - y‖ :=
        add_le_add_right (h3.trans (mul_le_mul_of_nonneg_left h4 (mul_nonneg h6 h5))) _
    _ = (1 + max 1 (n - 1)) * ‖x‖ ^ (n - 1) * ‖x - y‖ := by ring
    _ ≤ (1 + max 1 (n - 1)) * |R| ^ (n - 1) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith)) (norm_nonneg _)

end norton

/-- **Norton creep of a von Mises material.** The creep rate has the direction of the deviator of
the stress, and `A` times its size to the power `n` as its size. -/
noncomputable def Tensor.norton (A n : ℝ) (σ : Tensor 3) : Tensor 3 := powerLaw A n (dev σ)

open Tensor in
/-- **R3 (Norton creep has one history in any mesh).** Take a mesh of any elements in three
dimensions, with Hooke's law and supports that hold it, a load and a mismatch strain that are
continuous in time, and Norton creep of a von Mises material whose rate `A i t ≥ 0` is continuous in
time and whose exponent `n i` is at least 1. Then there is a creep history, and its stresses and
creep strains are the only ones. -/
theorem mesh_exists_history {ι U : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] {φ E ν : ι → ℝ} {Y : ι → U →ₗ[ℝ] Tensor 3}
    (hφ : ∀ i, 0 < φ i) (hE : ∀ i, 0 < E i) (hν : ∀ i, -1 < ν i)
    (hd : ∀ i, ((3 : ℕ) - 1 : ℝ) * ν i < 1) (hY : ∀ u, (∀ i, Y i u = 0) → u = 0) {T : ℝ}
    (hT : 0 ≤ T) {Q : ℝ → U →ₗ[ℝ] ℝ} {m : ι → ℝ → Tensor 3} {A : ι → ℝ → ℝ} {n : ι → ℝ}
    (hQ : ∀ v, ContinuousOn (fun t => Q t v) (Icc 0 T)) (hm : ∀ i, ContinuousOn (m i) (Icc 0 T))
    (hA : ∀ i, ContinuousOn (A i) (Icc 0 T)) (hA₀ : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ A i t)
    (hn : ∀ i, 1 ≤ n i) :
    ∃ u σ c, (mesh φ E ν Y hφ hE hν hd).IsHistory Q m T u σ c
        (fun i t => norton (A i t) (n i) (σ i t)) ∧
      ∀ u' σ' c', (mesh φ E ν Y hφ hE hν hd).IsHistory Q m T u' σ' c'
        (fun i t => norton (A i t) (n i) (σ' i t)) →
        ∀ t ∈ Icc 0 T, ∀ i, σ' i t = σ i t ∧ c' i t = c i t := by
  have hdev : Continuous (dev : Tensor 3 → Tensor 3) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← dev_sub, NNReal.coe_one, one_mul]
      exact norm_dev_le _).continuous
  have hmono : ∀ i, ∀ t ∈ Icc 0 T, ∀ x y : Tensor 3,
      0 ≤ ⟪norton (A i t) (n i) x - norton (A i t) (n i) y, x - y⟫_ℝ := fun i t ht x y => by
    have h1 : trace (norton (A i t) (n i) x - norton (A i t) (n i) y) = 0 := by
      simp only [norton, powerLaw, map_sub, map_smul, trace_dev, smul_zero, sub_self]
    rw [real_inner_comm, ← inner_dev h1, dev_sub, real_inner_comm]
    exact powerLaw_monotone (hA₀ i t ht) (hn i) _ _
  have hcont : ∀ i, ContinuousOn (fun p : ℝ × Tensor 3 => norton (A i p.1) (n i) p.2)
      (Icc 0 T ×ˢ univ) := fun i => by
    have h1 : ContinuousOn (fun p : ℝ × Tensor 3 => A i p.1) (Icc 0 T ×ˢ univ) :=
      (hA i).comp continuousOn_fst fun p hp => hp.1
    have h2 := ((continuous_powerLaw (A := 1) (hn i)).comp (hdev.comp continuous_snd)).continuousOn
      (s := (Icc 0 T ×ˢ univ : Set (ℝ × Tensor 3)))
    refine (h1.smul h2).congr fun p _ => ?_
    change _ = A i p.1 • powerLaw 1 (n i) (dev p.2)
    simp only [norton, powerLaw, one_mul, smul_smul]
  have hlip : ∀ i R, ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T,
      LipschitzOnWith K (norton (A i t) (n i)) (closedBall 0 R) := fun i R => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA i)
    obtain ⟨K, hK⟩ := powerLaw_lipschitz (W := Tensor 3) zero_le_one (hn i) R
    refine ⟨M.toNNReal * K, fun t ht => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    have h1 : ∀ x : Tensor 3, norton (A i t) (n i) x = A i t • powerLaw 1 (n i) (dev x) :=
      fun x => by simp only [norton, powerLaw, one_mul, smul_smul]
    have h2 := hK.dist_le_mul (dev x) (by
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact (norm_dev_le x).trans hx) (dev y) (by
      rw [mem_closedBall_zero_iff] at hy ⊢
      exact (norm_dev_le y).trans hy)
    have h3 : dist (dev x) (dev y) ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm, ← dev_sub]
      exact norm_dev_le _
    have h4 := (hM t ht).trans (Real.le_coe_toNNReal M)
    rw [h1, h1, dist_smul₀, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul h4 (h2.trans (mul_le_mul_of_nonneg_left h3 K.coe_nonneg)) dist_nonneg
      M.toNNReal.coe_nonneg
  obtain ⟨u, σ, c, h⟩ := (mesh φ E ν Y hφ hE hν hd).exists_history hY hT hQ hm
    (f := fun i t => norton (A i t) (n i)) hcont hlip hmono
  exact ⟨u, σ, c, h, fun u' σ' c' h' => h.unique (f := fun i t => norton (A i t) (n i))
    (fun i t ht => hmono i t (Ioo_subset_Icc_self ht)) h'⟩

end Part7
