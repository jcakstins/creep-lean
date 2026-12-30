import Part7.Example

/-!
# One cast in the scatter band: a step that the article on the use of the bounds adds

A material in the band may creep at a rate that varies within the component. One cast whose creep
rate is a constant multiple of the reference is a special case, for which the highest creep rate is
the worst case under a steady load.
-/

open Set MeasureTheory Part7
open scoped InnerProductSpace

namespace Journal

section OneCast

variable {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {B : Part7.Solid ι U V}

/-- **For one cast the highest creep rate gives the largest damage.** The load and the thermal
strains are steady, and the metal does not yield. More stress never means less creep. One metal
creeps `l` times and another `F` times as fast as the reference `f` at every stress, with
`0 < l ≤ F`. The first then has at the time `t` the stress and the creep strain that the second has
at the time `l t / F`. Its damage at each point is no higher, if the damage grows at `l` and `F`
times one rate `d ≥ 0` that depends on the stress only. The equivalent creep rate over a ductility
that does not depend on the creep rate is such a rate. -/
theorem one_cast_le_fast [FiniteDimensional ℝ V] {f : ι → V → V} {d : ι → V → ℝ} {l F T : ℝ}
    (hl : 0 < l) (hF : l ≤ F) (hT : 0 ≤ T)
    (hmono : ∀ i x y, 0 ≤ ⟪f i x - f i y, x - y⟫_ℝ) (hd : ∀ i x, 0 ≤ d i x)
    {Q : U →ₗ[ℝ] ℝ} {m : ι → V} {u u' : ℝ → U} {σ σ' c c' : ι → ℝ → V}
    (h : B.IsHistory (fun _ => Q) (fun i _ => m i) T u σ c fun i t => l • f i (σ i t))
    (h' : B.IsHistory (fun _ => Q) (fun i _ => m i) T u' σ' c' fun i t => F • f i (σ' i t))
    (hint : ∀ i, IntervalIntegrable (fun t => F * d i (σ' i t)) volume 0 T) (i : ι) :
    (∀ t ∈ Icc 0 T, σ i t = σ' i (l / F * t) ∧ c i t = c' i (l / F * t)) ∧
      ∫ t in (0 : ℝ)..T, l * d i (σ i t) ≤ ∫ t in (0 : ℝ)..T, F * d i (σ' i t) := by
  have hF0 : 0 < F := hl.trans_le hF
  have hq : 0 < l / F := div_pos hl hF0
  have hq1 : l / F ≤ 1 := (div_le_one hF0).2 hF
  have hqT : l / F * T ≤ T := mul_le_of_le_one_left hT hq1
  have hsub : Icc 0 (l / F * T) ⊆ Icc 0 T := Icc_subset_Icc_right hqT
  have h1 : B.IsRun (fun _ => Q) (fun i _ => m i) (l / F * T) u' σ' c'
      fun i t => F • f i (σ' i t) :=
    { equil := fun t ht => h'.equil t (hsub ht)
      compat := fun i t ht => h'.compat i t (hsub ht)
      cont := fun i => (h'.cont i).mono hsub
      rate := fun i t ht => h'.rate i t ⟨ht.1, ht.2.trans_le hqT⟩ }
  have h2 : B.IsHistory (fun _ => Q) (fun i _ => m i) T (fun t => u' (l / F * t))
      (fun i t => σ' i (l / F * t)) (fun i t => c' i (l / F * t))
      fun i t => l • f i (σ' i (l / F * t)) :=
    { toIsRun := by
        simpa only [smul_smul, div_mul_cancel₀ l hF0.ne'] using h1.faster hq
      start := fun i => by simpa using h'.start i }
  have h3 := h.unique (f := fun i _ x => l • f i x) (fun i t _ x y => by
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonneg hl.le (hmono i x y)) h2
  refine ⟨fun t ht => ⟨(h3 t ht i).1.symm, (h3 t ht i).2.symm⟩, ?_⟩
  have h4 : ∫ t in (0 : ℝ)..T, l * d i (σ i t) =
      ∫ t in (0 : ℝ)..T, l * d i (σ' i (l / F * t)) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hT] at ht
      simp only [(h3 t ht i).1]
  have h5 : ∫ t in (0 : ℝ)..T, l * d i (σ' i (l / F * t)) =
      ∫ t in (0 : ℝ)..(l / F * T), F * d i (σ' i t) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun s => d i (σ' i s)) hq.ne', mul_zero,
      intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    field_simp
  rw [h4, h5]
  exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hqT
    (Filter.Eventually.of_forall fun t => mul_nonneg hF0.le (hd i _)) (hint i)

end OneCast

open Part7.Example in
/-- The conditions hold: two bars in parallel under a steady load, of which the first creeps three
times as fast as the second at the same stress. One cast creeps at the reference rate and another
three times as fast. -/
theorem one_cast_applies (i : Fin 2) :
    ∫ t in (0 : ℝ)..1, 1 * |![1, 1 / 3] i * stress₂ 1 (1 / 2) i t| ≤
      ∫ t in (0 : ℝ)..1, 3 * |![1, 1 / 3] i * stress₂ 1 (1 / 2) i (3 * t)| := by
  have h : ∀ T, bars.IsHistory (fun _ => load 1) (fun _ _ => 0) T (strain₂ 1 (1 / 2))
      (fun i t => stress₂ 1 (1 / 2) i t) (fun i t => creep₂ 1 (1 / 2) i t)
      fun i t => (1 : ℝ) • (![1, 1 / 3] i * stress₂ 1 (1 / 2) i t) := fun T =>
    { toIsRun := by
        have h1 := bars_along.run (balance₂ 1 (1 / 2)) (fit₂ 1 (1 / 2)) (creep₂_deriv 1 (1 / 2)) T
        simp only [smul_eq_mul, mul_one] at h1
        convert h1 using 3 with i t
        fin_cases i
        · simp [rate₂, stress₂]
        · simp [rate₂, stress₂]
          ring
      start := fun i => creep₂_start i }
  have h' : bars.IsHistory (fun _ => load 1) (fun _ _ => 0) 1 (fun t => strain₂ 1 (1 / 2) (3 * t))
      (fun i t => stress₂ 1 (1 / 2) i (3 * t)) (fun i t => creep₂ 1 (1 / 2) i (3 * t))
      fun i t => (3 : ℝ) • (![1, 1 / 3] i * stress₂ 1 (1 / 2) i (3 * t)) :=
    { toIsRun := by simpa using (h (3 * 1)).toIsRun.faster (l := 3) (T := 1) three_pos
      start := fun i => by rw [mul_zero, creep₂_start] }
  have hc : ∀ i, Continuous fun t => stress₂ 1 (1 / 2) i t := by
    have hf : Continuous fading := by unfold fading; fun_prop
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [stress₂] <;> fun_prop
  refine (one_cast_le_fast (f := fun i x => ![1, 1 / 3] i * x)
    (d := fun i x => |![1, 1 / 3] i * x|) one_pos (by norm_num) zero_le_one ?_
    (fun _ _ => abs_nonneg _) (h 1) h' (fun i => ?_) i).2
  · refine Fin.forall_fin_two.2 ⟨fun x y => ?_, fun x y => ?_⟩ <;>
      simp only [RCLike.inner_apply, conj_trivial] <;>
      simp <;> nlinarith [sq_nonneg (x - y)]
  · exact Continuous.intervalIntegrable
      (((hc i).comp (by fun_prop)).const_mul _ |>.abs.const_mul _) _ _

end Journal
