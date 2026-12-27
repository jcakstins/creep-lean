module

public import Part1.PrimaryLoad
public import Part1.HardeningLimits
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Topic 1, Part A (continued) — a dwell has a stress history

The statements of the other files are about a history that solves the relaxation equation. Here it
is shown that there is one, for a creep law that is non-decreasing and locally Lipschitz in stress,
and for a follow-up factor that varies continuously. With `A1` it is the only one.

* `A7` a dwell exists, with a follow-up factor that may vary in time.
* `A7a` so does a dwell with a primary load.
* `A7b` Norton creep with an exponent of at least one meets the condition on the creep law.

The proof holds the stress in the creep law between the stress where creep stops and the start
stress. The theorem of Picard and Lindelöf then gives a history for the whole dwell, and by `A2b`
its stress never leaves that range, so holding it changes nothing.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace Part1

/-- **A7 (a dwell has a history).** Let the creep law be non-decreasing, zero at a stress `σeq`,
and locally Lipschitz between `σeq` and the start stress. Let the follow-up factor be positive and
continuous in time. Then a stress history exists for the whole dwell, however long it is. -/
theorem exists_dwell {E σeq σ₀ T : ℝ} {Z f : ℝ → ℝ} (hE : 0 < E) (hT : 0 ≤ T)
    (hZ : ∀ t ∈ Icc 0 T, 0 < Z t) (hZc : ContinuousOn Z (Icc 0 T)) (hf : Monotone f)
    (hlip : LocallyLipschitzOn (Icc σeq σ₀) f) (hfeq : f σeq = 0) (hσ₀ : σeq ≤ σ₀) :
    ∃ σ, IsDwell E Z f σ₀ T σ := by
  -- the creep law with the stress held between `σeq` and `σ₀`
  set p : ℝ → ℝ := fun s => projIcc σeq σ₀ hσ₀ s with hp
  have hpmem : ∀ s, p s ∈ Icc σeq σ₀ := fun s => (projIcc σeq σ₀ hσ₀ s).property
  have hpm : Monotone p := fun x y hxy => monotone_projIcc hσ₀ hxy
  have hpid : ∀ s ∈ Icc σeq σ₀, p s = s := fun s hs => by simp only [hp, projIcc_of_mem hσ₀ hs]
  have hpl : LipschitzWith 1 p := LipschitzWith.subtypeVal _ |>.comp (LipschitzWith.projIcc hσ₀)
    |>.weaken (by simp)
  obtain ⟨K, hK⟩ := hlip.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hgl : LipschitzWith K fun s => f (p s) := by
    have h := hK.comp (hpl.lipschitzOnWith (s := univ)) fun s _ => hpmem s
    rw [mul_one, lipschitzOnWith_univ] at h
    exact h
  have hg0 : ∀ s, 0 ≤ f (p s) := fun s => hfeq ▸ hf (hpmem s).1
  have hg1 : ∀ s, f (p s) ≤ f σ₀ := fun s => hf (hpmem s).2
  -- the factor `E/Z` is bounded over the dwell
  have hkc : ContinuousOn (fun t => E / Z t) (Icc 0 T) :=
    continuousOn_const.div hZc fun t ht => (hZ t ht).ne'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hkc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, hT⟩)
  lift B to ℝ≥0 using hB0
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, (M : ℝ) = f σ₀ := CanLift.prf (f σ₀) (hfeq ▸ hf hσ₀)
  have h1 : IsPicardLindelof (fun t c => -(E / Z t) * f (p (σ₀ + c)))
      (⟨0, left_mem_Icc.2 hT⟩ : Icc 0 T) (0 : ℝ)
      (B * M * ⟨T, hT⟩) 0 (B * M) (B * K) :=
    { lipschitzOnWith := fun t ht => by
        refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
        have h2 := hgl.dist_le_mul (σ₀ + x) (σ₀ + y)
        rw [dist_add_left, Real.dist_eq] at h2
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_neg, NNReal.coe_mul, mul_assoc]
        exact mul_le_mul (hB t ht) h2 (abs_nonneg _) B.coe_nonneg
      continuousOn := fun x _ => hkc.neg.mul continuousOn_const
      norm_le := fun t ht x _ => by
        rw [norm_mul, norm_neg, NNReal.coe_mul, hM, Real.norm_of_nonneg (hg0 _)]
        exact mul_le_mul (hB t ht) (hg1 _) (hg0 _) B.coe_nonneg
      mul_max_le := by
        simp only [sub_zero, max_eq_left hT, sub_self, NNReal.coe_zero]
        exact le_rfl }
  obtain ⟨c, hc0, hc⟩ := h1.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  -- the history found solves the equation with the held stress, so its stress stays in the range
  have hd : IsDwell E Z (fun s => f (p s)) σ₀ T fun t => σ₀ + c t :=
    ⟨by simp only [hc0, add_zero], fun t ht => ((hc t ht).const_add σ₀).continuousWithinAt,
      fun t ht => ((hc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)).const_add σ₀⟩
  have hb := (dwell_bounds_of_eq hE (fun t ht => hZ t (Ico_subset_Icc_self ht)) (hf.comp hpm)
    (by simp only [Function.comp, hpid σeq ⟨le_rfl, hσ₀⟩, hfeq]) hσ₀ hd).1
  refine ⟨_, hd.init, hd.cont, fun t ht => (hd.deriv t ht).congr_deriv ?_⟩
  simp only [hpid _ (hb t (Ico_subset_Icc_self ht))]

/-- **A7a (a dwell with a primary load has a history).** The same for the relaxation equation with
a primary load, for a start stress at or above the stress of the primary load. -/
theorem exists_floorDwell {E Zs σss σ₀ T : ℝ} {f : ℝ → ℝ} (hE : 0 < E) (hZs : 0 < Zs)
    (hT : 0 ≤ T) (hf : Monotone f) (hlip : LocallyLipschitzOn (Icc σss σ₀) f) (hσ : σss ≤ σ₀) :
    ∃ σ, IsFloorDwell E Zs f σss σ₀ T σ :=
  exists_dwell (σeq := σss) hE hT (fun _ _ => hZs) continuousOn_const (excess_monotone hf σss)
    (hlip.sub (LocallyLipschitz.const _).locallyLipschitzOn) (sub_self _) hσ

/-- **A7b (Norton creep has a history).** For Norton creep with an exponent of at least one, every
dwell has a stress history: from every start stress `σ₀ ≥ 0`, for every positive continuous
follow-up factor and every length, and also with a primary load. -/
theorem norton_exists_dwell {E A n T : ℝ} (hE : 0 < E) (hA : 0 ≤ A) (hn : 1 ≤ n) (hT : 0 ≤ T) :
    LocallyLipschitz (norton A n) ∧
    (∀ (Z : ℝ → ℝ) (σ₀ : ℝ), Continuous Z → (∀ t, 0 < Z t) → 0 ≤ σ₀ →
      ∃ σ, IsDwell E Z (norton A n) σ₀ T σ) ∧
    ∀ Zs σss σ₀ : ℝ, 0 < Zs → σss ≤ σ₀ → ∃ σ, IsFloorDwell E Zs (norton A n) σss σ₀ T σ := by
  obtain ⟨hm, -, h0⟩ := norton_properties hA (one_pos.trans_le hn)
  have hl : LocallyLipschitz (norton A n) := by
    rcases hn.eq_or_lt with rfl | hn
    · have h1 : norton A 1 = fun s => A * s := by
        funext s
        unfold norton
        split_ifs <;> simp
      rw [h1]
      exact (contDiff_const.mul contDiff_id : ContDiff ℝ 1 fun s => A * s).locallyLipschitz
    · refine ContDiff.locallyLipschitz (contDiff_one_iff_deriv.2
        ⟨fun s => (norton_hasDerivAt hn s).differentiableAt, ?_⟩)
      rw [funext fun s => (norton_hasDerivAt (A := A) hn s).deriv]
      exact continuous_const.mul (continuous_const.mul
        (continuous_abs.rpow_const fun s => Or.inr (by linarith)))
  exact ⟨hl, fun Z σ₀ hZc hZ hσ₀ => exists_dwell hE hT (fun t _ => hZ t) hZc.continuousOn hm
    hl.locallyLipschitzOn h0 hσ₀, fun Zs σss σ₀ hZs hσ =>
      exists_floorDwell hE hZs hT hm hl.locallyLipschitzOn hσ⟩

end Part1
