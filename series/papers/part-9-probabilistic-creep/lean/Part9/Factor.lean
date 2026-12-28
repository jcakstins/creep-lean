module

public import Part7.LockedIn
public import Part9.Link

/-!
# The creep strain as a function of the creep factor

| Part | Content |
|---|---|
| E | one analysis under steady load gives the highest failure probability for any link |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory

namespace Part9

variable {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {B : Part7.Solid ι U V}

/-- The equivalent creep strain that a point with the creep rate `r` has gathered at the time `T` in
the metal that creeps `a` times as fast. `s` turns the size of a creep rate into the equivalent
rate, `√(2/3)` for tensors. -/
noncomputable def gathered (s T : ℝ) (r : ℝ → V) (a : ℝ) : ℝ :=
  ∫ t in 0..max a 0 * T, s * ‖r t‖

/-- **E1 (one analysis for every link).** The loads and the thermal strains are steady. One analysis
has been carried out for the metal with the creep factor 1, for as long as needed. The metal with
the factor `a` creeps `a` times as fast at every stress.

* Its history up to the time `T` is the one analysis, read at the time `a t`, and its equivalent
  creep strain at a point is that of the one analysis at the time `a T`.
* This strain never falls with `a`.
* So for every link between the factor and the ductility, the probability that the creep strain at
  the point reaches the ductility is at most the limit that the one analysis gives, and for one link
  it is the limit. -/
theorem one_analysis {Q : U →ₗ[ℝ] ℝ} {m : ι → V} {u : ℝ → U} {σ c r : ι → ℝ → V} {T s : ℝ}
    (hT : 0 ≤ T) (hs : 0 ≤ s) (h : ∀ T', B.IsRun (fun _ => Q) (fun i _ => m i) T' u σ c r) (i : ι)
    (hint : ∀ T', IntervalIntegrable (fun t => s * ‖r i t‖) volume 0 T') (P D : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure D] :
    (∀ a, 0 < a → B.IsRun (fun _ => Q) (fun i _ => m i) T (fun t => u (a * t))
        (fun i t => σ i (a * t)) (fun i t => c i (a * t)) (fun i t => a • r i (a * t)) ∧
      ∫ t in 0..T, s * ‖a • r i (a * t)‖ = gathered s T (r i) a) ∧
    Monotone (gathered s T (r i)) ∧
    (∀ γ, IsLink γ P D → failureProbability γ (gathered s T (r i)) ≤
      riskLimit P D (gathered s T (r i))) ∧
    ∃ γ, IsLink γ P D ∧ failureProbability γ (gathered s T (r i)) =
      riskLimit P D (gathered s T (r i)) := by
  have hG : Monotone (gathered s T (r i)) := fun a b hab => by
    have h1 : max a 0 * T ≤ max b 0 * T := mul_le_mul_of_nonneg_right (max_le_max_right 0 hab) hT
    refine intervalIntegral.integral_mono_interval le_rfl
      (mul_nonneg (le_max_right _ _) hT) h1 (ae_of_all _ fun t => ?_) (hint _)
    exact mul_nonneg hs (norm_nonneg _)
  refine ⟨fun a ha => ⟨(h (a * T)).faster ha, ?_⟩, hG, fun γ hγ => ?_, exists_worst_link P D hG⟩
  · rw [gathered, max_eq_left ha.le, ← Part7.damage_faster (fun t => s * ‖r i t‖) ha.ne']
    congr 1
    ext t
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    ring
  · have h1 : IsProbabilityMeasure (γ.map Prod.fst) := hγ.fst ▸ inferInstance
    have : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
    have h3 := (failure_le (μ := γ) measurable_fst measurable_snd hG
      (x := fun z => gathered s T (r i) z.1) fun _ => le_rfl).2.1
    rwa [hγ.fst, hγ.snd] at h3

end Part9
