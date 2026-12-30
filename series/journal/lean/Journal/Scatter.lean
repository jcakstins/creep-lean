import Part7.Metal
import Part9.Example

/-!
# Creep damage of casts: steps that the article adds

The article on the scatter of creep damage between casts uses the results of Part IX also for a
material that yields, for a creep rate that is independent of the life, and for a ductility that
depends on the state.
-/

open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Journal

section Yielding

variable {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {B : Part7.Solid ι U V} {D : V → V} {H : ι → ℝ}

/-- **One analysis with yielding gives every cast.** The load and the thermal strains are steady.
The yield stress `R` does not change with time and is the same for all casts, and the plastic flow
does not depend on its rate. A cast that creeps `e` times as fast in every state then has the
history of the one analysis, read at the time `e t`: it creeps and flows plastically `e` times as
fast. -/
theorem yielding_run_faster {R : ι → ℝ} {Q : U →ₗ[ℝ] ℝ} {m : ι → V} {T e : ℝ} (he : 0 < e)
    {u : ℝ → U} {σ c q p a : ι → ℝ → V}
    (h : B.IsMetalRun D H (fun i _ => R i) (fun _ => Q) (fun i _ => m i) (e * T) u σ c q p a) :
    B.IsMetalRun D H (fun i _ => R i) (fun _ => Q) (fun i _ => m i) T (fun t => u (e * t))
      (fun i t => σ i (e * t)) (fun i t => c i (e * t)) (fun i t => e • q i (e * t))
      (fun i t => p i (e * t)) (fun i t => e • a i (e * t)) := by
  have hI : ∀ t ∈ Icc 0 T, e * t ∈ Icc 0 (e * T) := fun t ht =>
    ⟨mul_nonneg he.le ht.1, mul_le_mul_of_nonneg_left ht.2 he.le⟩
  have hO : ∀ t ∈ Ioo 0 T, e * t ∈ Ioo 0 (e * T) := fun t ht =>
    ⟨mul_pos he ht.1, mul_lt_mul_of_pos_left ht.2 he⟩
  refine
    { toIsRun := by simpa only [smul_add] using h.toIsRun.faster he
      contp := fun i => (h.contp i).comp (by fun_prop) hI
      ratep := fun i t ht => ?_
      flows := fun i t ht => (h.flows i _ (hO t ht)).smul he }
  have h1 : HasDerivWithinAt (fun z => e * z) e (Ioi t) t := by
    simpa using ((hasDerivAt_id t).const_mul e).hasDerivWithinAt
  exact (h.ratep i _ (hO t ht)).scomp t h1 fun z hz => mul_lt_mul_of_pos_left hz he

end Yielding

section Independent

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Creep rate and life drawn independently.** The damage at the time `T` is `castDamage` with
the life ratio `k` and the ductility ratio `k e`. If the life ratio `k` and the creep rate ratio
`e` are independent, the variance of the logarithm of the damage is that of the life ratio plus
that of `D (e T) / e`. It is never below the variance of the life ratio. -/
theorem variance_of_independent {k e : Ω → ℝ} {G : ℝ → ℝ} {T : ℝ} (hG : Measurable G)
    (hk : ∀ ω, 0 < k ω) (he : ∀ ω, 0 < e ω) (hpos : ∀ x, 0 < x → 0 < G x) (hT : 0 < T)
    (hind : IndepFun k e μ)
    (h2k : MemLp (fun ω => Real.log (k ω)) 2 μ)
    (h2e : MemLp (fun ω => Real.log (G (e ω * T) / e ω)) 2 μ) :
    Var[fun ω => Real.log (Part9.castDamage G T (k ω) (k ω * e ω)); μ] =
        Var[fun ω => Real.log (k ω); μ] + Var[fun ω => Real.log (G (e ω * T) / e ω); μ] ∧
      Var[fun ω => Real.log (k ω); μ] ≤
        Var[fun ω => Real.log (Part9.castDamage G T (k ω) (k ω * e ω)); μ] := by
  have h1 : (fun ω => Real.log (Part9.castDamage G T (k ω) (k ω * e ω))) =
      (fun ω => Real.log (G (e ω * T) / e ω)) - fun ω => Real.log (k ω) := by
    ext ω
    have hkω := (hk ω).ne'
    have h3 : 0 < G (e ω * T) / e ω := div_pos (hpos _ (mul_pos (he ω) hT)) (he ω)
    rw [Pi.sub_apply, Part9.castDamage, mul_div_cancel_left₀ _ hkω, mul_comm (k ω), ← div_div,
      Real.log_div h3.ne' hkω]
  have h2 : IndepFun (fun ω => Real.log (G (e ω * T) / e ω)) (fun ω => Real.log (k ω)) μ :=
    (hind.comp (φ := Real.log) (ψ := fun x => Real.log (G (x * T) / x)) Real.measurable_log
      (Real.measurable_log.comp ((hG.comp (measurable_id.mul_const T)).div measurable_id))).symm
  have h4 : Var[fun ω => Real.log (Part9.castDamage G T (k ω) (k ω * e ω)); μ] =
      Var[fun ω => Real.log (k ω); μ] + Var[fun ω => Real.log (G (e ω * T) / e ω); μ] := by
    rw [h1, variance_sub h2e h2k, h2.covariance_eq_zero h2e h2k]
    ring
  exact ⟨h4, h4 ▸ le_add_of_nonneg_right (variance_nonneg _ _)⟩

/-- The conditions hold for lognormal ratios, each with the scatter 1, and a damage that rises
with the square root of time. The damage then has the variance `1 + 1/4`. -/
theorem independent_applies {T : ℝ} (hT : 0 < T) :
    Var[fun z : ℝ × ℝ => Real.log (Part9.castDamage Real.sqrt T (Real.exp z.1)
      (Real.exp z.1 * Real.exp z.2)); (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 + 1 / 4 := by
  have h1 : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := Part9.Example.memLp_normal
  have h2 : (fun z : ℝ × ℝ => Real.log (√(Real.exp z.2 * T) / Real.exp z.2)) =
      fun z => -(1 / 2) * z.2 + Real.log T / 2 := by
    ext z
    have := Real.exp_pos z.2
    rw [Real.log_div (Real.sqrt_ne_zero'.2 (by positivity)) this.ne', Real.log_sqrt (by positivity),
      Real.log_mul this.ne' hT.ne', Real.log_exp]
    ring
  have h3 : MemLp (fun z : ℝ × ℝ => z.2) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    h1.comp_snd _
  have h4 : MemLp (fun z : ℝ × ℝ => z.1) 2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    h1.comp_fst _
  have h5 := (variance_of_independent (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
    (k := fun z => Real.exp z.1) (e := fun z => Real.exp z.2) (G := Real.sqrt)
    Real.continuous_sqrt.measurable (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun _ hx => Real.sqrt_pos.2 hx) hT
    (indepFun_prod (by fun_prop) (by fun_prop)) (by simpa only [Real.log_exp] using h4)
    (by rw [h2]; exact (h3.const_mul _).add (memLp_const _))).1
  rw [h5, h2]
  simp only [Real.log_exp]
  have h6 : Var[fun z : ℝ × ℝ => z.1; (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
    have := variance_map (X := fun x : ℝ => x) (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Y := Prod.fst) (by fun_prop) (by fun_prop)
    rw [Measure.map_fst_prod, measure_univ, one_smul, Part9.Example.variance_normal] at this
    exact this.symm
  have h7 : Var[fun z : ℝ × ℝ => z.2; (gaussianReal 0 1).prod (gaussianReal 0 1)] = 1 := by
    have := variance_map (X := fun x : ℝ => x) (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Y := Prod.snd) (by fun_prop) (by fun_prop)
    rw [Measure.map_snd_prod, measure_univ, one_smul, Part9.Example.variance_normal] at this
    exact this.symm
  rw [variance_add_const (by fun_prop), variance_const_mul, h6, h7]
  norm_num

end Independent

/-- **An unknown dependence with a ductility that depends on the state.** `G` is the damage of the
reference material as a function of time, which never falls. A cast with the creep rate ratio `e`
and the ductility ratio `y` fails by the time `T` if `G (e T) / y` reaches 1. For every dependence
between `e` and `y` the failure probability is at most the limit of Part IX, and for one it is the
limit. -/
theorem unknown_dependence_of_damage {G : ℝ → ℝ} {T : ℝ} (hG : Monotone G) (hT : 0 ≤ T)
    (P D : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure D]
    (hD : ∀ᵐ y ∂D, 0 < y) :
    (∀ γ, Part9.IsLink γ P D → γ.real {z | 1 ≤ G (z.1 * T) / z.2} ≤
        Part9.riskLimit P D fun e => G (e * T)) ∧
      ∃ γ, Part9.IsLink γ P D ∧ γ.real {z | 1 ≤ G (z.1 * T) / z.2} =
        Part9.riskLimit P D fun e => G (e * T) := by
  have hm : Monotone fun e => G (e * T) := fun a b hab => hG (mul_le_mul_of_nonneg_right hab hT)
  have h1 : ∀ γ, Part9.IsLink γ P D → γ.real {z | 1 ≤ G (z.1 * T) / z.2} =
      Part9.failureProbability γ fun e => G (e * T) := fun γ hγ => by
    have h2 : ∀ᵐ z ∂γ, 0 < z.2 := by
      rw [← hγ.snd] at hD
      exact ae_of_ae_map measurable_snd.aemeasurable hD
    refine measureReal_congr ?_
    filter_upwards [h2] with z hz
    exact one_le_div hz
  refine ⟨fun γ hγ => ?_, ?_⟩
  · have h3 : IsProbabilityMeasure (γ.map Prod.fst) := hγ.fst ▸ inferInstance
    have : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
    have h4 := (Part9.failure_le (μ := γ) measurable_fst measurable_snd hm
      (x := fun z => G (z.1 * T)) fun _ => le_rfl).2.1
    rw [hγ.fst, hγ.snd] at h4
    exact (h1 γ hγ).trans_le h4
  · obtain ⟨γ, hγ, h3⟩ := Part9.exists_worst_link P D hm
    exact ⟨γ, hγ, (h1 γ hγ).trans h3⟩

end Journal
