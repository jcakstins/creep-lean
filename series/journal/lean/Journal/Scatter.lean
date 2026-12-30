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

section OneComponent

open Part9 Finset

/-- If no value exceeds its factor times `d`, the value at each place of the falling order does not
exceed the factor at the same place times `d`. -/
theorem highest_le_mul {m : ℕ} {x f : Fin m → ℝ} {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, x i ≤ f i * d)
    (j : Fin m) : highest x j ≤ highest f j * d := by
  have h1 := (le_highest_iff x j (highest x j)).1 le_rfl
  by_contra hc
  rw [not_le] at hc
  have h2 : #{i | highest x j ≤ x i} ≤ #{i | f i > highest f j} := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_mul_lt_mul_right (hc.trans_le (hi.trans (h i))) hd
  have h3 : ∃ v, highest f j < v ∧ ∀ i, highest f j < f i → v ≤ f i := by
    classical
    rcases (Finset.univ.filter fun i => highest f j < f i).eq_empty_or_nonempty with h0 | h0
    · refine ⟨highest f j + 1, by linarith, fun i hi => ?_⟩
      have : i ∈ (Finset.univ.filter fun i => highest f j < f i) := by simp [hi]
      simp [h0] at this
    · obtain ⟨i, hi, hle⟩ := Finset.exists_min_image _ f h0
      exact ⟨f i, by simpa using hi, fun l hl => hle l (by simp [hl])⟩
  obtain ⟨v, hv, hv'⟩ := h3
  have h4 : #{i | f i > highest f j} ≤ #{i | v ≤ f i} :=
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hv' i hi
  exact absurd ((le_highest_iff f j v).2 (h1.trans_le (h2.trans h4))) (not_le.2 hv)

/-- The damage of a cast follows from the solution for a reference material and the two ratios of
the cast relative to it, whichever cast of the model is the reference. -/
theorem castDamage_relative {D : ℝ → ℝ} {T k y k₀ y₀ : ℝ} (hk : 0 < k) (hy : 0 < y)
    (hk₀ : 0 < k₀) (hy₀ : 0 < y₀) :
    castDamage (fun t => castDamage D t k₀ y₀) T (k / k₀) (y / y₀) = castDamage D T k y := by
  have h1 : y₀ / k₀ * (y / y₀ / (k / k₀) * T) = y / k * T := by field_simp
  simp only [castDamage, h1]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- If the pairs of life ratio and ductility ratio of the casts are exchangeable, their damages at a
given place and time are exchangeable. -/
theorem exchangeable_damage {ι : Type*} {k y : ι → Ω → ℝ} {D : ℝ → ℝ} {T : ℝ} (hD : Measurable D)
    (hk : ∀ i, Measurable (k i)) (hy : ∀ i, Measurable (y i))
    (h : ∀ π : Equiv.Perm ι,
      μ.map (fun ω i => (k (π i) ω, y (π i) ω)) = μ.map fun ω i => (k i ω, y i ω)) :
    Exchangeable μ fun i ω => castDamage D T (k i ω) (y i ω) := fun π => by
  have hG : Measurable fun z : ℝ × ℝ => castDamage D T z.1 z.2 :=
    (hD.comp ((measurable_snd.div measurable_fst).mul_const T)).div measurable_snd
  have hF : Measurable fun (z : ι → ℝ × ℝ) i => castDamage D T (z i).1 (z i).2 :=
    Measurable.of_eval fun i => hG.comp (measurable_pi_apply i)
  have h1 := congrArg (Measure.map fun (z : ι → ℝ × ℝ) i => castDamage D T (z i).1 (z i).2) (h π)
  rwa [Measure.map_map hF (Measurable.of_eval fun i => (hk _).prodMk (hy _)),
    Measure.map_map hF (Measurable.of_eval fun i => (hk _).prodMk (hy _))] at h1

/-- **One component of an untested cast.** The component, the point in it and the time `T` are
fixed. The damages there of `m + 1` casts are exchangeable, and the first `m` casts are tested. The
reference material, with the ratios `k₀` and `y₀`, may be any material of the model, also one that
is chosen from the tests. The probability that the damage of the last cast exceeds the highest
scatter factor of the tested casts, relative to this reference, times the damage of the reference
is at most `1 / (m + 1)`, and `(j + 1) / (m + 1)` for the factor at the place `j` counted from
zero. -/
theorem untested_cast_one_component {m : ℕ} {k y : Fin (m + 1) → Ω → ℝ} {k₀ y₀ : Ω → ℝ}
    {D : ℝ → ℝ} {T : ℝ} (hD : Slowing D) (hT : 0 < T) (hk : ∀ i ω, 0 < k i ω)
    (hy : ∀ i ω, 0 < y i ω) (hk₀ : ∀ ω, 0 < k₀ ω) (hy₀ : ∀ ω, 0 < y₀ ω)
    (hm : ∀ i, Measurable fun ω => castDamage D T (k i ω) (y i ω))
    (h : Exchangeable μ fun i ω => castDamage D T (k i ω) (y i ω)) (j : Fin m) :
    μ.real {ω | highest (fun i : Fin m => scatterFactor (k i.castSucc ω / k₀ ω)
        (y i.castSucc ω / y₀ ω)) j * castDamage D T (k₀ ω) (y₀ ω) <
      castDamage D T (k (Fin.last m) ω) (y (Fin.last m) ω)} ≤ ((j : ℝ) + 1) / (m + 1) := by
  refine le_trans (measureReal_mono fun ω hω => ?_) (next_cast h hm j)
  rw [mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt (highest_le_mul (d := castDamage D T (k₀ ω) (y₀ ω)) (f := fun i : Fin m =>
    scatterFactor (k i.castSucc ω / k₀ ω) (y i.castSucc ω / y₀ ω)) ?_ (fun i => ?_) j) hω
  · exact div_nonneg (hD.nonneg (mul_pos (div_pos (hy₀ ω) (hk₀ ω)) hT)) (hy₀ ω).le
  · have h1 := castDamage_le hD hT (hk₀ ω) (hy₀ ω) (hk i.castSucc ω) (hy i.castSucc ω)
    rwa [scatterFactor, one_div_div, one_div_div]

/-- The theorem applied: 19 of 20 casts with lognormal ratios are tested, the component is the bar
of Part IX at the time 1, and the reference material is the first tested cast. -/
theorem one_component_applies : (Measure.pi fun _ : Fin (19 + 1) =>
    (gaussianReal 0 1).prod (gaussianReal 0 1)).real {z |
    highest (fun i : Fin 19 => scatterFactor (Real.exp (z i.castSucc).1 / Real.exp (z 0).1)
      (Real.exp (z i.castSucc).2 / Real.exp (z 0).2)) 0 *
        castDamage Part9.Example.barDamage 1 (Real.exp (z 0).1) (Real.exp (z 0).2) <
      castDamage Part9.Example.barDamage 1 (Real.exp (z (Fin.last 19)).1)
        (Real.exp (z (Fin.last 19)).2)} ≤ 1 / 20 := by
  have hf : Measurable fun z : ℝ × ℝ =>
      castDamage Part9.Example.barDamage 1 (Real.exp z.1) (Real.exp z.2) :=
    (Part9.Example.barDamage_measurable.comp (by fun_prop)).div (by fun_prop)
  have h := untested_cast_one_component (k := fun i (z : Fin (19 + 1) → ℝ × ℝ) => Real.exp (z i).1)
    (y := fun i z => Real.exp (z i).2) (k₀ := fun z => Real.exp (z 0).1)
    (y₀ := fun z => Real.exp (z 0).2) Part9.Example.bar_slowing one_pos
    (fun _ _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (fun _ => Real.exp_pos _) (fun i => hf.comp (measurable_pi_apply i))
    (Part9.Example.drawn ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (e := (id : Fin (19 + 1) → _)) Function.injective_id hf) 0
  norm_num at h ⊢
  exact h

/-- **Several components need a reference that is fixed before the tests.** Three casts with the
life ratios 1, 4 and 16 and the inverse ductility ratios are taken in random order `π`. The first
two are tested, and their geometric mean is the reference. In a bar under constant stress the
damage is the time, and in a bar whose stress has relaxed completely it is constant. In one of the
two bars the third cast exceeds the higher factor of the tested casts times the damage of the
reference in 4 of the 6 orders, and not in 2 of them. -/
theorem reference_from_the_tests :
    (∀ π : Equiv.Perm (Fin 3), (∃ D ∈ ({fun t => t, fun _ => 1} : Set (ℝ → ℝ)),
      max (scatterFactor ((4 : ℝ) ^ (π 0 : ℕ) / 2 ^ (π 0 + π 1 : ℕ))
          ((1 / 4 : ℝ) ^ (π 0 : ℕ) / (1 / 2) ^ (π 0 + π 1 : ℕ)))
        (scatterFactor ((4 : ℝ) ^ (π 1 : ℕ) / 2 ^ (π 0 + π 1 : ℕ))
          ((1 / 4 : ℝ) ^ (π 1 : ℕ) / (1 / 2) ^ (π 0 + π 1 : ℕ))) *
        castDamage D 1 (2 ^ (π 0 + π 1 : ℕ)) ((1 / 2) ^ (π 0 + π 1 : ℕ)) <
      castDamage D 1 (4 ^ (π 2 : ℕ)) ((1 / 4) ^ (π 2 : ℕ))) ↔ π 2 ≠ 1) ∧
    #{π : Equiv.Perm (Fin 3) | π 2 ≠ 1} = 4 ∧ Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  refine ⟨fun π => ?_, by decide, by decide⟩
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, castDamage,
    scatterFactor]
  generalize π 0 = a at *
  generalize π 1 = b at *
  generalize π 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> norm_num

end OneComponent

end Journal
