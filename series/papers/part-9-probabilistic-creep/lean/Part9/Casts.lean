module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Independence.Basic

/-!
# From tested casts to the next cast

Each cast has a score: how far a band of creep data has to be widened until it holds that cast.
Nothing is assumed about the distribution of the scores. The casts are exchangeable: the order in
which they were drawn says nothing about their scores. Independent casts from one population are.

| Part | Content |
|---|---|
| A | the chance that new casts lie above the highest scores of the tested ones |

These are known results of statistics (tolerance limits, conformal prediction), proved here because
the results on components rest on them.

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal Finset

namespace Part9

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}

/-- The casts are **exchangeable** in their scores `S i`: every reordering of the casts has the same
joint distribution. -/
def Exchangeable (μ : Measure Ω) (S : ι → Ω → ℝ) : Prop :=
  ∀ π : Equiv.Perm ι, μ.map (fun ω i => S (π i) ω) = μ.map fun ω i => S i ω

/-- **A1 (independent casts are exchangeable).** Casts that are drawn independently, with scores of
one distribution `P`, are exchangeable. -/
theorem exchangeable_of_independent [Finite ι] [IsProbabilityMeasure μ] {S : ι → Ω → ℝ}
    {P : Measure ℝ} (hS : ∀ i, Measurable (S i)) (hP : ∀ i, μ.map (S i) = P)
    (h : ProbabilityTheory.iIndepFun S μ) : Exchangeable μ S := by
  intro π
  have := Fintype.ofFinite ι
  have h1 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun i => (hS i).aemeasurable).1 h
  have h2 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i => (hS (π i)).aemeasurable).1 (h.precomp π.injective)
  simp only [hP] at h1 h2
  exact h2.trans h1.symm

/-- The scores in falling order: `highest s 0` is the highest, `highest s 1` the second. -/
noncomputable def highest (s : Fin m → ℝ) (k : Fin m) : ℝ := s (Tuple.sortDesc s k)

/-- A value is at most the score at place `k` if more than `k` scores are at least that value. -/
theorem le_highest_iff (s : Fin m → ℝ) (k : Fin m) (x : ℝ) :
    x ≤ highest s k ↔ (k : ℕ) < #{i | x ≤ s i} := by
  have h1 := Tuple.lt_card_ge_iff_apply_ge_of_antitone (f := s ∘ Tuple.sortDesc s) (a := x) (j := k)
    (Tuple.antitone_sortDesc s)
  have h2 : #{i | x ≤ (s ∘ Tuple.sortDesc s) i} = #{i | x ≤ s i} :=
    Finset.card_equiv (Tuple.sortDesc s) (by simp)
  rw [← h2]
  exact h1.symm

/-- At most `k + 1` of the scores have no more than `k` others that reach them. -/
theorem card_few_above_le [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (k : ℕ) :
    #{j | #{i | i ≠ j ∧ s j ≤ s i} ≤ k} ≤ k + 1 := by
  classical
  set F : Finset ι := {j | #{i | i ≠ j ∧ s j ≤ s i} ≤ k} with hF
  rcases F.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨j, hj, hle⟩ := F.exists_min_image s h
  have h1 : F.erase j ⊆ Finset.univ.filter fun i => i ≠ j ∧ s j ≤ s i := fun i hi => by
    rw [Finset.mem_erase] at hi
    simpa using ⟨hi.1, hle i hi.2⟩
  have h2 := (Finset.card_le_card h1).trans (Finset.mem_filter.1 hj).2
  rw [Finset.card_erase_of_mem hj] at h2
  omega

/-- If at each outcome at most `n` of the events hold, their probabilities add up to at most `n`. -/
theorem sum_measure_le [Fintype ι] [IsProbabilityMeasure μ] {A : ι → Set Ω} {n : ℕ}
    (hA : ∀ i, MeasurableSet (A i)) [∀ ω, DecidablePred fun i => ω ∈ A i]
    (h : ∀ ω, #{i | ω ∈ A i} ≤ n) : ∑ i, μ (A i) ≤ n := by
  calc ∑ i, μ (A i) = ∫⁻ ω, ∑ i, (A i).indicator 1 ω ∂μ := by
        rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hA i)]
        simp [hA]
    _ ≤ ∫⁻ _, n ∂μ := by
        refine lintegral_mono fun ω => ?_
        simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
        exact_mod_cast h ω
    _ = n := by simp

/-- An event of the scores is as probable after a reordering of the casts. -/
theorem Exchangeable.measure_eq [Countable ι] {S : ι → Ω → ℝ} (h : Exchangeable μ S)
    (hS : ∀ i, Measurable (S i)) (π : Equiv.Perm ι) {A : Set (ι → ℝ)} (hA : MeasurableSet A) :
    μ {ω | (fun i => S (π i) ω) ∈ A} = μ {ω | (fun i => S i ω) ∈ A} := by
  have h1 := congrArg (fun ν => ν A) (h π)
  rwa [Measure.map_apply (Measurable.of_eval fun i => hS _) hA,
    Measure.map_apply (Measurable.of_eval hS) hA] at h1

/-- Whether at most `k` other casts reach the score of cast `j` is an event. -/
theorem measurableSet_few_above [Fintype ι] [DecidableEq ι] (j : ι) (k : ℕ) :
    MeasurableSet {s : ι → ℝ | #{i | i ≠ j ∧ s j ≤ s i} ≤ k} := by
  have h1 : Measurable fun s : ι → ℝ => #{i | i ≠ j ∧ s j ≤ s i} := by
    simp only [Finset.card_filter]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    by_cases hi : i = j
    · simp [hi]
    · simpa [hi] using measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  exact h1 (measurableSet_Iic (a := k))

/-- **A2 (the next cast).** Of `m + 1` exchangeable casts the first `m` are tested. The chance that
the score of the last one lies above the highest score of the tested ones is at most `1 / (m + 1)`,
above the second highest at most `2 / (m + 1)`, and so on. The place `k` is counted from zero. -/
theorem next_cast [IsProbabilityMeasure μ] {S : Fin (m + 1) → Ω → ℝ} (h : Exchangeable μ S)
    (hS : ∀ i, Measurable (S i)) (k : Fin m) :
    μ.real {ω | highest (fun i => S i.castSucc ω) k < S (Fin.last m) ω} ≤
      ((k : ℝ) + 1) / (m + 1) := by
  classical
  let A : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := fun j => {s | #{i | i ≠ j ∧ s j ≤ s i} ≤ (k : ℕ)}
  let E : Fin (m + 1) → Set Ω := fun j => {ω | (fun i => S i ω) ∈ A j}
  have hE : ∀ j, MeasurableSet (E j) := fun j =>
    Measurable.of_eval hS (measurableSet_few_above j k)
  have h1 : ∀ j, μ (E j) = μ (E (Fin.last m)) := fun j => by
    rw [← h.measure_eq hS (Equiv.swap j (Fin.last m)) (measurableSet_few_above _ _)]
    congr 1
    ext ω
    simp only [E, A, mem_ofPred_eq]
    refine iff_of_eq (congrArg (· ≤ _) ?_)
    refine Finset.card_equiv (Equiv.swap j (Fin.last m)) fun i => ?_
    simp [Equiv.swap_apply_eq_iff]
  have h2 := sum_measure_le (μ := μ) (n := k + 1) hE fun ω => card_few_above_le (S · ω) k
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : {ω | highest (fun i => S i.castSucc ω) k < S (Fin.last m) ω} ⊆ E (Fin.last m) := by
    intro ω hω
    rw [mem_ofPred_eq, ← not_le, le_highest_iff, not_lt] at hω
    refine le_trans ?_ hω
    rw [← Finset.card_map (Fin.castSuccEmb (n := m))]
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.1
    simpa using hi.2
  refine (measureReal_mono h3).trans ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  have h4 := ENNReal.toReal_mono (by simp) h2
  rw [ENNReal.toReal_mul] at h4
  exact_mod_cast h4

/-- **A3 (several new casts).** Of `m + p` exchangeable casts the first `m` are tested. The chance
that any of the `p` new ones lies above every tested one is at most `p / (m + p)`. -/
theorem several_casts [IsProbabilityMeasure μ] {p : ℕ} (hm : 0 < m) {S : Fin (m + p) → Ω → ℝ}
    (h : Exchangeable μ S) (hS : ∀ i, Measurable (S i)) :
    μ.real {ω | ∃ j : Fin p, ∀ i : Fin m, S (i.castAdd p) ω < S (j.natAdd m) ω} ≤
      (p : ℝ) / (m + p) := by
  classical
  have : NeZero (m + p) := ⟨by omega⟩
  let A : Set (Fin (m + p) → ℝ) := {s | ∀ i : Fin m, ∃ j, s (i.castAdd p) < s j}
  have hA : MeasurableSet A := by
    simp only [A, ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  let E : Fin (m + p) → Set Ω := fun c => {ω | (fun i => S (Equiv.addRight c i) ω) ∈ A}
  have hE : ∀ c, MeasurableSet (E c) := fun c => Measurable.of_eval (fun i => hS _) hA
  have h1 : ∀ c, μ (E c) = μ {ω | (S · ω) ∈ A} := fun c => h.measure_eq hS _ hA
  have h2 := sum_measure_le (μ := μ) (n := p) hE fun ω => by
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (S · ω) Finset.univ_nonempty
    have h3 : (Finset.univ.filter fun c => ω ∈ E c).map (Equiv.subLeft j).toEmbedding ⊆
        Finset.univ.map (Fin.natAddEmb m) := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E, A, mem_ofPred_eq] at hc
      simp only [Equiv.coe_toEmbedding, Equiv.subLeft_apply, Finset.mem_map, Finset.mem_univ,
        true_and, Fin.natAddEmb_apply]
      induction hx : j - c using Fin.addCases with
      | left i =>
        obtain ⟨l, hl⟩ := hc i
        have h4 : Equiv.addRight c (i.castAdd p) = j := by simp [← hx]
        rw [h4] at hl
        exact absurd (hj _ (Finset.mem_univ _)) (not_le.2 hl)
      | right i => exact ⟨i, rfl⟩
    simpa using Finset.card_le_card h3
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : {ω | ∃ j : Fin p, ∀ i : Fin m, S (i.castAdd p) ω < S (j.natAdd m) ω} ⊆
      {ω | (S · ω) ∈ A} := fun ω ⟨j, hj⟩ i => ⟨_, hj i⟩
  refine (measureReal_mono h3).trans ?_
  have h5 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity), mul_comm]
  have h4 := ENNReal.toReal_mono (by simp) h2
  rw [ENNReal.toReal_mul] at h4
  exact_mod_cast h4

end Part9
