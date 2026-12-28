module

public import Part9.Casts
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Probability.UniformOn

/-!
# Independent casts from one population

| Part | Content |
|---|---|
| B | the confidence in a share of the population, and what no rule can promise |

Both are known results of statistics, `B1` since Wilks (1941).

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped ENNReal Finset

namespace Part9

variable {m : ℕ}

/-- The population `P` has a share above `ε` beyond a score only for scores that make up a share of
at most `1 - ε`. -/
theorem measure_many_above_le (P : Measure ℝ) [IsProbabilityMeasure P] (ε : ℝ) :
    P.real {x | ε < P.real (Ioi x)} ≤ max (1 - ε) 0 := by
  set A : Set ℝ := {x | ε < P.real (Ioi x)} with hA
  have hlow : IsLowerSet A := fun x y hy hx =>
    lt_of_lt_of_le hx (measureReal_mono (Ioi_subset_Ioi hy))
  have h1 : ∀ x ∈ A, P (Iic x) ≤ ENNReal.ofReal (1 - ε) := fun x hx => by
    have h2 := probReal_compl_eq_one_sub (μ := P) (measurableSet_Iic (a := x))
    rw [compl_Iic] at h2
    have h3 : ε < P.real (Ioi x) := hx
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : P A ≤ ENNReal.ofReal (1 - ε) := by
    rw [hlow.ordConnected.measurableSet.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKA => iSup_le fun hK => ?_
    rcases K.eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isGreatest h
      exact (measure_mono hmax).trans (h1 x (hKA hx))
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rwa [ENNReal.toReal_ofReal'] at h3

/-- **B1 (confidence).** `m ≥ 1` independent casts are drawn from the population `P` and tested. The
chance that more than the share `ε` of the population lies above the highest tested score is at most
`(1 - ε) ^ m`. -/
theorem confidence [NeZero m] (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ} (hε : ε ≤ 1) :
    (Measure.pi fun _ : Fin m => P).real {x | ε < P.real (Ioi (highest x 0))} ≤ (1 - ε) ^ m := by
  have h1 : {x : Fin m → ℝ | ε < P.real (Ioi (highest x 0))} ⊆
      univ.pi fun _ => {x | ε < P.real (Ioi x)} := by
    intro x hx i _
    refine lt_of_lt_of_le hx (measureReal_mono (Ioi_subset_Ioi ?_))
    rw [le_highest_iff]
    exact Finset.card_pos.2 ⟨i, by simp⟩
  refine (measureReal_mono h1).trans ?_
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ((measure_many_above_le P ε).trans ?_) m
  simp [hε]

/-- For every rule there are rising positive levels, each above what the rule gives for any `m`
of the levels before it. -/
theorem exists_levels (B : (Fin m → ℝ) → ℝ) :
    ∃ L : ℕ → ℝ, StrictMono L ∧ (∀ n, 0 < L n) ∧
      ∀ n, ∀ t : Fin m → Fin n, B (fun i => L (t i)) < L n := by
  classical
  let next (n : ℕ) (f : (j : ℕ) → j < n → ℝ) : ℝ :=
    1 + ∑ j : Fin n, |f j j.isLt| + ∑ t : Fin m → Fin n, |B fun i => f (t i) (t i).isLt|
  let L : ℕ → ℝ := fun n => Nat.strongRec (motive := fun _ => ℝ) next n
  have hL : ∀ n, L n = 1 + ∑ j : Fin n, |L j| + ∑ t : Fin m → Fin n, |B fun i => L (t i)| :=
    fun n => by
      simp only [L]
      rw [Nat.strongRec_eq]
  have ha : ∀ n, 0 ≤ ∑ j : Fin n, |L j| := fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb : ∀ n, 0 ≤ ∑ t : Fin m → Fin n, |B fun i => L (t i)| := fun n =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : ∀ n, 0 < L n := fun n => by rw [hL]; linarith [ha n, hb n]
  have h1 : ∀ n, ∀ j : Fin n, L j < L n := fun n j => by
    have h2 := Finset.single_le_sum (f := fun j : Fin n => |L j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
    rw [hL n]
    linarith [le_abs_self (L j), hb n]
  refine ⟨L, fun a b hab => h1 b ⟨a, hab⟩, h0, fun n t => ?_⟩
  have h2 := Finset.single_le_sum (f := fun t : Fin m → Fin n => |B fun i => L (t i)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
  rw [hL n]
  linarith [le_abs_self (B fun i => L (t i)), ha n]

/-- The sum of the first `n` powers is at least the area under the power. -/
theorem pow_succ_le_sum (m n : ℕ) :
    (n : ℝ) ^ (m + 1) ≤ (m + 1) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : ((n : ℝ) + 1) ^ (m + 1) - (n : ℝ) ^ (m + 1) ≤ (m + 1) * ((n : ℝ) + 1) ^ m := by
      have h2 := Commute.geom_sum₂_mul (Commute.all ((n : ℝ) + 1) n) (m + 1)
      rw [← h2, add_sub_cancel_left, mul_one]
      calc _ ≤ ∑ _i ∈ Finset.range (m + 1), ((n : ℝ) + 1) ^ m := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h3 : i + (m + 1 - 1 - i) = m := by have := Finset.mem_range.1 hi; omega
            calc _ ≤ ((n : ℝ) + 1) ^ i * ((n : ℝ) + 1) ^ (m + 1 - 1 - i) := by gcongr; linarith
              _ = _ := by rw [← pow_add, h3]
        _ = _ := by simp
    push_cast
    linarith

/-- The share of the draws of `m + 1` of `N` levels in which the last level is above all others. -/
theorem share_last_highest (m : ℕ) {N : ℕ} (hN : 0 < N) :
    1 / ((m : ℝ) + 1) - 1 / N ≤
      (#{t : Fin (m + 1) → Fin N | ∀ i : Fin m, t i.castSucc < t (Fin.last m)} : ℝ) /
        N ^ (m + 1) := by
  have h1 : ∑ j ∈ Finset.range N, j ^ m ≤
      #{t : Fin (m + 1) → Fin N | ∀ i : Fin m, t i.castSucc < t (Fin.last m)} := by
    let f : (Σ j : Fin N, Fin m → Fin j) → Fin (m + 1) → Fin N := fun x =>
      Fin.snoc (α := fun _ => Fin N) (fun i => (x.2 i).castLE x.1.isLt.le) x.1
    have hf : Function.Injective f := by
      rintro ⟨j, s⟩ ⟨j', s'⟩ h
      have h2 : j = j' := by simpa [f] using congrFun h (Fin.last m)
      subst h2
      congr 1
      ext i
      have h3 := congrFun h i.castSucc
      simpa [f, Fin.ext_iff] using h3
    calc _ = Fintype.card (Σ j : Fin N, Fin m → Fin j) := by
          simp [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (· ^ m) N]
      _ = #(Finset.univ.image f) := by rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
      _ ≤ _ := by
          refine Finset.card_le_card fun t ht => ?_
          obtain ⟨⟨j, s⟩, -, rfl⟩ := Finset.mem_image.1 ht
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩
          simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
          exact (s i).isLt
  have h2 := pow_succ_le_sum m N
  have h3 : ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ m ≤
      ∑ j ∈ Finset.range N, (j : ℝ) ^ m + (N : ℝ) ^ m := by
    rw [← Finset.sum_range_succ, Finset.sum_range_succ']
    push_cast
    have : (0 : ℝ) ≤ 0 ^ m := by positivity
    linarith
  have h4 : ∑ j ∈ Finset.range N, (j : ℝ) ^ m ≤
      (#{t : Fin (m + 1) → Fin N | ∀ i : Fin m, t i.castSucc < t (Fin.last m)} : ℝ) := by
    exact_mod_cast h1
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine le_trans ?_ (div_le_div_of_nonneg_right h4 (by positivity))
  rw [le_div_iff₀ (by positivity), sub_mul]
  have h5 : 1 / (N : ℝ) * N ^ (m + 1) = N ^ m := by rw [pow_succ']; field_simp
  have h6 : 1 / ((m : ℝ) + 1) * N ^ (m + 1) ≤ ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ m := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact h2
  linarith

/-- **B2 (no rule promises more).** Take any rule `B` that turns the scores of `m` tested casts into
a limit. There is a population of casts, with finitely many positive scores, for which the next
cast passes the limit with a chance as close to `1 / (m + 1)` as one likes, or a greater one. All
`m + 1` casts are independent. -/
theorem no_better_rule (B : (Fin m → ℝ) → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P (Iic 0) = 0 ∧ (∃ F : Finset ℝ, P (F : Set ℝ)ᶜ = 0) ∧
      1 / ((m : ℝ) + 1) - η ≤
        (Measure.pi fun _ : Fin (m + 1) => P).real {x | B (Fin.init x) < x (Fin.last m)} := by
  obtain ⟨L, hL, hpos, hB⟩ := exists_levels B
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN' : (0 : ℝ) < N := (by positivity : 0 < 1 / η).trans hN
  have hN0 : 0 < N := by exact_mod_cast hN'
  have : NeZero N := ⟨hN0.ne'⟩
  let U : Measure (Fin N) := ProbabilityTheory.uniformOn univ
  have hU : IsProbabilityMeasure U := by unfold U; infer_instance
  have hf : Measurable fun n : Fin N => L n := measurable_of_finite _
  have hP : IsProbabilityMeasure (U.map fun n : Fin N => L n) := by infer_instance
  refine ⟨U.map fun n : Fin N => L n, hP, ?_, ⟨Finset.univ.image fun n : Fin N => L n, ?_⟩, ?_⟩
  · rw [Measure.map_apply hf measurableSet_Iic]
    convert measure_empty (μ := U)
    ext n
    simp [hpos n]
  · rw [Measure.map_apply hf (Finset.measurableSet _).compl]
    convert measure_empty (μ := U)
    ext n
    simp
  rw [← Measure.pi_map_pi fun _ => hf.aemeasurable]
  have h1 := Measure.le_map_apply (μ := Measure.pi fun _ : Fin (m + 1) => U)
    (f := fun t i => L (t i)) (measurable_of_finite _).aemeasurable
    {x | B (Fin.init x) < x (Fin.last m)}
  have h2 : {t : Fin (m + 1) → Fin N | ∀ i : Fin m, t i.castSucc < t (Fin.last m)} ⊆
      (fun t i => L (t i)) ⁻¹' {x : Fin (m + 1) → ℝ | B (Fin.init x) < x (Fin.last m)} :=
    fun t ht => hB (t (Fin.last m)) fun i => ⟨t i.castSucc, ht i⟩
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono h2).trans h1))
  have h3 : (Measure.pi fun _ : Fin (m + 1) => U) = ProbabilityTheory.uniformOn univ := by
    rw [← ProbabilityTheory.uniformOn_pi, pi_univ]
  rw [h3, ProbabilityTheory.uniformOn_univ]
  have h4 := share_last_highest m hN0
  have h5 : 1 / (N : ℝ) ≤ η := by
    rw [div_le_iff₀ hN']
    have := (div_lt_iff₀ hη).1 hN
    linarith
  have h6 : (Measure.count {t : Fin (m + 1) → Fin N | ∀ i : Fin m, t i.castSucc < t (Fin.last m)}) =
      (#{t : Fin (m + 1) → Fin N | ∀ i : Fin m, t i.castSucc < t (Fin.last m)} : ℝ≥0∞) := by
    rw [← Measure.count_apply_finset]
    simp
  rw [h6, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_pow, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  linarith

end Part9
