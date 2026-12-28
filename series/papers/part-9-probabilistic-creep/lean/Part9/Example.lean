module

public import Part7.Example.TwoBars
public import Part9.Component
public import Part9.Factor
public import Part9.NormalLink

/-!
# Examples that meet the conditions of the theorems

A theorem whose conditions contradict each other says nothing. Here every theorem of this part is
applied to a case that is written out in full, so its conditions can be met together.

* **The component** is two bars side by side that share one displacement, under the mean stress 1.
  In the reference metal the first bar creeps at the rate of its stress and the second, which is
  colder, at a third of that. The stress moves from the first bar to the second as they creep.
* **A cast** is a pair of numbers `(z, w)`. It creeps `exp z` times as fast as the reference metal
  and its damage rate is `exp w` times its creep rate. The pairs have any distribution, so any link
  between `z` and `w`. The score of a cast is the larger of `|z|` and `|w|`.
* **The link**: the creep strain is spread evenly from 0 to 1 and the ductility from 0.9 to 1.9.

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Part9.Example

/-! ## Two bars made from any cast -/

/-- How many times slower than the first bar each bar creeps. -/
noncomputable def slowness : Fin 2 → ℝ := ![1, 3]

theorem slowness_pos (i : Fin 2) : 0 < slowness i := by fin_cases i <;> simp [slowness]

/-- The stress in the bars at the time `t`, in the reference metal. -/
noncomputable def σ₂ : Fin 2 → ℝ → ℝ := Part7.Example.stress₂ 1 (1 / 2)

theorem rate_eq (i : Fin 2) (t : ℝ) :
    Part7.Example.rate₂ 1 (1 / 2) i t = σ₂ i t / slowness i := by
  fin_cases i <;> simp [σ₂, slowness, Part7.Example.rate₂, Part7.Example.stress₂]

/-- The two bars as an elastic structure with one displacement. -/
noncomputable def body : Part7.Solid (Fin 2) ℝ ℝ where
  φ _ := 1 / 2
  S _ := LinearMap.id
  Y _ := LinearMap.id
  s _ := 1
  φ_pos _ := by norm_num
  s_pos _ := one_pos
  symm _ _ _ := rfl
  coercive _ x := by simp [sq]

theorem run (T : ℝ) : body.IsRun (fun _ => LinearMap.id) (fun _ _ => 0) T
    (Part7.Example.strain₂ 1 (1 / 2)) σ₂ (Part7.Example.creep₂ 1 (1 / 2))
    (Part7.Example.rate₂ 1 (1 / 2)) where
  equil t _ v := by
    have h1 := Part7.Example.balance₂ 1 (1 / 2) t
    simp only [body, σ₂, Fin.sum_univ_two, LinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    linear_combination v / 2 * h1
  compat i t _ := by
    have h1 := Part7.Example.fit₂ 1 (1 / 2) i t
    simpa [body, σ₂] using h1
  cont i t _ := (Part7.Example.creep₂_deriv 1 (1 / 2) i t).continuousAt.continuousWithinAt
  rate i t _ := (Part7.Example.creep₂_deriv 1 (1 / 2) i t).hasDerivWithinAt

/-- **The component**: the bars for the time `T ≥ 0`, and the damage of the first bar. In a band of
the widths `(l, l')` the creep rate is within a factor `exp l` of the reference metal at the same
stress, and the damage rate within a factor `exp l'` of the creep rate. `f` says which two widths
belong to a label. -/
noncomputable def bars {L : Type*} (f : L → ℝ × ℝ) (T : NNReal) : Component ℝ L where
  Point := Fin 2
  Move := ℝ
  body := body
  load _ := LinearMap.id
  mismatch _ _ := 0
  time := T
  time_nonneg := T.coe_nonneg
  weight := ![2, 0]
  band l i _ := {q | ∃ b ∈ Icc (Real.exp (-(f l).1)) (Real.exp (f l).1),
    ∃ h ∈ Icc (Real.exp (-(f l).2)) (Real.exp (f l).2),
      q.2.1 = b * q.1 / slowness i ∧ q.2.2 = h * q.2.1}

/-- What the cast `(z, w)` does in the bars. -/
noncomputable def course {L : Type*} (f : L → ℝ × ℝ) (T : NNReal) (z : ℝ × ℝ) :
    (bars f T).Course where
  move t := Part7.Example.strain₂ 1 (1 / 2) (Real.exp z.1 * t)
  stress i t := σ₂ i (Real.exp z.1 * t)
  creep i t := Part7.Example.creep₂ 1 (1 / 2) i (Real.exp z.1 * t)
  rate i t := Real.exp z.1 • Part7.Example.rate₂ 1 (1 / 2) i (Real.exp z.1 * t)
  damageRate i t := Real.exp z.2 *
    (Real.exp z.1 * Part7.Example.rate₂ 1 (1 / 2) i (Real.exp z.1 * t))
  history := ⟨(run (Real.exp z.1 * T)).faster (Real.exp_pos _), fun i => by
    rw [mul_zero]
    exact Part7.Example.creep₂_start i⟩
  integrable := by
    refine Continuous.integrableOn_Icc ?_
    refine continuous_finsetSum _ fun i _ => ?_
    fun_prop

theorem course_staysIn {L : Type*} (f : L → ℝ × ℝ) (T : NNReal) {z : ℝ × ℝ} {l : L}
    (h : |z.1| ≤ (f l).1) (h' : |z.2| ≤ (f l).2) : (course f T z).StaysIn l := fun i t _ => by
  refine ⟨Real.exp z.1, ⟨Real.exp_le_exp.2 (abs_le.1 h).1, Real.exp_le_exp.2 (abs_le.1 h).2⟩,
    Real.exp z.2, ⟨Real.exp_le_exp.2 (abs_le.1 h').1, Real.exp_le_exp.2 (abs_le.1 h').2⟩, ?_, rfl⟩
  exact (congrArg _ (rate_eq i _)).trans (mul_div_assoc _ _ _).symm

/-- A bound of the gap for the stress `s`, the slowness `c`, the weight `v` and the widths `l`. -/
noncomputable def gapBound (s c v : ℝ) (l : ℝ × ℝ) : ℝ :=
  (Real.exp l.1 * (s + v * Real.exp l.2) ^ 2 / 4 + s * v * Real.exp l.2 / 2 +
    Real.exp l.1 * s ^ 2 / 4 - s ^ 2 / 2) / c

/-- The gap of the band is within the bound: a square that is not negative is left over. -/
theorem gap_le {s c v b h x : ℝ} {l : ℝ × ℝ} (hs : 0 ≤ s) (hc : 0 < c) (hv : 0 ≤ v)
    (hb : b ∈ Icc (Real.exp (-l.1)) (Real.exp l.1))
    (hh : h ∈ Icc (Real.exp (-l.2)) (Real.exp l.2)) :
    (b * x / c - s / c) * (s - x) + v * (h * (b * x / c)) ≤ gapBound s c v l := by
  have hb0 : 0 < b := (Real.exp_pos _).trans_le hb.1
  have hh0 : 0 < h := (Real.exp_pos _).trans_le hh.1
  have hq : b⁻¹ ≤ Real.exp l.1 := by
    rw [inv_le_comm₀ hb0 (Real.exp_pos _), ← Real.exp_neg]
    exact hb.1
  have h1 : s + v * h ≤ s + v * Real.exp l.2 := by nlinarith [mul_le_mul_of_nonneg_left hh.2 hv]
  have h2 : b * (s + v * h) ^ 2 ≤ Real.exp l.1 * (s + v * Real.exp l.2) ^ 2 :=
    mul_le_mul hb.2 (pow_le_pow_left₀ (by positivity) h1 2) (by positivity) (Real.exp_pos _).le
  have h3 : s * (s + v * h) ≤ s * (s + v * Real.exp l.2) := mul_le_mul_of_nonneg_left h1 hs
  have h4 : s ^ 2 * b⁻¹ ≤ s ^ 2 * Real.exp l.1 := mul_le_mul_of_nonneg_left hq (sq_nonneg s)
  have h5 : 0 ≤ b * (x - (s + v * h) / 2 - s * b⁻¹ / 2) ^ 2 := by positivity
  have h6 : b * (x - (s + v * h) / 2 - s * b⁻¹ / 2) ^ 2 = b * (s + v * h) ^ 2 / 4 +
      s * (s + v * h) / 2 + s ^ 2 * b⁻¹ / 4 - s ^ 2 -
        ((b * x - s) * (s - x) + v * (h * (b * x))) := by
    field_simp
    ring
  rw [gapBound, le_div_iff₀ hc]
  have h7 : ((b * x / c - s / c) * (s - x) + v * (h * (b * x / c))) * c =
      (b * x - s) * (s - x) + v * (h * (b * x)) := by
    field_simp
  rw [h7]
  linarith

/-- **The trial** for the bars: the run of the reference metal, with the factor 1. -/
noncomputable def trial {L : Type*} (f : L → ℝ × ℝ) (T : NNReal) (l : L) : (bars f T).Trial l where
  factor := 1
  move := Part7.Example.strain₂ 1 (1 / 2)
  stress := σ₂
  creep := Part7.Example.creep₂ 1 (1 / 2)
  rate := Part7.Example.rate₂ 1 (1 / 2)
  rest _ := 0
  gap i t := gapBound (σ₂ i t) (slowness i) ((![2, 0] : Fin 2 → ℝ) i) (f l)
  factor_pos := one_pos
  run := run T
  residual := by
    exact ⟨fun v => by simp, 0, fun i => (zero_add _).trans (Part7.Example.creep₂_start i)⟩
  gap_le := fun (i : Fin 2) t ht p hp => by
    obtain ⟨x, y, d⟩ := p
    obtain ⟨b, hb, h, hh, h2, h3⟩ := hp
    dsimp only at h2 h3
    subst h3 h2
    have h1 := gap_le (x := x) (Part7.Example.rate₂_mem ht.1.le i).1 (slowness_pos i)
      (show 0 ≤ (![2, 0] : Fin 2 → ℝ) i by fin_cases i <;> simp) hb hh
    change (b * x / slowness i - Part7.Example.rate₂ 1 (1 / 2) i t) * (σ₂ i t - x) +
      1 * ((![2, 0] : Fin 2 → ℝ) i * (h * (b * x / slowness i))) ≤ _
    rw [rate_eq, one_mul]
    exact h1
  integrable := by
    refine Continuous.integrableOn_Icc ?_
    refine continuous_finsetSum _ fun i _ => ?_
    unfold gapBound σ₂
    fun_prop

/-! ## The casts -/

/-- The score of a cast: the larger of its two deviations from the reference metal. -/
noncomputable def score (z : ℝ × ℝ) : ℝ := max |z.1| |z.2|

theorem measurable_score : Measurable score :=
  (measurable_fst.abs).max measurable_snd.abs

/-- One width for the creep rate and for the damage rate. -/
def both (l : ℝ) : ℝ × ℝ := (l, l)

variable (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P]

/-- Casts that are drawn one by one from the population `P` are exchangeable, whatever is measured
on them (A1). The casts `e i` are some of all casts, each once. -/
theorem drawn {κ ι : Type*} [Fintype κ] [Finite ι] {e : ι → κ} (he : Function.Injective e)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    Exchangeable (Measure.pi fun _ : κ => P) fun i z => f (z (e i)) :=
  exchangeable_of_independent (P := P.map f) (fun i => hf.comp (measurable_pi_apply (e i)))
    (fun i => (Measure.map_map hf (measurable_pi_apply (e i))).symm.trans
      (congrArg _ (measurePreserving_eval (fun _ : κ => P) (e i)).map_eq))
    ((iIndepFun_pi (μ := fun _ : κ => P) (X := fun _ => f) fun _ => hf.aemeasurable).precomp he)

/-- The casts of two groups of `n` tested ones and the new cast `none`. The group `b` and the new
cast, with the new one last. -/
def group (n : ℕ) (b : Bool) : Fin (n + 1) → Option (Bool × Fin n) :=
  Fin.lastCases none fun i => some (b, i)

theorem group_last (n : ℕ) (b : Bool) : group n b (Fin.last n) = none := Fin.lastCases_last

theorem group_castSucc {n : ℕ} (b : Bool) (i : Fin n) : group n b i.castSucc = some (b, i) :=
  Fin.lastCases_castSucc _

theorem group_injective (n : ℕ) (b : Bool) : Function.Injective (group n b) := fun i j => by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [group_last, group_castSucc]

/-- Of 20 casts 19 are tested. The twentieth has a score above all of them with a chance of at most
5 % (A2). -/
theorem twentieth_cast : (Measure.pi fun _ : Fin (19 + 1) => P).real
    {z | highest (fun i : Fin 19 => score (z i.castSucc)) 0 < score (z (Fin.last 19))} ≤
      1 / 20 := by
  have h := next_cast (drawn P (e := (id : Fin (19 + 1) → _)) Function.injective_id
    measurable_score)
    (fun i => measurable_score.comp (measurable_pi_apply i)) 0
  norm_num at h ⊢
  exact h

/-- Two casts after 38 tested ones: at most 5 % as well (A3). -/
theorem two_more_casts : (Measure.pi fun _ : Fin (38 + 2) => P).real {z | ∃ q : Fin 2, ∀ i : Fin 38,
    score (z (i.castAdd 2)) < score (z (q.natAdd 38))} ≤ 1 / 20 := by
  have h := several_casts (by norm_num)
    (drawn P (e := (id : Fin (38 + 2) → _)) Function.injective_id measurable_score)
    (fun i => measurable_score.comp (measurable_pi_apply i))
  norm_num at h ⊢
  exact h

/-- 59 casts: the chance that more than 5 % of all casts lie above the highest score is below 5 %
(B1). -/
theorem fiftynine_casts (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (Measure.pi fun _ : Fin 59 => Q).real {x | 0.05 < Q.real (Ioi (highest x 0))} < 0.05 :=
  (confidence Q (by norm_num)).trans_lt (by norm_num)

/-- The highest of 19 scores as a rule: for some population the next cast is above it with a chance
of more than 4.9 % (B2). -/
theorem nineteen_casts_at_best : ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ Q (Iic 0) = 0 ∧
    (∃ F : Finset ℝ, Q (F : Set ℝ)ᶜ = 0) ∧ 0.049 ≤ (Measure.pi fun _ : Fin (19 + 1) => Q).real
      {x | highest (fun i : Fin 19 => x i.castSucc) 0 < x (Fin.last 19)} := by
  obtain ⟨Q, h1, h2, h3, h4⟩ := no_better_rule (m := 19) (fun x => highest x 0)
    (show (0 : ℝ) < 0.001 by norm_num)
  exact ⟨Q, h1, h2, h3, by norm_num at h4 ⊢; exact h4⟩

/-! ## The damage of the bars -/

theorem course_both (T : NNReal) {z : ℝ × ℝ} {l : ℝ} (h : score z ≤ l) :
    (course both T z).StaysIn l :=
  course_staysIn both T ((le_max_left _ _).trans h) ((le_max_right _ _).trans h)

/-- A cast twice as fast as the reference metal, with twice its damage rate, is in a band of the
width `log 2` (C1). -/
theorem fast_cast (T : NNReal) : (course both T (Real.log 2, Real.log 2)).damage ≤
    (trial both T (Real.log 2)).bound :=
  (trial both T (Real.log 2)).damage_le (course_both T (by
    simp [score, abs_of_pos (Real.log_pos one_lt_two)]))

/-- 19 casts are tested. The chance that the bars of the next cast pass their bound for any time is
at most 5 % (C2). -/
theorem twentieth_component : (Measure.pi fun _ : Fin (19 + 1) => P).real {z | ∃ T : NNReal,
    (trial both T (highest (fun i : Fin 19 => score (z i.castSucc)) 0)).bound <
      (course both T (z (Fin.last 19))).damage} ≤ 1 / 20 := by
  have h := every_component (drawn P (e := (id : Fin (19 + 1) → _)) Function.injective_id
    measurable_score)
    (fun i => measurable_score.comp (measurable_pi_apply i)) 0 (fun T : NNReal => bars both T)
    (fun T z => course both T (z (Fin.last 19))) (fun T z l h => course_both T h)
    fun T l => trial both T l
  norm_num at h ⊢
  exact h

/-- 38 casts are tested. Two pairs of bars are made from two other casts. The chance that either
passes its bound is at most 5 % (C3). -/
theorem two_components (T : NNReal) : (Measure.pi fun _ : Fin (38 + 2) => P).real {z | ∃ q : Fin 2,
    (trial both T (highest (fun i : Fin 38 => score (z (i.castAdd 2))) 0)).bound <
      (course both T (z (q.natAdd 38))).damage} ≤ 1 / 20 := by
  have h := component_of_several_casts (drawn P (e := (id : Fin (38 + 2) → _))
    Function.injective_id measurable_score)
    (fun i => measurable_score.comp (measurable_pi_apply i)) (fun _ : Fin 2 => bars both T)
    (fun q z => course both T (z (q.natAdd 38))) (fun q z l h => course_both T (h q))
    fun _ l => trial both T l
  norm_num at h ⊢
  exact h

/-- The creep rate of 39 casts is measured and the ductility of 39 others. The next cast has one
number of each kind, and nothing is known about their link. The chance that its bars pass the bound
is at most 5 % (C4). -/
theorem two_groups : (Measure.pi fun _ : Option (Bool × Fin 39) => P).real {z | ∃ T : NNReal,
    (trial id T (highest (fun i => |(z (some (false, i))).1|) 0,
      highest (fun i => |(z (some (true, i))).2|) 0)).bound < (course id T (z none)).damage} ≤
        1 / 20 := by
  have h := unpaired_tests (drawn P (group_injective 39 false) measurable_fst.abs)
    (drawn P (group_injective 39 true) measurable_snd.abs)
    (fun i => measurable_fst.abs.comp (measurable_pi_apply _))
    (fun i => measurable_snd.abs.comp (measurable_pi_apply _)) 0 0
    (fun T : NNReal => bars id T) (fun T z => course id T (z none))
    (fun T z l l' h h' => by
      rw [group_last] at h h'
      exact course_staysIn id T h h') fun T l => trial id T l
  refine (measureReal_mono ?_).trans (h.trans (by norm_num))
  rintro z ⟨T, hT⟩
  refine ⟨T, ?_⟩
  have h1 : (fun i => |(z (some (false, i))).1|) =
      fun i : Fin 39 => |(z (group 39 false i.castSucc)).1| := by simp only [group_castSucc]
  have h2 : (fun i => |(z (some (true, i))).2|) =
      fun i : Fin 39 => |(z (group 39 true i.castSucc)).2| := by simp only [group_castSucc]
  rwa [h1, h2] at hT

/-- 59 casts are tested. The chance that more than 5 % of all casts have a damage above the bound
in the bars at some time is below 5 % (C5). -/
theorem share_of_components : (Measure.pi fun _ : Fin 59 => P).real {x | 0.05 < P.real
    {z | ∃ T : NNReal, (trial both T (highest (fun i => score (x i)) 0)).bound <
      (course both T z).damage}} < 0.05 :=
  (share_of_casts P measurable_score (by norm_num) (fun T : NNReal => bars both T)
    (fun T z => course both T z) (fun T _ _ h => course_both T h)
    fun T l => trial both T l).trans_lt (by norm_num)

/-! ## An unknown link -/

theorem ranks_Iic (v : ℝ) : ranks.real (Iic v) = max (min 1 v) 0 := by
  have h1 : ranks = volume.restrict (Ioc 0 1) := Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [h1, measureReal_restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    Real.volume_real_Ioc, sub_zero]

instance : NullSingletonClass ranks := by
  unfold ranks
  infer_instance

/-- A ductility that is spread evenly from 0.9 to 1.9. -/
noncomputable def ductility : Measure ℝ := ranks.map fun u => u + 0.9

instance : IsProbabilityMeasure ductility := by
  unfold ductility
  infer_instance

theorem ductility_Iic (v : ℝ) : ductility.real (Iic v) = max (min 1 (v - 0.9)) 0 := by
  rw [ductility, map_measureReal_apply (by fun_prop) measurableSet_Iic, ← ranks_Iic]
  congr 1
  ext u
  simp [le_sub_iff_add_le]

instance : NullSingletonClass ductility := ⟨fun x => by
  rw [ductility, Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
  have h1 : (fun u : ℝ => u + 0.9) ⁻¹' {x} = {x - 0.9} := by
    ext u
    exact eq_sub_iff_add_eq.symm
  rw [h1, measure_singleton]⟩

/-- The creep strain is spread evenly from 0 to 1. The limit for any link is 0.1. -/
theorem limit : riskLimit ranks ductility id = 0.1 := by
  have h1 : ∀ x, levelRisk ranks ductility id x =
      1 - max (min 1 x) 0 + max (min 1 (x - 0.9)) 0 := fun x => by
    have h2 := probReal_compl_eq_one_sub (μ := ranks) (measurableSet_Iic (a := x))
    rw [compl_Iic, ranks_Iic] at h2
    rw [levelRisk, ductility_Iic, ← h2]
    rfl
  refine le_antisymm ((riskLimit_le _ _ _ 1).trans (by rw [h1]; norm_num))
    (le_min (by norm_num) (le_ciInf fun x => ?_))
  rw [h1]
  rcases le_total 1 x with h | h <;> rcases le_total 1 (x - 0.9) with h' | h' <;>
    rcases le_total x 0 with h'' | h'' <;> rcases le_total (x - 0.9) 0 with h3 | h3 <;>
    simp only [h, h', h'', h3, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
    norm_num at * <;> linarith

/-- For independent quantities the failure probability is at most 0.1 as for any other link (D1). -/
theorem independent_link : (ranks.prod ductility).real {z | z.2 ≤ z.1} ≤ 0.1 := by
  have h := (failure_le (μ := ranks.prod ductility) measurable_fst measurable_snd monotone_id
    fun _ => le_rfl).2.1
  rwa [measurePreserving_fst.map_eq, measurePreserving_snd.map_eq, limit] at h

/-- Some link has the failure probability 0.1 (D2). -/
theorem worst_link_of_ranks : ∃ γ, IsLink γ ranks ductility ∧ failureProbability γ id = 0.1 :=
  limit ▸ exists_worst_link ranks ductility monotone_id

/-- Creep strain and ductility may have any rank correlation from -0.99 to 0.46, and the failure
probability can still be 0.1 (D3). -/
theorem correlation_no_help {r : ℝ} (h : r ∈ Icc (-0.99) 0.46) : ∃ γ, IsLink γ ranks ductility ∧
    failureProbability γ id = 0.1 ∧ rankCorrelation γ ranks ductility = r :=
  worst_link_with_correlation ranks ductility monotone_id limit.symm
    (le_trans (by norm_num) h.1) (h.2.trans (by norm_num))

/-- One analysis of the bars in the reference metal, under the steady load for the time 6, gives the
highest failure probability of the first bar when the creep factor is spread evenly from 0 to 1 and
the ductility from 0.9 to 1.9, for any link (E1). -/
theorem one_analysis_of_bars : ∃ γ, IsLink γ ranks ductility ∧
    failureProbability γ (gathered 1 6 (Part7.Example.rate₂ 1 (1 / 2) 0)) =
      riskLimit ranks ductility (gathered 1 6 (Part7.Example.rate₂ 1 (1 / 2) 0)) :=
  (one_analysis (T := 6) (by norm_num) zero_le_one (fun T' => run T') 0
    (fun T' => Continuous.intervalIntegrable (by fun_prop) _ _) ranks ductility).2.2.2

/-- Two independent standard normal quantities, the median damage 1/2, the scatters 1 and 1/2 of the
logarithms and the correlation 1/2 (F1). -/
theorem normal_link_of_bars : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
    {p | 1 * Real.exp (1 / 2 * (1 / 2 * p.1 + √(1 - (1 / 2) ^ 2) * p.2)) ≤
      1 / 2 * Real.exp (1 * p.1)} =
        normalShare (Real.log (1 / 2 / 1) / damageScatter 1 (1 / 2) (1 / 2)) :=
  normal_link ⟨by fun_prop, measurePreserving_fst.map_eq⟩
    ⟨by fun_prop, measurePreserving_snd.map_eq⟩ (indepFun_prod measurable_id measurable_id)
    (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)

end Part9.Example
