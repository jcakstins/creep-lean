module

public import Part7.Example.TwoBars
public import Part9.Component
public import Part9.Factor
public import Part9.NormalLink
public import Part9.Strength
public import Part9.Time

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
* **The scatter**: the reference metal has the ductility 10 in every state. A cast has the life
  ratio `exp z` and the ductility ratio `exp w`, or a strength that is lognormal.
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

/-! ## The scatter that the bars pass on -/

/-- The damage of the first bar in the reference metal, whose ductility is 10 in every state. -/
noncomputable def barDamage (T : ℝ) : ℝ :=
  ∫ t in 0..T, 1 * ‖Part7.Example.rate₂ 1 (1 / 2) 0 t‖ / 10

/-- The creep rate of the first bar falls with time, so its mean damage rate does not rise (G2). -/
theorem bar_slowing : Slowing barDamage := by
  refine slowing_of_rate (fun t _ => by positivity) (fun a ha b hb hab => ?_) fun T =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 := Part7.Example.rate₂_mem (le_of_lt ha) 0
  have h2 := Part7.Example.rate₂_mem (le_of_lt hb) 0
  have h3 : Part7.Example.rate₂ 1 (1 / 2) 0 b ≤ Part7.Example.rate₂ 1 (1 / 2) 0 a := by
    have h4 : Part7.Example.fading b ≤ Part7.Example.fading a :=
      Real.exp_le_exp.2 (by linarith)
    change 1 / 2 + 1 / 2 * Part7.Example.fading b ≤ 1 / 2 + 1 / 2 * Part7.Example.fading a
    linarith
  rw [Real.norm_of_nonneg (by linarith [h1.1, h1.2.1]),
    Real.norm_of_nonneg (by linarith [h2.1, h2.2.1])]
  linarith

theorem barDamage_deriv (T : ℝ) :
    HasDerivAt barDamage (1 * ‖Part7.Example.rate₂ 1 (1 / 2) 0 T‖ / 10) T :=
  intervalIntegral.integral_hasDerivAt_right (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.stronglyMeasurableAtFilter (by fun_prop) _ _) (by fun_prop)

theorem barDamage_pos {T : ℝ} (hT : 0 < T) : 0 < barDamage T := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => ?_) hT
  have h1 : 0 < Part7.Example.rate₂ 1 (1 / 2) 0 t := by
    change 0 < 1 / 2 + 1 / 2 * Real.exp _
    positivity
  have := norm_pos_iff.2 h1.ne'
  positivity

theorem barDamage_measurable : Measurable barDamage :=
  (continuous_iff_continuousAt.2 fun T => (barDamage_deriv T).continuousAt).measurable

/-- A cast that creeps twice as fast and has half the ductility: a quarter of the life in the test,
and twice the damage that the analysis has at the double time (G1). -/
theorem bar_of_cast (T : ℝ) :
    ∫ t in 0..T, 1 * ‖(2 : ℝ) • Part7.Example.rate₂ 1 (1 / 2) 0 (2 * t)‖ / (1 / 2 * 10) =
      castDamage barDamage T (1 / 2 / 2) (1 / 2) :=
  (damage_of_cast (T := T) two_pos one_half_pos (fun T' => run T') 0 fun _ => 10).2.2

/-- A cast with a third of the life of the reference metal and 0.8 of its ductility has between 1.25
and 3 times its damage (G3). -/
theorem bar_between {T : ℝ} (hT : 0 < T) :
    castDamage barDamage T (1 / 3) 0.8 ∈ Icc (1.25 * barDamage T) (3 * barDamage T) := by
  have h := between.1 bar_slowing hT one_pos one_pos (show (0 : ℝ) < 1 / 3 by norm_num)
    (show (0 : ℝ) < 0.8 by norm_num)
  rw [show castDamage barDamage T 1 1 = barDamage T by simp [castDamage]] at h
  norm_num at h ⊢
  exact h

/-- The weights of life and ductility in the bar at any time (G4). -/
theorem bar_weights {T : ℝ} (hT : 0 < T) : rateRatio barDamage (1 / 1 * T) ∈ Icc 0 1 :=
  (weights hT one_pos one_pos (barDamage_deriv _).differentiableAt
    (barDamage_pos (by positivity))).2 bar_slowing

/-- The two bars under twice the load, made of a metal with 3 times the modulus that creeps 4 times
and is damaged 5 times as fast at the same stress. Its redistribution time is a twelfth of that of
the first bars. At a twelfth of the time the logarithm of the damage of casts with lognormal ratios
has the same variance (G8). -/
theorem bar_level {T : ℝ} (hT : 0 < T) :
    Var[fun z : ℝ × ℝ => Real.log (castDamage
        (fun T' => ∫ t in 0..T', 5 * (‖(2 : ℝ) • σ₂ 0 (12 * t)‖ / 10)) (T / 12)
        (Real.exp z.1) (Real.exp z.2)); (gaussianReal 0 1).prod (gaussianReal 0 1)] =
      Var[fun z : ℝ × ℝ => Real.log (castDamage barDamage T (Real.exp z.1) (Real.exp z.2));
        (gaussianReal 0 1).prod (gaussianReal 0 1)] := by
  have h0 : ∀ T', body.IsRun (fun _ => LinearMap.id) (fun _ _ => 0) T'
      (Part7.Example.strain₂ 1 (1 / 2)) σ₂ (Part7.Example.creep₂ 1 (1 / 2))
      fun i t => σ₂ i t / slowness i := fun T' => by
    rw [← show Part7.Example.rate₂ 1 (1 / 2) = fun i t => σ₂ i t / slowness i from
      funext₂ rate_eq]
    exact run T'
  have h1 : ∀ T, barDamage T = ∫ t in 0..T, ‖σ₂ 0 t‖ / 10 := fun T => by
    simp only [barDamage, rate_eq]
    simp [slowness]
  have h := same_scatter (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) (θ := fun _ => 0)
    (f := fun i x => x / slowness i) (w := fun x => ‖x‖ / 10) (n := 1) (m := 1) (l := 2) (η := 3)
    (a := 4) (b := 5) (E := 1) (A := 1) (s := 1) (T := T) (T' := T / 12) (g := 12) two_pos
    three_pos four_pos (by norm_num) one_pos one_pos one_pos
    (fun i x q _ => by simp [mul_div_assoc])
    (fun x q hq => by simp [abs_of_pos hq, mul_div_assoc])
    h0 0 h1 (by norm_num) (fun _ => rfl) (by norm_num [redistributionTime]; ring)
  exact h.2.2.2.2 (fun x => barDamage_pos) hT _ _ (fun _ => Real.exp_pos _)
    (fun _ => Real.exp_pos _) (by fun_prop) (by fun_prop) inferInstance

theorem memLp_normal : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' 2 (by norm_num)

theorem variance_normal : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 :=
  variance_id_gaussianReal (μ := 0) (v := 1)

/-- Life ratio and ductility ratio are lognormal and independent, with the scatter 1 of their
logarithms. The variance of the logarithm of the damage of the bar is at most 2 (G5). -/
theorem bar_variance {T : ℝ} (hT : 0 < T) :
    Var[fun z : ℝ × ℝ => Real.log (castDamage barDamage T (Real.exp z.1) (Real.exp z.2));
      (gaussianReal 0 1).prod (gaussianReal 0 1)] ≤ 1 + 1 := by
  have h1 : MeasurePreserving Prod.fst ((gaussianReal 0 1).prod (gaussianReal 0 1))
    (gaussianReal 0 1) := measurePreserving_fst
  have h2 : MeasurePreserving Prod.snd ((gaussianReal 0 1).prod (gaussianReal 0 1))
    (gaussianReal 0 1) := measurePreserving_snd
  have h := damage_variance (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) bar_slowing
    barDamage_measurable (fun _ => barDamage_pos) hT (k := fun z => Real.exp z.1)
    (y := fun z => Real.exp z.2) (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _)
    (by fun_prop) (by fun_prop)
    (by simpa only [Real.log_exp, Function.comp_def] using
      memLp_normal.comp_measurePreserving h1)
    (by simpa only [Real.log_exp, Function.comp_def] using
      memLp_normal.comp_measurePreserving h2)
  simp only [Real.log_exp] at h
  refine h.trans (le_of_eq (congrArg₂ _ ?_ ?_))
  · exact (h1.variance_fun_comp (f := fun x => x) (by fun_prop)).trans variance_normal
  · exact (h2.variance_fun_comp (f := fun x => x) (by fun_prop)).trans variance_normal

/-- 19 casts are tested. The chance that the bar of the next cast has more damage at any time than
the highest scatter factor times the damage in the reference metal is at most 5 % (G6). -/
theorem twentieth_bar : (Measure.pi fun _ : Fin (19 + 1) => P).real {z | ∃ T : {T : ℝ // 0 < T},
    highest (fun i : Fin 19 => scatterFactor (Real.exp (z i.castSucc).1)
      (Real.exp (z i.castSucc).2)) 0 * barDamage T < castDamage barDamage T
        (Real.exp (z (Fin.last 19)).1) (Real.exp (z (Fin.last 19)).2)} ≤ 1 / 20 := by
  have h := untested_cast (k := fun i (z : Fin (19 + 1) → ℝ × ℝ) => Real.exp (z i).1)
    (y := fun i z => Real.exp (z i).2)
    (fun _ _ => Real.exp_pos _) (fun _ _ => Real.exp_pos _) (fun i => by fun_prop)
    (fun i => by fun_prop) (drawn P (e := (id : Fin (19 + 1) → _)) Function.injective_id
      (f := fun z => scatterFactor (Real.exp z.1) (Real.exp z.2))
      ((by fun_prop : Measurable fun z : ℝ × ℝ => 1 / Real.exp z.1).max (by fun_prop)))
    (fun _ : {T : ℝ // 0 < T} => bar_slowing) (T := fun T => T) (fun T => T.property) 0
  norm_num at h ⊢
  exact h

/-! ## One strength -/

/-- Two casts with the stress exponents 4 for the creep rate and 2 for the life. The second creeps
16 times as fast and lives a quarter of the time, so one strength for each explains both (H1). -/
theorem two_strengths : ∃ S : Fin 2 → ℝ, (∀ i, 0 < S i) ∧ ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ i, ∀ σ : ℝ, 0 < σ →
      (![1, 16] : Fin 2 → ℝ) i * σ ^ (4 : ℝ) = A * (σ / S i) ^ (4 : ℝ) ∧
      (![1, 1 / 4] : Fin 2 → ℝ) i * σ ^ (-2 : ℝ) = B * (σ / S i) ^ (-2 : ℝ) := by
  have h := (one_strength_iff (a := ![1, 16]) (b := ![1, 1 / 4]) (n := 4) (m := 2)
    (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp) (by norm_num)).out 1 3
  refine h.2 ⟨1, fun i => ?_⟩
  fin_cases i
  · simp
  · have h1 : (16 : ℝ) ^ (2 / 4 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    simp [h1]

theorem scatter_normal : √Var[fun x : ℝ => 0.1 * x; gaussianReal 0 1] = 0.1 := by
  rw [variance_const_mul, variance_normal, mul_one, Real.sqrt_sq (by norm_num)]

/-- A lognormal strength with the scatter 0.1: the test lives scatter by 0.8 and the ductilities by
0.2 if the stress exponents are 10 and 8 (H2). -/
theorem strength_scatter : √Var[fun x : ℝ => Real.log (lifeRatio 8 (Real.exp (0.1 * x)));
      gaussianReal 0 1] = 0.8 ∧
    √Var[fun x : ℝ => Real.log (ductilityRatio 10 8 (Real.exp (0.1 * x))); gaussianReal 0 1] =
      0.2 := by
  have h := test_scatter (μ := gaussianReal 0 1) (S := fun x => Real.exp (0.1 * x))
    (fun _ => Real.exp_pos _) 10 8
  simp only [Real.log_exp, scatter_normal] at h
  rw [h.2.2.1, h.2.2.2]
  norm_num [abs_of_pos, abs_of_neg]

/-- The damage of the bar then scatters by at most 0.8 (H3). -/
theorem bar_scatter {T : ℝ} (hT : 0 < T) : √Var[fun x : ℝ => Real.log (castDamage barDamage T
    (lifeRatio 8 (Real.exp (0.1 * x))) (ductilityRatio 10 8 (Real.exp (0.1 * x))));
      gaussianReal 0 1] ≤ 0.8 := by
  have h := component_scatter (μ := gaussianReal 0 1) bar_slowing barDamage_measurable
    (fun _ => barDamage_pos) hT (S := fun x => Real.exp (0.1 * x)) (fun _ => Real.exp_pos _)
    (by fun_prop) (by simpa only [Real.log_exp] using memLp_normal.const_mul 0.1) 10 8
  simp only [Real.log_exp, scatter_normal] at h
  refine h.trans (le_of_eq ?_)
  norm_num [abs_of_pos, abs_of_neg]

/-- Damage that grows as the square root of time. The logarithm of the life scatters by 1, and that
of the ductility by 1/2 in the opposite sense. The logarithm of the damage scatters by 1/4 (G7). -/
theorem root_scatter {T : ℝ} (hT : 0 < T) : √Var[fun x : ℝ => Real.log (castDamage
    (fun t => 0.1 * t ^ (1 / 2 : ℝ)) T (Real.exp x) (Real.exp (-(1 / 2) * x)));
      gaussianReal 0 1] = 1 / 4 := by
  have h := power_variance (μ := gaussianReal 0 1) (c := 0.1) (κ := 1 / 2) (by norm_num) hT
    (k := fun x => Real.exp x) (y := fun x => Real.exp (-(1 / 2) * x)) (fun _ => Real.exp_pos _)
    (fun _ => Real.exp_pos _) (by simpa only [Real.log_exp] using memLp_normal)
    (by simpa only [Real.log_exp] using memLp_normal.const_mul (-(1 / 2)))
  simp only [Real.log_exp] at h
  rw [covariance_const_mul_right, covariance_self (by fun_prop), variance_const_mul,
    variance_normal] at h
  rw [h, show (1 / 2 : ℝ) ^ 2 * 1 + (1 - 1 / 2) ^ 2 * ((-(1 / 2)) ^ 2 * 1) +
    2 * (1 / 2) * (1 - 1 / 2) * (-(1 / 2) * 1) = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- With the stress exponents 10 and 8 and damage that grows as the power 0.2 of time, casts whose
strengths scatter all have the same damage (H6). -/
theorem same_damage {T : ℝ} (hT : 0 < T) : Var[fun x : ℝ => Real.log (castDamage
    (fun t => 0.1 * t ^ (0.2 : ℝ)) T (lifeRatio 8 (Real.exp (0.1 * x)))
      (ductilityRatio 10 8 (Real.exp (0.1 * x)))); gaussianReal 0 1] = 0 := by
  refine ((power_strength (μ := gaussianReal 0 1) (c := 0.1) (κ := 0.2) (n := 10) (m := 8)
    (by norm_num) hT (by norm_num) (S := fun x => Real.exp (0.1 * x)) (fun _ => Real.exp_pos _)
    (by simpa only [Real.log_exp] using memLp_normal.const_mul 0.1)).2 ?_).2 (by norm_num)
  simp only [Real.log_exp]
  rw [variance_const_mul, variance_normal]
  norm_num

/-- With the stress exponents 10 and 8 a stronger cast has less damage in the bar if `κ` is above
0.2 (H4). -/
theorem bar_worst {T : ℝ} (hT : 0 < T) (h : 0.2 < rateRatio barDamage ((1 : ℝ) ^ (-10 : ℝ) * T)) :
    ∃ v < 0, HasDerivAt (fun x => Real.log (castDamage barDamage T (lifeRatio 8 (Real.exp x))
      (ductilityRatio 10 8 (Real.exp x)))) v (Real.log 1) := by
  have h1 := worst_strength (D := barDamage) (n := 10) (m := 8) hT one_pos (by norm_num)
    (barDamage_deriv _).differentiableAt (barDamage_pos (by positivity))
  exact ⟨_, h1.2.1.2 (by norm_num at h ⊢; exact h), h1.1⟩

/-- The failure probability of the bar is at most the share of the casts with a strength outside two
limits (H5). -/
theorem bar_failure {T : ℝ} (hT : 0 < T) : (gaussianReal 0 1).real {x | 1 ≤ castDamage barDamage T
    (lifeRatio 8 (Real.exp x)) (ductilityRatio 10 8 (Real.exp x))} ≤
      (gaussianReal 0 1).real {x | Real.exp x ≤ barDamage T ^ (1 / 8 : ℝ) ∨
        barDamage T ^ (-(1 / (10 - 8)) : ℝ) ≤ Real.exp x} :=
  (failure_of_strength bar_slowing hT (barDamage_pos hT) (by norm_num) (by norm_num)
    fun _ => Real.exp_pos _).2

/-- With the stress exponents 10 and 8, a bar that is held after loading to the stress 1 ends with a
damage that grows as the power 1/9 of time, and the logarithm of the damage changes with that of the
strength at the rate 8/9 (H7). -/
theorem held_bar_of_steel : Filter.Tendsto (rateRatio (heldDamage 10 8 1 2 1)) Filter.atTop
      (nhds (1 / 9)) ∧
    Filter.Tendsto (fun T => 10 * (1 - 8 / 10 -
      rateRatio (heldDamage 10 8 1 2 1) ((1.1 : ℝ) ^ (-10 : ℝ) * T))) Filter.atTop
        (nhds (8 / 9)) := by
  have h := held_bar (n := 10) (m := 8) (c := 1) (B := 2) (s₀ := 1) (by norm_num) (by norm_num)
    one_pos two_pos one_pos
  have h1 := h.2.2.1
  have h2 := h.2.2.2 1.1 (by norm_num)
  norm_num at h1 h2 ⊢
  exact ⟨h1, h2⟩

end Part9.Example
