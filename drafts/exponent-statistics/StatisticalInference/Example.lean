module

public import StatisticalInference.ExactTest
public import StatisticalInference.Prediction

/-!
# Examples with numbers

Each theorem is applied to a case in which all its conditions hold together.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace StatisticalInference

section Curves

/-- Common curve `- exp u`: the exponent increases with stress. The heat has the strength 1/2 and
the exponent constant 1/10. At equal life its exponent is 1.1 times that of the average heat
(`equalLife`). -/
theorem Example.exponent_applied (x y : ℝ) (same : lnLife (fun u => -Real.exp u) 0 0 0 y =
    lnLife (fun u => -Real.exp u) 0 (1 / 2) (1 / 10) x) :
    exponent (lnLife (fun u => -Real.exp u) 0 (1 / 2) (1 / 10)) x =
      11 / 10 * exponent (lnLife (fun u => -Real.exp u) 0 0 0) y := by
  have anti : StrictAnti fun u => -Real.exp u := fun x y h => neg_lt_neg (Real.exp_lt_exp.2 h)
  have h := (equalLife (anti.strictAntiOn univ) (mem_univ _) (mem_univ _)).2 same
  linarith

/-- The same heat: at the life that the average heat has at the stress `x = 1`, the logarithm of the
strength ratio is 1/2 - 1/11 and not 1/2 (`strengthAtLife`). -/
theorem Example.strengthAtLife_applied (x : ℝ)
    (same : lnLife (fun u => -Real.exp u) 0 (1 / 2) (1 / 10) x = -Real.exp 1) :
    x - 1 = 1 / 2 - 1 / 11 := by
  have anti : StrictAnti fun u => -Real.exp u := fun x y h => neg_lt_neg (Real.exp_lt_exp.2 h)
  rw [strengthAtLife (anti.strictAntiOn univ) (by norm_num) (mem_univ _) (mem_univ _) same]
  norm_num

/-- The same heat is not described by one strength between the stresses 0 and 1 (`oneStrengthIff`).
-/
theorem Example.oneStrengthIff_applied :
    ¬ ∃ s, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ x, (1 + 1 / 10) * (x - 1 / 2) ∈ Ioo (0 : ℝ) 1 →
    lnLife (fun u => -Real.exp u) 0 (1 / 2) (1 / 10) x = -Real.exp y → x - y = s := by
  have anti : StrictAnti fun u => -Real.exp u := fun x y h => neg_lt_neg (Real.exp_lt_exp.2 h)
  rw [oneStrengthIff (anti.strictAntiOn _) one_pos (by norm_num)]
  norm_num

/-- Two heats with `m = ±1` and `d / (1 + d) = ±1`: their strength ratio changes with life, and the
sum of squares of ln strength between them is the same at the two lives `y = 0` and `y = 2`. -/
theorem Example.equalFit_otherConstants :
    ((1 : ℝ) - 0 * 1) ^ 2 + (-1 - 0 * -1) ^ 2 = (1 - 2 * 1) ^ 2 + (-1 - 2 * -1) ^ 2 ∧
    ((1 : ℝ) - 0 * 1) - (-1 - 0 * -1) ≠ (1 - 2 * 1) - (-1 - 2 * -1) := by norm_num

lemma exponentSquare (u : ℝ) : exponent (fun u => -(5 * u + u ^ 2)) u = 5 + 2 * u := by
  have h1 : HasDerivAt (fun u : ℝ => -(5 * u + u ^ 2)) (-(5 + 2 * u)) u := by
    simpa using (((hasDerivAt_id' u).const_mul 5).fun_add (hasDerivAt_pow 2 u)).fun_neg
  rw [exponent, h1.deriv, neg_neg]

/-- Common exponent `5 + 2 x`, `d = 1/10`. The exponent of the heat is 5.5 at the reference stress.
At `x = 1` it differs from 1.1 times the common exponent by at most 0.22 (`equalStress`). -/
theorem Example.exponent_applied_2 : exponent (lnLife (fun u => -(5 *
    u + u ^ 2)) 0 0 (1 / 10)) 0 = 5.5 ∧
    |exponent (lnLife (fun u => -(5 * u + u ^ 2)) 0 0 (1 / 10)) 1 - (1 + 1 / 10) * 7| ≤ 0.22 := by
  have h := equalStress (P := fun u => -(5 * u + u ^ 2)) (S := univ) (c := 0) (d := 1 / 10) (x := 1)
    (L := 2) (fun y _ z _ => by
      rw [exponentSquare, exponentSquare, show 5 + 2 * y - (5 + 2 * z) = 2 * (y - z) by ring,
          abs_mul]
      norm_num) (mem_univ _) (mem_univ _)
  rw [exponentSquare, exponentSquare] at h
  refine ⟨h.1.trans (by norm_num), ?_⟩
  have h2 := h.2
  norm_num [abs_of_pos] at h2 ⊢
  exact h2

/-- The same curve at `x = 1`: a small `d` changes the exponent 7 by `9 d`, which is `1.29 d` of it.
-/
theorem Example.exponent_applied_3 : HasDerivAt (fun d => exponent (lnLife (fun u => -(5 *
    u + u ^ 2)) 0 0 d) 1) 9 0 := by
  have h : HasDerivAt (exponent fun u => -(5 * u + u ^ 2)) 2 1 := by
    have e : (exponent fun u => -(5 * u + u ^ 2)) = fun u => 5 + 2 * u := funext exponentSquare
    rw [e]
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul 2).const_add 5
  refine (equalStressSlope (c := 0) h).congr_deriv ?_
  rw [exponentSquare]; norm_num

/-- The same heat is not described by one factor on time. -/
theorem Example.timeIff_applied : ¬ ∃ k, ∀ x ∈ Ioo (-1 : ℝ) 1,
    lnLife (fun u => -(5 * u + u ^ 2)) 0 0 (1 / 10) x = -(5 * x + x ^ 2) + k := by
  rw [timeIff (by norm_num) (by rw [exponentSquare]; norm_num)]
  norm_num

/-- A heat with `c = 1/2` has the exponent 3/2 and 1.5 times the stress at the life at which the
average heat has the exponent 1. -/
theorem Example.differentEnergies_applied :
    exponent (lnLife (fun u => -Real.exp u) (1 / 2) 0 0) (Real.log (3 / 2)) = 3 / 2 ∧
      Real.exp (Real.log (3 / 2) - 0) = 3 / 2 := by
  have h := differentEnergies (c := 1 / 2) (x := Real.log (3 / 2)) (y := 0) (by
    simp only [lnLife, add_zero, one_mul, sub_zero, Real.exp_zero]
    rw [Real.exp_log (by norm_num)]; norm_num)
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp [exponentOfHeat, exponentExp]; norm_num
  · norm_num

/-- Constant exponent 5: a factor on time with the logarithm 1 and a factor on strength with the
logarithm 1/5 give the same life at every stress (`constantExponent`). -/
theorem Example.constantExponent_applied (x : ℝ) :
    lnLife (fun u => 10 - 5 * u) 1 0 0 x = lnLife (fun u => 10 - 5 * u) 0 (1 / 5) 0 x :=
  constantExponent.2 (by norm_num) x

/-- A heat with `m = 0` and `d = 1/2`, and a reference stress that is larger by the factor `e^3`:
the new `m` is `-1`. -/
theorem Example.otherReference_applied (x : ℝ) :
    lnLife (fun u => -Real.exp u) 0 0 (1 / 2) x =
      lnLife (fun u => -Real.exp (u + 3)) 0 (-1) (1 / 2) (x - 3) := by
  rw [otherReference (b := 3) (by norm_num)]
  norm_num

/-- Two heats with `m = 0` and the exponents 1 and 3/2 times that of the average heat. -/
theorem Example.otherReferenceDiffers_applied :
    (0 : ℝ) - 0 / (1 + 0) * 3 ≠ 0 - (1 / 2) / (1 + 1 / 2) * 3 := fun h =>
  absurd ((otherReferenceDiffers (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)

end Curves

section Examples

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Every set of orders is an event. -/
local instance everyOrder (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Distribution of `n` independent values, each normal with mean 0 and standard deviation 1. -/
noncomputable abbrev normal (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

lemma normal_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (normal n).map (fun x h => x (σ h)) = normal n :=
  (measurePreserving_arrowCongr' (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1) σ.symm
    (MeasurableEquiv.refl ℝ) fun _ => MeasurePreserving.id _).map_eq

/-- The same values together with `B` random permutations, all or those of a subgroup `G`. -/
noncomputable abbrev withDraws (n B : ℕ) (G : Type := Equiv.Perm (Fin n)) [MeasurableSpace G] :
    Measure ((Fin n → ℝ) × (Fin B → G)) := (normal n).prod (uniformOn univ)

lemma drawn (n B : ℕ) (G : Type := Equiv.Perm (Fin n)) [MeasurableSpace G] [Fintype G]
    [MeasurableSingletonClass G] [Nonempty G] : DrawnAtRandom (withDraws n B G) Prod.fst Prod.snd :=
        by
  intro d A hA
  have h1 : {ω : (Fin n → ℝ) × (Fin B → G) | ω.1 ∈ A ∧ ω.2 = d} = A ×ˢ {d} := by
    ext; simp
  have h2 : {ω : (Fin n → ℝ) × (Fin B → G) | ω.1 ∈ A} = A ×ˢ univ := by
    ext; simp
  rw [h1, h2, measureReal_prod_prod, measureReal_prod_prod]
  have h3 : (uniformOn univ : Measure (Fin B → G)).real {d} =
      1 / Fintype.card (Fin B → G) := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
    simp
  rw [h3]; simp [div_eq_mul_inv]

lemma drawn_perm {n B : ℕ} {G : Type} [MeasurableSpace G] [Finite G] [Nonempty G] {𝒴 : Type*}
    [MeasurableSpace 𝒴] {f : (Fin n → ℝ) → 𝒴} (hf : Measurable f) (σ : Equiv.Perm (Fin n)) :
    (withDraws n B G).map (fun ω => f fun h => ω.1 (σ h)) =
      (withDraws n B G).map fun ω => f ω.1 := by
  have h1 : (withDraws n B G).map Prod.fst = normal n := by
    rw [Measure.map_fst_prod]; simp
  have m1 : Measurable fun (x : Fin n → ℝ) h => x (σ h) := by fun_prop
  have h2 := Measure.map_map (μ := withDraws n B G) (hf.comp m1) measurable_fst
  have h3 := Measure.map_map (μ := withDraws n B G) hf measurable_fst
  rw [h1, ← Measure.map_map hf m1, normal_perm] at h2
  rw [h1] at h3
  exact h2.symm.trans h3

/-- Four normal values, the difference between the first two and the last two, and `B` random
permutations (`permutationTest`). The program uses `B` = 5,000. -/
theorem Example.permutationTest_applied (B : ℕ) :
    (withDraws 4 B).real {ω | pValue |ω.1 0 + ω.1 1 - ω.1 2 - ω.1 3|
    (fun b => |ω.1 ((ω.2 b)⁻¹ 0) + ω.1 ((ω.2 b)⁻¹ 1) - ω.1 ((ω.2 b)⁻¹ 2) - ω.1 ((ω.2 b)⁻¹ 3)|)
      ≤ 0.05} ≤ 0.05 :=
  permutationTest (withDraws 4 B) (X := Prod.fst) (π := Prod.snd) (act := fun σ x h => x (σ⁻¹ h))
    (T := fun x => |x 0 + x 1 - x 2 - x 3|) measurable_fst (by fun_prop) (fun _ => by fun_prop)
    (fun _ _ _ => rfl) (fun σ => drawn_perm measurable_id σ⁻¹) (drawn 4 B) (by norm_num)

/-- Two parameters of four compositions. -/
def content : Fin 4 → Fin 2 → ℝ := ![![0, 1], ![1, 0], ![2, 0], ![3, 1]]

/-- Four values with the error 1/10. -/
noncomputable def measured (x : Fin 4 → ℝ) (h : Fin 4) : ℝ × ℝ := (x h, 1 / 10)

lemma measurable_measured : Measurable measured := by unfold measured; fun_prop

/-- Values that do not depend on the two parameters: one of the parameters is declared with a
probability of at most 5 % (`familyError`). -/
lemma exampleError (B : ℕ) : (withDraws 4 B).real {ω | ∃ k ∈ (Finset.univ : Finset (Fin 2)),
    pValue |effect (fun _ => 1 / 5) (measured ω.1) fun h => content h k|
      (fun b => ‖fun j => effect (fun _ => 1 / 5) (measured ω.1) fun h => content (ω.2 b h) j‖)
      ≤ 0.05} ≤ 0.05 :=
  familyError (withDraws 4 B) (Y := fun ω => measured ω.1) (s := fun _ => 1 / 5)
    (C := fun _ => content) (measurable_measured.comp measurable_fst) measurable_const
    measurable_const (fun _ _ => rfl)
    (fun σ => drawn_perm (f := fun x : Fin 4 → ℝ => (measured x,
      fun (h : Fin 4) (k : (Finset.univ : Finset (Fin 2))) => content h k))
      (measurable_measured.prodMk measurable_const) σ)
    ((drawn 4 B).part _ (f := fun x => (measured x, content))
      (measurable_measured.prodMk measurable_const)) (by norm_num)

/-- Two grades with two compositions each. -/
def twoGrades : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- Every set of orders that keep the grades is an event. -/
local instance : MeasurableSpace (keeping twoGrades) := ⊤

/-- Values that differ by 5 between the grades and do not depend on the parameters: one of the
parameters is declared with a probability of at most 5 % (`withinGrades`). -/
theorem Example.withinGrades_applied (B : ℕ) :
    (withDraws 4 B (keeping twoGrades)).real {ω | ∃ k ∈ (Finset.univ : Finset (Fin 2)),
    pValue |effectWithin twoGrades (fun _ => 1 / 5) (measured fun h => ω.1 h + 5 *
        (twoGrades h : ℕ))
        fun h => content h k|
      (fun b => ‖fun j => effectWithin twoGrades (fun _ => 1 / 5)
        (measured fun h => ω.1 h + 5 * (twoGrades h : ℕ)) fun h => content ((ω.2 b).val h) j‖)
      ≤ 0.05} ≤ 0.05 := by
  have move : ∀ σ ∈ keeping twoGrades, ∀ h, twoGrades (σ h) = twoGrades h := fun _ hσ => hσ
  have m1 : Measurable fun (x : Fin 4 → ℝ) h => x h + 5 * ((twoGrades h : ℕ) : ℝ) := by fun_prop
  refine withinGrades (withDraws 4 B (keeping twoGrades)) (g := twoGrades) (π := Prod.snd)
    (D := fun ω h => ω.1 h + 5 * ((twoGrades h : ℕ) : ℝ)) (E := measured) (s := fun _ => 1 / 5)
    (C := fun _ => content) (m1.comp measurable_fst) measurable_const measurable_measured
    measurable_const (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun σ hσ => ?_)
    ((drawn 4 B (keeping twoGrades)).part _
      (f := fun x => (fun h => x h + 5 * ((twoGrades h : ℕ) : ℝ), content))
      (m1.prodMk measurable_const)) (by norm_num)
  have h := drawn_perm (B := B) (G := keeping twoGrades) (f := fun x : Fin 4 → ℝ =>
    (fun h => x h + 5 * ((twoGrades h : ℕ) : ℝ),
      fun (h : Fin 4) (k : (Finset.univ : Finset (Fin 2))) => content h k))
    (m1.prodMk measurable_const) σ
  simpa only [move σ hσ] using h

/-- With a second evaluation that always declares the effect, and the further criterion always met,
the bound remains (`everyVariant`). -/
theorem Example.everyVariant_applied (B : ℕ) :
    (withDraws 4 B).real {ω | ∃ k ∈ (Finset.univ : Finset (Fin 2)), ∀ v : Bool,
    (v = true → pValue |effect (fun _ => 1 / 5) (measured ω.1) fun h => content h k|
      (fun b => ‖fun j => effect (fun _ => 1 / 5) (measured ω.1) fun h => content (ω.2 b h) j‖)
      ≤ 0.05) ∧ 0.05 ≤ (fun _ => (1 : ℝ)) ω} ≤ 0.05 :=
  everyVariant (withDraws 4 B) (planned := true) (gain := fun _ _ _ => 1)
    (declared := fun v k ω => v = true → pValue |effect (fun _ => 1 / 5) (measured ω.1)
      fun h => content h k| (fun b => ‖fun j => effect (fun _ => 1 / 5) (measured ω.1)
        fun h => content (ω.2 b h) j‖) ≤ 0.05) (by simpa using exampleError B)

omit [IsProbabilityMeasure P] in
/-- Five groups and three quantities give 15 families. With the level 5 % for each of them the
probability of any false declaration is at most 75 %. -/
theorem Example.severalFamilies_applied (E : Fin 5 × Fin 3 → Set Ω)
    (h : ∀ f, P.real (E f) ≤ 0.05) : P.real (⋃ f, E f) ≤ 0.75 :=
  (severalFamilies P h).trans (by norm_num [Fintype.card_prod])

omit [IsProbabilityMeasure P] in
/-- With the level 0.05/15 for each family it is at most 5 %. The word "established" has this
meaning. -/
theorem Example.severalFamilies_applied_2 (E : Fin 5 × Fin 3 → Set Ω)
    (h : ∀ f, P.real (E f) ≤ 0.05 / 15) :
    P.real (⋃ f, E f) ≤ 0.05 :=
  (severalFamilies P h).trans (by norm_num [Fintype.card_prod])

/-- Two tests, one for each parameter, with the level 5 %: one of them or both declare their
parameter with a probability of at most 10 %. -/
theorem Example.severalFamilies_applied_3 (B : ℕ) : (withDraws 4 B).real (⋃ k : Fin 2, {ω |
    pValue |effect (fun _ => 1 / 5) (measured ω.1) fun h => content h k|
      (fun b => ‖fun j => effect (fun _ => 1 / 5) (measured ω.1) fun h => content (ω.2 b h) j‖)
      ≤ 0.05}) ≤ 0.1 := by
  refine (severalFamilies (withDraws 4 B) (α := 0.05) fun k => ?_).trans (by norm_num)
  refine le_trans (measureReal_mono ?_) (exampleError B)
  exact fun ω h => ⟨k, Finset.mem_univ k, h⟩

/-- Two heats and three tests, observed once and simulated `B` times: strengths, activation energies
and scatter are independent and normal. -/
noncomputable abbrev repeated (B : ℕ) :
    Measure (Fin (B + 1) → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 3 → ℝ)) :=
  Measure.pi fun _ => (normal 2).prod ((normal 2).prod (normal 3))

/-- The limit is the largest simulated value (`‖·‖`), so that `m = B` in `oneStrength`. -/
lemma exampleLimit (B : ℕ) (heat : Fin 3 → Fin 2) (x z : Fin 3 → ℝ) :
    (repeated B).real {ω | ‖fun b : Fin B =>
        (lives (fun _ u => -5 * u) heat x z (ω b.succ) 0) ^ 2‖ <
      (lives (fun _ u => -5 * u) heat x z (ω 0) 0) ^ 2} ≤ 1 / (B + 1) := by
  have h := oneStrength (repeated B) (F := fun _ u => -5 * u) (heat := heat) (x := x) (z := z)
    (R := fun i ω => ω i) (ratio := fun y => y 0 ^ 2) (m := B)
    (limit := fun ω => ‖fun b : Fin B => (lives (fun _ u => -5 * u) heat x z (ω b.succ) 0) ^ 2‖)
    (fun _ => by fun_prop) (fun i => measurable_pi_apply i) (by fun_prop)
    (iIndepFun_pi (X := fun _ r => r) fun _ => aemeasurable_id)
    (fun i => by
      rw [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ 0).map_eq]) le_rfl
    (fun ω => by
      rw [Finset.filter_true_of_mem]
      · simp
      · intro b _
        exact (le_abs_self _).trans (norm_le_pi_norm (fun b : Fin B =>
          (lives (fun _ u => -5 * u) heat x z (ω b.succ) 0) ^ 2) b))
  rwa [sub_self, zero_add] at h

/-- With 200 simulated data sets the observed value is the largest with a probability of at most
1/201. This example applies `rankTest`, `simulatedLimit` and `oneStrength`. -/
theorem Example.exampleLimit_applied : (repeated 200).real {ω | ‖fun b : Fin 200 =>
    (lives (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 0, 0] (ω b.succ) 0) ^ 2‖ <
      (lives (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 0, 0] (ω 0) 0) ^ 2} ≤ 1 / 201 := by
  refine (exampleLimit 200 ![0, 0, 1] ![4, 5, 5] ![0, 0, 0]).trans ?_
  norm_num

/-- Correlated constants of two heats from two independent normal values for each: the factor on
time is the first value `a`, the strength is `a + b`, and the activation energy is `b`. -/
def correlated (r : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 3 → ℝ)) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 3 → ℝ) :=
  (r.1, r.1 + r.2.1, r.2.1, r.2.2)

/-- `equalExponents` for these constants and the curve `ln t = -5 u`, with 200 simulated data sets
and the largest simulated value as the limit: probability at most 1/201. -/
theorem Example.equalExponents_applied : (repeated 200).real {ω | ‖fun b : Fin 200 =>
    (livesEqual (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 1,
        0] (correlated (ω b.succ)) 0) ^ 2‖ <
      (livesEqual (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 1, 0] (correlated (ω 0)) 0) ^ 2}
        ≤ 1 / 201 := by
  have mc : Measurable correlated := by unfold correlated; fun_prop
  have h := equalExponents (repeated 200) (F := fun _ u => -5 * u) (heat := ![0, 0, 1])
    (x := ![4, 5, 5]) (z := ![0, 1, 0]) (R := fun i ω => correlated (ω i)) (ratio := fun y => y 0 ^
        2)
    (m := 200) (limit := fun ω => ‖fun b : Fin 200 => (livesEqual (fun _ u => -5 * u) ![0, 0, 1]
      ![4, 5, 5] ![0, 1, 0] (correlated (ω b.succ)) 0) ^ 2‖)
    (fun _ => by fun_prop) (fun i => mc.comp (measurable_pi_apply i)) (by fun_prop)
    (iIndepFun_pi (X := fun _ r => correlated r) fun _ => mc.aemeasurable)
    (fun i => by
      have e (j : Fin 201) : (repeated 200).map (fun ω => correlated (ω j)) =
          ((normal 2).prod ((normal 2).prod (normal 3))).map correlated := by
        have one := (measurePreserving_eval
          (fun _ : Fin 201 => (normal 2).prod ((normal 2).prod (normal 3))) j).map_eq
        rw [← one, Measure.map_map mc (measurable_pi_apply j)]
        rfl
      rw [e, e]) le_rfl
    (fun ω => by
      rw [Finset.filter_true_of_mem]
      · simp
      · intro b _
        exact (le_abs_self _).trans (norm_le_pi_norm (fun b : Fin 200 => (livesEqual
          (fun _ u => -5 * u) ![0, 0, 1] ![4, 5, 5] ![0, 1, 0] (correlated (ω b.succ)) 0) ^ 2) b))
  exact h.trans (by norm_num)

/-- Six tests of two heats, observed once and simulated `B` times. The scatter is normal. -/
noncomputable abbrev scattered (B : ℕ) : Measure (Fin (B + 1) → EuclideanSpace ℝ (Fin 6)) :=
  Measure.pi fun _ => (normal 6).map (WithLp.toLp 2)

/-- Heat of each of the six tests. -/
def heatOf : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

/-- Logarithm of the stress of each test. -/
def stressOf : Fin 6 → ℝ := ![4, 5, 6, 4, 5, 6]

/-- Terms of a straight line, as powers of the logarithm of the stress and of the temperature
variable. -/
def straight : Finset (ℕ × ℕ) := {(0, 0), (1, 0)}

/-- The single pair of the two heats. -/
def onePair : Finset (Fin 2 × Fin 2) := {(0, 1)}

/-- Logarithms of the lives for the strengths `m` and the common curve `10 - 5 u`. -/
noncomputable def sixLives (m : Fin 2 → ℝ) (e : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun i => 10 - 5 * (stressOf i - m (heatOf i)) + 1 / 2 * e i

/-- Two heats whose strengths differ by a factor of at most 10, three stresses each. The p value for
one strength is at most 1 % with a probability of at most 1 % (`testWithBounds` and
`oneStrengthExact`). The program uses `B` = 999. `⨅` is the smallest value over all differences. -/
lemma exampleExact (B : ℕ) {m : Fin 2 → ℝ} (hm : m 1 - m 0 ∈ Icc (-Real.log 10) (Real.log 10)) :
    (scattered B).real {ω | pValue
      ((∑ j ∈ onePair, 1 * ⨅ δ : Icc (-Real.log 10) (Real.log 10),
          rest (together heatOf stressOf 0 straight ∅ j δ) (select heatOf j (sixLives m (ω 0)))) /
        rest (own heatOf stressOf 0 straight) (sixLives m (ω 0)))
      (fun b => partsRatio onePair (fun _ => 1) (select heatOf) (leastOf heatOf stressOf 0 straight
          ∅)
        (own heatOf stressOf 0 straight) (ω b.succ)) ≤ 0.01} ≤ 0.01 := by
  refine oneStrengthExact (scattered B) (c := fun _ => ()) (w := fun _ => 1)
    (C := leastOf heatOf stressOf 0 straight ∅) (D := Icc (-Real.log 10) (Real.log 10)) (ε := fun i
        ω => ω i) (σ := fun _ => 1 / 2)
    (y := fun ω => sixLives m (ω 0)) (found := fun ω j => ⨅ δ : Icc (-Real.log 10) (Real.log 10),
      rest (together heatOf stressOf 0 straight ∅ j δ) (select heatOf j (sixLives m (ω 0))))
    (β := fun _ _ p => if p = (0, 0) then 10 else -5) (κ := fun _ _ _ => 0) (m := fun _ => m)
    (by decide) (by decide) (fun _ _ => rfl) (fun _ _ => zero_le_one) (fun _ _ δ _ => leastOf_le δ)
    (fun i => measurable_pi_apply i) (iIndepFun_pi (X := fun _ r => r) fun _ => aemeasurable_id)
    (fun i => by rw [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ 0).map_eq])
    (fun _ j hj => ?_) (fun _ => by norm_num) (fun ω i => ?_)
    (fun ω j _ δ hδ => ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact rest_nonneg _ _⟩
      (⟨δ, hδ⟩ : Icc (-Real.log 10) (Real.log 10))) (by norm_num)
  · rw [Finset.mem_singleton.1 hj]; exact hm
  · simp only [lnLife, straight, sixLives]
    rw [Finset.sum_insert (by decide)]
    simp
    ring

/-- The second heat has the higher strength, by a factor of e = 2.7. -/
theorem Example.exampleExact_applied : (scattered 999).real {ω | pValue
      ((∑ j ∈ onePair, 1 * ⨅ δ : Icc (-Real.log 10) (Real.log 10),
          rest (together heatOf stressOf 0 straight ∅ j δ)
            (select heatOf j (sixLives ![0, 1] (ω 0)))) /
        rest (own heatOf stressOf 0 straight) (sixLives ![0, 1] (ω 0)))
      (fun b => partsRatio onePair (fun _ => 1) (select heatOf) (leastOf heatOf stressOf 0 straight
          ∅)
        (own heatOf stressOf 0 straight) (ω b.succ)) ≤ 0.01} ≤ 0.01 := by
  refine exampleExact 999 ?_
  have h : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, sub_zero, mem_Icc]
  exact ⟨by linarith, h⟩

/-- Logarithms of the lives if the second heat has lives longer by a factor of e at every stress. -/
noncomputable def longerLives (e : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 fun i => 10 - 5 * stressOf i + (if heatOf i = 1 then 1 else 0) + 1 / 2 * e i

/-- One factor on time. The difference of the ln strengths is zero, so that each pair has one fit,
and the limit is calculated with the space of this fit. -/
theorem Example.exampleExact_applied_2 : (scattered 999).real {ω | pValue
      ((∑ j ∈ onePair, 1 * rest (together heatOf stressOf 0 straight {(0, 0)} j 0)
          (select heatOf j (longerLives (ω 0)))) /
        rest (own heatOf stressOf 0 straight) (longerLives (ω 0)))
      (fun b => partsRatio onePair (fun _ => 1) (select heatOf)
        (fun j => together heatOf stressOf 0 straight {(0, 0)} j 0)
        (own heatOf stressOf 0 straight) (ω b.succ)) ≤ 0.01} ≤ 0.01 := by
  refine oneStrengthExact (scattered 999) (c := fun _ => ()) (w := fun _ => 1) (D := {0})
    (C := fun j => together heatOf stressOf 0 straight {(0, 0)} j 0) (ε := fun i ω => ω i)
    (σ := fun _ => 1 / 2) (y := fun ω => longerLives (ω 0))
    (found := fun ω j => rest (together heatOf stressOf 0 straight {(0, 0)} j 0)
      (select heatOf j (longerLives (ω 0))))
    (β := fun _ _ p => if p = (0, 0) then 10 else -5) (κ := fun _ k _ => if k = 1 then 1 else 0)
    (single := {(0, 0)}) (m := fun _ _ => 0) (by decide) (by decide) (fun _ _ => rfl)
    (fun _ _ => zero_le_one) (fun _ _ δ hδ => by rw [mem_singleton_iff.1 hδ])
    (fun i => measurable_pi_apply i) (iIndepFun_pi (X := fun _ r => r) fun _ => aemeasurable_id)
    (fun i => by rw [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ 0).map_eq])
    (fun _ _ _ => by simp) (fun _ => by norm_num) (fun ω i => ?_)
    (fun ω j _ δ hδ => by rw [mem_singleton_iff.1 hδ]) (by norm_num)
  simp only [lnLife, straight, longerLives]
  rw [Finset.sum_insert (by decide)]
  simp
  ring

/-- Three normal values, each predicted by the mean of the others (`newComposition`). -/
theorem Example.newComposition_applied :
    ∫ x : Fin 3 → ℝ, (∑ i, (x i - (∑ j, x j - x i) / 2) ^ 2) / (Fintype.card (Fin 3) : ℝ)
    ∂(normal 3) = ∫ x : Fin 3 → ℝ, (x 2 - (∑ j, x j - x 2) / 2) ^ 2 ∂(normal 3) := by
  have one : ∀ i, MemLp (fun x : Fin 3 → ℝ => x i) 2 (normal 3) := fun i =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 3 => gaussianReal 0 1) i)
  refine newComposition (normal 3) (Z := fun x => x)
    (loss := fun x i => (x i - (∑ j, x j - x i) / 2) ^ 2) measurable_id (fun i => by fun_prop)
    (fun σ => by rw [normal_perm]; exact Measure.map_id.symm)
    (fun σ z i => by rw [Equiv.sum_comp σ z]) (fun i => ?_) 2
  have all : MemLp (fun x : Fin 3 → ℝ => ∑ j, x j) 2 (normal 3) :=
    memLp_finsetSum _ fun j _ => one j
  have := ((one i).sub ((all.sub (one i)).const_mul (1 / 2))).integrable_sq
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

/-- Truth and error independent and normal, prediction 0 (`largestPossible`). -/
theorem Example.largestPossible_applied :
    ∫ ω : ℝ × ℝ, (ω.1 + ω.2 - 0) ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
    ∫ ω : ℝ × ℝ, (ω.1 - 0) ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) +
      ∫ ω : ℝ × ℝ, ω.2 ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine largestPossible _ ?_ ?_ ?_
  · simp only [sub_zero]
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving measurePreserving_fst
  · exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving measurePreserving_snd
  · simp only [sub_zero]
    rw [integral_prod_mul (fun x : ℝ => x) fun y : ℝ => y, integral_id_gaussianReal, zero_mul]

/-- Two grades with two compositions each. The values 0, 0, 1, 1 depend on the grade only. The other
composition of the grade predicts every value exactly, and the fraction is 1. If the whole grade is
left out, the prediction is the value of the other grade, and the fraction is 0. So a large fraction
for compositions left out says nothing about a new grade. -/
theorem Example.share_limits : share 1 ![0, 0, 1, 1] ![0, 0, 1, 1] (others 1 ![0, 0, 1, 1]) = 1 ∧
    share 1 ![0, 0, 1, 1] ![1, 1, 0, 0] ![1, 1, 0, 0] = 0 := by
  constructor
  · simp [share]
  · simp [share, Fin.sum_univ_four]; norm_num

/-- Against the mean of the others, a prediction with half the error of the reference is better, and
its error is smaller by 50 % (`shareIff`). -/
theorem Example.shareIff_applied : 0 < share 1 ![0, 2] ![1, 1] ![2, 0] ∧
    0.5 ≤ 1 - √(1 - share 1 ![0, 2] ![1, 1] ![2, 0]) := by
  have h := shareIff (w := 1) (v := ![0, 2]) (guess := ![1, 1]) (reference := ![2, 0]) (g := 0.5)
    (by simp)
  refine ⟨h.1.2 (by norm_num [Fin.sum_univ_two]), h.2.2 ?_⟩
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by simp)]
  norm_num [Fin.sum_univ_two]

/-- Two compositions: the part that is not predicted is four times as large if it is referred to the
variance (`shareOfVariance`). For 43, 23 and 17 compositions the factor is 1.05, 1.09 and 1.13. -/
theorem Example.shareOfVariance_applied :
    1 - share (fun _ : Fin 2 => 1) ![0, 1] ![0, 1 / 2] (fun _ => mean (fun _ => 1) ![0, 1]) =
    (2 / (2 - 1)) ^ 2 * (1 - share (fun _ : Fin 2 => 1) ![0, 1] ![0, 1 / 2]
      (others (fun _ => 1) ![0, 1])) := by
  simpa using shareOfVariance (w := fun _ : Fin 2 => 1) (v := ![0, 1]) (guess := ![0, 1 / 2])
    one_ne_zero (fun _ => rfl) (by simp)

/-- The values are equal to the second parameter. The first has no effect of its own, is correlated
with the second, and its slope is -1/2 (`singleParameter`). -/
theorem Example.singleParameter_applied : slope 1 ![-1, -1, 1, 1] ![1, 1, -1, 1] = -1 / 2 := by
  have h := singleParameter (w := 1) (c₁ := ![-1, -1, 1, 1]) (c₂ := ![1, 1, -1, 1])
    (v := ![1, 1, -1, 1]) (e := 0) (a := 0) (b₁ := 0) (b₂ := 1) (by simp)
    (by simp [cov, mean, Fin.sum_univ_four]; norm_num) (by simp)
  rw [h]
  simp [cov, mean, Fin.sum_univ_four]
  norm_num

/-- Four tests at the stresses -1, 0, 0, 1 with the values 0, 0, 1, 1. The line through them has the
smallest sum of squares (`sharesOfVariance`). -/
theorem Example.sharesOfVariance_applied :
    share 1 ![0, 0, 1, 1] ![0, 1 / 2, 1 / 2, 1] (fun _ => mean 1 ![0, 0, 1, 1]) ∈
    Icc (0 : ℝ) 1 := by
  refine (sharesOfVariance (S := Submodule.span ℝ {fun _ => 1, ![-1, 0, 0, 1]})
    (Submodule.subset_span (by simp)) ?_ ?_ ?_).2.2
  · refine Submodule.mem_span_pair.2 ⟨1 / 2, 1 / 2, ?_⟩
    funext i; fin_cases i <;> norm_num
  · intro q hq
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hq
    simp [Fin.sum_univ_four]
    nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2)]
  · simp [mean, Fin.sum_univ_four]; norm_num

/-- The same four tests. Stress alone gives a share of 1/2. The first two tests are of one heat and
the last two of another, and the heat alone gives a share of 1. So the remainder of the first share
is not the share of the heat, if the heats were tested at different stresses. -/
theorem Example.share_half : share 1 ![0, 0, 1, 1] ![0, 1 / 2, 1 / 2, 1] (fun _ => mean 1 ![0, 0,
    1, 1]) = 1 / 2 ∧
    share 1 ![0, 0, 1, 1] (fun i => ![0, 1] ((![0, 0, 1, 1] : Fin 4 → Fin 2) i))
      (fun _ => mean 1 ![0, 0, 1, 1]) = 1 := by
  constructor
  · simp [share, mean, Fin.sum_univ_four]; norm_num
  · simp [share, Fin.sum_univ_four]

/-- A constant and a line fitted to the values 0 and 2 at the stresses 0 and 1, with the sum of
squares in the place of the likelihood (`largerModel`). -/
theorem Example.largerModel_applied (a : ℝ) :
    (0 - (0 + 0 * 2 : ℝ)) ^ 2 + (2 - (0 + 1 * 2)) ^ 2 ≤ (0 - a) ^ 2 + (2 - a) ^ 2 :=
  largerModel (f := fun a : ℝ => (0 - a) ^ 2 + (2 - a) ^ 2)
    (g := fun c : ℝ × ℝ => (0 - (c.1 + 0 * c.2)) ^ 2 + (2 - (c.1 + 1 * c.2)) ^ 2)
    (embed := fun a => (a, 0)) (best := (0, 2)) (fun a => by ring)
    (fun c => by norm_num; positivity) a

/-- 709 tests and ten constants in each of two models: the difference of AICc is that of the
deviances (`aiccDifference`). -/
theorem Example.aiccDifference_applied : aicc 1340 709 10 - aicc 1409 709 10 = -69 :=
  ((aiccDifference 1340 1409 709 10 10).2 rfl).trans (by norm_num)

end Examples

end StatisticalInference
