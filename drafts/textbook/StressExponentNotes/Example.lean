module

public import StressExponentNotes.ClassicalModel
public import StressExponentNotes.Scaling
public import StressExponentNotes.StressDependence
public import StressExponentNotes.SumRule
public import StressExponentNotes.Temperature

/-!
# Cases with numbers

The numbers of the text, of its tables and of its exercises. The theorems `Example` show that the
conditions of a theorem can be met together.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponentNotes

/-- Twice the stress at the exponents 3 and 10, and twice a length with the sensitivity 2. -/
theorem multipleCase :
    (2 : ℝ) ^ (3 : ℝ) = 8 ∧ (2 : ℝ) ^ (10 : ℝ) = 1024 ∧ (2 : ℝ) ^ (2 : ℝ) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]; norm_num
  · rw [show (10 : ℝ) = (10 : ℕ) by norm_num, rpow_natCast]; norm_num
  · rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by exact_mod_cast rpow_natCast 2 2]; norm_num

/-- A strength with `θ = 30` kJ/mol decreases by 0.47 % per kelvin at 600 °C: `θ/(Rg T²)` in 1/K. -/
theorem decreaseCase :
    0.00465 < 30 / (0.008314 * (873.15 : ℝ) ^ 2) ∧
    30 / (0.008314 * (873.15 : ℝ) ^ 2) < 0.00475 := by
  constructor <;> norm_num

/-- **Definition.** The rate `σ^3 (σ/s)^7` with one strength `s`. It does not use the length. -/
def caseRate (σ : ℝ) (_ s : Unit → ℝ) : ℝ := σ ^ (10 : ℝ) * s () ^ (-7 : ℝ)

/-- `necessary` for `caseRate`. It has the exponent 10 and therefore depends on the strength, here
at 100. -/
theorem Example.necessary_applied :
    ∃ σ > 0, ∃ l' s' : Unit → ℝ, (∀ i, 0 < l' i) ∧ (∀ j, 0 < s' j) ∧
      caseRate σ l' s' ≠ caseRate σ (fun _ => 1) (fun _ => 100) := by
  refine necessary (R := caseRate) (m := 1) (n := 10) (x := 5) (fun c hc σ hσ l s _ hs => ?_)
    (fun σ hσ l s _ hs => ?_) (fun _ => one_pos) (fun _ => by norm_num) ?_ (by norm_num)
  · have h0 := hs ()
    have h1 := rpow_pos_of_pos hc 7
    simp only [caseRate]
    rw [mul_rpow hc.le hσ.le, div_rpow h0.le hc.le, rpow_neg hc.le,
      show (10 : ℝ) = (1 + 2) + 7 by norm_num, rpow_add hc]
    field_simp
  · exact mul_pos (rpow_pos_of_pos hσ _) (rpow_pos_of_pos (hs ()) _)
  · simpa only [caseRate, mul_comm] using powerSlope (B := (100 : ℝ) ^ (-7 : ℝ)) (p := 10)
      (by positivity) 5

/-- `excess` for the rate `2 σ^10` and the power 3: the slope is 7. -/
theorem Example.excess_applied :
    HasDerivAt (fun x => log ((fun σ : ℝ => 2 * σ ^ (10 : ℝ)) (exp x) / exp x ^ (3 : ℝ)))
      (10 - 3) 5 :=
  excess (R := fun σ : ℝ => 2 * σ ^ (10 : ℝ)) (fun x => by positivity) (powerSlope two_pos 5)

/-- The factor `2^(10.7 - 3)` of the example for heat C of Type 316H steel. -/
theorem factorCase : 207.5 < (2 : ℝ) ^ (7.7 : ℝ) ∧ (2 : ℝ) ^ (7.7 : ℝ) < 208.5 := by
  have e : ((2 : ℝ) ^ (7.7 : ℝ)) ^ 10 = 2 ^ 77 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num),
      show (7.7 : ℝ) * ((10 : ℕ) : ℝ) = ((77 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have p : (0 : ℝ) ≤ 2 ^ (7.7 : ℝ) := by positivity
  constructor
  · refine lt_of_pow_lt_pow_left₀ 10 p ?_
    rw [e]; norm_num
  · refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
    rw [e]; norm_num

/-- `screwScaled` for two dislocations of opposite sign in one cell, at 1.5 times the stress. -/
theorem Example.screwScaled_applied :
    screwForce 1 1 (1, 0) (fun i => (-1) ^ i) {0, 1} {(0, 0)} (1.5 * 2) (10 / 1.5)
      (fun i => (1.5 : ℝ)⁻¹ • ((i : ℝ), (i : ℝ))) 0
      = (1.5 : ℝ) • screwForce 1 1 (1, 0) (fun i => (-1) ^ i) {0, 1} {(0, 0)} 2 10
        (fun i => ((i : ℝ), (i : ℝ))) 0 :=
  screwScaled (by norm_num) 0

/-- `strengthForm` for the law `σ² sinh(σ/s)` of thermally activated glide with `m = 0`, at 140 and
20 MPa. -/
theorem Example.strengthForm_applied :
    (fun (σ : ℝ) (s : Unit → ℝ) => σ ^ (2 : ℝ) * sinh (σ / s ())) 140 (fun _ => 20)
      = 140 ^ (0 + 2 : ℝ) * (fun (σ : ℝ) (s : Unit → ℝ) => σ ^ (2 : ℝ) * sinh (σ / s ())) 1
        (fun _ => 20 / 140) :=
  strengthForm (R := fun (σ : ℝ) (s : Unit → ℝ) => σ ^ (2 : ℝ) * sinh (σ / s ())) (m := 0)
    (σ := 140) (s := fun _ => 20)
    (fun c hc σ hσ s _ => by
      simp only [mul_div_mul_left _ _ hc.ne', mul_rpow hc.le hσ.le, zero_add, mul_assoc])
    (by norm_num) fun _ => by norm_num

/-- `oneStrength` for the law `σ^3 (σ/s)^7` at 1.5 times the stress and the strength. -/
theorem Example.oneStrength_applied :
    (fun σ s : ℝ => 1 * σ ^ (3 : ℝ) * (σ / s) ^ (7 : ℝ)) (1.5 * 100) (1.5 * 200)
      = 1.5 ^ (3 : ℝ) * (fun σ s : ℝ => 1 * σ ^ (3 : ℝ) * (σ / s) ^ (7 : ℝ)) 100 200 :=
  ((oneStrength (B := 1) (k := 3) (β := 7) (x := 0) (z := 0) one_pos).2.2 1.5 (by norm_num) 100
    (by norm_num) 200 (by norm_num)).2.2

/-- `partialOnly` for one length and one strength: the sum `n + q - p` is 4 and not 3. -/
theorem Example.partialOnly_applied :
    HasDerivAt (fun x => kinkRate 1 (-1) (x, 0, 0)) 4 0 ∧ (4 : ℝ) + 0 - 0 ≠ 3 :=
  ⟨(partialOnly (Or.inl rfl) (Or.inr rfl)).2.1, by norm_num⟩

/-- `singleEntry` for the law `3 x + 7 (x - y)` of one strength with the exponent 10: its
sensitivity to the strength is -7. -/
theorem Example.singleEntry_applied :
    HasDerivAt (fun y => (fun x y : ℝ => 3 * x + 7 * (x - y)) 5 y) (-1 * (10 - (1 + 2))) 4 :=
  singleEntry (f := fun x y => 3 * x + 7 * (x - y)) (m := 1) (n := 10) (Or.inr rfl)
    (fun x y u => by ring)
    ((((hasDerivAt_id' (5 : ℝ)).const_mul 3).fun_add
      (((hasDerivAt_id' (5 : ℝ)).sub_const 4).const_mul 7)).congr_deriv (by norm_num))

/-- A threshold of 100 MPa at 150 MPa, and a threshold higher by 1 %: the rate decreases by the part
`1 - 0.98³`, about 5.9 %. -/
theorem thresholdCase :
    3 * (150 : ℝ) / (150 - 100) = 9 ∧ -3 * (100 : ℝ) / (150 - 100) = -6 ∧
    ((150 - 1.01 * 100) / (150 - 100) : ℝ) ^ 3 = 0.98 ^ 3 ∧ (0.0585 : ℝ) < 1 - 0.98 ^ 3 ∧
    1 - 0.98 ^ 3 < (0.0595 : ℝ) := by
  norm_num

/-- The rows of the table: threshold ratio `1 - 3/n` and factor `2^(n-3)`. -/
theorem thresholdTable :
    (1 - 3 / 5 : ℝ) = 0.4 ∧ |(1 - 3 / 7 : ℝ) - 0.57| < 0.005 ∧ (1 - 3 / 10 : ℝ) = 0.7 ∧
    (1 - 3 / 15 : ℝ) = 0.8 ∧ (2 : ℝ) ^ (5 - 3) = 4 ∧ (2 : ℝ) ^ (7 - 3) = 16 ∧
    (2 : ℝ) ^ (10 - 3) = 128 ∧ (2 : ℝ) ^ (15 - 3) = 4096 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

/-- `sameObstacle` for particles at the distance 200 nm. With `G b = 20,000` MPa nm they have the
strength 100 MPa. At the stress 140 MPa the creep rate is the fourth power of the 40 MPa above it.
Its sensitivity to the strength is -10 and that to the distance is 10. -/
theorem Example.sameObstacle_applied :
    HasDerivAt (fun y => 4 * log (140 - exp (log (20000 / exp y)))) 10 (log 200) := by
  have s : exp (log (20000 / exp (log 200))) = 100 := by
    rw [exp_log (by norm_num : (0 : ℝ) < 200), exp_log (by norm_num)]; norm_num
  have h : HasDerivAt (fun z => 4 * log (140 - exp z)) (-10) (log (20000 / exp (log 200))) := by
    have d := ((hasDerivAt_exp (log (20000 / exp (log 200)))).const_sub 140).log
      (by rw [s]; norm_num)
    refine (d.const_mul 4).congr_deriv ?_
    rw [s]; norm_num
  exact (sameObstacle (f := fun z => 4 * log (140 - exp z)) (by norm_num) h).congr_deriv
    (by norm_num)

/-- `ratio` for the rate `(σ/s₀)^5 (σ/s₁)^2`, at the second strength. -/
theorem Example.ratio_applied :
    HasDerivAt
      (fun z => (fun y : Fin 2 → ℝ => 5 * y 0 + 2 * y 1) fun i => 3 - Function.update ![1, 2] 1 z i)
      (-2) ((![1, 2] : Fin 2 → ℝ) 1) := by
  refine ratio (Φ := fun y : Fin 2 → ℝ => 5 * y 0 + 2 * y 1) 1 ?_
  simpa using ((hasDerivAt_id' (3 - 2 : ℝ)).const_mul 2).const_add (5 * (3 - 1))

/-- `solved` for the exponent 10, one length with 1.5 and one strength with -5.5. -/
theorem Example.solved_applied :
    (10 : ℝ) = 1 + 2 + ∑ _ : Unit, (1.5 : ℝ) - ∑ _ : Unit, (-5.5 : ℝ) :=
  (solved (β := fun _ : Unit => 5.5) (by norm_num)).1

/-- `frequency` for the rate `σ ω`, `m = 1`, without lengths and strengths: the remaining exponent
is 1. -/
theorem Example.frequency_applied :
    ∃ D : ℝ × (Empty → ℝ) × (Empty → ℝ) × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℝ × (Empty → ℝ) × (Empty → ℝ) × ℝ => q.1 + q.2.2.2) D
        (5, Empty.elim, Empty.elim, 2) ∧
      D (1, 0, 0, 0) = 1 := by
  let D := ContinuousLinearMap.fst ℝ ℝ ((Empty → ℝ) × (Empty → ℝ) × ℝ) +
    (ContinuousLinearMap.snd ℝ (Empty → ℝ) ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Empty → ℝ) ((Empty → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Empty → ℝ) × (Empty → ℝ) × ℝ)))
  have hD : HasFDerivAt (fun q : ℝ × (Empty → ℝ) × (Empty → ℝ) × ℝ => q.1 + q.2.2.2) D
      (5, Empty.elim, Empty.elim, 2) := D.hasFDerivAt
  have h := (frequency (m := 1) (Eventually.of_forall fun u => by simp only; ring) hD).2
    ⟨fun p => p.1, fun x l s w => rfl⟩
  exact ⟨D, hD, by simpa using h.2⟩

/-- `spacingTheta` for a modulus with `θ = 6` kJ/mol, whose logarithm is `11 + 6/(Rg T)`, at
900 K. -/
theorem Example.arrhenius_applied :
    HasDerivAt (fun T => log (exp (11 + 6 / (0.008314 * T)) * 0.25 / 100))
      (-6 / (0.008314 * 900 ^ 2)) 900 := by
  refine spacingTheta (G := fun T => exp (11 + 6 / (0.008314 * T))) (fun T => exp_pos _)
    (by norm_num) (by norm_num) ?_
  have h := (arrhenius (-6) (Rg := 0.008314) (T := 900) (by norm_num) (by norm_num)).const_add 11
  simp only [log_exp] at h ⊢
  simpa [neg_div] using h

/-- `formConstant` for the rate `7 σ^3/G^2`. -/
theorem Example.formConstant_applied :
    ∃ A, ∀ σ > 0, ∀ G > 0,
      (fun σ G : ℝ => 7 * σ ^ (1 + 2 : ℝ) / G ^ 2) σ G = A * σ ^ (1 + 2 : ℝ) / G ^ 2 :=
  formConstant (R := fun σ G : ℝ => 7 * σ ^ (1 + 2 : ℝ) / G ^ 2) (m := 1)
    (fun c hc σ hσ G hG => by rw [mul_rpow hc.le hσ.le]; ring)
    (fun c hc σ hσ G hG => by
      rw [mul_rpow hc.le hσ.le, rpow_add hc, rpow_one, rpow_two]; field_simp)

/-- `formPositive` for the rate `σ³/G² · (σ l/G) (σ/s)²` with one length and one strength, and
`b = 0.25`. -/
theorem Example.formPositive_applied :
    ∃ F : (Unit → ℝ) → (Unit → ℝ) → ℝ,
      ∀ σ > 0, ∀ G > 0, ∀ l s : Unit → ℝ, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
        (fun (σ G : ℝ) (l s : Unit → ℝ) =>
          σ ^ (1 + 2 : ℝ) / G ^ 2 * (σ * l () / G * (σ / s ()) ^ 2)) σ G l s =
        σ ^ (1 + 2 : ℝ) / G ^ 2 * F (fun i => σ * l i / (G * 0.25)) (fun j => σ / s j) :=
  formPositive (m := 1) (by norm_num)
    (fun c hc σ hσ G hG l s _ hs => by
      have := hs ()
      simp only
      rw [mul_div_mul_left _ _ hc.ne', mul_rpow hc.le hσ.le]
      field_simp)
    (fun c hc σ hσ G hG l s _ hs => by
      have := hs ()
      simp only
      rw [mul_div_mul_left _ _ hc.ne', mul_rpow hc.le hσ.le, rpow_add hc, rpow_one, rpow_two]
      field_simp)

/-- `commonFactor` for one dislocation with the velocity `σ²/s` at the strength `s = σ = 50`. The
strain is `10⁻³` times its path, and all stresses are doubled. -/
theorem Example.commonFactor_applied :
    Tendsto (fun t : ℝ => (fun q : ℝ => 1e-3 * q) ((fun t => 50 * t) ((2 : ℝ) ^ (1 : ℝ) * t)) / t)
      atTop (𝓝 ((2 : ℝ) ^ (1 : ℝ) * 0.05)) := by
  refine (commonFactor (K := Unit) (v := fun σ _ s _ => σ ^ 2 / s ()) (r := fun t => 50 * t)
    (σ := 50) (G := 6e4) (s := fun _ => 50) (by norm_num) (fun q => by norm_num)
    (fun t _ => ((hasDerivAt_id' t).const_mul (50 : ℝ)).congr_deriv (by norm_num)) ?_).2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp; norm_num

/-- `weightedMean` for two strengths with `β = 5, 2` and `θ = 30, 4` kJ/mol. -/
theorem Example.weightedMean_applied :
    ((438 : ℝ) - 280) / (10 - 3) = ∑ j : Fin 2, ![5, 2] j / (∑ i : Fin 2, ![5, 2] i) * ![30, 4] j :=
  (weightedMean (k := 3) (n := 10) (Q := 438) (QD := 280) (β := ![5, 2]) (θ := ![30, 4])
    (by simp [Fin.sum_univ_two]; norm_num) (by simp [Fin.sum_univ_two]; norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num)).1

/-- The numbers of the examples for one strength, in kJ/mol: `Q` for `θ = 30` and `θ = 6` at
`n = 10`, and for the heat with `n = 10.1` and `Q = 502` the `θ` that belongs to `QD = 280` and the
`QD` that belongs to `θ = 3.7`. -/
theorem lineCases : (280 : ℝ) + 30 * (10 - 3) = 490 ∧ (280 : ℝ) + 6 * (10 - 3) = 322 ∧
    |((502 : ℝ) - 280) / (10.1 - 3) - 31| < 0.5 ∧ |((502 : ℝ) - 3.7 * (10.1 - 3)) - 476| < 0.5 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-- Exercise 1, kJ/mol: the ratio of the differences is 2, the line for `θ = 6` is not met, its
bound is, and the activation free energy decreases by 15.5. -/
theorem exerciseBypass :
    ((414 : ℝ) - 400) / (12 - 5) = 2 ∧ (414 : ℝ) - 400 ≠ 6 * (12 - 5) ∧
    (414 : ℝ) - 400 ≤ 6 * (12 - 5) ∧
    ∀ g₁ g₂ : ℝ, (414 : ℝ) - 400 = 6 * (12 - 5) + (1 + 6 / 7.43) * (g₂ - g₁) →
      |g₂ - g₁ + 15.5| < 0.05 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun g₁ g₂ h => ?_⟩
  norm_num at h
  rw [abs_lt]; constructor <;> linarith

/-- The example of the textbook: `k = 3`, `g₀ = 155` and `QD = 280` kJ/mol, `S = S₀ = 850` MPa with
`θ = 4.33` kJ/mol, 300 MPa at 894.15 K. The exponent is 10.4, `Q` is 471 and the ratio
`(Q - QD)/(n - k)` 26 kJ/mol. At a higher stress `Q` is lower. -/
theorem linearBypassCase :
    let y := 0.008314 * (894.15 : ℝ)
    let n := 3 + 155 * 300 / (850 * y)
    let Q := fun σ : ℝ => 280 + 155 * (850 - σ) / 850 + 4.33 * 155 * 850 / (850 * y)
    |n - 10.4| < 0.05 ∧ |Q 300 - 471| < 0.5 ∧ |(Q 300 - 280) / (n - 3) - 26| < 0.5 ∧
    ∀ σ σ', σ < σ' → Q σ' < Q σ := by
  intro y n Q
  refine ⟨?_, ?_, ?_, fun σ σ' h => ?_⟩
  · simp only [n, y]; rw [abs_lt]; constructor <;> norm_num
  · simp only [Q, y]; rw [abs_lt]; constructor <;> norm_num
  · simp only [Q, n, y]; rw [abs_lt]; constructor <;> norm_num
  · simp only [Q]; linarith

/-- `linearBypass` for constant `d` and a strength with `θ = 0`. -/
theorem Example.linearBypass_applied :
    HasDerivAt
      (fun x => (fun _ => 0) 900 + 3 * x -
        155 * ((fun _ : ℝ => (850 : ℝ)) 900 - exp x) / 850 / (0.008314 * 900))
      (3 + 155 * exp 5 / (850 * (0.008314 * 900))) 5 :=
  (linearBypass (d := fun _ => 0) (S := fun _ => 850) (QD := 0) (θ := 0) (by norm_num) (by norm_num)
    (by simpa using hasDerivAt_const _ _) (by simpa using hasDerivAt_const _ _)).1

/-- At 850 K with `θ = 5` kJ/mol, `G/(Rg T) = 2` and 1 at `σ` and `2σ`, and `k = 3`: the exponent
falls from 5 to 4, and the ratio is 17 kJ/mol. -/
theorem bypassRatioCase :
    (3 : ℝ) + 2 = 5 ∧ (3 : ℝ) + 1 = 4 ∧ |0.008314 * (850 : ℝ) + 2 * 5 - 17| < 0.1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩; rw [abs_lt]; constructor <;> norm_num

/-- The example with `θ = 6`, `QD = 488`, `Qc = 230` kJ/mol, `k = 3` and `β = 7`. -/
theorem durationCase :
    (3 : ℝ) + 7 = 10 ∧ (488 : ℝ) + 7 * 6 = 530 ∧ ((530 : ℝ) - 230) / 10 = 30 := by
  norm_num

/-- `twoPowers` for the exponents 3 and 13 with equal constants, at the stress 1: the exponent is
below 13. -/
theorem Example.twoPowers_applied :
    (fun x => (3 : ℝ) +
      1 * exp x ^ (13 : ℝ) / (1 * exp x ^ (3 : ℝ) + 1 * exp x ^ (13 : ℝ)) * (13 - 3)) 0 < 13 :=
  ((twoPowers (A₁ := 1) (A₂ := 1) (a := 3) (c := 13) one_pos one_pos (by norm_num)).1 0).2.2.1

/-- Two mechanisms with the exponents 3 and 13 and equal rates: the exponent 8 and the increase 25.
At 1.04 times the stress the exponent is 8.97. -/
theorem equalRatesCase :
    (1 / 2 : ℝ) * 3 + 1 / 2 * 13 = 8 ∧ (1 / 2 : ℝ) * (3 - 8) ^ 2 + 1 / 2 * (13 - 8) ^ 2 = 25 ∧
    |3 + (1.04 : ℝ) ^ 13 / (1.04 ^ 3 + 1.04 ^ 13) * (13 - 3) - 8.97| < 0.005 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

/-- `meanExponent` for the exponent `3 + x` between 0 and 2: the mean is 4. -/
theorem Example.meanExponent_applied : (∫ x in (0 : ℝ)..2, (3 + x)) / (2 - 0) = 4 := by
  rw [meanExponent (f := fun x => 3 * x + x ^ 2 / 2) (by norm_num) (fun x _ => ?_) (by fun_prop)]
  · norm_num
  · have d := ((hasDerivAt_id' x).const_mul 3).fun_add ((hasDerivAt_pow 2 x).div_const 2)
    exact d.congr_deriv (by norm_num)

/-- `notIntegrable` for a constant rate function and `β = 7`. -/
theorem Example.notIntegrable_applied :
    ¬IntegrableOn (fun y : ℝ => y ^ ((7 : ℝ) - 1) * (fun _ => 1e-2) y) (Ioi 0) :=
  notIntegrable (φ := fun _ => 1e-2) (y₀ := 1) (by norm_num) (by norm_num) fun _ _ => rfl

/-- `variancePositive` for the exponents 3 and 13 with the shares 1/2. -/
theorem Example.variancePositive_applied :
    0 < ∑ i : Fin 2, (fun _ => (1 / 2 : ℝ)) i * ((![3, 13] : Fin 2 → ℝ) i - 8) ^ 2 :=
  variancePositive (w := fun _ => 1 / 2) 8 (fun _ => by norm_num) (i := 0) (j := 1) (by norm_num)

/-- A single power law with the exponent 10 from 69 to 241 MPa: the rate divided by `σ^3` increases
by the factor `(241/69)^7`. -/
theorem growthCase : (6000 : ℝ) < (241 / 69) ^ 7 := by norm_num

/-- The example with `β = 7`, `S = 129` and `s_m = 200` MPa: the range begins at 100 MPa, with the
exponent 6.5. -/
theorem halfCase :
    (200 : ℝ) * (129 - 1) ^ (-1 / 7 : ℝ) = 100 ∧ (100 / 200 : ℝ) ^ (7 : ℝ) = 1 / (129 - 1) ∧
    (3 : ℝ) + 7 * (1 / 2) = 6.5 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have e : (129 - 1 : ℝ) = 2 ^ (7 : ℝ) := by
      rw [show (7 : ℝ) = (7 : ℕ) by norm_num, rpow_natCast]
      norm_num
    rw [e, ← rpow_mul (by norm_num), show (7 : ℝ) * (-1 / 7) = -1 by norm_num, rpow_neg_one]
    norm_num
  · rw [show (7 : ℝ) = (7 : ℕ) by norm_num, rpow_natCast]; norm_num

/-- The exponents of the two examples with `k = 3`: a threshold of 100 MPa at 150, 200 and 400 MPa,
and thermal activation with `s = 20` MPa at 140 and 200 MPa, that is `y = 7` and `y = 10`. -/
theorem formCases :
    3 * (150 : ℝ) / (150 - 100) = 9 ∧ 3 * (200 : ℝ) / (200 - 100) = 6 ∧
    3 * (400 : ℝ) / (400 - 100) = 4 ∧
    |3 + 7 * cosh 7 / sinh 7 - 10| < 0.001 ∧ |3 + 10 * cosh 10 / sinh 10 - 13| < 0.001 := by
  have near {y : ℝ} (h7 : 7 ≤ y) (h10 : y ≤ 10) : |3 + y * cosh y / sinh y - (3 + y)| < 0.001 := by
    have p : 0 < sinh y := sinh_pos_iff.2 (by linarith)
    have e : cosh y - sinh y = exp (-y) := cosh_sub_sinh y
    have big : 1000 < exp y := by
      have h := exp_one_gt_d9
      have h1 : (2.7 : ℝ) ^ 7 < exp 1 ^ 7 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      rw [← exp_natCast_mul] at h1
      have h2 : exp (((7 : ℕ) : ℝ) * 1) ≤ exp y := exp_le_exp.2 (by simpa using h7)
      have h3 : (1000 : ℝ) < 2.7 ^ 7 := by norm_num
      exact h3.trans (h1.trans_le h2)
    have small : exp (-y) < 1 / 1000 := by
      rw [exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) big
    have hs : 499 < sinh y := by rw [sinh_eq]; linarith
    have r : 3 + y * cosh y / sinh y - (3 + y) = y * exp (-y) / sinh y := by
      rw [← e]
      field_simp
      ring
    have pos := exp_pos (-y)
    rw [r, abs_of_pos (by positivity), div_lt_iff₀ p]
    nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simpa using (by norm_num : (3 : ℝ) + 7 = 10) ▸ near (y := 7) le_rfl (by norm_num)
  · simpa using (by norm_num : (3 : ℝ) + 10 = 13) ▸ near (y := 10) (by norm_num) le_rfl

/-- The exponent of `mixed` for `e = 10⁻⁹` at 2, 10 and 30 times the threshold: 6.0, 3.4 and 9.7. It
decreases between the first two and increases between the last two. -/
theorem mixedCases :
    let n := fun u : ℝ =>
      (3 * u * (u - 1) ^ 2 + 10 * 1e-9 * u ^ 10) / ((u - 1) ^ 3 + 1e-9 * u ^ 10)
    |n 2 - 6| < 0.05 ∧ |n 10 - 3.4| < 0.05 ∧ |n 30 - 9.7| < 0.05 := by
  intro n
  refine ⟨?_, ?_, ?_⟩ <;> simp only [n] <;> rw [abs_lt] <;> constructor <;> norm_num

/-- Exercise 1: two rates with the ratio 512 at 100 and 200 MPa. The mean exponent is 9. The cubic
threshold law with this ratio has the threshold `600/7` MPa, with the exponents 21 and 5.25. -/
theorem exerciseThreshold : log 512 / log (200 / 100) = 9 ∧
    (∀ s : ℝ, s < 100 → (((200 - s) / (100 - s)) ^ 3 = 512 ↔ s = 600 / 7)) ∧
    3 * (100 : ℝ) / (100 - 600 / 7) = 21 ∧ 3 * (200 : ℝ) / (200 - 600 / 7) = 5.25 := by
  refine ⟨?_, fun s hs => ?_, by norm_num, by norm_num⟩
  · rw [show (512 : ℝ) = 2 ^ 9 by norm_num, show (200 / 100 : ℝ) = 2 by norm_num, log_pow]
    have : log 2 ≠ 0 := (log_pos one_lt_two).ne'
    field_simp; norm_num
  · have p : 0 < 100 - s := by linarith
    rw [show (512 : ℝ) = 8 ^ 3 by norm_num,
      pow_left_inj₀ (div_nonneg (by linarith) p.le) (by norm_num) (by norm_num), div_eq_iff p.ne']
    constructor <;> intro h <;> linarith

/-- Friction, reduced mobility and thermal activation with all constants one: the exponent of the
velocity is 1, 1 and 0. With a mobility of climb that is not on the list, the exponent is not 0. -/
theorem Example.velocities_applied :
    (CreepExponent.friction 1 1 1 : CreepExponent.Speed ℝ Unit Unit Unit).Power 1 ∧
    (reduced 1 1 1 10 : CreepExponent.Speed ℝ Unit Unit Unit).Power 1 ∧
    (CreepExponent.thermal 1 1 : CreepExponent.Speed ℝ Unit Unit (Fin 2)).Power 0 ∧
    ¬ CreepExponent.Speed.Power (F := ℝ) (Ω := Unit) (ι := Unit) (κ := Unit)
      (fun S _ _ f => ((1 * sinh (f.1 / (1 * S.strength ())), 1 * f.2), 0)) 0 :=
  ⟨CreepExponent.friction_power 1 1 1, reduced_power 1 1 1 10, CreepExponent.thermal_power 1 1,
    fun h => one_ne_zero (CreepExponent.thermal_climb h)⟩

/-- A strength that decreases like `exp (3/T)`, with the value 1 at `T = 1`. -/
lemma Example.decreasing :
    HasDerivAt (fun T : ℝ => exp (3 / (1 * T) - 3)) (-3 * 1 / (1 * 1 ^ 2)) 1 := by
  have h := ((StressExponent.inverse (-3) (c := 1) one_ne_zero one_ne_zero).sub_const 3).exp
  simp only [neg_neg] at h
  exact h.congr_deriv (by norm_num)

/-- Bypass with an activation free energy equal to `Rg T` at this stress: `k = 3`, `QD = 2`, `θ = 3`
and `Rg = T = 1`. The exponent is 4 and the apparent activation energy `2 + (1 + 6) = 9`. -/
theorem Example.bypassInverse_applied :
    HasDerivAt (fun x => -2 / (1 * 1) + 3 * x - 1 * 1 * (1 / exp x) / (1 * 1)) 4 0 ∧
    HasDerivAt (fun T => -2 / (1 * T) + 3 * 0 -
      exp (3 / (1 * T) - 3) * 1 * (exp (3 / (1 * T) - 3) / exp 0) / (1 * T)) 9 1 := by
  have h := bypassInverse (S := fun T => exp (3 / (1 * T) - 3)) (k := 3) (v := 1) (θ := 3) (x := 0)
    one_pos one_pos (StressExponent.inverse 2 one_ne_zero one_ne_zero)
    (Example.decreasing.congr_deriv (by norm_num))
  norm_num at h ⊢
  exact h

/-- Threshold law at twice the threshold: `k = 3`, `QD = 2`, `θ = 3` and `Rg = T = 1`. The apparent
activation energy is `2 + 3 · 3 = 11`, and `n - k = 6 - 3`. -/
theorem Example.thresholdEnergy_applied :
    HasDerivAt (fun T => -2 / (1 * T) + 3 * log (2 - exp (3 / (1 * T) - 3))) 11 1 ∧
    (3 : ℝ) * 2 / (2 - 1) - 3 = 3 * 1 / (2 - 1) := by
  have h := thresholdEnergy (S := fun T => exp (3 / (1 * T) - 3)) (k := 3) (θ := 3) (σ := 2)
    (by norm_num) (StressExponent.inverse 2 one_ne_zero one_ne_zero)
    (Example.decreasing.congr_deriv (by norm_num))
  norm_num at h ⊢
  exact h

end StressExponentNotes
