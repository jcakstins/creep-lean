module

public import CrackTipExponentNotes.Adaptation
public import CrackTipExponentNotes.Excess

/-!
# Cases with numbers

The mean exponent of the example and of the exercise, a decrease of the stress for which both limits
of Theorem A fail, and one case for each relation that is applied to a function.
-/

@[expose] public section

open Set Real

namespace CrackTipExponentNotes

/-- **Unloading, a case with numbers.** At constant state with the exponent 10 a rate starts at the
adapted rate, whose exponent is 5. After a decrease of `ln σ` by 1 it is below the adapted rate, and
with `N = 11` above the upper limit of Theorem A. -/
theorem unloadingCase : (10 : ℝ) * (-1) < 5 * (-1) ∧ (11 : ℝ) * (-1) < 10 * (-1) := by norm_num

/-- **Example with invented values.** `Π = 0.2`, the exponents 10 and 5, and twice the stress give a
mean exponent between 9.65 and 10. -/
theorem exampleMean : 9.65 ≤ 5 + 5 * ((1 - exp (-(0.2 * log 2))) / (0.2 * log 2)) ∧
    5 + 5 * ((1 - exp (-(0.2 * log 2))) / (0.2 * log 2)) ≤ 10 := by
  have l := log_two_lt_d9
  obtain ⟨a, b, -⟩ := meanLimits (m := 5) (d := 5) (P := 0.2) (X := log 2) (by norm_num)
    (by norm_num) (log_pos (by norm_num))
  exact ⟨by linarith, by linarith⟩

/-- **Exercise.** With `Π ≥ 14.5` the mean exponent is at most 5.5 when the stress is doubled and
the exponents are 10 and 5. -/
theorem exerciseMean {P : ℝ} (hP : 14.5 ≤ P) :
    5 + 5 * ((1 - exp (-(P * log 2))) / (P * log 2)) ≤ 5.5 := by
  have l := log_two_gt_d9
  have l0 : 0 < log 2 := log_pos (by norm_num)
  have hP0 : 0 < P := by linarith
  refine (meanLimits (m := 5) (d := 5) (by norm_num) hP0 l0).2.2.trans ?_
  have : 5 / (P * log 2) ≤ 0.5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The group of the example: `h = 100`, 300 MPa, 150,000 MPa and `ω = 1`. -/
theorem Example.elasticStrain_value : (1 : ℝ) * 100 * 300 / 150000 = 0.2 := by norm_num

/-- `solution` applied to numbers: the constant excess 1 satisfies `L' = 5 - 5 L`. -/
theorem Example.solution_applied : (1 : ℝ) = 1 * exp (-(5 * 2)) + 5 / 5 * (1 - exp (-(5 * 2))) :=
  solution (L := fun _ => 1) (d := 5) (P := 5) (X := 2) (by norm_num) (by norm_num) fun x _ =>
    (hasDerivAt_const x 1).congr_deriv (by norm_num)

/-- `criterionHigh` applied to numbers: the constant excess 0.1 satisfies `L' = 5 - 50 L`, with the
exponent 5 of the adapted rate and the stress that rises by `ln σ = 2`. -/
theorem Example.criterionHigh_applied :
    (∀ x ∈ Icc (0 : ℝ) 2, (0 : ℝ) ≤ 0.1 ∧ (0.1 : ℝ) ≤ 0.1 ∧ exp 0.1 ≤ 1.11) ∧
      |((5 : ℝ) * 2 + (0.1 - 0.1)) / 2 - 5| ≤ 0.1 / 2 :=
  criterionHigh (L := fun _ => 0.1) (P := fun _ => 50) (d := 5) two_pos (by norm_num)
    (fun x _ => (hasDerivAt_const x _).congr_deriv (by norm_num)) (by norm_num) le_rfl
    fun _ _ => by norm_num

/-- `criterionLow` applied to numbers: without adaptation the excess is `5 x`, and the exponent is
that at constant state, 10. -/
theorem Example.criterionLow_applied :
    (5 + 5 : ℝ) - 0.05 * 5 ≤ (5 * 1 + 5 * 1) / 1 ∧ ((5 : ℝ) * 1 + 5 * 1) / 1 ≤ 5 + 5 :=
  criterionLow (L := fun x => 5 * x) (P := fun _ => 0) one_pos le_rfl (by norm_num)
    (fun x _ => ((hasDerivAt_id' x).const_mul 5).congr_deriv (by norm_num)) (by norm_num)
    (fun _ _ => le_rfl) fun _ _ => by norm_num

/-- The logarithm of the stress rises at the rate 2. The exponent is 5 at constant state and 3 for
the adapted rate. Creep at constant stress removes the excess at 4 times its value. The excess is 0
at the start and approaches 1. -/
theorem Example.excess_applied :
    HasDerivAt (fun u : ℝ => 6 * u + (1 - exp (-(4 * u))) - 3 * (2 * u))
      ((5 - 3) * 2 + -(4 * (1 - exp (-(4 * 1))))) 1 := by
  have linear : ∀ k u : ℝ, HasDerivAt (fun u : ℝ => k * u) k u := fun k u => by
    simpa using (hasDerivAt_id u).const_mul k
  refine excess (x := fun u => 2 * u) (y := fun u => 6 * u + (1 - exp (-(4 * u))))
    (S := fun x => 3 * x) (linear 2 1) ?_ (linear 3 _)
  exact ((linear 6 1).add ((linear 4 1).fun_neg.exp.const_sub 1)).congr_deriv (by ring)

/-- `delay` applied to numbers: `L = -x` with `d = 2`, `P = 8` and `z = 3/8` at `x = 0`. -/
theorem Example.delay_applied : ∀ᶠ u in nhdsWithin (0 : ℝ) (Ioi 0), -u < 0 :=
  delay (L := fun u => -u) (z := fun _ => 3 / 8) (d := 2) (P := 8) (by simp)
    ((hasDerivAt_neg' 0).congr_deriv (by norm_num)) (by norm_num)

end CrackTipExponentNotes
