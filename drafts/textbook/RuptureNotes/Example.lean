module

public import RuptureNotes.Evaluation

/-!
# Cases with numbers

The conditions of the theorems can be met together, and the numbers of the text and of the
exercises.
-/

open Set Real MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace RuptureNotes

/-- `coefficient` for four tests at two stresses and two temperatures with the slopes 2 and 3, and a
scatter of 1 in one of them. -/
theorem Example.coefficient_applied :
    ∑ i, (![-1 / 2, -1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) i * (![0, 2, 3, 6] : Fin 4 → ℝ) i =
      3 + ∑ i, (![-1 / 2, -1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) i * (![0, 0, 0, 0] : Fin 4 → ℝ) i +
        ∑ i, (![-1 / 2, -1 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) i * (![0, 0, 0, 1] : Fin 4 → ℝ) i :=
  coefficient (x := ![0, 1, 0, 1]) (z := ![0, 0, 1, 1]) (c := 0) (a := 2)
    (by norm_num [Fin.sum_univ_four]) (by norm_num [Fin.sum_univ_four])
    (by norm_num [Fin.sum_univ_four])
    (fun i => by fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three])

/-- `leastSquares` for four tests at two stresses and two temperatures, which do not lie on one
line. -/
theorem Example.residuals_value :
    ∃ w : Fin 4 → ℝ, ∑ i, w i = 0 ∧ ∑ i, w i * (![0, 1, 0, 1] : Fin 4 → ℝ) i = 0 :=
  (leastSquares (x := ![0, 1, 0, 1]) (z := ![0, 0, 1, 1]) fun p s => by
    by_contra! h
    have a := h 0
    have b := h 2
    norm_num at a b
    linarith).imp fun _ h => ⟨h.1, h.2.1⟩

/-- `allPositive` for ten throws of a coin, each on one side with the probability one half. -/
theorem Example.allPositive_applied :
    (Measure.pi fun _ : Fin 10 => Measure.uniformOfFinset (Finset.univ : Finset Bool))
      (⋂ i, {ω | ω i = true}) ≤ (1 / 2) ^ 10 := by
  have one : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := ⟨by
    rw [← Finset.coe_univ, ← Finset.insert_erase (Finset.mem_univ true)]
    simp [Measure.uniformOfFinset, ENNReal.inv_two_add_inv_two]⟩
  have m : ∀ i : Fin 10, MeasurableSet {ω : Fin 10 → Bool | ω i = true} := fun i =>
    (measurable_pi_apply (X := fun _ : Fin 10 => Bool) i) (MeasurableSet.singleton true)
  refine allPositive ((iIndepSet_iff_meas_biInter m).2 fun S => ?_) fun i => ?_
  · have h := iIndepFun_pi (μ := fun _ : Fin 10 => Measure.uniformOfFinset Finset.univ)
      (X := fun (_ : Fin 10) (b : Bool) => b) fun _ => aemeasurable_id
    exact h.meas_biInter fun i _ => ⟨{true}, MeasurableSet.singleton true, rfl⟩
  · have h := measurePreserving_eval
      (fun _ : Fin 10 => Measure.uniformOfFinset (Finset.univ : Finset Bool)) i
    have e := h.measure_preimage (MeasurableSet.singleton true).nullMeasurableSet
    exact (e.trans (by simp)).le

/-- Three tests at 100, 200 and 100 MPa with the shear moduli 80, 80 and 70 GPa and `ν = 0.3`. Their
values lie on the plane with the slopes 2 in `ln (σ/G)` and 3 in `z`. With Young's modulus no plane
fits better than the one with the same slopes. -/
theorem Example.sameModulus_applied (c' a' b' : ℝ) :
    let σ : Fin 3 → ℝ := ![100, 200, 100]
    let G : Fin 3 → ℝ := ![80000, 80000, 70000]
    let z : Fin 3 → ℝ := ![0, 0, 1]
    let y : Fin 3 → ℝ := fun i => 1 + 2 * log (σ i / G i) + 3 * z i
    ∑ i, (y i - (1 + 2 * log (2 * (1 + 0.3)) + 2 * log (σ i / (2 * (1 + 0.3) * G i)) +
        3 * z i)) ^ 2 ≤
      ∑ i, (y i - (c' + a' * log (σ i / (2 * (1 + 0.3) * G i)) + b' * z i)) ^ 2 := by
  intro σ G z y
  refine (sameModulus (σ := σ) (G := G) (E := fun i => 2 * (1 + 0.3) * G i) (ν := 0.3)
    (fun i => ?_) (fun i => ?_) (by norm_num) (fun _ => rfl) fun c' a' b' => ?_).2.1 c' a' b'
  · fin_cases i <;> simp [σ]
  · fin_cases i <;> simp [G]
  · simp only [y, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity

/-- For ten heats the probability is below 0.1 %. -/
theorem tenHeats : ((1 : ℝ) / 2) ^ 10 < 0.001 := by norm_num

/-- For six sets the limit is 1/64, which is 1.6 %, and for four it is 1/16. -/
theorem sixSets :
    ((1 : ℝ) / 2) ^ 6 = 1 / 64 ∧ |(1 : ℝ) / 64 - 0.016| < 0.0005 ∧ ((1 : ℝ) / 2) ^ 4 = 1 / 16 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [abs_lt]; constructor <;> norm_num

/-- **Decrease of a strength per kelvin.** With `θ = 30` kJ/mol it is 0.47 % at 873.15 K, and with
124 kJ/mol 1.8 % at 919 K, to the digits given. -/
theorem perKelvin : |30 / (0.008314 * 873.15 ^ 2) - (0.0047 : ℝ)| < 0.00005 ∧
    |124 / (0.008314 * 919 ^ 2) - (0.018 : ℝ)| < 0.0005 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num

/-- **Exercise 1.** The factor has 300 kJ/mol, the exponents are 6 and 5, and `θ = 5` kJ/mol. -/
theorem exerciseEnergies {Q Qt : ℝ} (h : Q = 300 + 5 * 6) (ht : Qt = 300 + 5 * 5) :
    Q = 330 ∧ Qt = 325 ∧ Q - Qt = 5 * (6 - 5) := by
  subst h ht; norm_num

/-- **Exercise 2.** The quotient of two conversions from 923.15 K to 823.15 K with energies that
differ by 103 kJ/mol. -/
theorem exerciseConversion (Q : ℝ) :
    let f := fun Q : ℝ => exp (Q / 0.008314 * (1 / 823.15 - 1 / 923.15))
    5 < f (Q + 103) / f Q ∧ f (Q + 103) / f Q < 5.2 := by
  intro f
  have e : f (Q + 103) / f Q = exp (103 / 0.008314 * (1 / 823.15 - 1 / 923.15)) := by
    simp only [f]; rw [← exp_sub]; congr 1; ring
  rw [e]
  have up := exp_one_lt_d9
  have lo := exp_one_gt_d9
  have e₁ : exp (1.625 : ℝ) ^ 8 = exp 1 ^ 13 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul]
    norm_num
  have e₂ : exp (1.64 : ℝ) ^ 25 = exp 1 ^ 41 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul]
    norm_num
  have a : 5 < exp (1.625 : ℝ) := by
    by_contra! h
    have p := pow_le_pow_left₀ (exp_pos _).le h 8
    have q := pow_lt_pow_left₀ lo (by norm_num) (n := 13) (by norm_num)
    rw [e₁] at p
    norm_num at p q
    linarith
  have b : exp (1.64 : ℝ) < 5.2 := by
    by_contra! h
    have p := pow_le_pow_left₀ (by norm_num) h 25
    have q := pow_lt_pow_left₀ up (exp_pos _).le (n := 41) (by norm_num)
    rw [e₂] at p
    norm_num at p q
    linarith
  exact ⟨a.trans_le (exp_le_exp.2 (by norm_num)), (exp_le_exp.2 (by norm_num)).trans_lt b⟩

end RuptureNotes
