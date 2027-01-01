module

public import Mathlib

/-!
# Chapter of the textbook on creep rate and rupture at different temperatures

These are the relations of the pages `rupture-time-scale`, `common-factor` and `rupture-data` that are not in
`rupture-time-scale/RuptureTimeScale.lean`: conclusions from a regression, conclusions from the signs of several results, and the
exercises. `Rg` is the gas constant and `T` the absolute temperature.
-/

open Set Real MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace RuptureNotes

/-! ## Evaluation of tests -/

/-- **Coefficient of a regression.** The values `y` lie on a plane with the slopes `a` in `x` and `b` in `z`, apart from a curvature `g`
and the scatter `e`. A sum with the weights `w` that gives 0 for a constant, 0 for `x` and 1 for `z` is then `b`, plus the
same sum of the curvature and of the scatter. By `leastSquares` the coefficient of `z` in ordinary least squares is such a sum. -/
theorem coefficient {ι : Type*} [Fintype ι] {w x z y g e : ι → ℝ} {c a b : ℝ} (constant : ∑ i, w i = 0)
    (first : ∑ i, w i * x i = 0) (second : ∑ i, w i * z i = 1) (plane : ∀ i, y i = c + a * x i + b * z i + g i + e i) :
    ∑ i, w i * y i = b + ∑ i, w i * g i + ∑ i, w i * e i := by
  have h : ∀ i, w i * y i = c * w i + a * (w i * x i) + b * (w i * z i) + w i * g i + w i * e i := fun i => by rw [plane i]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, constant, first, second]
  ring

/-- Four tests at two stresses and two temperatures with the slopes 2 and 3, and a scatter of 1 in one of them. -/
theorem Example.coefficient_applied : ∑ i, (![-1/2, -1/2, 1/2, 1/2] : Fin 4 → ℝ) i * (![0, 2, 3, 6] : Fin 4 → ℝ) i =
    3 + ∑ i, (![-1/2, -1/2, 1/2, 1/2] : Fin 4 → ℝ) i * (![0, 0, 0, 0] : Fin 4 → ℝ) i +
      ∑ i, (![-1/2, -1/2, 1/2, 1/2] : Fin 4 → ℝ) i * (![0, 0, 0, 1] : Fin 4 → ℝ) i :=
  coefficient (x := ![0, 1, 0, 1]) (z := ![0, 0, 1, 1]) (c := 0) (a := 2) (by norm_num [Fin.sum_univ_four])
    (by norm_num [Fin.sum_univ_four]) (by norm_num [Fin.sum_univ_four])
    (fun i => by fin_cases i <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three])

/-- **Weights of ordinary least squares.** The tests do not all lie on one line `z = p + s x`. Then weights that depend on `x` and `z` only
exist, with the three properties of `coefficient`, such that the coefficient `b` of every least-squares plane is the sum `∑ w y`. -/
theorem leastSquares {ι : Type*} [Fintype ι] {x z : ι → ℝ} (spread : ∀ p s : ℝ, ∃ i, z i ≠ p + s * x i) :
    ∃ w : ι → ℝ, ∑ i, w i = 0 ∧ ∑ i, w i * x i = 0 ∧ ∑ i, w i * z i = 1 ∧ ∀ (y : ι → ℝ) (c a b : ℝ),
      (∀ c' a' b' : ℝ, ∑ i, (y i - (c + a * x i + b * z i)) ^ 2 ≤ ∑ i, (y i - (c' + a' * x i + b' * z i)) ^ 2) →
        ∑ i, w i * y i = b := by
  let e : (ι → ℝ) → EuclideanSpace ℝ ι := WithLp.toLp 2
  obtain ⟨v, hv, q, hq, split⟩ := (Submodule.span ℝ {e 1, e x}).exists_add_mem_mem_orthogonal (e z)
  obtain ⟨p, s, rfl⟩ := Submodule.mem_span_pair.1 hv
  have part : ∀ i, z i = p + s * x i + q i := fun i => by
    have := congrArg (fun f : EuclideanSpace ℝ ι => f i) split
    simpa [e] using this
  have one : ∑ i, q i = 0 := by
    have := hq (e 1) (Submodule.subset_span (by simp))
    simpa [e, PiLp.inner_apply] using this
  have first : ∑ i, q i * x i = 0 := by
    have := hq (e x) (Submodule.subset_span (by simp))
    simpa [e, PiLp.inner_apply] using this
  have pos : 0 < ∑ i, q i ^ 2 := by
    obtain ⟨i, hi⟩ := spread p s
    have : q i ≠ 0 := fun h => hi (by rw [part i, h, add_zero])
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have second : ∑ i, q i * z i = ∑ i, q i ^ 2 := by
    have : ∀ i, q i * z i = p * q i + s * (q i * x i) + q i ^ 2 := fun i => by rw [part i]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, one, first]
    ring
  refine ⟨fun i => (∑ j, q j ^ 2)⁻¹ * q i, by rw [← Finset.mul_sum, one, mul_zero], ?_, ?_, fun y c a b least => ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum, first, mul_zero]
  · simp only [mul_assoc, ← Finset.mul_sum, second, inv_mul_cancel₀ pos.ne']
  have normal : ∑ i, q i * (y i - (c + a * x i + b * z i)) = 0 := by
    set r := ∑ i, q i * (y i - (c + a * x i + b * z i)) with hr
    have h := least (c - r / (∑ i, q i ^ 2) * p) (a - r / (∑ i, q i ^ 2) * s) (b + r / (∑ i, q i ^ 2))
    have move : ∀ i, (y i - (c - r / (∑ i, q i ^ 2) * p + (a - r / (∑ i, q i ^ 2) * s) * x i +
        (b + r / (∑ i, q i ^ 2)) * z i)) ^ 2 = (y i - (c + a * x i + b * z i)) ^ 2 -
          2 * (r / (∑ i, q i ^ 2)) * (q i * (y i - (c + a * x i + b * z i))) + (r / (∑ i, q i ^ 2)) ^ 2 * q i ^ 2 := fun i => by
      rw [part i]; ring
    simp only [move, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hr] at h
    have : 2 * (r / (∑ i, q i ^ 2)) * r - (r / (∑ i, q i ^ 2)) ^ 2 * ∑ i, q i ^ 2 = r ^ 2 / ∑ i, q i ^ 2 := by
      field_simp; ring
    have le : r ^ 2 / ∑ i, q i ^ 2 ≤ 0 := by linarith
    have : r ^ 2 ≤ 0 := by rwa [div_le_iff₀ pos, zero_mul] at le
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg r))
  have expand : ∀ i, q i * (y i - (c + a * x i + b * z i)) = q i * y i - c * q i - a * (q i * x i) - b * (q i * z i) :=
    fun i => by ring
  simp only [expand, Finset.sum_sub_distrib, ← Finset.mul_sum, one, first, second] at normal
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ pos.ne']
  linarith

/-- Four tests at two stresses and two temperatures do not lie on one line. -/
theorem Example.residuals_value : ∃ w : Fin 4 → ℝ, ∑ i, w i = 0 ∧ ∑ i, w i * (![0, 1, 0, 1] : Fin 4 → ℝ) i = 0 :=
  (leastSquares (x := ![0, 1, 0, 1]) (z := ![0, 0, 1, 1]) fun p s => by
    by_contra! h
    have a := h 0
    have b := h 2
    norm_num at a b
    linarith).imp fun _ h => ⟨h.1, h.2.1⟩

/-- **Signs of several results.** `E i` is the event that the result of the heat `i` is positive. If the results are independent and none is
positive with a probability above one half, all `k` are positive with a probability of at most `(1/2)^k`. Nothing is assumed on the size
or the law of the errors. -/
theorem allPositive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ} {E : Fin k → Set Ω} (independent : iIndepSet E P)
    (half : ∀ i, P (E i) ≤ 1 / 2) : P (⋂ i, E i) ≤ (1 / 2) ^ k := by
  have h := independent.meas_biInter Finset.univ
  simp only [Finset.mem_univ, iInter_true] at h
  rw [h]
  simpa using Finset.prod_le_pow_card Finset.univ (fun i => P (E i)) (1 / 2) fun i _ => half i

/-- Ten throws of a coin, each on one side with the probability one half, meet the conditions. -/
theorem Example.allPositive_applied : (Measure.pi fun _ : Fin 10 => Measure.uniformOfFinset (Finset.univ : Finset Bool)) (⋂ i, {ω | ω i = true}) ≤
    (1 / 2) ^ 10 := by
  have one : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) := ⟨by
    rw [← Finset.coe_univ, ← Finset.insert_erase (Finset.mem_univ true)]
    simp [Measure.uniformOfFinset, ENNReal.inv_two_add_inv_two]⟩
  have m : ∀ i : Fin 10, MeasurableSet {ω : Fin 10 → Bool | ω i = true} := fun i =>
    (measurable_pi_apply (X := fun _ : Fin 10 => Bool) i) (MeasurableSet.singleton true)
  refine allPositive ((iIndepSet_iff_meas_biInter m).2 fun S => ?_) fun i => ?_
  · exact (iIndepFun_pi (X := fun (_ : Fin 10) (b : Bool) => b) fun _ => aemeasurable_id).meas_biInter
      fun i _ => ⟨{true}, MeasurableSet.singleton true, rfl⟩
  · have h := (measurePreserving_eval (fun _ : Fin 10 => Measure.uniformOfFinset (Finset.univ : Finset Bool)) i).measure_preimage
      (MeasurableSet.singleton true).nullMeasurableSet
    exact (h.trans (by simp)).le

/-- For ten heats the probability is below 0.1 %. -/
theorem tenHeats : ((1 : ℝ) / 2) ^ 10 < 0.001 := by norm_num

/-- For six sets the limit is 1/64, which is 1.6 %, and for four it is 1/16. -/
theorem sixSets : ((1 : ℝ) / 2) ^ 6 = 1 / 64 ∧ |(1 : ℝ) / 64 - 0.016| < 0.0005 ∧ ((1 : ℝ) / 2) ^ 4 = 1 / 16 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [abs_lt]; constructor <;> norm_num

/-! ## Examples and exercises -/

/-- **Decrease of a strength per kelvin.** With `θ = 30` kJ/mol it is 0.47 % at 873.15 K, and with 124 kJ/mol 1.8 % at 919 K, to
the digits given. -/
theorem perKelvin : |30 / (0.008314 * 873.15 ^ 2) - (0.0047 : ℝ)| < 0.00005 ∧
    |124 / (0.008314 * 919 ^ 2) - (0.018 : ℝ)| < 0.0005 := by
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num

/-- **Exercise 1.** The factor has 300 kJ/mol, the exponents are 6 and 5, and `θ = 5` kJ/mol. -/
theorem exerciseEnergies {Q Qt : ℝ} (h : Q = 300 + 5 * 6) (ht : Qt = 300 + 5 * 5) :
    Q = 330 ∧ Qt = 325 ∧ Q - Qt = 5 * (6 - 5) := by
  subst h ht; norm_num

/-- **Conversion of a life.** At constant `σ/s` the life is `exp (Q/(Rg T))` times a constant `c`. The quotient of the lives at `T₁`
and `T₂` is `exp (Q/Rg (1/T₁ - 1/T₂))`. -/
theorem conversion {c Q Rg T₁ T₂ : ℝ} (hc : c ≠ 0) :
    c * exp (Q / (Rg * T₁)) / (c * exp (Q / (Rg * T₂))) = exp (Q / Rg * (1 / T₁ - 1 / T₂)) := by
  rw [mul_div_mul_left _ _ hc, ← exp_sub]
  congr 1
  rw [div_mul_eq_div_div, div_mul_eq_div_div]
  ring

/-- **Exercise 2.** The quotient of two conversions from 923.15 K to 823.15 K with energies that differ by 103 kJ/mol. -/
theorem exerciseConversion (Q : ℝ) :
    let f := fun Q : ℝ => exp (Q / 0.008314 * (1 / 823.15 - 1 / 923.15))
    5 < f (Q + 103) / f Q ∧ f (Q + 103) / f Q < 5.2 := by
  intro f
  have e : f (Q + 103) / f Q = exp (103 / 0.008314 * (1 / 823.15 - 1 / 923.15)) := by
    simp only [f]; rw [← exp_sub]; congr 1; ring
  rw [e]
  have up := exp_one_lt_d9
  have lo := exp_one_gt_d9
  have e₁ : exp (1.625 : ℝ) ^ 8 = exp 1 ^ 13 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
  have e₂ : exp (1.64 : ℝ) ^ 25 = exp 1 ^ 41 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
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
