module

public import StressExponent.GeneralForm
public import StressExponent.RapidChange
public import StressExponent.StressDependence

/-!
# Cases with numbers

The theorems are applied to cases in which all their conditions are met. The gas constant is
0.008314 kJ/(mol K), the activation energies are in kJ/mol, and the temperature is 850 K where it
has a value.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponent

/-- A rate with one length `l` and one strength `τ`, at the stress `σ` and the modulus `μ`. -/
def caseRate (σ μ : ℝ) (l τ : Unit → ℝ) : ℝ :=
  σ ^ (1 + 2 : ℝ) / μ ^ 2 * (σ * l () / μ * (σ / τ ()) ^ 2)

/-- `form` for it. -/
theorem Example.form_applied :
    caseRate 200 60000 (fun _ => 50) (fun _ => 300) = 200 ^ (1 + 2 : ℝ) / 60000 ^ 2 * caseRate 1 1
      (fun _ => 200 * 50 / 60000) (fun _ => 300 / 200) :=
  form (R := caseRate) (m := 1)
    (fun c hc σ hσ μ hμ l τ => by
      simp only [caseRate, mul_rpow hc.le hσ.le]
      rw [mul_div_mul_left _ _ hc.ne']
      field_simp)
    (fun c hc σ hσ μ hμ l τ => by
      simp only [caseRate, mul_rpow hc.le hσ.le, rpow_add hc, rpow_one, rpow_two]
      rw [mul_div_mul_left _ _ hc.ne']
      field_simp)
    (by norm_num) (by norm_num) _ _

/-- `-Q/(Rg T)` with `Rg = 0.008314` kJ/(mol K). -/
theorem arrhenius (Q : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => -Q / (0.008314 * T)) (Q / (0.008314 * T ^ 2)) T :=
  inverse Q (by norm_num) hT

/-- A strength with `θ = 30` kJ/mol: its logarithm is `30/(Rg T)`. -/
theorem falling {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (fun T => 30 / (0.008314 * T)) (-30 / (0.008314 * T ^ 2)) T := by
  simpa using arrhenius (-30) hT

/-- `line`. Self-diffusion with 280 kJ/mol and seven powers of the ratio of stress and strength.
The exponent is 10 and the activation energy 490 kJ/mol. -/
theorem lineCase : Apparent (fun x T => -280 / (0.008314 * T) + 3 * x
    + (fun u => 7 * u) (x - 30 / (0.008314 * T))) 0.008314 5 850 10 490 where
  stress := by
    have h := (((hasDerivAt_id (5 : ℝ)).const_mul 3).const_add (-280 / (0.008314 * 850))).add
      (((hasDerivAt_id (5 : ℝ)).sub_const (30 / (0.008314 * 850))).const_mul 7)
    rw [show (10 : ℝ) = 3 * 1 + 7 * 1 by norm_num]
    exact h
  heat := by
    have h := ((arrhenius 280 (T := 850) (by norm_num)).add_const (3 * 5)).add
      (((falling (T := 850) (by norm_num)).const_sub 5).const_mul 7)
    rw [show (490 : ℝ) / (0.008314 * 850 ^ 2) = 280 / (0.008314 * 850 ^ 2)
      + 7 * -(-30 / (0.008314 * 850 ^ 2)) by norm_num]
    exact h

/-- `line` for it: the excess of the activation energy is 30 times that of the exponent. -/
theorem Example.line_applied : (490 : ℝ) - 280 = 30 * (10 - 3) :=
  line (by norm_num) (by norm_num) (by fun_prop) (arrhenius 280 (by norm_num))
    (falling (by norm_num)) lineCase

/-- The logarithms of two strengths at the temperature `T`, one with `θ = 30` and one with
`θ = 4`. -/
def twoStrengths (j : Fin 2) (T : ℝ) : ℝ := ![30, 4] j / (0.008314 * T)

/-- The temperature dependence of the two strengths. -/
theorem twoStrengths_falls (j : Fin 2) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (twoStrengths j) (-(![30, 4] : Fin 2 → ℝ) j / (0.008314 * T ^ 2)) T := by
  have h := arrhenius (-(![30, 4] : Fin 2 → ℝ) j) hT
  rw [neg_neg] at h
  exact h

/-- The sensitivities of a rate with the powers 5 and 2 of the two ratios. -/
theorem twoShares (y : Fin 2 → ℝ) : Shares (fun y => 5 * y 0 + 2 * y 1) ![5, 2] y := by
  unfold Shares
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).const_mul 5).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).const_mul 2)
  have e : ∑ j, (![5, 2] : Fin 2 → ℝ) j • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) j = (5 : ℝ) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 0 + (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 2 => ℝ) 1 := by simp [Fin.sum_univ_two]
  rw [e]
  exact h

/-- `exponent`, `energy` and `between` for it: the ratio is 158/7, between 4 and 30. -/
theorem Example.between_applied :
    (∃ j : Fin 2, 0 < (![5, 2] : Fin 2 → ℝ) j ∧ ((438 : ℝ) - 280) / (10 - 3) ≤ ![30, 4] j) ∧
    ∃ j : Fin 2, 0 < (![5, 2] : Fin 2 → ℝ) j ∧ ![30, 4] j ≤ ((438 : ℝ) - 280) / (10 - 3) :=
  between (k := 3) (d := fun T => -280 / (0.008314 * T)) (s := twoStrengths) (x := 5) (T := 850)
    (Rg := 0.008314) (by norm_num) (by norm_num) (twoShares _) (arrhenius 280 (by norm_num))
    (fun j => twoStrengths_falls j (by norm_num)) (fun j => by fin_cases j <;> norm_num)
    { stress := by
        have h := exponent (k := 3) (d := fun T => -280 / (0.008314 * T)) (s := twoStrengths)
          (x := 5) (T := 850) (twoShares _)
        rw [show (10 : ℝ) = 3 + ∑ j, (![5, 2] : Fin 2 → ℝ) j by simp [Fin.sum_univ_two]; norm_num]
        exact h
      heat := by
        have h := energy (k := 3) (x := 5) (twoShares _) (arrhenius 280 (T := 850) (by norm_num))
          (fun j => twoStrengths_falls j (by norm_num))
        rw [show (438 : ℝ) = 280 + ∑ j, (![5, 2] : Fin 2 → ℝ) j * (![30, 4] : Fin 2 → ℝ) j by
          simp [Fin.sum_univ_two]; norm_num]
        exact h }
    (by norm_num)

/-- `barrier` at 850 K. The strength `exp (5/(Rg T))` has `θ = 5` kJ/mol. The barrier is
proportional to it and to strength over stress, and it is 14 kJ/mol high at this stress. -/
theorem Example.arrhenius_applied : (14 : ℝ) / (0.008314 * 850)
    = ((280 + 14 * (1 + 10 / (0.008314 * 850))) - 280 - 5 * ((3 + 14 / (0.008314 * 850)) - 3))
      / (0.008314 * 850 + 5) := by
  set y : ℝ := 10 / (0.008314 * 850) with hy
  have hS := (arrhenius (-5) (T := 850) (by norm_num)).exp
  have h := barrier (k := 3) (a := 2) (v := 14) (d := fun T => -280 / (0.008314 * T))
    (S := fun T => exp (5 / (0.008314 * T))) (g := fun u => exp (-u)) (x := y) (T := 850)
    (Rg := 0.008314) (Q₀ := 280) (θ := 5) (n := 3 + 14 / (0.008314 * 850))
    (Q := 280 + 14 * (1 + y)) (by norm_num) (by norm_num) (exp_pos _) (by norm_num)
    (by fun_prop) (arrhenius 280 (by norm_num))
    (by
      simp only [neg_neg] at hS
      convert hS using 1
      ring)
    { stress := by
        have h := (((hasDerivAt_id y).const_mul 3).const_add (-280 / (0.008314 * 850))).const_add 2
        have h' := (((hasDerivAt_id y).const_sub y).exp.const_mul (14 / (0.008314 * 850)))
        convert h.sub h' using 1
        · funext x
          simp only [log_exp, Pi.sub_apply, id]
          rw [show y - x = 5 / (0.008314 * 850) + -(x - 5 / (0.008314 * 850)) by rw [hy]; ring,
            exp_add]
          ring
        · simp
      heat := by
        have h := (((arrhenius 280 (T := 850) (by norm_num)).add_const (3 * y)).const_add 2)
        have h1 := ((arrhenius (-10) (T := 850) (by norm_num)).sub_const y).exp
        have h2 := (arrhenius (-14) (T := 850) (by norm_num)).mul h1
        convert h.sub h2 using 1
        · funext T
          simp only [log_exp, Pi.sub_apply, Pi.mul_apply, neg_neg]
          rw [show 10 / (0.008314 * T) - y
            = 5 / (0.008314 * T) + -(y - 5 / (0.008314 * T)) by ring, exp_add]
          ring
        · simp only [neg_neg]
          rw [← hy, sub_self, exp_zero, hy]
          norm_num }
  simp only [log_exp] at h
  rw [← h, show -(y - 5 / (0.008314 * 850)) = -(5 / (0.008314 * 850)) by rw [hy]; ring, exp_neg]
  field_simp

/-- A power law of creep: `n` powers of the stress and the activation energy `Q`. -/
theorem power_has (a n Q : ℝ) {p : ℝ × ℝ} (hT : p.2 ≠ 0) :
    Has (fun p => a + n * p.1 + -Q / (0.008314 * p.2)) 0.008314 n Q p := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul n).const_add a
  exact h.add ((arrhenius Q hT).comp_hasFDerivAt p hasFDerivAt_snd)

/-- One strength with `θ = 30` and `F = u²`: the exponent and the activation energy at any
stress. -/
theorem squareCase (y : ℝ) : Apparent (fun x T => -280 / (0.008314 * T) + 3 * x
    + (fun u => u ^ 2) (x - 30 / (0.008314 * T))) 0.008314 (30 / (0.008314 * 850) + y) 850
    (3 + 2 * y) (280 + 60 * y) where
  stress := by
    have h := (((hasDerivAt_id (30 / (0.008314 * 850) + y)).const_mul 3).const_add
      (-280 / (0.008314 * 850))).add
      (((hasDerivAt_id (30 / (0.008314 * 850) + y)).sub_const (30 / (0.008314 * 850))).pow 2)
    convert h using 1
    · rfl
    · simp
  heat := by
    have h := ((arrhenius 280 (T := 850) (by norm_num)).add_const
      (3 * (30 / (0.008314 * 850) + y))).add
      (((falling (T := 850) (by norm_num)).const_sub (30 / (0.008314 * 850) + y)).pow 2)
    convert h using 1
    simp only [add_sub_cancel_left]
    ring

/-- `twoStressesLine` for it: the exponent rises from 5 to 7 and the activation energy from 340 to
400 kJ/mol. -/
theorem Example.twoStressesLine_applied :
    ((280 : ℝ) + 60 * 2) - (280 + 60 * 1) = 30 * ((3 + 2 * 2) - (3 + 2 * 1)) :=
  twoStressesLine (T := 850) (Rg := 0.008314) (s := fun T => 30 / (0.008314 * T))
    (F := fun u => u ^ 2) (by norm_num) (by norm_num) (by fun_prop) (by fun_prop)
    (arrhenius 280 (by norm_num)) (falling (by norm_num)) (squareCase 1) (squareCase 2)

/-- An obstacle with the activation free energy `ŝ v - σ v`, `v = 2`, and a strength with `θ = 5`.
The exponent rises with the stress and the activation energy falls. -/
theorem linearBarrier (x : ℝ) : Apparent (fun x T => 0 + (-280 / (0.008314 * T) + 3 * x)
    - exp (5 / (0.008314 * T)) * 2 * (fun u => 1 - exp u) (x - log (exp (5 / (0.008314 * T))))
      / (0.008314 * T)) 0.008314 x 850 (3 + 2 * exp x / (0.008314 * 850))
    (280 + 2 * exp (5 / (0.008314 * 850)) * (1 + 5 / (0.008314 * 850)) - 2 * exp x) := by
  have e : ∀ x T : ℝ, 0 + (-280 / (0.008314 * T) + 3 * x)
      - exp (5 / (0.008314 * T)) * 2 * (1 - exp (x - log (exp (5 / (0.008314 * T)))))
        / (0.008314 * T)
      = -280 / (0.008314 * T) + 3 * x
        + (-2 / (0.008314 * T)) * exp (5 / (0.008314 * T)) + 2 * exp x / (0.008314 * T) := by
    intro x T
    rw [log_exp, exp_sub]
    field_simp
    ring
  constructor
  · simp only [e]
    have h := ((((hasDerivAt_id x).const_mul 3).const_add (-280 / (0.008314 * 850))).add_const
      ((-2 / (0.008314 * 850)) * exp (5 / (0.008314 * 850)))).add
      (((hasDerivAt_exp x).const_mul 2).div_const (0.008314 * 850))
    convert h using 1
    · rfl
    · ring
  · simp only [e]
    have a := arrhenius (-5) (T := 850) (by norm_num)
    have b := arrhenius (-(2 * exp x)) (T := 850) (by norm_num)
    simp only [neg_neg] at a b
    have h := (((arrhenius 280 (T := 850) (by norm_num)).add_const (3 * x)).add
      ((arrhenius 2 (T := 850) (by norm_num)).mul a.exp)).add b
    convert h using 1
    ring

/-- `twoStressesBarrier` for it, at the stresses `1` and `exp 1`. -/
theorem Example.arrhenius_applied_2 :
    (280 + 2 * exp (5 / (0.008314 * 850)) * (1 + 5 / (0.008314 * 850)) - 2 * exp 1)
      - (280 + 2 * exp (5 / (0.008314 * 850)) * (1 + 5 / (0.008314 * 850)) - 2 * exp 0)
      ≤ 5 * ((3 + 2 * exp 1 / (0.008314 * 850)) - (3 + 2 * exp 0 / (0.008314 * 850))) := by
  have hS := (arrhenius (-5) (T := 850) (by norm_num)).exp
  refine twoStressesBarrier (k := 3) (a := 0) (v := 2) (d := fun T => -280 / (0.008314 * T))
    (S := fun T => exp (5 / (0.008314 * T))) (g := fun u => 1 - exp u) (T := 850) (Rg := 0.008314)
    (Q₀ := 280) (by norm_num) (by norm_num) (exp_pos _) (by norm_num) (by fun_prop)
    (by fun_prop) (arrhenius 280 (by norm_num)) ?_ (linearBarrier 0) (linearBarrier 1) ?_
  · simp only [neg_neg] at hS
    convert hS using 1
    ring
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : exp (0 - log (exp (5 / (0.008314 * 850))))
      ≤ exp (1 - log (exp (5 / (0.008314 * 850)))) :=
      exp_le_exp.2 (by linarith)
    linarith

/-- `softening`. The rate `exp Z - 230/(Rg T)` with `Z = 10 x + …` has a strength with the `θ` of
a modulus, 6 kJ/mol, that decreases in slow tests. -/
def softRate (x T : ℝ) : ℝ :=
  exp (-488 / (0.008314 * T) + 10 * x - 7 * (6 / (0.008314 * T)) + 230 / (0.008314 * T))
    - 230 / (0.008314 * T)

/-- Its strength law, the function `H` of `softening`. -/
def softLaw (y : ℝ) : ℝ := (log y - y) / 7

/-- The rate is the solution of the equation of `softening`. -/
theorem softRate_eq (x T : ℝ) :
    softRate x T = -488 / (0.008314 * T) + 3 * x + (fun u => 7 * u)
      (x - 6 / (0.008314 * T) - softLaw (softRate x T + 230 / (0.008314 * T))) := by
  simp only [softRate, softLaw, sub_add_cancel, log_exp]
  ring

/-- The derivative of the strength law. -/
theorem softLaw_deriv {y : ℝ} (hy : y ≠ 0) : HasDerivAt softLaw ((y⁻¹ - 1) / 7) y :=
  ((hasDerivAt_log hy).sub (hasDerivAt_id' y)).div_const 7

/-- At `Z = z` its exponent is `10 exp z` and its activation energy `230 + 300 exp z`. -/
theorem softApparent {z : ℝ} {x : ℝ}
    (hz : -488 / (0.008314 * 850) + 10 * x - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850)
      = z) :
    Apparent softRate 0.008314 x 850 (10 * exp z) (230 + 300 * exp z) where
  stress := by
    have h := ((((hasDerivAt_id' x).const_mul 10).const_add (-488 / (0.008314 * 850))).sub_const
      (7 * (6 / (0.008314 * 850)))).add_const (230 / (0.008314 * 850))
    have h' := h.exp.sub_const (230 / (0.008314 * 850))
    rw [hz] at h'
    have e : (fun x => softRate x 850) = fun x => exp (-488 / (0.008314 * 850) + 10 * x
        - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850)) - 230 / (0.008314 * 850) := rfl
    rw [e, show 10 * exp z = exp z * (10 * 1) by ring]
    exact h'
  heat := by
    have a := arrhenius 488 (T := 850) (by norm_num)
    have b := arrhenius (-6) (T := 850) (by norm_num)
    have c := arrhenius (-230) (T := 850) (by norm_num)
    simp only [neg_neg] at b c
    have h' := (((a.add_const (10 * x)).sub (b.const_mul 7)).add c).exp.sub c
    have e : (fun T => softRate x T) = fun T => exp (-488 / (0.008314 * T) + 10 * x
        - 7 * (6 / (0.008314 * T)) + 230 / (0.008314 * T)) - 230 / (0.008314 * T) := rfl
    have v : exp (-488 / (0.008314 * 850) + 10 * x - 7 * (6 / (0.008314 * 850))
        + 230 / (0.008314 * 850)) = exp z := by rw [hz]
    rw [e]
    refine h'.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [v]
    ring

/-- `softening` at two stresses. The ratio is 30 kJ/mol, although the strength has the `θ` of
6 kJ/mol. -/
theorem Example.softening_applied {x₁ x₂ z₁ z₂ : ℝ}
    (h₁ : -488 / (0.008314 * 850) + 10 * x₁ - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850)
      = z₁)
    (h₂ : -488 / (0.008314 * 850) + 10 * x₂ - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850)
      = z₂) :
    (230 + 300 * exp z₂) - (230 + 300 * exp z₁)
      = (488 + 7 * 6 - 230) / (3 + 7) * (10 * exp z₂ - 10 * exp z₁) := by
  have one {x z : ℝ} (h : -488 / (0.008314 * 850) + 10 * x - 7 * (6 / (0.008314 * 850))
      + 230 / (0.008314 * 850) = z) := softening (k := 3) (d := fun T => -488 / (0.008314 * T))
    (s := fun T => 6 / (0.008314 * T)) (F := fun u => 7 * u) (H := softLaw) (L := softRate)
    (Qc := 230) (QD := 488) (θ := 6) (β := 7) (η := ((exp z)⁻¹ - 1) / 7) (Rg := 0.008314) (T := 850)
    (x := x) (by norm_num) (by norm_num) (Eventually.of_forall fun y => softRate_eq y 850)
    (Eventually.of_forall fun t => softRate_eq x t)
    (by simpa using (hasDerivAt_id' (𝕜 := ℝ) _).const_mul 7)
    (by
      have e : softRate x 850 + 230 / (0.008314 * 850) = exp z := by
        simp only [softRate, h]; ring
      rw [e]
      exact softLaw_deriv (exp_pos z).ne')
    (arrhenius 488 (by norm_num)) (by simpa using arrhenius (-6) (T := 850) (by norm_num))
    (softApparent h)
  exact twoStressesSoftening (by norm_num) (one h₁) (one h₂)

/-- `rapidChange`. The steel of the example of `softening`: after a rapid change the exponent is
10 and the activation energy 530 kJ/mol at every stress. -/
theorem Example.rapidChange_applied {x z : ℝ}
    (h : -488 / (0.008314 * 850) + 10 * x - 7 * (6 / (0.008314 * 850)) + 230 / (0.008314 * 850)
      = z) :
    Apparent (fun y t => -488 / (0.008314 * t) + 3 * y + (fun u => 7 * u)
      (y - 6 / (0.008314 * t) - softLaw (softRate x 850 + 230 / (0.008314 * 850))))
      0.008314 x 850 10 530 := by
  have a := rapidChange (k := 3) (d := fun T => -488 / (0.008314 * T))
    (s := fun T => 6 / (0.008314 * T)) (F := fun u => 7 * u) (H := softLaw) (L := softRate)
    (Qc := 230) (QD := 488) (θ := 6) (β := 7) (η := ((exp z)⁻¹ - 1) / 7) (Rg := 0.008314) (T := 850)
    (x := x) (by norm_num) (by norm_num) (Eventually.of_forall fun y => softRate_eq y 850)
    (Eventually.of_forall fun t => softRate_eq x t)
    (by simpa using (hasDerivAt_id' (𝕜 := ℝ) _).const_mul 7)
    (by
      have e : softRate x 850 + 230 / (0.008314 * 850) = exp z := by
        simp only [softRate, h]; ring
      rw [e]
      exact softLaw_deriv (exp_pos z).ne')
    (arrhenius 488 (by norm_num)) (by simpa using arrhenius (-6) (T := 850) (by norm_num))
    (softApparent h)
  have p := (exp_pos z).ne'
  have e₁ : (1 + 7 * (((exp z)⁻¹ - 1) / 7)) * (10 * exp z) = 10 := by field_simp; ring
  have e₂ : (1 + 7 * (((exp z)⁻¹ - 1) / 7)) * (230 + 300 * exp z) - 7 * (((exp z)⁻¹ - 1) / 7) * 230
    = 530 := by
    field_simp; ring
  exact ⟨a.stress.congr_deriv e₁, a.heat.congr_deriv (by rw [e₂])⟩

/-- `exposure`. The rate is proportional to the exposure. A previous exposure of 1.5 times the
duration of the test without exposure doubles the rate. -/
theorem Example.exposure_applied : (0 : ℝ) ≤ log 2 := by
  refine exposure (g := log) (τ := fun y => exp (-y)) (t := 3 / 2)
    (fun a ha b _ h => log_le_log ha h) (fun a b h => exp_le_exp.2 (neg_le_neg h))
    (fun y => exp_pos _) (by norm_num) (by simp) ?_
  rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- `bound`. The exponent at constant exposure is 10. The bound from the two rates is
`10 + log 2`. -/
theorem Example.bound_applied :
    ∃ x ∈ Ioo (0 : ℝ) 1, deriv (fun x => 10 * x + log 1) x ≤ (10 + log 2 - 0) / (1 - 0) :=
  bound (G := fun x w => 10 * x + log w) one_pos (by norm_num : (1 : ℝ) ≤ 2)
    (fun a ha b _ h => by simpa using log_le_log (lt_of_lt_of_le one_pos ha.1) h)
    (fun x _ => by fun_prop) (by simp) (by simp)

/-- `substructure`. Half of a change of the stress is followed by the strength. The exponent is 6.5
for the minimum creep rate and 10 after a rapid change, and the activation energy is
`280 + 30 (6.5 - 3)`. -/
theorem followCase : Apparent (fun x T => -280 / (0.008314 * T) + 3 * x
    + (fun u => 7 * u) (x - 30 / (0.008314 * T) - (fun u => u / 2) (x - 30 / (0.008314 * T))))
    0.008314 5 850 (13 / 2) 385 where
  stress := by
    have u := (hasDerivAt_id (5 : ℝ)).sub_const (30 / (0.008314 * 850))
    have h := (((hasDerivAt_id (5 : ℝ)).const_mul 3).const_add (-280 / (0.008314 * 850))).add
      ((u.sub (u.div_const 2)).const_mul 7)
    rw [show (13 / 2 : ℝ) = 3 * 1 + 7 * (1 - 1 / 2) by norm_num]
    exact h
  heat := by
    have u := (falling (T := 850) (by norm_num)).const_sub 5
    have h := ((arrhenius 280 (T := 850) (by norm_num)).add_const (3 * 5)).add
      ((u.sub (u.div_const 2)).const_mul 7)
    rw [show (385 : ℝ) / (0.008314 * 850 ^ 2) = 280 / (0.008314 * 850 ^ 2)
      + 7 * (-(-30 / (0.008314 * 850 ^ 2)) - -(-30 / (0.008314 * 850 ^ 2)) / 2) by norm_num]
    exact h

/-- `substructure` for it. -/
theorem Example.substructure_applied :
    (13 / 2 : ℝ) = 3 + 7 * (1 - 1 / 2) ∧
    HasDerivAt (fun y : ℝ => -280 / (0.008314 * 850) + 3 * y + (fun u => 7 * u)
      (y - 30 / (0.008314 * 850) - (fun u => u / 2) (5 - 30 / (0.008314 * 850)))) (3 + 7) 5 ∧
    (385 : ℝ) - 280 = 30 * (13 / 2 - 3) :=
  substructure (k := 3) (d := fun T => -280 / (0.008314 * T)) (s := fun T => 30 / (0.008314 * T))
    (F := fun u => 7 * u) (g := fun u => u / 2) (x := 5) (T := 850) (Rg := 0.008314) (QD := 280)
    (θ := 30) (β := 7) (γ := 1 / 2) (n := 13 / 2) (Q := 385) (by norm_num) (by norm_num)
    (((hasDerivAt_id' _).const_mul 7).congr_deriv (by norm_num)) ((hasDerivAt_id' _).div_const 2)
    (arrhenius 280 (by norm_num)) (falling (by norm_num)) followCase

/-- A power law of creep with the exponent `n` and the activation energy `Q`. -/
theorem powerApparent (n Q x : ℝ) :
    Apparent (fun x T => n * x + -Q / (0.008314 * T)) 0.008314 x 850 n Q where
  stress := by simpa using ((hasDerivAt_id x).const_mul n).add_const (-Q / (0.008314 * 850))
  heat := (arrhenius Q (by norm_num)).const_add (n * x)

/-- `twoStressesParallel`. Two power laws with the exponents 3 and 10 and 280 and 490 kJ/mol: at any
two stresses the activation energy changes by 30 kJ/mol for one unit of the exponent. -/
theorem Example.sideBySide_applied (x₁ x₂ : ℝ) : ∃ n₁ n₂ Q₁ Q₂ : ℝ,
    Apparent (fun x T => log (exp (3 * x + -280 / (0.008314 * T))
      + exp (10 * x + -490 / (0.008314 * T)))) 0.008314 x₁ 850 n₁ Q₁ ∧
    Apparent (fun x T => log (exp (3 * x + -280 / (0.008314 * T))
      + exp (10 * x + -490 / (0.008314 * T)))) 0.008314 x₂ 850 n₂ Q₂ ∧
    Q₂ - Q₁ = 30 * (n₂ - n₁) := by
  obtain ⟨-, -, a₁⟩ := sideBySide (powerApparent 3 280 x₁) (powerApparent 10 490 x₁)
  obtain ⟨-, -, a₂⟩ := sideBySide (powerApparent 3 280 x₂) (powerApparent 10 490 x₂)
  refine ⟨_, _, _, _, a₁, a₂, ?_⟩
  have h := twoStressesParallel (by norm_num) (by norm_num) (by norm_num) (powerApparent 3 280 x₁)
    (powerApparent 10 490 x₁) (powerApparent 3 280 x₂) (powerApparent 10 490 x₂) a₁ a₂
  rw [h]
  norm_num

/-- Two strengths with `θ = 30` and `θ = 4`, and a rate that is not a power of the first:
`ln F = y₀² + 2 y₁`. -/
theorem mixedShares (y : Fin 2 → ℝ) : Shares (fun y => y 0 ^ 2 + 2 * y 1) ![2 * y 0, 2] y := by
  unfold Shares
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).const_mul 2)
  convert h using 1
  simp [Fin.sum_univ_two]

/-- `twoStressesSeveral` for it. The exponent rises by 2 and the activation energy by 60 kJ/mol. -/
theorem Example.arrhenius_applied_3 :
    ∃ j : Fin 2, (![2 * 1, 2] : Fin 2 → ℝ) j < (![2 * 2, 2] : Fin 2 → ℝ) j ∧
    ((280 + ∑ j, (![2 * 2, 2] : Fin 2 → ℝ) j * (![30, 4] : Fin 2 → ℝ) j)
      - (280 + ∑ j, (![2 * 1, 2] : Fin 2 → ℝ) j * (![30, 4] : Fin 2 → ℝ) j))
      / ((3 + ∑ j, (![2 * 2, 2] : Fin 2 → ℝ) j) - (3 + ∑ j, (![2 * 1, 2] : Fin 2 → ℝ) j))
      ≤ (![30, 4] : Fin 2 → ℝ) j := by
  have g : ∀ y : ℝ, Shares (fun y => y 0 ^ 2 + 2 * y 1) (![2 * y, 2] : Fin 2 → ℝ)
      fun j => twoStrengths 0 850 + y - twoStrengths j 850 := fun y => by
    simpa using mixedShares fun j => twoStrengths 0 850 + y - twoStrengths j 850
  have d := arrhenius 280 (T := 850) (by norm_num)
  have s := fun j => twoStrengths_falls j (T := 850) (by norm_num)
  refine twoStressesSeveral (k := 3) (Rg := 0.008314) (by norm_num) (by norm_num) (g 1) (g 2) d s ?_
    ⟨exponent (g 1), energy (g 1) d s⟩ ⟨exponent (g 2), energy (g 2) d s⟩ ?_
  · intro j
    fin_cases j <;> norm_num
  · simp [Fin.sum_univ_two]

/-- `crossing`. Exponents 3 and 10 with 280 and 490 kJ/mol. The stress of equal rates has `θ = 30`
kJ/mol. -/
theorem Example.crossing_applied : HasDerivAt (fun T : ℝ => 30 / (0.008314 * T))
    (-((490 - 280) / (10 - 3)) / (0.008314 * 850 ^ 2)) 850 := by
  refine crossing (f := fun p => 0 + 3 * p.1 + -280 / (0.008314 * p.2))
    (g := fun p => 0 + 10 * p.1 + -490 / (0.008314 * p.2)) (power_has 0 3 280 (by norm_num))
    (power_has 0 10 490 (by norm_num)) (by norm_num) (falling (by norm_num)).differentiableAt
    (Eventually.of_forall fun t => ?_)
  simp only
  ring

/-- The corollary for `R = 2 σ³/μ²`. -/
theorem Example.noScale_applied : ∃ A : ℝ, ∀ σ > 0, ∀ μ > 0, ∀ _ _ : Empty → ℝ,
    2 * σ ^ (1 + 2 : ℝ) / μ ^ 2 = A * σ ^ (1 + 2 : ℝ) / μ ^ 2 := by
  refine noScale (R := fun σ μ _ _ => 2 * σ ^ (1 + 2 : ℝ) / μ ^ 2) (m := 1) ?_ ?_
  · intro c hc σ hσ μ _ _ _
    rw [mul_rpow hc.le hσ.le]
    ring
  · intro c hc σ hσ μ hμ _ _
    rw [mul_rpow hc.le hσ.le, rpow_add hc, rpow_one, rpow_two]
    field_simp

/-- `passage` for the power law `R = σ¹⁰` from 69 to 241 MPa. The rate over `σ³` rises by the factor
`(241/69)⁷`, which is above 6000, although the exponent is the same everywhere. -/
theorem Example.passage_applied : (∃ x ∈ Set.Ioo (log 69) (log 241), deriv (fun x : ℝ => 10 * x) x
      = 3 + log ((241 : ℝ) ^ (7 : ℝ) / 69 ^ (7 : ℝ)) / log (241 / 69)) ∧
    (6000 : ℝ) < 241 ^ (7 : ℝ) / 69 ^ (7 : ℝ) := by
  refine ⟨passage (by norm_num) (by norm_num) (by positivity) (by positivity)
    (fun x _ => by fun_prop)
    ?_ ?_, ?_⟩
  · rw [← rpow_add (by norm_num), log_rpow (by norm_num)]
    norm_num
  · rw [← rpow_add (by norm_num), log_rpow (by norm_num)]
    norm_num
  · rw [show (7 : ℝ) = (7 : ℕ) by norm_num, rpow_natCast, rpow_natCast]
    norm_num

/-- **Unbounded distribution, example.** For `φ(y) = exp(-y)` and `β = 7` the integral is
`6! = 720`. -/
theorem factorial : ∫ y in Ioi (0 : ℝ), y ^ ((7 : ℝ) - 1) * exp (-y) = 720 := by
  have h := Gamma_eq_integral (s := 7) (by norm_num)
  have g : Gamma 7 = 720 := by
    have := Gamma_nat_eq_factorial 6
    rw [show ((6 : ℕ) : ℝ) + 1 = 7 by norm_num] at this
    rw [this]; norm_num [Nat.factorial]
  rw [← g, h]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ => mul_comm _ _

/-- `spread` with `β = 7`: regions of strength `s` creep at the rate `σ³ exp(-s/σ)`, and their
density is proportional to `s⁶`. The sum is finite, `720 σ¹⁰`. -/
theorem Example.spread_applied {σ : ℝ} (hσ : 0 < σ) :
    ∫ s in Ioi (0 : ℝ), s ^ ((7 : ℝ) - 1) * (σ ^ (3 : ℝ) * exp (-(s / σ)))
      = 720 * σ ^ (10 : ℝ) := by
  have h := spread (k := 3) (β := 7) (fun u => exp (-u)) hσ
  rw [h, factorial]
  norm_num
  ring

/-- `spreadPassage`. `β = 7`, a reduction factor of 129 and a highest strength of 200 MPa. At 100
MPa the exponent is at least 6.5 and below 10. -/
theorem Example.spreadPassage_applied :
    ∃ n : ℝ, HasDerivAt
      (fun x => 3 * x + log (exp (7 * (x - log 200)) + (1 - exp (7 * (x - log 200))) / 129)) n
      (log 100) ∧ 6.5 ≤ n ∧ n < 10 := by
  obtain ⟨-, h, -, h1, h2⟩ := spreadPassage (k := 3) (β := 7) (S := 129) (m := log 200)
    (x := log 100) (by norm_num) (by norm_num)
  refine ⟨_, h, ?_, by linarith⟩
  have : log 200 - log (129 - 1) / 7 ≤ log 100 := by
    rw [show (129 - 1 : ℝ) = 2 ^ (7 : ℕ) by norm_num, log_pow,
      show (200 : ℝ) = 2 * 100 by norm_num, log_mul (by norm_num) (by norm_num)]
    push_cast
    linarith
  linarith [h2 this]

/-- `threshold` at 150 MPa. A threshold of 100 MPa with `k = 3` gives `n = 9`. -/
theorem Example.threshold_applied : HasDerivAt (fun x => 3 * log (exp x - 100)) 9 (log 150) := by
  have h := (threshold (k := 3) (s := 100) (x := log 150) (by norm_num) (by norm_num)
    (by rw [exp_log] <;> norm_num)).1
  simp only [exp_log (show (0 : ℝ) < 150 by norm_num)] at h
  convert h using 1
  norm_num

/-- `parallel`. Two parallel mechanisms with the exponents 3 and 13 at equal rates: the exponent is
8. -/
theorem Example.parallel_applied : HasDerivAt (fun x => log (exp (3 * x) + exp (13 * x))) 8 0 := by
  have h := (parallel (f := fun (i : Fin 2) x => (![3, 13] : Fin 2 → ℝ) i * x)
    (n := fun i _ => (![3, 13] : Fin 2 → ℝ) i) (c := fun _ _ => 0)
    (fun i x => by simpa using (hasDerivAt_id x).const_mul ((![3, 13] : Fin 2 → ℝ) i))
    (fun i x => hasDerivAt_const x _) 0).1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  convert h using 1
  norm_num

/-- `parallel`, the second statement, for the same mechanisms: the derivative of the exponent is 25,
the variance of 3 and 13. -/
theorem Example.parallel_applied_2 :
    HasDerivAt (fun x => ∑ i : Fin 2, exp ((![3, 13] : Fin 2 → ℝ) i * x)
      / (∑ j : Fin 2, exp ((![3, 13] : Fin 2 → ℝ) j * x)) * (![3, 13] : Fin 2 → ℝ) i) 25 0 := by
  have h := (parallel (f := fun (i : Fin 2) x => (![3, 13] : Fin 2 → ℝ) i * x)
    (n := fun i _ => (![3, 13] : Fin 2 → ℝ) i) (c := fun _ _ => 0)
    (fun i x => by simpa using (hasDerivAt_id x).const_mul ((![3, 13] : Fin 2 → ℝ) i))
    (fun i x => hasDerivAt_const x _) 0).2
  convert h using 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `heat` at 140 MPa. Thermal activation with a strength of 20 MPa and `k = 3`: `n` is above
10. -/
theorem Example.heat_applied :
    ∃ n : ℝ, HasDerivAt (fun x => 3 * x + log (sinh (exp x / 20))) n (log 140) ∧ 10 < n := by
  refine ⟨_, (heat (k := 3) (s := 20) (x := log 140) (by norm_num)).1, ?_⟩
  have e : exp (log 140) / 20 = 7 := by rw [exp_log (by norm_num)]; norm_num
  simp only [e]
  have h : 0 < sinh 7 := sinh_pos_iff.2 (by norm_num)
  have : 7 < 7 * cosh 7 / sinh 7 := by
    rw [lt_div_iff₀ h]
    linarith [sinh_lt_cosh 7]
  linarith

end StressExponent
