module

public import StrengthEvolution.CommonFactor
public import StrengthEvolution.EqualState
public import StrengthEvolution.OneVariable

/-!
# Cases with numbers

The theorems of this library, each applied to a case in which all its conditions are met. In most of
them the creep rate is `exp (10 x - X)` with the exponent 10 at constant state, `E = 1`, and the
state `X` increases at the rate 3.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthEvolution

/-- The logarithm of the creep rate at `(ln σ, T, X)`, the same at all temperatures: the exponent is
10 at constant state, and the rate decreases with the state `X`. -/
def Example.rate : ℝ × ℝ × ℝ → ℝ := fun p => 10 * p.1 - p.2.2

/-- The logarithm of the creep rate has a derivative everywhere. -/
lemma Example.rateDiff (p : ℝ × ℝ × ℝ) : DifferentiableAt ℝ rate p :=
  (differentiableAt_fst.const_mul 10).sub (differentiableAt_snd.comp p differentiableAt_snd)

/-- The derivative of a line through the origin. -/
lemma Example.line (c : ℝ) : HasDerivAt (fun u : ℝ => c * u) c 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_mul c

/-- In this state the creep rate is 1, and with `E = 1` the logarithm of the stress decreases at the
rate 1 during relaxation. -/
lemma Example.slow :
    HasDerivAt (fun u : ℝ => -u) (-1 * exp (rate (-(0 : ℝ), 873, 3 * 0)) / exp (-(0 : ℝ))) 0 := by
  simpa [rate] using (hasDerivAt_id' (0 : ℝ)).fun_neg

/-- `chain`. The stress decreases and the temperature increases at the rate 1. -/
theorem Example.chain_applied :
    HasDerivAt (fun u : ℝ => rate (-u, 873 + u, 3 * u)) (10 * -1 + 0 * 1 + -3) 0 :=
  chain (f := rate) (g := fun _ => 3) (x := fun u => -u) (τ := fun u => 873 + u)
    (X := fun u => 3 * u) (Y := fun u => 3 * u) (s := 0) (rateDiff _) (hasDerivAt_neg 0)
    ((hasDerivAt_id' (0 : ℝ)).const_add 873) (line 3) rfl (line 3)
    (by simpa [rate] using (line 3).fun_neg)
    (by simpa [rate] using ((hasDerivAt_id (-(0 : ℝ))).const_mul 10).sub_const (3 * 0))
    (by simpa [rate] using hasDerivAt_const (873 + 0 : ℝ) (0 : ℝ))

/-- `relaxation`. In this state the exponent of relaxation is `10 + 3 = 13`. -/
theorem Example.relaxation_applied :
    HasDerivAt (fun u : ℝ => rate (-u, 873, 3 * u))
      ((10 - exp (-(0 : ℝ)) / 1 * -3) * (-1 * exp (rate (-(0 : ℝ), 873, 3 * 0)) / exp (-(0 : ℝ))))
      0 :=
  relaxation (f := rate) (g := fun _ => 3) (x := fun u => -u) (X := fun u => 3 * u)
    (Y := fun u => 3 * u) (s := 0) (q := 0) one_ne_zero (rateDiff _) slow (line 3) rfl (line 3)
    (by simpa [rate] using (line 3).fun_neg)
    (by simpa [rate] using ((hasDerivAt_id (-(0 : ℝ))).const_mul 10).sub_const (3 * 0))
    (by simpa [rate] using hasDerivAt_const (873 : ℝ) (0 : ℝ))

/-- `constantRate`. At constant creep rate the logarithm of the stress increases by 0.3 per unit of
strain, `10 · 0.3 = 3`. -/
theorem Example.constantRate_applied : (10 : ℝ) * 0.3 = -(-3) :=
  constantRate (f := rate) (g := fun _ => 3) (x := fun u => 0.3 * u) (X := fun u => 3 * u)
    (Y := fun u => 3 * u) (T := 873) (t := 0) (s := 0) (q := 0) (r := 0) (rateDiff _)
    (.of_forall fun u => by simp only [rate]; ring) (by simpa using line 0.3) (line 3) rfl (line 3)
    (by simpa [rate] using (line 3).fun_neg)
    (by simpa [rate] using ((hasDerivAt_id ((0.3 : ℝ) * 0)).const_mul 10).sub_const (3 * 0))
    (by simpa [rate] using hasDerivAt_const (873 : ℝ) (0 : ℝ))

/-- `equalState`. The exponent 13 of the relaxation curve and the slope -3 of the creep curve give
the exponent 10. -/
theorem Example.equalState_applied :
    (3 : ℝ) * 0 = 3 * 0 ∧ (10 : ℝ) = 13 + exp (-(0 : ℝ)) / 1 * -3 :=
  equalState (f := rate) (g := fun _ => 3) (x := fun u => -u) (X := fun u => 3 * u)
    (Y := fun u => 3 * u) (T := 873) (s := 0) (q := 0) one_ne_zero
    (fun a b h => by simpa [rate] using h) rfl (rateDiff _) slow (line 3) (line 3)
    (by simpa [rate] using (line 3).fun_neg)
    (by simpa [rate] using ((hasDerivAt_id (-(0 : ℝ))).const_mul 10).sub_const (3 * 0))
    (by simpa [rate] using hasDerivAt_const (873 : ℝ) (0 : ℝ))
    (by
      have a := ((line (-1)).const_mul 10).sub (line 3)
      have e : (fun u : ℝ => 10 * (-1 * u) - 3 * u) = fun u => rate (-u, 873, 3 * u) := by
        funext u; simp only [rate]; ring
      have b : HasDerivAt (fun u : ℝ => rate (-u, 873, 3 * u)) (10 * -1 - 3) 0 := by
        rw [← e]
        exact a
      exact b.congr_deriv (by norm_num [rate]))

/-- The state `1 - exp (-t)` follows the law `X' = 1 - X`. -/
theorem Example.hardening (t : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - exp (-t)) (1 - (1 - exp (-t))) t := by
  simpa using ((hasDerivAt_neg t).exp).const_sub 1

/-- `oneDirection`. This state changes in one direction. -/
theorem Example.oneDirection_applied :
    MonotoneOn (fun t : ℝ => 1 - exp (-t)) (Icc 0 5) ∨
    AntitoneOn (fun t : ℝ => 1 - exp (-t)) (Icc 0 5) :=
  oneDirection (h := fun y => 1 - y) fun t _ => Example.hardening t

/-- `oneDirection`, creep rate. The logarithm of the creep rate is `-10 X` for the same state. At
the time 1 it is not below both values at the times 0 and 5. -/
theorem Example.noMinimum_applied :
    -10 * (1 - exp (-0)) ≤ -10 * (1 - exp (-1)) ∨ -10 * (1 - exp (-5)) ≤ -10 * (1 - exp (-1)) :=
  noMinimum (X := fun t => 1 - exp (-t)) (h := fun y => 1 - y) (r := fun y => -10 * y)
    (fun t _ => Example.hardening t) (.inr fun _ _ h => mul_le_mul_of_nonpos_left h (by norm_num))
    zero_le_one (by norm_num)

/-- `noLoss`. With the exponent 10 and no loss of strength, an increase of `ln σ` by 0.1 gives at
most 1 in `ln R`. -/
theorem Example.noLoss_applied : (10 * 0.1 - 2) - (10 * 0 - 2) ≤ (10 : ℝ) * (0.1 - 0) :=
  noLoss (f := fun x y => 10 * x - y) (by norm_num) le_rfl (fun x a b h => sub_le_sub_left h _)
    (fun x _ => by fun_prop)
    (fun x _ => by
      have : HasDerivAt (fun x : ℝ => 10 * x - 2) 10 x := by
        simpa using ((hasDerivAt_id' x).const_mul (10 : ℝ)).sub_const 2
      exact this.deriv.le)

/-- `commonFactor`. The states `exp (-u)` and `exp (-2 t)` with the law `X' = -D X` for `D = 1` and
`D = 2`. -/
theorem Example.commonFactor_applied :
    ∀ t ∈ Icc (0 : ℝ) 5, exp (-(2 * t)) = exp (-(2 * t)) ∧
    2 * exp (-(2 * t)) * t = exp (-(2 * t)) * (2 * t) :=
  commonFactor (G := fun y => -y) (X := fun u : ℝ => exp (-u)) (Y := fun t : ℝ => exp (-(2 * t)))
    (ρ := fun y => y) (K := 1) (LipschitzWith.of_dist_le_mul fun a b => by simp [dist_neg_neg])
    (fun u => by simpa using (hasDerivAt_neg u).exp)
    (fun t _ => (((hasDerivAt_id' t).const_mul (2 : ℝ)).fun_neg).exp.congr_deriv (by simp; ring))
    (by norm_num)

/-- `oneScale`. With `θ = 50`, `k = 3`, the exponents 14 of the rate and 2 of the product and the
activation energies 600 and 100 in kJ/mol, the activation energy of the factor is
`600 - 50 · 11 = 50`. -/
theorem Example.line_applied : (100 : ℝ) = 50 * 2 ∧ (50 : ℝ) = 600 - 100 / 2 * (14 - 3) :=
  oneScale (a := fun v => 50 * v) (s := fun v => -50 * v) (φ := fun z => 11 * z)
    (ψ := fun z => 2 * z) (x := 0) (v := 0) (line 50) (line (-50)) (by fun_prop) (by fun_prop)
    (((line 14).congr_of_eventuallyEq (.of_forall fun x => by ring)))
    (((line 600).congr_of_eventuallyEq (.of_forall fun v => by ring)))
    ((line 2).congr_of_eventuallyEq (.of_forall fun x => by ring))
    ((line 100).congr_of_eventuallyEq (.of_forall fun v => by ring)) two_ne_zero

/-- `initial`. With `k = 3` and the exponent 10, a strength that is lower by 1 % gives a creep rate
that is higher by 7 %. -/
theorem Example.initial_applied : HasDerivAt (fun y : ℝ => 0 + 3 * 1 + 7 * (1 - y)) (-(10 - 3)) 0 :=
  initial (F := fun z => 7 * z) (by fun_prop)
    (((((hasDerivAt_id' (1 : ℝ)).const_mul 3).const_add 0).add
      (((hasDerivAt_id' (1 : ℝ)).sub_const 0).const_mul 7)).congr_deriv (by norm_num))

/-- `sameExponent`. Two tests through the same point, with the states `3 u` and `3 (u - 1)` at the
times 0 and 1. The first has the exponent 13 there, and the second has this exponent and no other.
-/
theorem Example.sameExponent_applied :
    ∃! r : ℝ, HasDerivAt (fun u : ℝ => rate (-(u - 1), 873, 3 * (u - 1)))
      (r * (-1 * exp (rate (-((1 : ℝ) - 1), 873, 3 * (1 - 1))) / exp (-((1 : ℝ) - 1)))) 1 := by
  have e : ∀ u : ℝ, rate (-u, 873, 3 * u) = -13 * u := fun u => by simp only [rate]; ring
  have move : ∀ {F : ℝ → ℝ} {c : ℝ}, HasDerivAt F c 0 → HasDerivAt (fun u => F (u - 1)) c 1 :=
    fun {F c} hF => (HasDerivAt.comp (h := fun u => u - 1) (1 : ℝ) (by simpa using hF)
      ((hasDerivAt_id' (1 : ℝ)).sub_const 1)).congr_deriv (mul_one c)
  refine ⟨13, ?_, fun r second => Eq.symm ?_⟩
  · have f : ∀ u : ℝ, rate (-(u - 1), 873, 3 * (u - 1)) = -13 * (u - 1) := fun u => e (u - 1)
    simp only [f]
    exact (move (F := fun u => -13 * u) (line (-13))).congr_deriv (by norm_num)
  · exact sameExponent (f := rate) (g := fun _ => 3) (x₁ := fun u => -u) (x₂ := fun u => -(u - 1))
      (X₁ := fun u => 3 * u) (X₂ := fun u => 3 * (u - 1)) (T := 873) (E := 1) (t₁ := 0) (t₂ := 1)
      one_ne_zero (by norm_num) (fun a b h => by simpa [rate] using h) (by norm_num) (rateDiff _)
      slow (by simpa [rate] using move (F := fun u => -u) (hasDerivAt_neg 0)) (line 3)
      (move (line 3)) (by simp only [e]; exact (line (-13)).congr_deriv (by norm_num [rate])) second

/-- `twoTemperatures`. The state `1 - exp (-u)` of two tests with the law `dX/du = 1 - X`, at 773
and 823 K. -/
theorem Example.twoTemperatures_applied :
    ∀ u ∈ Icc (0 : ℝ) 5, 1 - exp (-u) = 1 - exp (-u) ∧
    rate (-u, 823, 1 - exp (-u)) - rate (-u, 773, 1 - exp (-u))
      = rate (-u, 823, 1 - exp (-u)) - rate (-u, 773, 1 - exp (-u)) :=
  twoTemperatures (f := rate) (h := fun _ y => 1 - y) (K := 1) (x := fun u => -u)
    (fun _ => LipschitzWith.of_dist_le_mul fun a b => by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [show 1 - a - (1 - b) = b - a by ring, abs_sub_comm])
    (fun u _ => by simpa using ((hasDerivAt_neg u).exp).const_sub 1)
    (fun u _ => by simpa using ((hasDerivAt_neg u).exp).const_sub 1) rfl

end StrengthEvolution
