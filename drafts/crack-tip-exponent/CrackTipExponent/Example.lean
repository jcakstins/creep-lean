module

public import CrackTipExponent.SteadyGrowth

/-!
# The theorems applied to numbers

`ln σ` and the creep strain increase at the rate 1. The exponent at constant state is 10, that of
the adapted rate 5. At constant stress the excess `L` decreases by `5 L` per unit of strain. The
creep rate `exp (5 u + 1)` satisfies these conditions with the constant excess 1. The last three
cases have other numbers, which stand in their descriptions.
-/

@[expose] public section

open Set Real

namespace CrackTipExponent

private lemma grows (k b : ℝ) (u : ℝ) : HasDerivAt (fun u : ℝ => k * u + b) k u := by
  simpa using ((hasDerivAt_id u).const_mul k).add_const b

private lemma path (u : ℝ) : HasDerivAt (fun u : ℝ => 5 * u + 1) (10 * 1 + -5) u :=
  (grows 5 1 u).congr_deriv (by norm_num)

private lemma adapted (u : ℝ) : HasDerivAt (fun x : ℝ => 5 * x) 5 u := by
  simpa using grows 5 0 u

/-- `bounds`. -/
theorem Example.bounds_applied :
    (5 : ℝ) * 2 ≤ 5 * 2 + 1 ∧ (5 : ℝ) * 2 + 1 ≤ 5 * 0 + 1 + 10 * (2 - 0) :=
  bounds (x := fun u => u) (x' := fun _ => 1) (y := fun u => 5 * u + 1) (n := fun _ => 10)
    (c := fun _ => -5) (S := fun x => 5 * x) (S' := fun _ => 5) (t := 2)
    (ht := by norm_num)
    (hx := fun u _ => hasDerivAt_id' u)
    (hy := fun u _ => path u)
    (hS := fun u _ => adapted u)
    (load := fun _ _ => by norm_num)
    (least := fun _ _ => by norm_num)
    (most := fun _ _ => le_rfl)
    (above := fun _ _ _ => by norm_num)
    (below := fun u _ h => by norm_num at h)
    (start := by norm_num)

/-- `smallStrain` with the strain 0.1. -/
theorem Example.smallStrain_applied :
    exp (5 * 0 + 1) * exp (0.1 - 0) ^ (10 : ℝ) * exp (-(5 * (0.1 - 0))) ≤ exp (5 * 0.1 + 1) :=
  smallStrain (x := fun u => u) (x' := fun _ => 1) (y := fun u => 5 * u + 1) (n := fun _ => 10)
    (c := fun _ => -5) (e := fun u => u) (e' := fun _ => 1) (t := 0.1)
    (ht := by norm_num)
    (hx := fun u _ => hasDerivAt_id' u)
    (hy := fun u _ => path u)
    (he := fun u _ => hasDerivAt_id' u)
    (load := fun _ _ => by norm_num)
    (least := fun _ _ => le_rfl)
    (hard := fun _ _ => by norm_num)

/-- `largeStrain`. The excess stays at most 1. -/
theorem Example.largeStrain_applied : (5 : ℝ) * 2 + 1 - 5 * 2 ≤ 1 :=
  largeStrain (x := fun u => u) (x' := fun _ => 1) (y := fun u => 5 * u + 1) (n := fun _ => 10)
    (c := fun _ => -5) (S := fun x => 5 * x) (S' := fun _ => 5) (e' := fun _ => 1)
    (d := 5) (κ := 1) (h := 5) (t := 2)
    (ht := by norm_num)
    (hh := by norm_num)
    (hd := by norm_num)
    (hx := fun u _ => hasDerivAt_id' u)
    (hy := fun u _ => path u)
    (hS := fun u _ => adapted u)
    (load := fun _ _ => by norm_num)
    (slow := fun _ _ => by norm_num)
    (creep := fun _ _ => by norm_num)
    (most := fun _ _ => by norm_num)
    (adapt := fun _ _ _ => by norm_num)
    (hb := by norm_num)
    (pos := by norm_num)
    (start := by norm_num)

/-- `largeStrain`, excess at the start. With the constant excess 1 and `b = 1`, `a = 0`, the limit
is reached. -/
theorem Example.decay_applied : (5 : ℝ) * 2 + 1 - 5 * 2 ≤ 1 + 0 * exp (-(5 * (2 - 0))) :=
  decay (x := fun u => u) (x' := fun _ => 1) (y := fun u => 5 * u + 1) (n := fun _ => 10)
    (c := fun _ => -5) (S := fun x => 5 * x) (S' := fun _ => 5) (e := fun u => u)
    (e' := fun _ => 1) (d := 5) (κ := 1) (h := 5) (t := 2)
    (ht := by norm_num)
    (hh := by norm_num)
    (hd := by norm_num)
    (hx := fun u _ => hasDerivAt_id' u)
    (hy := fun u _ => path u)
    (hS := fun u _ => adapted u)
    (he := fun u _ => hasDerivAt_id' u)
    (load := fun _ _ => by norm_num)
    (slow := fun _ _ => by norm_num)
    (creep := fun _ _ => by norm_num)
    (most := fun _ _ => by norm_num)
    (adapt := fun _ _ _ => by norm_num)
    (hb := by norm_num)
    (pos := by norm_num)
    (ha := le_rfl)
    (start := by norm_num)

/-- The same at constant stress, where the excess `exp (-u)` decreases with `h = 1` from 1, with
`b = 0` and `a = 1`. -/
theorem Example.decay_applied_2 : exp (-2 : ℝ) - 0 ≤ 0 + 1 * exp (-(1 * (2 - 0))) :=
  decay (x := fun _ => 0) (x' := fun _ => 0) (y := fun u => exp (-u)) (n := fun _ => 10)
    (c := fun u => -exp (-u)) (S := fun _ => 0) (S' := fun _ => 0) (e := fun u => u)
    (e' := fun _ => 1) (d := 10) (κ := 0) (h := 1) (t := 2)
    (ht := by norm_num)
    (hh := one_pos)
    (hd := by norm_num)
    (hx := fun u _ => hasDerivAt_const u 0)
    (hy := fun u _ => by simpa using (hasDerivAt_neg' u).exp)
    (hS := fun _ _ => hasDerivAt_const _ 0)
    (he := fun u _ => hasDerivAt_id' u)
    (load := fun _ _ => le_rfl)
    (slow := fun _ _ => by norm_num)
    (creep := fun _ _ => zero_le_one)
    (most := fun _ _ => by norm_num)
    (adapt := fun _ _ _ => by norm_num)
    (hb := by norm_num)
    (pos := le_rfl)
    (ha := zero_le_one)
    (start := by norm_num)

/-- From 20 above `b`, a strain of 3 with `h = 1` leaves 1, because `ln 20` is below 3. -/
theorem Example.removed_applied : (20 : ℝ) * exp (-(1 * 3)) ≤ 1 := by
  refine removed one_pos (by norm_num) one_pos ?_
  rw [div_one, div_one, log_le_iff_le_exp (by norm_num)]
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3
    _ = exp 3 := by
      rw [← exp_natCast_mul]
      norm_num

/-- A group that varies: `P = 0.05/(1 - x/40)` with `d = 1` has the excess `x - x²/40`. At `x = 1`
it lies between 0.95 and 1. -/
theorem Example.variableGroup_applied :
    (1 : ℝ) - 1 * 0.1 * 1 / 2 ≤ (1 - 1 ^ 2 / 40) / 1 ∧ ((1 : ℝ) - 1 ^ 2 / 40) / 1 ≤ 1 := by
  refine variableGroup (L := fun x => x - x ^ 2 / 40) (P := fun x => 0.05 / (1 - x / 40)) one_pos
    zero_le_one (fun x hx => ?_) (by norm_num) (fun x hx => ?_) fun x hx => ?_
  · have h : 40 - x ≠ 0 := by linarith [hx.2]
    refine ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 40)).congr_deriv ?_
    rw [show 1 - x / 40 = (40 - x) / 40 by ring]
    field_simp
    norm_num
    ring
  · exact div_nonneg (by norm_num) (by linarith [hx.2])
  · rw [div_le_iff₀ (by linarith [hx.2])]
    linarith [hx.2]

end CrackTipExponent
