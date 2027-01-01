module

public import Mathlib

/-!
# Creep rate of a material point that approaches a crack tip

`t` is a parameter along the path of the material point, for example the time. `x` is the logarithm of the stress, `y` the
logarithm of the creep rate and `e` the creep strain. By Theorem 1 of the draft on the strength evolution,
`y' = n x' + c`, where `n` is the exponent at constant state and `c` the rate of change of `y` in a creep test at constant
stress in the same state. `S` is the logarithm of the adapted creep rate as a function of `x`.
-/

@[expose] public section

open Set Real

namespace CrackTipExponent

/-- A function that starts at zero or above and does not decrease where it is negative stays at zero or above. -/
theorem stays {D D' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hD : ∀ u ∈ Icc 0 t, HasDerivAt D (D' u) u) (start : 0 ≤ D 0)
    (up : ∀ u ∈ Icc 0 t, D u < 0 → 0 ≤ D' u) : 0 ≤ D t := by
  by_contra! neg
  have cont : ContinuousOn D (Icc 0 t) := fun u hu => (hD u hu).continuousAt.continuousWithinAt
  let A := {u ∈ Icc 0 t | 0 ≤ D u}
  have closed : IsClosed A := cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have compact : IsCompact A := isCompact_Icc.of_isClosed_subset closed fun u hu => hu.1
  obtain ⟨a, ha, last⟩ := compact.exists_isGreatest ⟨0, left_mem_Icc.2 ht, start⟩
  have sub : Icc a t ⊆ Icc 0 t := Icc_subset_Icc ha.1.1 le_rfl
  have below : ∀ u ∈ Ioo a t, D u < 0 := fun u hu => by
    by_contra! h
    exact absurd (last ⟨sub (Ioo_subset_Icc_self hu), h⟩) (not_le.2 hu.1)
  have mono : MonotoneOn D (Icc a t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D') (convex_Icc a t) (cont.mono sub)
      (fun u hu => (hD u (sub (interior_subset hu))).hasDerivWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    exact up u (sub (Ioo_subset_Icc_self hu)) (below u hu)
  have := mono (left_mem_Icc.2 ha.1.2) (right_mem_Icc.2 ha.1.2) ha.1.2
  linarith [ha.2]

variable {x x' y n c e e' S S' : ℝ → ℝ} {t N : ℝ}

/-- **Theorem A (bounds).** The stress does not decrease along the path. The exponent at constant state is at least that of the
adapted rate and at most `N`. Creep at constant stress does not increase the rate above the adapted rate and does not
decrease it below. If the rate is at least the adapted rate at the start, it stays there, and it increases at most with the
exponent `N`. -/
theorem bounds (ht : 0 ≤ t) (hx : ∀ u ∈ Icc 0 t, HasDerivAt x (x' u) u)
    (hy : ∀ u ∈ Icc 0 t, HasDerivAt y (n u * x' u + c u) u) (hS : ∀ u ∈ Icc 0 t, HasDerivAt S (S' (x u)) (x u))
    (load : ∀ u ∈ Icc 0 t, 0 ≤ x' u) (least : ∀ u ∈ Icc 0 t, S' (x u) ≤ n u) (most : ∀ u ∈ Icc 0 t, n u ≤ N)
    (above : ∀ u ∈ Icc 0 t, S (x u) ≤ y u → c u ≤ 0) (below : ∀ u ∈ Icc 0 t, y u < S (x u) → 0 ≤ c u)
    (start : S (x 0) ≤ y 0) : S (x t) ≤ y t ∧ y t ≤ y 0 + N * (x t - x 0) := by
  have low : ∀ s ∈ Icc 0 t, S (x s) ≤ y s := fun s hs => by
    have sub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc le_rfl hs.2
    have := stays (D := fun u => y u - S (x u)) (D' := fun u => n u * x' u + c u - S' (x u) * x' u) hs.1
      (fun u hu => (hy u (sub hu)).sub ((hS u (sub hu)).comp u (hx u (sub hu)))) (by simpa using start) fun u hu neg => by
        have a := below u (sub hu) (by linarith)
        have b := mul_le_mul_of_nonneg_right (least u (sub hu)) (load u (sub hu))
        linarith
    linarith
  refine ⟨low t (right_mem_Icc.2 ht), ?_⟩
  have := stays (D := fun u => y 0 + N * (x u - x 0) - y u) (D' := fun u => N * x' u - (n u * x' u + c u)) ht
    (fun u hu => ((((hx u hu).sub_const _).const_mul N).const_add _).sub (hy u hu)) (by simp) fun u hu _ => by
      have a := above u hu (low u hu)
      have b := mul_le_mul_of_nonneg_right (most u hu) (load u hu)
      linarith
  linarith

/-- **Theorem B (small strain).** The stress does not decrease, the exponent at constant state is at least `m`, and creep at
constant stress decreases `ln R` by at most `H` per unit of creep strain. The rate is then at least that at constant state
with the exponent `m`, times `exp (-H e)`. -/
theorem smallStrain {m H : ℝ} (ht : 0 ≤ t) (hx : ∀ u ∈ Icc 0 t, HasDerivAt x (x' u) u)
    (hy : ∀ u ∈ Icc 0 t, HasDerivAt y (n u * x' u + c u) u) (he : ∀ u ∈ Icc 0 t, HasDerivAt e (e' u) u)
    (load : ∀ u ∈ Icc 0 t, 0 ≤ x' u) (least : ∀ u ∈ Icc 0 t, m ≤ n u) (hard : ∀ u ∈ Icc 0 t, -(H * e' u) ≤ c u) :
    exp (y 0) * exp (x t - x 0) ^ m * exp (-(H * (e t - e 0))) ≤ exp (y t) := by
  have := stays (D := fun u => y u - y 0 - m * (x u - x 0) + H * (e u - e 0))
    (D' := fun u => n u * x' u + c u - m * x' u + H * e' u) ht
    (fun u hu => (((hy u hu).sub_const _).sub (((hx u hu).sub_const _).const_mul m)).add (((he u hu).sub_const _).const_mul H))
    (by simp) fun u hu _ => by
      have a := hard u hu
      have b := mul_le_mul_of_nonneg_right (least u hu) (load u hu)
      linarith
  rw [← exp_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith

/-- **Theorem C (large strain).** The stress does not decrease, `ln σ` increases by at most `κ` per unit of creep strain, the
exponent at constant state exceeds that of the adapted rate by at most `d`, and at constant stress the excess `L = y - S`
decreases by at least `h L` per unit of creep strain. An excess that is at most `b ≥ d κ / h` at the start stays at most `b`. -/
theorem largeStrain {d κ h b : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hd : 0 ≤ d) (hx : ∀ u ∈ Icc 0 t, HasDerivAt x (x' u) u)
    (hy : ∀ u ∈ Icc 0 t, HasDerivAt y (n u * x' u + c u) u) (hS : ∀ u ∈ Icc 0 t, HasDerivAt S (S' (x u)) (x u))
    (load : ∀ u ∈ Icc 0 t, 0 ≤ x' u) (slow : ∀ u ∈ Icc 0 t, x' u ≤ κ * e' u) (creep : ∀ u ∈ Icc 0 t, 0 ≤ e' u)
    (most : ∀ u ∈ Icc 0 t, n u - S' (x u) ≤ d)
    (adapt : ∀ u ∈ Icc 0 t, S (x u) ≤ y u → c u ≤ -(h * (y u - S (x u)) * e' u))
    (hb : d * κ / h ≤ b) (pos : 0 ≤ b) (start : y 0 - S (x 0) ≤ b) : y t - S (x t) ≤ b := by
  have := stays (D := fun u => b - (y u - S (x u))) (D' := fun u => -(n u * x' u + c u - S' (x u) * x' u)) ht
    (fun u hu => ((hy u hu).sub ((hS u hu).comp u (hx u hu))).const_sub b) (by simpa using start) fun u hu neg => by
      have a := adapt u hu (by linarith)
      have q := mul_le_mul_of_nonneg_right (most u hu) (load u hu)
      have r := mul_le_mul_of_nonneg_left (slow u hu) hd
      have k : d * κ ≤ h * (y u - S (x u)) := by
        rw [div_le_iff₀ hh] at hb
        nlinarith
      have w := mul_le_mul_of_nonneg_right k (creep u hu)
      nlinarith
  linarith

/-- **Theorem C, excess at the start.** Under the conditions of Theorem C on the path, let `b ≥ d κ / h` and `b ≥ 0`, and let the excess
at the start be at most `b + a` with `a ≥ 0`. The part `a` decreases at least by the factor `exp (-h (e - e₀))` with the creep strain
`e - e₀` of the path. -/
theorem decay {d κ h b a : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hd : 0 ≤ d) (hx : ∀ u ∈ Icc 0 t, HasDerivAt x (x' u) u)
    (hy : ∀ u ∈ Icc 0 t, HasDerivAt y (n u * x' u + c u) u) (hS : ∀ u ∈ Icc 0 t, HasDerivAt S (S' (x u)) (x u))
    (he : ∀ u ∈ Icc 0 t, HasDerivAt e (e' u) u) (load : ∀ u ∈ Icc 0 t, 0 ≤ x' u) (slow : ∀ u ∈ Icc 0 t, x' u ≤ κ * e' u)
    (creep : ∀ u ∈ Icc 0 t, 0 ≤ e' u) (most : ∀ u ∈ Icc 0 t, n u - S' (x u) ≤ d)
    (adapt : ∀ u ∈ Icc 0 t, S (x u) ≤ y u → c u ≤ -(h * (y u - S (x u)) * e' u))
    (hb : d * κ / h ≤ b) (pos : 0 ≤ b) (ha : 0 ≤ a) (start : y 0 - S (x 0) ≤ b + a) :
    y t - S (x t) ≤ b + a * exp (-(h * (e t - e 0))) := by
  have := stays (D := fun u => b + a * exp (-(h * (e u - e 0))) - (y u - S (x u)))
    (D' := fun u => a * (exp (-(h * (e u - e 0))) * -(h * e' u)) - (n u * x' u + c u - S' (x u) * x' u)) ht
    (fun u hu => ((((((he u hu).sub_const _).const_mul h).fun_neg).exp.const_mul a).const_add b).sub
      ((hy u hu).sub ((hS u hu).comp u (hx u hu)))) (by simpa using start) fun u hu neg => by
      have g : 0 ≤ a * exp (-(h * (e u - e 0))) := mul_nonneg ha (exp_pos _).le
      have p := adapt u hu (by linarith)
      have q := mul_le_mul_of_nonneg_right (most u hu) (load u hu)
      have r := mul_le_mul_of_nonneg_left (slow u hu) hd
      have k : d * κ + h * (a * exp (-(h * (e u - e 0)))) ≤ h * (y u - S (x u)) := by
        rw [div_le_iff₀ hh] at hb
        nlinarith
      have w := mul_le_mul_of_nonneg_right k (creep u hu)
      nlinarith
  linarith

/-- **Strain that removes the excess at the start.** In the limit of `decay`, the part `a` is at most `δ` once the creep strain `ε`
is at least `ln (a/δ) / h`. -/
theorem removed {h a δ ε : ℝ} (hh : 0 < h) (ha : 0 < a) (hδ : 0 < δ) (hε : log (a / δ) / h ≤ ε) : a * exp (-(h * ε)) ≤ δ := by
  have e : log (a / δ) ≤ h * ε := by rwa [div_le_iff₀' hh] at hε
  have := (log_le_iff_le_exp (div_pos ha hδ)).1 e
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  rwa [div_le_iff₀' hδ] at this

/-- **Linear adaptation with a group that varies along the path.** The excess `L` changes by `d - P L` per unit of `x = ln (σ/σ₀)`, and it
is zero at the start. If the group `P` lies between 0 and `p` on the path, the excess divided by `X` lies between `d - d p X/2` and
`d`. The mean exponent is this value plus the exponent of the adapted rate. -/
theorem variableGroup {L P : ℝ → ℝ} {d p X : ℝ} (hX : 0 < X) (hd : 0 ≤ d)
    (hL : ∀ x ∈ Icc 0 X, HasDerivAt L (d - P x * L x) x) (start : L 0 = 0) (low : ∀ x ∈ Icc 0 X, 0 ≤ P x)
    (high : ∀ x ∈ Icc 0 X, P x ≤ p) : d - d * p * X / 2 ≤ L X / X ∧ L X / X ≤ d := by
  have sub : ∀ x ∈ Icc 0 X, Icc 0 x ⊆ Icc 0 X := fun x hx => Icc_subset_Icc le_rfl hx.2
  have pos : ∀ x ∈ Icc 0 X, 0 ≤ L x := fun x hx =>
    stays hx.1 (fun u hu => hL u (sub x hx hu)) start.ge fun u hu neg => by
      nlinarith [mul_nonneg (low u (sub x hx hu)) (neg_nonneg.2 neg.le)]
  have top : ∀ x ∈ Icc 0 X, L x ≤ d * x := fun x hx => by
    have := stays (D := fun u => d * u - L u) (D' := fun u => d * 1 - (d - P u * L u)) hx.1
      (fun u hu => ((hasDerivAt_id' u).const_mul d).sub (hL u (sub x hx hu))) (by simp [start]) fun u hu _ => by
        nlinarith [mul_nonneg (low u (sub x hx hu)) (pos u (sub x hx hu))]
    linarith
  have bottom := stays (D := fun u => L u - (d * u - d * p * (u ^ 2 / 2)))
    (D' := fun u => d - P u * L u - (d * 1 - d * p * (2 * u / 2))) hX.le
    (fun u hu => (hL u hu).sub (((hasDerivAt_id' u).const_mul d).sub
      ((((hasDerivAt_pow 2 u).div_const 2).const_mul (d * p)).congr_deriv (by norm_num)))) (by simp [start]) fun u hu _ => by
        have a := mul_le_mul (high u hu) (top u hu) (pos u hu) ((low u hu).trans (high u hu))
        nlinarith
  constructor
  · rw [le_div_iff₀ hX]; nlinarith
  · rw [div_le_iff₀ hX]; exact top X (right_mem_Icc.2 hX.le)

/-- **Theorem D (steadily moving field).** The field moves with the tip at the speed `v`. At the distance `r` ahead of the tip
the stress is `s r ^ (-p)`. A material point at the distance `a - v t` from the tip has the creep strain `R r / (p v)` per unit
of `ln σ`. -/
theorem perStress {a v p s R : ℝ} {t : ℝ} (hv : 0 < v) (hp : 0 < p) (hs : 0 < s) (ahead : 0 < a - v * t) :
    HasDerivAt (fun u => log (s * (a - v * u) ^ (-p))) (p * v / (a - v * t)) t ∧
      R / (p * v / (a - v * t)) = R * (a - v * t) / (p * v) := by
  constructor
  · have near : (fun u => log (s * (a - v * u) ^ (-p))) =ᶠ[nhds t] fun u => log s + -p * log (a - v * u) := by
      have : ∀ᶠ u in nhds t, 0 < a - v * u := 
        (by fun_prop : ContinuousAt (fun u => a - v * u) t).eventually (lt_mem_nhds ahead)
      filter_upwards [this] with u hu
      rw [log_mul hs.ne' (rpow_pos_of_pos hu _).ne', log_rpow hu]
    have line : HasDerivAt (fun u => a - v * u) (-v) t := by simpa using ((hasDerivAt_id t).const_mul v).const_sub a
    exact (((line.log ahead.ne').const_mul (-p)).const_add (log s)).congr_of_eventuallyEq near |>.congr_deriv (by ring)
  · field_simp

/-! ## Example with numbers

`ln σ` and the creep strain increase at the rate 1. The exponent at constant state is 10, that of the adapted rate 5. At
constant stress the excess `L` decreases by `5 L` per unit of strain. The creep rate `exp (5 u + 1)` satisfies these
conditions with the constant excess 1. -/

private lemma grows (k b : ℝ) (u : ℝ) : HasDerivAt (fun u : ℝ => k * u + b) k u := by
  simpa using ((hasDerivAt_id u).const_mul k).add_const b

/-- Theorem A. -/
theorem Example.bounds_applied : (5 : ℝ) * 2 ≤ 5 * 2 + 1 ∧ (5 : ℝ) * 2 + 1 ≤ 5 * 0 + 1 + 10 * (2 - 0) :=
  bounds (x := fun u => u) (x' := fun _ => 1) (y := fun u => 5 * u + 1) (n := fun _ => 10) (c := fun _ => -5)
    (S := fun x => 5 * x) (S' := fun _ => 5) (t := 2) (by norm_num) (fun u _ => hasDerivAt_id' u)
    (fun u _ => (grows 5 1 u).congr_deriv (by norm_num)) (fun u _ => by simpa using grows 5 0 u) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => le_rfl) (fun _ _ _ => by norm_num) (fun u _ h => by norm_num at h)
    (by norm_num)

/-- Theorem B with the strain 0.1. -/
theorem Example.smallStrain_applied : exp (5 * 0 + 1) * exp (0.1 - 0) ^ (10 : ℝ) * exp (-(5 * (0.1 - 0))) ≤ exp (5 * 0.1 + 1) :=
  smallStrain (x := fun u => u) (x' := fun _ => 1) (y := fun u => 5 * u + 1) (n := fun _ => 10) (c := fun _ => -5)
    (e := fun u => u) (e' := fun _ => 1) (t := 0.1) (by norm_num) (fun u _ => hasDerivAt_id' u)
    (fun u _ => (grows 5 1 u).congr_deriv (by norm_num)) (fun u _ => hasDerivAt_id' u) (fun _ _ => by norm_num)
    (fun _ _ => le_rfl) fun _ _ => by norm_num

/-- Theorem C. The excess stays at most 1. -/
theorem Example.largeStrain_applied : (5 : ℝ) * 2 + 1 - 5 * 2 ≤ 1 :=
  largeStrain (x := fun u => u) (x' := fun _ => 1) (y := fun u => 5 * u + 1) (n := fun _ => 10) (c := fun _ => -5)
    (S := fun x => 5 * x) (S' := fun _ => 5) (e' := fun _ => 1) (d := 5) (κ := 1) (h := 5) (t := 2) (by norm_num)
    (by norm_num) (by norm_num) (fun u _ => hasDerivAt_id' u) (fun u _ => (grows 5 1 u).congr_deriv (by norm_num))
    (fun u _ => by simpa using grows 5 0 u) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun u _ _ => by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Theorem C, excess at the start. With the constant excess 1 and `b = 1`, `a = 0`, the limit is reached. -/
theorem Example.decay_applied : (5 : ℝ) * 2 + 1 - 5 * 2 ≤ 1 + 0 * exp (-(5 * (2 - 0))) :=
  decay (x := fun u => u) (x' := fun _ => 1) (y := fun u => 5 * u + 1) (n := fun _ => 10) (c := fun _ => -5)
    (S := fun x => 5 * x) (S' := fun _ => 5) (e := fun u => u) (e' := fun _ => 1) (d := 5) (κ := 1) (h := 5) (t := 2)
    (by norm_num) (by norm_num) (by norm_num) (fun u _ => hasDerivAt_id' u)
    (fun u _ => (grows 5 1 u).congr_deriv (by norm_num)) (fun u _ => by simpa using grows 5 0 u)
    (fun u _ => hasDerivAt_id' u) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun u _ _ => by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)

/-- The same at constant stress, where the excess `exp (-u)` decreases with `h = 1` from 1, with `b = 0` and `a = 1`. -/
theorem Example.decay_applied_2 : exp (-2 : ℝ) - 0 ≤ 0 + 1 * exp (-(1 * (2 - 0))) :=
  decay (x := fun _ => 0) (x' := fun _ => 0) (y := fun u => exp (-u)) (n := fun _ => 10) (c := fun u => -exp (-u))
    (S := fun _ => 0) (S' := fun _ => 0) (e := fun u => u) (e' := fun _ => 1) (d := 10) (κ := 0) (h := 1) (t := 2)
    (by norm_num) one_pos (by norm_num) (fun u _ => hasDerivAt_const u 0)
    (fun u _ => by simpa using (hasDerivAt_neg' u).exp) (fun _ _ => hasDerivAt_const _ 0) (fun u _ => hasDerivAt_id' u)
    (fun _ _ => le_rfl) (fun _ _ => by norm_num) (fun _ _ => zero_le_one) (fun _ _ => by norm_num)
    (fun u _ _ => by norm_num) (by norm_num) le_rfl zero_le_one (by norm_num)

/-- From 20 above `b`, a strain of 3 with `h = 1` leaves 1, because `ln 20` is below 3. -/
theorem Example.removed_applied : (20 : ℝ) * exp (-(1 * 3)) ≤ 1 := by
  refine removed one_pos (by norm_num) one_pos ?_
  rw [div_one, div_one, log_le_iff_le_exp (by norm_num)]
  have e : (2.7182818283 : ℝ) ^ 3 ≤ exp 1 ^ 3 := by gcongr; exact exp_one_gt_d9.le
  have : exp (3 : ℝ) = exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
  rw [this]
  exact le_trans (by norm_num) e

/-- A group that varies: `P = 0.05/(1 - x/40)` with `d = 1` has the excess `x - x²/40`. At `x = 1` it lies between 0.95 and 1. -/
theorem Example.variableGroup_applied : (1 : ℝ) - 1 * 0.1 * 1 / 2 ≤ (1 - 1 ^ 2 / 40) / 1 ∧ ((1 : ℝ) - 1 ^ 2 / 40) / 1 ≤ 1 :=
  variableGroup (L := fun x => x - x ^ 2 / 40) (P := fun x => 0.05 / (1 - x / 40)) one_pos zero_le_one
    (fun x hx => by
      have h : 40 - x ≠ 0 := by linarith [hx.2]
      have : 1 - x / 40 = (40 - x) / 40 := by ring
      refine ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 40)).congr_deriv ?_
      rw [this]; field_simp; norm_num; ring)
    (by norm_num) (fun x hx => div_nonneg (by norm_num) (by linarith [hx.2]))
    (fun x hx => by rw [div_le_iff₀ (by linarith [hx.2])]; linarith [hx.2])

end CrackTipExponent
