module

public import Mathlib

/-!
# Bounds of the creep rate along the path

Every bound follows from one fact (`stays`): a quantity that starts at zero or above and does not
decrease where it is negative stays at zero or above. The quantity is the distance of the logarithm
of the creep rate from the bound.
-/

@[expose] public section

open Set Real

namespace CrackTipExponent

/-- A function that starts at zero or above and does not decrease where it is negative stays at zero
or above. -/
theorem stays {D D' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hD : ∀ u ∈ Icc 0 t, HasDerivAt D (D' u) u)
    (start : 0 ≤ D 0) (up : ∀ u ∈ Icc 0 t, D u < 0 → 0 ≤ D' u) : 0 ≤ D t := by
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

/-- **Theorem A (bounds).** The stress does not decrease along the path. The exponent at constant
state is at least that of the adapted rate and at most `N`. Creep at constant stress does not
increase the rate above the adapted rate and does not decrease it below. If the rate is at least the
adapted rate at the start, it stays there, and it increases at most with the exponent `N`. -/
theorem bounds (ht : 0 ≤ t) (hx : ∀ u ∈ Icc 0 t, HasDerivAt x (x' u) u)
    (hy : ∀ u ∈ Icc 0 t, HasDerivAt y (n u * x' u + c u) u)
    (hS : ∀ u ∈ Icc 0 t, HasDerivAt S (S' (x u)) (x u)) (load : ∀ u ∈ Icc 0 t, 0 ≤ x' u)
    (least : ∀ u ∈ Icc 0 t, S' (x u) ≤ n u) (most : ∀ u ∈ Icc 0 t, n u ≤ N)
    (above : ∀ u ∈ Icc 0 t, S (x u) ≤ y u → c u ≤ 0)
    (below : ∀ u ∈ Icc 0 t, y u < S (x u) → 0 ≤ c u) (start : S (x 0) ≤ y 0) :
    S (x t) ≤ y t ∧ y t ≤ y 0 + N * (x t - x 0) := by
  have low : ∀ s ∈ Icc 0 t, S (x s) ≤ y s := fun s hs => by
    have sub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc le_rfl hs.2
    have deriv : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => y u - S (x u))
        (n u * x' u + c u - S' (x u) * x' u) u := fun u hu =>
      (hy u (sub hu)).sub ((hS u (sub hu)).comp u (hx u (sub hu)))
    have := stays hs.1 deriv (by simpa using start) fun u hu neg => by
      have a := below u (sub hu) (by linarith)
      have b := mul_le_mul_of_nonneg_right (least u (sub hu)) (load u (sub hu))
      linarith
    linarith
  refine ⟨low t (right_mem_Icc.2 ht), ?_⟩
  have deriv : ∀ u ∈ Icc 0 t, HasDerivAt (fun u => y 0 + N * (x u - x 0) - y u)
      (N * x' u - (n u * x' u + c u)) u := fun u hu =>
    ((((hx u hu).sub_const _).const_mul N).const_add _).sub (hy u hu)
  have := stays ht deriv (by simp) fun u hu _ => by
    have a := above u hu (low u hu)
    have b := mul_le_mul_of_nonneg_right (most u hu) (load u hu)
    linarith
  linarith

/-- **Theorem B (small strain).** The stress does not decrease, the exponent at constant state is at
least `m`, and creep at constant stress decreases `ln R` by at most `H` per unit of creep strain.
The rate is then at least that at constant state with the exponent `m`, times `exp (-H e)`. -/
theorem smallStrain {m H : ℝ} (ht : 0 ≤ t) (hx : ∀ u ∈ Icc 0 t, HasDerivAt x (x' u) u)
    (hy : ∀ u ∈ Icc 0 t, HasDerivAt y (n u * x' u + c u) u)
    (he : ∀ u ∈ Icc 0 t, HasDerivAt e (e' u) u) (load : ∀ u ∈ Icc 0 t, 0 ≤ x' u)
    (least : ∀ u ∈ Icc 0 t, m ≤ n u) (hard : ∀ u ∈ Icc 0 t, -(H * e' u) ≤ c u) :
    exp (y 0) * exp (x t - x 0) ^ m * exp (-(H * (e t - e 0))) ≤ exp (y t) := by
  have deriv : ∀ u ∈ Icc 0 t, HasDerivAt
      (fun u => y u - y 0 - m * (x u - x 0) + H * (e u - e 0))
      (n u * x' u + c u - m * x' u + H * e' u) u := fun u hu =>
    (((hy u hu).sub_const _).sub (((hx u hu).sub_const _).const_mul m)).add
      (((he u hu).sub_const _).const_mul H)
  have := stays ht deriv (by simp) fun u hu _ => by
    have a := hard u hu
    have b := mul_le_mul_of_nonneg_right (least u hu) (load u hu)
    linarith
  rw [← exp_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith

/-- **The step that both parts of Theorem C share.** The excess `L = y - S` stays below a bound `B`
that is nowhere negative, if `B` lies above the excess at the start and falls no faster than the
excess does where it equals `B`. -/
theorem excess_le {d κ h : ℝ} {B B' : ℝ → ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hx : ∀ u ∈ Icc 0 t, HasDerivAt x (x' u) u)
    (hy : ∀ u ∈ Icc 0 t, HasDerivAt y (n u * x' u + c u) u)
    (hS : ∀ u ∈ Icc 0 t, HasDerivAt S (S' (x u)) (x u)) (load : ∀ u ∈ Icc 0 t, 0 ≤ x' u)
    (slow : ∀ u ∈ Icc 0 t, x' u ≤ κ * e' u) (creep : ∀ u ∈ Icc 0 t, 0 ≤ e' u)
    (most : ∀ u ∈ Icc 0 t, n u - S' (x u) ≤ d)
    (adapt : ∀ u ∈ Icc 0 t, S (x u) ≤ y u → c u ≤ -(h * (y u - S (x u)) * e' u))
    (hB : ∀ u ∈ Icc 0 t, HasDerivAt B (B' u) u) (pos : ∀ u ∈ Icc 0 t, 0 ≤ B u)
    (falls : ∀ u ∈ Icc 0 t, (d * κ - h * B u) * e' u ≤ B' u) (start : y 0 - S (x 0) ≤ B 0) :
    y t - S (x t) ≤ B t := by
  have deriv : ∀ u ∈ Icc 0 t, HasDerivAt (fun u => B u - (y u - S (x u)))
      (B' u - (n u * x' u + c u - S' (x u) * x' u)) u := fun u hu =>
    (hB u hu).sub ((hy u hu).sub ((hS u hu).comp u (hx u hu)))
  have := stays ht deriv (by simpa using start) fun u hu neg => by
    have p := adapt u hu (by linarith [pos u hu])
    have q := mul_le_mul_of_nonneg_right (most u hu) (load u hu)
    have r := mul_le_mul_of_nonneg_left (slow u hu) hd
    have k : h * B u ≤ h * (y u - S (x u)) := mul_le_mul_of_nonneg_left (by linarith) hh
    have w := mul_le_mul_of_nonneg_right k (creep u hu)
    linarith [falls u hu]
  linarith

/-- **Theorem C (large strain).** The stress does not decrease, `ln σ` increases by at most `κ` per
unit of creep strain, the exponent at constant state exceeds that of the adapted rate by at most
`d`, and at constant stress the excess `L = y - S` decreases by at least `h L` per unit of creep
strain. An excess that is at most `b ≥ d κ / h` at the start stays at most `b`. -/
theorem largeStrain {d κ h b : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hd : 0 ≤ d)
    (hx : ∀ u ∈ Icc 0 t, HasDerivAt x (x' u) u)
    (hy : ∀ u ∈ Icc 0 t, HasDerivAt y (n u * x' u + c u) u)
    (hS : ∀ u ∈ Icc 0 t, HasDerivAt S (S' (x u)) (x u)) (load : ∀ u ∈ Icc 0 t, 0 ≤ x' u)
    (slow : ∀ u ∈ Icc 0 t, x' u ≤ κ * e' u) (creep : ∀ u ∈ Icc 0 t, 0 ≤ e' u)
    (most : ∀ u ∈ Icc 0 t, n u - S' (x u) ≤ d)
    (adapt : ∀ u ∈ Icc 0 t, S (x u) ≤ y u → c u ≤ -(h * (y u - S (x u)) * e' u))
    (hb : d * κ / h ≤ b) (pos : 0 ≤ b) (start : y 0 - S (x 0) ≤ b) : y t - S (x t) ≤ b := by
  rw [div_le_iff₀' hh] at hb
  exact excess_le ht hh.le hd hx hy hS load slow creep most adapt (fun u _ => hasDerivAt_const u b)
    (fun _ _ => pos) (fun u hu => mul_nonpos_of_nonpos_of_nonneg (by linarith) (creep u hu)) start

/-- **Theorem C, excess at the start.** Under the conditions of Theorem C on the path, let
`b ≥ d κ / h` and `b ≥ 0`, and let the excess at the start be at most `b + a` with `a ≥ 0`. The part
`a` decreases at least by the factor `exp (-h (e - e₀))` with the creep strain `e - e₀` of the
path. -/
theorem decay {d κ h b a : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (hd : 0 ≤ d)
    (hx : ∀ u ∈ Icc 0 t, HasDerivAt x (x' u) u)
    (hy : ∀ u ∈ Icc 0 t, HasDerivAt y (n u * x' u + c u) u)
    (hS : ∀ u ∈ Icc 0 t, HasDerivAt S (S' (x u)) (x u)) (he : ∀ u ∈ Icc 0 t, HasDerivAt e (e' u) u)
    (load : ∀ u ∈ Icc 0 t, 0 ≤ x' u) (slow : ∀ u ∈ Icc 0 t, x' u ≤ κ * e' u)
    (creep : ∀ u ∈ Icc 0 t, 0 ≤ e' u) (most : ∀ u ∈ Icc 0 t, n u - S' (x u) ≤ d)
    (adapt : ∀ u ∈ Icc 0 t, S (x u) ≤ y u → c u ≤ -(h * (y u - S (x u)) * e' u))
    (hb : d * κ / h ≤ b) (pos : 0 ≤ b) (ha : 0 ≤ a) (start : y 0 - S (x 0) ≤ b + a) :
    y t - S (x t) ≤ b + a * exp (-(h * (e t - e 0))) := by
  rw [div_le_iff₀' hh] at hb
  refine excess_le ht hh.le hd hx hy hS load slow creep most adapt
    (B := fun u => b + a * exp (-(h * (e u - e 0)))) (fun u hu =>
      ((((he u hu).sub_const _).const_mul h).fun_neg.exp.const_mul a).const_add b)
    (fun _ _ => by positivity) (fun u hu => ?_) (by simpa using start)
  linarith [mul_nonneg (sub_nonneg.2 hb) (creep u hu)]

/-- **Strain that removes the excess at the start.** In the limit of `decay`, the part `a` is at
most `δ` once the creep strain `ε` is at least `ln (a/δ) / h`. -/
theorem removed {h a δ ε : ℝ} (hh : 0 < h) (ha : 0 < a) (hδ : 0 < δ) (hε : log (a / δ) / h ≤ ε) :
    a * exp (-(h * ε)) ≤ δ := by
  have e : log (a / δ) ≤ h * ε := by rwa [div_le_iff₀' hh] at hε
  have := (log_le_iff_le_exp (div_pos ha hδ)).1 e
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  rwa [div_le_iff₀' hδ] at this

end CrackTipExponent
