module

public import Mathlib

/-!
# Creep with one state variable

At constant stress and temperature one state variable changes in one direction only (Theorem 4). The
creep rate without a loss of strength increases at most as the stress allows (Theorem 5).
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthEvolution

/-- A state of one variable cannot increase first and decrease later to its first value or below. -/
theorem notBack {X h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hX : ∀ t ∈ Icc a b, HasDerivAt X (h (X t)) t)
    (ha : 0 < h (X a)) (hb : h (X b) < 0) : X a < X b := by
  by_contra! le
  have low : ∀ ⦃t⦄, t ∈ Icc a b → -X t ≤ -X a :=
    image_le_of_deriv_right_lt_deriv_boundary (f' := fun t => -h (X t)) (B' := fun _ => 0)
      (fun t ht => (hX t ht).neg.continuousAt.continuousWithinAt)
      (fun t ht => (hX t (Ico_subset_Icc_self ht)).neg.hasDerivWithinAt) le_rfl
      (fun _ => hasDerivAt_const _ _) (fun t _ e => by rw [neg_inj.1 e]; linarith)
  have e : X b = X a := le_antisymm le (by linarith [low (right_mem_Icc.2 hab.le)])
  rw [e] at hb
  linarith

/-- A state of one variable with any law `X' = h(X)` cannot increase first and decrease later.
Nothing is assumed about `h`, not even continuity. -/
theorem notUpDown {X h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (h (X t)) t) (ha : 0 < h (X a)) (hb : h (X b) < 0) :
    False := by
  have one := notBack hab hX ha hb
  -- the same test in reversed time
  have two := notBack (X := fun u => X (a + b - u)) (h := fun y => -h y) hab (fun t ht => by
    have m : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := (hX _ m).comp t ((hasDerivAt_id t).const_sub (a + b))
    exact this.congr_deriv (by ring)) (by simpa using hb) (by simpa using ha)
  simp only [add_sub_cancel_left, add_sub_cancel_right] at two
  linarith

/-- **Theorem 4 (one state variable).** At constant stress and temperature, a state of one variable
with any law `X' = h(X)` changes in one direction only. -/
theorem oneDirection {X h : ℝ → ℝ} {a b : ℝ} (hX : ∀ t ∈ Icc a b, HasDerivAt X (h (X t)) t) :
    MonotoneOn X (Icc a b) ∨ AntitoneOn X (Icc a b) := by
  have hc : ContinuousOn X (Icc a b) := fun t ht => (hX t ht).continuousAt.continuousWithinAt
  have sub : ∀ {u v}, u ∈ Icc a b → v ∈ Icc a b → ∀ t ∈ Icc u v, t ∈ Icc a b :=
    fun hu hv t ht => ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
  by_cases up : ∃ u ∈ Icc a b, 0 < h (X u)
  · obtain ⟨u, hu, pos⟩ := up
    left
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
      (fun t ht => (hX t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht =>
      ?_
    have m := interior_subset ht
    rw [(hX t m).deriv]
    by_contra! neg
    rcases lt_trichotomy u t with l | l | l
    · exact notUpDown l (fun w hw => hX w (sub hu m w hw)) pos neg
    · subst l; linarith
    · refine notUpDown (X := fun w => -X w) (h := fun y => -h (-y)) l
        (fun w hw => by rw [neg_neg]; exact (hX w (sub m hu w hw)).neg) ?_ ?_
      · simpa using neg
      · simpa using pos
  · push Not at up
    right
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hc
      (fun t ht => (hX t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht =>
      ?_
    rw [(hX t (interior_subset ht)).deriv]
    exact up t (interior_subset ht)

/-- Theorem 4, creep rate. If the creep rate is a monotonic function `r` of one state variable, it
cannot decrease first and increase later. -/
theorem noMinimum {X h r : ℝ → ℝ} {a m b : ℝ} (hX : ∀ t ∈ Icc a b, HasDerivAt X (h (X t)) t)
    (hr : Monotone r ∨ Antitone r) (am : a ≤ m) (mb : m ≤ b) :
    r (X a) ≤ r (X m) ∨ r (X b) ≤ r (X m) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, am.trans mb⟩
  have hm : m ∈ Icc a b := ⟨am, mb⟩
  have hb : b ∈ Icc a b := ⟨am.trans mb, le_rfl⟩
  rcases oneDirection hX with up | down <;> rcases hr with inc | dec
  · exact .inl (inc (up ha hm am))
  · exact .inr (dec (up hm hb mb))
  · exact .inr (inc (down hm hb mb))
  · exact .inl (dec (down ha hm am))

/-- **Theorem 5 (increase of the creep rate without loss of strength).** `f x y` is the logarithm of
the creep rate at the logarithms `x` of the true stress and `y` of the strength. If its slope in `x`
is at most `N` and the strength has not decreased, `ln R` has increased by at most `N` times the
increase of `ln σ`. -/
theorem noLoss {f : ℝ → ℝ → ℝ} {x₁ x₂ y₁ y₂ N : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hf : ∀ x, Antitone (f x)) (hd : ∀ x ∈ Icc x₁ x₂, DifferentiableAt ℝ (fun x => f x y₁) x)
    (hN : ∀ x ∈ Icc x₁ x₂, deriv (fun x => f x y₁) x ≤ N) : f x₂ y₂ - f x₁ y₁ ≤ N * (x₂ - x₁) := by
  have a := (convex_Icc x₁ x₂).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt)
    (fun x hx => hN x (interior_subset hx))
    x₁ (left_mem_Icc.2 hx) x₂ (right_mem_Icc.2 hx) hx
  have b := hf x₂ hy
  linarith

end StrengthEvolution
