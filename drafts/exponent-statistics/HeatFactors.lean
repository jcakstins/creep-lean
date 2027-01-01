module

public import Mathlib

/-!
# Factor on time and factor on strength

`x` is the logarithm of the stress and `f x` the logarithm of the creep rate of one heat at one
temperature (or minus the logarithm of the life). The creep exponent is the derivative of `f`.
A factor on time adds a constant to `f`. A factor on strength adds a constant to `x`.
-/

@[expose] public section

open Set

namespace HeatFactors

/-- **Theorem 1, factor on time.** On an interval of stress, two heats have the same exponent at
equal stress if and only if their creep rates differ by one factor. -/
theorem timeFactor {f g : ℝ → ℝ} {a b : ℝ} (hf : DifferentiableOn ℝ f (Ioo a b))
    (hg : DifferentiableOn ℝ g (Ioo a b)) :
    (∀ x ∈ Ioo a b, deriv g x = deriv f x) ↔ ∃ k, ∀ x ∈ Ioo a b, g x = f x + k := by
  constructor
  · intro h
    rcases (Ioo a b).eq_empty_or_nonempty with he | ⟨c, hc⟩
    · exact ⟨0, fun x hx => by simp [he] at hx⟩
    · refine ⟨g c - f c, fun x hx => ?_⟩
      have hc' : DifferentiableOn ℝ (fun x => f x + (g c - f c)) (Ioo a b) := hf.add_const _
      refine isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo hg hc' (fun y hy => ?_) hc (by ring) hx
      rw [deriv_add_const, h y hy]
  · rintro ⟨k, h⟩ x hx
    have : g =ᶠ[nhds x] fun y => f y + k :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) h
    rw [this.deriv_eq, deriv_add_const]

/-- The derivative of the stress with respect to the rate is the reciprocal of the exponent. -/
lemma stressOfRate {f X : ℝ → ℝ} {a b y n : ℝ} (hy : y ∈ Ioo a b) (hX : ContinuousOn X (Ioo a b))
    (inv : ∀ y ∈ Ioo a b, f (X y) = y) (hf : HasDerivAt f n (X y)) (hn : n ≠ 0) :
    HasDerivAt X n⁻¹ y :=
  hf.of_local_left_inverse (hX.continuousAt (isOpen_Ioo.mem_nhds hy)) hn
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) inv)

/-- **Theorem 2, factor on strength.** `X y` and `Y y` are the logarithms of the stress at which two
heats creep with the rate `y`. They are continuous on an interval of rates that both heats reach. The
exponents are not zero. Then the heats have the same exponent at equal rate if and only if the
stresses for equal rate differ by one factor. -/
theorem strengthFactor {f g X Y n p : ℝ → ℝ} {a b : ℝ}
    (hX : ContinuousOn X (Ioo a b)) (hY : ContinuousOn Y (Ioo a b))
    (fX : ∀ y ∈ Ioo a b, f (X y) = y) (gY : ∀ y ∈ Ioo a b, g (Y y) = y)
    (hf : ∀ y ∈ Ioo a b, HasDerivAt f (n y) (X y)) (hg : ∀ y ∈ Ioo a b, HasDerivAt g (p y) (Y y))
    (hn : ∀ y ∈ Ioo a b, n y ≠ 0) (hp : ∀ y ∈ Ioo a b, p y ≠ 0) :
    (∀ y ∈ Ioo a b, p y = n y) ↔ ∃ m, ∀ y ∈ Ioo a b, Y y = X y + m := by
  have dX : ∀ y ∈ Ioo a b, HasDerivAt X (n y)⁻¹ y := fun y hy =>
    stressOfRate hy hX fX (hf y hy) (hn y hy)
  have dY : ∀ y ∈ Ioo a b, HasDerivAt Y (p y)⁻¹ y := fun y hy =>
    stressOfRate hy hY gY (hg y hy) (hp y hy)
  rw [← timeFactor (fun y hy => (dX y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (dY y hy).differentiableAt.differentiableWithinAt)]
  refine forall₂_congr fun y hy => ?_
  rw [(dX y hy).deriv, (dY y hy).deriv, inv_inj]

/-- Theorem 3 for a factor on strength above 1. -/
lemma bothOnlyIfConstantAbove {n : ℝ → ℝ} {a b m : ℝ} (hm : 0 < m) (hab : a + m ≤ b)
    (mono : MonotoneOn n (Icc a b)) (same : ∀ x ∈ Icc (a + m) b, n (x - m) = n x) :
    ∀ x ∈ Icc a b, n x = n a := by
  have key : ∀ i : ℕ, ∀ x ∈ Icc a b, x ≤ a + (i + 1) * m → n x = n a := by
    intro i
    induction i with
    | zero =>
      intro x hx hi
      have h1 : n a ≤ n x := mono ⟨le_rfl, by linarith⟩ hx hx.1
      have h2 : n x ≤ n (a + m) := mono hx ⟨by linarith, hab⟩ (by simpa using hi)
      have h3 := same (a + m) ⟨le_rfl, hab⟩
      rw [add_sub_cancel_right] at h3
      linarith
    | succ i ih =>
      intro x hx hi
      push_cast at hi
      rcases le_total x (a + m) with h | h
      · exact ih x hx (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      · rw [← same x ⟨h, hx.2⟩]
        exact ih (x - m) ⟨by linarith, by linarith [hx.2]⟩ (by linarith)
  intro x hx
  obtain ⟨i, hi⟩ := exists_nat_ge ((x - a) / m)
  refine key i x hx ?_
  rw [div_le_iff₀ hm] at hi
  linarith

/-- **Theorem 3, both descriptions at once.** The exponent `n` does not decrease with stress on
`[a, b]`. A factor on strength has the logarithm `m`, which is not zero and not larger in magnitude than
the interval. If it leaves the exponent unchanged at equal stress, as a factor on time does, then the
exponent is the same at all stresses of the interval. -/
theorem bothOnlyIfConstant {n : ℝ → ℝ} {a b m : ℝ} (hm : m ≠ 0) (hab : |m| ≤ b - a)
    (mono : MonotoneOn n (Icc a b)) (same : ∀ x ∈ Icc a b, x - m ∈ Icc a b → n (x - m) = n x) :
    ∀ x ∈ Icc a b, n x = n a := by
  rcases lt_or_gt_of_ne hm with h | h
  · rw [abs_of_neg h] at hab
    refine bothOnlyIfConstantAbove (neg_pos.2 h) (by linarith) mono fun x hx => ?_
    have h1 := same (x + m) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      (by rw [add_sub_cancel_right]; exact ⟨by linarith [hx.1], hx.2⟩)
    rw [add_sub_cancel_right] at h1
    rw [sub_neg_eq_add, h1]
  · rw [abs_of_pos h] at hab
    exact bothOnlyIfConstantAbove h (by linarith) mono fun x hx =>
      same x ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The condition of Theorem 3 is necessary: an exponent that is periodic in the logarithm of the
stress is unchanged by a factor on strength, although it depends on stress. -/
theorem periodicExponent : ∃ n : ℝ → ℝ, (∀ x, 0 < n x) ∧ (∀ x, n (x - 2 * Real.pi) = n x) ∧
    n 0 ≠ n Real.pi := by
  refine ⟨fun x => 2 + Real.cos x, fun x => by linarith [Real.neg_one_le_cos x], fun x => ?_, ?_⟩
  · simp [Real.cos_sub_two_pi]
  · norm_num

/-- **Theorem 4, stronger heat.** On the interval of ln stress from `a` to `b`, the curve `g` is the
curve `f` with a factor on strength, whose logarithm is `m ≥ 0`. If the exponent of `f` does not
decrease between `a - m` and `b`, the exponent of `g` at equal stress is not larger. -/
theorem strongerNotLarger {f g : ℝ → ℝ} {a b m x : ℝ} (hm : 0 ≤ m)
    (shift : ∀ y ∈ Ioo a b, g y = f (y - m)) (mono : MonotoneOn (deriv f) (Ioo (a - m) b))
    (hx : x ∈ Ioo a b) : deriv g x ≤ deriv f x := by
  have near : g =ᶠ[nhds x] fun y => f (y - m) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) shift
  rw [near.deriv_eq, deriv_comp_sub_const]
  exact mono ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hx.1], hx.2⟩ (by linarith)

/-- **Theorem 5, change of the strength ratio.** `X y` and `Y y` are the logarithms of the stress at
which two heats creep with the rate `y`, or rupture at the life `-y`. The derivative of the logarithm
of the ratio of these stresses with respect to `y` is the difference of the reciprocal exponents at
equal rate. -/
theorem strengthRatio {f g X Y : ℝ → ℝ} {a b y n p : ℝ} (hy : y ∈ Ioo a b)
    (hX : ContinuousOn X (Ioo a b)) (hY : ContinuousOn Y (Ioo a b))
    (fX : ∀ y ∈ Ioo a b, f (X y) = y) (gY : ∀ y ∈ Ioo a b, g (Y y) = y)
    (hf : HasDerivAt f n (X y)) (hg : HasDerivAt g p (Y y)) (hn : n ≠ 0) (hp : p ≠ 0) :
    HasDerivAt (fun y => Y y - X y) (p⁻¹ - n⁻¹) y :=
  (stressOfRate hy hY gY hg hp).sub (stressOfRate hy hX fX hf hn)

/-! ## Examples with numbers: creep rate proportional to the exponential of stress over strength -/

/-- Two heats with the rate `exp (σ / s)`, `s = 1` and `s = e`, between the logarithms of the rate
1 and 2. Their exponent is the logarithm of the rate, and the stresses differ by the factor `e`. -/
theorem Example.strengthFactor_applied : ∃ m, ∀ y ∈ Ioo (1 : ℝ) 2, Real.log y + 1 = Real.log y + m := by
  have pos : ∀ y ∈ Ioo (1 : ℝ) 2, 0 < y := fun y hy => by linarith [hy.1]
  have hX : ContinuousOn Real.log (Ioo 1 2) :=
    Real.continuousOn_log.mono fun y hy => (pos y hy).ne'
  have one : ∀ y ∈ Ioo (1 : ℝ) 2, HasDerivAt Real.exp y (Real.log y) := fun y hy => by
    have h := Real.hasDerivAt_exp (Real.log y)
    rwa [Real.exp_log (pos y hy)] at h
  have two : ∀ y ∈ Ioo (1 : ℝ) 2,
      HasDerivAt (fun x => Real.exp (x - 1)) y (Real.log y + 1) := fun y hy => by
    have h : HasDerivAt Real.exp y (Real.log y + 1 - 1) := by
      rw [add_sub_cancel_right]; exact one y hy
    exact h.comp_sub_const (Real.log y + 1) 1
  have inv : ∀ y ∈ Ioo (1 : ℝ) 2, Real.exp (Real.log y + 1 - 1) = y := fun y hy => by
    rw [add_sub_cancel_right, Real.exp_log (pos y hy)]
  exact (strengthFactor (Y := fun y => Real.log y + 1) (p := fun y => y) hX
    (hX.add continuousOn_const) (fun y hy => Real.exp_log (pos y hy)) inv one two
    (fun y hy => (pos y hy).ne') (fun y hy => (pos y hy).ne')).1 fun _ _ => rfl

/-- The same two heats at the stress whose logarithm is 2: the exponent of the stronger heat is
smaller. -/
theorem Example.strongerNotLarger_applied : deriv (fun x => Real.exp (x - 1)) 2 ≤ deriv Real.exp 2 :=
  strongerNotLarger (a := 1) (b := 3) zero_le_one (fun _ _ => rfl)
    (by simpa using Real.exp_monotone.monotoneOn _) ⟨by norm_num, by norm_num⟩

/-- The same heat with a factor on time of `e`: equal exponents at equal stress. -/
theorem Example.timeFactor_applied : ∀ x ∈ Ioo (1 : ℝ) 2, deriv (fun x => Real.exp x + 1) x = deriv Real.exp x :=
  (timeFactor Real.differentiable_exp.differentiableOn
    (Real.differentiable_exp.add_const 1).differentiableOn).2 ⟨1, fun _ _ => rfl⟩

/-- Two power laws with exponents 4 and 8: the logarithm of the stress ratio changes by 1/8 for a
change of 1 in the logarithm of the rate. -/
theorem Example.strengthRatio_applied : HasDerivAt (fun y : ℝ => y / 8 - y / 4) ((8 : ℝ)⁻¹ - 4⁻¹) 1 :=
  strengthRatio (f := fun x => 4 * x) (g := fun x => 8 * x) (a := 0) (b := 2) ⟨one_pos, one_lt_two⟩
    (by fun_prop) (by fun_prop) (fun y _ => by ring) (fun y _ => by ring)
    (by simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_mul 4)
    (by simpa using (hasDerivAt_id (1 / 8 : ℝ)).const_mul 8) (by norm_num) (by norm_num)

/-- A power law with exponent 5 between the logarithms of the stress 0 and 3, and a weaker heat with
`m = -1`, meet all conditions of Theorem 3. -/
theorem Example.bothOnlyIfConstant_applied : ∀ x ∈ Icc (0 : ℝ) 3, (fun _ : ℝ => (5 : ℝ)) x = 5 :=
  bothOnlyIfConstant (n := fun _ => (5 : ℝ)) (m := -1) (by norm_num) (by norm_num) monotoneOn_const
    fun _ _ _ => rfl

end HeatFactors
