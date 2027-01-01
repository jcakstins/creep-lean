import Mathlib

/-!
# Change of the strength during creep

The creep rate depends on the stress, the temperature and a state of the microstructure. The state changes at a rate
that depends on the same three. `x` is the logarithm of the stress, `f` that of the creep rate.
-/

open Real Set Filter
open scoped Topology

noncomputable section

namespace StrengthEvolution

/-! ## Any number of state variables -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Theorem 1 (equation of state).** `f` is the logarithm of the creep rate as a function of `ln σ`, `T` and the state,
and `g` the rate of change of the state. A test with changing stress and temperature passes at the time `t` through the state
that a creep test `Y` has at the time `s`. `n` and `q` are the derivatives of `f` in `ln σ` and `T` at constant state, and
`c` is the rate of change of `f` in the creep test. -/
theorem chain {f : ℝ × ℝ × V → ℝ} {g : ℝ × ℝ × V → V} {x τ : ℝ → ℝ} {X Y : ℝ → V} {t s x' τ' n q c : ℝ}
    (hf : DifferentiableAt ℝ f (x t, τ t, X t)) (hx : HasDerivAt x x' t) (hτ : HasDerivAt τ τ' t)
    (hX : HasDerivAt X (g (x t, τ t, X t)) t) (same : Y s = X t) (hY : HasDerivAt Y (g (x t, τ t, Y s)) s)
    (hc : HasDerivAt (fun u => f (x t, τ t, Y u)) c s) (hn : HasDerivAt (fun y => f (y, τ t, X t)) n (x t))
    (hq : HasDerivAt (fun T => f (x t, T, X t)) q (τ t)) :
    HasDerivAt (fun u => f (x u, τ u, X u)) (n * x' + q * τ' + c) t := by
  rw [same] at hY
  set v := g (x t, τ t, X t)
  have d := hf.hasFDerivAt
  set D := fderiv ℝ f (x t, τ t, X t)
  have d' : HasFDerivAt f D (x t, τ t, Y s) := by rw [same]; exact d
  have e₁ : n = D (1, 0, 0) := hn.unique (d.comp_hasDerivAt (x t) ((hasDerivAt_id (x t)).prodMk
    ((hasDerivAt_const (x t) (τ t)).prodMk (hasDerivAt_const (x t) (X t)))))
  have e₂ : q = D (0, 1, 0) := hq.unique (d.comp_hasDerivAt (τ t) ((hasDerivAt_const (τ t) (x t)).prodMk
    ((hasDerivAt_id (τ t)).prodMk (hasDerivAt_const (τ t) (X t)))))
  have e₃ : c = D (0, 0, v) := hc.unique (d'.comp_hasDerivAt s ((hasDerivAt_const s (x t)).prodMk
    ((hasDerivAt_const s (τ t)).prodMk hY)))
  have all := d.comp_hasDerivAt t (hx.prodMk (hτ.prodMk hX))
  refine all.congr_deriv ?_
  have split : ((x', τ', v) : ℝ × ℝ × V) = x' • (1, 0, 0) + τ' • (0, 1, 0) + (0, 0, v) := by simp
  rw [split, map_add, map_add, map_smul, map_smul, ← e₁, ← e₂, ← e₃, smul_eq_mul, smul_eq_mul]
  ring

/-- **Theorem 2 (relaxation).** At constant total strain and temperature the stress decreases at the rate `E R`. `e` is the
strain in the creep test, and `b` the slope of its curve of `ln R` against strain. The exponent along the relaxation curve is
`n - (σ/E) b`. -/
theorem relaxation {f : ℝ × ℝ × V → ℝ} {g : ℝ × ℝ × V → V} {x : ℝ → ℝ} {X Y : ℝ → V} {T E t s n q b : ℝ}
    (hE : E ≠ 0) (hf : DifferentiableAt ℝ f (x t, T, X t))
    (hx : HasDerivAt x (-E * exp (f (x t, T, X t)) / exp (x t)) t)
    (hX : HasDerivAt X (g (x t, T, X t)) t) (same : Y s = X t) (hY : HasDerivAt Y (g (x t, T, Y s)) s)
    (hc : HasDerivAt (fun u => f (x t, T, Y u)) (b * exp (f (x t, T, Y s))) s)
    (hn : HasDerivAt (fun y => f (y, T, X t)) n (x t)) (hq : HasDerivAt (fun T => f (x t, T, X t)) q T) :
    HasDerivAt (fun u => f (x u, T, X u))
      ((n - exp (x t) / E * b) * (-E * exp (f (x t, T, X t)) / exp (x t))) t := by
  have a := chain (τ := fun _ => T) hf hx (hasDerivAt_const t T) hX same hY hc hn hq
  refine a.congr_deriv ?_
  rw [same]
  field_simp
  ring

/-- **Theorem 3 (constant creep rate).** In a test at constant creep rate and temperature, the slope of `ln σ` against strain,
times `n`, is the negative slope of the creep curve of `ln R` against strain at the same stress and state. -/
theorem constantRate {f : ℝ × ℝ × V → ℝ} {g : ℝ × ℝ × V → V} {x : ℝ → ℝ} {X Y : ℝ → V} {T t s n q a b r : ℝ}
    (hf : DifferentiableAt ℝ f (x t, T, X t)) (hr : ∀ᶠ u in 𝓝 t, f (x u, T, X u) = r)
    (hx : HasDerivAt x (a * exp r) t) (hX : HasDerivAt X (g (x t, T, X t)) t) (same : Y s = X t)
    (hY : HasDerivAt Y (g (x t, T, Y s)) s)
    (hc : HasDerivAt (fun u => f (x t, T, Y u)) (b * exp (f (x t, T, Y s))) s)
    (hn : HasDerivAt (fun y => f (y, T, X t)) n (x t)) (hq : HasDerivAt (fun T => f (x t, T, X t)) q T) :
    n * a = -b := by
  have d := chain (τ := fun _ => T) hf hx (hasDerivAt_const t T) hX same hY hc hn hq
  have z := d.unique ((hasDerivAt_const t r).congr_of_eventuallyEq hr)
  rw [same, hr.self_of_nhds] at z
  have : (n * a + b) * exp r = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_right (exp_pos r).ne'
  linarith

/-! ## One state variable -/

/-- A state of one variable cannot increase first and decrease later to its first value or below. -/
theorem notBack {X h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hX : ∀ t ∈ Icc a b, HasDerivAt X (h (X t)) t)
    (ha : 0 < h (X a)) (hb : h (X b) < 0) : X a < X b := by
  by_contra! le
  have low : ∀ ⦃t⦄, t ∈ Icc a b → -X t ≤ -X a :=
    image_le_of_deriv_right_lt_deriv_boundary (f' := fun t => -h (X t)) (B' := fun _ => 0)
      (fun t ht => (hX t ht).neg.continuousAt.continuousWithinAt)
      (fun t ht => (hX t (Ico_subset_Icc_self ht)).neg.hasDerivWithinAt) le_rfl (fun _ => hasDerivAt_const _ _)
      (fun t _ e => by rw [neg_inj.1 e]; linarith)
  have e : X b = X a := le_antisymm le (by linarith [low (right_mem_Icc.2 hab.le)])
  rw [e] at hb
  linarith

/-- A state of one variable with any law `X' = h(X)` cannot increase first and decrease later. Nothing is assumed about
`h`, not even continuity. -/
theorem notUpDown {X h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hX : ∀ t ∈ Icc a b, HasDerivAt X (h (X t)) t)
    (ha : 0 < h (X a)) (hb : h (X b) < 0) : False := by
  have one := notBack hab hX ha hb
  -- the same test in reversed time
  have two := notBack (X := fun u => X (a + b - u)) (h := fun y => -h y) hab (fun t ht => by
    have m : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := (hX _ m).comp t ((hasDerivAt_id t).const_sub (a + b))
    exact this.congr_deriv (by ring)) (by simpa using hb) (by simpa using ha)
  simp only [add_sub_cancel_left, add_sub_cancel_right] at two
  linarith

/-- **Theorem 4 (one state variable).** At constant stress and temperature, a state of one variable with any law
`X' = h(X)` changes in one direction only. -/
theorem oneDirection {X h : ℝ → ℝ} {a b : ℝ} (hX : ∀ t ∈ Icc a b, HasDerivAt X (h (X t)) t) :
    MonotoneOn X (Icc a b) ∨ AntitoneOn X (Icc a b) := by
  have hc : ContinuousOn X (Icc a b) := fun t ht => (hX t ht).continuousAt.continuousWithinAt
  have sub : ∀ {u v}, u ∈ Icc a b → v ∈ Icc a b → ∀ t ∈ Icc u v, t ∈ Icc a b :=
    fun hu hv t ht => ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
  by_cases up : ∃ u ∈ Icc a b, 0 < h (X u)
  · obtain ⟨u, hu, pos⟩ := up
    left
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
      (fun t ht => (hX t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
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
      (fun t ht => (hX t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hX t (interior_subset ht)).deriv]
    exact up t (interior_subset ht)

/-- Theorem 4, creep rate. If the creep rate is a monotonic function `r` of one state variable, it cannot decrease first and
increase later. -/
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

/-- **Theorem 5 (increase of the creep rate without loss of strength).** `f x y` is the logarithm of the creep rate at the
logarithms `x` of the true stress and `y` of the strength. If its slope in `x` is at most `N` and the strength has not
decreased, `ln R` has increased by at most `N` times the increase of `ln σ`. -/
theorem noLoss {f : ℝ → ℝ → ℝ} {x₁ x₂ y₁ y₂ N : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hf : ∀ x, Antitone (f x))
    (hd : ∀ x ∈ Icc x₁ x₂, DifferentiableAt ℝ (fun x => f x y₁) x)
    (hN : ∀ x ∈ Icc x₁ x₂, deriv (fun x => f x y₁) x ≤ N) : f x₂ y₂ - f x₁ y₁ ≤ N * (x₂ - x₁) := by
  have a := (convex_Icc x₁ x₂).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt) (fun x hx => hN x (interior_subset hx))
    x₁ (left_mem_Icc.2 hx) x₂ (right_mem_Icc.2 hx) hx
  have b := hf x₂ hy
  linarith

/-! ## Common factor of all rates, and strength of the initial state -/

/-- **Theorem 6 (common factor).** If all rates of change of the state are proportional to one factor `D`, the state at the
time `t` is that of the test with `D = 1` at the time `D t`. The product of the creep rate `D ρ` and the time is then the same
function of `D t` for all `D`. -/
theorem commonFactor {G : V → V} {X : ℝ → V} {ρ : V → ℝ} {D : ℝ} (hX : ∀ u, HasDerivAt X (G (X u)) u) :
    (∀ t, HasDerivAt (fun t => X (D * t)) (D • G (X (D * t))) t) ∧
      ∀ t, D * ρ (X (D * t)) * t = ρ (X (D * t)) * (D * t) :=
  ⟨fun t => (hX (D * t)).scomp t (by simpa using (hasDerivAt_id t).const_mul D), fun _ => by ring⟩

/-- **Theorem 7 (strength of the initial state).** If the creep rate depends on the stress `σ` and the strength `S₀` through
`σ^k F(σ/S₀)`, its exponent is `n` in `σ` and `-(n - k)` in `S₀`. -/
theorem initial {d k n x y : ℝ} {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F (x - y))
    (hn : HasDerivAt (fun x => d + k * x + F (x - y)) n x) :
    HasDerivAt (fun y => d + k * x + F (x - y)) (-(n - k)) y := by
  have a := (((hasDerivAt_id' x).const_mul k).const_add d).add
    (HasDerivAt.comp (h := fun x => x - y) x hF.hasDerivAt ((hasDerivAt_id' x).sub_const y))
  have e := hn.unique a
  have b := (HasDerivAt.comp (h := fun y => x - y) y hF.hasDerivAt ((hasDerivAt_id' y).const_sub x)).const_add
    (d + k * x)
  exact b.congr_deriv (by rw [e]; ring)

end StrengthEvolution
