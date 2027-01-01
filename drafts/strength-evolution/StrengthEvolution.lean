module

public import Mathlib

/-!
# Change of the strength during creep

The creep rate depends on the stress, the temperature and a state of the microstructure. The state changes at a rate
that depends on the same three. `x` is the logarithm of the stress, `f` that of the creep rate.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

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

/-- If `X` is a test with the factor 1, then `X (D t)` obeys the law with the factor `D`. -/
theorem scaled {G : V → V} {X : ℝ → V} {ρ : V → ℝ} {D : ℝ} (hX : ∀ u, HasDerivAt X (G (X u)) u) :
    (∀ t, HasDerivAt (fun t => X (D * t)) (D • G (X (D * t))) t) ∧
      ∀ t, D * ρ (X (D * t)) * t = ρ (X (D * t)) * (D * t) :=
  ⟨fun t => (hX (D * t)).scomp t (by simpa using (hasDerivAt_id t).const_mul D), fun _ => by ring⟩

/-- **Theorem 6 (common factor).** `X` and `Y` are the states of two creep tests, creep strain included, with the same stress and
the same initial state. All rates of change are proportional to one factor, which is 1 for `X` and `D ≥ 0` for `Y`, and the law
`G` is Lipschitz continuous. Then `Y` has at the time `t` the state that `X` has at the time `D t`, and the product of any rate
`D ρ` and the time is the same. -/
theorem commonFactor {G : V → V} {X Y : ℝ → V} {ρ : V → ℝ} {D U : ℝ} {K : NNReal} (hG : LipschitzWith K G)
    (hX : ∀ u, HasDerivAt X (G (X u)) u) (hY : ∀ t ∈ Icc 0 U, HasDerivAt Y (D • G (Y t)) t) (start : Y 0 = X 0) :
    ∀ t ∈ Icc 0 U, Y t = X (D * t) ∧ D * ρ (Y t) * t = ρ (X (D * t)) * (D * t) := by
  have moved := (scaled (ρ := ρ) (D := D) hX).1
  have e : EqOn Y (fun t => X (D * t)) (Icc 0 U) := ODE_solution_unique (v := fun _ y => D • G y) (K := ‖D‖₊ * K)
    (fun _ => (lipschitzWith_smul D).comp hG) (fun u hu => (hY u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hY u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (fun u _ => (moved u).continuousAt.continuousWithinAt)
    (fun u _ => (moved u).hasDerivWithinAt) (by simpa using start)
  exact fun t ht => ⟨e ht, by rw [e ht]; ring⟩

/-- **Theorem 11 (one factor and one scale of strength).** `x = ln σ` and `v = -1/(R_g T)`, so that derivatives in `v` are
activation energies. The logarithm of the creep rate is `a v + k x + φ (x - s v)`, where `a` belongs to the factor and `s` is the
logarithm of the strength. That of the product of creep rate and time to rupture is `ψ (x - s v)`. `n` and `q` are the exponent
and the activation energy of the rate, `m` and `p` those of the product. Then `p = θ m` with `θ = -s'`, and the activation
energy of the factor is `q - (p/m) (n - k)`. -/
theorem oneScale {a s φ ψ : ℝ → ℝ} {k x v n q m p Q θ : ℝ} (ha : HasDerivAt a Q v) (hs : HasDerivAt s (-θ) v)
    (hφ : DifferentiableAt ℝ φ (x - s v)) (hψ : DifferentiableAt ℝ ψ (x - s v))
    (hn : HasDerivAt (fun x => a v + k * x + φ (x - s v)) n x) (hq : HasDerivAt (fun v => a v + k * x + φ (x - s v)) q v)
    (hm : HasDerivAt (fun x => ψ (x - s v)) m x) (hp : HasDerivAt (fun v => ψ (x - s v)) p v) (steep : m ≠ 0) :
    p = θ * m ∧ Q = q - p / m * (n - k) := by
  have inx : HasDerivAt (fun x => x - s v) 1 x := (hasDerivAt_id' x).sub_const _
  have inv : HasDerivAt (fun v => x - s v) θ v := by simpa using hs.const_sub x
  have e₁ := hn.unique ((((hasDerivAt_id' x).const_mul k).const_add (a v)).add
    (HasDerivAt.comp (h := fun x => x - s v) x hφ.hasDerivAt inx))
  have e₂ := hq.unique ((ha.add_const (k * x)).add (HasDerivAt.comp (h := fun v => x - s v) v hφ.hasDerivAt inv))
  have e₃ := hm.unique (HasDerivAt.comp (h := fun x => x - s v) x hψ.hasDerivAt inx)
  have e₄ := hp.unique (HasDerivAt.comp (h := fun v => x - s v) v hψ.hasDerivAt inv)
  have e₅ : p = θ * m := by rw [e₄, e₃]; ring
  refine ⟨e₅, ?_⟩
  rw [e₅, mul_div_cancel_right₀ _ steep, e₁, e₂]
  ring

/-- Theorem 11 at two stresses `x₁` and `x₂` and one temperature. The ratio `p/m` is the same. -/
theorem sameRatio {s ψ : ℝ → ℝ} {x₁ x₂ v m₁ m₂ p₁ p₂ θ : ℝ} (hs : HasDerivAt s (-θ) v)
    (h₁ : DifferentiableAt ℝ ψ (x₁ - s v)) (h₂ : DifferentiableAt ℝ ψ (x₂ - s v))
    (hm₁ : HasDerivAt (fun x => ψ (x - s v)) m₁ x₁) (hm₂ : HasDerivAt (fun x => ψ (x - s v)) m₂ x₂)
    (hp₁ : HasDerivAt (fun v => ψ (x₁ - s v)) p₁ v) (hp₂ : HasDerivAt (fun v => ψ (x₂ - s v)) p₂ v)
    (n₁ : m₁ ≠ 0) (n₂ : m₂ ≠ 0) : p₁ / m₁ = p₂ / m₂ := by
  have one : ∀ {x m p : ℝ}, DifferentiableAt ℝ ψ (x - s v) → HasDerivAt (fun x => ψ (x - s v)) m x →
      HasDerivAt (fun v => ψ (x - s v)) p v → m ≠ 0 → p / m = θ := fun {x m p} h hm hp nz => by
    have inv : HasDerivAt (fun v => x - s v) θ v := by simpa using hs.const_sub x
    have e₁ := hm.unique (HasDerivAt.comp (h := fun x => x - s v) x h.hasDerivAt ((hasDerivAt_id' x).sub_const _))
    have e₂ := hp.unique (HasDerivAt.comp (h := fun v => x - s v) v h.hasDerivAt inv)
    rw [div_eq_iff nz, e₁, e₂]; ring
  rw [one h₁ hm₁ hp₁ n₁, one h₂ hm₂ hp₂ n₂]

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

/-! ## Equal stress and equal creep rate -/

/-- **Theorem 8 (equal state).** Let the state have one variable, and let the creep rate be different for different states at
the same stress and temperature. A relaxation test at the time `t` and a creep test at the time `s` with the same stress and
the same creep rate are then in the same state. With the exponent `r` of the relaxation curve and the slope `b` of the creep
curve, the exponent at constant state is `n = r + (σ/E) b`. -/
theorem equalState {f g : ℝ × ℝ × ℝ → ℝ} {x X Y : ℝ → ℝ} {T E t s n q b r : ℝ} (hE : E ≠ 0)
    (one : Function.Injective fun y => f (x t, T, y)) (rates : f (x t, T, Y s) = f (x t, T, X t))
    (hf : DifferentiableAt ℝ f (x t, T, X t))
    (hx : HasDerivAt x (-E * exp (f (x t, T, X t)) / exp (x t)) t) (hX : HasDerivAt X (g (x t, T, X t)) t)
    (hY : HasDerivAt Y (g (x t, T, Y s)) s)
    (hc : HasDerivAt (fun u => f (x t, T, Y u)) (b * exp (f (x t, T, Y s))) s)
    (hn : HasDerivAt (fun y => f (y, T, X t)) n (x t)) (hq : HasDerivAt (fun T => f (x t, T, X t)) q T)
    (hr : HasDerivAt (fun u => f (x u, T, X u)) (r * (-E * exp (f (x t, T, X t)) / exp (x t))) t) :
    Y s = X t ∧ n = r + exp (x t) / E * b := by
  have same : Y s = X t := one rates
  have e := hr.unique (relaxation hE hf hx hX same hY hc hn hq)
  have z : -E * exp (f (x t, T, X t)) / exp (x t) ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.2 hE) (exp_pos _).ne') (exp_pos _).ne'
  have := mul_right_cancel₀ z e
  exact ⟨same, by linarith⟩

/-- Theorem 8, stationary creep. If the creep rate of the creep test is stationary at this moment, `n = r`. -/
theorem stationary {f g : ℝ × ℝ × ℝ → ℝ} {x X Y : ℝ → ℝ} {T E t s n q r : ℝ} (hE : E ≠ 0)
    (one : Function.Injective fun y => f (x t, T, y)) (rates : f (x t, T, Y s) = f (x t, T, X t))
    (hf : DifferentiableAt ℝ f (x t, T, X t))
    (hx : HasDerivAt x (-E * exp (f (x t, T, X t)) / exp (x t)) t) (hX : HasDerivAt X (g (x t, T, X t)) t)
    (hY : HasDerivAt Y (g (x t, T, Y s)) s) (hc : HasDerivAt (fun u => f (x t, T, Y u)) 0 s)
    (hn : HasDerivAt (fun y => f (y, T, X t)) n (x t)) (hq : HasDerivAt (fun T => f (x t, T, X t)) q T)
    (hr : HasDerivAt (fun u => f (x u, T, X u)) (r * (-E * exp (f (x t, T, X t)) / exp (x t))) t) : n = r := by
  have a := (equalState (b := 0) hE one rates hf hx hX hY (by simpa using hc) hn hq hr).2
  simpa using a

/-- **Theorem 9 (two relaxation tests).** Let the state have one variable as in Theorem 8. Two relaxation tests with the same
temperature and stiffness that reach the same stress and the same creep rate have the same exponent there. -/
theorem sameExponent {f g : ℝ × ℝ × ℝ → ℝ} {x₁ x₂ X₁ X₂ : ℝ → ℝ} {T E t₁ t₂ r₁ r₂ : ℝ} (hE : E ≠ 0)
    (stress : x₁ t₁ = x₂ t₂) (one : Function.Injective fun y => f (x₁ t₁, T, y))
    (rates : f (x₁ t₁, T, X₁ t₁) = f (x₁ t₁, T, X₂ t₂)) (hf : DifferentiableAt ℝ f (x₁ t₁, T, X₁ t₁))
    (hx₁ : HasDerivAt x₁ (-E * exp (f (x₁ t₁, T, X₁ t₁)) / exp (x₁ t₁)) t₁)
    (hx₂ : HasDerivAt x₂ (-E * exp (f (x₂ t₂, T, X₂ t₂)) / exp (x₂ t₂)) t₂)
    (hX₁ : HasDerivAt X₁ (g (x₁ t₁, T, X₁ t₁)) t₁) (hX₂ : HasDerivAt X₂ (g (x₂ t₂, T, X₂ t₂)) t₂)
    (h₁ : HasDerivAt (fun u => f (x₁ u, T, X₁ u)) (r₁ * (-E * exp (f (x₁ t₁, T, X₁ t₁)) / exp (x₁ t₁))) t₁)
    (h₂ : HasDerivAt (fun u => f (x₂ u, T, X₂ u)) (r₂ * (-E * exp (f (x₂ t₂, T, X₂ t₂)) / exp (x₂ t₂))) t₂) :
    r₁ = r₂ := by
  have same : X₁ t₁ = X₂ t₂ := one rates
  rw [← stress, ← same] at hx₂ hX₂ h₂
  have d := hf.hasFDerivAt
  have d₂ : HasFDerivAt f (fderiv ℝ f (x₁ t₁, T, X₁ t₁)) (x₂ t₂, T, X₂ t₂) := by rw [← stress, ← same]; exact d
  have a := h₁.unique (d.comp_hasDerivAt t₁ (hx₁.prodMk ((hasDerivAt_const t₁ T).prodMk hX₁)))
  have b := h₂.unique (d₂.comp_hasDerivAt t₂ (hx₂.prodMk ((hasDerivAt_const t₂ T).prodMk hX₂)))
  have z : -E * exp (f (x₁ t₁, T, X₁ t₁)) / exp (x₁ t₁) ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.2 hE) (exp_pos _).ne') (exp_pos _).ne'
  exact mul_right_cancel₀ z (a.trans b.symm)

/-- **Theorem 10 (two temperatures).** `X₁` and `X₂` are the states of two relaxation tests at the temperatures `T₁` and `T₂`
as functions of the inelastic strain `u` since they passed the same stress in the same state. Let the change of the state per
inelastic strain, `h`, depend on the stress and the state and not on the temperature. At equal stress `x u` both tests then
have the same state, and the ratio of their creep rates is that at constant state. -/
theorem twoTemperatures {f : ℝ × ℝ × V → ℝ} {h : ℝ → V → V} {K : NNReal} {x : ℝ → ℝ} {X₁ X₂ : ℝ → V} {U T₁ T₂ : ℝ}
    (hh : ∀ u, LipschitzWith K (h u)) (h₁ : ∀ u ∈ Icc 0 U, HasDerivAt X₁ (h u (X₁ u)) u)
    (h₂ : ∀ u ∈ Icc 0 U, HasDerivAt X₂ (h u (X₂ u)) u) (start : X₁ 0 = X₂ 0) :
    ∀ u ∈ Icc 0 U, X₁ u = X₂ u ∧
      f (x u, T₂, X₂ u) - f (x u, T₁, X₁ u) = f (x u, T₂, X₁ u) - f (x u, T₁, X₁ u) := by
  have e : EqOn X₁ X₂ (Icc 0 U) := ODE_solution_unique hh
    (fun u hu => (h₁ u hu).continuousAt.continuousWithinAt)
    (fun u hu => (h₁ u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun u hu => (h₂ u hu).continuousAt.continuousWithinAt)
    (fun u hu => (h₂ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) start
  exact fun u hu => ⟨e hu, by rw [e hu]⟩

/-! ## Examples with numbers

The creep rate is `exp (10 x - X)` with the exponent 10 at constant state, and `E = 1`. The state increases at the rate 3. -/

def Example.rate : ℝ × ℝ × ℝ → ℝ := fun p => 10 * p.1 - p.2.2

lemma Example.rateDiff (p : ℝ × ℝ × ℝ) : DifferentiableAt ℝ rate p :=
  (differentiableAt_fst.const_mul 10).sub (differentiableAt_snd.comp p differentiableAt_snd)

lemma Example.line (c : ℝ) : HasDerivAt (fun u : ℝ => c * u) c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c

lemma Example.slow : HasDerivAt (fun u : ℝ => -u) (-1 * exp (rate (-(0 : ℝ), 873, 3 * 0)) / exp (-(0 : ℝ))) 0 := by
  simpa [rate] using (hasDerivAt_id' (0 : ℝ)).fun_neg

/-- Theorem 1. The stress decreases and the temperature increases at the rate 1. -/
theorem Example.chain_applied : HasDerivAt (fun u : ℝ => rate (-u, 873 + u, 3 * u)) (10 * -1 + 0 * 1 + -3) 0 :=
  chain (f := rate) (g := fun _ => 3) (x := fun u => -u) (τ := fun u => 873 + u) (X := fun u => 3 * u) (Y := fun u => 3 * u)
    (s := 0) (rateDiff _) (hasDerivAt_neg 0) ((hasDerivAt_id' (0 : ℝ)).const_add 873) (line 3) rfl (line 3)
    (by simpa [rate] using (line 3).fun_neg) (by simpa [rate] using ((hasDerivAt_id (-(0 : ℝ))).const_mul 10).sub_const (3 * 0))
    (by simpa [rate] using hasDerivAt_const (873 + 0 : ℝ) (0 : ℝ))

/-- Theorem 2. In this state the exponent of relaxation is `10 + 3 = 13`. -/
theorem Example.relaxation_applied : HasDerivAt (fun u : ℝ => rate (-u, 873, 3 * u))
    ((10 - exp (-(0 : ℝ)) / 1 * -3) * (-1 * exp (rate (-(0 : ℝ), 873, 3 * 0)) / exp (-(0 : ℝ)))) 0 :=
  relaxation (f := rate) (g := fun _ => 3) (x := fun u => -u) (X := fun u => 3 * u) (Y := fun u => 3 * u) (s := 0) (q := 0)
    one_ne_zero (rateDiff _) slow (line 3) rfl (line 3)
    (by simpa [rate] using (line 3).fun_neg) (by simpa [rate] using ((hasDerivAt_id (-(0 : ℝ))).const_mul 10).sub_const (3 * 0))
    (by simpa [rate] using hasDerivAt_const (873 : ℝ) (0 : ℝ))

/-- Theorem 3. At constant creep rate the logarithm of the stress increases by 0.3 per unit of strain, `10 · 0.3 = 3`. -/
theorem Example.constantRate_applied : (10 : ℝ) * 0.3 = -(-3) :=
  constantRate (f := rate) (g := fun _ => 3) (x := fun u => 0.3 * u) (X := fun u => 3 * u) (Y := fun u => 3 * u) (T := 873)
    (t := 0) (s := 0) (q := 0) (r := 0) (rateDiff _) (.of_forall fun u => by simp only [rate]; ring)
    (by simpa using line 0.3) (line 3) rfl (line 3) (by simpa [rate] using (line 3).fun_neg)
    (by simpa [rate] using ((hasDerivAt_id ((0.3 : ℝ) * 0)).const_mul 10).sub_const (3 * 0))
    (by simpa [rate] using hasDerivAt_const (873 : ℝ) (0 : ℝ))

/-- Theorem 8. The exponent 13 of the relaxation curve and the slope -3 of the creep curve give the exponent 10. -/
theorem Example.equalState_applied : (3 : ℝ) * 0 = 3 * 0 ∧ (10 : ℝ) = 13 + exp (-(0 : ℝ)) / 1 * -3 :=
  equalState (f := rate) (g := fun _ => 3) (x := fun u => -u) (X := fun u => 3 * u) (Y := fun u => 3 * u) (T := 873) (s := 0)
    (q := 0) one_ne_zero (fun a b h => by simpa [rate] using h) rfl (rateDiff _) slow (line 3) (line 3)
    (by simpa [rate] using (line 3).fun_neg) (by simpa [rate] using ((hasDerivAt_id (-(0 : ℝ))).const_mul 10).sub_const (3 * 0))
    (by simpa [rate] using hasDerivAt_const (873 : ℝ) (0 : ℝ))
    (by
      have a := ((line (-1)).const_mul 10).sub (line 3)
      have e : (fun u : ℝ => 10 * (-1 * u) - 3 * u) = fun u => rate (-u, 873, 3 * u) := by
        funext u; simp only [rate]; ring
      have b : HasDerivAt (fun u : ℝ => rate (-u, 873, 3 * u)) (10 * -1 - 3) 0 := by rw [← e]; exact a
      exact b.congr_deriv (by norm_num [rate]))

/-- Theorem 4. The state `1 - exp (-t)` with the law `X' = 1 - X` changes in one direction. -/
theorem Example.oneDirection_applied : MonotoneOn (fun t : ℝ => 1 - exp (-t)) (Icc 0 5) ∨ AntitoneOn (fun t : ℝ => 1 - exp (-t)) (Icc 0 5) :=
  oneDirection (h := fun y => 1 - y) fun t _ => by simpa using ((hasDerivAt_neg t).exp).const_sub 1

/-- Theorem 5. With the exponent 10 and no loss of strength, an increase of `ln σ` by 0.1 gives at most 1 in `ln R`. -/
theorem Example.noLoss_applied : (10 * 0.1 - 2) - (10 * 0 - 2) ≤ (10 : ℝ) * (0.1 - 0) :=
  noLoss (f := fun x y => 10 * x - y) (by norm_num) le_rfl (fun x a b h => sub_le_sub_left h _) (fun x _ => by fun_prop)
    (fun x _ => by
      have : HasDerivAt (fun x : ℝ => 10 * x - 2) 10 x := by
        simpa using ((hasDerivAt_id' x).const_mul (10 : ℝ)).sub_const 2
      exact this.deriv.le)

/-- Theorem 6. The states `exp (-u)` and `exp (-2 t)` with the law `X' = -D X` for `D = 1` and `D = 2`. -/
theorem Example.commonFactor_applied : ∀ t ∈ Icc (0 : ℝ) 5, exp (-(2 * t)) = exp (-(2 * t)) ∧ 2 * exp (-(2 * t)) * t = exp (-(2 * t)) * (2 * t) :=
  commonFactor (G := fun y => -y) (X := fun u : ℝ => exp (-u)) (Y := fun t : ℝ => exp (-(2 * t))) (ρ := fun y => y) (K := 1)
    (LipschitzWith.of_dist_le_mul fun a b => by simp [dist_neg_neg]) (fun u => by simpa using (hasDerivAt_neg u).exp)
    (fun t _ => (((hasDerivAt_id' t).const_mul (2 : ℝ)).fun_neg).exp.congr_deriv (by simp; ring)) (by norm_num)

/-- Theorem 11. With `θ = 50`, `k = 3`, the exponents 14 of the rate and 2 of the product and the activation energies 600 and 100
in kJ/mol, the activation energy of the factor is `600 - 50 · 11 = 50`. -/
theorem Example.line_applied : (100 : ℝ) = 50 * 2 ∧ (50 : ℝ) = 600 - 100 / 2 * (14 - 3) :=
  oneScale (a := fun v => 50 * v) (s := fun v => -50 * v) (φ := fun z => 11 * z) (ψ := fun z => 2 * z) (x := 0) (v := 0)
    (line 50) (line (-50)) (by fun_prop) (by fun_prop)
    (((line 14).congr_of_eventuallyEq (.of_forall fun x => by ring)))
    (((line 600).congr_of_eventuallyEq (.of_forall fun v => by ring)))
    ((line 2).congr_of_eventuallyEq (.of_forall fun x => by ring))
    ((line 100).congr_of_eventuallyEq (.of_forall fun v => by ring)) two_ne_zero

/-- Theorem 7. With `k = 3` and the exponent 10, a strength that is lower by 1 % gives a creep rate that is higher by 7 %. -/
theorem Example.initial_applied : HasDerivAt (fun y : ℝ => 0 + 3 * 1 + 7 * (1 - y)) (-(10 - 3)) 0 :=
  initial (F := fun z => 7 * z) (by fun_prop)
    (((((hasDerivAt_id' (1 : ℝ)).const_mul 3).const_add 0).add (((hasDerivAt_id' (1 : ℝ)).sub_const 0).const_mul 7)).congr_deriv
      (by norm_num))

/-- Theorem 9. Two tests through the same point, with the states `3 u` and `3 (u - 1)` at the times 0 and 1. The first has the
exponent 13 there, and the second has this exponent and no other. -/
theorem Example.sameExponent_applied : ∃! r : ℝ, HasDerivAt (fun u : ℝ => rate (-(u - 1), 873, 3 * (u - 1)))
    (r * (-1 * exp (rate (-((1 : ℝ) - 1), 873, 3 * (1 - 1))) / exp (-((1 : ℝ) - 1)))) 1 := by
  have e : ∀ u : ℝ, rate (-u, 873, 3 * u) = -13 * u := fun u => by simp only [rate]; ring
  have move : ∀ {F : ℝ → ℝ} {c : ℝ}, HasDerivAt F c 0 → HasDerivAt (fun u => F (u - 1)) c 1 := fun {F c} hF =>
    (HasDerivAt.comp (h := fun u => u - 1) (1 : ℝ) (by simpa using hF) ((hasDerivAt_id' (1 : ℝ)).sub_const 1)).congr_deriv
      (mul_one c)
  refine ⟨13, ?_, fun r second => Eq.symm ?_⟩
  · have f : ∀ u : ℝ, rate (-(u - 1), 873, 3 * (u - 1)) = -13 * (u - 1) := fun u => e (u - 1)
    simp only [f]; exact (move (F := fun u => -13 * u) (line (-13))).congr_deriv (by norm_num)
  · exact sameExponent (f := rate) (g := fun _ => 3) (x₁ := fun u => -u) (x₂ := fun u => -(u - 1)) (X₁ := fun u => 3 * u)
      (X₂ := fun u => 3 * (u - 1)) (T := 873) (E := 1) (t₁ := 0) (t₂ := 1) one_ne_zero (by norm_num)
      (fun a b h => by simpa [rate] using h) (by norm_num) (rateDiff _) slow
      (by simpa [rate] using move (F := fun u => -u) (hasDerivAt_neg 0)) (line 3) (move (line 3))
      (by simp only [e]; exact (line (-13)).congr_deriv (by norm_num [rate])) second

/-- Theorem 10. The state `1 - exp (-u)` of two tests with the law `dX/du = 1 - X`, at 773 and 823 K. -/
theorem Example.twoTemperatures_applied : ∀ u ∈ Icc (0 : ℝ) 5, 1 - exp (-u) = 1 - exp (-u) ∧
    rate (-u, 823, 1 - exp (-u)) - rate (-u, 773, 1 - exp (-u)) = rate (-u, 823, 1 - exp (-u)) - rate (-u, 773, 1 - exp (-u)) :=
  twoTemperatures (f := rate) (h := fun _ y => 1 - y) (K := 1) (x := fun u => -u)
    (fun _ => LipschitzWith.of_dist_le_mul fun a b => by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]; rw [show 1 - a - (1 - b) = b - a by ring, abs_sub_comm])
    (fun u _ => by simpa using ((hasDerivAt_neg u).exp).const_sub 1)
    (fun u _ => by simpa using ((hasDerivAt_neg u).exp).const_sub 1) rfl

end StrengthEvolution
