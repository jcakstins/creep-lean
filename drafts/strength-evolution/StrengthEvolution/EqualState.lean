module

public import StrengthEvolution.StateEquation

/-!
# Equal stress and equal creep rate

Two tests with the same stress and the same creep rate are in the same state if the state has one
variable (Theorems 8 and 9). Two relaxation tests at different temperatures from the same state
(Theorem 10).
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthEvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Theorem 8 (equal state).** Let the state have one variable, and let the creep rate be
different for different states at the same stress and temperature. A relaxation test at the time `t`
and a creep test at the time `s` with the same stress and the same creep rate are then in the same
state. With the exponent `r` of the relaxation curve and the slope `b` of the creep curve, the
exponent at constant state is `n = r + (σ/E) b`. -/
theorem equalState {f g : ℝ × ℝ × ℝ → ℝ} {x X Y : ℝ → ℝ} {T E t s n q b r : ℝ} (hE : E ≠ 0)
    (one : Function.Injective fun y => f (x t, T, y)) (rates : f (x t, T, Y s) = f (x t, T, X t))
    (hf : DifferentiableAt ℝ f (x t, T, X t))
    (hx : HasDerivAt x (-E * exp (f (x t, T, X t)) / exp (x t)) t)
    (hX : HasDerivAt X (g (x t, T, X t)) t) (hY : HasDerivAt Y (g (x t, T, Y s)) s)
    (hc : HasDerivAt (fun u => f (x t, T, Y u)) (b * exp (f (x t, T, Y s))) s)
    (hn : HasDerivAt (fun y => f (y, T, X t)) n (x t))
    (hq : HasDerivAt (fun T => f (x t, T, X t)) q T)
    (hr : HasDerivAt (fun u => f (x u, T, X u)) (r * (-E * exp (f (x t, T, X t)) / exp (x t))) t) :
    Y s = X t ∧ n = r + exp (x t) / E * b := by
  have same : Y s = X t := one rates
  have e := hr.unique (relaxation hE hf hx hX same hY hc hn hq)
  have z : -E * exp (f (x t, T, X t)) / exp (x t) ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.2 hE) (exp_pos _).ne') (exp_pos _).ne'
  have := mul_right_cancel₀ z e
  exact ⟨same, by linarith⟩

/-- Theorem 8, stationary creep. If the creep rate of the creep test is stationary at this moment,
`n = r`. -/
theorem stationary {f g : ℝ × ℝ × ℝ → ℝ} {x X Y : ℝ → ℝ} {T E t s n q r : ℝ} (hE : E ≠ 0)
    (one : Function.Injective fun y => f (x t, T, y)) (rates : f (x t, T, Y s) = f (x t, T, X t))
    (hf : DifferentiableAt ℝ f (x t, T, X t))
    (hx : HasDerivAt x (-E * exp (f (x t, T, X t)) / exp (x t)) t)
    (hX : HasDerivAt X (g (x t, T, X t)) t) (hY : HasDerivAt Y (g (x t, T, Y s)) s)
    (hc : HasDerivAt (fun u => f (x t, T, Y u)) 0 s)
    (hn : HasDerivAt (fun y => f (y, T, X t)) n (x t))
    (hq : HasDerivAt (fun T => f (x t, T, X t)) q T)
    (hr : HasDerivAt (fun u => f (x u, T, X u)) (r * (-E * exp (f (x t, T, X t)) / exp (x t))) t) :
    n = r := by
  have a := (equalState (b := 0) hE one rates hf hx hX hY (by simpa using hc) hn hq hr).2
  simpa using a

/-- **Theorem 9 (two relaxation tests).** Let the state have one variable as in Theorem 8. Two
relaxation tests with the same temperature and stiffness that reach the same stress and the same
creep rate have the same exponent there. -/
theorem sameExponent {f g : ℝ × ℝ × ℝ → ℝ} {x₁ x₂ X₁ X₂ : ℝ → ℝ} {T E t₁ t₂ r₁ r₂ : ℝ} (hE : E ≠ 0)
    (stress : x₁ t₁ = x₂ t₂) (one : Function.Injective fun y => f (x₁ t₁, T, y))
    (rates : f (x₁ t₁, T, X₁ t₁) = f (x₁ t₁, T, X₂ t₂))
    (hf : DifferentiableAt ℝ f (x₁ t₁, T, X₁ t₁))
    (hx₁ : HasDerivAt x₁ (-E * exp (f (x₁ t₁, T, X₁ t₁)) / exp (x₁ t₁)) t₁)
    (hx₂ : HasDerivAt x₂ (-E * exp (f (x₂ t₂, T, X₂ t₂)) / exp (x₂ t₂)) t₂)
    (hX₁ : HasDerivAt X₁ (g (x₁ t₁, T, X₁ t₁)) t₁) (hX₂ : HasDerivAt X₂ (g (x₂ t₂, T, X₂ t₂)) t₂)
    (h₁ : HasDerivAt (fun u => f (x₁ u, T, X₁ u))
      (r₁ * (-E * exp (f (x₁ t₁, T, X₁ t₁)) / exp (x₁ t₁))) t₁)
    (h₂ : HasDerivAt (fun u => f (x₂ u, T, X₂ u))
      (r₂ * (-E * exp (f (x₂ t₂, T, X₂ t₂)) / exp (x₂ t₂))) t₂) :
    r₁ = r₂ := by
  have same : X₁ t₁ = X₂ t₂ := one rates
  rw [← stress, ← same] at hx₂ hX₂ h₂
  have d := hf.hasFDerivAt
  have d₂ : HasFDerivAt f (fderiv ℝ f (x₁ t₁, T, X₁ t₁)) (x₂ t₂, T, X₂ t₂) := by
    rw [← stress, ← same]
    exact d
  have a := h₁.unique (d.comp_hasDerivAt t₁ (hx₁.prodMk ((hasDerivAt_const t₁ T).prodMk hX₁)))
  have b := h₂.unique (d₂.comp_hasDerivAt t₂ (hx₂.prodMk ((hasDerivAt_const t₂ T).prodMk hX₂)))
  have z : -E * exp (f (x₁ t₁, T, X₁ t₁)) / exp (x₁ t₁) ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.2 hE) (exp_pos _).ne') (exp_pos _).ne'
  exact mul_right_cancel₀ z (a.trans b.symm)

/-- **Theorem 10 (two temperatures).** `X₁` and `X₂` are the states of two relaxation tests at the
temperatures `T₁` and `T₂` as functions of the inelastic strain `u` since they passed the same
stress in the same state. Let the change of the state per inelastic strain, `h`, depend on the
stress and the state and not on the temperature. At equal stress `x u` both tests then have the same
state, and the ratio of their creep rates is that at constant state. -/
theorem twoTemperatures {f : ℝ × ℝ × V → ℝ} {h : ℝ → V → V} {K : NNReal} {x : ℝ → ℝ} {X₁ X₂ : ℝ → V}
    {U T₁ T₂ : ℝ} (hh : ∀ u, LipschitzWith K (h u))
    (h₁ : ∀ u ∈ Icc 0 U, HasDerivAt X₁ (h u (X₁ u)) u)
    (h₂ : ∀ u ∈ Icc 0 U, HasDerivAt X₂ (h u (X₂ u)) u) (start : X₁ 0 = X₂ 0) :
    ∀ u ∈ Icc 0 U, X₁ u = X₂ u ∧
    f (x u, T₂, X₂ u) - f (x u, T₁, X₁ u) = f (x u, T₂, X₁ u) - f (x u, T₁, X₁ u) := by
  have e : EqOn X₁ X₂ (Icc 0 U) := ODE_solution_unique hh
    (fun u hu => (h₁ u hu).continuousAt.continuousWithinAt)
    (fun u hu => (h₁ u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun u hu => (h₂ u hu).continuousAt.continuousWithinAt)
    (fun u hu => (h₂ u (Ico_subset_Icc_self hu)).hasDerivWithinAt) start
  exact fun u hu => ⟨e hu, by rw [e hu]⟩

end StrengthEvolution
