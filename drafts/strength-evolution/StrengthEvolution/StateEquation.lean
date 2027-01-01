module

public import Mathlib

/-!
# Creep with any number of state variables

The equation of state: the change of the creep rate in a test with changing stress and temperature,
from the exponent and the activation energy at constant state and the creep test through the same
state (Theorem 1). Its cases relaxation (Theorem 2) and constant creep rate (Theorem 3).
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthEvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Theorem 1 (equation of state).** `f` is the logarithm of the creep rate as a function of
`ln σ`, `T` and the state, and `g` the rate of change of the state. A test with changing stress and
temperature passes at the time `t` through the state that a creep test `Y` has at the time `s`. `n`
and `q` are the derivatives of `f` in `ln σ` and `T` at constant state, and `c` is the rate of
change of `f` in the creep test. -/
theorem chain {f : ℝ × ℝ × V → ℝ} {g : ℝ × ℝ × V → V} {x τ : ℝ → ℝ} {X Y : ℝ → V}
    {t s x' τ' n q c : ℝ} (hf : DifferentiableAt ℝ f (x t, τ t, X t)) (hx : HasDerivAt x x' t)
    (hτ : HasDerivAt τ τ' t) (hX : HasDerivAt X (g (x t, τ t, X t)) t) (same : Y s = X t)
    (hY : HasDerivAt Y (g (x t, τ t, Y s)) s) (hc : HasDerivAt (fun u => f (x t, τ t, Y u)) c s)
    (hn : HasDerivAt (fun y => f (y, τ t, X t)) n (x t))
    (hq : HasDerivAt (fun T => f (x t, T, X t)) q (τ t)) :
    HasDerivAt (fun u => f (x u, τ u, X u)) (n * x' + q * τ' + c) t := by
  rw [same] at hY
  set v := g (x t, τ t, X t)
  have d := hf.hasFDerivAt
  set D := fderiv ℝ f (x t, τ t, X t)
  have d' : HasFDerivAt f D (x t, τ t, Y s) := by rw [same]; exact d
  have e₁ : n = D (1, 0, 0) := hn.unique (d.comp_hasDerivAt (x t) ((hasDerivAt_id (x t)).prodMk
    ((hasDerivAt_const (x t) (τ t)).prodMk (hasDerivAt_const (x t) (X t)))))
  have e₂ : q = D (0, 1, 0) :=
    hq.unique (d.comp_hasDerivAt (τ t) ((hasDerivAt_const (τ t) (x t)).prodMk
    ((hasDerivAt_id (τ t)).prodMk (hasDerivAt_const (τ t) (X t)))))
  have e₃ : c = D (0, 0, v) := hc.unique (d'.comp_hasDerivAt s ((hasDerivAt_const s (x t)).prodMk
    ((hasDerivAt_const s (τ t)).prodMk hY)))
  have all := d.comp_hasDerivAt t (hx.prodMk (hτ.prodMk hX))
  refine all.congr_deriv ?_
  have split : ((x', τ', v) : ℝ × ℝ × V) = x' • (1, 0, 0) + τ' • (0, 1, 0) + (0, 0, v) := by simp
  rw [split, map_add, map_add, map_smul, map_smul, ← e₁, ← e₂, ← e₃, smul_eq_mul, smul_eq_mul]
  ring

/-- **Theorem 2 (relaxation).** At constant total strain and temperature the stress decreases at the
rate `E R`. `e` is the strain in the creep test, and `b` the slope of its curve of `ln R` against
strain. The exponent along the relaxation curve is `n - (σ/E) b`. -/
theorem relaxation {f : ℝ × ℝ × V → ℝ} {g : ℝ × ℝ × V → V} {x : ℝ → ℝ} {X Y : ℝ → V}
    {T E t s n q b : ℝ} (hE : E ≠ 0) (hf : DifferentiableAt ℝ f (x t, T, X t))
    (hx : HasDerivAt x (-E * exp (f (x t, T, X t)) / exp (x t)) t)
    (hX : HasDerivAt X (g (x t, T, X t)) t) (same : Y s = X t)
    (hY : HasDerivAt Y (g (x t, T, Y s)) s)
    (hc : HasDerivAt (fun u => f (x t, T, Y u)) (b * exp (f (x t, T, Y s))) s)
    (hn : HasDerivAt (fun y => f (y, T, X t)) n (x t))
    (hq : HasDerivAt (fun T => f (x t, T, X t)) q T) :
    HasDerivAt (fun u => f (x u, T, X u))
      ((n - exp (x t) / E * b) * (-E * exp (f (x t, T, X t)) / exp (x t))) t := by
  have a := chain (τ := fun _ => T) hf hx (hasDerivAt_const t T) hX same hY hc hn hq
  refine a.congr_deriv ?_
  rw [same]
  field_simp
  ring

/-- **Theorem 3 (constant creep rate).** In a test at constant creep rate and temperature, the slope
of `ln σ` against strain, times `n`, is the negative slope of the creep curve of `ln R` against
strain at the same stress and state. -/
theorem constantRate {f : ℝ × ℝ × V → ℝ} {g : ℝ × ℝ × V → V} {x : ℝ → ℝ} {X Y : ℝ → V}
    {T t s n q a b r : ℝ} (hf : DifferentiableAt ℝ f (x t, T, X t))
    (hr : ∀ᶠ u in 𝓝 t, f (x u, T, X u) = r) (hx : HasDerivAt x (a * exp r) t)
    (hX : HasDerivAt X (g (x t, T, X t)) t) (same : Y s = X t)
    (hY : HasDerivAt Y (g (x t, T, Y s)) s)
    (hc : HasDerivAt (fun u => f (x t, T, Y u)) (b * exp (f (x t, T, Y s))) s)
    (hn : HasDerivAt (fun y => f (y, T, X t)) n (x t))
    (hq : HasDerivAt (fun T => f (x t, T, X t)) q T) : n * a = -b := by
  have d := chain (τ := fun _ => T) hf hx (hasDerivAt_const t T) hX same hY hc hn hq
  have z := d.unique ((hasDerivAt_const t r).congr_of_eventuallyEq hr)
  rw [same, hr.self_of_nhds] at z
  have : (n * a + b) * exp r = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_right (exp_pos r).ne'
  linarith

end StrengthEvolution
