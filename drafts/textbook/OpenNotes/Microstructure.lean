module

public import Mathlib

/-!
# Change of the microstructure

A test for one state variable, and two temperature dependences of a strength from particles:
particles that coarsen during the test, and particles that dissolve in equilibrium.
-/

open Set Real Filter
open scoped Topology

@[expose] public noncomputable section

namespace OpenNotes

/-- **Test for one state variable.** At constant stress and temperature the state `y` changes at the
rate `f y`, and the creep rate `g y` is different for different states. Two specimens with any
histories that have the same creep rate at the time `0` have the same creep rate at all later
times. -/
theorem oneVariable {f g y₁ y₂ : ℝ → ℝ} {K : NNReal} {t : ℝ} (hf : LipschitzWith K f)
    (hg : Function.Injective g) (h₁ : ∀ u ∈ Ico 0 t, HasDerivWithinAt y₁ (f (y₁ u)) (Ici u) u)
    (c₁ : ContinuousOn y₁ (Icc 0 t)) (h₂ : ∀ u ∈ Ico 0 t, HasDerivWithinAt y₂ (f (y₂ u)) (Ici u) u)
    (c₂ : ContinuousOn y₂ (Icc 0 t)) (same : g (y₁ 0) = g (y₂ 0)) :
    ∀ u ∈ Icc 0 t, g (y₁ u) = g (y₂ u) := by
  intro _ hu
  exact congrArg g (ODE_solution_unique (v := fun _ => f) (fun _ => hf) c₁ h₁ c₂ h₂ (hg same) hu)

/-! ## Strength from particles -/

/-- **Coarsening during the test.** In the class of Theorem 7 (e) of `stress-exponent`, two stresses
at one temperature give `ΔQ/Δn = (QD + β θ - Qc)/(k + β)`. If the activation energy `Qc` of the
softening is not below that of the rate-controlling process, `QD`, this is not above the `θ` of the
strength before softening. -/
theorem coarsening {k β θ QD Qc : ℝ} (hk : 0 ≤ k) (hβ : 0 < β) (hθ : 0 ≤ θ) (h : QD ≤ Qc) :
    (QD + β * θ - Qc) / (k + β) ≤ θ := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hk hθ]

/-- **Strength from particles that dissolve.** The strength is `c G f^(1/2)` with the volume
fraction `f = f₀ - w` of the particles. `w` is the part that is dissolved in equilibrium, with the
heat of solution `H`. The strength has the `θ` of the modulus plus `H/2 · w/(f₀ - w)`. -/
theorem dissolution {G w : ℝ → ℝ} {Rg T θG H f₀ c : ℝ} (hG : 0 < G T) (hf : w T < f₀) (hc : 0 < c)
    (cG : ContinuousAt G T) (dG : HasDerivAt (fun T => log (G T)) (-θG / (Rg * T ^ 2)) T)
    (dw : HasDerivAt w (w T * (H / (Rg * T ^ 2))) T) :
    HasDerivAt (fun T => log (c * G T * (f₀ - w T) ^ (1 / 2 : ℝ)))
      (-(θG + H / 2 * (w T / (f₀ - w T))) / (Rg * T ^ 2)) T := by
  have pos : 0 < f₀ - w T := by linarith
  have d := (dG.const_add (log c)).add (((dw.const_sub f₀).log pos.ne').const_mul (1 / 2))
  refine (d.congr_of_eventuallyEq ?_).congr_deriv (by field_simp; ring)
  filter_upwards [cG.eventually (lt_mem_nhds hG), dw.continuousAt.eventually (gt_mem_nhds hf)]
    with u a b
  rw [log_mul (by positivity) (rpow_pos_of_pos (by linarith) _).ne', log_mul hc.ne' a.ne',
    log_rpow (by linarith)]
  rfl

end OpenNotes
