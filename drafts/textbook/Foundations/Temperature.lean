module

public import Mathlib

/-!
# Temperature dependence of the creep rate

The apparent activation energy, and its value from two temperatures.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Definition.** Apparent activation energy of the creep rate `f`, a function of the absolute
temperature at constant stress: minus `R` times the derivative of its logarithm with respect to
the reciprocal temperature. `R` is the gas constant. -/
def energy (R : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  -R * deriv (fun u => log (f u⁻¹)) T⁻¹

/-- **Two forms of the activation energy.** -/
theorem energy_eq {R T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (diff : DifferentiableAt ℝ (fun t => log (f t)) T) :
    energy R f T = R * T ^ 2 * deriv (fun t => log (f t)) T := by
  have h : HasDerivAt (fun t => log (f t)) (deriv (fun t => log (f t)) T) (T⁻¹)⁻¹ := by
    rw [inv_inv]; exact diff.hasDerivAt
  have := h.comp T⁻¹ (hasDerivAt_inv (inv_ne_zero hT.ne'))
  rw [energy, show (fun u => log (f u⁻¹)) = (fun t => log (f t)) ∘ fun u => u⁻¹ from rfl,
    this.deriv]
  field_simp

/-- **Arrhenius law.** The apparent activation energy of `B exp (-Q / (R T))` is `Q`. -/
theorem arrhenius {B Q R T : ℝ} (hB : 0 < B) (hR : 0 < R) :
    energy R (fun T => B * exp (-(Q / (R * T)))) T = Q := by
  have h : (fun u : ℝ => log (B * exp (-(Q / (R * u⁻¹))))) = fun u => log B + -(Q / R) * u := by
    funext u
    rw [log_mul hB.ne' (exp_pos _).ne', log_exp, ← div_div, div_inv_eq_mul]; ring
  rw [energy, h, deriv_const_add, deriv_const_mul_field, deriv_id'']
  field_simp

/-- **Activation energy from two temperatures.** -/
theorem twoTemperatures {B Q R T₁ T₂ r₁ r₂ : ℝ} (hB : 0 < B) (hR : 0 < R) (h₁ : 0 < T₁)
    (h₂ : 0 < T₂) (hT : T₂ ≠ T₁) (e₁ : r₁ = B * exp (-(Q / (R * T₁))))
    (e₂ : r₂ = B * exp (-(Q / (R * T₂)))) : Q = R * log (r₂ / r₁) / (1 / T₁ - 1 / T₂) := by
  have hd : 1 / T₁ - 1 / T₂ ≠ 0 := by
    rw [sub_ne_zero]; intro h; exact hT (by field_simp at h; exact h)
  rw [eq_div_iff hd, e₁, e₂, mul_div_mul_left _ _ hB.ne', ← exp_sub, log_exp]
  field_simp; ring

/-- **Increase of the temperature for a given factor.** If the creep rate at `T₂` is `F` times
that at `T₁`, the increase of the temperature is `T₁ x / (1 - x)` with `x = R T₁ ln F / Q`. -/
theorem temperatureForFactor {B Q R T₁ T₂ F : ℝ} (hB : 0 < B) (hQ : 0 < Q) (hR : 0 < R)
    (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    (h : B * exp (-(Q / (R * T₂))) = F * (B * exp (-(Q / (R * T₁))))) :
    T₂ - T₁ = T₁ * (R * T₁ * log F / Q) / (1 - R * T₁ * log F / Q) := by
  have hF : F = exp (Q / (R * T₁) - Q / (R * T₂)) := by
    have e := (exp_pos (-(Q / (R * T₁)))).ne'
    have : F = exp (-(Q / (R * T₂))) / exp (-(Q / (R * T₁))) := by
      rw [eq_div_iff e]; apply mul_left_cancel₀ hB.ne'; linarith
    rw [this, ← exp_sub]; congr 1; ring
  have hx : R * T₁ * log F / Q = 1 - T₁ / T₂ := by rw [hF, log_exp]; field_simp
  have h12 : T₁ / T₂ ≠ 0 := (div_pos h₁ h₂).ne'
  rw [hx, sub_sub_cancel, eq_div_iff h12]; field_simp

end Foundations
