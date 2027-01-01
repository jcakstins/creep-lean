module

public import Mathlib

/-!
# Exponent and activation energy of the classical model

The power law and its slope, the relation between a length and a strength, the spacing of
dislocations, the condition for an exponent other than `m + 2`, and the thermal stress in bypass.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponentNotes

/-- **Power law at a multiple of the stress.** `c` times the stress makes the rate `A σ^n` `c^n`
times as high. -/
theorem multiple {A σ c n : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    A * (c * σ) ^ n = c ^ n * (A * σ ^ n) := by
  rw [mul_rpow hc.le hσ.le]; ring

/-- **Slope of a power law.** The logarithm of `B σ^p` has the slope `p` against the logarithm of
the stress. -/
theorem powerSlope {B p : ℝ} (hB : 0 < B) (x : ℝ) :
    HasDerivAt (fun x => log (B * exp x ^ p)) p x := by
  have e : (fun x => log (B * exp x ^ p)) = fun x => log B + p * x := by
    funext x
    rw [log_mul hB.ne' (rpow_pos_of_pos (exp_pos x) p).ne', log_rpow (exp_pos x), log_exp]
  rw [e]
  simpa using ((hasDerivAt_id x).const_mul p).const_add (log B)

/-- **Exponent from the quotient of rate and power.** If the rate `R` is positive and has the
exponent `n`, the slope of `ln (R/σ^k)` is `n - k`. -/
theorem excess {R : ℝ → ℝ} {k n x : ℝ} (pos : ∀ x, 0 < R (exp x))
    (h : HasDerivAt (fun x => log (R (exp x))) n x) :
    HasDerivAt (fun x => log (R (exp x) / exp x ^ k)) (n - k) x := by
  have e : (fun x => log (R (exp x) / exp x ^ k)) = fun x => log (R (exp x)) - k * x := by
    funext x
    rw [log_div (pos x).ne' (rpow_pos_of_pos (exp_pos x) k).ne', log_rpow (exp_pos x), log_exp]
  rw [e]
  exact (h.fun_sub ((hasDerivAt_id' x).const_mul k)).congr_deriv (by ring)

/-- **Length and strength.** A length `l` and the strength `G b/l` give the same ratio to the
stress. A length `c` times as short is a strength `c` times as high. -/
theorem lengthAsStrength (σ G b l c : ℝ) :
    σ * l / (G * b) = σ / (G * b / l) ∧ G * b / (l / c) = c * (G * b / l) := by
  refine ⟨(div_div_eq_mul_div _ _ _).symm, ?_⟩
  rw [div_div_eq_mul_div]; ring

/-- **Spacing of dislocations** whose density `ρ` follows from `σ = α G b √ρ`. -/
theorem spacing {α G b ρ σ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (h : σ = α * G * b * √ρ) :
    1 / √ρ = α * G * b / σ := by
  have : 0 < √ρ := sqrt_pos.2 hρ
  rw [div_eq_div_iff this.ne' hσ.ne', one_mul, h]

/-- **Necessary condition for another exponent.** `a`: the exchange of stress against lengths and
strengths, for all positive values. If the rate is positive and has an exponent other than `m + 2`
at one point, it depends on a length or a strength. -/
theorem necessary {ι κ : Type*} {R : ℝ → (ι → ℝ) → (κ → ℝ) → ℝ} {m n x : ℝ} {l : ι → ℝ} {s : κ → ℝ}
    (a : ∀ c > 0, ∀ σ > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
      R (c * σ) l s = c ^ (m + 2) * R σ (fun i => c * l i) (fun j => s j / c))
    (pos : ∀ σ > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) → 0 < R σ l s)
    (hl : ∀ i, 0 < l i) (hs : ∀ j, 0 < s j)
    (h : HasDerivAt (fun x => log (R (exp x) l s)) n x) (hn : n ≠ m + 2) :
    ∃ σ > 0, ∃ l' s', (∀ i, 0 < l' i) ∧ (∀ j, 0 < s' j) ∧ R σ l' s' ≠ R σ l s := by
  by_contra! H
  refine hn (h.unique ?_)
  have e : (fun x => log (R (exp x) l s)) = fun x => log (R 1 l s * exp x ^ (m + 2)) := by
    funext y
    have h1 := a (exp y) (exp_pos y) 1 one_pos l s hl hs
    rw [mul_one, H 1 one_pos _ _ (fun i => mul_pos (exp_pos y) (hl i))
      (fun j => div_pos (hs j) (exp_pos y))] at h1
    rw [h1, mul_comm]
  rw [e]
  exact powerSlope (pos 1 one_pos l s hl hs) x

/-- **Thermal stress in bypass.** With the activation free energy `S v g > 0` at constant strength
`S` the exponent of the Arrhenius factor is `S g` divided by the thermal stress `Rg T/v`, and the
factor increases with temperature. -/
theorem thermalStress {S v g Rg T T' : ℝ} (hv : v ≠ 0) (hG : 0 < S * v * g) (hR : 0 < Rg)
    (hT : 0 < T) (h : T < T') :
    S * v * g / (Rg * T) = S * g / (Rg * T / v) ∧
    exp (-(S * v * g / (Rg * T))) < exp (-(S * v * g / (Rg * T'))) := by
  refine ⟨by field_simp, exp_lt_exp.2 (neg_lt_neg ?_)⟩
  exact div_lt_div_of_pos_left hG (by positivity) (mul_lt_mul_of_pos_left h hR)

end StressExponentNotes
