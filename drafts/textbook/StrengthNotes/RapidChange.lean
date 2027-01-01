module

public import Mathlib

/-!
# Exponent after a rapid change of stress

The exponent from the internal stress, and its relation to the exponent of the minimum creep rate.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthNotes

/-- **Exponent from the internal stress.** `v` is the creep rate as a function of the stress after
an increment, and `v'` its derivative. The internal stress is defined by the tangent, `σ - v/v'`.
With the exponent `n`, `1 - σ_int/σ = 1/n`. -/
theorem internalStress {v : ℝ → ℝ} {σ v' n : ℝ} (hσ : 0 < σ) (hv : 0 < v σ) (h' : v' ≠ 0)
    (h : HasDerivAt v v' σ) (hn : HasDerivAt (fun x => log (v (exp x))) n (log σ)) :
    1 - (σ - v σ / v') / σ = 1 / n ∧ n = 1 / (1 - (σ - v σ / v') / σ) := by
  have a : HasDerivAt v v' (exp (log σ)) := by rwa [exp_log hσ]
  have b := (HasDerivAt.comp (log σ) a (hasDerivAt_exp (log σ))).log
    (by simpa [exp_log hσ] using hv.ne')
  have e : n = v' * σ / v σ := by
    have := hn.unique b
    simpa [exp_log hσ] using this
  have p := hσ.ne'
  have q := hv.ne'
  rw [e]
  have a : 1 - (σ - v σ / v') / σ = 1 / (v' * σ / v σ) := by field_simp; ring
  exact ⟨a, by rw [a, one_div_one_div]⟩

/-- **Same microstructure at all stresses.** `M y z` is the logarithm of the creep rate at the
stress `exp y` in the microstructure `z`, a quantity of any kind. If the microstructure at the
minimum creep rate is the same at all stresses near `x`, the exponent `m` of the minimum creep rate
is the exponent `n` at constant microstructure. -/
theorem sameMicrostructure {V : Type*} {M : ℝ → V → ℝ} {L : ℝ → ℝ} {z : ℝ → V} {x n m : ℝ}
    (hL : ∀ᶠ y in 𝓝 x, L y = M y (z y)) (hz : ∀ᶠ y in 𝓝 x, z y = z x) (hm : HasDerivAt L m x)
    (hn : HasDerivAt (fun y => M y (z x)) n x) : n = m := by
  refine hn.unique (hm.congr_of_eventuallyEq ?_)
  filter_upwards [hL, hz] with y a b
  rw [a, b]

/-- The exponent `n` after a rapid change exceeds the exponent `m` of the minimum creep rate: for a
strength that decreases with the duration if `β η > 0` and `m > 0`, and for a strength that follows
the stress if `β γ > 0`. -/
theorem largerAfterChange {k β η γ n m : ℝ} :
    ((1 + β * η) * m = n → 0 < β * η → 0 < m → m < n) ∧
      (m = k + β * (1 - γ) → n = k + β → 0 < β * γ → m < n) :=
  ⟨fun h a b => by nlinarith [mul_pos a b], fun h g a => by rw [h, g]; linarith⟩

/-- **Constant dislocation density.** The creep rate is the product of a density proportional to
`σ²` and a velocity proportional to `σ F(σ/s)`. If density and strength keep their values during a
change of the stress, the exponent is `1 + β`. -/
theorem velocityOnly {F : ℝ → ℝ} {d x s β : ℝ} (hF : HasDerivAt F β (x - s)) :
    HasDerivAt (fun y => d + 2 * x + y + F (y - s)) (1 + β) x := by
  have a := HasDerivAt.comp (h := fun y => y - s) x hF ((hasDerivAt_id' x).sub_const s)
  exact (((hasDerivAt_id' x).const_add (d + 2 * x)).add a).congr_deriv (by ring)

end StrengthNotes
