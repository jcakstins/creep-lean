module

public import Mathlib

/-!
# Lines of the plane

What a function of two variables says about its restrictions to the lines `y = const` and
`x = const`: continuity (`continuousAt_line`) and derivatives (`along`, `across`). With them a
partial derivative is found from a derivative in one variable (`fderiv_fst_eq`, `fderiv_snd_eq`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

theorem ae_line : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 :=
  Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : ℝ))

theorem continuousAt_line {f : ℝ × ℝ → ℝ} {x y : ℝ} (h : ContinuousAt f (x, y)) :
    ContinuousAt (fun s => f (s, y)) x :=
  ContinuousAt.comp (f := fun s : ℝ => (s, y)) h (by fun_prop)

/-- The derivative along `x`. -/
theorem along {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {x y : ℝ} (h : HasFDerivAt f f' (x, y)) :
    HasDerivAt (fun s => f (s, y)) (f' (1, 0)) x :=
  HasFDerivAt.comp_hasDerivAt (f := fun t => (t, y)) x
    h ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

/-- The derivative along `y`. -/
theorem across {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {x y : ℝ} (h : HasFDerivAt f f' (x, y)) :
    HasDerivAt (fun s => f (x, s)) (f' (0, 1)) y :=
  HasFDerivAt.comp_hasDerivAt (f := fun t => (x, t)) y
    h ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

theorem fderiv_fst_eq {f : ℝ × ℝ → ℝ} {x y d : ℝ} (hf : DifferentiableAt ℝ f (x, y))
    (h : HasDerivAt (fun t => f (t, y)) d x) : fderiv ℝ f (x, y) (1, 0) = d :=
  (along hf.hasFDerivAt).unique h

theorem fderiv_snd_eq {f : ℝ × ℝ → ℝ} {x y d : ℝ} (hf : DifferentiableAt ℝ f (x, y))
    (h : HasDerivAt (fun t => f (x, t)) d y) : fderiv ℝ f (x, y) (0, 1) = d :=
  (across hf.hasFDerivAt).unique h

/-- A linear function of the plane is fixed by its two values on the axes. -/
theorem linear_eq (L : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) : L w = w.1 * L (1, 0) + w.2 * L (0, 1) := by
  have : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul]

end GrowingCrack
