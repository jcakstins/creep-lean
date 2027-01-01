module

public import Foundations.CreepLaw

/-!
# Exponent of a stronger heat

Two heats with one law, one of which is stronger by a factor: their exponents at equal stress for a
law with a threshold stress, and for a law whose exponent decreases with stress. The last statement
is an example of conditions that contradict each other.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Threshold stress.** The stress exponent of `A (σ - σ₀) ^ n` above the threshold `σ₀` is
`n σ / (σ - σ₀)`. -/
theorem threshold {A n σ₀ σ : ℝ} (hA : 0 < A) (h₀ : 0 ≤ σ₀) (hσ : σ₀ < σ) :
    exponent (fun s => A * (s - σ₀) ^ n) σ = n * σ / (σ - σ₀) := by
  have hd : 0 < σ - σ₀ := sub_pos.2 hσ
  have h := (((hasDerivAt_id' σ).sub_const σ₀).rpow_const (p := n)
    (Or.inl hd.ne')).const_mul A
  rw [exponent_eq (h₀.trans_lt hσ) h (by positivity), rpow_sub_one hd.ne']; field_simp

/-- **Stronger heat.** Heat B has at every stress the creep rate that heat A has at the stress
divided by `S`. Its stress exponent at `σ` is that of heat A at `σ / S`. -/
theorem strongerExponent (f : ℝ → ℝ) {S σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) :
    exponent (fun s => f (s / S)) σ = exponent f (σ / S) := by
  have h : (fun x => log (f (exp x / S))) = fun x => (fun y => log (f (exp y))) (x - log S) := by
    funext x; simp only [exp_sub, exp_log hS]
  have d := deriv_comp_sub_const (f := fun y => log (f (exp y))) (log S) (log σ)
  rw [exponent, h, d, exponent, log_div hσ.ne' hS.ne']

/-- **Threshold stress, heat with the strength ratio `S`.** Heat B has at the stress `σ` the
exponent of heat A at `σ / S`. If heat A has a threshold stress and `S > 1`, the stronger heat B
has the larger exponent at every stress above its own threshold. -/
theorem thresholdReversed {n σ₀ σ S : ℝ} (hn : 0 < n) (h₀ : 0 < σ₀) (hS : 1 < S)
    (hσ : S * σ₀ < σ) : n * σ / (σ - σ₀) < n * (σ / S) / (σ / S - σ₀) := by
  have hS0 : 0 < S := by linarith
  have h1 : σ₀ < σ := lt_of_le_of_lt (by nlinarith) hσ
  have hσ0 : 0 < σ := h₀.trans h1
  have h2 : 0 < σ / S - σ₀ := by rw [sub_pos, lt_div_iff₀ hS0]; linarith
  rw [div_lt_div_iff₀ (by linarith) h2]
  have h3 : σ / S < σ := div_lt_self hσ0 hS
  nlinarith [mul_pos (mul_pos hn h₀) (sub_pos.2 h3)]

/-- **Stronger heat, decreasing exponent.** The curve `g` is the curve `f` with a factor on
strength, whose logarithm is `m ≥ 0`. If the exponent of `f` does not increase with stress
between `a - m` and `b`, the exponent of `g` at equal stress is not smaller. -/
theorem strongerNotSmaller {f g : ℝ → ℝ} {a b m x : ℝ} (hm : 0 ≤ m)
    (shift : ∀ y ∈ Ioo a b, g y = f (y - m)) (anti : AntitoneOn (deriv f) (Ioo (a - m) b))
    (hx : x ∈ Ioo a b) : deriv f x ≤ deriv g x := by
  have near : g =ᶠ[nhds x] fun y => f (y - m) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) shift
  rw [near.deriv_eq, deriv_comp_sub_const]
  exact anti ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hx.1], hx.2⟩ (by linarith)

/-- **Conditions that contradict each other.** From `1 < x` and `x < 0` every statement follows. -/
theorem contradiction {x : ℝ} (h₁ : 1 < x) (h₂ : x < 0) (statement : Prop) : statement := by
  linarith

end Foundations
