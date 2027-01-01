module

public import CreepExponent.Zoom

/-!
# The balance of the exponents

Theorems 1 to 4 of `README.md`: the exponent of the stress, the exponents of the fixed lengths and
those of the fixed strengths have a fixed sum.
-/

open MeasureTheory Set Filter Topology

@[expose] public noncomputable section

namespace CreepExponent

variable {E Ω ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Ω]

/-- **Theorem 1.** `c` times the stress does the same as lengths `c` times as long and strengths `c`
times as low, apart from the factor `c ^ (m + 2)`. -/
theorem trade {A : Law E Ω ι κ} {m c σ r r' : ℝ} {l : ι → ℝ} {p : κ → ℝ} (hA : A.Covariant m)
    (hc : 0 < c) (h : BulkRate A (c * σ) l p r)
    (h' : BulkRate A σ (fun i => c * l i) (fun k => p k / c) r') : r = c ^ (m + 2) * r' := by
  refine h.unique ?_
  have := h'.zoom hA hc
  simpa [mul_div_cancel_left₀ _ hc.ne', mul_div_cancel₀ _ hc.ne'] using this

/-- **Theorem 2.** Without fixed lengths and strengths the stress exponent is `m + 2`. It is enough
that the creep rate does not depend on them. -/
theorem natural {A : Law E Ω ι κ} {m : ℝ} (hA : A.Covariant m) {R : ℝ → ℝ}
    (h : ∀ σ > 0, ∀ l : ι → ℝ, ∀ p : κ → ℝ, (∀ i, 0 < l i) → (∀ k, 0 < p k) →
      BulkRate A σ l p (R σ)) {σ : ℝ} (hσ : 0 < σ) : R σ = R 1 * σ ^ (m + 2) := by
  have h1 := h σ hσ (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
  have h2 := h 1 one_pos (fun _ => σ * 1) (fun _ => 1 / σ) (fun _ => by positivity)
    (fun _ => by positivity)
  rw [← mul_one σ] at h1
  have := trade hA hσ h1 h2
  rw [mul_one] at this
  rw [this, mul_comm]

/-- **Theorem 3.** If `c` times the stress makes creep `c ^ n` times as fast, then lengths `c` times
as long and strengths `c` times as low make it `c ^ (n - (m + 2))` times as fast at the same
stress. -/
theorem structure_pays {A : Law E Ω ι κ} {m n c σ r r' : ℝ} {l : ι → ℝ} {p : κ → ℝ}
    (hA : A.Covariant m) (hc : 0 < c) (h : BulkRate A (c * σ) l p (c ^ n * r))
    (h' : BulkRate A σ (fun i => c * l i) (fun k => p k / c) r') :
    r' = c ^ (n - (m + 2)) * r := by
  have := trade hA hc h h'
  have hp := Real.rpow_pos_of_pos hc (m + 2)
  rw [Real.rpow_sub hc, div_mul_eq_mul_div, this]
  field_simp

/-- The logarithm of the creep rate as a function of the logarithms of the stress, the lengths and
the strengths. Its partial derivatives are the exponents that a creep test measures. -/
def logRate (R : ℝ → (ι → ℝ) → (κ → ℝ) → ℝ) (z : ℝ × (ι → ℝ) × (κ → ℝ)) : ℝ :=
  Real.log (R (Real.exp z.1) (fun i => Real.exp (z.2.1 i)) fun k => Real.exp (z.2.2 k))

/-- **Theorem 4, the sum rule.** The stress exponent, plus the exponents of all strengths, minus the
exponents of all lengths, is `m + 2`. The creep rate has to exist and to be positive near `z` only.
-/
theorem sum_rule [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A : Law E Ω ι κ}
    {m : ℝ} (hA : A.Covariant m) {R : ℝ → (ι → ℝ) → (κ → ℝ) → ℝ}
    {z : ℝ × (ι → ℝ) × (κ → ℝ)}
    (h : ∀ᶠ y : ℝ × (ι → ℝ) × (κ → ℝ) in 𝓝 z,
      BulkRate A (Real.exp y.1) (fun i => Real.exp (y.2.1 i)) (fun k => Real.exp (y.2.2 k))
        (R (Real.exp y.1) (fun i => Real.exp (y.2.1 i)) fun k => Real.exp (y.2.2 k)) ∧
      0 < R (Real.exp y.1) (fun i => Real.exp (y.2.1 i)) fun k => Real.exp (y.2.2 k))
    {D : ℝ × (ι → ℝ) × (κ → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt (logRate R) D z) :
    D (1, 0, 0) + ∑ k, D (0, 0, Pi.single k 1) - ∑ i, D (0, Pi.single i 1, 0) = m + 2 := by
  let w : ℝ × (ι → ℝ) × (κ → ℝ) := (1, fun _ => -1, fun _ => 1)
  have hc0 : Tendsto (fun s : ℝ => z + s • w) (𝓝 0) (𝓝 z) := by
    have : Continuous (fun s : ℝ => z + s • w) := by fun_prop
    simpa using this.tendsto 0
  have along : ∀ᶠ s : ℝ in 𝓝 0, logRate R (z + s • w) = logRate R z + (m + 2) * s := by
    filter_upwards [hc0.eventually h] with s h1
    have hs := Real.exp_pos s
    have h0 := h.self_of_nhds
    have h2 := h0.1.zoom hA hs
    have e : R (Real.exp (z + s • w).1) (fun i => Real.exp ((z + s • w).2.1 i))
        (fun k => Real.exp ((z + s • w).2.2 k)) = Real.exp s ^ (m + 2) *
        R (Real.exp z.1) (fun i => Real.exp (z.2.1 i)) fun k => Real.exp (z.2.2 k) := by
      refine h1.1.unique ?_
      convert h2 using 1
      · simp [w, Real.exp_add, mul_comm]
      · funext i; simp [w, ← sub_eq_add_neg, Real.exp_sub]
      · funext k; simp [w, Real.exp_add, mul_comm]
    rw [logRate, e, Real.log_mul (Real.rpow_pos_of_pos hs _).ne' h0.2.ne', Real.log_rpow hs,
      Real.log_exp, logRate]
    ring
  have hline : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hD' : HasFDerivAt (logRate R) D (z + (0 : ℝ) • w) := by simpa using hD
  have d1 := hD'.comp_hasDerivAt (0 : ℝ) hline
  have d2 : HasDerivAt (fun s : ℝ => logRate R (z + s • w)) (m + 2) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (m + 2)).const_add (logRate R z)
    simp only [mul_one, id] at this
    exact this.congr_of_eventuallyEq along
  have hw : w = (1, 0, 0) + ∑ k, ((0, 0, Pi.single k 1) : ℝ × (ι → ℝ) × (κ → ℝ))
      - ∑ i, ((0, Pi.single i 1, 0) : ℝ × (ι → ℝ) × (κ → ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [w, Prod.fst_sum]
    · funext j; simp [w, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · funext j; simp [w, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [← map_sum, ← map_sum, ← map_add, ← map_sub, ← hw]
  exact d1.unique d2

end CreepExponent
