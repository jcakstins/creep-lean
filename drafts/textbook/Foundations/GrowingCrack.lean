module

public import Mathlib
public import Foundations.StressState

/-!
# Field at a growing crack

The rate of change at a fixed point, the exponent of the stress near the moving tip, and the
distance at which the fields of the stationary and of the growing crack have equal stress.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Rate of change at a fixed point.** The field moves with the tip at the speed `v`. At a
point with the fixed position `X` the stress `σ (X - v t)` changes at the rate `-v` times the
slope of the field. -/
theorem fixedPoint {σ : ℝ → ℝ} {d t v X : ℝ} (field : HasDerivAt σ d (X - v * t)) :
    HasDerivAt (fun t => σ (X - v * t)) (-v * d) t := by
  have h := field.comp t (((hasDerivAt_id' t).const_mul v).const_sub X)
  rwa [show d * -(v * 1) = -v * d by ring] at h

/-- **Slope of a power of the distance.** If a stress component `σ (x, y)` is multiplied by
`c ^ (-p)` when both coordinates are multiplied by `c > 0`, its derivative with respect to `x` is
multiplied by `c ^ (-p - 1)`. -/
theorem slopeOfField {σ : ℝ → ℝ → ℝ} {c p : ℝ} (hc : 0 < c)
    (field : ∀ x y, σ (c * x) (c * y) = c ^ (-p) * σ x y) (x y : ℝ) :
    deriv (fun x => σ x (c * y)) (c * x) = c ^ (-p - 1) * deriv (fun x => σ x y) x := by
  have h1 : deriv (fun x => σ (c * x) (c * y)) x = c * deriv (fun x => σ x (c * y)) (c * x) := by
    simpa using deriv_comp_mul_left c (fun x => σ x (c * y)) x
  have h2 : deriv (fun x => σ (c * x) (c * y)) x = c ^ (-p) * deriv (fun x => σ x y) x := by
    simp_rw [field]; exact deriv_const_mul_field _
  rw [rpow_sub_one hc.ne']
  field_simp; linarith

/-- **Powers of the distance near a growing tip.** Every stress component is multiplied by
`r ^ (-p)` when both coordinates are multiplied by `r > 0`. The elastic strain is a sum of the
stress components with constant coefficients `b`, and by `fixedPoint` its rate is `-v` times its
slope. At the point `(r x, r y)` this rate is `r ^ (-p - 1)` times its value at `(x, y)`, the creep
rate is `r ^ (-n p)` times its value there, and the square of the equivalent stress, divided by `E`
and multiplied by `r`, is `r ^ (1 - 2 p)` times `σ² / E` there. -/
theorem growingPowers {σ : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ} {r p : ℝ} (hr : 0 < r)
    (field : ∀ x y, σ (r * x) (r * y) = r ^ (-p) • σ x y) (b : Matrix (Fin 3) (Fin 3) ℝ)
    (A E n v x y : ℝ) :
    -v * deriv (fun x => ∑ i, ∑ j, b i j * σ x (r * y) i j) (r * x) =
      r ^ (-p - 1) * (-v * deriv (fun x => ∑ i, ∑ j, b i j * σ x y i j) x) ∧
    creepRate A n (σ (r * x) (r * y)) = r ^ (-(n * p)) • creepRate A n (σ x y) ∧
    mises (σ (r * x) (r * y)) ^ 2 / E * r = r ^ (1 - 2 * p) * (mises (σ x y) ^ 2 / E) := by
  have h : 0 < r ^ (-p) := rpow_pos_of_pos hr _
  refine ⟨?_, ?_, ?_⟩
  · rw [slopeOfField (σ := fun x y => ∑ i, ∑ j, b i j * σ x y i j) hr (fun x y => ?_) x y]
    · ring
    · simp only [field, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [field, creepRate_smul A n h, ← rpow_mul hr.le]; congr 2; ring
  · have e : r ^ (1 - 2 * p) = (r ^ (-p)) ^ 2 * r := by
      rw [← rpow_natCast, ← rpow_mul hr.le, ← rpow_add_one hr.ne']; congr 1; push_cast; ring
    rw [field, mises_smul h.le, e]; ring

/-- **Exponent of the field at a growing tip.** Near the tip the elastic strain rate is
`e r ^ (-p - 1)`, the creep rate `c r ^ (-n p)` and the elastic energy `w (r ^ (-p))² r`, with
positive numbers `e`, `c`, `w`. If the elastic energy stays bounded, if `p = 1 / 2` where the creep
rate becomes negligible at the tip, and if `p = 1 / (n + 1)` where the elastic strain rate becomes
negligible, then `p = 1 / (n - 1)` for `n > 3` and `p = 1 / 2` for `n < 3`. -/
theorem growingExponent {c e n p w : ℝ} (hc : 0 < c) (he : 0 < e) (hw : 0 < w) (hn : 1 < n)
    (elastic : Tendsto (fun r => c * r ^ (-(n * p)) / (e * r ^ (-p - 1))) (𝓝[>] 0) (𝓝 0) →
      p = 1 / 2)
    (creep : Tendsto (fun r => c * r ^ (-(n * p)) / (e * r ^ (-p - 1))) (𝓝[>] 0) atTop →
      p = 1 / (n + 1))
    (energy : ∃ M, ∀ᶠ r in 𝓝[>] (0 : ℝ), w * (r ^ (-p)) ^ 2 * r ≤ M) :
    (3 < n → p = 1 / (n - 1)) ∧ (n < 3 → p = 1 / 2) := by
  have zero : ∀ {a : ℝ}, 0 < a → Tendsto (fun r : ℝ => r ^ a) (𝓝[>] 0) (𝓝 0) := fun {a} ha => by
    have := (continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [zero_rpow ha.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ratio : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c / e * r ^ (p + 1 - n * p) = c * r ^ (-(n * p)) / (e * r ^ (-p - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [mul_div_mul_comm, ← rpow_sub hr]; congr 2; ring
  have upper : p ≤ 1 / 2 := by
    by_contra hp
    push Not at hp
    obtain ⟨M, hM⟩ := energy
    have h1 : Tendsto (fun r : ℝ => w * r ^ (1 - 2 * p)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop hw
    obtain ⟨r, h2, h3, hr⟩ :=
      ((h1.eventually_gt_atTop M).and (hM.and self_mem_nhdsWithin)).exists
    have hr : 0 < r := hr
    have h4 : (r ^ (-p)) ^ 2 * r = r ^ (1 - 2 * p) := by
      rw [← rpow_natCast, ← rpow_mul hr.le, ← rpow_add_one hr.ne']; congr 1; push_cast; ring
    rw [mul_assoc, h4] at h3; linarith
  have pos : 0 < n - 1 := by linarith
  rcases lt_trichotomy (n * p) (p + 1) with h | h | h
  · have h1 : p = 1 / 2 := elastic <| by
      refine Tendsto.congr' ratio ?_
      simpa using (zero (show 0 < p + 1 - n * p by linarith)).const_mul (c / e)
    refine ⟨fun h3 => ?_, fun _ => h1⟩
    rw [h1] at h; linarith
  · have h1 : p = 1 / (n - 1) := by rw [eq_div_iff pos.ne']; linarith
    refine ⟨fun _ => h1, fun h3 => ?_⟩
    rw [h1, div_le_div_iff₀ pos two_pos] at upper; linarith
  · exfalso
    have h1 : p = 1 / (n + 1) := creep <| by
      refine Tendsto.congr' ratio ?_
      exact (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop (by positivity)
    have h2 : p * (n + 1) = 1 := by rw [h1]; field_simp
    have h3 : 0 < p := by rw [h1]; positivity
    linarith

/-- **Stress near the growing tip.** If the elastic strain rate `v s / (E r)` and the creep rate
`A s ^ n` are equal, the stress is `(v / (E A r)) ^ (1 / (n - 1))`. -/
theorem growingStress {A E n r s v : ℝ} (hA : 0 < A) (hE : 0 < E) (hn : 1 < n) (hr : 0 < r)
    (hs : 0 < s) (balance : v / E * (s / r) = A * s ^ n) :
    s = (v / (E * A * r)) ^ (1 / (n - 1)) := by
  have h1 : 0 < n - 1 := by linarith
  have h : s ^ (n - 1) = v / (E * A * r) := by
    rw [rpow_sub_one hs.ne', div_eq_div_iff hs.ne' (by positivity)]
    field_simp at balance; linarith
  rw [← h, ← rpow_mul hs.le, mul_one_div_cancel h1.ne', rpow_one]

/-- **Energy near the growing tip.** For `n > 3` and the stress `h r ^ (-1 / (n - 1))` the
product of the square of the stress and the distance is `h² r ^ ((n - 3) / (n - 1))` and tends
to zero. -/
theorem growingEnergy {h n : ℝ} (hn : 3 < n) :
    (∀ r > 0, (h * r ^ (-(1 / (n - 1)))) ^ 2 * r = h ^ 2 * r ^ ((n - 3) / (n - 1))) ∧
    Tendsto (fun r => (h * r ^ (-(1 / (n - 1)))) ^ 2 * r) (𝓝[>] 0) (𝓝 0) := by
  have h1 : 0 < n - 1 := by linarith
  have e : ∀ r > 0, (h * r ^ (-(1 / (n - 1)))) ^ 2 * r = h ^ 2 * r ^ ((n - 3) / (n - 1)) := by
    intro r hr
    rw [mul_pow, mul_assoc, ← rpow_natCast (r ^ _), ← rpow_mul hr.le, ← rpow_add_one hr.ne']
    congr 2; push_cast; field_simp; ring
  refine ⟨e, ?_⟩
  have h2 : 0 < (n - 3) / (n - 1) := div_pos (by linarith) h1
  have := (continuousAt_rpow_const 0 _ (Or.inr h2.le)).tendsto
  rw [zero_rpow h2.ne'] at this
  have h3 : Tendsto (fun r : ℝ => r ^ ((n - 3) / (n - 1))) (𝓝[>] 0) (𝓝 0) :=
    this.mono_left nhdsWithin_le_nhds
  have h4 := h3.const_mul (h ^ 2)
  rw [mul_zero] at h4
  exact h4.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr => (e r hr).symm)

/-- **Distance at which two fields have equal stress.** The first stress is
`(C / (A r)) ^ (1 / (n + 1))`, the second `k (v / (E A r)) ^ (1 / (n - 1))` with a numerical factor
`k`. They are equal at `r = k ^ ((n² - 1) / 2) (1 / A) (v / E) ^ ((n + 1) / 2) C ^ (-(n - 1) /
2)`. -/
theorem equalStress {A C E k n r v : ℝ} (hA : 0 < A) (hC : 0 < C) (hE : 0 < E) (hk : 0 < k)
    (hn : 1 < n) (hr : 0 < r) (hv : 0 < v)
    (equal : (C / (A * r)) ^ (1 / (n + 1)) = k * (v / (E * A * r)) ^ (1 / (n - 1))) :
    r = k ^ ((n ^ 2 - 1) / 2) * (1 / A * (v / E) ^ ((n + 1) / 2) * C ^ (-((n - 1) / 2))) := by
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n + 1 := by linarith
  have l := congrArg log equal
  rw [log_mul hk.ne' (by positivity), log_rpow (by positivity), log_rpow (by positivity),
    log_div hC.ne' (by positivity), log_div hv.ne' (by positivity), log_mul hA.ne' hr.ne',
    log_mul (by positivity) hr.ne', log_mul hE.ne' hA.ne'] at l
  refine log_injOn_pos (mem_Ioi.2 hr) (mem_Ioi.2 (by positivity)) ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hk, log_rpow (by positivity), log_rpow hC,
    log_div one_ne_zero hA.ne', log_div hv.ne' hE.ne', log_one]
  field_simp at l
  linarith

end Foundations
