module

public import Mathlib

/-!
# Varying load and hindered contraction

The sum of life fractions of a body under loads that change in proportion, with and without
redistribution of the stresses, and the equivalent stress under hindered contraction.
-/

open Set Real Filter
open scoped Topology

@[expose] public noncomputable section

namespace OpenNotes

/-- **Creep power under a proportional load.** The creep power `W` of a stress field is homogeneous
of the degree `n + 1`. If all loads are multiplied by `l > 0`, the fields in equilibrium are
multiplied by `l`, and the least creep power by `l^(n+1)`. -/
theorem powerOfLoad {V : Type*} [AddCommGroup V] [Module ℝ V] {W : V → ℝ} {n l : ℝ} (hl : 0 < l)
    (hom : ∀ σ, W (l • σ) = l ^ (n + 1) * W σ) (fields : Set V) :
    sInf (W '' ((fun σ => l • σ) '' fields)) = l ^ (n + 1) * sInf (W '' fields) := by
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (by positivity : 0 ≤ l ^ (n + 1))]
  congr 1
  ext w
  simp only [mem_image, mem_smul_set, exists_exists_and_eq_and, hom, smul_eq_mul]

/-- **Factor of the growth law.** `c` is the `C*` at the reference load and `l^(n+1) c` that at the
load factor `l`. The growth law `D C*^q` then has the factor `l^((n+1) q)` in front of its value at
the reference load. -/
theorem loadFactor {D c l n q : ℝ} (hl : 0 < l) (hc : 0 ≤ c) :
    D * (l ^ (n + 1) * c) ^ q = D * (l ^ ((n + 1) * q) * c ^ q) := by
  rw [mul_rpow (by positivity) hc, ← rpow_mul hl.le]

/-- **Sum of life fractions.** The load factor is `l i` during the time `t i`. `s` is the least time
at the reference load, and `s/l^j` that at the load factor `l`. If the sum of `l^j t` is at least
`s`, the sum of the life fractions is at least 1. -/
theorem lifeFractions {k : ℕ} {l t : ℕ → ℝ} {s j : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < l i)
    (bound : s ≤ ∑ i ∈ Finset.range k, l i ^ j * t i) :
    1 ≤ ∑ i ∈ Finset.range k, t i / (s / l i ^ j) := by
  have e : ∑ i ∈ Finset.range k, t i / (s / l i ^ j) =
      (∑ i ∈ Finset.range k, l i ^ j * t i) / s := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := rpow_pos_of_pos (hl i) j
    field_simp
  rw [e, le_div_iff₀ hs, one_mul]; exact bound

/-- **Redistribution after a change of the load.** With the redistribution time `τ` the growth law
for early creep gives in the time `t` the growth of steady creep in the time
`((τ + t)^μ - τ^μ)^(1/μ)` (`CrackLife.Transient.tip_int`). This is at most `t + τ`. -/
theorem blockTime {μ τ t : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    ((τ + t) ^ μ - τ ^ μ) ^ (1 / μ) ≤ t + τ := by
  have a : τ ^ μ ≤ (τ + t) ^ μ := rpow_le_rpow hτ (by linarith) hμ.le
  have b : 0 ≤ τ ^ μ := by positivity
  calc
    ((τ + t) ^ μ - τ ^ μ) ^ (1 / μ) ≤ ((τ + t) ^ μ) ^ (1 / μ) :=
      rpow_le_rpow (by linarith) (by linarith) (by positivity)
    _ = t + τ := by rw [← rpow_mul (by linarith), mul_one_div_cancel hμ.ne', rpow_one, add_comm]

/-- **Blocks of constant load with redistribution.** The load factor is `l i` between the times
`a i` and `a (i+1)`. The integral of the factor `g` of the growth law over this block is `l^j` times
the value of `blockTime`. If the integral of `g` over all blocks is at least the least time `s` at
the reference load, the life fractions with the times `t + τ` have at least the sum 1. -/
theorem loadBlocks {k : ℕ} {a l τ : ℕ → ℝ} {g : ℝ → ℝ} {s j μ : ℝ} (hs : 0 < s) (hμ : 0 < μ)
    (hl : ∀ i, 0 < l i) (hτ : ∀ i, 0 ≤ τ i) (start : a 0 = 0) (order : ∀ i < k, a i ≤ a (i + 1))
    (int : ∀ i < k, IntervalIntegrable g MeasureTheory.volume (a i) (a (i + 1)))
    (block : ∀ i < k, ∫ t in (a i)..(a (i + 1)), g t
      = l i ^ j * ((τ i + (a (i + 1) - a i)) ^ μ - τ i ^ μ) ^ (1 / μ))
    (bound : s ≤ ∫ t in (0 : ℝ)..(a k), g t) :
    1 ≤ ∑ i ∈ Finset.range k, (a (i + 1) - a i + τ i) / (s / l i ^ j) := by
  rw [← start, ← intervalIntegral.sum_integral_adjacent_intervals int] at bound
  refine lifeFractions (t := fun i => a (i + 1) - a i + τ i) hs hl
    (bound.trans (Finset.sum_le_sum fun i hi => ?_))
  have hi := Finset.mem_range.1 hi
  rw [block i hi]
  exact mul_le_mul_of_nonneg_left (blockTime hμ (hτ i) (by linarith [order i hi]))
    (rpow_pos_of_pos (hl i) j).le

/-- **Traction without a stress intensity factor.** On the rim `0 ≤ θ ≤ π` of the half disc both
parts of the traction `2 sin (3θ/2) + 3/2 sin (5θ/2)` are orthogonal to `sin (θ/2)`. -/
theorem noSingularStress : ∫ θ in (0 : ℝ)..π, sin (3 * θ / 2) * sin (θ / 2) = 0 ∧
    ∫ θ in (0 : ℝ)..π, sin (5 * θ / 2) * sin (θ / 2) = 0 := by
  have d (k : ℝ) (hk : k ≠ 0) (θ : ℝ) : HasDerivAt (fun θ => sin (k * θ) / k) (cos (k * θ)) θ := by
    have := (((hasDerivAt_id' θ).const_mul k).sin).div_const k
    exact this.congr_deriv (by field_simp)
  have part (m : ℕ) (hm : 0 < m) :
      ∫ θ in (0 : ℝ)..π, sin ((2 * m + 1) * θ / 2) * sin (θ / 2) = 0 := by
    have hm : (0 : ℝ) < m := by exact_mod_cast hm
    have e (θ : ℝ) : sin ((2 * m + 1) * θ / 2) * sin (θ / 2) =
        cos (m * θ) / 2 - cos ((m + 1) * θ) / 2 := by
      have a := cos_sub ((2 * m + 1) * θ / 2) (θ / 2)
      have b := cos_add ((2 * m + 1) * θ / 2) (θ / 2)
      rw [show (2 * m + 1) * θ / 2 - θ / 2 = m * θ by ring] at a
      rw [show (2 * m + 1) * θ / 2 + θ / 2 = (m + 1) * θ by ring] at b
      rw [a, b]; ring
    simp only [e]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ : ℝ =>
      sin (m * θ) / m / 2 - sin ((m + 1) * θ) / (m + 1) / 2)
      (fun θ _ => ((d m hm.ne' θ).div_const 2).sub ((d (m + 1) (by positivity) θ).div_const 2))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have a := sin_nat_mul_pi m
    have b := sin_nat_mul_pi (m + 1)
    push_cast at b
    simp [a, b]
  constructor
  · have h := part 1 one_pos
    rwa [show (2 * (1 : ℕ) + 1 : ℝ) = 3 by norm_num] at h
  · have h := part 2 two_pos
    rwa [show (2 * (2 : ℕ) + 1 : ℝ) = 5 by norm_num] at h

/-- **Hindered contraction.** Under the tension `σ` with no strain in one transverse direction, the
stress in this direction is `σ/2` at constant volume, and the equivalent stress is `√3/2 σ`. -/
theorem hindered {σ : ℝ} (hσ : 0 ≤ σ) : σ / 2 - (σ + σ / 2 + 0) / 3 = 0 ∧
    √(((σ - σ / 2) ^ 2 + (σ / 2 - 0) ^ 2 + (0 - σ) ^ 2) / 2) = √3 / 2 * σ := by
  constructor
  · ring
  · rw [show ((σ - σ / 2) ^ 2 + (σ / 2 - 0) ^ 2 + (0 - σ) ^ 2) / 2 = 3 * (σ / 2) ^ 2 by ring,
      sqrt_mul (by norm_num), sqrt_sq (by positivity)]
    ring

end OpenNotes
