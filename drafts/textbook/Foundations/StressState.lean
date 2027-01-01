module

public import Mathlib

/-!
# Creep law for a general state of stress

The deviatoric stress, the equivalent stress of von Mises, the creep rate and the density of the
creep power for a stress with six components.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Definition.** Deviatoric stress: the stress without its mean normal part. -/
def deviator (s : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  s - (s.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- **Definition.** Equivalent stress of von Mises. -/
def mises (s : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  √(3 / 2 * ∑ i, ∑ j, deviator s i j ^ 2)

/-- **Definition.** Creep rate for a general state of stress. -/
def creepRate (A n : ℝ) (s : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (3 / 2 * A * mises s ^ (n - 1)) • deviator s

/-- The deviatoric part of a multiple of a stress. -/
lemma deviator_smul (c : ℝ) (s : Matrix (Fin 3) (Fin 3) ℝ) :
    deviator (c • s) = c • deviator s := by
  simp only [deviator, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul]
  congr 2; ring

/-- The equivalent stress of a multiple of a stress. -/
lemma mises_smul {c : ℝ} (hc : 0 ≤ c) (s : Matrix (Fin 3) (Fin 3) ℝ) :
    mises (c • s) = c * mises s := by
  have h : 3 / 2 * ∑ i, ∑ j, deviator (c • s) i j ^ 2 =
      c ^ 2 * (3 / 2 * ∑ i, ∑ j, deviator s i j ^ 2) := by
    rw [deviator_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [mises, h, sqrt_mul (sq_nonneg c), sqrt_sq hc, mises]

/-- **Power of the creep law.** If every component of the stress is multiplied by `c > 0`, every
component of the creep rate is multiplied by `c ^ n`. -/
theorem creepRate_smul (A n : ℝ) {c : ℝ} (hc : 0 < c) (s : Matrix (Fin 3) (Fin 3) ℝ) :
    creepRate A n (c • s) = c ^ n • creepRate A n s := by
  rw [creepRate, creepRate, mises_smul hc.le, deviator_smul, smul_smul, smul_smul,
    mul_rpow hc.le (by exact sqrt_nonneg _)]
  congr 1
  rw [rpow_sub_one hc.ne']; field_simp

/-- **Tensile test.** In tension with the stress `σ > 0` the law gives the Norton law `A σ ^ n`. -/
theorem creepRate_tension (A n : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    creepRate A n !![σ, 0, 0; 0, 0, 0; 0, 0, 0] 0 0 = A * σ ^ n := by
  have hm : mises !![σ, 0, 0; 0, 0, 0; 0, 0, 0] = σ := by
    rw [mises, sqrt_eq_iff_mul_self_eq_of_pos hσ]
    simp [deviator, Fin.sum_univ_three, Matrix.trace_fin_three]; ring
  rw [creepRate, hm]
  simp [deviator, Matrix.trace_fin_three, rpow_sub_one hσ.ne']
  field_simp
  ring

/-- **Density of the creep power.** For `0 < τ`, the stress `τ ^ (1 / n) s` belongs to the
strain rate `τ` times that of `s`. The work of the stress on the strain rate, added up while the
strain rate grows in proportion from zero to that of `s`, is `n / (n + 1)` times the product of
stress and creep rate. -/
theorem powerDensity (A : ℝ) {n : ℝ} (hn : 0 < n) (s : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ τ : ℝ, 0 < τ → creepRate A n (τ ^ (1 / n) • s) = τ • creepRate A n s) ∧
    ∫ τ in (0 : ℝ)..1, ∑ i, ∑ j, (τ ^ (1 / n) • s) i j * creepRate A n s i j =
      n / (n + 1) * ∑ i, ∑ j, s i j * creepRate A n s i j := by
  constructor
  · intro τ hτ
    rw [creepRate_smul A n (by positivity), ← rpow_mul hτ.le, one_div_mul_cancel hn.ne', rpow_one]
  · have h : ∀ τ : ℝ, ∑ i, ∑ j, (τ ^ (1 / n) • s) i j * creepRate A n s i j =
        τ ^ (1 / n) * ∑ i, ∑ j, s i j * creepRate A n s i j := fun τ => by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    simp_rw [h]
    have h1 : (0 : ℝ) < 1 / n := by positivity
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith)),
      zero_rpow (by linarith), one_rpow]
    field_simp; ring

/-- **Definition.** Density of the creep power that belongs to the stress `s` and its creep
rate. -/
def density (A n : ℝ) (s : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  n / (n + 1) * ∑ i, ∑ j, s i j * creepRate A n s i j

/-- The normal components of the deviatoric stress have the sum 0. -/
lemma deviator_trace (s : Matrix (Fin 3) (Fin 3) ℝ) :
    deviator s 0 0 + deviator s 1 1 + deviator s 2 2 = 0 := by
  simp [deviator, Matrix.trace_fin_three]; ring

/-- The sum of the squares of the deviatoric components, from the equivalent stress. -/
lemma mises_sq (s : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i, ∑ j, deviator s i j ^ 2 = 2 / 3 * mises s ^ 2 := by
  rw [mises, sq_sqrt (by positivity)]; ring

/-- The product of a stress and a deviator is that of the two deviators. -/
lemma work_deviator (s d : Matrix (Fin 3) (Fin 3) ℝ) (hd : d 0 0 + d 1 1 + d 2 2 = 0) :
    ∑ i, ∑ j, s i j * d i j = ∑ i, ∑ j, deviator s i j * d i j := by
  simp [deviator, Fin.sum_univ_three, Matrix.trace_fin_three]
  linear_combination (s 0 0 + s 1 1 + s 2 2) / 3 * hd

/-- The density of the creep power from the equivalent stress. -/
lemma density_eq (A n : ℝ) {s : Matrix (Fin 3) (Fin 3) ℝ} (hs : 0 ≤ mises s) (hn : 0 < n) :
    density A n s = n / (n + 1) * A * mises s ^ (n + 1) := by
  have h : ∑ i, ∑ j, s i j * creepRate A n s i j = A * mises s ^ (n + 1) := by
    have h1 := work_deviator s (deviator s) (deviator_trace s)
    have h2 : ∑ i, ∑ j, s i j * creepRate A n s i j =
        3 / 2 * A * mises s ^ (n - 1) * ∑ i, ∑ j, s i j * deviator s i j := by
      simp only [creepRate, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : ∑ i, ∑ j, deviator s i j * deviator s i j = 2 / 3 * mises s ^ 2 := by
      rw [← mises_sq]; simp only [sq]
    rw [h2, h1, h3]
    rcases hs.eq_or_lt with h0 | h0
    · simp [← h0, zero_rpow (show n + 1 ≠ 0 by linarith)]
    · rw [show n + 1 = n - 1 + 2 by ring, rpow_add h0, rpow_two]; ring
  rw [density, h]; ring

end Foundations
