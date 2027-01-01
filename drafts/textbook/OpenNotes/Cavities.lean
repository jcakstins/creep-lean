module

public import Mathlib

/-!
# Rupture by cavities

The area of cavities that form and grow during a test, and the activation energy of the life that
follows from the energies of both processes.
-/

open Set Real Filter
open scoped Topology

@[expose] public noncomputable section

namespace OpenNotes

/-- Cavities form at the constant rate `N` and each has the area `(B w)^p` at the age `w`. The area
of all cavities at the time `t` is `N B^p t^(1+p)/(1+p)`. -/
theorem cavityArea {N B p t : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, N * (B * (t - u)) ^ p = N * B ^ p * t ^ (1 + p) / (1 + p) := by
  have p1 : p + 1 ≠ 0 := by positivity
  calc ∫ u in (0 : ℝ)..t, N * (B * (t - u)) ^ p = ∫ u in (0 : ℝ)..t, N * B ^ p * (t - u) ^ p := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le ht] at hu
        show N * (B * (t - u)) ^ p = N * B ^ p * (t - u) ^ p
        rw [mul_rpow hB (by linarith [hu.2]), mul_assoc]
    _ = N * B ^ p * ∫ w in (0 : ℝ)..t, w ^ p := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun w => w ^ p) t]
        simp
    _ = _ := by
        rw [integral_rpow (Or.inl (by linarith)), zero_rpow p1, add_comm p 1]
        ring

/-- **Constant shape.** A cavity of the constant shape `k₂ L²` (area) and `k₃ L³` (volume) with the
length `L`, whose volume is `c w` at the age `w`, has an area that is proportional to `w^(2/3)`. -/
theorem constantShape {k₂ k₃ c L w : ℝ} (h₃ : 0 < k₃) (hc : 0 ≤ c) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (volume : k₃ * L ^ 3 = c * w) : k₂ * L ^ 2 = k₂ * (c / k₃) ^ (2 / 3 : ℝ) * w ^ (2 / 3 : ℝ) := by
  have h : c / k₃ * w = L ^ 3 := by rw [div_mul_eq_mul_div, ← volume]; field_simp
  rw [mul_assoc, ← mul_rpow (by positivity) hw, h, ← rpow_natCast L 3, ← rpow_mul hL,
    ← rpow_natCast L 2]
  norm_num

/-- **Activation energy of rupture by cavities.** At one ratio of stress to strength, cavities form
at the rate `c₁ D₁(T)` and grow with the factor `c₂ D₂(T)`. Rupture at a given area `a` means that
`c₁ D₁ (c₂ D₂)^p tr^(1+p)/(1+p) = a`. The activation energy of the reciprocal life is then the mean
of `Q₁` and `Q₂` with the weights `1` and `p`. -/
theorem cavityEnergy {D₁ D₂ tr : ℝ → ℝ} {c₁ c₂ a p Rg T Q₁ Q₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hp : 0 ≤ p) (pos₁ : ∀ T, 0 < D₁ T) (pos₂ : ∀ T, 0 < D₂ T) (pos : ∀ T, 0 < tr T)
    (rupture : ∀ T, c₁ * D₁ T * (c₂ * D₂ T) ^ p * tr T ^ (1 + p) / (1 + p) = a)
    (h₁ : HasDerivAt (fun T => log (D₁ T)) (Q₁ / (Rg * T ^ 2)) T)
    (h₂ : HasDerivAt (fun T => log (D₂ T)) (Q₂ / (Rg * T ^ 2)) T) :
    HasDerivAt (fun T => log (1 / tr T)) ((Q₁ + p * Q₂) / (1 + p) / (Rg * T ^ 2)) T := by
  have p1 : 0 < 1 + p := by positivity
  have e (T : ℝ) : log (1 / tr T) =
      (log c₁ + log (D₁ T) + p * (log c₂ + log (D₂ T)) - log (a * (1 + p))) / (1 + p) := by
    have h : a * (1 + p) = c₁ * D₁ T * (c₂ * D₂ T) ^ p * tr T ^ (1 + p) := by
      rw [← rupture T]
      field_simp
    have q₁ := pos₁ T
    have q₂ := pos₂ T
    have q := pos T
    rw [h, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_rpow q, log_rpow (by positivity), log_mul hc₁.ne' q₁.ne', log_mul hc₂.ne' q₂.ne',
      one_div, log_inv]
    field_simp
    ring
  rw [show (fun T => log (1 / tr T)) = _ from funext e]
  have d := ((h₁.const_add (log c₁)).add ((h₂.const_add (log c₂)).const_mul p)).sub_const
    (log (a * (1 + p)))
  exact (d.div_const (1 + p)).congr_deriv (by ring)

/-- The growth energy that belongs to measured `Q₁` and `Qt`. -/
theorem growthEnergy {Q₁ Q₂ Qt p : ℝ} (hp : 0 < p) (h : Qt = (Q₁ + p * Q₂) / (1 + p)) :
    Q₂ = Qt - (Q₁ - Qt) / p := by
  rw [h]; field_simp; ring

end OpenNotes
