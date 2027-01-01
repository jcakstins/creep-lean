module

public import CreepExponent.EdgeDislocation

/-!
# Scaling of stress, length and strength

What a scaled copy of an arrangement of dislocations needs: its density, the factor of its time, a
velocity law with `m = 1`, and forces that scale with the stress. A fixed rate, length or time does
not scale.
-/

open Real Set Filter MeasureTheory CreepExponent
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponentNotes

/-- **Density of the scaled copy.** `N` dislocations in a cell with sides `c` times as short. -/
theorem density (N L c : ℝ) : N / (L / c) ^ 2 = c ^ 2 * (N / L ^ 2) := by
  rw [div_pow, div_div_eq_mul_div]; ring

/-- **Factor of the time.** Positions divided by `c` follow a velocity `c^m` times as high only if
the time runs `c^(m+1)` times as fast. -/
theorem timeFactor {c m a v : ℝ} (hc : 0 < c) (hv : v ≠ 0) :
    1 / c * a * v = c ^ m * v ↔ a = c ^ (m + 1) := by
  rw [mul_left_inj' hv, rpow_add hc, rpow_one]
  constructor
  · intro h; rw [← h]; field_simp
  · rintro rfl; field_simp

/-- **Process with a fixed rate** `a` beside a cubic law. The sum does not scale with `c^3`, and its
exponent is below 3. -/
theorem fixedRate {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    (∀ c σ, 0 < c → c ≠ 1 → B * (c * σ) ^ 3 + a ≠ c ^ 3 * (B * σ ^ 3 + a)) ∧
    ∀ x,
      HasDerivAt (fun x => log (B * exp x ^ 3 + a)) (3 * (B * exp x ^ 3) / (B * exp x ^ 3 + a)) x ∧
      3 * (B * exp x ^ 3) / (B * exp x ^ 3 + a) < 3 := by
  refine ⟨fun c σ hc h1 h => ?_, fun x => ?_⟩
  · have : a * (c ^ 3 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact ha.ne' h
    · have h3 : c ^ 3 = 1 := by linarith
      exact h1 ((pow_eq_one_iff_of_nonneg hc.le (by norm_num)).1 h3)
  · have p : 0 < B * exp x ^ 3 := by positivity
    constructor
    · have h := ((((hasDerivAt_exp x).fun_pow 3).const_mul B).add_const a).log (by positivity)
      refine h.congr_deriv ?_
      simp; ring
    · rw [div_lt_iff₀ (by positivity)]; linarith

/-- **Fixed length and fixed time.** The scaled copy needs the length `l/c` and the time
`t/c^(m+1)`. They are the same as before only for `c = 1`. -/
theorem fixedScale {c l t m : ℝ} (hc : 0 < c) (hl : 0 < l) (ht : 0 < t) (hm : m + 1 ≠ 0) :
    (l / c = l ↔ c = 1) ∧ (t / c ^ (m + 1) = t ↔ c = 1) := by
  constructor
  · rw [div_eq_iff hc.ne', eq_comm, mul_eq_left₀ hl.ne']
  · rw [div_eq_iff (rpow_pos_of_pos hc _).ne', eq_comm, mul_eq_left₀ ht.ne']
    have h := rpow_left_inj hc.le zero_le_one hm
    rwa [one_rpow] at h

/-! ### Velocity law with a reduced mobility

The setting, the state and the velocity law are those of the draft `creep-exponent`. `Speed.Power`
is the condition `hV` of its theorem `edges_covariant`. -/

/-- **Definition.** The velocity law of the simulation with one strength. The mobilities `M` of
glide and `C` of climb are divided by `slow` as long as the magnitude of the force does not exceed
`b` times the strength. The further coordinate is the distance of glide. -/
def reduced {Ω ι : Type*} (b M C slow : ℝ) : Speed ℝ Ω ι Unit := fun S _ _ f =>
  let r := if √(f.1 ^ 2 + f.2 ^ 2) ≤ b * S.strength () then 1 / slow else 1
  ((r * (M * f.1), r * (C * f.2)), |r * (M * f.1)|)

/-- **Reduced mobility.** With the strength on the list this velocity law has `m = 1`. -/
theorem reduced_power {Ω ι : Type*} (b M C slow : ℝ) :
    (reduced b M C slow : Speed ℝ Ω ι Unit).Power 1 := by
  intro c hc S s i f
  have r : √((c * f.1) ^ 2 + (c * f.2) ^ 2) = c * √(f.1 ^ 2 + f.2 ^ 2) := by
    rw [show (c * f.1) ^ 2 + (c * f.2) ^ 2 = c ^ 2 * (f.1 ^ 2 + f.2 ^ 2) by ring,
      sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
  have t : √((c * f.1) ^ 2 + (c * f.2) ^ 2) ≤ b * (c * S.strength ()) ↔
      √(f.1 ^ 2 + f.2 ^ 2) ≤ b * S.strength () := by
    rw [r, mul_left_comm]; exact mul_le_mul_iff_right₀ hc
  have a : ∀ x y : ℝ, x * (y * (c * f.1)) = c * (x * (y * f.1)) := fun x y => by ring
  have d : ∀ x y : ℝ, x * (y * (c * f.2)) = c * (x * (y * f.2)) := fun x y => by ring
  simp only [reduced, Setting.zoom, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, t, rpow_one,
    Prod.smul_mk, a, d, abs_mul c, abs_of_pos hc]

/-- **Form of a creep rate without lengths.** If `c` times the stress and all strengths make the
rate `c^(m+2)` times as high, the rate is `σ^(m+2)` times a function of the ratios of the strengths
and the stress. For `m = 0` the power is 2. -/
theorem strengthForm {K : Type*} {R : ℝ → (K → ℝ) → ℝ} {m σ : ℝ} {s : K → ℝ}
    (h : ∀ c > 0, ∀ σ > 0, ∀ s : K → ℝ, (∀ j, 0 < s j) →
      R (c * σ) (fun j => c * s j) = c ^ (m + 2) * R σ s)
    (hσ : 0 < σ) (hs : ∀ j, 0 < s j) : R σ s = σ ^ (m + 2) * R 1 (fun j => s j / σ) := by
  have := h σ hσ 1 one_pos (fun j => s j / σ) fun j => div_pos (hs j) hσ
  simpa only [mul_one, mul_div_cancel₀ _ hσ.ne'] using this

/-- **Definition.** Elastic field between two parallel screw dislocations, without the factor
`G b/(2π)`: `1/r` along the connecting line. It is 0 at `r = 0`. -/
def screw (r : ℝ × ℝ) : ℝ × ℝ := (r.1 / (r.1 ^ 2 + r.2 ^ 2), r.2 / (r.1 ^ 2 + r.2 ^ 2))

/-- **Definition.** Force on the dislocation `i` from the applied stress `σ` along `e` and from all
dislocations `A` and their copies `K` of the cell with side `L`. `χ` are the signs, `B` stands for
`G b²/(2π)`. A dislocation does not act on itself, because `screw 0 = 0`. -/
def screwForce (b B : ℝ) (e : ℝ × ℝ) (χ : ℕ → ℝ) (A : Finset ℕ) (K : Finset (ℝ × ℝ)) (σ L : ℝ)
    (r : ℕ → ℝ × ℝ) (i : ℕ) : ℝ × ℝ :=
  (χ i * b * σ) • e + ∑ p ∈ A ×ˢ K, (B * χ i * χ p.1) • screw (r i - r p.1 - L • p.2)

/-- **Screw dislocations.** In the scaled copy at `c` times the stress every force is `c` times as
high. -/
theorem screwScaled {b B σ L c : ℝ} {e : ℝ × ℝ} {χ : ℕ → ℝ} {A : Finset ℕ} {K : Finset (ℝ × ℝ)}
    {r : ℕ → ℝ × ℝ} (hc : 0 < c) (i : ℕ) :
    screwForce b B e χ A K (c * σ) (L / c) (fun i => c⁻¹ • r i) i
      = c • screwForce b B e χ A K σ L r i := by
  have one (q : ℝ × ℝ) : screw (c⁻¹ • q) = c • screw q := by
    have : (c⁻¹ * q.1) ^ 2 + (c⁻¹ * q.2) ^ 2 = (c ^ 2)⁻¹ * (q.1 ^ 2 + q.2 ^ 2) := by field_simp
    ext
    · simp only [screw, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, this]
      rw [mul_div_mul_comm]; field_simp
    · simp only [screw, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, this]
      rw [mul_div_mul_comm]; field_simp
  unfold screwForce
  rw [smul_add, Finset.smul_sum]
  congr 1
  · rw [smul_smul]; congr 1; ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [show c⁻¹ • r i - c⁻¹ • r p.1 - (L / c) • p.2 = c⁻¹ • (r i - r p.1 - L • p.2) by
      rw [smul_sub, smul_sub, smul_smul, div_eq_inv_mul], one, smul_comm]

/-- **Field that falls as `1/r²`.** At the distance `r/c` it is `c²` times as high. With a width `h`
of the defect that is divided by `c` too, it is `c` times as high. -/
theorem squareField {h r c : ℝ} (hc : c ≠ 0) :
    h / (r / c) ^ 2 = c ^ 2 * (h / r ^ 2) ∧ h / c / (r / c) ^ 2 = c * (h / r ^ 2) := by
  constructor
  · rw [div_pow, div_div_eq_mul_div]; ring
  · rw [div_pow, div_div_eq_mul_div]; field_simp

end StressExponentNotes
