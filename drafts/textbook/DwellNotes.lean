module

public import Part1.Relaxation

/-!
# Relaxation dwell: supplement to `Part1`

`Part1` in `series/papers/part-1-elastic-follow-up` proves the results on the damage of a dwell.
This file proves the three elementary relations that the page `elastic-follow-up` derives beside
them.

* `series_follow_up`: the follow-up factor of a creeping bar in series with an elastic one.
* `total_strain`: the increase of the total strain while the stress relaxes.
* `relax_iff`: creep coefficient and time for a given relaxation ratio in Norton creep.
-/

@[expose] public section

open Real

namespace DwellNotes

/-- **Follow-up factor of two bars in series.** A bar of the length `L₁`, the cross-section `F₁`
and the modulus `E` creeps. It is in series with an elastic bar of the length `L₂`, the cross-
section `F₂` and the modulus `E₂`, and the ends are fixed. At the start the stress of the creeping
bar is `σ₀`, later it is `σ`, and it has the creep strain `e`. The force is the same in both bars,
so the elastic bar has the stress `σ₀ F₁/F₂`, and later `σ F₁/F₂`. `fixed` says that the total
length does not change. Then `e = Z (σ₀ - σ)/E` with `Z = 1 + E F₁ L₂/(E₂ F₂ L₁)`. -/
theorem series_follow_up {L₁ L₂ F₁ F₂ E E₂ σ₀ σ e : ℝ} (hL₁ : 0 < L₁) (hF₂ : 0 < F₂) (hE : 0 < E)
    (hE₂ : 0 < E₂)
    (fixed : L₁ * (σ₀ / E) + L₂ * (σ₀ * F₁ / F₂ / E₂)
      = L₁ * (σ / E + e) + L₂ * (σ * F₁ / F₂ / E₂)) :
    e = (1 + E * F₁ * L₂ / (E₂ * F₂ * L₁)) * (σ₀ - σ) / E := by
  have h : L₁ * e = L₁ * (σ₀ - σ) / E + L₂ * ((σ₀ - σ) * F₁ / F₂ / E₂) := by
    linear_combination -fixed
  have h' : e = (L₁ * e) / L₁ := by field_simp
  rw [h', h]
  field_simp

/-- **Increase of the total strain.** The total strain is the elastic strain `σ/E` and the creep
strain `e`. If the creep strain is `Z` times the decrease of the elastic strain, the total strain
increases by `Z - 1` times this decrease. -/
theorem total_strain {E Z σ₀ σ e : ℝ} (he : e = Z * (σ₀ - σ) / E) :
    (σ / E + e) - σ₀ / E = (Z - 1) * (σ₀ - σ) / E := by
  rw [he]; ring

/-- **Condition for a relaxation ratio.** The stress of a dwell with Norton creep, `n > 1`, has
decreased to `x σ₀` at the time `t` exactly if `(n - 1) E A σ₀^(n-1) t / Z = x^(1-n) - 1`. -/
theorem relax_iff {E A n Z σ₀ t x : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z)
    (hσ₀ : 0 < σ₀) (ht : 0 ≤ t) (hx : 0 < x) :
    Part1.nortonRelax E A n Z σ₀ t = x * σ₀ ↔
      (n - 1) * E * A * σ₀ ^ (n - 1) * t / Z = x ^ (1 - n) - 1 := by
  have hn1 : 0 < n - 1 := by linarith
  have hs : 0 < σ₀ ^ (1 - n) := rpow_pos_of_pos hσ₀ _
  have hinv : σ₀ ^ (1 - n) * σ₀ ^ (n - 1) = 1 := by
    rw [← rpow_add hσ₀, show (1 - n) + (n - 1) = 0 by ring, rpow_zero]
  have hbase : 0 < σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * t := by positivity
  have hne : (1 - n) ≠ 0 := by linarith
  have key : Part1.nortonRelax E A n Z σ₀ t = x * σ₀ ↔
      σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * t = (x * σ₀) ^ (1 - n) := by
    unfold Part1.nortonRelax
    constructor
    · intro h
      rw [← h, ← rpow_mul hbase.le, one_div, inv_mul_cancel₀ hne, rpow_one]
    · intro h
      rw [h, ← rpow_mul (by positivity), one_div, mul_inv_cancel₀ hne, rpow_one]
  rw [key, mul_rpow hx.le hσ₀.le]
  constructor
  · intro h
    have h2 := congrArg (· * σ₀ ^ (n - 1)) h
    simp only [add_mul, mul_assoc, hinv, mul_one] at h2
    linear_combination h2
  · intro h
    have h2 : x ^ (1 - n) = 1 + (n - 1) * E * A * σ₀ ^ (n - 1) * t / Z := by linarith
    rw [h2]
    linear_combination (-(n - 1) * (E * A / Z) * t) * hinv

/-! ## Examples with numbers -/

/-- A creeping bar in series with an elastic bar that is four times as long and has twice the
cross-section, both with the modulus 160000. The stress decreases from 300 to 220 while the bar
creeps by 0.0015: the follow-up factor is 3. -/
theorem Example.series_applied : (3 / 2000 : ℝ)
    = (1 + 160000 * 1 * 4 / (160000 * 2 * 1)) * (300 - 220) / 160000 :=
  series_follow_up (L₁ := 1) (L₂ := 4) (F₁ := 1) (F₂ := 2) (E := 160000) (E₂ := 160000)
    (σ₀ := 300) (σ := 220) (e := 3 / 2000) one_pos two_pos (by norm_num) (by norm_num) (by norm_num)

/-- With the numbers of `series_applied` the total strain increases by 0.001. -/
theorem Example.total_applied : (220 / 160000 + 3 / 2000 : ℝ) - 300 / 160000 = 1 / 1000 := by
  rw [total_strain (Z := 3) (by norm_num)]; norm_num

/-- `E = A = Z = σ₀ = 1` and `n = 2`: the stress decreases to one half at the time 1. -/
theorem Example.half_applied : Part1.nortonRelax 1 1 2 1 1 1 = 1 / 2 * 1 := by
  rw [relax_iff one_pos one_pos one_lt_two one_pos one_pos zero_le_one (by norm_num)]
  rw [show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one]
  norm_num

end DwellNotes
