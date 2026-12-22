module

public import Part2

/-!
# Creep damage through a section of bars in parallel

Ductility exhaustion counts creep damage as creep strain over creep ductility. This file says
what the bars-in-parallel model fixes about that damage in each bar (each slice of a section
with a hardened surface layer), before any ductility data are chosen.

* The creep strain of a slice is the strain the whole specimen has gained since loading, plus
  the elastic strain the slice has shed (`D1`). Under the conditions of statement `M1` the two
  differ by the slice's start over-strain to within the allowance `hi − lo` (`D2`). A creep
  test on the specimen therefore records the creep strain of every slice, to that accuracy.
* With a creep ductility that is a constant of each slice, the slices reach unit damage in the
  order of their ductilities, whatever their creep strengths, once the ductilities are further
  apart than twice the allowance (`D3`). A stronger layer does not protect itself: its
  strength changes the time at which it cracks only through the creep rate of the specimen.
* With the stress-modified ductility `C·ε̇^n₁·σ^(−m₁)` and Norton creep in the steady state,
  the damage rate of a slice is proportional to `κᵢ^m₁ / Cᵢ`, where `κᵢ` is its creep strength
  (`D4`): at the common creep rate a stronger slice carries more stress and so has less
  ductility. The uniform layer with the mean strength understates the damage rate of slice
  `i` by the factor `(κᵢ / mean κ)^m₁` (`D5`).

| Part | Content |
|---|---|
| D | creep damage in each bar |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set

open Part1 Part2

namespace Part3

/-! ## Part D — creep damage in each bar -/

section
variable {ι : Type*} [Fintype ι] {E φ s m d : ι → ℝ} {f : ι → ℝ → ℝ} {P T r lo hi : ℝ}
  {ε : ℝ → ℝ} {σ c : ι → ℝ → ℝ}

/-- **D1 (the creep strain of a slice, from the strain of the specimen).** The creep strain of
bar `i` is the total strain gained since the start of the dwell, which is what a creep test on
the whole section records, plus the elastic strain the bar has shed:

    cᵢ(t) = ε(t) − ε(0) − (σᵢ(t) − σᵢ(0))/Eᵢ. -/
theorem bars_creepStrain_eq (h : IsBars E φ f P m T ε σ c) (i : ι) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    c i t = ε t - ε 0 - (σ i t - σ i 0) / E i := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have e1 := h.compat i t ht
  have e0 := h.compat i 0 h0
  rw [h.init i] at e0
  rw [sub_div]
  linarith

/-- **D2 (the specimen records the creep strain of every slice, to within the allowance).**
Under the conditions of `M1`, at every instant the creep strain of bar `i` differs from the
strain the specimen has gained since loading by the bar's start over-strain, to within
`hi − lo`:

    |cᵢ(t) − (ε(t) − ε(0)) − (σᵢ(0) − sᵢ)/Eᵢ| ≤ hi − lo. -/
theorem bars_creepStrain_near_measured [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (hlo : ∀ j, lo ≤ overStrain E s σ j) (hhi : ∀ j, overStrain E s σ j ≤ hi)
    (h : IsBars E φ f P m T ε σ c) :
    ∀ i, ∀ t ∈ Icc 0 T, |c i t - (ε t - ε 0) - overStrain E s σ i| ≤ hi - lo := by
  intro i t ht
  have hσ := bars_stress_bounds hE hφ hf hs hr hlo hhi h i t ht
  have hq := h.overStrain_eq (s := s) (r := r) i ht
  have hrw : c i t - (ε t - ε 0) - overStrain E s σ i = -((σ i t - s i) / E i) := by
    rw [hq]
    ring
  rw [hrw, abs_neg, abs_div, abs_of_pos (hE i), div_le_iff₀ (hE i)]
  linarith [hσ]

/-- **D3 (slices crack in the order of their ductilities).** Under the conditions of `M1`, let
each bar have a creep ductility `d i` that does not depend on stress or rate, so that its
damage is `cᵢ/dᵢ`. If the ductility of bar `i` is below that of bar `j` by at least twice the
allowance `hi − lo`, then bar `i` has reached unit damage by the time bar `j` does:

    dᵢ + 2·(hi − lo) ≤ dⱼ  and  dⱼ ≤ cⱼ(t)   imply   dᵢ ≤ cᵢ(t).

The creep strengths of the bars do not enter. -/
theorem bars_damage_order [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hf : ∀ i, Monotone (f i)) (hs : ∑ i, φ i * s i = P) (hr : ∀ i, f i (s i) = r)
    (hlo : ∀ j, lo ≤ overStrain E s σ j) (hhi : ∀ j, overStrain E s σ j ≤ hi)
    (h : IsBars E φ f P m T ε σ c) {i j : ι} (hd : d i + 2 * (hi - lo) ≤ d j) :
    ∀ t ∈ Icc 0 T, d j ≤ c j t → d i ≤ c i t := by
  intro t ht hj
  have hb := bars_creepStrain_bounds hE hφ hf hs hr hlo hhi h
  have hi' := (hb i t ht).1
  have hj' := (hb j t ht).2
  linarith [hlo i, hhi j]

end

/-- A bar at `r` times its creep strength creeps at the rate `rⁿ`. -/
theorem norton_at_strength {A n r : ℝ} (hA : 0 < A) (hn : 0 < n) (hr : 0 ≤ r) :
    norton A n (r * A ^ (-(1 / n))) = r ^ n := by
  have hκ : 0 < A ^ (-(1 / n)) := Real.rpow_pos_of_pos hA _
  have hpow : (A ^ (-(1 / n))) ^ n = A⁻¹ := by
    rw [← Real.rpow_mul hA.le, neg_mul, one_div_mul_cancel hn.ne', Real.rpow_neg_one]
  rw [norton_of_nonneg (mul_nonneg hr hκ.le), Real.mul_rpow hr hκ.le, hpow]
  field_simp

/-- Damage rate of a Norton bar held at `r` times its creep strength, with the stress-modified
ductility. -/
theorem smde_damageRate_at_strength {A C n n₁ m₁ r : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hn : 0 < n) (hr : 0 < r) :
    damageRate (smde C n₁ m₁) (norton A n) (r * A ^ (-(1 / n))) =
      (r ^ n) ^ (1 - n₁) * (r * A ^ (-(1 / n))) ^ m₁ / C := by
  have hκ : 0 < A ^ (-(1 / n)) := Real.rpow_pos_of_pos hA _
  have hX : 0 < r ^ n := Real.rpow_pos_of_pos hr _
  have hY : 0 < r * A ^ (-(1 / n)) := mul_pos hr hκ
  have hX₁ : 0 < (r ^ n) ^ n₁ := Real.rpow_pos_of_pos hX _
  have hY₁ : 0 < (r * A ^ (-(1 / n))) ^ m₁ := Real.rpow_pos_of_pos hY _
  unfold damageRate smde
  rw [norton_at_strength hA hn hr.le, Real.rpow_sub hX, Real.rpow_one, Real.rpow_neg hY.le]
  field_simp

/-- **D4 (stress-modified ductility: damage rate in the steady state).** With Norton creep
`Aᵢ·σⁿ` and the stress-modified ductility `Cᵢ·ε̇^n₁·σ^(−m₁)` in every bar, in the steady state
of `M4` (stress `r·κᵢ`, with `κᵢ = Aᵢ^(−1/n)` and `r` the reference stress) the damage rate of
bar `i` is

    (rⁿ)^(1−n₁) · r^m₁ · κᵢ^m₁ / Cᵢ.

Only `κᵢ^m₁ / Cᵢ` differs between bars. With one ductility constant in every bar the damage
rates stand in the ratio of the creep strengths to the power `m₁`. -/
theorem norton_smde_steady_damageRate {ι : Type*} {A C : ι → ℝ} {n n₁ m₁ r : ℝ}
    (hA : ∀ i, 0 < A i) (hC : ∀ i, 0 < C i) (hn : 0 < n) (hr : 0 < r) :
    ∀ i, damageRate (smde (C i) n₁ m₁) (norton (A i) n) (r * A i ^ (-(1 / n))) =
      (r ^ n) ^ (1 - n₁) * r ^ m₁ * ((A i ^ (-(1 / n))) ^ m₁ / C i) := by
  intro i
  have hκ : 0 < A i ^ (-(1 / n)) := Real.rpow_pos_of_pos (hA i) _
  rw [smde_damageRate_at_strength (hA i) (hC i) hn hr, Real.mul_rpow hr.le hκ.le]
  ring

/-- **D5 (the uniform layer understates the damage rate where the layer is strongest).** Under
the conditions of `G1`, with one ductility constant `C` in the layer, the steady-state damage
rate of slice `i` is the damage rate of the equivalent uniform layer times `(κᵢ / mean κ)^m₁`.
For `m₁ ≥ 0` some slice has a factor of at least one: the strongest slice is damaged faster
than the uniform layer says. -/
theorem uniform_layer_damage_understates {ι : Type*} [Fintype ι] [Nonempty ι] {φ A : ι → ℝ}
    {C n n₁ m₁ r : ℝ} (hφ : ∀ i, 0 < φ i) (hA : ∀ i, 0 < A i) (hC : 0 < C) (hn : 0 < n)
    (hr : 0 < r) (hm₁ : 0 ≤ m₁) :
    (∀ i, damageRate (smde C n₁ m₁) (norton (A i) n) (r * A i ^ (-(1 / n))) =
        (A i ^ (-(1 / n)) / meanStrength φ A n) ^ m₁ *
          damageRate (smde C n₁ m₁) (norton (equivalentCoefficient φ A n) n)
            (r * equivalentCoefficient φ A n ^ (-(1 / n)))) ∧
      ∃ i, 1 ≤ (A i ^ (-(1 / n)) / meanStrength φ A n) ^ m₁ := by
  have hm := meanStrength_pos (n := n) hφ hA
  have hAeq : 0 < equivalentCoefficient φ A n := by
    unfold equivalentCoefficient
    exact Real.rpow_pos_of_pos hm _
  have hstr := equivalentCoefficient_strength hφ hA hn
  refine ⟨fun i => ?_, ?_⟩
  · have hκ : 0 < A i ^ (-(1 / n)) := Real.rpow_pos_of_pos (hA i) _
    have hmm : 0 < meanStrength φ A n ^ m₁ := Real.rpow_pos_of_pos hm _
    rw [smde_damageRate_at_strength (hA i) hC hn hr,
      smde_damageRate_at_strength hAeq hC hn hr, hstr, Real.mul_rpow hr.le hκ.le,
      Real.mul_rpow hr.le hm.le, Real.div_rpow hκ.le hm.le]
    field_simp
  · obtain ⟨i, hi⟩ := (slice_stress_over_uniform hφ hA hn).2
    exact ⟨i, Real.one_le_rpow ((one_le_div hm).2 hi) hm₁⟩

end Part3
