module

public import RuptureTimeScale.Steel

/-!
# One Monkman-Grant relation and one factor

One relation `r^m tr = C` with `m ≠ 1` excludes one factor of all rates if tests at two temperatures
have the same `σ/s(T)` (Statement C).
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace RuptureTimeScale

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Theorem C1 (shift).** Two tests at different temperatures have equal `r/D` and equal `D tr`,
which Theorem A3 gives at equal `σ/s(T)`. The ratio of their values of `r^m tr` is
`(D₁/D₂)^(m-1)`. -/
theorem shift {D₁ D₂ r₁ r₂ t₁ t₂ : ℝ} (m : ℝ) (h₁ : 0 < D₁) (h₂ : 0 < D₂) (hr : 0 < r₁)
    (ht : 0 < t₁) (rates : r₁ / D₁ = r₂ / D₂) (times : D₁ * t₁ = D₂ * t₂) :
    r₁ ^ m * t₁ / (r₂ ^ m * t₂) = (D₁ / D₂) ^ (m - 1) := by
  have e₁ : r₁ = D₁ / D₂ * r₂ := by field_simp at rates ⊢; linarith
  have e₂ : t₂ = D₁ / D₂ * t₁ := by field_simp; linarith
  have d : 0 < D₁ / D₂ := div_pos h₁ h₂
  have r₂0 : 0 < r₂ := by rw [e₁] at hr; exact pos_of_mul_pos_right hr d.le
  have := (rpow_pos_of_pos r₂0 m).ne'
  have := (rpow_pos_of_pos d m).ne'
  rw [e₁, e₂, mul_rpow d.le r₂0.le, rpow_sub d, rpow_one]
  field_simp

/-- **Theorem C2 (equal factors).** If one relation `r^m tr = C` with `m ≠ 1` contains both tests,
the factors are equal. -/
theorem equalFactors {D₁ D₂ r₁ r₂ t₁ t₂ m C : ℝ} (h₁ : 0 < D₁) (h₂ : 0 < D₂) (hr : 0 < r₁)
    (ht : 0 < t₁) (rates : r₁ / D₁ = r₂ / D₂) (times : D₁ * t₁ = D₂ * t₂) (hm : m ≠ 1)
    (one : r₁ ^ m * t₁ = C) (two : r₂ ^ m * t₂ = C) : D₁ = D₂ := by
  have e := shift m h₁ h₂ hr ht rates times
  have c : 0 < C := by rw [← one]; exact mul_pos (rpow_pos_of_pos hr m) ht
  rw [one, two, div_self c.ne'] at e
  have l := congrArg log e
  rw [log_one, log_rpow (div_pos h₁ h₂)] at l
  have z := (mul_eq_zero.1 l.symm).resolve_left (sub_ne_zero.2 hm)
  have := eq_one_of_pos_of_log_eq_zero (div_pos h₁ h₂) z
  exact (div_eq_one_iff_eq h₂.ne').1 this

/-- **Theorem C3 (one factor is excluded).** Two creep tests on one steel have the same `σ/s(T)` at
two temperatures with different factors `D₁` and `D₂`, each common to the creep rate and the change
of the state. Then no relation `r^m tr = C` with `m ≠ 1` contains both tests. -/
theorem excluded {L : Steel V} {D₁ D₂ y t₁ t₂ r₁ r₂ m : ℝ} {x₁ x₂ : ℝ → V} {e₁ e₂ : ℝ → ℝ}
    (h₁ : 0 < D₁) (h₂ : 0 < D₂) (reg : LocallyLipschitzOn L.region (L.change y))
    (one : Test L D₁ D₁ y x₁ e₁ t₁) (two : Test L D₂ D₂ y x₂ e₂ t₂) (m₁ : MinRate L D₁ y x₁ t₁ r₁)
    (m₂ : MinRate L D₂ y x₂ t₂ r₂) (hr : 0 < r₁) (hm : m ≠ 1) (differ : D₁ ≠ D₂) :
    ¬ ∃ C, r₁ ^ m * t₁ = C ∧ r₂ ^ m * t₂ = C := by
  rintro ⟨C, c₁, c₂⟩
  have a := commonFactor h₁ h₂ reg one two
  have t0 : 0 < t₁ := by
    obtain ⟨t, ht, -⟩ := m₁.1
    exact ht.1.trans_lt ht.2
  exact differ (equalFactors h₁ h₂ hr t0
    (sameMinimum h₁ h₂ h₁ h₂ a.1 (fun u hu => (a.2 u hu).1) m₁ m₂) a.1 hm c₁ c₂)

/-- A thermally activated factor `D₀ exp (-Q/(R T))` with `Q ≠ 0` has different values at different
temperatures. -/
theorem activated {D₀ Q R T₁ T₂ : ℝ} (hD : D₀ ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) (h₁ : T₁ ≠ 0)
    (h₂ : T₂ ≠ 0) (differ : T₁ ≠ T₂) : D₀ * exp (-Q / (R * T₁)) ≠ D₀ * exp (-Q / (R * T₂)) := by
  intro e
  have a := exp_injective (mul_left_cancel₀ hD e)
  rw [div_eq_div_iff (mul_ne_zero hR h₁) (mul_ne_zero hR h₂)] at a
  have : Q * R * (T₁ - T₂) = 0 := by linarith
  exact (mul_ne_zero (mul_ne_zero hQ hR) (sub_ne_zero.2 differ)) this

/-- Two positive, continuous and increasing functions of `y = σ/s(T)` for Theorem C4: `D Φ` and
`1/(D Θ)` obey `r^(1/2) tr = 1` for the factor 4 if `1 ≤ y ≤ 2` and for the factor 1 if
`3 ≤ y ≤ 4`. -/
theorem overlapFunctions :
    ∃ Φ Θ : ℝ → ℝ, ContinuousOn Φ (Ioi 0) ∧ ContinuousOn Θ (Ioi 0) ∧ StrictMonoOn Φ (Ioi 0) ∧
    StrictMonoOn Θ (Ioi 0) ∧ (∀ y > 0, 0 < Φ y ∧ 0 < Θ y) ∧
    (∀ y ∈ Icc (1 : ℝ) 2, (4 * Φ y) ^ (1 / 2 : ℝ) * (1 / (4 * Θ y)) = 1) ∧
    ∀ y ∈ Icc (3 : ℝ) 4, (1 * Φ y) ^ (1 / 2 : ℝ) * (1 / (1 * Θ y)) = 1 := by
  have pos : ∀ y : ℝ, 0 < max 1 (min 2 (4 - y)) := fun y => one_pos.trans_le (le_max_left _ _)
  have root : ∀ a : ℝ, 0 ≤ a → (a ^ 2) ^ (1 / 2 : ℝ) = a := fun a ha => by
    rw [← sqrt_eq_rpow, sqrt_sq ha]
  refine ⟨fun y => y ^ 4, fun y => y ^ 2 / max 1 (min 2 (4 - y)), by fun_prop,
    ContinuousOn.div (by fun_prop) (by fun_prop) fun y _ => (pos y).ne',
    fun a ha b _ l => pow_lt_pow_left₀ l (le_of_lt ha) (by norm_num), fun a ha b hb l => ?_,
    fun y hy => ⟨pow_pos hy 4, div_pos (pow_pos hy 2) (pos y)⟩, fun y hy => ?_, fun y hy => ?_⟩
  · exact div_lt_div₀ (pow_lt_pow_left₀ l (le_of_lt ha) (by norm_num))
      (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (pow_pos hb 2).le (pos b)
  · have k : max 1 (min 2 (4 - y)) = 2 := by
      rw [min_eq_left (by linarith [hy.2]), max_eq_right (by norm_num)]
    have y0 : 0 < y := by linarith [hy.1]
    beta_reduce
    rw [k, show 4 * y ^ 4 = (2 * y ^ 2) ^ 2 by ring, root _ (by positivity)]
    field_simp
    norm_num
  · have k : max 1 (min 2 (4 - y)) = 1 :=
      max_eq_left ((min_le_right _ _).trans (by linarith [hy.1]))
    have y0 : 0 < y := by linarith [hy.1]
    beta_reduce
    rw [k, show 1 * y ^ 4 = (y ^ 2) ^ 2 by ring, root _ (by positivity)]
    field_simp

/-- **Theorem C4 (equal `σ/s(T)` is needed).** There is a steel with one factor, regular in the
sense of Theorem A2, that has a test with `r^(1/2) tr = 1` for the factor 4 at each `σ/s` from 1 to
2 and for the factor 1 at each `σ/s` from 3 to 4. So a relation with `m ≠ 1` need not exclude one
factor if no value of `σ/s(T)` is reached at both temperatures. -/
theorem overlapNeeded :
    ∃ L : Steel ℝ, (∀ y, LocallyLipschitzOn L.region (L.change y)) ∧
    (∀ y ∈ Icc (1 : ℝ) 2, ∃ x e tr r, Test L 4 4 y x e tr ∧ MinRate L 4 y x tr r ∧
      r ^ (1 / 2 : ℝ) * tr = 1) ∧
    ∀ y ∈ Icc (3 : ℝ) 4, ∃ x e tr r, Test L 1 1 y x e tr ∧ MinRate L 1 y x tr r ∧
      r ^ (1 / 2 : ℝ) * tr = 1 := by
  obtain ⟨Φ, Θ, -, -, -, -, pos, low, high⟩ := overlapFunctions
  obtain ⟨L, -, reg, tests⟩ := steady Φ Θ
  refine ⟨L, reg, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, e, a, b⟩ := tests 4 (by norm_num) y (pos y (by linarith [hy.1])).2
    exact ⟨x, e, _, _, a, b, low y hy⟩
  · obtain ⟨x, e, a, b⟩ := tests 1 one_pos y (pos y (by linarith [hy.1])).2
    exact ⟨x, e, _, _, a, b, high y hy⟩

end RuptureTimeScale
