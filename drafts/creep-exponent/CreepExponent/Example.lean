module

public import CreepExponent.Balance
public import CreepExponent.Wall

/-!
# Cases with numbers

The theorems of `Balance`, each applied to a wall of dislocations with one fixed length and one
fixed strength. Every condition of the theorems is met.
-/

open Filter Topology

@[expose] public noncomputable section

namespace CreepExponent

namespace Wall

/-- `sum_rule`, applied to a wall whose number of dislocations is made such that the stress exponent
is 10.18. The exponent of the length is 5.18 and the exponent of the strength is -2. Then `10.18 +
(-2) - 5.18 = 3`. -/
theorem Example.sum_rule_applied : ∃ D : ℝ × (Unit → ℝ) × (Unit → ℝ) →L[ℝ] ℝ,
    D (1, 0, 0) = 10.18 ∧ D (0, Pi.single () 1, 0) = 5.18 ∧ D (0, 0, Pi.single () 1) = -2 ∧
    D (1, 0, 0) + ∑ k, D (0, 0, Pi.single k 1) - ∑ i, D (0, Pi.single i 1, 0) = 1 + 2 := by
  let R : ℝ → (Unit → ℝ) → (Unit → ℝ) → ℝ := fun σ l τ =>
    1 * 1 ^ 2 / 1 ^ 2 * σ ^ 3 * (σ * l () / 1) ^ (5.18 : ℝ) * (σ / τ ()) ^ (2 : ℝ)
  let D : ℝ × (Unit → ℝ) × (Unit → ℝ) →L[ℝ] ℝ := (10.18 : ℝ) • ContinuousLinearMap.fst ℝ ℝ _ +
    (5.18 : ℝ) • (ContinuousLinearMap.proj ()).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)) -
    (2 : ℝ) • (ContinuousLinearMap.proj ()).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hR : logRate R = D := by
    funext z
    have e : Real.exp z.1 * Real.exp (z.2.1 ()) = Real.exp (z.1 + z.2.1 ()) :=
      (Real.exp_add _ _).symm
    have e' : Real.exp z.1 / Real.exp (z.2.2 ()) = Real.exp (z.1 - z.2.2 ()) :=
      (Real.exp_sub _ _).symm
    simp only [logRate, R, one_pow, mul_one, div_one, one_mul, e, e']
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_exp,
      Real.log_exp, Real.log_exp]
    simp [D]
    ring
  refine ⟨D, by simp [D], by simp [D], by simp [D],
    sum_rule (covariant 1 1 1 1 5.18 2 3) (R := R) (z := 0)
      (Eventually.of_forall fun y => ⟨bulkRate 3 one_pos (Real.exp_pos _) (Real.exp_pos _)
        (Real.exp_pos _), ?_⟩) (hR ▸ D.hasFDerivAt)⟩
  positivity

/-- `bulkRate` with all constants 1, the exponent 2 of the length and the exponent -1 of the
strength. The creep rate is `σ³ (σ l)² (σ / τ)`. -/
theorem Example.rate {σ l τ : ℝ} (hσ : 0 < σ) (hl : 0 < l) (hτ : 0 < τ) :
    BulkRate (law 1 1 1 1 2 1 3) σ (fun _ => l) (fun _ => τ) (σ ^ 3 * (σ * l) ^ 2 * (σ / τ)) := by
  have h := bulkRate (b := 1) (B := 1) (M := 1) (a := 1) (p := 2) (q := 1) 3
    (l := fun _ => l) (τ := fun _ => τ) one_pos hσ hl hτ
  simpa using h

/-- The creep rate is 400 at the stress 2 with the length 5 and the strength 4. -/
theorem Example.rate_two :
    BulkRate (law 1 1 1 1 2 1 3) (2 * 1) (fun _ => 5) (fun _ => 4) 400 := by
  have h := Example.rate (σ := 2 * 1) (l := 5) (τ := 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- The creep rate is 50 at the stress 1 with twice the length, 10, and half the strength, 2. -/
theorem Example.rate_one :
    BulkRate (law 1 1 1 1 2 1 3) 1 (fun _ => 2 * 5) (fun _ => 4 / 2) 50 := by
  have h := Example.rate (σ := 1) (l := 2 * 5) (τ := 4 / 2) one_pos (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- `trade`, applied to the wall with the creep rate `σ³ (σ l)² (σ / τ)`. With the length 5, the
strength 4 and the stress 2 the creep rate is 400. With the length 10, the strength 2 and the stress
1 it is 50. The factor between them is `2 ^ 3`. -/
theorem Example.trade_applied : (400 : ℝ) = 2 ^ (1 + 2 : ℝ) * 50 :=
  trade (covariant 1 1 1 1 2 1 3) two_pos Example.rate_two Example.rate_one

/-- `natural`, applied to a wall with the mobility 2, whose number of dislocations is set by the
stress alone. The creep rate is `2 σ³` for every fixed length and every fixed strength. -/
theorem Example.natural_applied :
    (∀ σ > 0, ∀ l τ : Unit → ℝ, (∀ i, 0 < l i) → (∀ k, 0 < τ k) →
      BulkRate (law 1 1 2 1 0 0 3) σ l τ (2 * σ ^ 3)) ∧
    ∀ σ > (0 : ℝ), 2 * σ ^ 3 = 2 * 1 ^ 3 * σ ^ (1 + 2 : ℝ) := by
  have h : ∀ σ > 0, ∀ l τ : Unit → ℝ, (∀ i, 0 < l i) → (∀ k, 0 < τ k) →
      BulkRate (law 1 1 2 1 0 0 3) σ l τ (2 * σ ^ 3) := fun σ hσ l τ hl hτ => by
    simpa using
      bulkRate (b := 1) (B := 1) (M := 2) (a := 1) (p := 0) (q := 0) 3 one_pos hσ (hl ()) (hτ ())
  exact ⟨h, fun σ hσ => natural (covariant 1 1 2 1 0 0 3) (R := fun σ => 2 * σ ^ 3) h hσ⟩

/-- `structure_pays`, applied to the wall of `Example.trade_applied`. With the length 5 and the
strength 4 the creep rate is 6.25 at the stress 1, and 400, which is `2 ^ 6` times as large, at the
stress 2. The measured exponent is 6. The length 10 and the strength 2 then make the creep rate
`2 ^ (6 - 3) = 8` times as large at the stress 1. -/
theorem Example.structure_pays_applied :
    BulkRate (law 1 1 1 1 2 1 3) 1 (fun _ => 5) (fun _ => 4) 6.25 ∧
    (50 : ℝ) = 2 ^ (6 - (1 + 2) : ℝ) * 6.25 := by
  refine ⟨?_, structure_pays (covariant 1 1 1 1 2 1 3) two_pos ?_ Example.rate_one⟩
  · have h := Example.rate (σ := 1) (l := 5) (τ := 4) one_pos (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h
  · rw [show (2 : ℝ) ^ (6 : ℝ) * 6.25 = 400 by
      rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num]
    exact Example.rate_two

end Wall

end CreepExponent
