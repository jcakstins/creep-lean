module

public import RuptureTimeScale.Steel

/-!
# Two factors in the law of a steel

One factor of the creep rate and another of the change of the state (Theorem D1), with the condition
on the criterion of rupture.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace RuptureTimeScale

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Theorem D1 (two factors).** Two tests have the same reduced stress. The change of the state
has the factors `Ds₁` and `Ds₂`, the creep rate the factors `Dc₁` and `Dc₂`. If the criterion of
rupture does not contain the creep strain, `Ds tr` is the same in both, and at equal `Ds t` both
have the same state. -/
theorem twoFactors {L : Steel V} {Dc₁ Dc₂ Ds₁ Ds₂ y t₁ t₂ : ℝ} {x₁ x₂ : ℝ → V} {e₁ e₂ : ℝ → ℝ}
    (free : Strainless L) (h₁ : 0 < Ds₁) (h₂ : 0 < Ds₂)
    (reg : LocallyLipschitzOn L.region (L.change y)) (one : Test L Dc₁ Ds₁ y x₁ e₁ t₁)
    (two : Test L Dc₂ Ds₂ y x₂ e₂ t₂) :
    Ds₁ * t₁ = Ds₂ * t₂ ∧ ∀ u ∈ Icc 0 (Ds₁ * t₁), x₁ (u / Ds₁) = x₂ (u / Ds₂) := by
  have a := timeScale (inv_pos.2 h₁) one
  have b := timeScale (inv_pos.2 h₂) two
  rw [inv_mul_cancel₀ h₁.ne', div_inv_eq_mul, mul_comm t₁] at a
  rw [inv_mul_cancel₀ h₂.ne', div_inv_eq_mul, mul_comm t₂] at b
  have times : Ds₁ * t₁ = Ds₂ * t₂ := firstTime a.rupture b.rupture fun t h l₁ l₂ => by
    have p := sameState reg a b l₁ l₂ ⟨h, le_rfl⟩
    simp only at p
    rw [p]
    exact ⟨free _ _ _ _, free _ _ _ _⟩
  refine ⟨times, fun u hu => ?_⟩
  have p := sameState reg a b le_rfl times.le hu
  simp only [inv_mul_eq_div] at p
  exact p

/-- **Theorem D1, condition on the criterion.** If rupture occurs at a creep strain of 1, the time
to rupture depends on the factor of the creep rate. Two tests with the factors 1 and 2 of the change
of the state and the factor 1 of the creep rate both rupture at the time 1, so that `Ds tr` is not
the same. -/
theorem strainMatters :
    ∃ (L : Steel ℝ) (x₁ x₂ e₁ e₂ : ℝ → ℝ), (∀ y, LocallyLipschitzOn L.region (L.change y)) ∧
    Test L 1 1 1 x₁ e₁ 1 ∧ Test L 1 2 1 x₂ e₂ 1 := by
  have one : ∀ Ds : ℝ, Test (⟨univ, fun _ _ => 1, fun _ _ => 1, fun _ _ e => 1 ≤ e, 0⟩ : Steel ℝ)
      1 Ds 1 (fun t => Ds * t) (fun t => t) 1 := fun Ds =>
    { state := fun t _ => by simpa using ((hasDerivAt_id' t).const_mul Ds).hasDerivWithinAt
      strain := fun t _ => by simpa using (hasDerivAt_id' t).hasDerivWithinAt
      inside := fun _ _ => mem_univ _
      contState := by fun_prop
      contStrain := by fun_prop
      startState := by simp
      startStrain := rfl
      rupture := ⟨⟨zero_le_one, le_rfl⟩, fun _ ht => ht.2⟩ }
  exact ⟨_, _, _, _, _, fun _ => (LocallyLipschitz.const _).locallyLipschitzOn, one 1, one 2⟩

/-- **Theorem D1, rupture at a given creep strain.** Let the criterion of rupture be a creep strain
`ε > 0`, and let the creep rate at the reduced stress `y` be `Dc g` in every state before rupture.
Then every test has the time to rupture `ε/(Dc g)`, for every factor `Ds` and every law of the
change of the state. -/
theorem givenStrain {L : Steel V} {Dc Ds y g ε tr : ℝ} {x : ℝ → V} {e : ℝ → ℝ} (hc : 0 < Dc)
    (hg : 0 < g) (creep : ∀ z ∈ L.region, L.creep y z = g)
    (criterion : ∀ z e, L.broken y z e ↔ ε ≤ e) (hε : 0 < ε) (h : Test L Dc Ds y x e tr) :
    tr = ε / (Dc * g) := by
  have k : 0 < Dc * g := mul_pos hc hg
  -- the creep strain is `Dc g t` up to rupture
  have line : EqOn e (fun t => Dc * g * t) (Icc 0 tr) :=
    eq_of_has_deriv_right_eq (f' := fun _ => Dc * g)
      (fun t ht => (h.strain t ht).congr_deriv (by rw [creep _ (h.inside t ht)]))
      (fun t _ => by simpa using ((hasDerivAt_id' t).const_mul (Dc * g)).hasDerivWithinAt)
      h.contStrain (by fun_prop) (by simpa using h.startStrain)
  have tr0 := h.rupture.1.1
  have reached : ε ≤ Dc * g * tr := by
    have a := (criterion _ _).1 h.rupture.1.2
    rwa [line (right_mem_Icc.2 tr0)] at a
  refine le_antisymm ?_ ((div_le_iff₀ k).2 (by linarith))
  by_contra! l
  have q : ε / (Dc * g) ∈ Icc 0 tr := ⟨by positivity, l.le⟩
  have m := h.rupture.2
    ⟨q.1, (criterion _ _).2 (by rw [line q]; exact (mul_div_cancel₀ _ k.ne').ge)⟩
  exact absurd m (not_le.2 l)

end RuptureTimeScale
