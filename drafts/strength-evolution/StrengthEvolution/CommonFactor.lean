module

public import Mathlib

/-!
# Common factor of all rates, and strength of the initial state

Two tests whose rates differ by one factor (Theorem 6), one factor together with one scale of
strength (Theorem 11), and the effect of the strength of the initial state (Theorem 7).
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthEvolution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `X` is a test with the factor 1, then `X (D t)` obeys the law with the factor `D`. -/
theorem scaled {G : V → V} {X : ℝ → V} {ρ : V → ℝ} {D : ℝ} (hX : ∀ u, HasDerivAt X (G (X u)) u) :
    (∀ t, HasDerivAt (fun t => X (D * t)) (D • G (X (D * t))) t) ∧
      ∀ t, D * ρ (X (D * t)) * t = ρ (X (D * t)) * (D * t) :=
  ⟨fun t => (hX (D * t)).scomp t (by simpa using (hasDerivAt_id t).const_mul D), fun _ => by ring⟩

/-- **Theorem 6 (common factor).** `X` and `Y` are the states of two creep tests, creep strain
included, with the same stress and the same initial state. All rates of change are proportional to
one factor, which is 1 for `X` and `D ≥ 0` for `Y`, and the law `G` is Lipschitz continuous. Then
`Y` has at the time `t` the state that `X` has at the time `D t`, and the product of any rate `D ρ`
and the time is the same. -/
theorem commonFactor {G : V → V} {X Y : ℝ → V} {ρ : V → ℝ} {D U : ℝ} {K : NNReal}
    (hG : LipschitzWith K G) (hX : ∀ u, HasDerivAt X (G (X u)) u)
    (hY : ∀ t ∈ Icc 0 U, HasDerivAt Y (D • G (Y t)) t) (start : Y 0 = X 0) :
    ∀ t ∈ Icc 0 U, Y t = X (D * t) ∧ D * ρ (Y t) * t = ρ (X (D * t)) * (D * t) := by
  have moved := (scaled (ρ := ρ) (D := D) hX).1
  have e : EqOn Y (fun t => X (D * t)) (Icc 0 U) := ODE_solution_unique (v := fun _ y => D • G y)
    (K := ‖D‖₊ * K) (fun _ => (lipschitzWith_smul D).comp hG)
    (fun u hu => (hY u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hY u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun u _ => (moved u).continuousAt.continuousWithinAt) (fun u _ => (moved u).hasDerivWithinAt)
    (by simpa using start)
  exact fun t ht => ⟨e ht, by rw [e ht]; ring⟩

/-- **Theorem 11 (one factor and one scale of strength).** `x = ln σ` and `v = -1/(R_g T)`, so that
derivatives in `v` are activation energies. The logarithm of the creep rate is
`a v + k x + φ (x - s v)`, where `a` belongs to the factor and `s` is the logarithm of the strength.
That of the product of creep rate and time to rupture is `ψ (x - s v)`. `n` and `q` are the exponent
and the activation energy of the rate, `m` and `p` those of the product. Then `p = θ m` with
`θ = -s'`, and the activation energy of the factor is `q - (p/m) (n - k)`. -/
theorem oneScale {a s φ ψ : ℝ → ℝ} {k x v n q m p Q θ : ℝ} (ha : HasDerivAt a Q v)
    (hs : HasDerivAt s (-θ) v) (hφ : DifferentiableAt ℝ φ (x - s v))
    (hψ : DifferentiableAt ℝ ψ (x - s v)) (hn : HasDerivAt (fun x => a v + k * x + φ (x - s v)) n x)
    (hq : HasDerivAt (fun v => a v + k * x + φ (x - s v)) q v)
    (hm : HasDerivAt (fun x => ψ (x - s v)) m x) (hp : HasDerivAt (fun v => ψ (x - s v)) p v)
    (steep : m ≠ 0) : p = θ * m ∧ Q = q - p / m * (n - k) := by
  have inx : HasDerivAt (fun x => x - s v) 1 x := (hasDerivAt_id' x).sub_const _
  have inv : HasDerivAt (fun v => x - s v) θ v := by simpa using hs.const_sub x
  have e₁ := hn.unique ((((hasDerivAt_id' x).const_mul k).const_add (a v)).add
    (HasDerivAt.comp (h := fun x => x - s v) x hφ.hasDerivAt inx))
  have e₂ := hq.unique
    ((ha.add_const (k * x)).add (HasDerivAt.comp (h := fun v => x - s v) v hφ.hasDerivAt inv))
  have e₃ := hm.unique (HasDerivAt.comp (h := fun x => x - s v) x hψ.hasDerivAt inx)
  have e₄ := hp.unique (HasDerivAt.comp (h := fun v => x - s v) v hψ.hasDerivAt inv)
  have e₅ : p = θ * m := by rw [e₄, e₃]; ring
  refine ⟨e₅, ?_⟩
  rw [e₅, mul_div_cancel_right₀ _ steep, e₁, e₂]
  ring

/-- Theorem 11 at two stresses `x₁` and `x₂` and one temperature. The ratio `p/m` is the same. -/
theorem sameRatio {s ψ : ℝ → ℝ} {x₁ x₂ v m₁ m₂ p₁ p₂ θ : ℝ} (hs : HasDerivAt s (-θ) v)
    (h₁ : DifferentiableAt ℝ ψ (x₁ - s v)) (h₂ : DifferentiableAt ℝ ψ (x₂ - s v))
    (hm₁ : HasDerivAt (fun x => ψ (x - s v)) m₁ x₁) (hm₂ : HasDerivAt (fun x => ψ (x - s v)) m₂ x₂)
    (hp₁ : HasDerivAt (fun v => ψ (x₁ - s v)) p₁ v) (hp₂ : HasDerivAt (fun v => ψ (x₂ - s v)) p₂ v)
    (n₁ : m₁ ≠ 0) (n₂ : m₂ ≠ 0) : p₁ / m₁ = p₂ / m₂ := by
  have one : ∀ {x m p : ℝ}, DifferentiableAt ℝ ψ (x - s v) → HasDerivAt (fun x => ψ (x - s v)) m x →
      HasDerivAt (fun v => ψ (x - s v)) p v → m ≠ 0 → p / m = θ := fun {x m p} h hm hp nz => by
    have inv : HasDerivAt (fun v => x - s v) θ v := by simpa using hs.const_sub x
    have e₁ := hm.unique
      (HasDerivAt.comp (h := fun x => x - s v) x h.hasDerivAt ((hasDerivAt_id' x).sub_const _))
    have e₂ := hp.unique (HasDerivAt.comp (h := fun v => x - s v) v h.hasDerivAt inv)
    rw [div_eq_iff nz, e₁, e₂]; ring
  rw [one h₁ hm₁ hp₁ n₁, one h₂ hm₂ hp₂ n₂]

/-- **Theorem 7 (strength of the initial state).** If the creep rate depends on the stress `σ` and
the strength `S₀` through `σ^k F(σ/S₀)`, its exponent is `n` in `σ` and `-(n - k)` in `S₀`. -/
theorem initial {d k n x y : ℝ} {F : ℝ → ℝ} (hF : DifferentiableAt ℝ F (x - y))
    (hn : HasDerivAt (fun x => d + k * x + F (x - y)) n x) :
    HasDerivAt (fun y => d + k * x + F (x - y)) (-(n - k)) y := by
  have a := (((hasDerivAt_id' x).const_mul k).const_add d).add
    (HasDerivAt.comp (h := fun x => x - y) x hF.hasDerivAt ((hasDerivAt_id' x).sub_const y))
  have e := hn.unique a
  have b := (HasDerivAt.comp (h := fun y => x - y) y hF.hasDerivAt
    ((hasDerivAt_id' y).const_sub x)).const_add (d + k * x)
  exact b.congr_deriv (by rw [e]; ring)

end StrengthEvolution
