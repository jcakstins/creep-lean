module

public import RuptureTimeScale.TwoFactors

/-!
# Apparent exponents and activation energies

The exponents and the activation energies of the creep rate and of the inverse time to rupture, from
the factors and the strength (Theorems A5, B1 to B4 and D2). `w` and `v` are values of `1/(R T)`,
and the factors and the strength are functions of it.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace RuptureTimeScale

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The apparent exponent `n` and the apparent activation energy `Q` of a rate `r σ v` at the stress
`σ` and the temperature `1/(R v)`: `n = ∂ ln r/∂ ln σ` and `Q = -∂ ln r/∂v` at constant stress. For
rupture `r` is `1/tr`. -/
structure Apparent (r : ℝ → ℝ → ℝ) (σ v n Q : ℝ) : Prop where
  /-- The exponent `n` is the derivative of `ln r` in `ln σ` at constant temperature. -/
  stress : HasDerivAt (fun x => log (r (exp x) v)) n (log σ)
  /-- The activation energy `Q` is the negative derivative of `ln r` in `v` at constant stress. -/
  heat : HasDerivAt (fun w => log (r σ w)) (-Q) v

/-- Derivatives in `v = 1/(R T)` are activation energies: `-dF/dv = Q` is the same as
`dF/dT = Q/(R T²)`. -/
theorem inTemperature {F : ℝ → ℝ} {Q R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt F (-Q) (1 / (R * T)) ↔
    HasDerivAt (fun T => F (1 / (R * T))) (Q / (R * T ^ 2)) T := by
  have inverse {u : ℝ} (hu : 0 < u) :
      HasDerivAt (fun u => 1 / (R * u)) (-R / (R * u) ^ 2) u := by
    simpa using (((hasDerivAt_id' u).const_mul R).fun_inv (mul_pos hR hu).ne')
  have v : 0 < 1 / (R * T) := by positivity
  have back : ∀ u : ℝ, 1 / (R * (1 / (R * u))) = u := fun u => by field_simp
  constructor <;> intro h
  · exact (HasDerivAt.comp (h := fun u => 1 / (R * u)) T h (inverse hT)).congr_deriv (by field_simp)
  · generalize hG : (fun T => F (1 / (R * T))) = G at h
    have e : ∀ u, F u = G (1 / (R * u)) := fun u => by simp only [← hG, back]
    have h' : HasDerivAt G (Q / (R * T ^ 2)) (1 / (R * (1 / (R * T)))) := by rwa [back]
    exact ((HasDerivAt.comp (h := fun u => 1 / (R * u)) (1 / (R * T)) h'
      (inverse v)).congr_of_eventuallyEq (.of_forall e)).congr_deriv (by field_simp)

/-- A rate with one factor `D` and one strength `s` near the stress `σ` and the temperature
`1/(R v)`: `r = D Φ(σ/s)`. `D`, `s` and `Φ` are positive there. -/
structure Scaled (D s Φ : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (σ v : ℝ) : Prop where
  /-- The stress is positive. -/
  stress : 0 < σ
  /-- The factor is positive at the temperatures near `1/(R v)`. -/
  factor : ∀ᶠ w in 𝓝 v, 0 < D w
  /-- The strength is positive at the temperatures near `1/(R v)`. -/
  strength : ∀ᶠ w in 𝓝 v, 0 < s w
  /-- The function of the reduced stress is positive near `σ/s`. -/
  shape : ∀ᶠ y in 𝓝 (σ / s v), 0 < Φ y
  /-- The rate has the form `D Φ(σ/s)` near the stress and the temperature. -/
  law : ∀ᶠ p : ℝ × ℝ in 𝓝 (σ, v), r p.1 p.2 = D p.2 * Φ (p.1 / s p.2)

/-- **Theorem A5 (from the tests to the rates).** All pairs `(stress, v)` near `(σ, v)` are creep
tests on one steel. Either one factor multiplies the creep rate and the change of the state, or the
criterion of rupture does not contain the creep strain. Then the minimum creep rate has the factor
`Dc` and the inverse of the time to rupture the factor `Ds`, both with the strength `s`. -/
theorem fromTests {L : Steel V} {Dc Ds s : ℝ → ℝ} {σ v : ℝ} {P : Set (ℝ × ℝ)} {x : ℝ → ℝ → ℝ → V}
    {e : ℝ → ℝ → ℝ → ℝ} {tr r : ℝ → ℝ → ℝ} (near : P ∈ 𝓝 (σ, v)) (hσ : 0 < σ)
    (kind : (∀ w, Dc w = Ds w) ∨ Strainless L) (hc : ∀ p ∈ P, 0 < Dc p.2) (hs : ∀ p ∈ P, 0 < Ds p.2)
    (strength : ∀ p ∈ P, 0 < s p.2)
    (reg : ∀ p ∈ P, LocallyLipschitzOn L.region (L.change (p.1 / s p.2)))
    (test : ∀ p ∈ P, Test L (Dc p.2) (Ds p.2) (p.1 / s p.2) (x p.1 p.2) (e p.1 p.2) (tr p.1 p.2))
    (min : ∀ p ∈ P, MinRate L (Dc p.2) (p.1 / s p.2) (x p.1 p.2) (tr p.1 p.2) (r p.1 p.2))
    (pos : ∀ p ∈ P, 0 < r p.1 p.2) :
    ∃ Φ Θ : ℝ → ℝ, Scaled Dc s Φ r σ v ∧ Scaled Ds s Θ (fun σ v => 1 / tr σ v) σ v := by
  have two : ∀ p ∈ P, ∀ q ∈ P, p.1 / s p.2 = q.1 / s q.2 →
      1 / tr p.1 p.2 / Ds p.2 = 1 / tr q.1 q.2 / Ds q.2 ∧
      r p.1 p.2 / Dc p.2 = r q.1 q.2 / Dc q.2 := fun p hp q hq same => by
    have b := test q hq
    have n := min q hq
    rw [← same] at b n
    obtain ⟨times, states⟩ : Ds p.2 * tr p.1 p.2 = Ds q.2 * tr q.1 q.2 ∧
        ∀ u ∈ Icc 0 (Ds p.2 * tr p.1 p.2), x p.1 p.2 (u / Ds p.2) = x q.1 q.2 (u / Ds q.2) := by
      rcases kind with one | free
      · have a := test p hp
        rw [one] at a b
        have c := commonFactor (x₁ := x p.1 p.2) (x₂ := x q.1 q.2) (hs p hp) (hs q hq)
          (reg p hp) a b
        exact ⟨c.1, fun u hu => (c.2 u hu).1⟩
      · exact twoFactors free (hs p hp) (hs q hq) (reg p hp) (test p hp) b
    exact ⟨by rw [div_div, div_div, mul_comm (tr p.1 p.2), times, mul_comm],
      sameMinimum (x₁ := x p.1 p.2) (x₂ := x q.1 q.2) (hc p hp) (hc q hq) (hs p hp) (hs q hq)
        times states (min p hp) n⟩
  have life : ∀ p ∈ P, 0 < tr p.1 p.2 := fun p hp => by
    obtain ⟨t, ht, -⟩ := (min p hp).1
    exact ht.1.trans_lt ht.2
  obtain ⟨Θ, hΘ⟩ := isFunction (k := fun p : ℝ × ℝ => p.1 / s p.2)
    (F := fun p => 1 / tr p.1 p.2 / Ds p.2) fun p hp q hq same => (two p hp q hq same).1
  obtain ⟨Φ, hΦ⟩ := isFunction (k := fun p : ℝ × ℝ => p.1 / s p.2)
    (F := fun p => r p.1 p.2 / Dc p.2) fun p hp q hq same => (two p hp q hq same).2
  have here : (σ, v) ∈ P := mem_of_mem_nhds near
  have sv := strength _ here
  have column : ∀ᶠ w in 𝓝 v, (σ, w) ∈ P :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually_mem
      (by simpa using near)
  have row : ∀ᶠ y in 𝓝 (σ / s v), (y * s v, v) ∈ P := by
    have c : ContinuousAt (fun y : ℝ => (y * s v, v)) (σ / s v) := by fun_prop
    exact c.eventually_mem (by simpa [div_mul_cancel₀ _ sv.ne'] using near)
  refine ⟨Φ, Θ,
    ⟨hσ, column.mono fun w hw => hc _ hw, column.mono fun w hw => strength _ hw,
      row.mono fun y hy => ?_, eventually_of_mem near fun p hp => ?_⟩,
    ⟨hσ, column.mono fun w hw => hs _ hw, column.mono fun w hw => strength _ hw,
      row.mono fun y hy => ?_, eventually_of_mem near fun p hp => ?_⟩⟩
  · have a := hΦ _ hy
    simp only [mul_div_cancel_right₀ _ sv.ne'] at a
    rw [← a]; exact div_pos (pos _ hy) (hc _ hy)
  · rw [← hΦ p hp, mul_div_cancel₀ _ (hc p hp).ne']
  · have a := hΘ _ hy
    simp only [mul_div_cancel_right₀ _ sv.ne'] at a
    rw [← a]; exact div_pos (one_div_pos.2 (life _ hy)) (hs _ hy)
  · rw [← hΘ p hp, mul_div_cancel₀ _ (hs p hp).ne']

/-- The strength is differentiable if its logarithm is. -/
theorem strengthDeriv {s : ℝ → ℝ} {v θ : ℝ} (pos : ∀ᶠ w in 𝓝 v, 0 < s w)
    (h : HasDerivAt (fun w => log (s w)) θ v) : HasDerivAt s (s v * θ) v := by
  have e : (fun w => exp (log (s w))) =ᶠ[𝓝 v] s := pos.mono fun w hw => exp_log hw
  simpa [exp_log pos.self_of_nhds] using h.exp.congr_of_eventuallyEq e.symm

/-- **Theorem B1 (apparent values).** The rate is `r = D(T) Φ(σ/s(T))`. `Q_D = -d ln D/dv` is the
activation energy of the factor and `θ = d ln s/dv` that of the strength, which is positive if the
strength decreases with temperature. Then the apparent exponent is `n = y Φ'(y)/Φ(y)` at
`y = σ/s(T)`, and the apparent activation energy at constant stress is `Q = Q_D + θ n`. -/
theorem apparent {D s Φ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {σ v Φ' QD θ : ℝ} (h : Scaled D s Φ r σ v)
    (hΦ : HasDerivAt Φ Φ' (σ / s v)) (hD : HasDerivAt (fun w => log (D w)) (-QD) v)
    (hs : HasDerivAt (fun w => log (s w)) θ v) :
    Apparent r σ v (σ / s v * Φ' / Φ (σ / s v)) (QD + θ * (σ / s v * Φ' / Φ (σ / s v))) := by
  have sv := h.strength.self_of_nhds
  have Φv := h.shape.self_of_nhds
  have ds := strengthDeriv h.strength hs
  constructor
  · have inner : HasDerivAt (fun x => exp x / s v) (σ / s v) (log σ) := by
      simpa [exp_log h.stress] using (hasDerivAt_exp (log σ)).div_const (s v)
    have outer : HasDerivAt (fun x => log (Φ (exp x / s v)))
        (Φ' * (σ / s v) / Φ (σ / s v)) (log σ) := by
      have a : HasDerivAt Φ Φ' (exp (log σ) / s v) := by rwa [exp_log h.stress]
      have b := (HasDerivAt.comp (h := fun x => exp x / s v) (log σ) a inner).log
        (by simpa [exp_log h.stress] using Φv.ne')
      simpa [exp_log h.stress] using b
    have law : ∀ᶠ x in 𝓝 (log σ), r (exp x) v = D v * Φ (exp x / s v) := by
      have c : ContinuousAt (fun x : ℝ => (exp x, v)) (log σ) := by fun_prop
      exact c.eventually (by simpa [exp_log h.stress] using h.law)
    have shape : ∀ᶠ x in 𝓝 (log σ), 0 < Φ (exp x / s v) :=
      inner.continuousAt.eventually (by simpa [exp_log h.stress] using h.shape)
    refine ((outer.const_add (log (D v))).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [law, shape] with x l p
    rw [l, log_mul h.factor.self_of_nhds.ne' p.ne']
  · have inner : HasDerivAt (fun w => σ / s w) (-(σ / s v * θ)) v :=
      ((hasDerivAt_const v σ).fun_div ds sv.ne').congr_deriv (by field_simp; ring)
    have outer := (HasDerivAt.comp (h := fun w => σ / s w) v hΦ inner).log Φv.ne'
    have law : ∀ᶠ w in 𝓝 v, r σ w = D w * Φ (σ / s w) := by
      have c : ContinuousAt (fun w : ℝ => (σ, w)) v := by fun_prop
      exact c.eventually h.law
    have shape : ∀ᶠ w in 𝓝 v, 0 < Φ (σ / s w) := inner.continuousAt.eventually h.shape
    refine ((hD.add outer).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [law, shape, h.factor] with w l p d
      rw [l, log_mul d.ne' p.ne']; rfl
    · simp only [Function.comp]; ring

/-- The apparent values are unique. -/
theorem Apparent.unique {r : ℝ → ℝ → ℝ} {σ v n Q n' Q' : ℝ} (a : Apparent r σ v n Q)
    (b : Apparent r σ v n' Q') : n = n' ∧ Q = Q' :=
  ⟨a.stress.unique b.stress, neg_inj.1 (a.heat.unique b.heat)⟩

/-- **Theorem D2 (two factors, equal stress).** The creep rate has the factor `D₁` with the
activation energy `Q₁`, the inverse of the time to rupture the factor `D₂` with `Q₂`, both with the
strength `s`. At one stress and temperature, with the apparent values `n`, `Q` of the creep rate and
`nt`, `Qt` of `1/tr`, `Q = Q₁ + θ n` and `Qt = Q₂ + θ nt`. -/
theorem twoEnergies {D₁ D₂ s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v Q₁ Q₂ θ n Q nt Qt : ℝ}
    (creep : Scaled D₁ s Φ r σ v) (life : Scaled D₂ s Θ (fun σ v => 1 / tr σ v) σ v)
    (hΦ : DifferentiableAt ℝ Φ (σ / s v)) (hΘ : DifferentiableAt ℝ Θ (σ / s v))
    (h₁ : HasDerivAt (fun w => log (D₁ w)) (-Q₁) v) (h₂ : HasDerivAt (fun w => log (D₂ w)) (-Q₂) v)
    (hs : HasDerivAt (fun w => log (s w)) θ v) (a : Apparent r σ v n Q)
    (b : Apparent (fun σ v => 1 / tr σ v) σ v nt Qt) :
    Q = Q₁ + θ * n ∧ Qt = Q₂ + θ * nt ∧ Q - Qt = Q₁ - Q₂ + θ * (n - nt) := by
  obtain ⟨e₁, e₂⟩ := a.unique (apparent creep hΦ.hasDerivAt h₁ hs)
  obtain ⟨f₁, f₂⟩ := b.unique (apparent life hΘ.hasDerivAt h₂ hs)
  rw [← e₁] at e₂
  rw [← f₁] at f₂
  exact ⟨e₂, f₂, by rw [e₂, f₂]; ring⟩

/-- **Theorem B2 (one factor, equal stress).** The creep rate and the inverse of the time to rupture
have the same factor `D` and the same strength `s`. At one stress and temperature
`Q - Qt = θ (n - nt)` with `θ = d ln s/dv`. If `θ ≠ 0`, the activation energies are equal exactly
where the exponents are equal. -/
theorem difference {D s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v QD θ n Q nt Qt : ℝ}
    (creep : Scaled D s Φ r σ v) (life : Scaled D s Θ (fun σ v => 1 / tr σ v) σ v)
    (hΦ : DifferentiableAt ℝ Φ (σ / s v)) (hΘ : DifferentiableAt ℝ Θ (σ / s v))
    (hD : HasDerivAt (fun w => log (D w)) (-QD) v) (hs : HasDerivAt (fun w => log (s w)) θ v)
    (a : Apparent r σ v n Q) (b : Apparent (fun σ v => 1 / tr σ v) σ v nt Qt) :
    Q - Qt = θ * (n - nt) ∧ (θ ≠ 0 → (Q = Qt ↔ n = nt)) := by
  have e : Q - Qt = θ * (n - nt) := by simpa using (twoEnergies creep life hΦ hΘ hD hD hs a b).2.2
  refine ⟨e, fun z => ⟨fun q => ?_, fun m => ?_⟩⟩
  · rw [q, sub_self] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left z)
  · rw [m, sub_self, mul_zero] at e
    exact sub_eq_zero.1 e

/-- **Theorem B3 (two stresses).** At two stresses and one temperature, `(Q - Qt)/(n - nt)` has the
same value `θ` if the exponents of the creep rate and of `1/tr` differ at both. -/
theorem sameRatio {D s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ}
    {σ₁ σ₂ v QD θ n₁ Q₁ nt₁ Qt₁ n₂ Q₂ nt₂ Qt₂ : ℝ} (c₁ : Scaled D s Φ r σ₁ v)
    (l₁ : Scaled D s Θ (fun σ v => 1 / tr σ v) σ₁ v) (c₂ : Scaled D s Φ r σ₂ v)
    (l₂ : Scaled D s Θ (fun σ v => 1 / tr σ v) σ₂ v) (hΦ₁ : DifferentiableAt ℝ Φ (σ₁ / s v))
    (hΘ₁ : DifferentiableAt ℝ Θ (σ₁ / s v)) (hΦ₂ : DifferentiableAt ℝ Φ (σ₂ / s v))
    (hΘ₂ : DifferentiableAt ℝ Θ (σ₂ / s v)) (hD : HasDerivAt (fun w => log (D w)) (-QD) v)
    (hs : HasDerivAt (fun w => log (s w)) θ v) (a₁ : Apparent r σ₁ v n₁ Q₁)
    (b₁ : Apparent (fun σ v => 1 / tr σ v) σ₁ v nt₁ Qt₁) (a₂ : Apparent r σ₂ v n₂ Q₂)
    (b₂ : Apparent (fun σ v => 1 / tr σ v) σ₂ v nt₂ Qt₂) (h₁ : n₁ ≠ nt₁) (h₂ : n₂ ≠ nt₂) :
    (Q₁ - Qt₁) / (n₁ - nt₁) = θ ∧ (Q₂ - Qt₂) / (n₂ - nt₂) = θ := by
  rw [(difference c₁ l₁ hΦ₁ hΘ₁ hD hs a₁ b₁).1, (difference c₂ l₂ hΦ₂ hΘ₂ hD hs a₂ b₂).1]
  exact ⟨mul_div_cancel_right₀ _ (sub_ne_zero.2 h₁), mul_div_cancel_right₀ _ (sub_ne_zero.2 h₂)⟩

/-- A condition near `(σ, v)` holds along the tests with `σ/s(T)` constant. -/
theorem alongRatio {s : ℝ → ℝ} {σ v : ℝ} {p : ℝ → ℝ → Prop} (sv : 0 < s v) (hs : ContinuousAt s v)
    (h : ∀ᶠ q : ℝ × ℝ in 𝓝 (σ, v), p q.1 q.2) : ∀ᶠ w in 𝓝 v, p (σ / s v * s w) w := by
  have c : ContinuousAt (fun w => (σ / s v * s w, w)) v := by fun_prop
  refine c.eventually (p := fun q : ℝ × ℝ => p q.1 q.2) ?_
  simpa only [div_mul_cancel₀ _ sv.ne'] using h

/-- **Theorem B4 (constant ratio).** If the stress changes with temperature in proportion to the
strength, so that `σ/s(T)` is constant, the activation energy of the rate `r = D(T) Φ(σ/s(T))` is
that of the factor `D`, whatever the exponent is. With the same factor the creep rate and `1/tr`
have the same activation energy. `Φ` need not be differentiable. -/
theorem constantRatio {D s Φ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {σ v QD : ℝ} (h : Scaled D s Φ r σ v)
    (hs : ContinuousAt s v) (hD : HasDerivAt (fun w => log (D w)) (-QD) v) :
    HasDerivAt (fun w => log (r (σ / s v * s w) w)) (-QD) v := by
  refine (hD.add_const (log (Φ (σ / s v)))).congr_of_eventuallyEq ?_
  filter_upwards [alongRatio (p := fun a w => r a w = D w * Φ (a / s w)) h.strength.self_of_nhds hs
    h.law, h.factor, h.strength] with w l d p
  rw [l, mul_div_cancel_right₀ _ p.ne', log_mul d.ne' h.shape.self_of_nhds.ne']

/-- Theorem B4 for a strength that is proportional to the elastic modulus `E`, at constant `σ/E`. -/
theorem constantModulusRatio {D s E Φ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {σ v QD c : ℝ}
    (h : Scaled D s Φ r σ v) (hc : ∀ᶠ w in 𝓝 v, s w = c * E w) (hE : ContinuousAt E v)
    (hD : HasDerivAt (fun w => log (D w)) (-QD) v) :
    HasDerivAt (fun w => log (r (σ / E v * E w) w)) (-QD) v := by
  have hs : ContinuousAt s v := (hE.const_mul c).congr (hc.mono fun w e => e.symm)
  have sv := h.strength.self_of_nhds
  rw [hc.self_of_nhds] at sv
  have c0 : c ≠ 0 := left_ne_zero_of_mul sv.ne'
  have E0 : E v ≠ 0 := right_ne_zero_of_mul sv.ne'
  refine (constantRatio h hs hD).congr_of_eventuallyEq ?_
  filter_upwards [hc] with w e
  rw [e, hc.self_of_nhds]
  congr 2
  field_simp

end RuptureTimeScale
