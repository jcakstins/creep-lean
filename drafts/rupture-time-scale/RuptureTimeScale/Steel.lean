module

public import Mathlib

/-!
# One factor of all rates

A steel with any number of state variables, a creep test on it, and the factor that multiplies the
creep rate and the change of the state (Statement A, Theorems A1 to A4 and A6).
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace RuptureTimeScale

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A steel. The state `x` of the microstructure lies in `V`, which can have any number of
variables. `change y x` is the rate of change of the state, `creep y x` the creep rate and
`broken y x e` the criterion of rupture, all at the reduced stress `y` and for the factors 1. `e` is
the creep strain. `region` contains the states before rupture, and `start` is the initial state.
Nothing in here depends on the temperature. -/
structure Steel (V : Type*) where
  /-- The states that the steel can have before rupture. -/
  region : Set V
  /-- The rate of change of the state `x` at the reduced stress `y`, for the factor `Ds = 1`. -/
  change : ℝ → V → V
  /-- The creep rate in the state `x` at the reduced stress `y`, for the factor `Dc = 1`. -/
  creep : ℝ → V → ℝ
  /-- The criterion of rupture at the reduced stress `y`, in the state `x`, at the creep strain
  `e`. -/
  broken : ℝ → V → ℝ → Prop
  /-- The state at the start of every test. -/
  start : V

/-- A creep test at constant stress and temperature, with the reduced stress `y`, the factor `Dc` of
the creep rate and the factor `Ds` of the change of state. `x t` is the state and `e t` the creep
strain at the time `t`. The time to rupture `tr` is the first time at which the criterion is met.
The derivatives are those from the right, and at the moment of rupture only continuity is
required. -/
structure Test (L : Steel V) (Dc Ds y : ℝ) (x : ℝ → V) (e : ℝ → ℝ) (tr : ℝ) : Prop where
  /-- The state changes at the rate of the law, multiplied by `Ds`. -/
  state : ∀ t ∈ Ico 0 tr, HasDerivWithinAt x (Ds • L.change y (x t)) (Ici t) t
  /-- The creep rate is that of the law, multiplied by `Dc`. -/
  strain : ∀ t ∈ Ico 0 tr, HasDerivWithinAt e (Dc * L.creep y (x t)) (Ici t) t
  /-- Before rupture the state is one that the steel can have. -/
  inside : ∀ t ∈ Ico 0 tr, x t ∈ L.region
  /-- The state is continuous up to rupture. -/
  contState : ContinuousOn x (Icc 0 tr)
  /-- The creep strain is continuous up to rupture. -/
  contStrain : ContinuousOn e (Icc 0 tr)
  /-- The test starts in the initial state of the steel. -/
  startState : x 0 = L.start
  /-- The creep strain is 0 at the start. -/
  startStrain : e 0 = 0
  /-- The criterion of rupture is met at the time `tr` and not before. -/
  rupture : IsLeast {t | 0 ≤ t ∧ L.broken y (x t) (e t)} tr

/-- `r` is the minimum creep rate of a test: the smallest value of the creep rate before rupture,
which is reached. -/
def MinRate (L : Steel V) (Dc y : ℝ) (x : ℝ → V) (tr r : ℝ) : Prop :=
  IsLeast ((fun t => Dc * L.creep y (x t)) '' Ico 0 tr) r

/-- The criterion of rupture does not contain the creep strain. -/
def Strainless (L : Steel V) : Prop := ∀ y x e e', L.broken y x e → L.broken y x e'

/-- **Regular law.** A law that is continuously differentiable on an open region meets the condition
of the theorems below: it is Lipschitz continuous near every state of the region. -/
theorem regular {L : Steel V} {y : ℝ} (hs : IsOpen L.region)
    (h : ContDiffOn ℝ 1 (L.change y) L.region) : LocallyLipschitzOn L.region (L.change y) := by
  intro a ha
  obtain ⟨K, t, ht, hK⟩ := (h.contDiffAt (hs.mem_nhds ha)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- **Theorem A1 (scaling of time).** If both factors are multiplied by `c > 0`, the states and
creep strains of a test are passed `c` times as fast, and the time to rupture is divided by `c`. -/
theorem timeScale {L : Steel V} {Dc Ds y c tr : ℝ} {x : ℝ → V} {e : ℝ → ℝ} (hc : 0 < c)
    (h : Test L Dc Ds y x e tr) :
    Test L (c * Dc) (c * Ds) y (fun t => x (c * t)) (fun t => e (c * t)) (tr / c) := by
  have into : ∀ {t}, t ∈ Ico 0 (tr / c) → c * t ∈ Ico 0 tr := fun {t} ht =>
    ⟨mul_nonneg hc.le ht.1, by have := (lt_div_iff₀ hc).1 ht.2; linarith⟩
  have into' : MapsTo (fun t => c * t) (Icc 0 (tr / c)) (Icc 0 tr) := fun t ht =>
    ⟨mul_nonneg hc.le ht.1, by have := (le_div_iff₀ hc).1 ht.2; linarith⟩
  have line : ∀ t, HasDerivWithinAt (fun t => c * t) c (Ici t) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
  have right : ∀ t, MapsTo (fun t => c * t) (Ici t) (Ici (c * t)) :=
    fun t u hu => mul_le_mul_of_nonneg_left hu hc.le
  have cont : ContinuousOn (fun t => c * t) (Icc 0 (tr / c)) :=
    (continuous_const.mul continuous_id).continuousOn
  have back : c * (tr / c) = tr := mul_div_cancel₀ _ hc.ne'
  exact
    { state := fun t ht => ((h.state _ (into ht)).scomp t (line t) (right t)).congr_deriv
        (by rw [smul_smul])
      strain := fun t ht =>
        ((h.strain _ (into ht)).scomp t (line t) (right t)).congr_deriv
        (by rw [smul_eq_mul, mul_assoc])
      inside := fun t ht => h.inside _ (into ht)
      contState := h.contState.comp cont into'
      contStrain := h.contStrain.comp cont into'
      startState := by simpa using h.startState
      startStrain := by simpa using h.startStrain
      rupture := ⟨⟨div_nonneg h.rupture.1.1 hc.le, by simpa only [back] using h.rupture.1.2⟩,
        fun t ht => (div_le_iff₀ hc).2 (by
          rw [mul_comm]
          exact h.rupture.2 ⟨mul_nonneg hc.le ht.1, ht.2⟩)⟩ }

/-- Uniqueness. Two tests with the same reduced stress and the same factor `Ds` have the same states
as long as neither has ruptured. -/
theorem sameState {L : Steel V} {Dc₁ Dc₂ Ds y t₁ t₂ U : ℝ} {x₁ x₂ : ℝ → V} {e₁ e₂ : ℝ → ℝ}
    (reg : LocallyLipschitzOn L.region (L.change y)) (one : Test L Dc₁ Ds y x₁ e₁ t₁)
    (two : Test L Dc₂ Ds y x₂ e₂ t₂) (h₁ : U ≤ t₁) (h₂ : U ≤ t₂) : EqOn x₁ x₂ (Icc 0 U) := by
  have start : x₁ 0 = x₂ 0 := one.startState.trans two.startState.symm
  have open' : EqOn x₁ x₂ (Ico 0 U) := fun u hu => by
    have sub₁ : Icc 0 u ⊆ Ico 0 t₁ := fun w hw => ⟨hw.1, hw.2.trans_lt (hu.2.trans_le h₁)⟩
    have sub₂ : Icc 0 u ⊆ Ico 0 t₂ := fun w hw => ⟨hw.1, hw.2.trans_lt (hu.2.trans_le h₂)⟩
    have c₁ := one.contState.mono (sub₁.trans Ico_subset_Icc_self)
    have c₂ := two.contState.mono (sub₂.trans Ico_subset_Icc_self)
    -- the states passed until `u` form a compact set, on which the law is Lipschitz continuous
    obtain ⟨K, hK⟩ :=
      (reg.mono (union_subset (image_subset_iff.2 fun w hw => one.inside w (sub₁ hw))
        (image_subset_iff.2 fun w hw => two.inside w (sub₂ hw)))).exists_lipschitzOnWith_of_compact
      ((isCompact_Icc.image_of_continuousOn c₁).union (isCompact_Icc.image_of_continuousOn c₂))
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ z => Ds • L.change y z)
      (s := fun _ => x₁ '' Icc 0 u ∪ x₂ '' Icc 0 u) (K := ‖Ds‖₊ * K)
      (fun _ _ => (lipschitzWith_smul Ds).comp_lipschitzOnWith hK)
      c₁ (fun w hw => one.state w (sub₁ (Ico_subset_Icc_self hw)))
      (fun w hw => .inl (mem_image_of_mem _ (Ico_subset_Icc_self hw)))
      c₂ (fun w hw => two.state w (sub₂ (Ico_subset_Icc_self hw)))
      (fun w hw => .inr (mem_image_of_mem _ (Ico_subset_Icc_self hw))) start ⟨hu.1, le_rfl⟩
  rcases lt_trichotomy U 0 with n | z | p
  · intro u hu; exact absurd (hu.1.trans hu.2) n.not_ge
  · intro u hu
    have : u = 0 := le_antisymm (hu.2.trans z.le) hu.1
    rw [this, start]
  · exact open'.of_subset_closure (one.contState.mono (Icc_subset_Icc_right h₁))
      (two.contState.mono (Icc_subset_Icc_right h₂)) Ico_subset_Icc_self (by rw [closure_Ico p.ne])

/-- The creep strains are the same as well if the factor `Dc` is the same. -/
theorem sameStrain {L : Steel V} {Dc Ds y t₁ t₂ U : ℝ} {x₁ x₂ : ℝ → V} {e₁ e₂ : ℝ → ℝ}
    (reg : LocallyLipschitzOn L.region (L.change y)) (one : Test L Dc Ds y x₁ e₁ t₁)
    (two : Test L Dc Ds y x₂ e₂ t₂) (h₁ : U ≤ t₁) (h₂ : U ≤ t₂) : EqOn e₁ e₂ (Icc 0 U) := by
  have same := sameState reg one two h₁ h₂
  exact eq_of_has_deriv_right_eq (fun t ht => one.strain t ⟨ht.1, ht.2.trans_le h₁⟩)
    (fun t ht => by rw [same (Ico_subset_Icc_self ht)]; exact two.strain t ⟨ht.1, ht.2.trans_le h₂⟩)
    (one.contStrain.mono (Icc_subset_Icc_right h₁)) (two.contStrain.mono (Icc_subset_Icc_right h₂))
    (one.startStrain.trans two.startStrain.symm)

/-- Two criteria that agree until the earlier of the two times at which they are first met are first
met at the same time. -/
theorem firstTime {A B : ℝ → Prop} {a b : ℝ} (hA : IsLeast {t | 0 ≤ t ∧ A t} a)
    (hB : IsLeast {t | 0 ≤ t ∧ B t} b) (same : ∀ t, 0 ≤ t → t ≤ a → t ≤ b → (A t ↔ B t)) :
    a = b := by
  rcases le_total a b with l | l
  · exact le_antisymm l (hB.2 ⟨hA.1.1, (same a hA.1.1 le_rfl l).1 hA.1.2⟩)
  · exact le_antisymm (hA.2 ⟨hB.1.1, (same b hB.1.1 l le_rfl).2 hB.1.2⟩) l

/-- **Theorem A2 (one factor).** Two tests have the same reduced stress `y = σ/s(T)` and the factors
`D₁` and `D₂`, each of which multiplies the creep rate and the change of the state. Then `D tr` is
the same in both, and at equal `D t` both have the same state and the same creep strain. -/
theorem commonFactor {L : Steel V} {D₁ D₂ y t₁ t₂ : ℝ} {x₁ x₂ : ℝ → V} {e₁ e₂ : ℝ → ℝ} (h₁ : 0 < D₁)
    (h₂ : 0 < D₂) (reg : LocallyLipschitzOn L.region (L.change y)) (one : Test L D₁ D₁ y x₁ e₁ t₁)
    (two : Test L D₂ D₂ y x₂ e₂ t₂) :
    D₁ * t₁ = D₂ * t₂ ∧ ∀ u ∈ Icc 0 (D₁ * t₁), x₁ (u / D₁) = x₂ (u / D₂) ∧
    e₁ (u / D₁) = e₂ (u / D₂) := by
  -- both tests in the time `u = D t`
  have a := timeScale (inv_pos.2 h₁) one
  have b := timeScale (inv_pos.2 h₂) two
  rw [inv_mul_cancel₀ h₁.ne', div_inv_eq_mul, mul_comm t₁] at a
  rw [inv_mul_cancel₀ h₂.ne', div_inv_eq_mul, mul_comm t₂] at b
  have times : D₁ * t₁ = D₂ * t₂ := firstTime a.rupture b.rupture fun t h l₁ l₂ => by
    have p := sameState reg a b l₁ l₂ ⟨h, le_rfl⟩
    have q := sameStrain reg a b l₁ l₂ ⟨h, le_rfl⟩
    simp only at p q
    rw [p, q]
  refine ⟨times, fun u hu => ?_⟩
  have p := sameState reg a b le_rfl times.le hu
  have q := sameStrain reg a b le_rfl times.le hu
  simp only [inv_mul_eq_div] at p q
  exact ⟨p, q⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Equal states at equal `Ds t` give equal minimum creep rates divided by `Dc`. -/
theorem sameMinimum {L : Steel V} {Dc₁ Dc₂ Ds₁ Ds₂ y t₁ t₂ r₁ r₂ : ℝ} {x₁ x₂ : ℝ → V}
    (hc₁ : 0 < Dc₁) (hc₂ : 0 < Dc₂) (hs₁ : 0 < Ds₁) (hs₂ : 0 < Ds₂) (times : Ds₁ * t₁ = Ds₂ * t₂)
    (states : ∀ u ∈ Icc 0 (Ds₁ * t₁), x₁ (u / Ds₁) = x₂ (u / Ds₂)) (m₁ : MinRate L Dc₁ y x₁ t₁ r₁)
    (m₂ : MinRate L Dc₂ y x₂ t₂ r₂) : r₁ / Dc₁ = r₂ / Dc₂ := by
  -- a creep rate that is reached in one test is reached in the other, up to the factors
  have le : ∀ {Dc₁ Dc₂ Ds₁ Ds₂ t₁ t₂ r₁ r₂ : ℝ} {x₁ x₂ : ℝ → V},
      0 < Dc₁ → 0 < Dc₂ → 0 < Ds₁ → 0 < Ds₂ → Ds₁ * t₁ = Ds₂ * t₂ →
      (∀ u ∈ Icc 0 (Ds₁ * t₁), x₁ (u / Ds₁) = x₂ (u / Ds₂)) →
      MinRate L Dc₁ y x₁ t₁ r₁ → MinRate L Dc₂ y x₂ t₂ r₂ → r₂ / Dc₂ ≤ r₁ / Dc₁ := by
    intro Dc₁ Dc₂ Ds₁ Ds₂ t₁ t₂ r₁ r₂ x₁ x₂ hc₁ hc₂ hs₁ hs₂ times states m₁ m₂
    obtain ⟨t, ht, rfl⟩ := m₁.1
    have lt : Ds₁ * t < Ds₂ * t₂ := by rw [← times]; exact mul_lt_mul_of_pos_left ht.2 hs₁
    have e := states (Ds₁ * t) ⟨mul_nonneg hs₁.le ht.1, by rw [times]; exact lt.le⟩
    rw [mul_div_cancel_left₀ _ hs₁.ne'] at e
    have low := m₂.2 (mem_image_of_mem _ (show Ds₁ * t / Ds₂ ∈ Ico 0 t₂ from
      ⟨div_nonneg (mul_nonneg hs₁.le ht.1) hs₂.le, (div_lt_iff₀ hs₂).2 (by linarith)⟩))
    simp only [← e] at low
    simp only [mul_div_cancel_left₀ _ hc₁.ne']
    exact (div_le_iff₀ hc₂).2 (by linarith)
  exact le_antisymm
    (le hc₂ hc₁ hs₂ hs₁ times.symm (fun u hu => (states u (by rwa [times])).symm) m₂ m₁)
    (le hc₁ hc₂ hs₁ hs₂ times states m₁ m₂)

/-- A quantity `F` that has one value for each value of `k` is a function of `k`. -/
theorem isFunction {α : Type*} [Nonempty α] {P : Set α} {k F : α → ℝ}
    (h : ∀ p ∈ P, ∀ q ∈ P, k p = k q → F p = F q) : ∃ G : ℝ → ℝ, ∀ p ∈ P, F p = G (k p) :=
  ⟨fun y => F (Function.invFunOn k P y), fun p hp => by
    have e : ∃ q ∈ P, k q = k p := ⟨p, hp, rfl⟩
    exact h p hp _ (Function.invFunOn_mem e) (Function.invFunOn_eq e).symm⟩

/-- **Theorem A3 (one factor, all tests).** `P` is a set of creep tests `(σ, T)` on one steel with
the same initial state. One factor `D(T)` multiplies the creep rate and the change of the state, and
the stress enters only through `σ/s(T)`. Then there are functions `τ` and `ρ` of `σ/s(T)` with
`D tr = τ` and `r = D ρ` for all tests, so that `r tr = ρ τ` is a function of `σ/s(T)`. -/
theorem oneFactor {L : Steel V} {D s : ℝ → ℝ} {P : Set (ℝ × ℝ)} {x : ℝ × ℝ → ℝ → V}
    {e : ℝ × ℝ → ℝ → ℝ} {tr r : ℝ × ℝ → ℝ} (hD : ∀ p ∈ P, 0 < D p.2)
    (reg : ∀ p ∈ P, LocallyLipschitzOn L.region (L.change (p.1 / s p.2)))
    (test : ∀ p ∈ P, Test L (D p.2) (D p.2) (p.1 / s p.2) (x p) (e p) (tr p))
    (min : ∀ p ∈ P, MinRate L (D p.2) (p.1 / s p.2) (x p) (tr p) (r p)) :
    ∃ τ ρ : ℝ → ℝ, ∀ p ∈ P, D p.2 * tr p = τ (p.1 / s p.2) ∧ r p = D p.2 * ρ (p.1 / s p.2) ∧
    r p * tr p = ρ (p.1 / s p.2) * τ (p.1 / s p.2) := by
  have two : ∀ p ∈ P, ∀ q ∈ P, p.1 / s p.2 = q.1 / s q.2 →
      D p.2 * tr p = D q.2 * tr q ∧ r p / D p.2 = r q / D q.2 := fun p hp q hq same => by
    have b := test q hq
    have n := min q hq
    rw [← same] at b n
    have c := commonFactor (hD p hp) (hD q hq) (reg p hp) (test p hp) b
    exact ⟨c.1, sameMinimum (hD p hp) (hD q hq) (hD p hp) (hD q hq) c.1 (fun u hu => (c.2 u hu).1)
      (min p hp) n⟩
  obtain ⟨τ, hτ⟩ := isFunction (k := fun p : ℝ × ℝ => p.1 / s p.2) (F := fun p => D p.2 * tr p)
    fun p hp q hq same => (two p hp q hq same).1
  obtain ⟨ρ, hρ⟩ := isFunction (k := fun p : ℝ × ℝ => p.1 / s p.2) (F := fun p => r p / D p.2)
    fun p hp q hq same => (two p hp q hq same).2
  refine ⟨τ, ρ, fun p hp => ?_⟩
  have z := (hD p hp).ne'
  have a := hτ p hp
  have b : r p = D p.2 * ρ (p.1 / s p.2) := by rw [← hρ p hp]; field_simp
  exact ⟨a, b, by rw [← a]; nth_rw 1 [b]; ring⟩

/-- **Theorem A4 (uniqueness is needed).** For a law that is not locally Lipschitz continuous,
`dx/dt = 2 √x` with `x(0) = 0`, two tests with the same stress, the same factors and the same
initial state rupture at the times 1 and 2. -/
theorem uniquenessNeeded :
    ∃ (L : Steel ℝ) (x₁ x₂ e₁ e₂ : ℝ → ℝ), ¬ LocallyLipschitzOn L.region (L.change 1) ∧
    Test L 1 1 1 x₁ e₁ 1 ∧ Test L 1 1 1 x₂ e₂ 2 := by
  -- by Theorem A2 a regular law does not allow two different times
  suffices h : ∃ (L : Steel ℝ) (x₁ x₂ e₁ e₂ : ℝ → ℝ), Test L 1 1 1 x₁ e₁ 1 ∧ Test L 1 1 1 x₂ e₂ 2 by
    obtain ⟨L, x₁, x₂, e₁, e₂, a, b⟩ := h
    exact ⟨L, x₁, x₂, e₁, e₂, fun reg => by
      have := (commonFactor one_pos one_pos reg a b).1
      norm_num at this, a, b⟩
  have square : ∀ t, HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (t - 1)) t := fun t => by
    simpa using ((hasDerivAt_id' t).sub_const 1).fun_pow 2
  refine ⟨⟨univ, fun _ x => 2 * √x, fun _ _ => 1, fun _ x _ => 1 ≤ x, 0⟩, fun t => t ^ 2,
    fun t => (max 0 (t - 1)) ^ 2, fun t => t, fun t => t, ?_, ?_⟩
  · exact
      { state := fun t ht => by simpa [sqrt_sq ht.1] using (hasDerivAt_pow 2 t).hasDerivWithinAt
        strain := fun t _ => by simpa using (hasDerivAt_id' t).hasDerivWithinAt
        inside := fun _ _ => mem_univ _
        contState := by fun_prop
        contStrain := by fun_prop
        startState := by simp
        startStrain := rfl
        rupture := ⟨⟨zero_le_one, by norm_num⟩, fun t ht => by
          by_contra! l
          have := ht.2
          simp only at this
          nlinarith [ht.1]⟩ }
  · exact
      { state := fun t ht => by
          simp only [sqrt_sq (le_max_left 0 (t - 1)), one_smul]
          rcases lt_or_ge t 1 with l | l
          · have e : (fun t : ℝ => (max 0 (t - 1)) ^ 2) =ᶠ[𝓝 t] fun _ => 0 := by
              filter_upwards [Iio_mem_nhds l] with u hu
              rw [max_eq_left (by linarith [mem_Iio.1 hu])]; norm_num
            rw [max_eq_left (by linarith), mul_zero]
            exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e).hasDerivWithinAt
          · rw [max_eq_right (by linarith)]
            exact (square t).hasDerivWithinAt.congr
              (fun u hu => by rw [max_eq_right (by linarith [mem_Ici.1 hu])])
              (by rw [max_eq_right (by linarith)])
        strain := fun t _ => by simpa using (hasDerivAt_id' t).hasDerivWithinAt
        inside := fun _ _ => mem_univ _
        contState := by fun_prop
        contStrain := by fun_prop
        startState := by norm_num
        startStrain := rfl
        rupture := ⟨⟨zero_le_two, by norm_num⟩, fun t ht => by
          by_contra! l
          have h := ht.2
          simp only at h
          have a : max 0 (t - 1) < 1 := max_lt one_pos (by linarith)
          nlinarith [le_max_left 0 (t - 1)]⟩ }

/-- **Theorem A6 (steady creep).** All positive functions `Φ` and `Θ` of `σ/s(T)` belong to a steel
of Statement A: the creep rate is constant, damage increases at a constant rate, and rupture occurs
when it is 1. With the factor `D` the minimum creep rate is `D Φ` and the time to rupture
`1/(D Θ)`. -/
theorem steady (Φ Θ : ℝ → ℝ) :
    ∃ L : Steel ℝ, Strainless L ∧ (∀ y, LocallyLipschitzOn L.region (L.change y)) ∧
    ∀ D > 0, ∀ y, 0 < Θ y → ∃ x e, Test L D D y x e (1 / (D * Θ y)) ∧
      MinRate L D y x (1 / (D * Θ y)) (D * Φ y) := by
  refine ⟨⟨univ, fun y _ => Θ y, fun y _ => Φ y, fun _ x _ => 1 ≤ x, 0⟩, fun _ _ _ _ h => h,
    fun y => (LocallyLipschitz.const (Θ y)).locallyLipschitzOn, fun D hD y hy => ?_⟩
  have k : 0 < D * Θ y := mul_pos hD hy
  refine ⟨fun t => D * Θ y * t, fun t => D * Φ y * t, ?_, ⟨0, ⟨le_rfl, one_div_pos.2 k⟩, rfl⟩,
    fun _ ⟨_, _, e⟩ => e.le⟩
  exact
    { state := fun t _ => by simpa using ((hasDerivAt_id' t).const_mul (D * Θ y)).hasDerivWithinAt
      strain := fun t _ => by simpa using ((hasDerivAt_id' t).const_mul (D * Φ y)).hasDerivWithinAt
      inside := fun _ _ => mem_univ _
      contState := by fun_prop
      contStrain := by fun_prop
      startState := by simp
      startStrain := by simp
      rupture := ⟨⟨(one_div_pos.2 k).le, (mul_one_div_cancel k.ne').ge⟩, fun t ht =>
        (div_le_iff₀ k).2 (by
          have := ht.2
          simp only at this
          linarith)⟩ }

end RuptureTimeScale
