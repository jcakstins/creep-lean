module

public import Mathlib

/-!
# Time scales of creep and of rupture

`σ` is the stress, `T` the absolute temperature, `s(T)` a characteristic strength of the steel and `y = σ/s(T)` the reduced
stress. `Dc(T)` is a factor of the creep rate and `Ds(T)` a factor of every rate of change of the microstructure. "One factor"
means `Dc = Ds = D`. `r` is the minimum creep rate, `tr` the time to rupture, and `v = 1/(R T)` with the gas constant `R`.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace RuptureTimeScale

/-! ## Statement A: one factor of all rates -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A steel. The state `x` of the microstructure lies in `V`, which can have any number of variables. `change y x` is the rate of
change of the state, `creep y x` the creep rate and `broken y x e` the criterion of rupture, all at the reduced stress `y` and for
the factors 1. `e` is the creep strain. `region` contains the states before rupture, and `start` is the initial state. Nothing in
here depends on the temperature. -/
structure Steel (V : Type*) where
  region : Set V
  change : ℝ → V → V
  creep : ℝ → V → ℝ
  broken : ℝ → V → ℝ → Prop
  start : V

/-- A creep test at constant stress and temperature, with the reduced stress `y`, the factor `Dc` of the creep rate and the factor
`Ds` of the change of state. `x t` is the state and `e t` the creep strain at the time `t`. The time to rupture `tr` is the first
time at which the criterion is met. The derivatives are those from the right, and at the moment of rupture only
continuity is required. -/
structure Test (L : Steel V) (Dc Ds y : ℝ) (x : ℝ → V) (e : ℝ → ℝ) (tr : ℝ) : Prop where
  state : ∀ t ∈ Ico 0 tr, HasDerivWithinAt x (Ds • L.change y (x t)) (Ici t) t
  strain : ∀ t ∈ Ico 0 tr, HasDerivWithinAt e (Dc * L.creep y (x t)) (Ici t) t
  inside : ∀ t ∈ Ico 0 tr, x t ∈ L.region
  contState : ContinuousOn x (Icc 0 tr)
  contStrain : ContinuousOn e (Icc 0 tr)
  startState : x 0 = L.start
  startStrain : e 0 = 0
  rupture : IsLeast {t | 0 ≤ t ∧ L.broken y (x t) (e t)} tr

/-- `r` is the minimum creep rate of a test: the smallest value of the creep rate before rupture, which is reached. -/
def MinRate (L : Steel V) (Dc y : ℝ) (x : ℝ → V) (tr r : ℝ) : Prop :=
  IsLeast ((fun t => Dc * L.creep y (x t)) '' Ico 0 tr) r

/-- The criterion of rupture does not contain the creep strain. -/
def Strainless (L : Steel V) : Prop := ∀ y x e e', L.broken y x e → L.broken y x e'

/-- **Regular law.** A law that is continuously differentiable on an open region meets the condition of the theorems below: it is
Lipschitz continuous near every state of the region. -/
theorem regular {L : Steel V} {y : ℝ} (hs : IsOpen L.region) (h : ContDiffOn ℝ 1 (L.change y) L.region) :
    LocallyLipschitzOn L.region (L.change y) := by
  intro a ha
  obtain ⟨K, t, ht, hK⟩ := (h.contDiffAt (hs.mem_nhds ha)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

/-- **Theorem A1 (scaling of time).** If both factors are multiplied by `c > 0`, the states and creep strains of a test are passed
`c` times as fast, and the time to rupture is divided by `c`. -/
theorem timeScale {L : Steel V} {Dc Ds y c tr : ℝ} {x : ℝ → V} {e : ℝ → ℝ} (hc : 0 < c) (h : Test L Dc Ds y x e tr) :
    Test L (c * Dc) (c * Ds) y (fun t => x (c * t)) (fun t => e (c * t)) (tr / c) := by
  have into : ∀ {t}, t ∈ Ico 0 (tr / c) → c * t ∈ Ico 0 tr := fun {t} ht =>
    ⟨mul_nonneg hc.le ht.1, by have := (lt_div_iff₀ hc).1 ht.2; linarith⟩
  have into' : MapsTo (fun t => c * t) (Icc 0 (tr / c)) (Icc 0 tr) := fun t ht =>
    ⟨mul_nonneg hc.le ht.1, by have := (le_div_iff₀ hc).1 ht.2; linarith⟩
  have line : ∀ t, HasDerivWithinAt (fun t => c * t) c (Ici t) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
  have right : ∀ t, MapsTo (fun t => c * t) (Ici t) (Ici (c * t)) := fun t u hu => mul_le_mul_of_nonneg_left hu hc.le
  have cont : ContinuousOn (fun t => c * t) (Icc 0 (tr / c)) := (continuous_const.mul continuous_id).continuousOn
  have back : c * (tr / c) = tr := mul_div_cancel₀ _ hc.ne'
  exact
    { state := fun t ht => ((h.state _ (into ht)).scomp t (line t) (right t)).congr_deriv (by rw [smul_smul])
      strain := fun t ht =>
        ((h.strain _ (into ht)).scomp t (line t) (right t)).congr_deriv (by rw [smul_eq_mul, mul_assoc])
      inside := fun t ht => h.inside _ (into ht)
      contState := h.contState.comp cont into'
      contStrain := h.contStrain.comp cont into'
      startState := by simpa using h.startState
      startStrain := by simpa using h.startStrain
      rupture := ⟨⟨div_nonneg h.rupture.1.1 hc.le, by simpa only [back] using h.rupture.1.2⟩, fun t ht =>
        (div_le_iff₀ hc).2 (by rw [mul_comm]; exact h.rupture.2 ⟨mul_nonneg hc.le ht.1, ht.2⟩)⟩ }

/-- Uniqueness. Two tests with the same reduced stress and the same factor `Ds` have the same states as long as neither has
ruptured. -/
theorem sameState {L : Steel V} {Dc₁ Dc₂ Ds y t₁ t₂ U : ℝ} {x₁ x₂ : ℝ → V} {e₁ e₂ : ℝ → ℝ}
    (reg : LocallyLipschitzOn L.region (L.change y)) (one : Test L Dc₁ Ds y x₁ e₁ t₁) (two : Test L Dc₂ Ds y x₂ e₂ t₂)
    (h₁ : U ≤ t₁) (h₂ : U ≤ t₂) : EqOn x₁ x₂ (Icc 0 U) := by
  have start : x₁ 0 = x₂ 0 := one.startState.trans two.startState.symm
  have open' : EqOn x₁ x₂ (Ico 0 U) := fun u hu => by
    have sub₁ : Icc 0 u ⊆ Ico 0 t₁ := fun w hw => ⟨hw.1, hw.2.trans_lt (hu.2.trans_le h₁)⟩
    have sub₂ : Icc 0 u ⊆ Ico 0 t₂ := fun w hw => ⟨hw.1, hw.2.trans_lt (hu.2.trans_le h₂)⟩
    have c₁ := one.contState.mono (sub₁.trans Ico_subset_Icc_self)
    have c₂ := two.contState.mono (sub₂.trans Ico_subset_Icc_self)
    -- the states passed until `u` form a compact set, on which the law is Lipschitz continuous
    obtain ⟨K, hK⟩ := (reg.mono (union_subset (image_subset_iff.2 fun w hw => one.inside w (sub₁ hw))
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
    (reg : LocallyLipschitzOn L.region (L.change y)) (one : Test L Dc Ds y x₁ e₁ t₁) (two : Test L Dc Ds y x₂ e₂ t₂)
    (h₁ : U ≤ t₁) (h₂ : U ≤ t₂) : EqOn e₁ e₂ (Icc 0 U) := by
  have same := sameState reg one two h₁ h₂
  exact eq_of_has_deriv_right_eq (fun t ht => one.strain t ⟨ht.1, ht.2.trans_le h₁⟩)
    (fun t ht => by rw [same (Ico_subset_Icc_self ht)]; exact two.strain t ⟨ht.1, ht.2.trans_le h₂⟩)
    (one.contStrain.mono (Icc_subset_Icc_right h₁)) (two.contStrain.mono (Icc_subset_Icc_right h₂))
    (one.startStrain.trans two.startStrain.symm)

/-- Two criteria that agree until the earlier of the two times at which they are first met are first met at the same time. -/
theorem firstTime {A B : ℝ → Prop} {a b : ℝ} (hA : IsLeast {t | 0 ≤ t ∧ A t} a) (hB : IsLeast {t | 0 ≤ t ∧ B t} b)
    (same : ∀ t, 0 ≤ t → t ≤ a → t ≤ b → (A t ↔ B t)) : a = b := by
  rcases le_total a b with l | l
  · exact le_antisymm l (hB.2 ⟨hA.1.1, (same a hA.1.1 le_rfl l).1 hA.1.2⟩)
  · exact le_antisymm (hA.2 ⟨hB.1.1, (same b hB.1.1 l le_rfl).2 hB.1.2⟩) l

/-- **Theorem A2 (one factor).** Two tests have the same reduced stress `y = σ/s(T)` and the factors `D₁` and `D₂`, each of which
multiplies the creep rate and the change of the state. Then `D tr` is the same in both, and at equal `D t` both have the same state
and the same creep strain. -/
theorem commonFactor {L : Steel V} {D₁ D₂ y t₁ t₂ : ℝ} {x₁ x₂ : ℝ → V} {e₁ e₂ : ℝ → ℝ} (h₁ : 0 < D₁) (h₂ : 0 < D₂)
    (reg : LocallyLipschitzOn L.region (L.change y)) (one : Test L D₁ D₁ y x₁ e₁ t₁) (two : Test L D₂ D₂ y x₂ e₂ t₂) :
    D₁ * t₁ = D₂ * t₂ ∧ ∀ u ∈ Icc 0 (D₁ * t₁), x₁ (u / D₁) = x₂ (u / D₂) ∧ e₁ (u / D₁) = e₂ (u / D₂) := by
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
theorem sameMinimum {L : Steel V} {Dc₁ Dc₂ Ds₁ Ds₂ y t₁ t₂ r₁ r₂ : ℝ} {x₁ x₂ : ℝ → V} (hc₁ : 0 < Dc₁) (hc₂ : 0 < Dc₂)
    (hs₁ : 0 < Ds₁) (hs₂ : 0 < Ds₂) (times : Ds₁ * t₁ = Ds₂ * t₂) (states : ∀ u ∈ Icc 0 (Ds₁ * t₁), x₁ (u / Ds₁) = x₂ (u / Ds₂))
    (m₁ : MinRate L Dc₁ y x₁ t₁ r₁) (m₂ : MinRate L Dc₂ y x₂ t₂ r₂) : r₁ / Dc₁ = r₂ / Dc₂ := by
  -- a creep rate that is reached in one test is reached in the other, up to the factors
  have le : ∀ {Dc₁ Dc₂ Ds₁ Ds₂ t₁ t₂ r₁ r₂ : ℝ} {x₁ x₂ : ℝ → V}, 0 < Dc₁ → 0 < Dc₂ → 0 < Ds₁ → 0 < Ds₂ → Ds₁ * t₁ = Ds₂ * t₂ →
      (∀ u ∈ Icc 0 (Ds₁ * t₁), x₁ (u / Ds₁) = x₂ (u / Ds₂)) → MinRate L Dc₁ y x₁ t₁ r₁ → MinRate L Dc₂ y x₂ t₂ r₂ →
      r₂ / Dc₂ ≤ r₁ / Dc₁ := by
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
  exact le_antisymm (le hc₂ hc₁ hs₂ hs₁ times.symm (fun u hu => (states u (by rwa [times])).symm) m₂ m₁)
    (le hc₁ hc₂ hs₁ hs₂ times states m₁ m₂)

/-- A quantity `F` that has one value for each value of `k` is a function of `k`. -/
theorem isFunction {α : Type*} [Nonempty α] {P : Set α} {k F : α → ℝ} (h : ∀ p ∈ P, ∀ q ∈ P, k p = k q → F p = F q) :
    ∃ G : ℝ → ℝ, ∀ p ∈ P, F p = G (k p) :=
  ⟨fun y => F (Function.invFunOn k P y), fun p hp => by
    have e : ∃ q ∈ P, k q = k p := ⟨p, hp, rfl⟩
    exact h p hp _ (Function.invFunOn_mem e) (Function.invFunOn_eq e).symm⟩

/-- **Theorem A3 (one factor, all tests).** `P` is a set of creep tests `(σ, T)` on one steel with the same initial state. One
factor `D(T)` multiplies the creep rate and the change of the state, and the stress enters only through `σ/s(T)`. Then there are
functions `τ` and `ρ` of `σ/s(T)` with `D tr = τ` and `r = D ρ` for all tests, so that `r tr = ρ τ` is a function of `σ/s(T)`. -/
theorem oneFactor {L : Steel V} {D s : ℝ → ℝ} {P : Set (ℝ × ℝ)} {x : ℝ × ℝ → ℝ → V} {e : ℝ × ℝ → ℝ → ℝ} {tr r : ℝ × ℝ → ℝ}
    (hD : ∀ p ∈ P, 0 < D p.2) (reg : ∀ p ∈ P, LocallyLipschitzOn L.region (L.change (p.1 / s p.2)))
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
    exact ⟨c.1, sameMinimum (hD p hp) (hD q hq) (hD p hp) (hD q hq) c.1 (fun u hu => (c.2 u hu).1) (min p hp) n⟩
  obtain ⟨τ, hτ⟩ := isFunction (k := fun p : ℝ × ℝ => p.1 / s p.2) (F := fun p => D p.2 * tr p)
    fun p hp q hq same => (two p hp q hq same).1
  obtain ⟨ρ, hρ⟩ := isFunction (k := fun p : ℝ × ℝ => p.1 / s p.2) (F := fun p => r p / D p.2)
    fun p hp q hq same => (two p hp q hq same).2
  refine ⟨τ, ρ, fun p hp => ?_⟩
  have z := (hD p hp).ne'
  have a := hτ p hp
  have b : r p = D p.2 * ρ (p.1 / s p.2) := by rw [← hρ p hp]; field_simp
  exact ⟨a, b, by rw [← a]; nth_rw 1 [b]; ring⟩

/-- **Theorem A4 (uniqueness is needed).** For a law that is not locally Lipschitz continuous, `dx/dt = 2 √x` with
`x(0) = 0`, two tests with the same stress, the same factors and the same initial state rupture at the times 1 and 2. -/
theorem uniquenessNeeded : ∃ (L : Steel ℝ) (x₁ x₂ e₁ e₂ : ℝ → ℝ), ¬ LocallyLipschitzOn L.region (L.change 1) ∧
    Test L 1 1 1 x₁ e₁ 1 ∧ Test L 1 1 1 x₂ e₂ 2 := by
  -- by Theorem A2 a regular law does not allow two different times
  suffices h : ∃ (L : Steel ℝ) (x₁ x₂ e₁ e₂ : ℝ → ℝ), Test L 1 1 1 x₁ e₁ 1 ∧ Test L 1 1 1 x₂ e₂ 2 by
    obtain ⟨L, x₁, x₂, e₁, e₂, a, b⟩ := h
    exact ⟨L, x₁, x₂, e₁, e₂, fun reg => by
      have := (commonFactor one_pos one_pos reg a b).1
      norm_num at this, a, b⟩
  have square : ∀ t, HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (t - 1)) t := fun t => by
    simpa using ((hasDerivAt_id' t).sub_const 1).fun_pow 2
  refine ⟨⟨univ, fun _ x => 2 * √x, fun _ _ => 1, fun _ x _ => 1 ≤ x, 0⟩, fun t => t ^ 2, fun t => (max 0 (t - 1)) ^ 2, fun t => t,
    fun t => t, ?_, ?_⟩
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
            exact (square t).hasDerivWithinAt.congr (fun u hu => by rw [max_eq_right (by linarith [mem_Ici.1 hu])])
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

/-- **Theorem A6 (steady creep).** All positive functions `Φ` and `Θ` of `σ/s(T)` belong to a steel of Statement A: the creep rate is
constant, damage increases at a constant rate, and rupture occurs when it is 1. With the factor `D` the minimum creep rate is `D Φ` and
the time to rupture `1/(D Θ)`. -/
theorem steady (Φ Θ : ℝ → ℝ) : ∃ L : Steel ℝ, Strainless L ∧ (∀ y, LocallyLipschitzOn L.region (L.change y)) ∧
    ∀ D > 0, ∀ y, 0 < Θ y → ∃ x e, Test L D D y x e (1 / (D * Θ y)) ∧ MinRate L D y x (1 / (D * Θ y)) (D * Φ y) := by
  refine ⟨⟨univ, fun y _ => Θ y, fun y _ => Φ y, fun _ x _ => 1 ≤ x, 0⟩, fun _ _ _ _ h => h,
    fun y => (LocallyLipschitz.const (Θ y)).locallyLipschitzOn, fun D hD y hy => ?_⟩
  have k : 0 < D * Θ y := mul_pos hD hy
  refine ⟨fun t => D * Θ y * t, fun t => D * Φ y * t, ?_, ⟨0, ⟨le_rfl, one_div_pos.2 k⟩, rfl⟩, by rintro _ ⟨t, -, rfl⟩; rfl⟩
  exact
    { state := fun t _ => by simpa using ((hasDerivAt_id' t).const_mul (D * Θ y)).hasDerivWithinAt
      strain := fun t _ => by simpa using ((hasDerivAt_id' t).const_mul (D * Φ y)).hasDerivWithinAt
      inside := fun _ _ => mem_univ _
      contState := by fun_prop
      contStrain := by fun_prop
      startState := by simp
      startStrain := by simp
      rupture := ⟨⟨(one_div_pos.2 k).le, (mul_one_div_cancel k.ne').ge⟩, fun t ht => (div_le_iff₀ k).2 (by
        have := ht.2
        simp only at this; linarith)⟩ }

/-! ## Two factors in the law of a steel -/

/-- **Theorem D1 (two factors).** Two tests have the same reduced stress. The change of the state has the factors `Ds₁` and `Ds₂`,
the creep rate the factors `Dc₁` and `Dc₂`. If the criterion of rupture does not contain the creep strain, `Ds tr` is the same in
both, and at equal `Ds t` both have the same state. -/
theorem twoFactors {L : Steel V} {Dc₁ Dc₂ Ds₁ Ds₂ y t₁ t₂ : ℝ} {x₁ x₂ : ℝ → V} {e₁ e₂ : ℝ → ℝ} (free : Strainless L)
    (h₁ : 0 < Ds₁) (h₂ : 0 < Ds₂) (reg : LocallyLipschitzOn L.region (L.change y)) (one : Test L Dc₁ Ds₁ y x₁ e₁ t₁)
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

/-- **Theorem D1, condition on the criterion.** If rupture occurs at a creep strain of 1, the time to rupture depends on the factor of
the creep rate. Two tests with the factors 1 and 2 of the change of the state and the factor 1 of the creep rate both rupture at the
time 1, so that `Ds tr` is not the same. -/
theorem strainMatters : ∃ (L : Steel ℝ) (x₁ x₂ e₁ e₂ : ℝ → ℝ), (∀ y, LocallyLipschitzOn L.region (L.change y)) ∧
    Test L 1 1 1 x₁ e₁ 1 ∧ Test L 1 2 1 x₂ e₂ 1 := by
  have one : ∀ Ds : ℝ, Test (⟨univ, fun _ _ => 1, fun _ _ => 1, fun _ _ e => 1 ≤ e, 0⟩ : Steel ℝ) 1 Ds 1 (fun t => Ds * t) (fun t => t) 1 :=
    fun Ds =>
    { state := fun t _ => by simpa using ((hasDerivAt_id' t).const_mul Ds).hasDerivWithinAt
      strain := fun t _ => by simpa using (hasDerivAt_id' t).hasDerivWithinAt
      inside := fun _ _ => mem_univ _
      contState := by fun_prop
      contStrain := by fun_prop
      startState := by simp
      startStrain := rfl
      rupture := ⟨⟨zero_le_one, le_rfl⟩, fun _ ht => ht.2⟩ }
  exact ⟨_, _, _, _, _, fun _ => (LocallyLipschitz.const _).locallyLipschitzOn, one 1, one 2⟩

/-- **Theorem D1, rupture at a given creep strain.** Let the criterion of rupture be a creep strain `ε > 0`, and let the creep rate at
the reduced stress `y` be `Dc g` in every state before rupture. Then every test has the time to rupture `ε/(Dc g)`, for every factor
`Ds` and every law of the change of the state. -/
theorem givenStrain {L : Steel V} {Dc Ds y g ε tr : ℝ} {x : ℝ → V} {e : ℝ → ℝ} (hc : 0 < Dc) (hg : 0 < g)
    (creep : ∀ z ∈ L.region, L.creep y z = g) (criterion : ∀ z e, L.broken y z e ↔ ε ≤ e) (hε : 0 < ε)
    (h : Test L Dc Ds y x e tr) : tr = ε / (Dc * g) := by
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
  have m := h.rupture.2 ⟨q.1, (criterion _ _).2 (by rw [line q]; exact (mul_div_cancel₀ _ k.ne').ge)⟩
  exact absurd m (not_le.2 l)

/-- The same with numbers: `ε = 0.02` and `Dc g = 2 · 10⁻⁶` per hour give 10,000 h, for a state that grows with the factor 7. -/
theorem Example.givenStrain_applied : ∃ tr x e, Test (⟨univ, fun _ _ => 1, fun _ _ => 1e-6, fun _ _ e => 0.02 ≤ e, 0⟩ : Steel ℝ) 2 7 1 x e tr ∧ tr = 10000 := by
  have t : Test (⟨univ, fun _ _ => 1, fun _ _ => 1e-6, fun _ _ e => 0.02 ≤ e, 0⟩ : Steel ℝ) 2 7 1 (fun t => 7 * t)
      (fun t => 2e-6 * t) 10000 :=
    { state := fun t _ => by simpa using ((hasDerivAt_id' t).const_mul (7 : ℝ)).hasDerivWithinAt
      strain := fun t _ => (((hasDerivAt_id' t).const_mul (2e-6 : ℝ)).congr_deriv (by norm_num)).hasDerivWithinAt
      inside := fun _ _ => mem_univ _
      contState := by fun_prop
      contStrain := by fun_prop
      startState := by simp
      startStrain := by simp
      rupture := ⟨⟨by norm_num, by norm_num⟩, fun u hu => by have := hu.2; simp only at this; linarith⟩ }
  exact ⟨_, _, _, t, (givenStrain (g := 1e-6) two_pos (by norm_num) (fun _ _ => rfl) (fun _ _ => Iff.rfl) (by norm_num) t).trans
    (by norm_num)⟩

/-! ## Apparent exponents and activation energies

`w` and `v` are values of `1/(R T)`, and the factors and the strength are functions of it. -/

/-- The apparent exponent `n` and the apparent activation energy `Q` of a rate `r σ v` at the stress `σ` and the temperature
`1/(R v)`: `n = ∂ ln r/∂ ln σ` and `Q = -∂ ln r/∂v` at constant stress. For rupture `r` is `1/tr`. -/
structure Apparent (r : ℝ → ℝ → ℝ) (σ v n Q : ℝ) : Prop where
  stress : HasDerivAt (fun x => log (r (exp x) v)) n (log σ)
  heat : HasDerivAt (fun w => log (r σ w)) (-Q) v

/-- Derivatives in `v = 1/(R T)` are activation energies: `-dF/dv = Q` is the same as `dF/dT = Q/(R T²)`. -/
theorem inTemperature {F : ℝ → ℝ} {Q R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    HasDerivAt F (-Q) (1 / (R * T)) ↔ HasDerivAt (fun T => F (1 / (R * T))) (Q / (R * T ^ 2)) T := by
  have inverse : ∀ {u : ℝ}, 0 < u → HasDerivAt (fun u => 1 / (R * u)) (-R / (R * u) ^ 2) u := fun {u} hu => by
    simpa using (((hasDerivAt_id' u).const_mul R).fun_inv (mul_pos hR hu).ne')
  have v : 0 < 1 / (R * T) := by positivity
  have back : ∀ u : ℝ, 1 / (R * (1 / (R * u))) = u := fun u => by field_simp
  constructor <;> intro h
  · exact (HasDerivAt.comp (h := fun u => 1 / (R * u)) T h (inverse hT)).congr_deriv (by field_simp)
  · generalize hG : (fun T => F (1 / (R * T))) = G at h
    have e : ∀ u, F u = G (1 / (R * u)) := fun u => by simp only [← hG, back]
    have h' : HasDerivAt G (Q / (R * T ^ 2)) (1 / (R * (1 / (R * T)))) := by rwa [back]
    exact ((HasDerivAt.comp (h := fun u => 1 / (R * u)) (1 / (R * T)) h' (inverse v)).congr_of_eventuallyEq
      (.of_forall e)).congr_deriv (by field_simp)

/-- A rate with one factor `D` and one strength `s` near the stress `σ` and the temperature `1/(R v)`: `r = D Φ(σ/s)`. `D`, `s` and
`Φ` are positive there. -/
structure Scaled (D s Φ : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (σ v : ℝ) : Prop where
  stress : 0 < σ
  factor : ∀ᶠ w in 𝓝 v, 0 < D w
  strength : ∀ᶠ w in 𝓝 v, 0 < s w
  shape : ∀ᶠ y in 𝓝 (σ / s v), 0 < Φ y
  law : ∀ᶠ p : ℝ × ℝ in 𝓝 (σ, v), r p.1 p.2 = D p.2 * Φ (p.1 / s p.2)

/-- **Theorem A5 (from the tests to the rates).** All pairs `(stress, v)` near `(σ, v)` are creep tests on one steel. Either one
factor multiplies the creep rate and the change of the state, or the criterion of rupture does not contain the creep strain. Then
the minimum creep rate has the factor `Dc` and the inverse of the time to rupture the factor `Ds`, both with the strength `s`. -/
theorem fromTests {L : Steel V} {Dc Ds s : ℝ → ℝ} {σ v : ℝ} {P : Set (ℝ × ℝ)} {x : ℝ → ℝ → ℝ → V} {e : ℝ → ℝ → ℝ → ℝ}
    {tr r : ℝ → ℝ → ℝ} (near : P ∈ 𝓝 (σ, v)) (hσ : 0 < σ) (kind : (∀ w, Dc w = Ds w) ∨ Strainless L)
    (hc : ∀ p ∈ P, 0 < Dc p.2) (hs : ∀ p ∈ P, 0 < Ds p.2) (strength : ∀ p ∈ P, 0 < s p.2)
    (reg : ∀ p ∈ P, LocallyLipschitzOn L.region (L.change (p.1 / s p.2)))
    (test : ∀ p ∈ P, Test L (Dc p.2) (Ds p.2) (p.1 / s p.2) (x p.1 p.2) (e p.1 p.2) (tr p.1 p.2))
    (min : ∀ p ∈ P, MinRate L (Dc p.2) (p.1 / s p.2) (x p.1 p.2) (tr p.1 p.2) (r p.1 p.2)) (pos : ∀ p ∈ P, 0 < r p.1 p.2) :
    ∃ Φ Θ : ℝ → ℝ, Scaled Dc s Φ r σ v ∧ Scaled Ds s Θ (fun σ v => 1 / tr σ v) σ v := by
  have two : ∀ p ∈ P, ∀ q ∈ P, p.1 / s p.2 = q.1 / s q.2 → 1 / tr p.1 p.2 / Ds p.2 = 1 / tr q.1 q.2 / Ds q.2 ∧
      r p.1 p.2 / Dc p.2 = r q.1 q.2 / Dc q.2 := fun p hp q hq same => by
    have b := test q hq
    have n := min q hq
    rw [← same] at b n
    obtain ⟨times, states⟩ : Ds p.2 * tr p.1 p.2 = Ds q.2 * tr q.1 q.2 ∧
        ∀ u ∈ Icc 0 (Ds p.2 * tr p.1 p.2), x p.1 p.2 (u / Ds p.2) = x q.1 q.2 (u / Ds q.2) := by
      rcases kind with one | free
      · have a := test p hp
        rw [one] at a b
        have c := commonFactor (x₁ := x p.1 p.2) (x₂ := x q.1 q.2) (hs p hp) (hs q hq) (reg p hp) a b
        exact ⟨c.1, fun u hu => (c.2 u hu).1⟩
      · exact twoFactors free (hs p hp) (hs q hq) (reg p hp) (test p hp) b
    exact ⟨by rw [div_div, div_div, mul_comm (tr p.1 p.2), times, mul_comm],
      sameMinimum (x₁ := x p.1 p.2) (x₂ := x q.1 q.2) (hc p hp) (hc q hq) (hs p hp) (hs q hq) times states (min p hp) n⟩
  have life : ∀ p ∈ P, 0 < tr p.1 p.2 := fun p hp => by
    obtain ⟨t, ht, -⟩ := (min p hp).1
    exact ht.1.trans_lt ht.2
  obtain ⟨Θ, hΘ⟩ := isFunction (k := fun p : ℝ × ℝ => p.1 / s p.2) (F := fun p => 1 / tr p.1 p.2 / Ds p.2)
    fun p hp q hq same => (two p hp q hq same).1
  obtain ⟨Φ, hΦ⟩ := isFunction (k := fun p : ℝ × ℝ => p.1 / s p.2) (F := fun p => r p.1 p.2 / Dc p.2)
    fun p hp q hq same => (two p hp q hq same).2
  have here : (σ, v) ∈ P := mem_of_mem_nhds near
  have sv := strength _ here
  have column : ∀ᶠ w in 𝓝 v, (σ, w) ∈ P :=
    (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually_mem (by simpa using near)
  have row : ∀ᶠ y in 𝓝 (σ / s v), (y * s v, v) ∈ P := by
    have c : ContinuousAt (fun y : ℝ => (y * s v, v)) (σ / s v) := by fun_prop
    exact c.eventually_mem (by simpa [div_mul_cancel₀ _ sv.ne'] using near)
  refine ⟨Φ, Θ, ⟨hσ, column.mono fun w hw => hc _ hw, column.mono fun w hw => strength _ hw, row.mono fun y hy => ?_,
    eventually_of_mem near fun p hp => ?_⟩, ⟨hσ, column.mono fun w hw => hs _ hw, column.mono fun w hw => strength _ hw,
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
theorem strengthDeriv {s : ℝ → ℝ} {v θ : ℝ} (pos : ∀ᶠ w in 𝓝 v, 0 < s w) (h : HasDerivAt (fun w => log (s w)) θ v) :
    HasDerivAt s (s v * θ) v := by
  have e : (fun w => exp (log (s w))) =ᶠ[𝓝 v] s := pos.mono fun w hw => exp_log hw
  simpa [exp_log pos.self_of_nhds] using h.exp.congr_of_eventuallyEq e.symm

/-- **Theorem B1 (apparent values).** The rate is `r = D(T) Φ(σ/s(T))`. `Q_D = -d ln D/dv` is the activation energy of the factor and
`θ = d ln s/dv` that of the strength, which is positive if the strength decreases with temperature. Then the apparent exponent is
`n = y Φ'(y)/Φ(y)` at `y = σ/s(T)`, and the apparent activation energy at constant stress is `Q = Q_D + θ n`. -/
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
    have outer : HasDerivAt (fun x => log (Φ (exp x / s v))) (Φ' * (σ / s v) / Φ (σ / s v)) (log σ) := by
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
theorem Apparent.unique {r : ℝ → ℝ → ℝ} {σ v n Q n' Q' : ℝ} (a : Apparent r σ v n Q) (b : Apparent r σ v n' Q') :
    n = n' ∧ Q = Q' := ⟨a.stress.unique b.stress, neg_inj.1 (a.heat.unique b.heat)⟩

/-- **Theorem D2 (two factors, equal stress).** The creep rate has the factor `D₁` with the activation energy `Q₁`, the inverse of
the time to rupture the factor `D₂` with `Q₂`, both with the strength `s`. At one stress and temperature, with the apparent values
`n`, `Q` of the creep rate and `nt`, `Qt` of `1/tr`, `Q = Q₁ + θ n` and `Qt = Q₂ + θ nt`. -/
theorem twoEnergies {D₁ D₂ s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v Q₁ Q₂ θ n Q nt Qt : ℝ} (creep : Scaled D₁ s Φ r σ v)
    (life : Scaled D₂ s Θ (fun σ v => 1 / tr σ v) σ v) (hΦ : DifferentiableAt ℝ Φ (σ / s v))
    (hΘ : DifferentiableAt ℝ Θ (σ / s v)) (h₁ : HasDerivAt (fun w => log (D₁ w)) (-Q₁) v)
    (h₂ : HasDerivAt (fun w => log (D₂ w)) (-Q₂) v) (hs : HasDerivAt (fun w => log (s w)) θ v)
    (a : Apparent r σ v n Q) (b : Apparent (fun σ v => 1 / tr σ v) σ v nt Qt) :
    Q = Q₁ + θ * n ∧ Qt = Q₂ + θ * nt ∧ Q - Qt = Q₁ - Q₂ + θ * (n - nt) := by
  obtain ⟨e₁, e₂⟩ := a.unique (apparent creep hΦ.hasDerivAt h₁ hs)
  obtain ⟨f₁, f₂⟩ := b.unique (apparent life hΘ.hasDerivAt h₂ hs)
  rw [← e₁] at e₂
  rw [← f₁] at f₂
  exact ⟨e₂, f₂, by rw [e₂, f₂]; ring⟩

/-- **Theorem B2 (one factor, equal stress).** The creep rate and the inverse of the time to rupture have the same factor `D` and
the same strength `s`. At one stress and temperature `Q - Qt = θ (n - nt)` with `θ = d ln s/dv`. If `θ ≠ 0`, the activation
energies are equal exactly where the exponents are equal. -/
theorem difference {D s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v QD θ n Q nt Qt : ℝ} (creep : Scaled D s Φ r σ v)
    (life : Scaled D s Θ (fun σ v => 1 / tr σ v) σ v) (hΦ : DifferentiableAt ℝ Φ (σ / s v))
    (hΘ : DifferentiableAt ℝ Θ (σ / s v)) (hD : HasDerivAt (fun w => log (D w)) (-QD) v)
    (hs : HasDerivAt (fun w => log (s w)) θ v) (a : Apparent r σ v n Q)
    (b : Apparent (fun σ v => 1 / tr σ v) σ v nt Qt) :
    Q - Qt = θ * (n - nt) ∧ (θ ≠ 0 → (Q = Qt ↔ n = nt)) := by
  have e : Q - Qt = θ * (n - nt) := by simpa using (twoEnergies creep life hΦ hΘ hD hD hs a b).2.2
  refine ⟨e, fun z => ⟨fun q => ?_, fun m => ?_⟩⟩
  · rw [q, sub_self] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left z)
  · rw [m, sub_self, mul_zero] at e
    exact sub_eq_zero.1 e

/-- **Theorem B3 (two stresses).** At two stresses and one temperature, `(Q - Qt)/(n - nt)` has the same value `θ` if the exponents
of the creep rate and of `1/tr` differ at both. -/
theorem sameRatio {D s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ₁ σ₂ v QD θ n₁ Q₁ nt₁ Qt₁ n₂ Q₂ nt₂ Qt₂ : ℝ}
    (c₁ : Scaled D s Φ r σ₁ v) (l₁ : Scaled D s Θ (fun σ v => 1 / tr σ v) σ₁ v)
    (c₂ : Scaled D s Φ r σ₂ v) (l₂ : Scaled D s Θ (fun σ v => 1 / tr σ v) σ₂ v)
    (hΦ₁ : DifferentiableAt ℝ Φ (σ₁ / s v)) (hΘ₁ : DifferentiableAt ℝ Θ (σ₁ / s v))
    (hΦ₂ : DifferentiableAt ℝ Φ (σ₂ / s v)) (hΘ₂ : DifferentiableAt ℝ Θ (σ₂ / s v))
    (hD : HasDerivAt (fun w => log (D w)) (-QD) v) (hs : HasDerivAt (fun w => log (s w)) θ v)
    (a₁ : Apparent r σ₁ v n₁ Q₁) (b₁ : Apparent (fun σ v => 1 / tr σ v) σ₁ v nt₁ Qt₁)
    (a₂ : Apparent r σ₂ v n₂ Q₂) (b₂ : Apparent (fun σ v => 1 / tr σ v) σ₂ v nt₂ Qt₂) (h₁ : n₁ ≠ nt₁) (h₂ : n₂ ≠ nt₂) :
    (Q₁ - Qt₁) / (n₁ - nt₁) = θ ∧ (Q₂ - Qt₂) / (n₂ - nt₂) = θ := by
  rw [(difference c₁ l₁ hΦ₁ hΘ₁ hD hs a₁ b₁).1, (difference c₂ l₂ hΦ₂ hΘ₂ hD hs a₂ b₂).1]
  exact ⟨mul_div_cancel_right₀ _ (sub_ne_zero.2 h₁), mul_div_cancel_right₀ _ (sub_ne_zero.2 h₂)⟩

/-- A condition near `(σ, v)` holds along the tests with `σ/s(T)` constant. -/
theorem alongRatio {s : ℝ → ℝ} {σ v : ℝ} {p : ℝ → ℝ → Prop} (sv : 0 < s v) (hs : ContinuousAt s v)
    (h : ∀ᶠ q : ℝ × ℝ in 𝓝 (σ, v), p q.1 q.2) : ∀ᶠ w in 𝓝 v, p (σ / s v * s w) w := by
  have c : ContinuousAt (fun w => (σ / s v * s w, w)) v := by fun_prop
  refine c.eventually (p := fun q : ℝ × ℝ => p q.1 q.2) ?_
  simpa only [div_mul_cancel₀ _ sv.ne'] using h

/-- **Theorem B4 (constant ratio).** If the stress changes with temperature in proportion to the strength, so that `σ/s(T)` is
constant, the activation energy of the rate `r = D(T) Φ(σ/s(T))` is that of the factor `D`, whatever the exponent is. With the same
factor the creep rate and `1/tr` have the same activation energy. `Φ` need not be differentiable. -/
theorem constantRatio {D s Φ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {σ v QD : ℝ} (h : Scaled D s Φ r σ v) (hs : ContinuousAt s v)
    (hD : HasDerivAt (fun w => log (D w)) (-QD) v) : HasDerivAt (fun w => log (r (σ / s v * s w) w)) (-QD) v := by
  refine (hD.add_const (log (Φ (σ / s v)))).congr_of_eventuallyEq ?_
  filter_upwards [alongRatio (p := fun a w => r a w = D w * Φ (a / s w)) h.strength.self_of_nhds hs h.law, h.factor, h.strength] with w l d p
  rw [l, mul_div_cancel_right₀ _ p.ne', log_mul d.ne' h.shape.self_of_nhds.ne']

/-- Theorem B4 for a strength that is proportional to the elastic modulus `E`, at constant `σ/E`. -/
theorem constantModulusRatio {D s E Φ : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {σ v QD c : ℝ} (h : Scaled D s Φ r σ v)
    (hc : ∀ᶠ w in 𝓝 v, s w = c * E w) (hE : ContinuousAt E v) (hD : HasDerivAt (fun w => log (D w)) (-QD) v) :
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

/-! ## Statement C: one Monkman-Grant relation and one factor -/

/-- **Theorem C1 (shift).** Two tests at different temperatures have equal `r/D` and equal `D tr`, which Theorem A3 gives at equal
`σ/s(T)`. The ratio of their values of `r^m tr` is `(D₁/D₂)^(m-1)`. -/
theorem shift {D₁ D₂ r₁ r₂ t₁ t₂ : ℝ} (m : ℝ) (h₁ : 0 < D₁) (h₂ : 0 < D₂) (hr : 0 < r₁) (ht : 0 < t₁)
    (rates : r₁ / D₁ = r₂ / D₂) (times : D₁ * t₁ = D₂ * t₂) : r₁ ^ m * t₁ / (r₂ ^ m * t₂) = (D₁ / D₂) ^ (m - 1) := by
  have e₁ : r₁ = D₁ / D₂ * r₂ := by field_simp at rates ⊢; linarith
  have e₂ : t₂ = D₁ / D₂ * t₁ := by field_simp; linarith
  have d : 0 < D₁ / D₂ := div_pos h₁ h₂
  have r₂0 : 0 < r₂ := by rw [e₁] at hr; exact pos_of_mul_pos_right hr d.le
  have := (rpow_pos_of_pos r₂0 m).ne'
  have := (rpow_pos_of_pos d m).ne'
  rw [e₁, e₂, mul_rpow d.le r₂0.le, rpow_sub d, rpow_one]
  field_simp

/-- **Theorem C2 (equal factors).** If one relation `r^m tr = C` with `m ≠ 1` contains both tests, the factors are equal. -/
theorem equalFactors {D₁ D₂ r₁ r₂ t₁ t₂ m C : ℝ} (h₁ : 0 < D₁) (h₂ : 0 < D₂) (hr : 0 < r₁) (ht : 0 < t₁)
    (rates : r₁ / D₁ = r₂ / D₂) (times : D₁ * t₁ = D₂ * t₂) (hm : m ≠ 1) (one : r₁ ^ m * t₁ = C) (two : r₂ ^ m * t₂ = C) :
    D₁ = D₂ := by
  have e := shift m h₁ h₂ hr ht rates times
  have c : 0 < C := by rw [← one]; exact mul_pos (rpow_pos_of_pos hr m) ht
  rw [one, two, div_self c.ne'] at e
  have l := congrArg log e
  rw [log_one, log_rpow (div_pos h₁ h₂)] at l
  have z := (mul_eq_zero.1 l.symm).resolve_left (sub_ne_zero.2 hm)
  have := eq_one_of_pos_of_log_eq_zero (div_pos h₁ h₂) z
  exact (div_eq_one_iff_eq h₂.ne').1 this

/-- **Theorem C3 (one factor is excluded).** Two creep tests on one steel have the same `σ/s(T)` at two temperatures with different
factors `D₁` and `D₂`, each common to the creep rate and the change of the state. Then no relation `r^m tr = C` with `m ≠ 1`
contains both tests. -/
theorem excluded {L : Steel V} {D₁ D₂ y t₁ t₂ r₁ r₂ m : ℝ} {x₁ x₂ : ℝ → V} {e₁ e₂ : ℝ → ℝ} (h₁ : 0 < D₁) (h₂ : 0 < D₂)
    (reg : LocallyLipschitzOn L.region (L.change y)) (one : Test L D₁ D₁ y x₁ e₁ t₁) (two : Test L D₂ D₂ y x₂ e₂ t₂)
    (m₁ : MinRate L D₁ y x₁ t₁ r₁) (m₂ : MinRate L D₂ y x₂ t₂ r₂) (hr : 0 < r₁) (hm : m ≠ 1) (differ : D₁ ≠ D₂) :
    ¬ ∃ C, r₁ ^ m * t₁ = C ∧ r₂ ^ m * t₂ = C := by
  rintro ⟨C, c₁, c₂⟩
  have a := commonFactor h₁ h₂ reg one two
  have t0 : 0 < t₁ := by
    obtain ⟨t, ht, -⟩ := m₁.1
    exact ht.1.trans_lt ht.2
  exact differ (equalFactors h₁ h₂ hr t0
    (sameMinimum h₁ h₂ h₁ h₂ a.1 (fun u hu => (a.2 u hu).1) m₁ m₂) a.1 hm c₁ c₂)

/-- A thermally activated factor `D₀ exp (-Q/(R T))` with `Q ≠ 0` has different values at different temperatures. -/
theorem activated {D₀ Q R T₁ T₂ : ℝ} (hD : D₀ ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) (h₁ : T₁ ≠ 0) (h₂ : T₂ ≠ 0) (differ : T₁ ≠ T₂) :
    D₀ * exp (-Q / (R * T₁)) ≠ D₀ * exp (-Q / (R * T₂)) := by
  intro e
  have a := exp_injective (mul_left_cancel₀ hD e)
  rw [div_eq_div_iff (mul_ne_zero hR h₁) (mul_ne_zero hR h₂)] at a
  have : Q * R * (T₁ - T₂) = 0 := by linarith
  exact (mul_ne_zero (mul_ne_zero hQ hR) (sub_ne_zero.2 differ)) this

/-- Two positive, continuous and increasing functions of `y = σ/s(T)` for Theorem C4: `D Φ` and `1/(D Θ)` obey `r^(1/2) tr = 1` for the
factor 4 if `1 ≤ y ≤ 2` and for the factor 1 if `3 ≤ y ≤ 4`. -/
theorem overlapFunctions : ∃ Φ Θ : ℝ → ℝ, ContinuousOn Φ (Ioi 0) ∧ ContinuousOn Θ (Ioi 0) ∧ StrictMonoOn Φ (Ioi 0) ∧
    StrictMonoOn Θ (Ioi 0) ∧ (∀ y > 0, 0 < Φ y ∧ 0 < Θ y) ∧
    (∀ y ∈ Icc (1 : ℝ) 2, (4 * Φ y) ^ (1 / 2 : ℝ) * (1 / (4 * Θ y)) = 1) ∧
    ∀ y ∈ Icc (3 : ℝ) 4, (1 * Φ y) ^ (1 / 2 : ℝ) * (1 / (1 * Θ y)) = 1 := by
  have pos : ∀ y : ℝ, 0 < max 1 (min 2 (4 - y)) := fun y => one_pos.trans_le (le_max_left _ _)
  have root : ∀ a : ℝ, 0 ≤ a → (a ^ 2) ^ (1 / 2 : ℝ) = a := fun a ha => by rw [← sqrt_eq_rpow, sqrt_sq ha]
  refine ⟨fun y => y ^ 4, fun y => y ^ 2 / max 1 (min 2 (4 - y)), by fun_prop,
    ContinuousOn.div (by fun_prop) (by fun_prop) fun y _ => (pos y).ne', fun a ha b _ l => pow_lt_pow_left₀ l (le_of_lt ha) (by norm_num),
    fun a ha b hb l => ?_, fun y hy => ⟨pow_pos hy 4, div_pos (pow_pos hy 2) (pos y)⟩, fun y hy => ?_, fun y hy => ?_⟩
  · exact div_lt_div₀ (pow_lt_pow_left₀ l (le_of_lt ha) (by norm_num))
      (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (pow_pos hb 2).le (pos b)
  · have k : max 1 (min 2 (4 - y)) = 2 := by rw [min_eq_left (by linarith [hy.2]), max_eq_right (by norm_num)]
    have y0 : 0 < y := by linarith [hy.1]
    beta_reduce
    rw [k, show 4 * y ^ 4 = (2 * y ^ 2) ^ 2 by ring, root _ (by positivity)]
    field_simp
    norm_num
  · have k : max 1 (min 2 (4 - y)) = 1 := max_eq_left ((min_le_right _ _).trans (by linarith [hy.1]))
    have y0 : 0 < y := by linarith [hy.1]
    beta_reduce
    rw [k, show 1 * y ^ 4 = (y ^ 2) ^ 2 by ring, root _ (by positivity)]
    field_simp

/-- **Theorem C4 (equal `σ/s(T)` is needed).** There is a steel with one factor, regular in the sense of Theorem A2, that has a test with
`r^(1/2) tr = 1` for the factor 4 at each `σ/s` from 1 to 2 and for the factor 1 at each `σ/s` from 3 to 4. So a relation with `m ≠ 1`
need not exclude one factor if no value of `σ/s(T)` is reached at both temperatures. -/
theorem overlapNeeded : ∃ L : Steel ℝ, (∀ y, LocallyLipschitzOn L.region (L.change y)) ∧
    (∀ y ∈ Icc (1 : ℝ) 2, ∃ x e tr r, Test L 4 4 y x e tr ∧ MinRate L 4 y x tr r ∧ r ^ (1 / 2 : ℝ) * tr = 1) ∧
    ∀ y ∈ Icc (3 : ℝ) 4, ∃ x e tr r, Test L 1 1 y x e tr ∧ MinRate L 1 y x tr r ∧ r ^ (1 / 2 : ℝ) * tr = 1 := by
  obtain ⟨Φ, Θ, -, -, -, -, pos, low, high⟩ := overlapFunctions
  obtain ⟨L, -, reg, tests⟩ := steady Φ Θ
  refine ⟨L, reg, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, e, a, b⟩ := tests 4 (by norm_num) y (pos y (by linarith [hy.1])).2
    exact ⟨x, e, _, _, a, b, low y hy⟩
  · obtain ⟨x, e, a, b⟩ := tests 1 one_pos y (pos y (by linarith [hy.1])).2
    exact ⟨x, e, _, _, a, b, high y hy⟩

/-! ## Statement D: slopes in the Monkman-Grant diagram -/

/-- The slope of the line through two points of a curve `(F w, G w)` tends to the ratio of the derivatives. -/
theorem secant {F G : ℝ → ℝ} {F' G' a : ℝ} (hF : HasDerivAt F F' a) (hG : HasDerivAt G G' a) (h : F' ≠ 0) :
    Tendsto (fun w => (G w - G a) / (F w - F a)) (𝓝[≠] a) (𝓝 (G' / F')) := by
  refine ((hasDerivAt_iff_tendsto_slope.1 hG).div (hasDerivAt_iff_tendsto_slope.1 hF) h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have : w - a ≠ 0 := sub_ne_zero.2 hw
  rw [Pi.div_apply, slope_def_field, slope_def_field]
  field_simp

/-- **Theorem D3 (slope along temperature).** With two factors, tests at different temperatures with the same `σ/s(T)` lie in the
diagram of `ln tr` against `ln r` on a curve with the slope `-Q₂/Q₁`. The slope is the limit of that of the line through the tests at
`1/(R v)` and `1/(R w)`. -/
theorem slopeTemperature {D₁ D₂ s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v Q₁ Q₂ : ℝ} (creep : Scaled D₁ s Φ r σ v)
    (life : Scaled D₂ s Θ (fun σ v => 1 / tr σ v) σ v) (hs : ContinuousAt s v)
    (h₁ : HasDerivAt (fun w => log (D₁ w)) (-Q₁) v) (h₂ : HasDerivAt (fun w => log (D₂ w)) (-Q₂) v) (hQ : Q₁ ≠ 0) :
    Tendsto (fun w => (log (tr (σ / s v * s w) w) - log (tr σ v)) / (log (r (σ / s v * s w) w) - log (r σ v))) (𝓝[≠] v)
      (𝓝 (-(Q₂ / Q₁))) := by
  have a := constantRatio creep hs h₁
  have b := (constantRatio life hs h₂).fun_neg
  simp only [one_div, log_inv, neg_neg] at b
  have c := secant a b (neg_ne_zero.2 hQ)
  simp only [div_mul_cancel₀ _ creep.strength.self_of_nhds.ne', div_neg] at c
  exact c

/-- **Theorem D4 (slope along stress).** Tests at one temperature lie in the same diagram on a curve with the slope `-nt/n`, where
`n` and `nt` are the exponents of the creep rate and of `1/tr` at this temperature. No activation energy is used. -/
theorem slopeStress {r tr : ℝ → ℝ → ℝ} {σ v n nt : ℝ} (hσ : 0 < σ) (a : HasDerivAt (fun x => log (r (exp x) v)) n (log σ))
    (b : HasDerivAt (fun x => log (1 / tr (exp x) v)) nt (log σ)) (hn : n ≠ 0) :
    Tendsto (fun x => (log (tr (exp x) v) - log (tr σ v)) / (log (r (exp x) v) - log (r σ v))) (𝓝[≠] (log σ))
      (𝓝 (-(nt / n))) := by
  have c := b.fun_neg
  simp only [one_div, log_inv, neg_neg] at c
  have d := secant a c hn
  simp only [exp_log hσ, neg_div] at d
  exact d

/-- Theorem D4, constant stress. Tests at one stress and different temperatures lie on a curve with the slope `-Qt/Q`, where `Q` and `Qt`
are the apparent activation energies at constant stress. -/
theorem slopeConstantStress {r tr : ℝ → ℝ → ℝ} {σ v n Q nt Qt : ℝ} (a : Apparent r σ v n Q)
    (b : Apparent (fun σ v => 1 / tr σ v) σ v nt Qt) (hQ : Q ≠ 0) :
    Tendsto (fun w => (log (tr σ w) - log (tr σ v)) / (log (r σ w) - log (r σ v))) (𝓝[≠] v) (𝓝 (-(Qt / Q))) := by
  have c := b.heat.fun_neg
  simp only [one_div, log_inv, neg_neg] at c
  have d := secant a.heat c (neg_ne_zero.2 hQ)
  rwa [div_neg] at d

/-- If `r^m tr` is constant along a curve of tests, the derivatives of `ln r` and of `ln (1/tr)` have the ratio `m`. -/
theorem alongCurve {F G : ℝ → ℝ} {m C F' G' a : ℝ} (hF : HasDerivAt (fun w => log (F w)) F' a)
    (hG : HasDerivAt (fun w => log (1 / G w)) G' a) (posF : ∀ᶠ w in 𝓝 a, 0 < F w) (posG : ∀ᶠ w in 𝓝 a, 0 < 1 / G w)
    (h : ∀ᶠ w in 𝓝 a, F w ^ m * G w = C) : G' = m * F' := by
  have e : (fun w => m * log (F w) - log (1 / G w)) =ᶠ[𝓝 a] fun _ => log C := by
    filter_upwards [posF, posG, h] with w f g c
    have g' : 0 < G w := one_div_pos.1 g
    rw [← c, log_mul (rpow_pos_of_pos f m).ne' g'.ne', log_rpow f, one_div, log_inv]
    ring
  have z := ((hF.const_mul m).sub hG).unique ((hasDerivAt_const a (log C)).congr_of_eventuallyEq e)
  linarith

/-- **Theorem D5 (one relation with one exponent).** With two factors, let `r^m tr = C` hold for the tests near one stress and
temperature that have the same `σ/s(T)`, and for those that have the same temperature. Let `n` and `nt` be the exponents at constant
temperature. Then `Q₂ = m Q₁` and `nt = m n`. If `Q₁` and `n` are not zero, `Q₂/Q₁ = nt/n = m`. Apparent activation energies at
constant stress are not used and need not exist. -/
theorem oneExponent {D₁ D₂ s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v Q₁ Q₂ n nt m C : ℝ} (creep : Scaled D₁ s Φ r σ v)
    (life : Scaled D₂ s Θ (fun σ v => 1 / tr σ v) σ v) (hs : ContinuousAt s v)
    (h₁ : HasDerivAt (fun w => log (D₁ w)) (-Q₁) v) (h₂ : HasDerivAt (fun w => log (D₂ w)) (-Q₂) v)
    (a : HasDerivAt (fun x => log (r (exp x) v)) n (log σ)) (b : HasDerivAt (fun x => log (1 / tr (exp x) v)) nt (log σ))
    (temperature : ∀ᶠ w in 𝓝 v, r (σ / s v * s w) w ^ m * tr (σ / s v * s w) w = C)
    (stress : ∀ᶠ x in 𝓝 (log σ), r (exp x) v ^ m * tr (exp x) v = C) :
    Q₂ = m * Q₁ ∧ nt = m * n ∧ (Q₁ ≠ 0 → n ≠ 0 → Q₂ / Q₁ = m ∧ nt / n = m) := by
  have sv := creep.strength.self_of_nhds
  -- the rates are positive along both curves
  have posT : ∀ {D Φ : ℝ → ℝ} {r : ℝ → ℝ → ℝ}, Scaled D s Φ r σ v → ∀ᶠ w in 𝓝 v, 0 < r (σ / s v * s w) w :=
    fun {D Φ r} h => by
      filter_upwards [alongRatio (p := fun a w => r a w = D w * Φ (a / s w)) sv hs h.law, h.factor, h.strength] with w l d p
      rw [l, mul_div_cancel_right₀ _ p.ne']
      exact mul_pos d h.shape.self_of_nhds
  have posS : ∀ {D Φ : ℝ → ℝ} {r : ℝ → ℝ → ℝ}, Scaled D s Φ r σ v → ∀ᶠ x in 𝓝 (log σ), 0 < r (exp x) v :=
    fun {D Φ r} h => by
      have c : ContinuousAt (fun x : ℝ => (exp x, v)) (log σ) := by fun_prop
      have c' : ContinuousAt (fun x : ℝ => exp x / s v) (log σ) := by fun_prop
      filter_upwards [c.eventually (by simpa [exp_log h.stress] using h.law),
        c'.eventually (by simpa [exp_log h.stress] using h.shape)] with x l p
      rw [l]; exact mul_pos h.factor.self_of_nhds p
  have e₁ : -Q₂ = m * -Q₁ := alongCurve (constantRatio creep hs h₁) (constantRatio life hs h₂) (posT creep) (posT life) temperature
  have e₂ : nt = m * n := alongCurve a b (posS creep) (posS life) stress
  have e₃ : Q₂ = m * Q₁ := by linarith
  exact ⟨e₃, e₂, fun q z => ⟨by rw [e₃, mul_div_cancel_right₀ _ q], by rw [e₂, mul_div_cancel_right₀ _ z]⟩⟩

/-- **Theorem D6 (one relation and one factor).** If the creep rate and `1/tr` have the same factor with the activation energy
`Q_D ≠ 0`, the relation of Theorem D5 has the exponent `m = 1`, and the exponents `n` and `nt` are equal. -/
theorem oneFactorExponent {D s Φ Θ : ℝ → ℝ} {r tr : ℝ → ℝ → ℝ} {σ v QD n nt m C : ℝ} (creep : Scaled D s Φ r σ v)
    (life : Scaled D s Θ (fun σ v => 1 / tr σ v) σ v) (hs : ContinuousAt s v)
    (hD : HasDerivAt (fun w => log (D w)) (-QD) v) (hQ : QD ≠ 0)
    (a : HasDerivAt (fun x => log (r (exp x) v)) n (log σ)) (b : HasDerivAt (fun x => log (1 / tr (exp x) v)) nt (log σ))
    (temperature : ∀ᶠ w in 𝓝 v, r (σ / s v * s w) w ^ m * tr (σ / s v * s w) w = C)
    (stress : ∀ᶠ x in 𝓝 (log σ), r (exp x) v ^ m * tr (exp x) v = C) : m = 1 ∧ nt = n := by
  obtain ⟨e₁, e₂, -⟩ := oneExponent creep life hs hD hD a b temperature stress
  have m1 : m = 1 := mul_right_cancel₀ hQ (by linarith)
  exact ⟨m1, by rw [e₂, m1, one_mul]⟩

/-! ## Examples with numbers

A steel with damage `x`, which begins at 0 and is 1 at rupture: `dx/dt = D y⁴/(1 - x)` and the creep rate `D 0.1 y⁵/(1 - x)`, a case of
the equations of Kachanov and Rabotnov. Then `x = 1 - √(1 - 2 D y⁴ t)`, `tr = 1/(2 D y⁴)`, and the minimum creep rate is the initial
one, `0.1 D y⁵`. -/

/-- The steel of the examples. -/
def damaging : Steel ℝ where
  region := Iio 1
  change y x := y ^ 4 / (1 - x)
  creep y x := 0.1 * y ^ 5 / (1 - x)
  broken _ x _ := 1 ≤ x
  start := 0

/-- Its damage. -/
def damage (Ds y t : ℝ) : ℝ := 1 - √(1 - 2 * Ds * y ^ 4 * t)

theorem damaging_regular (y : ℝ) : LocallyLipschitzOn damaging.region (damaging.change y) :=
  regular isOpen_Iio (contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) fun _ h => sub_ne_zero.2 (ne_of_gt h))

theorem damaging_strainless : Strainless damaging := fun _ _ _ _ h => h

/-- The closed form is a test in the sense of `Test`, for any factors. -/
theorem damaging_test (Dc : ℝ) {Ds y : ℝ} (hD : 0 < Ds) (hy : 0 < y) :
    Test damaging Dc Ds y (damage Ds y) (fun t => 0.1 * y * (Dc / Ds) * damage Ds y t) (1 / (2 * Ds * y ^ 4)) := by
  have k : 0 < 2 * Ds * y ^ 4 := by positivity
  have inside : ∀ {t}, t ∈ Ico 0 (1 / (2 * Ds * y ^ 4)) → 0 < 1 - 2 * Ds * y ^ 4 * t := fun {t} ht => by
    have := (lt_div_iff₀ k).1 ht.2
    linarith
  have deriv : ∀ {t}, t ∈ Ico 0 (1 / (2 * Ds * y ^ 4)) →
      HasDerivAt (damage Ds y) (Ds * (y ^ 4 / √(1 - 2 * Ds * y ^ 4 * t))) t := fun {t} ht => by
    have a := ((((hasDerivAt_id' t).const_mul (2 * Ds * y ^ 4)).const_sub 1).sqrt (inside ht).ne').const_sub 1
    refine a.congr_deriv ?_
    have := (sqrt_pos.2 (inside ht)).ne'
    field_simp
  have cont : Continuous (damage Ds y) := by unfold damage; fun_prop
  exact
    { state := fun t ht => by simpa [damaging, damage] using (deriv ht).hasDerivWithinAt
      strain := fun t ht => ((deriv ht).const_mul (0.1 * y * (Dc / Ds))).hasDerivWithinAt.congr_deriv (by
        have := (sqrt_pos.2 (inside ht)).ne'
        simp only [damaging, damage, sub_sub_cancel]
        field_simp)
      inside := fun t ht => by
        have := sqrt_pos.2 (inside ht)
        simp only [damaging, damage, mem_Iio]; linarith
      contState := cont.continuousOn
      contStrain := (cont.const_mul _).continuousOn
      startState := by simp [damaging, damage]
      startStrain := by simp [damage]
      rupture := ⟨⟨(one_div_pos.2 k).le, by
        simp only [damaging, damage, mul_one_div_cancel k.ne', sub_self, sqrt_zero, sub_zero, le_refl]⟩, fun t ht => by
        have h : √(1 - 2 * Ds * y ^ 4 * t) ≤ 0 := by
          have := ht.2
          simp only [damaging, damage] at this; linarith
        have := sqrt_eq_zero'.1 (le_antisymm h (sqrt_nonneg _))
        exact (div_le_iff₀ k).2 (by linarith)⟩ }

theorem damaging_rate {Dc Ds y : ℝ} (hc : 0 < Dc) (hD : 0 < Ds) (hy : 0 < y) :
    MinRate damaging Dc y (damage Ds y) (1 / (2 * Ds * y ^ 4)) (0.1 * Dc * y ^ 5) := by
  have k : 0 < 2 * Ds * y ^ 4 := by positivity
  constructor
  · exact ⟨0, ⟨le_rfl, one_div_pos.2 k⟩, by simp [damaging, damage]; ring⟩
  · rintro _ ⟨t, ht, rfl⟩
    have p : 0 < 1 - 2 * Ds * y ^ 4 * t := by
      have := (lt_div_iff₀ k).1 ht.2
      linarith
    have l : √(1 - 2 * Ds * y ^ 4 * t) ≤ 1 := sqrt_le_one.2 (by nlinarith [mul_nonneg k.le ht.1])
    simp only [damaging, damage, sub_sub_cancel]
    rw [show 0.1 * Dc * y ^ 5 = Dc * (0.1 * y ^ 5) by ring]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (sqrt_pos.2 p)).2
      (mul_le_of_le_one_right (by positivity) l)) hc.le

/-- Theorem A1. The test with the factors 1 gives that with the factors 4. -/
theorem Example.timeScale_applied : Test damaging (4 * 1) (4 * 1) 1 (fun t => damage 1 1 (4 * t)) (fun t => 0.1 * 1 * (1 / 1) * damage 1 1 (4 * t))
    (1 / (2 * 1 * 1 ^ 4) / 4) :=
  timeScale (by norm_num) (damaging_test 1 one_pos one_pos)

/-- Theorem A2. The factors 1 and 4 at `σ/s = 1` give the times to rupture 1/2 and 1/8. -/
theorem Example.commonFactor_applied : (1 : ℝ) * (1 / 2) = 4 * (1 / 8) := by
  have a := (commonFactor one_pos (by norm_num : (0 : ℝ) < 4) (damaging_regular 1) (damaging_test 1 one_pos one_pos)
    (damaging_test 4 (by norm_num) one_pos)).1
  norm_num at a ⊢

/-- Theorem A3. All stresses and temperatures, the factor `10¹⁴ exp (-300/(R T))` and the strength `10 exp (20/(R T))`, with `R T` in
kJ/mol. -/
theorem Example.oneFactor_applied : ∃ τ ρ : ℝ → ℝ, ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    10 ^ 14 * exp (-300 / (0.0083145 * p.2)) *
        (1 / (2 * (10 ^ 14 * exp (-300 / (0.0083145 * p.2))) * (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ^ 4)) =
      τ (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ∧
    0.1 * (10 ^ 14 * exp (-300 / (0.0083145 * p.2))) * (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ^ 5 =
      10 ^ 14 * exp (-300 / (0.0083145 * p.2)) * ρ (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ∧
    0.1 * (10 ^ 14 * exp (-300 / (0.0083145 * p.2))) * (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ^ 5 *
        (1 / (2 * (10 ^ 14 * exp (-300 / (0.0083145 * p.2))) * (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ^ 4)) =
      ρ (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) * τ (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) :=
  oneFactor (L := damaging) (D := fun T => 10 ^ 14 * exp (-300 / (0.0083145 * T)))
    (s := fun T => 10 * exp (20 / (0.0083145 * T))) (fun _ _ => by positivity) (fun _ _ => damaging_regular _)
    (fun p hp => damaging_test _ (by positivity) (div_pos hp.1 (by positivity)))
    (fun p hp => damaging_rate (by positivity) (by positivity) (div_pos hp.1 (by positivity)))

/-- Theorem D1. The creep rate has the factors 1 and 3, the damage the factors 1 and 2. The times to rupture are 1/2 and 1/4. -/
theorem Example.twoFactors_applied : (1 : ℝ) * (1 / 2) = 2 * (1 / 4) := by
  have a := (twoFactors damaging_strainless one_pos two_pos (damaging_regular 1) (damaging_test 1 one_pos one_pos)
    (damaging_test 3 two_pos one_pos)).1
  norm_num at a ⊢

/-! The rates of this steel as functions of the stress `σ` and of `v = 1/(R T)` in mol/kJ: the strength `exp (20 v)` has `θ = 20`
kJ/mol, and a factor `exp (-Q v)` the activation energy `Q`. The creep rate has the exponent 5 and `1/tr` the exponent 4. -/

/-- A rate `exp (-Q v) A (σ/s)^k`. -/
def power (Q A : ℝ) (k : ℕ) (σ v : ℝ) : ℝ := exp (-Q * v) * (A * (σ / exp (20 * v)) ^ k)

theorem linear (c v : ℝ) : HasDerivAt (fun w => log (exp (c * w))) c v := by
  simpa using (hasDerivAt_id' v).const_mul c

theorem power_scaled (Q : ℝ) {A σ : ℝ} (k : ℕ) (v : ℝ) (hA : 0 < A) (hσ : 0 < σ) :
    Scaled (fun w => exp (-Q * w)) (fun w => exp (20 * w)) (fun y => A * y ^ k) (power Q A k) σ v :=
  ⟨hσ, .of_forall fun _ => exp_pos _, .of_forall fun _ => exp_pos _, by
    filter_upwards [Ioi_mem_nhds (div_pos hσ (exp_pos (20 * v)))] with y hy
    exact mul_pos hA (pow_pos hy k), .of_forall fun _ => rfl⟩

theorem life_scaled (Q : ℝ) {A σ : ℝ} (k : ℕ) (v : ℝ) (hA : 0 < A) (hσ : 0 < σ) :
    Scaled (fun w => exp (-Q * w)) (fun w => exp (20 * w)) (fun y => A * y ^ k) (fun σ v => 1 / (1 / power Q A k σ v)) σ v := by
  simpa only [one_div_one_div] using power_scaled Q k v hA hσ

/-- Theorem B1. The exponent is `k` and the activation energy `Q + 20 k`. -/
theorem power_apparent (Q : ℝ) {A σ : ℝ} (k : ℕ) (v : ℝ) (hA : 0 < A) (hσ : 0 < σ) :
    Apparent (power Q A k) σ v k (Q + 20 * k) := by
  have y0 : 0 < σ / exp (20 * v) := div_pos hσ (exp_pos _)
  have a := apparent (power_scaled Q k v hA hσ) ((hasDerivAt_pow k (σ / exp (20 * v))).const_mul A) (linear (-Q) v) (linear 20 v)
  have e : σ / exp (20 * v) * (A * (k * (σ / exp (20 * v)) ^ (k - 1))) / (A * (σ / exp (20 * v)) ^ k) = k := by
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rwa [e] at a

theorem life_apparent (Q : ℝ) {A σ : ℝ} (k : ℕ) (v : ℝ) (hA : 0 < A) (hσ : 0 < σ) :
    Apparent (fun σ v => 1 / (1 / power Q A k σ v)) σ v k (Q + 20 * k) := by
  simpa only [one_div_one_div] using power_apparent Q k v hA hσ

theorem smooth (A : ℝ) (k : ℕ) (y : ℝ) : DifferentiableAt ℝ (fun y : ℝ => A * y ^ k) y := by fun_prop

/-- Theorem A5. All tests on the steel of the examples at positive stresses, with two factors, near 100 MPa and 873 K. -/
theorem Example.fromTests_applied : ∃ Φ Θ : ℝ → ℝ,
    Scaled (fun w => exp (-300 * w)) (fun w => exp (20 * w)) Φ
      (fun σ v => 0.1 * exp (-300 * v) * (σ / exp (20 * v)) ^ 5) 100 (1 / (0.0083145 * 873)) ∧
    Scaled (fun w => exp (-240 * w)) (fun w => exp (20 * w)) Θ
      (fun σ v => 1 / (1 / (2 * exp (-240 * v) * (σ / exp (20 * v)) ^ 4))) 100 (1 / (0.0083145 * 873)) :=
  fromTests (L := damaging) (P := Ioi 0 ×ˢ univ) (Dc := fun w => exp (-300 * w)) (Ds := fun w => exp (-240 * w))
    (s := fun w => exp (20 * w)) (r := fun σ v => 0.1 * exp (-300 * v) * (σ / exp (20 * v)) ^ 5)
    (tr := fun σ v => 1 / (2 * exp (-240 * v) * (σ / exp (20 * v)) ^ 4))
    (x := fun σ v => damage (exp (-240 * v)) (σ / exp (20 * v)))
    (e := fun σ v t => 0.1 * (σ / exp (20 * v)) * (exp (-300 * v) / exp (-240 * v)) * damage (exp (-240 * v)) (σ / exp (20 * v)) t)
    (prod_mem_nhds (Ioi_mem_nhds (by norm_num)) univ_mem) (by norm_num) (.inr damaging_strainless) (fun _ _ => exp_pos _)
    (fun _ _ => exp_pos _) (fun _ _ => exp_pos _) (fun _ _ => damaging_regular _)
    (fun p hp => damaging_test _ (exp_pos _) (div_pos hp.1 (exp_pos _)))
    (fun p hp => damaging_rate (exp_pos _) (exp_pos _) (div_pos hp.1 (exp_pos _)))
    (fun p hp => by have := div_pos hp.1 (exp_pos (20 * p.2)); positivity)

/-- An activation energy of 400 kJ/mol in `v` is that in `T`, at 873 K. -/
theorem Example.inTemperature_applied : HasDerivAt (fun T : ℝ => (fun w => -400 * w) (1 / (0.0083145 * T))) (400 / (0.0083145 * 873 ^ 2)) 873 :=
  (inTemperature (by norm_num) (by norm_num)).1 (((hasDerivAt_id' _).const_mul (-400 : ℝ)).congr_deriv (mul_one _))

/-- Theorem B2. One factor with 300 kJ/mol: the apparent activation energies are 400 and 380 kJ/mol, and `20 = 20 (5 - 4)`. -/
theorem Example.difference_applied : (400 : ℝ) - 380 = 20 * (5 - 4) ∧ ((20 : ℝ) ≠ 0 → ((400 : ℝ) = 380 ↔ (5 : ℝ) = 4)) := by
  have a := power_apparent 300 (A := 0.1) (σ := 100) 5 0.1378 (by norm_num) (by norm_num)
  have b := life_apparent 300 (A := 2) (σ := 100) 4 0.1378 (by norm_num) (by norm_num)
  have c := difference (power_scaled 300 5 _ (by norm_num) (by norm_num)) (life_scaled 300 4 _ (by norm_num) (by norm_num))
    (smooth _ _ _) (smooth _ _ _) (linear _ _) (linear _ _) a b
  norm_num at c ⊢

/-- Theorem B3. The same steel at 100 and 200 MPa. -/
theorem Example.power_apparent_applied : ((400 : ℝ) - 380) / (5 - 4) = 20 ∧ ((400 : ℝ) - 380) / (5 - 4) = 20 := by
  have a := fun (σ : ℝ) (h : 0 < σ) => power_apparent 300 (A := 0.1) 5 0.1378 (by norm_num) h
  have b := fun (σ : ℝ) (h : 0 < σ) => life_apparent 300 (A := 2) 4 0.1378 (by norm_num) h
  have c := sameRatio (power_scaled 300 5 _ (by norm_num) (by norm_num)) (life_scaled 300 4 _ (by norm_num) (by norm_num))
    (power_scaled 300 5 _ (by norm_num) (by norm_num)) (life_scaled 300 4 _ (by norm_num) (by norm_num))
    (smooth _ _ _) (smooth _ _ _) (smooth _ _ _) (smooth _ _ _) (linear _ _) (linear _ _) (a 100 (by norm_num))
    (b 100 (by norm_num)) (a 200 (by norm_num)) (b 200 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at c ⊢

/-- Theorem B4. Along constant `σ/s` the activation energies of the creep rate and of `1/tr` are both 300 kJ/mol. -/
theorem Example.constantRatio_applied : HasDerivAt (fun w => log (power 300 0.1 5 (100 / exp (20 * 0.1378) * exp (20 * w)) w)) (-300) 0.1378 ∧
    HasDerivAt (fun w => log (1 / (1 / power 300 2 4 (100 / exp (20 * 0.1378) * exp (20 * w)) w))) (-300) 0.1378 :=
  ⟨constantRatio (power_scaled (σ := 100) 300 5 _ (by norm_num) (by norm_num)) (by fun_prop) (linear _ _),
    constantRatio (life_scaled (σ := 100) 300 4 _ (by norm_num) (by norm_num)) (by fun_prop) (linear _ _)⟩

/-- Theorem B4 with a modulus that is 500 times the strength. -/
theorem Example.constantModulusRatio_applied : HasDerivAt (fun w => log (power 300 0.1 5 (100 / (500 * exp (20 * 0.1378)) * (500 * exp (20 * w))) w)) (-300) 0.1378 :=
  constantModulusRatio (E := fun w => 500 * exp (20 * w)) (c := 1 / 500) (power_scaled (σ := 100) 300 5 _ (by norm_num) (by norm_num))
    (.of_forall fun w => by ring) (by fun_prop) (linear _ _)

/-- Theorem C1. The steel of the examples at `σ/s = 1` with the factors 16 and 1: minimum creep rates 1.6 and 0.1, times to rupture
1/32 and 1/2. For `m = 3/4` the two values of `r^m tr` have the ratio `16^(-1/4) = 1/2`. -/
theorem Example.shift_applied : (1.6 : ℝ) ^ (3 / 4 : ℝ) * (1 / 32) / (0.1 ^ (3 / 4 : ℝ) * (1 / 2)) = (16 / 1) ^ (3 / 4 - 1 : ℝ) :=
  shift _ (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem Example.power_value : ((16 : ℝ) / 1) ^ (3 / 4 - 1 : ℝ) = 1 / 2 := by
  rw [show (16 : ℝ) / 1 = 2 ^ (4 : ℝ) by norm_num, ← rpow_mul two_pos.le]
  norm_num [rpow_neg_one]

/-- Theorem C2. A test with the factor 2 has the creep rate 0.2 and the life 1/4. A second test at the same `σ/s` has the factor `D`,
the creep rate `0.1 D` and the life `1/(2 D)`. One relation with `m = 4/5` contains both only for `D = 2`. -/
theorem Example.equalFactors_applied :
    ∃! D : ℝ, 0 < D ∧ (0.1 * D) ^ (4 / 5 : ℝ) * (1 / (2 * D)) = 0.2 ^ (4 / 5 : ℝ) * (1 / 4) := by
  refine ⟨2, ⟨two_pos, by norm_num⟩, fun D ⟨hD, same⟩ => ?_⟩
  exact equalFactors (r₁ := 0.1 * D) (r₂ := 0.2) (t₁ := 1 / (2 * D)) (t₂ := 1 / 4) hD two_pos (by positivity) (by positivity)
    (by field_simp; norm_num) (by field_simp; norm_num) (by norm_num) same rfl

/-- Theorem C3. Damage and creep with the factors 16 and 1 at two temperatures. -/
theorem Example.excluded_applied : ¬ ∃ C, (0.1 * 16 * 1 ^ 5 : ℝ) ^ (4 / 5 : ℝ) * (1 / (2 * 16 * 1 ^ 4)) = C ∧
    (0.1 * 1 * 1 ^ 5 : ℝ) ^ (4 / 5 : ℝ) * (1 / (2 * 1 * 1 ^ 4)) = C :=
  excluded (by norm_num) one_pos (damaging_regular 1) (damaging_test 16 (by norm_num) one_pos) (damaging_test 1 one_pos one_pos)
    (damaging_rate (by norm_num) (by norm_num) one_pos) (damaging_rate one_pos one_pos one_pos) (by norm_num) (by norm_num)
    (by norm_num)

/-- 300 kJ/mol at 873 and 923 K. -/
theorem Example.activated_applied : 10 ^ 14 * exp (-300 / (0.0083145 * 873)) ≠ 10 ^ 14 * exp (-300 / (0.0083145 * 923)) :=
  activated (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Theorem D2. Creep with 300 and damage with 240 kJ/mol: the apparent activation energies are 400 and 320 kJ/mol. -/
theorem Example.power_apparent_applied_2 : (400 : ℝ) = 300 + 20 * 5 ∧ (320 : ℝ) = 240 + 20 * 4 ∧ (400 : ℝ) - 320 = 300 - 240 + 20 * (5 - 4) := by
  have a := power_apparent 300 (A := 0.1) (σ := 100) 5 0.1378 (by norm_num) (by norm_num)
  have b := life_apparent 240 (A := 2) (σ := 100) 4 0.1378 (by norm_num) (by norm_num)
  have c := twoEnergies (power_scaled 300 5 _ (by norm_num) (by norm_num)) (life_scaled 240 4 _ (by norm_num) (by norm_num))
    (smooth _ _ _) (smooth _ _ _) (linear _ _) (linear _ _) (linear _ _) a b
  norm_num at c ⊢

/-- Theorem D3. The slope along temperature at constant `σ/s` is `-240/300`. -/
theorem Example.slopeTemperature_applied : Tendsto (fun w => (log (1 / power 240 2 4 (100 / exp (20 * 0.1378) * exp (20 * w)) w) - log (1 / power 240 2 4 100 0.1378)) /
      (log (power 300 0.1 5 (100 / exp (20 * 0.1378) * exp (20 * w)) w) - log (power 300 0.1 5 100 0.1378)))
    (𝓝[≠] 0.1378) (𝓝 (-(240 / 300))) :=
  slopeTemperature (v := 0.1378) (s := fun w => exp (20 * w)) (r := power 300 0.1 5)
    (tr := fun σ v => 1 / power 240 2 4 σ v) (power_scaled (σ := 100) 300 5 _ (by norm_num) (by norm_num))
    (life_scaled (σ := 100) 240 4 _ (by norm_num) (by norm_num)) (by fun_prop) (linear _ _) (linear _ _) (by norm_num)

/-- Theorem D4. The slope along stress is `-4/5`. -/
theorem Example.slopeStress_applied : Tendsto (fun x => (log (1 / power 240 2 4 (exp x) 0.1378) - log (1 / power 240 2 4 100 0.1378)) /
      (log (power 300 0.1 5 (exp x) 0.1378) - log (power 300 0.1 5 100 0.1378))) (𝓝[≠] (log 100)) (𝓝 (-((4 : ℕ) / (5 : ℕ)))) :=
  slopeStress (tr := fun σ v => 1 / power 240 2 4 σ v) (by norm_num) (power_apparent 300 5 _ (by norm_num) (by norm_num)).stress
    (life_apparent 240 4 _ (by norm_num) (by norm_num)).stress (by norm_num)

/-- Theorem D4, constant stress. The slope along temperature at 100 MPa is `-(240 + 20 · 4)/(300 + 20 · 5) = -320/400`. -/
theorem Example.slopeConstantStress_applied : Tendsto (fun w => (log (1 / power 240 2 4 100 w) - log (1 / power 240 2 4 100 0.1378)) /
      (log (power 300 0.1 5 100 w) - log (power 300 0.1 5 100 0.1378))) (𝓝[≠] 0.1378)
    (𝓝 (-((240 + 20 * (4 : ℕ)) / (300 + 20 * (5 : ℕ))))) :=
  slopeConstantStress (tr := fun σ v => 1 / power 240 2 4 σ v) (power_apparent 300 5 _ (by norm_num) (by norm_num))
    (life_apparent 240 4 _ (by norm_num) (by norm_num)) (by norm_num)

/-- With `Q₂ = Q₁ 4/5` all tests lie on one relation with `m = 4/5`. -/
theorem onOneLine {σ : ℝ} (hσ : 0 < σ) (Q₁ Q₂ m v : ℝ) (k j : ℕ) (hQ : Q₂ = m * Q₁) (hk : (j : ℝ) = m * k) :
    power Q₁ 0.1 k σ v ^ m * (1 / power Q₂ 2 j σ v) = 0.1 ^ m / 2 := by
  have y0 : 0 < σ / exp (20 * v) := div_pos hσ (exp_pos _)
  have a := (exp_pos (-Q₂ * v)).ne'
  have b := (pow_pos y0 j).ne'
  have e₁ : exp (-Q₁ * v) ^ m = exp (-Q₂ * v) := by rw [← exp_mul, hQ]; congr 1; ring
  have e₂ : ((σ / exp (20 * v)) ^ k) ^ m = (σ / exp (20 * v)) ^ j := by
    rw [← rpow_natCast, ← rpow_mul y0.le, mul_comm (k : ℝ), ← hk, rpow_natCast]
  simp only [power]
  rw [mul_rpow (exp_pos _).le (by positivity), mul_rpow (by norm_num) (by positivity), e₁, e₂]
  field_simp

/-- Theorem D5. Creep with 300 and damage with 240 kJ/mol, the exponents 5 and 4, and one relation with `m = 4/5`. -/
theorem Example.oneExponent_applied : (240 : ℝ) / 300 = 4 / 5 ∧ (4 : ℝ) / 5 = 4 / 5 := by
  have a := (oneExponent (tr := fun σ v => 1 / power 240 2 4 σ v) (m := 4 / 5) (C := 0.1 ^ (4 / 5 : ℝ) / 2) (σ := 100)
    (power_scaled 300 (A := 0.1) 5 0.1378 (by norm_num) (by norm_num)) (life_scaled 240 4 _ (by norm_num) (by norm_num))
    (by fun_prop) (linear _ _) (linear _ _) (power_apparent 300 5 _ (by norm_num) (by norm_num)).stress
    (life_apparent 240 4 _ (by norm_num) (by norm_num)).stress
    (.of_forall fun w => onOneLine (by positivity) _ _ _ _ _ _ (by norm_num) (by norm_num))
    (.of_forall fun x => onOneLine (exp_pos x) _ _ _ _ _ _ (by norm_num) (by norm_num))).2.2 (by norm_num) (by norm_num)
  norm_num at a ⊢

/-- Theorem D6. One factor with 300 kJ/mol, the exponent 5 for both rates, and `r tr` constant. -/
theorem Example.oneFactorExponent_applied : (1 : ℝ) = 1 ∧ ((5 : ℕ) : ℝ) = (5 : ℕ) :=
  oneFactorExponent (tr := fun σ v => 1 / power 300 2 5 σ v) (m := 1) (C := 0.1 ^ (1 : ℝ) / 2) (σ := 100)
    (power_scaled 300 (A := 0.1) 5 0.1378 (by norm_num) (by norm_num)) (life_scaled 300 5 _ (by norm_num) (by norm_num))
    (by fun_prop) (linear _ _) (by norm_num) (power_apparent 300 5 _ (by norm_num) (by norm_num)).stress
    (life_apparent 300 5 _ (by norm_num) (by norm_num)).stress
    (.of_forall fun w => onOneLine (by positivity) _ _ _ _ _ _ (by norm_num) (by norm_num))
    (.of_forall fun x => onOneLine (exp_pos x) _ _ _ _ _ _ (by norm_num) (by norm_num))

end RuptureTimeScale
