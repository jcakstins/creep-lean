module

public import Part1.CreepScatter

/-!
# Topic 1, Part F (continued) — a band of creep laws

What the statements of `CreepScatter.lean` say about a band of creep coefficients and about a
ductility with shelves, for the dwell of Part F (Norton creep, constant follow-up).

* `F13` the bound of `F10` carries over to a ductility with constant shelves, and the
  lower-shelf estimate bounds the same damage. Neither contains a creep coefficient.
* `F14` when the bound of `F10` is the smaller of the two.
* `F15` which end of a band gives the most damage, for a ductility that rises with strain rate.
* `F16`, `F16a` a damage rate that depends on stress only: the slowest law is the worst.
* `F17` for one creep coefficient the damage depends on the ductility constants only through
  `q = 1 + m₁ − n·n₁` and `C·A^n₁`.
-/

@[expose] public section

open Set Filter Topology

namespace Part1

/-! ### The working bound for a ductility with shelves -/

/-- The follow-up strain over the lower shelf, `Z·σ₀/(E·εL)`, bounds the creep strain of the
dwell over the shelf. -/
theorem follow_up_strain_div_le {E Z σ₀ σT e : ℝ} (hE : 0 < E) (hZ : 0 < Z) (he : 0 < e)
    (hσT : 0 ≤ σT) : Z / E * (σ₀ - σT) / e ≤ Z * σ₀ / (E * e) := by
  have h : Z * σ₀ / (E * e) - Z / E * (σ₀ - σT) / e = Z * σT / (E * e) := by
    field_simp
    ring
  have h' : 0 ≤ Z * σT / (E * e) := by positivity
  linarith

/-- **F13 (a bound for constant shelves that needs no creep coefficient).** Let `x*` be the
root in `(0, 1)` of the equation of `F10`, and `κ` the value of the master curve there. With
the ductility clamped to `[εL, εU]`, the damage per dwell is at most

    min( Z·σ₀/(E·εL),  κ·d_ref + Z·σ₀/(E·εU) )

for every creep coefficient `A`. -/
theorem nortonSmdeShelvedDamage_le_bound {n n₁ m₁ xstar : ℝ}
    (hn : 1 < n) (hn₁ : 0 < n₁) (hn₁1 : n₁ < 1) (hm₁ : 0 ≤ m₁) (hx : xstar ∈ Ioo (0 : ℝ) 1)
    (hroot : xstar ^ (1 + m₁ - n * n₁) * (1 - xstar ^ (n - 1))
      = n₁ * (n - 1) * ∫ s in xstar..1, s ^ (m₁ - n * n₁))
    {E Z σ₀ T C A εL εU : ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C) (hA : 0 < A)
    (hεL : 0 < εL) (hεU : 0 < εU) :
    dwellDamage (smdeShelved C n₁ m₁ εL εU) (norton A n) (nortonRelax E A n Z σ₀) T
      ≤ min (Z * σ₀ / (E * εL))
          (masterCurve n n₁ m₁ xstar * dwellRefDamage E Z σ₀ T C n₁ m₁ + Z * σ₀ / (E * εU)) := by
  obtain ⟨x', -, -, huniq, hbound⟩ := nortonSmdeDamage_le_worst hn hn₁ hn₁1 hm₁
  have hx' : xstar = x' := huniq xstar hx hroot
  have hle := (hbound E Z σ₀ T C A hE hZ hσ₀ hT hC hA).1
  rw [← hx'] at hle
  obtain ⟨h1, h2⟩ := nortonSmdeShelvedDamage_le (n₁ := n₁) (m₁ := m₁)
    hE hA hn hZ hσ₀ hT.le hC hεL hεU
  have hσT : 0 ≤ nortonRelax E A n Z σ₀ T := (nortonRelax_pos hE hA hn hZ hσ₀ hT.le).le
  have hU := follow_up_strain_div_le (σ₀ := σ₀) hE hZ hεU hσT
  have hL := follow_up_strain_div_le (σ₀ := σ₀) hE hZ hεL hσT
  refine le_min (h2.trans hL) ?_
  rw [mul_comm (masterCurve n n₁ m₁ xstar)]
  linarith

/-- **F14 (when the bound improves on the lower-shelf estimate).** Let `0 < εL < εU`. The
second term of the bound of `F13` is below the first exactly when the ductility at the
reference strain rate and the start stress exceeds the lower shelf by more than the factor
`κ/(1 − εL/εU)`. -/
theorem bound_lt_lower_shelf_iff {E Z σ₀ T C n₁ m₁ εL εU κ : ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C)
    (hεL : 0 < εL) (hεLU : εL < εU) :
    κ * dwellRefDamage E Z σ₀ T C n₁ m₁ + Z * σ₀ / (E * εU) < Z * σ₀ / (E * εL) ↔
      κ / (1 - εL / εU) < smde C n₁ m₁ (Z * σ₀ / (E * T)) σ₀ / εL := by
  have hεU : 0 < εU := hεL.trans hεLU
  have he : 0 < smde C n₁ m₁ (Z * σ₀ / (E * T)) σ₀ := by
    unfold smde
    positivity
  have hgap : 0 < 1 - εL / εU := by
    have := (div_lt_one hεU).mpr hεLU
    linarith
  unfold dwellRefDamage
  set e := smde C n₁ m₁ (Z * σ₀ / (E * T)) σ₀
  have hs : 0 < Z * σ₀ / E := by positivity
  rw [div_lt_div_iff₀ hgap hεL,
    show κ * (Z * σ₀ / E / e) + Z * σ₀ / (E * εU)
      = Z * σ₀ / E * (κ / e + 1 / εU) by field_simp,
    show Z * σ₀ / (E * εL) = Z * σ₀ / E * (1 / εL) by field_simp,
    mul_lt_mul_iff_right₀ hs]
  have key : 1 / εL - (κ / e + 1 / εU) = (e * (1 - εL / εU) - κ * εL) / (e * εL) := by
    field_simp
    ring
  constructor
  · intro h
    have h1 : 0 < (e * (1 - εL / εU) - κ * εL) / (e * εL) := by linarith
    have h2 := (div_pos_iff_of_pos_right (mul_pos he hεL)).mp h1
    linarith
  · intro h
    have h1 : 0 < (e * (1 - εL / εU) - κ * εL) / (e * εL) :=
      div_pos (by linarith) (mul_pos he hεL)
    linarith

/-! ### Which end of a band is the worst -/

/-- A faster Norton law leaves the lower stress at the end of the dwell. -/
theorem nortonRelax_strictAnti_A {E n Z σ₀ T : ℝ} (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z)
    (hσ₀ : 0 < σ₀) (hT : 0 < T) : StrictAntiOn (fun A => nortonRelax E A n Z σ₀ T) (Ioi 0) := by
  intro A hA B hB hAB
  have hA0 : 0 < A := hA
  have hσ : 0 < σ₀ ^ (1 - n) := Real.rpow_pos_of_pos hσ₀ _
  have hn' : 0 < n - 1 := by linarith
  have hexp : 1 / (1 - n) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  have hk : 0 < (n - 1) * (E * A / Z) * T := by positivity
  apply Real.rpow_lt_rpow_of_neg (by linarith) _ hexp
  have h : (n - 1) * (E * A / Z) * T < (n - 1) * (E * B / Z) * T := by
    have : E * A / Z < E * B / Z := by gcongr
    gcongr
  linarith

/-- **F15 (which end of a band of creep laws is the worst).** Let `0 < n₁ < 1` and `m₁ ≥ 0`,
and let `x*` be the root of the equation of `F10`. Over the creep coefficients of a band
`[A₁, A₂]`, the fastest law gives the most damage exactly when it leaves a stress of at least
`x*·σ₀`, and the slowest law gives the most damage exactly when it takes the stress to
`x*·σ₀` or below. -/
theorem band_worst_iff {n n₁ m₁ xstar : ℝ}
    (hn : 1 < n) (hn₁ : 0 < n₁) (hn₁1 : n₁ < 1) (hm₁ : 0 ≤ m₁) (hx : xstar ∈ Ioo (0 : ℝ) 1)
    (hroot : xstar ^ (1 + m₁ - n * n₁) * (1 - xstar ^ (n - 1))
      = n₁ * (n - 1) * ∫ s in xstar..1, s ^ (m₁ - n * n₁))
    {E Z σ₀ T C A₁ A₂ : ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C)
    (hA₁ : 0 < A₁) (hA : A₁ < A₂) :
    (IsMaxOn (fun A => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁) (Icc A₁ A₂) A₂ ↔
        xstar * σ₀ ≤ nortonRelax E A₂ n Z σ₀ T) ∧
      (IsMaxOn (fun A => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁) (Icc A₁ A₂) A₁ ↔
        nortonRelax E A₁ n Z σ₀ T ≤ xstar * σ₀) := by
  have hA₂ : 0 < A₂ := hA₁.trans hA
  obtain ⟨x', -, -, huniq, hbound⟩ := nortonSmdeDamage_le_worst hn hn₁ hn₁1 hm₁
  have hx' : xstar = x' := huniq xstar hx hroot
  obtain ⟨Astar, hAs, hmono, hanti⟩ :=
    nortonSmdeDamage_unimodal_A (E := E) (Z := Z) (σ₀ := σ₀) (T := T) (C := C)
      hE hn hZ hσ₀ hT hC hn₁ hn₁1 hm₁
  -- the turning point relaxes the stress to `x*·σ₀`
  have hstar : nortonRelax E Astar n Z σ₀ T = xstar * σ₀ := by
    have hmax : ∀ A : ℝ, 0 < A →
        nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ ≤ nortonSmdeDamage E Astar n Z σ₀ T C n₁ m₁ := by
      intro A hA'
      rcases le_total A Astar with h | h
      · exact hmono.monotoneOn ⟨hA', h⟩ ⟨hAs, le_rfl⟩ h
      · exact hanti.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    -- some creep coefficient reaches the bound of `F10`, so the turning point does
    obtain ⟨xw, hxw, hw⟩ := worst_case_relaxation_ratio hn hn₁ hn₁1 hm₁
    have hAw := (hw E Z σ₀ T C Astar hE hZ hσ₀ hT hC hAs).mp
      (isMaxOn_iff.mpr fun A hA' => hmax A hA')
    -- a creep coefficient that relaxes the stress to `x*·σ₀`
    have hn' : 0 < n - 1 := by linarith
    have hy : 1 < xstar ^ (1 - n) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx.1 hx.2 (by linarith)
    have hσp : 0 < σ₀ ^ (1 - n) := Real.rpow_pos_of_pos hσ₀ _
    set B := (xstar ^ (1 - n) - 1) * σ₀ ^ (1 - n) * Z / ((n - 1) * E * T) with hB
    have hB0 : 0 < B := by
      have : 0 < xstar ^ (1 - n) - 1 := by linarith
      positivity
    have hrel : nortonRelax E B n Z σ₀ T = xstar * σ₀ := by
      have h1 : σ₀ ^ (1 - n) + (n - 1) * (E * B / Z) * T = (xstar * σ₀) ^ (1 - n) := by
        rw [Real.mul_rpow hx.1.le hσ₀.le, hB]
        field_simp
        ring
      have h2 : (1 - n) * (1 / (1 - n)) = 1 := by
        have : (1 - n) ≠ 0 := by
          intro h
          linarith
        field_simp
      unfold nortonRelax
      rw [h1, ← Real.rpow_mul (mul_pos hx.1 hσ₀).le, h2, Real.rpow_one]
    have hBeq := (hbound E Z σ₀ T C B hE hZ hσ₀ hT hC hB0).2.mpr (by rw [← hx', hrel])
    have hsle := (hbound E Z σ₀ T C Astar hE hZ hσ₀ hT hC hAs).1
    have := (hbound E Z σ₀ T C Astar hE hZ hσ₀ hT hC hAs).2.mp
      (le_antisymm hsle (hBeq ▸ hmax B hB0))
    rw [this, hx']
  have hrelax := nortonRelax_strictAnti_A (T := T) hE hn hZ hσ₀ hT
  have h2 : A₂ ≤ Astar ↔ xstar * σ₀ ≤ nortonRelax E A₂ n Z σ₀ T := by
    rw [← hstar]
    exact (hrelax.le_iff_ge (show Astar ∈ Ioi 0 from hAs) (show A₂ ∈ Ioi 0 from hA₂)).symm
  have h1 : Astar ≤ A₁ ↔ nortonRelax E A₁ n Z σ₀ T ≤ xstar * σ₀ := by
    rw [← hstar]
    exact (hrelax.le_iff_ge (show A₁ ∈ Ioi 0 from hA₁) (show Astar ∈ Ioi 0 from hAs)).symm
  rw [← h2, ← h1, isMaxOn_iff, isMaxOn_iff]
  refine ⟨⟨fun hmax => ?_, fun hle A hA' => ?_⟩, ⟨fun hmax => ?_, fun hle A hA' => ?_⟩⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hmem : max Astar A₁ ∈ Icc A₁ A₂ := ⟨le_max_right _ _, max_le hlt.le hA.le⟩
    exact absurd (hanti (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr hlt.le) (max_lt hlt hA))
      (not_lt.mpr (hmax _ hmem))
  · exact hmono.monotoneOn ⟨hA₁.trans_le hA'.1, hA'.2.trans hle⟩ ⟨hA₂, hle⟩ hA'.2
  · by_contra hlt
    rw [not_le] at hlt
    have hmem : min Astar A₂ ∈ Icc A₁ A₂ := ⟨le_min hlt.le hA.le, min_le_right _ _⟩
    exact absurd (hmono ⟨hA₁, hlt.le⟩ ⟨lt_min hAs hA₂, min_le_left _ _⟩ (lt_min hlt hA))
      (not_lt.mpr (hmax _ hmem))
  · exact hanti.antitoneOn (mem_Ici.mpr hle) (mem_Ici.mpr (hle.trans hA'.1)) hA'.1

/-! ### A damage rate that depends on stress only -/

/-- **F16 (`n₁ ≥ 1`: the slowest law is the worst).** If the ductility rises with the strain
rate at least in proportion to it (`n₁ ≥ 1`) and the damage rate does not fall with stress
(`n(1−n₁) + m₁ ≥ 0`), the damage per dwell is non-increasing in the creep coefficient. The case
`n₁ = 1`, `m₁ ≥ 0` is the time-fraction rule with rupture time `C·σ^(−m₁)`. -/
theorem nortonSmdeDamage_anti_A {E n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T) (hC : 0 < C)
    (hn₁ : 1 ≤ n₁) (hp : 0 ≤ n * (1 - n₁) + m₁) :
    AntitoneOn (fun A => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁) (Ioi 0) := by
  have hD := fun (A : ℝ) (hA : 0 < A) =>
    nortonSmdeDamage_hasDerivAt_A (n₁ := n₁) (m₁ := m₁) hE hA hn hZ hσ₀ hT hC
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun A hA => (hD A hA).continuousAt.continuousWithinAt)
    (fun A hA => (hD A (by simpa using hA)).differentiableAt.differentiableWithinAt)
  intro A hA
  have hA0 : 0 < A := by simpa using hA
  rw [(hD A hA0).deriv]
  have hmono := (smde_damageRate_monotone_iff (A := A) (n := n) (n₁ := n₁) (m₁ := m₁) hA0 hC).mpr hp
  have hdw := nortonRelax_isDwell (T := T) hE hA0 hn hZ hσ₀
  have hprop := norton_properties (A := A) (n := n) hA0.le (by linarith)
  obtain ⟨-, hanti⟩ := dwell_bounds hE (fun _ _ => hZ) hprop.1 hprop.2.2 hσ₀.le hdw
  have hpos : ∀ t ∈ Icc 0 T, 0 < nortonRelax E A n Z σ₀ t := fun t ht =>
    nortonRelax_pos hE hA0 hn hZ hσ₀ ht.1
  -- the damage rate is lowest at the end of the dwell
  have hend : T * damageRate (smde C n₁ m₁) (norton A n) (nortonRelax E A n Z σ₀ T)
      ≤ nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ := by
    have hint := damageRate_norton_intervalIntegrable (T := T) (εf := smde C n₁ m₁) hE hA0 hn hZ hσ₀
      hT (smde_norton_continuousOn hA0 (by linarith)) (fun s hs => smde_pos hA0 hC hs)
    have := intervalIntegral.integral_mono_on hT
      (intervalIntegrable_const (c := damageRate (smde C n₁ m₁) (norton A n)
        (nortonRelax E A n Z σ₀ T))) hint
      (fun t ht => hmono (hpos T ⟨hT, le_rfl⟩) (hpos t ht) (hanti ht ⟨hT, le_rfl⟩ ht.2))
    simpa [nortonSmdeDamage, dwellDamage] using this
  have hnn : 0 ≤ nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ := by
    apply intervalIntegral.integral_nonneg hT
    intro t ht
    exact div_nonneg (norton_nonneg hA0.le (hpos t ht)) (smde_pos hA0 hC (hpos t ht)).le
  apply div_nonpos_of_nonpos_of_nonneg _ hA0.le
  have := mul_le_mul_of_nonneg_right hn₁ hnn
  linarith

/-- **F16a (a damage rate that depends on stress only, for any two creep laws).** Take two
creep laws that do not fall with stress and are zero at zero stress. If law 2 is the slower one
along its own stress history, dwell 2 has the higher stress at every instant and gives at least
as much of the integral of any stress-monotone `h`: the slower creep law is the conservative
one. -/
theorem integral_mono_of_slower_law {E Z σ₀ T : ℝ} {f₁ f₂ h σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hf₁ : Monotone f₁) (hf₁0 : f₁ 0 = 0) (hf₂ : Monotone f₂)
    (hf₂0 : f₂ 0 = 0) (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T)
    (hle : ∀ t ∈ Ico 0 T, f₂ (σ₂ t) ≤ f₁ (σ₂ t)) (hh : MonotoneOn h (Icc 0 σ₀))
    (h₁ : IsDwell E (fun _ => Z) f₁ σ₀ T σ₁) (h₂ : IsDwell E (fun _ => Z) f₂ σ₀ T σ₂) :
    (∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t) ∧
      ∫ t in (0 : ℝ)..T, h (σ₁ t) ≤ ∫ t in (0 : ℝ)..T, h (σ₂ t) := by
  have hσ : ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t :=
    dwell_mono hE (fun _ _ => hZ) (fun _ _ => le_rfl) hf₁ hf₁0 hσ₀ le_rfl hle h₁ h₂
  obtain ⟨hb₁, ha₁⟩ := dwell_bounds hE (fun _ _ => hZ) hf₁ hf₁0 hσ₀ h₁
  obtain ⟨hb₂, ha₂⟩ := dwell_bounds hE (fun _ _ => hZ) hf₂ hf₂0 hσ₀ h₂
  exact ⟨hσ, integral_comp_mono hT hh ha₁ ha₂ hb₁ hb₂ hσ⟩

/-! ### What one creep law can tell about the ductility constants -/

/-- **F17 (what the damage of a dwell depends on, for one creep coefficient).** Two sets of
ductility constants with the same `q = 1 + m₁ − n·n₁` and the same `C·A^n₁` give the same damage
in every dwell of the material: for every follow-up factor, start stress and dwell length. -/
theorem nortonSmdeDamage_eq_of_same_exponent {E A n Z σ₀ T C C' n₁ n₁' m₁ m₁' : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) (hC' : 0 < C') (hq : 1 + m₁ - n * n₁ = 1 + m₁' - n * n₁')
    (hCA : C * A ^ n₁ = C' * A ^ n₁') :
    nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ = nortonSmdeDamage E A n Z σ₀ T C' n₁' m₁' := by
  rw [nortonSmdeDamage_clock hE hA hn hZ hσ₀ hT hC, nortonSmdeDamage_clock hE hA hn hZ hσ₀ hT hC',
    hCA, show n * (1 - n₁) + m₁ = n * (1 - n₁') + m₁' by linarith]

/-- **F9a (a constant ductility).** For a ductility that depends on neither strain rate nor
stress the master curve is `1 − x`, the lower-shelf estimate. -/
theorem masterCurve_constant_ductility (n x : ℝ) : masterCurve n 0 0 x = 1 - x := by
  simp [masterCurve]

end Part1
