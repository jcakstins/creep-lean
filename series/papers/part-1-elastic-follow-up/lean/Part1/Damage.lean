module

public import Part1.PrimaryLoad

/-!
# Topic 1, Part E — ductility-exhaustion damage per dwell

* `E1` damage per dwell depends only on the range of stress traversed.
* `E2`, `E3` closed forms for Norton creep with (unshelved) SMDE ductility.
* `E4` the exact condition for the SMDE damage rate to rise with stress: `n(1−n₁) + m₁ ≥ 0`.
* `E5a`–`E5d` the family of ductility laws with a stress-monotone damage rate contains every
  stress-only ductility that does not rise with stress (shelves included) and is closed under
  taking the larger or the smaller of two laws. `E5` (constant shelves) and `E8` (the form
  quoted from R5) follow.
* `E6` the exact criterion for damage per dwell to be non-decreasing in `Z`.
* `E7` a bounding cycle for varied operation. All dwells are at one temperature: one creep
  law and one damage-rate function.
* `E9`, `E10` the headline in one statement: Norton creep, SMDE ductility with shelves,
  relaxation with primary load: damage per dwell is non-decreasing in the follow-up factor.
* `E11` an upper bound to go with it: without strain hardening and without primary load,
  damage per dwell grows at most in proportion to the follow-up factor.
* `E12` a lower shelf of the ductility bounds the damage per dwell, for every creep law.

Everything here is proved (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Part1

/-- **E1 (damage depends only on the stress range traversed).** Under constant follow-up and
no primary load, damage per dwell = `(Z/E) × ∫ 1/ε_f` over the stresses passed through, from
`σ(T)` up to `σ₀`. The dwell time enters only through the end-of-dwell stress `σ(T)`. -/
theorem dwellDamage_eq_stress_integral {E Z σ₀ T : ℝ} {f σ : ℝ → ℝ} {εf : ℝ → ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hf : Monotone f) (hf0 : f 0 = 0) (hfc : Continuous f)
    (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T) (h : IsDwell E (fun _ => Z) f σ₀ T σ)
    (hεf : ContinuousOn (fun s => 1 / εf (f s) s) (Icc (σ T) σ₀)) :
    dwellDamage εf f σ T = Z / E * ∫ s in (σ T)..σ₀, 1 / εf (f s) s := by
  obtain ⟨hb, hanti⟩ := dwell_bounds hE (fun _ _ => hZ) hf hf0 hσ₀ h
  have hmem : ∀ t ∈ Icc 0 T, σ t ∈ Icc (σ T) σ₀ := fun t ht =>
    ⟨hanti ht ⟨hT, le_rfl⟩ ht.2, (hb t ht).2⟩
  -- change of variable from time to stress
  have hsub := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := T) (f := σ)
    (f' := fun t => -(E / Z) * f (σ t)) (g := fun s => 1 / εf (f s) s)
    (by rw [uIcc_of_le hT]; exact h.cont)
    (by
      intro x hx
      rw [min_eq_left hT, max_eq_right hT] at hx
      exact (h.deriv x ⟨hx.1.le, hx.2⟩).mono Ioi_subset_Ici_self)
    (by
      rw [min_eq_left hT, max_eq_right hT]
      refine hεf.mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hmem t (Ioo_subset_Icc_self ht))
    (by
      rw [uIcc_of_le hT]
      refine hεf.integrableOn_Icc.mono_set ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hmem t ht)
    (by
      rw [uIcc_of_le hT]
      apply ContinuousOn.integrableOn_Icc
      exact (hεf.comp h.cont hmem).mul (continuousOn_const.mul (hfc.comp_continuousOn h.cont)))
  rw [h.init] at hsub
  unfold dwellDamage damageRate
  have hrew : ∀ x, ((fun s => 1 / εf (f s) s) ∘ σ) x * (-(E / Z) * f (σ x))
      = -(E / Z) * (f (σ x) / εf (f (σ x)) (σ x)) := by
    intro x; simp only [Function.comp]; ring
  simp only [hrew] at hsub
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_symm (σ T) σ₀] at hsub
  have h1 : (E / Z) * ∫ x in (0 : ℝ)..T, f (σ x) / εf (f (σ x)) (σ x)
      = ∫ s in (σ T)..σ₀, 1 / εf (f s) s := by linarith
  have h2 : Z / E * (E / Z) = 1 := by field_simp
  rw [← h1, ← mul_assoc, h2, one_mul]

/-! ### Norton creep with SMDE ductility -/

/-- Reciprocal SMDE ductility along a Norton creep law, for positive stress. -/
theorem inv_smde_norton {A n C n₁ m₁ s : ℝ} (hA : 0 < A) (hC : 0 < C) (hs : 0 < s) :
    1 / smde C n₁ m₁ (norton A n s) s = 1 / (C * A ^ n₁) * s ^ (m₁ - n * n₁) := by
  rw [norton_of_nonneg hs.le]
  unfold smde
  have h1 : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  have h2 : 0 < s ^ (n * n₁) := Real.rpow_pos_of_pos hs _
  have h3 : 0 < s ^ m₁ := Real.rpow_pos_of_pos hs _
  rw [Real.mul_rpow hA.le (Real.rpow_pos_of_pos hs n).le, ← Real.rpow_mul hs.le,
    show m₁ - n * n₁ = -(n * n₁) + m₁ by ring, Real.rpow_add hs, Real.rpow_neg hs.le (n * n₁),
    Real.rpow_neg hs.le m₁]
  field_simp

/-- The SMDE damage rate for Norton creep is a power law in stress, with exponent
`p = n(1−n₁) + m₁`. -/
theorem damageRate_smde_norton {A n C n₁ m₁ s : ℝ} (hA : 0 < A) (hC : 0 < C) (hs : 0 < s) :
    damageRate (smde C n₁ m₁) (norton A n) s =
      A / (C * A ^ n₁) * s ^ (n * (1 - n₁) + m₁) := by
  unfold damageRate
  rw [div_eq_mul_one_div, inv_smde_norton hA hC hs, norton_of_nonneg hs.le,
    show n * (1 - n₁) + m₁ = n + (m₁ - n * n₁) by ring, Real.rpow_add hs]
  ring

/-- SMDE ductility is positive along a Norton creep law, for positive stress. -/
theorem smde_pos {A n C n₁ m₁ s : ℝ} (hA : 0 < A) (hC : 0 < C) (hs : 0 < s) :
    0 < smde C n₁ m₁ (norton A n s) s := by
  rw [norton_of_nonneg hs.le]
  unfold smde
  have h0 : 0 < A * s ^ n := mul_pos hA (Real.rpow_pos_of_pos hs n)
  have h1 : 0 < (A * s ^ n) ^ n₁ := Real.rpow_pos_of_pos h0 _
  have h2 : 0 < s ^ (-m₁) := Real.rpow_pos_of_pos hs _
  positivity

/-- **E2 (closed form, Norton + SMDE, `q ≠ 0`).** With `q = 1 + m₁ − n·n₁` and
`σh = σ(T)` the end-of-dwell stress,

    d_c = Z / (E·C·A^n₁) · (σ₀^q − σh^q) / q. -/
theorem nortonSmdeDamage_closed_form {E A n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) (hq : 1 + m₁ - n * n₁ ≠ 0) :
    nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ =
      Z / (E * C * A ^ n₁) *
        ((σ₀ ^ (1 + m₁ - n * n₁) - nortonRelax E A n Z σ₀ T ^ (1 + m₁ - n * n₁)) /
          (1 + m₁ - n * n₁)) := by
  have hprop := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hdw := nortonRelax_isDwell (T := T) hE hA hn hZ hσ₀
  have hσT : 0 < nortonRelax E A n Z σ₀ T := nortonRelax_pos hE hA hn hZ hσ₀ hT
  have hle : nortonRelax E A n Z σ₀ T ≤ σ₀ :=
    ((dwell_bounds hE (fun _ _ => hZ) hprop.1 hprop.2.2 hσ₀.le hdw).1 T ⟨hT, le_rfl⟩).2
  have heq : EqOn (fun s => 1 / smde C n₁ m₁ (norton A n s) s)
      (fun s => 1 / (C * A ^ n₁) * s ^ (m₁ - n * n₁)) (Icc (nortonRelax E A n Z σ₀ T) σ₀) :=
    fun s hs => inv_smde_norton hA hC (hσT.trans_le hs.1)
  have hcont : ContinuousOn (fun s => 1 / smde C n₁ m₁ (norton A n s) s)
      (Icc (nortonRelax E A n Z σ₀ T) σ₀) := by
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.mul ?_
    intro s hs
    exact (Real.continuousAt_rpow_const s _ (Or.inl (hσT.trans_le hs.1).ne')).continuousWithinAt
  unfold nortonSmdeDamage
  rw [dwellDamage_eq_stress_integral hE hZ hprop.1 hprop.2.2 hprop.2.1 hσ₀.le hT hdw hcont]
  rw [intervalIntegral.integral_congr (g := fun s => 1 / (C * A ^ n₁) * s ^ (m₁ - n * n₁))
    (by rw [uIcc_of_le hle]; exact heq)]
  rw [intervalIntegral.integral_const_mul, integral_rpow]
  · rw [show m₁ - n * n₁ + 1 = 1 + m₁ - n * n₁ by ring]
    ring
  · right
    refine ⟨fun h => hq (by linarith), ?_⟩
    rw [uIcc_of_le hle]
    exact fun h0 => absurd h0.1 (not_le.mpr hσT)

/-- **E3 (closed form, the borderline case `q = 0`).** `d_c = Z/(E·C·A^n₁) · ln(σ₀/σh)`. -/
theorem nortonSmdeDamage_closed_form_log {E A n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) (hq : 1 + m₁ - n * n₁ = 0) :
    nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ =
      Z / (E * C * A ^ n₁) * Real.log (σ₀ / nortonRelax E A n Z σ₀ T) := by
  have hprop := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hdw := nortonRelax_isDwell (T := T) hE hA hn hZ hσ₀
  have hσT : 0 < nortonRelax E A n Z σ₀ T := nortonRelax_pos hE hA hn hZ hσ₀ hT
  have hle : nortonRelax E A n Z σ₀ T ≤ σ₀ :=
    ((dwell_bounds hE (fun _ _ => hZ) hprop.1 hprop.2.2 hσ₀.le hdw).1 T ⟨hT, le_rfl⟩).2
  have heq : EqOn (fun s => 1 / smde C n₁ m₁ (norton A n s) s)
      (fun s => 1 / (C * A ^ n₁) * s⁻¹) (Icc (nortonRelax E A n Z σ₀ T) σ₀) := by
    intro s hs
    simp only
    rw [inv_smde_norton hA hC (hσT.trans_le hs.1), show m₁ - n * n₁ = -1 by linarith,
      Real.rpow_neg_one]
  have hcont : ContinuousOn (fun s => 1 / smde C n₁ m₁ (norton A n s) s)
      (Icc (nortonRelax E A n Z σ₀ T) σ₀) := by
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.mul ?_
    intro s hs
    exact (continuousAt_inv₀ (hσT.trans_le hs.1).ne').continuousWithinAt
  unfold nortonSmdeDamage
  rw [dwellDamage_eq_stress_integral hE hZ hprop.1 hprop.2.2 hprop.2.1 hσ₀.le hT hdw hcont]
  rw [intervalIntegral.integral_congr (g := fun s => 1 / (C * A ^ n₁) * s⁻¹)
    (by rw [uIcc_of_le hle]; exact heq)]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hσT hσ₀]
  ring

/-- **E4 (when does SMDE damage rate rise with stress?).** For Norton creep the SMDE damage
rate is `(A^(1−n₁)/C)·σ^(n(1−n₁)+m₁)`. It is non-decreasing in stress exactly when
`n(1−n₁) + m₁ ≥ 0`. -/
theorem smde_damageRate_monotone_iff {A n C n₁ m₁ : ℝ} (hA : 0 < A) (hC : 0 < C) :
    MonotoneOn (damageRate (smde C n₁ m₁) (norton A n)) (Ioi 0) ↔
      0 ≤ n * (1 - n₁) + m₁ := by
  have hK : 0 < A / (C * A ^ n₁) := by
    have := Real.rpow_pos_of_pos hA n₁
    positivity
  constructor
  · intro hmono
    by_contra hneg
    rw [not_le] at hneg
    have h12 := hmono (show (1 : ℝ) ∈ Ioi 0 by simp) (show (2 : ℝ) ∈ Ioi 0 by simp) (by norm_num)
    rw [damageRate_smde_norton hA hC one_pos, damageRate_smde_norton hA hC two_pos,
      Real.one_rpow] at h12
    have h2 : (2 : ℝ) ^ (n * (1 - n₁) + m₁) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
    nlinarith
  · intro hp x hx y hy hxy
    rw [damageRate_smde_norton hA hC hx, damageRate_smde_norton hA hC hy]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt hx) hxy hp) hK.le

/-! ### Which ductility laws have a stress-monotone damage rate? -/

theorem div_max_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    a / max b c = min (a / b) (a / c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, min_eq_right (div_le_div_of_nonneg_left ha hb h)]
  · rw [max_eq_left h, min_eq_left (div_le_div_of_nonneg_left ha hc h)]

theorem div_min_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    a / min b c = max (a / b) (a / c) := by
  rcases le_total b c with h | h
  · rw [min_eq_left h, max_eq_left (div_le_div_of_nonneg_left ha hb h)]
  · rw [min_eq_right h, max_eq_right (div_le_div_of_nonneg_left ha hc h)]

/-- A damage rate that is monotone for positive stress, non-negative there and zero at zero
stress is monotone from zero stress up. -/
theorem monotoneOn_Ici_of_Ioi {g : ℝ → ℝ} (h0 : g 0 = 0) (hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ g y)
    (hpos : MonotoneOn g (Ioi 0)) : MonotoneOn g (Ici 0) := by
  intro x hx y hy hxy
  rcases (mem_Ici.mp hx).eq_or_lt with hx0 | hxpos
  · subst hx0
    rcases (mem_Ici.mp hy).eq_or_lt with hy0 | hypos
    · subst hy0; exact le_rfl
    · rw [h0]; exact hnn y hypos
  · exact hpos hxpos (lt_of_lt_of_le hxpos hxy) hxy

/-- **E5a (a constant ductility, that is a shelf, has a stress-monotone damage rate).** -/
theorem damageRate_const_monotoneOn {f : ℝ → ℝ} {c : ℝ} {S : Set ℝ}
    (hf : MonotoneOn f S) (hc : 0 ≤ c) :
    MonotoneOn (damageRate (fun _ _ => c) f) S := by
  intro x hx y hy hxy
  unfold damageRate
  exact div_le_div_of_nonneg_right (hf hx hy hxy) hc

/-- **E5b (the larger of two ductilities).** If two ductility laws each give a stress-monotone
damage rate, so does their maximum. -/
theorem damageRate_max_monotoneOn {f : ℝ → ℝ} {ε₁ ε₂ : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hf0 : ∀ s ∈ S, 0 ≤ f s)
    (h₁pos : ∀ s ∈ S, 0 < ε₁ (f s) s) (h₂pos : ∀ s ∈ S, 0 < ε₂ (f s) s)
    (h₁ : MonotoneOn (damageRate ε₁ f) S) (h₂ : MonotoneOn (damageRate ε₂ f) S) :
    MonotoneOn (damageRate (fun r s => max (ε₁ r s) (ε₂ r s)) f) S := by
  have key : ∀ s ∈ S, damageRate (fun r s => max (ε₁ r s) (ε₂ r s)) f s
      = min (damageRate ε₁ f s) (damageRate ε₂ f s) := fun s hs =>
    div_max_eq (hf0 s hs) (h₁pos s hs) (h₂pos s hs)
  intro x hx y hy hxy
  rw [key x hx, key y hy]
  exact min_le_min (h₁ hx hy hxy) (h₂ hx hy hxy)

/-- **E5c (the smaller of two ductilities).** If two ductility laws each give a
stress-monotone damage rate, so does their minimum. -/
theorem damageRate_min_monotoneOn {f : ℝ → ℝ} {ε₁ ε₂ : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hf0 : ∀ s ∈ S, 0 ≤ f s)
    (h₁pos : ∀ s ∈ S, 0 < ε₁ (f s) s) (h₂pos : ∀ s ∈ S, 0 < ε₂ (f s) s)
    (h₁ : MonotoneOn (damageRate ε₁ f) S) (h₂ : MonotoneOn (damageRate ε₂ f) S) :
    MonotoneOn (damageRate (fun r s => min (ε₁ r s) (ε₂ r s)) f) S := by
  have key : ∀ s ∈ S, damageRate (fun r s => min (ε₁ r s) (ε₂ r s)) f s
      = max (damageRate ε₁ f s) (damageRate ε₂ f s) := fun s hs =>
    div_min_eq (hf0 s hs) (h₁pos s hs) (h₂pos s hs)
  intro x hx y hy hxy
  rw [key x hx, key y hy]
  exact max_le_max (h₁ hx hy hxy) (h₂ hx hy hxy)

/-- **E5d (a ductility that depends on stress only).** If the ductility is a positive function
of stress alone and does not rise with stress, the damage rate is non-decreasing in stress,
for any creep law that is non-negative and non-decreasing in stress. -/
theorem damageRate_stressOnly_monotoneOn {f e : ℝ → ℝ} {S : Set ℝ}
    (hf : MonotoneOn f S) (hf0 : ∀ s ∈ S, 0 ≤ f s)
    (he : AntitoneOn e S) (hepos : ∀ s ∈ S, 0 < e s) :
    MonotoneOn (damageRate (fun _ s => e s) f) S := by
  intro x hx y hy hxy
  unfold damageRate
  calc f x / e x ≤ f y / e x := div_le_div_of_nonneg_right (hf hx hy hxy) (hepos x hx).le
    _ ≤ f y / e y := div_le_div_of_nonneg_left (hf0 y hy) (hepos y hy) (he hx hy hxy)

/-- The Norton creep rate is non-negative for positive stress. -/
theorem norton_nonneg {A n s : ℝ} (hA : 0 ≤ A) (hs : 0 < s) : 0 ≤ norton A n s := by
  rw [norton_of_nonneg hs.le]
  exact mul_nonneg hA (Real.rpow_pos_of_pos hs n).le

/-- **E5 (constant shelves preserve monotonicity).** Clamping SMDE ductility to `[εL, εU]`
keeps the damage rate non-decreasing in stress, under the same exponent condition. -/
theorem smdeShelved_damageRate_monotone {A n C n₁ m₁ εL εU : ℝ}
    (hA : 0 < A) (hn : 0 < n) (hC : 0 < C) (hL : 0 < εL)
    (hp : 0 ≤ n * (1 - n₁) + m₁) :
    MonotoneOn (damageRate (smdeShelved C n₁ m₁ εL εU) (norton A n)) (Ici 0) := by
  have hprop := norton_properties (A := A) (n := n) hA.le hn
  have hf0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ norton A n s := fun s hs => norton_nonneg hA.le hs
  -- rewrite the clamp as min (max εL εU) (max εL smde)
  have hrw : smdeShelved C n₁ m₁ εL εU = fun r s =>
      min (max ((fun _ _ => εL) r s) ((fun _ _ => εU) r s))
        (max ((fun _ _ => εL) r s) (smde C n₁ m₁ r s)) := by
    funext r s
    simp only [smdeShelved]
    exact max_min_distrib_left _ _ _
  have hun : MonotoneOn (damageRate (smde C n₁ m₁) (norton A n)) (Ioi 0) :=
    (smde_damageRate_monotone_iff hA hC).mpr hp
  have hL' : MonotoneOn (damageRate (fun _ _ => εL) (norton A n)) (Ioi 0) :=
    damageRate_const_monotoneOn (hprop.1.monotoneOn _) hL.le
  have hLU : MonotoneOn (damageRate (fun r s => max ((fun _ _ => εL) r s) ((fun _ _ => εU) r s))
      (norton A n)) (Ioi 0) :=
    damageRate_const_monotoneOn (c := max εL εU) (hprop.1.monotoneOn _) (le_max_of_le_left hL.le)
  have hLs : MonotoneOn (damageRate (fun r s => max ((fun _ _ => εL) r s) (smde C n₁ m₁ r s))
      (norton A n)) (Ioi 0) :=
    damageRate_max_monotoneOn hf0 (fun _ _ => hL) (fun s hs => smde_pos hA hC hs) hL' hun
  have hpos : MonotoneOn (damageRate (smdeShelved C n₁ m₁ εL εU) (norton A n)) (Ioi 0) := by
    rw [hrw]
    exact damageRate_min_monotoneOn hf0 (fun _ _ => lt_max_of_lt_left hL)
      (fun _ _ => lt_max_of_lt_left hL) hLU hLs
  refine monotoneOn_Ici_of_Ioi ?_ ?_ hpos
  · unfold damageRate
    rw [hprop.2.2, zero_div]
  · intro y hy
    unfold damageRate
    refine div_nonneg (hf0 y hy) ?_
    unfold smdeShelved
    exact le_max_of_le_left hL.le

/-- **E8 (the R5-form ductility has a stress-monotone damage rate).** For the ductility
`max{C·ε̇^n₁·σ^(−m₁), min[εL, C₂·σ^(−m₂)]}` with `m₂ ≥ 0`, the damage rate for Norton creep is
non-decreasing in stress under the same exponent condition as `E4`. -/
theorem smdeR5_damageRate_monotone {A n C n₁ m₁ εL C₂ m₂ : ℝ}
    (hA : 0 < A) (hn : 0 < n) (hC : 0 < C) (hL : 0 < εL) (hC₂ : 0 < C₂) (hm₂ : 0 ≤ m₂)
    (hp : 0 ≤ n * (1 - n₁) + m₁) :
    MonotoneOn (damageRate (smdeR5 C n₁ m₁ εL C₂ m₂) (norton A n)) (Ici 0) := by
  have hprop := norton_properties (A := A) (n := n) hA.le hn
  have hf0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ norton A n s := fun s hs => norton_nonneg hA.le hs
  -- the lower branch is a positive function of stress that does not rise with stress
  have hlow_pos : ∀ s ∈ Ioi (0 : ℝ), 0 < min εL (C₂ * s ^ (-m₂)) := fun s hs =>
    lt_min hL (mul_pos hC₂ (Real.rpow_pos_of_pos hs _))
  have hlow_anti : AntitoneOn (fun s => min εL (C₂ * s ^ (-m₂))) (Ioi 0) := by
    intro x hx y _ hxy
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ hC₂.le)
    exact Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  have hlow : MonotoneOn (damageRate (fun _ s => min εL (C₂ * s ^ (-m₂))) (norton A n))
      (Ioi 0) :=
    damageRate_stressOnly_monotoneOn (hprop.1.monotoneOn _) hf0 hlow_anti hlow_pos
  have htr : MonotoneOn (damageRate (smde C n₁ m₁) (norton A n)) (Ioi 0) :=
    (smde_damageRate_monotone_iff hA hC).mpr hp
  have hpos : MonotoneOn (damageRate (smdeR5 C n₁ m₁ εL C₂ m₂) (norton A n)) (Ioi 0) :=
    damageRate_max_monotoneOn (ε₂ := fun _ s => min εL (C₂ * s ^ (-m₂))) hf0
      (fun s hs => smde_pos hA hC hs) hlow_pos htr hlow
  refine monotoneOn_Ici_of_Ioi ?_ ?_ hpos
  · unfold damageRate
    rw [hprop.2.2, zero_div]
  · intro y hy
    unfold damageRate
    refine div_nonneg (hf0 y hy) ?_
    unfold smdeR5
    exact le_max_of_le_left (smde_pos hA hC hy).le

/-- **E6 (exact criterion: damage per dwell vs follow-up).** For Norton creep and
(unshelved) SMDE, damage per dwell is non-decreasing in `Z` **if and only if**
`n(1−n₁) + m₁ ≥ 0`. -/
theorem nortonSmdeDamage_mono_Z_iff {E A n σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C) :
    MonotoneOn (fun Z => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁) (Ioi 0) ↔
      0 ≤ n * (1 - n₁) + m₁ := by
  set p := n * (1 - n₁) + m₁ with hp
  have hK : 0 < A / (C * A ^ n₁) := by
    have := Real.rpow_pos_of_pos hA n₁
    positivity
  have hexp : 1 / (1 - n) < 0 := by
    apply div_neg_of_pos_of_neg one_pos; linarith
  -- positivity of the base and of the relaxed stress
  have hbase : ∀ Z, 0 < Z → ∀ t, 0 ≤ t → 0 < σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * t := by
    intro Z hZ t ht
    have h1 : 0 < σ₀ ^ (1 - n) := Real.rpow_pos_of_pos hσ₀ _
    have h2 : 0 ≤ (n - 1) * (E * A / Z) * t :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hn.le) (by positivity)) ht
    linarith
  have hRpos : ∀ Z, 0 < Z → ∀ t, 0 ≤ t → 0 < nortonRelax E A n Z σ₀ t := fun Z hZ t ht =>
    nortonRelax_pos hE hA hn hZ hσ₀ ht
  -- the damage as an explicit integral
  have hrep : ∀ Z, 0 < Z → nortonSmdeDamage E A n Z σ₀ T C n₁ m₁
      = ∫ t in (0 : ℝ)..T, A / (C * A ^ n₁) * nortonRelax E A n Z σ₀ t ^ p := by
    intro Z hZ
    unfold nortonSmdeDamage dwellDamage
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    exact damageRate_smde_norton hA hC (hRpos Z hZ t ht.1)
  have hcont : ∀ Z, 0 < Z → ContinuousOn
      (fun t => A / (C * A ^ n₁) * nortonRelax E A n Z σ₀ t ^ p) (Icc 0 T) := by
    intro Z hZ
    refine continuousOn_const.mul ?_
    refine ContinuousOn.rpow_const ?_ (fun t ht => Or.inl (hRpos Z hZ t ht.1).ne')
    unfold nortonRelax
    refine ContinuousOn.rpow_const (by fun_prop) (fun t ht => Or.inl (hbase Z hZ t ht.1).ne')
  -- stress ordering in Z, from the closed form
  have hRle : ∀ Z₁ Z₂, 0 < Z₁ → Z₁ ≤ Z₂ → ∀ t, 0 ≤ t →
      nortonRelax E A n Z₁ σ₀ t ≤ nortonRelax E A n Z₂ σ₀ t := by
    intro Z₁ Z₂ hZ₁ hZ t ht
    unfold nortonRelax
    refine Real.rpow_le_rpow_of_nonpos (hbase Z₂ (hZ₁.trans_le hZ) t ht) ?_ hexp.le
    have h1 : E * A / Z₂ ≤ E * A / Z₁ := div_le_div_of_nonneg_left (by positivity) hZ₁ hZ
    have h2 : (n - 1) * (E * A / Z₂) ≤ (n - 1) * (E * A / Z₁) :=
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hn.le)
    have := mul_le_mul_of_nonneg_right h2 ht
    linarith
  constructor
  · -- if p < 0 the damage at Z = 2 is strictly less than at Z = 1
    intro hmono
    by_contra hneg
    rw [not_le] at hneg
    have h12 := hmono (show (1 : ℝ) ∈ Ioi 0 by simp) (show (2 : ℝ) ∈ Ioi 0 by simp) (by norm_num)
    simp only at h12
    rw [hrep 1 one_pos, hrep 2 two_pos] at h12
    have hlt : ∫ t in (0 : ℝ)..T, A / (C * A ^ n₁) * nortonRelax E A n 2 σ₀ t ^ p
        < ∫ t in (0 : ℝ)..T, A / (C * A ^ n₁) * nortonRelax E A n 1 σ₀ t ^ p := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
        (hcont 2 two_pos) (hcont 1 one_pos) ?_ ?_
      · intro t ht
        refine mul_le_mul_of_nonneg_left ?_ hK.le
        exact Real.rpow_le_rpow_of_nonpos (hRpos 1 one_pos t ht.1.le)
          (hRle 1 2 one_pos (by norm_num) t ht.1.le) hneg.le
      · refine ⟨T, ⟨hT.le, le_rfl⟩, ?_⟩
        refine mul_lt_mul_of_pos_left ?_ hK
        refine Real.rpow_lt_rpow_of_neg (hRpos 1 one_pos T hT.le) ?_ hneg
        unfold nortonRelax
        refine Real.rpow_lt_rpow_of_neg (hbase 2 two_pos T hT.le) ?_ hexp
        have h1 : E * A / 2 < E * A / 1 := by
          have : 0 < E * A := mul_pos hE hA
          linarith
        have h2 : (n - 1) * (E * A / 2) < (n - 1) * (E * A / 1) :=
          mul_lt_mul_of_pos_left h1 (sub_pos.mpr hn)
        have := mul_lt_mul_of_pos_right h2 hT
        linarith
    linarith
  · intro hp0 Z₁ hZ₁ Z₂ hZ₂ hZ
    simp only
    rw [hrep Z₁ hZ₁, hrep Z₂ hZ₂]
    refine intervalIntegral.integral_mono_on hT.le ?_ ?_ ?_
    · exact (hcont Z₁ hZ₁).intervalIntegrable_of_Icc hT.le
    · exact (hcont Z₂ hZ₂).intervalIntegrable_of_Icc hT.le
    · intro t ht
      refine mul_le_mul_of_nonneg_left ?_ hK.le
      exact Real.rpow_le_rpow (hRpos Z₁ hZ₁ t ht.1).le (hRle Z₁ Z₂ hZ₁ hZ t ht.1) hp0

/-- **E7 (bounding cycle for varied operation).** Consider `N` dwells with different
start-of-dwell stresses `σ₀ᵢ`, follow-up factors `Zᵢ` and dwell times `Tᵢ`, for example
cycles separated by outages of different lengths. If each parameter is at most its envelope
value (`σbar`, `Zbar`, `Tbar`), the total damage is at most `N ×` the damage of the envelope
dwell. Here `h` is any non-negative, stress-monotone damage rate. All dwells share one creep
law and one damage-rate function, so they are at one temperature. -/
theorem bounding_cycle {N : ℕ} {E Zbar σbar Tbar : ℝ} {f h : ℝ → ℝ}
    {Z σ₀ T : Fin N → ℝ} {σ : Fin N → ℝ → ℝ} {σenv : ℝ → ℝ}
    (hE : 0 < E) (hf : Monotone f) (hf0 : f 0 = 0)
    (hh : MonotoneOn h (Icc 0 σbar)) (hh0 : ∀ x ∈ Icc 0 σbar, 0 ≤ h x)
    (hZ : ∀ i, 0 < Z i ∧ Z i ≤ Zbar) (hσ₀ : ∀ i, 0 ≤ σ₀ i ∧ σ₀ i ≤ σbar)
    (hT : ∀ i, 0 ≤ T i ∧ T i ≤ Tbar)
    (hσ : ∀ i, IsDwell E (fun _ => Z i) f (σ₀ i) (T i) (σ i))
    (henv : IsDwell E (fun _ => Zbar) f σbar Tbar σenv) :
    ∑ i, ∫ t in (0 : ℝ)..(T i), h (σ i t) ≤ N * ∫ t in (0 : ℝ)..Tbar, h (σenv t) := by
  have each : ∀ i, ∫ t in (0 : ℝ)..(T i), h (σ i t) ≤ ∫ t in (0 : ℝ)..Tbar, h (σenv t) := by
    intro i
    have hZbar : 0 < Zbar := (hZ i).1.trans_le (hZ i).2
    have hσbar : 0 ≤ σbar := (hσ₀ i).1.trans (hσ₀ i).2
    obtain ⟨hbenv, haenv⟩ := dwell_bounds hE (fun _ _ => hZbar) hf hf0 hσbar henv
    obtain ⟨hbi, hai⟩ := dwell_bounds hE (fun _ _ => (hZ i).1) hf hf0 (hσ₀ i).1 (hσ i)
    -- over the cycle's own dwell time the envelope stress is at least the cycle's stress
    have hle := dwell_mono hE (fun _ _ => (hZ i).1) (fun _ _ => (hZ i).2) hf hf0 (hσ₀ i).1
      (hσ₀ i).2 (fun _ _ => le_rfl) (hσ i) (henv.mono (hT i).2)
    have hmi : ∀ t ∈ Icc 0 (T i), σ i t ∈ Icc 0 σbar := fun t ht =>
      ⟨(hbi t ht).1, (hbi t ht).2.trans (hσ₀ i).2⟩
    have hint_env : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Tbar →
        IntervalIntegrable (fun t => h (σenv t)) MeasureTheory.volume a b :=
      fun a b ha hab hb => intervalIntegrable_comp_of_antitoneOn hh haenv hbenv ha hab hb
    have step1 : ∫ t in (0 : ℝ)..(T i), h (σ i t) ≤ ∫ t in (0 : ℝ)..(T i), h (σenv t) := by
      refine intervalIntegral.integral_mono_on (hT i).1
        (intervalIntegrable_comp_of_antitoneOn hh hai hmi le_rfl (hT i).1 le_rfl)
        (hint_env 0 (T i) le_rfl (hT i).1 (hT i).2) ?_
      intro t ht
      exact hh (hmi t ht) (hbenv t ⟨ht.1, ht.2.trans (hT i).2⟩) (hle t ht)
    -- the rest of the envelope dwell only adds damage
    have step2 : ∫ t in (0 : ℝ)..(T i), h (σenv t) ≤ ∫ t in (0 : ℝ)..Tbar, h (σenv t) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint_env 0 (T i) le_rfl (hT i).1 (hT i).2) (hint_env (T i) Tbar (hT i).1 (hT i).2 le_rfl)
      have hnn : 0 ≤ ∫ t in (T i)..Tbar, h (σenv t) :=
        intervalIntegral.integral_nonneg (hT i).2
          (fun t ht => hh0 _ (hbenv t ⟨(hT i).1.trans ht.1, ht.2⟩))
      linarith
    exact step1.trans step2
  calc ∑ i, ∫ t in (0 : ℝ)..(T i), h (σ i t)
      ≤ ∑ _i : Fin N, ∫ t in (0 : ℝ)..Tbar, h (σenv t) := Finset.sum_le_sum fun i _ => each i
    _ = N * ∫ t in (0 : ℝ)..Tbar, h (σenv t) := by simp

/-! ### The headline in one statement -/

/-- **E9 (headline: Norton creep, SMDE ductility with constant shelves, primary load).**
In the relaxation equation with primary load, damage per dwell is non-decreasing in the
elastic follow-up factor, provided `n(1−n₁) + m₁ ≥ 0`. -/
theorem norton_smdeShelved_floor_damage_mono_Z {E A n Z₁ Z₂ σss σ₀ T C n₁ m₁ εL εU : ℝ}
    {σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 0 < n) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂)
    (hss : 0 ≤ σss) (hσ : σss ≤ σ₀) (hT : 0 ≤ T) (hC : 0 < C) (hL : 0 < εL)
    (hp : 0 ≤ n * (1 - n₁) + m₁)
    (h₁ : IsFloorDwell E Z₁ (norton A n) σss σ₀ T σ₁)
    (h₂ : IsFloorDwell E Z₂ (norton A n) σss σ₀ T σ₂) :
    dwellDamage (smdeShelved C n₁ m₁ εL εU) (norton A n) σ₁ T
      ≤ dwellDamage (smdeShelved C n₁ m₁ εL εU) (norton A n) σ₂ T :=
  floor_dwellDamage_mono_Zs hE hZ₁ hZ (norton_properties hA.le hn).1 hσ hT
    ((smdeShelved_damageRate_monotone hA hn hC hL hp).mono
      (fun _ hs => mem_Ici.mpr (hss.trans hs.1))) h₁ h₂

/-- **E10 (headline for the R5-form ductility).** As `E9`, for the ductility
`max{C·ε̇^n₁·σ^(−m₁), min[εL, C₂·σ^(−m₂)]}`. -/
theorem norton_smdeR5_floor_damage_mono_Z {E A n Z₁ Z₂ σss σ₀ T C n₁ m₁ εL C₂ m₂ : ℝ}
    {σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 0 < n) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂)
    (hss : 0 ≤ σss) (hσ : σss ≤ σ₀) (hT : 0 ≤ T) (hC : 0 < C) (hL : 0 < εL) (hC₂ : 0 < C₂)
    (hm₂ : 0 ≤ m₂) (hp : 0 ≤ n * (1 - n₁) + m₁)
    (h₁ : IsFloorDwell E Z₁ (norton A n) σss σ₀ T σ₁)
    (h₂ : IsFloorDwell E Z₂ (norton A n) σss σ₀ T σ₂) :
    dwellDamage (smdeR5 C n₁ m₁ εL C₂ m₂) (norton A n) σ₁ T
      ≤ dwellDamage (smdeR5 C n₁ m₁ εL C₂ m₂) (norton A n) σ₂ T :=
  floor_dwellDamage_mono_Zs hE hZ₁ hZ (norton_properties hA.le hn).1 hσ hT
    ((smdeR5_damageRate_monotone hA hn hC hL hC₂ hm₂ hp).mono
      (fun _ hs => mem_Ici.mpr (hss.trans hs.1))) h₁ h₂

/-! ### How fast can damage grow with the follow-up factor? -/

/-- **E11 (damage per dwell grows at most in proportion to the follow-up factor).** Under
constant follow-up, with no primary load and a creep law without strain hardening, damage per
dwell divided by `Z` does not increase with `Z`: for `Z₁ ≤ Z₂`, `d(Z₂)/Z₂ ≤ d(Z₁)/Z₁`. So a
follow-up factor that is too large by a factor `r` over-estimates the damage per dwell by a
factor of at most `r`. The ductility may depend on strain rate and on stress. All that is
asked of it is that `1/ε_f` is continuous and non-negative over the stresses passed through. -/
theorem dwellDamage_div_Z_antitone {E Z₁ Z₂ σ₀ T : ℝ} {f σ₁ σ₂ : ℝ → ℝ} {εf : ℝ → ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hf : Monotone f) (hf0 : f 0 = 0)
    (hfc : Continuous f) (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T)
    (h₁ : IsDwell E (fun _ => Z₁) f σ₀ T σ₁) (h₂ : IsDwell E (fun _ => Z₂) f σ₀ T σ₂)
    (hεf : ContinuousOn (fun s => 1 / εf (f s) s) (Icc (σ₁ T) σ₀))
    (hnn : ∀ s ∈ Icc (σ₁ T) σ₀, 0 ≤ 1 / εf (f s) s) :
    dwellDamage εf f σ₂ T / Z₂ ≤ dwellDamage εf f σ₁ T / Z₁ := by
  have hZ₂ : 0 < Z₂ := hZ₁.trans_le hZ
  have hTmem : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  -- more follow-up leaves the stress higher at the end of the dwell (B1) ...
  have h12 : σ₁ T ≤ σ₂ T := stress_mono_Z hE hZ₁ hZ hf hf0 hσ₀ h₁ h₂ T hTmem
  have hb₂ : σ₂ T ≤ σ₀ := ((dwell_bounds hE (fun _ _ => hZ₂) hf hf0 hσ₀ h₂).1 T hTmem).2
  -- ... so by E1 the damage is `Z/E` times an integral over a shorter range of stress
  rw [dwellDamage_eq_stress_integral hE hZ₁ hf hf0 hfc hσ₀ hT h₁ hεf,
    dwellDamage_eq_stress_integral hE hZ₂ hf hf0 hfc hσ₀ hT h₂
      (hεf.mono (Icc_subset_Icc_left h12))]
  have hint : ∀ a b : ℝ, σ₁ T ≤ a → a ≤ b → b ≤ σ₀ →
      IntervalIntegrable (fun s => 1 / εf (f s) s) MeasureTheory.volume a b :=
    fun a b ha hab hb =>
      ContinuousOn.intervalIntegrable_of_Icc hab (hεf.mono (Icc_subset_Icc ha hb))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint (σ₁ T) (σ₂ T) le_rfl h12 hb₂) (hint (σ₂ T) σ₀ h12 hb₂ le_rfl)
  have hgap : 0 ≤ ∫ s in (σ₁ T)..(σ₂ T), 1 / εf (f s) s :=
    intervalIntegral.integral_nonneg h12 (fun s hs => hnn s ⟨hs.1, hs.2.trans hb₂⟩)
  have hI : (∫ s in (σ₂ T)..σ₀, 1 / εf (f s) s) ≤ ∫ s in (σ₁ T)..σ₀, 1 / εf (f s) s := by
    linarith
  have h1 : Z₂ / E * (∫ s in (σ₂ T)..σ₀, 1 / εf (f s) s) / Z₂
      = (∫ s in (σ₂ T)..σ₀, 1 / εf (f s) s) / E := by field_simp
  have h2 : Z₁ / E * (∫ s in (σ₁ T)..σ₀, 1 / εf (f s) s) / Z₁
      = (∫ s in (σ₁ T)..σ₀, 1 / εf (f s) s) / E := by field_simp
  rw [h1, h2]
  exact div_le_div_of_nonneg_right hI hE.le

/-- **E12 (a lower shelf bounds the damage).** If the ductility is never below `εL` during the
dwell, the damage per dwell is at most the whole follow-up strain `Z·σ₀/E` over `εL`. This holds for
every creep law and for every ductility, so also for one that falls under constraint. -/
theorem dwellDamage_le_of_shelf {E Z σ₀ T εL : ℝ} {f σ : ℝ → ℝ} {εf : ℝ → ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hf : Monotone f) (hf0 : f 0 = 0) (hfc : Continuous f)
    (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T) (hεL : 0 < εL) (h : IsDwell E (fun _ => Z) f σ₀ T σ)
    (hεf : ∀ t ∈ Icc 0 T, εL ≤ εf (f (σ t)) (σ t)) :
    dwellDamage εf f σ T ≤ Z * σ₀ / E / εL := by
  have hb := (dwell_bounds hE (fun _ _ => hZ) hf hf0 hσ₀ h).1
  have hr : ∀ t ∈ Icc 0 T, 0 ≤ f (σ t) := fun t ht => hf0 ▸ hf (hb t ht).1
  have hstrain : creepStrain f σ T ≤ Z * σ₀ / E := by
    rw [creepStrain_eq hE hZ hfc h T ⟨hT, le_rfl⟩, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [(hb T ⟨hT, le_rfl⟩).1]) hZ.le) hE.le
  have hle : dwellDamage εf f σ T ≤ creepStrain f σ T / εL := by
    unfold dwellDamage creepStrain
    rw [← intervalIntegral.integral_div]
    have hi : IntervalIntegrable (fun t => f (σ t) / εL) MeasureTheory.volume 0 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      exact (hfc.comp_continuousOn h.cont).div_const _
    by_cases hd : IntervalIntegrable (fun t => damageRate εf f (σ t)) MeasureTheory.volume 0 T
    · exact intervalIntegral.integral_mono_on hT hd hi fun t ht =>
        div_le_div_of_nonneg_left (hr t ht) hεL (hεf t ht)
    · rw [intervalIntegral.integral_undef hd]
      exact intervalIntegral.integral_nonneg hT fun t ht => div_nonneg (hr t ht) hεL.le
  exact hle.trans (div_le_div_of_nonneg_right hstrain hεL.le)

end Part1
