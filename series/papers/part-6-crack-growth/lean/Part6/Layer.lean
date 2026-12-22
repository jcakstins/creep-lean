module

public import Part6.Growth

/-!
# Depth laws, layers, and which comes first: a crack or used-up ductility

* `L1`, `L2`: the depth in closed form for the two shapes of driving length that matter here. A
  single shallow crack has `R ∝ a`; a crack among close neighbours has a constant `R`.
* `L3`, `L4`: which stress and which creep rate enter `C*` for a shallow crack in a surface layer
  that shares the creep strain rate of the section.
* `L5`: whether a crack reaches a depth before creep strain alone uses up the ductility there does
  not depend on the ductility.
* `L6`: the energy that a strip between two deep cracks gives up.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace Part6

section
variable {p a : ℝ → ℝ} {q a₀ T c u : ℝ}

/-- **L1 (a single shallow crack).** With a driving length in proportion to the depth, the growth
function is `c·a^q`, and for `q < 1`

    a(t)^(1−q) = a₀^(1−q) + (1−q)·c·Λ(t).

The crack accelerates: with `q = 0.85` the depth far from the start rises as `Λ^(1/(1−q))`, about
the seventh power. -/
theorem shallow_depth (hq1 : q < 1) (hc : 0 < c) (ha₀ : 0 < a₀) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (hp : IntervalIntegrable (fun s => p s ^ q) volume 0 T)
    (h : IsGrowth (fun x => c * x ^ q) p q a₀ T a) (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc a₀ u) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    a t ^ (1 - q) = a₀ ^ (1 - q) + (1 - q) * c * growthLoad p q t := by
  have hpos : ∀ x ∈ Icc a₀ u, 0 < c * x ^ q := fun x hx =>
    mul_pos hc (Real.rpow_pos_of_pos (ha₀.trans_le hx.1) q)
  have hg : ContinuousOn (fun x => c * x ^ q) (Icc a₀ u) := by
    refine continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl ?_)
    exact (ha₀.trans_le hx.1).ne'
  have h0 := hmem 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 := resistance_eq_growthLoad (.of_continuousOn (h0.1.trans h0.2) hg hpos) hp0 hp h hmem ht
  have h2 : resistance (fun x => c * x ^ q) a₀ (a t)
      = c⁻¹ * ((a t ^ (1 - q) - a₀ ^ (1 - q)) / (1 - q)) := by
    unfold resistance
    rw [show (1 - q) = -q + 1 by ring, ← integral_rpow (Or.inl (by linarith)),
      ← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro x hx
    have hx0 : 0 < x := by
      rw [uIcc_of_le (hmem t ht).1] at hx
      exact ha₀.trans_le hx.1
    simp only [mul_inv, Real.rpow_neg hx0.le]
  rw [← h1, h2]
  have : (1 - q) ≠ 0 := by linarith
  field_simp
  ring

/-- **L2 (a crack among close neighbours).** With a driving length that does not depend on the
depth, the depth rises in a straight line with the growth load: `a(t) = a₀ + c·Λ(t)`. -/
theorem crowded_depth (hc : 0 < c) (hp0 : ∀ t ∈ Icc 0 T, 0 ≤ p t)
    (hp : IntervalIntegrable (fun s => p s ^ q) volume 0 T)
    (h : IsGrowth (fun _ => c) p q a₀ T a) (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc a₀ u) {t : ℝ}
    (ht : t ∈ Icc 0 T) : a t = a₀ + c * growthLoad p q t := by
  have h0 := hmem 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 := resistance_eq_growthLoad
    (.of_continuousOn (h0.1.trans h0.2) continuousOn_const fun _ _ => hc) hp0 hp h hmem ht
  unfold resistance at h1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← h1]
  field_simp
  ring

end

/-- **Stress of a Norton material** (`ε̇ = B·σⁿ`) that creeps at the rate `r`. -/
noncomputable def nortonStress (B n r : ℝ) : ℝ :=
  (r / B) ^ (1 / n)

/-- **L3 (bulk properties give too low a creep power).** Layer and bulk creep at the same rate
`r`. Their creep powers, and so the `C*` of a shallow crack in one or the other, are in the ratio
of their stresses,

    (σ_layer·r)/(σ_bulk·r) = (B_bulk/B_layer)^(1/n). -/
theorem layer_power_over_bulk {Bl Bb n r : ℝ} (hl : 0 < Bl) (hb : 0 < Bb) (hr : 0 < r) :
    nortonStress Bl n r * r / (nortonStress Bb n r * r) = (Bb / Bl) ^ (1 / n) := by
  unfold nortonStress
  rw [mul_div_mul_right _ _ hr.ne', ← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- **L4 (the layer's creep law at the bulk stress gives far too low a creep power).** The creep
power of the layer, over that found by putting the bulk stress into the layer's creep law, is

    (B_bulk/B_layer)^(1 + 1/n). -/
theorem layer_power_over_nominal {Bl Bb n r : ℝ} (hl : 0 < Bl) (hb : 0 < Bb) (hr : 0 < r)
    (hn : 0 < n) :
    nortonStress Bl n r * r / (nortonStress Bb n r * (Bl * nortonStress Bb n r ^ n))
      = (Bb / Bl) ^ (1 + 1 / n) := by
  have hs : nortonStress Bb n r ^ n = r / Bb := by
    unfold nortonStress
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hn.ne', Real.rpow_one]
  have hσ : 0 < nortonStress Bb n r := Real.rpow_pos_of_pos (by positivity) _
  have h1 := layer_power_over_bulk (n := n) hl hb hr
  rw [Real.rpow_add (by positivity), Real.rpow_one, ← h1, hs]
  field_simp

/-- **L5 (crack or used-up ductility: the ductility drops out).** A crack grows from `a₀` to `b`
under a steady stress `σ` and creep rate `r`, in material of ductility `εf`. When it gets there the
creep strain, as a fraction of the ductility, is

    r·t/ε_f = r^(1−q)/(D·σ^q) · ∫_{a₀}^{b} R(x)^(−q) dx.

The right side has no `ε_f`. If it is below one the crack reaches `b` before creep strain alone has
used up the ductility there, however ductile or brittle the material is. -/
theorem used_ductility_at_depth {R a : ℝ → ℝ} {D q σ r εf a₀ b l u T t : ℝ} (hD : 0 < D)
    (hσ : 0 < σ) (hr : 0 < r) (hε : 0 < εf) (hR : ContinuousOn R (Icc l u))
    (hR0 : ∀ x ∈ Icc l u, 0 < R x)
    (h : IsGrowth (growthFunction D q R fun _ => εf) (fun _ => σ * r) q a₀ T a)
    (hmem : ∀ t ∈ Icc 0 T, a t ∈ Icc l u) (ht : t ∈ Icc 0 T) (hb : a t = b) :
    r * t / εf = r ^ (1 - q) / (D * σ ^ q) * ∫ x in a₀..b, (R x ^ q)⁻¹ := by
  have hpos : ∀ x ∈ Icc l u, 0 < growthFunction D q R (fun _ => εf) x := fun x hx =>
    div_pos (mul_pos hD (Real.rpow_pos_of_pos (hR0 x hx) q)) hε
  have hg : ContinuousOn (growthFunction D q R fun _ => εf) (Icc l u) :=
    (continuousOn_const.mul (hR.rpow_const fun x hx => Or.inl (hR0 x hx).ne')).div_const _
  have h0 := hmem 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have h1 := resistance_eq_growthLoad (.of_continuousOn (h0.1.trans h0.2) hg hpos)
    (fun _ _ => (mul_pos hσ hr).le) intervalIntegrable_const h hmem ht
  rw [hb] at h1
  have h2 : resistance (growthFunction D q R fun _ => εf) a₀ b
      = εf / D * ∫ x in a₀..b, (R x ^ q)⁻¹ := by
    unfold resistance growthFunction
    rw [← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro x _
    simp only [inv_div]
    rw [div_mul_eq_div_div, div_eq_mul_inv (εf / D)]
  have h3 : growthLoad (fun _ => σ * r) q t = (σ * r) ^ q * t := by
    unfold growthLoad
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  rw [h2, h3, Real.mul_rpow hσ.le hr.le] at h1
  have hσq := (Real.rpow_pos_of_pos hσ q).ne'
  have hrq := (Real.rpow_pos_of_pos hr q).ne'
  rw [Real.rpow_sub hr, Real.rpow_one]
  have h4 : ∫ x in a₀..b, (R x ^ q)⁻¹ = σ ^ q * r ^ q * t * D / εf := by
    field_simp at h1 ⊢
    linarith
  rw [h4]
  field_simp

/-- **L6 (the energy of a strip between deep cracks).** In power-law creep the energy rate per unit
volume, `∫ σ dε̇` up to the creep rate `r`, is `n/(n+1)` of the creep power `σ·r`. When every crack
of a row at spacing `s` grows by `da`, a strip `s·da` loses it. This gives the driving length
`n/(n+1)·s`, which does not depend on the depth. -/
theorem strip_energy {B n r : ℝ} (hB : 0 < B) (hn : 0 < n) (hr : 0 ≤ r) :
    ∫ x in (0 : ℝ)..r, nortonStress B n x = n / (n + 1) * (nortonStress B n r * r) := by
  have h1n : 0 < 1 / n := by positivity
  have h1 : ∀ x ∈ uIcc 0 r, nortonStress B n x = (B ^ (1 / n))⁻¹ * x ^ (1 / n) := by
    intro x hx
    rw [uIcc_of_le hr] at hx
    unfold nortonStress
    rw [Real.div_rpow hx.1 hB.le]
    ring
  rw [integral_congr h1, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), h1 r right_mem_uIcc, Real.zero_rpow (by positivity),
    sub_zero, Real.rpow_add_one' hr (by positivity)]
  field_simp
  ring

end Part6
