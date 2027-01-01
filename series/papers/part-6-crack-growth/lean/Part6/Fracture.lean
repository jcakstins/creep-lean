module

public import Part6.Growth

/-!
# Fracture at the end of growth, and the effect of a strong surface layer on it

A failure assessment compares the stress intensity factor with the toughness, and the load with
the limit load of the cracked section. The point `(L_r, K_r)` must lie below a curve `f` that
does not rise. That method is taken as given. These statements concern what enters it.

* `F1`, `F2`: the stress intensity factor from the extra stress that a strong layer carries.
* `F3`: the limit load of a wall whose layer has been crossed by the crack.
* `F4`: the assessment with bulk properties.
* `F5`, `F6`: a crack that runs through the layer, and its growth after the edge.
* `F7`, `F7a`, `F7b`: how much of the life lies beyond a given depth.
* `F8`: the toughness that is needed for a wall to fail by collapse.
* `F9`, `F10`: the wall thickness up to which the toughness does not matter, for a constant geometry
  factor and for one that varies with the depth.
* `F11`: that thickness for tubes of Type 316H, as a number.
* `F12`: which weight functions meet the condition of `F1`.
* `F13`, `F13a`, `F14`, `F14a`: how strongly a tube holds its wall straight at a crack round it or
  along it.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace Part6

section
variable {w s : ℝ → ℝ} {a c : ℝ}

/-- **F1 (extra stress near the surface).** The stress intensity factor of a crack `0 < x < a`
is the integral of the stress against a weight function `w`. Let the weight lie below its mean
near the mouth and above it near the tip. Then an extra stress `s` that does not rise with depth
gives no more than its mean over the crack would give. -/
theorem extra_stress_le (ha : 0 < a) (hc : c ∈ Icc 0 a) (hw : IntervalIntegrable w volume 0 a)
    (hs : AntitoneOn s (Icc 0 a)) (hws : IntervalIntegrable (fun x => w x * s x) volume 0 a)
    (hlow : ∀ x ∈ Ioo 0 c, w x ≤ (∫ y in 0..a, w y) / a)
    (hhigh : ∀ x ∈ Ioo c a, (∫ y in 0..a, w y) / a ≤ w x) :
    ∫ x in 0..a, w x * s x ≤ (∫ x in 0..a, w x) * ((∫ x in 0..a, s x) / a) := by
  set m := (∫ y in 0..a, w y) / a with hm
  have hsi : IntervalIntegrable s volume 0 a := by
    apply AntitoneOn.intervalIntegrable
    rwa [uIcc_of_le ha.le]
  have hprod : IntervalIntegrable (fun x => (m * s x + s c * w x) - s c * m) volume 0 a :=
    ((hsi.const_mul m).add (hw.const_mul (s c))).sub intervalIntegrable_const
  have key : ∫ x in 0..a, w x * s x ≤ ∫ x in 0..a, ((m * s x + s c * w x) - s c * m) := by
    refine integral_mono_on_of_le_Ioo ha.le hws hprod fun x hx => ?_
    have hxI : x ∈ Icc 0 a := ⟨hx.1.le, hx.2.le⟩
    have h : (w x - m) * (s x - s c) ≤ 0 := by
      rcases lt_trichotomy x c with h | h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hlow x ⟨hx.1, h⟩))
          (sub_nonneg.2 (hs hxI hc h.le))
      · simp [h]
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hhigh x ⟨h, hx.2⟩))
          (sub_nonpos.2 (hs hc hxI h.le))
    nlinarith
  have hint : ∫ x in 0..a, ((m * s x + s c * w x) - s c * m)
      = m * (∫ x in 0..a, s x) + s c * (∫ x in 0..a, w x) - s c * m * a := by
    rw [integral_sub ((hsi.const_mul m).add (hw.const_mul (s c))) intervalIntegrable_const,
      integral_add (hsi.const_mul m) (hw.const_mul (s c)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have hma : m * a = ∫ y in 0..a, w y := by rw [hm]; field_simp
  calc ∫ x in 0..a, w x * s x ≤ _ := key
    _ = m * (∫ x in 0..a, s x) := by rw [hint, ← hma]; ring
    _ = _ := by rw [hm]; ring

/-- **F2 (the layer as a greater depth).** Let the stress on the crack be the bulk stress `σ` plus
an extra stress `s` near the surface that does not rise with depth, and let `V ≥ 0` be the factor
on the intensity of the extra stress. With `δ = V·∫ s / σ`, the stress intensity factor is at
most `1 + δ/a` times that of the bulk stress alone. For a crack with `K = Y·σ·√(π·a)` this is
`Y·σ·√(π·aₑ)` with the depth `aₑ = (a + δ)²/a` and with the geometry factor `Y` of the depth `a`. -/
theorem layer_as_extra_depth {σ V Y δ : ℝ} (ha : 0 < a) (hc : c ∈ Icc 0 a) (hσ : 0 < σ)
    (hV : 0 ≤ V) (hw : IntervalIntegrable w volume 0 a) (hs : AntitoneOn s (Icc 0 a))
    (hs0 : ∀ x ∈ Icc 0 a, 0 ≤ s x) (hws : IntervalIntegrable (fun x => w x * s x) volume 0 a)
    (hlow : ∀ x ∈ Ioo 0 c, w x ≤ (∫ y in 0..a, w y) / a)
    (hhigh : ∀ x ∈ Ioo c a, (∫ y in 0..a, w y) / a ≤ w x)
    (hK : (∫ x in 0..a, w x) * σ = Y * σ * √(Real.pi * a))
    (hδ : δ = V * (∫ x in 0..a, s x) / σ) :
    (∫ x in 0..a, w x) * σ + V * (∫ x in 0..a, w x * s x)
      ≤ Y * σ * √(Real.pi * ((a + δ) ^ 2 / a)) := by
  have h1 := mul_le_mul_of_nonneg_left (extra_stress_le ha hc hw hs hws hlow hhigh) hV
  have hS : 0 ≤ ∫ x in 0..a, s x := integral_nonneg ha.le hs0
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hroot : √(Real.pi * ((a + δ) ^ 2 / a)) = √(Real.pi * a) * (1 + δ / a) := by
    rw [show Real.pi * ((a + δ) ^ 2 / a) = Real.pi * a * (1 + δ / a) ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hroot, ← mul_assoc, ← hK]
  have h2 : (∫ x in 0..a, w x) * σ * (1 + δ / a)
      = (∫ x in 0..a, w x) * σ + V * ((∫ x in 0..a, w x) * ((∫ x in 0..a, s x) / a)) := by
    rw [hδ]; field_simp
  linarith

end

/-- **F2a (the length `δ` of a sharp layer).** A layer of depth `t` carries `M` times the bulk
stress `σ`, and the crack has crossed it. Then `δ = V·(M − 1)·t`, whatever the depth. -/
theorem extra_depth_of_layer {V M σ t a : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) (hta : t ≤ a) :
    V * (∫ x in 0..a, if x < t then (M - 1) * σ else 0) / σ = V * (M - 1) * t := by
  have hne : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
  have h1 : ∀ᵐ x : ℝ, x ∈ uIoc 0 t → (if x < t then (M - 1) * σ else 0) = (M - 1) * σ := by
    filter_upwards [hne] with x hx hxt
    rw [uIoc_of_le ht] at hxt
    exact ite_eq_left (lt_of_le_of_ne hxt.2 hx)
  have h2 : ∀ x ∈ uIcc t a, (if x < t then (M - 1) * σ else 0) = 0 := fun x hx => by
    rw [uIcc_of_le hta] at hx
    exact ite_eq_right (not_lt.2 hx.1)
  have i1 : IntervalIntegrable (fun x => if x < t then (M - 1) * σ else 0) volume 0 t :=
    (intervalIntegrable_const (c := (M - 1) * σ)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (h1.mono fun x hx hxt => (hx hxt).symm))
  have i2 : IntervalIntegrable (fun x => if x < t then (M - 1) * σ else 0) volume t a :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun x hx => (h2 x (uIoc_subset_uIcc hx)).symm
  rw [← integral_add_adjacent_intervals i1 i2, integral_congr_ae h1, integral_congr h2,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_zero, add_zero,
    smul_eq_mul, sub_zero]
  field_simp

/-- **F3 (limit load once the layer is crossed).** The cracked section of a wall of thickness `T`
yields under the sum of the yield stress over the ligament `a < x < T`. The layer `x < t` has
`M` times the bulk yield stress `σ`. The limit load over that of bulk material is
`1 + (M − 1)·max(t − a, 0)/(T − a)`. It is 1 as soon as the crack has crossed the layer. -/
theorem limit_load_ratio {M σ a t T : ℝ} (hσ : 0 < σ) (haT : a < T) (htT : t ≤ T) :
    (∫ x in a..T, if x < t then M * σ else σ) / (σ * (T - a))
      = 1 + (M - 1) * max (t - a) 0 / (T - a) := by
  have hTa : 0 < T - a := sub_pos.2 haT
  rcases le_total t a with h | h
  · have : ∫ x in a..T, (if x < t then M * σ else σ) = ∫ _ in a..T, σ := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le haT.le] at hx
      simp [not_lt.2 (h.trans hx.1)]
    rw [this, intervalIntegral.integral_const, max_eq_right (sub_nonpos.2 h), smul_eq_mul]
    field_simp
    ring
  · have h1 : ∫ x in a..t, (if x < t then M * σ else σ) = (t - a) * (M * σ) := by
      rw [← smul_eq_mul (t - a), ← intervalIntegral.integral_const]
      refine integral_congr_ae ?_
      have : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with x hx hxm
      rw [uIoc_of_le h] at hxm
      simp [lt_of_le_of_ne hxm.2 hx]
    have h2 : ∫ x in t..T, (if x < t then M * σ else σ) = (T - t) * σ := by
      rw [← smul_eq_mul (T - t), ← intervalIntegral.integral_const]
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le htT] at hx
      simp [not_lt.2 hx.1]
    have i1 : IntervalIntegrable (fun x => if x < t then M * σ else σ) volume a t := by
      refine (intervalIntegrable_const (c := M * σ)).congr_ae ?_
      have : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_of_ae this, ae_restrict_mem measurableSet_uIoc] with x hx hxm
      rw [uIoc_of_le h] at hxm
      simp [lt_of_le_of_ne hxm.2 hx]
    have i2 : IntervalIntegrable (fun x => if x < t then M * σ else σ) volume t T := by
      refine (intervalIntegrable_const (c := σ)).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hxm
      rw [uIoc_of_le htT] at hxm
      simp [not_lt.2 hxm.1.le]
    rw [← integral_add_adjacent_intervals i1 i2, h1, h2, max_eq_left (sub_nonneg.2 h)]
    field_simp
    ring

/-- **F4 (bulk properties are safe with the depth `(a + δ)²/a`).** Take the crack, the weight
function and the extra stress of `F2`, a yield stress that is nowhere below its bulk value `σy`
on the ligament, and any failure assessment curve `f` that does not rise. `Kmat` is the toughness of
the material at the tip, which is the bulk once the layer is crossed. If the point found with the
bulk stress at the depth `(a + δ)²/a`, with the geometry factor of the depth `a`, and with the bulk
limit load lies under the curve, so does the point found with the layer. -/
theorem bulk_assessment_safe {w s Sy f : ℝ → ℝ} {a c T σ σy V Y δ P Kmat : ℝ} (ha : 0 < a)
    (haT : a < T) (hc : c ∈ Icc 0 a) (hσ : 0 < σ) (hσy : 0 < σy) (hV : 0 ≤ V)
    (hP : 0 ≤ P) (hKmat : 0 < Kmat) (hw : IntervalIntegrable w volume 0 a)
    (hs : AntitoneOn s (Icc 0 a)) (hs0 : ∀ x ∈ Icc 0 a, 0 ≤ s x)
    (hws : IntervalIntegrable (fun x => w x * s x) volume 0 a)
    (hlow : ∀ x ∈ Ioo 0 c, w x ≤ (∫ y in 0..a, w y) / a)
    (hhigh : ∀ x ∈ Ioo c a, (∫ y in 0..a, w y) / a ≤ w x)
    (hK : (∫ x in 0..a, w x) * σ = Y * σ * √(Real.pi * a))
    (hδ : δ = V * (∫ x in 0..a, s x) / σ) (hSy : IntervalIntegrable Sy volume a T)
    (hSyb : ∀ x ∈ Icc a T, σy ≤ Sy x) (hf : AntitoneOn f (Ici 0))
    (h : Y * σ * √(Real.pi * ((a + δ) ^ 2 / a)) / Kmat ≤ f (P / (σy * (T - a)))) :
    ((∫ x in 0..a, w x) * σ + V * (∫ x in 0..a, w x * s x)) / Kmat
      ≤ f (P / ∫ x in a..T, Sy x) := by
  have hTa : 0 < T - a := sub_pos.2 haT
  have hN : σy * (T - a) ≤ ∫ x in a..T, Sy x := by
    have := integral_mono_on haT.le (intervalIntegrable_const (c := σy)) hSy hSyb
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have hNb : 0 < σy * (T - a) := mul_pos hσy hTa
  have hL : P / (∫ x in a..T, Sy x) ≤ P / (σy * (T - a)) := div_le_div_of_nonneg_left hP hNb hN
  have hL0 : 0 ≤ P / ∫ x in a..T, Sy x := div_nonneg hP (hNb.le.trans hN)
  calc _ ≤ Y * σ * √(Real.pi * ((a + δ) ^ 2 / a)) / Kmat :=
        div_le_div_of_nonneg_right
          (layer_as_extra_depth ha hc hσ hV hw hs hs0 hws hlow hhigh hK hδ) hKmat.le
    _ ≤ _ := h
    _ ≤ _ := hf hL0 (hL0.trans hL) hL

/-- **F5 (a crack that runs through the layer).** A crack of depth `b` inside a layer of depth `t`
starts to run and stops at the first depth where its stress intensity factor, times the dynamic
factor `fs`, is below the arrest toughness `Ka`. If that holds at the edge of the layer, the crack
stops there or before, whatever the toughness of the layer. -/
theorem run_stops_by_edge {K Ka : ℝ → ℝ} {b t fs : ℝ} (hb : b ≤ t) (h : fs * K t < Ka t) :
    sInf {x | b ≤ x ∧ fs * K x < Ka x} ≤ t :=
  csInf_le ⟨b, fun _ hx => hx.1⟩ ⟨hb, h⟩

/-- **F6 (after the edge of the layer).** At the edge of a layer of depth `t` the whole crack is
under the stress `M·σ` of the layer. Beyond the edge, the bound of `F2` with `δ = (M − 1)·t` stays
at or below the stress intensity factor at the edge until the depth is `(M − 1)²·t`. The geometry
factor `Y` is the same at both depths. -/
theorem intensity_after_edge {M Y σ a t : ℝ} (hY : 0 ≤ Y) (hσ : 0 ≤ σ) (ht : 0 < t) (hta : t ≤ a)
    (hM : 1 ≤ M) (ha : a ≤ (M - 1) ^ 2 * t) :
    Y * σ * √(Real.pi * a) * (1 + (M - 1) * t / a) ≤ Y * (M * σ) * √(Real.pi * t) := by
  have ha0 : 0 < a := ht.trans_le hta
  set y := √(a / t) with hy
  have hy2 : y ^ 2 = a / t := Real.sq_sqrt (by positivity)
  have hy1 : 1 ≤ y := Real.one_le_sqrt.2 ((one_le_div ht).2 hta)
  have hyM : y ≤ M - 1 :=
    Real.sqrt_le_iff.2 ⟨sub_nonneg.2 hM, (div_le_iff₀ ht).2 ha⟩
  have hroot : √(Real.pi * a) = √(Real.pi * t) * y := by
    rw [hy, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hratio : (M - 1) * t / a = (M - 1) / y ^ 2 := by rw [hy2]; field_simp
  have hy0 : 0 < y := one_pos.trans_le hy1
  have core : y * (1 + (M - 1) / y ^ 2) ≤ M := by
    have : y * (1 + (M - 1) / y ^ 2) = (y ^ 2 + (M - 1)) / y := by field_simp
    rw [this, div_le_iff₀ hy0]
    nlinarith [mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hyM)]
  rw [hroot, hratio]
  calc Y * σ * (√(Real.pi * t) * y) * (1 + (M - 1) / y ^ 2)
      = Y * σ * √(Real.pi * t) * (y * (1 + (M - 1) / y ^ 2)) := by ring
    _ ≤ Y * σ * √(Real.pi * t) * M := by gcongr
    _ = _ := by ring

/-- **F7 (the share of life beyond a depth: the upper limit).** Let the growth function not fall
with depth. Of the growth load that takes the crack from `a₀` to `a₂`, the share spent beyond `a₁`
is at most the share of the length. This holds for a deep crack as well, whose growth function rises
faster than the depth. -/
theorem share_of_life_le {g : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hg : IsGrowthProfile g a₀ a₂) (hmono : MonotoneOn g (Icc a₀ a₂)) :
    resistance g a₁ a₂ / resistance g a₀ a₂ ≤ (a₂ - a₁) / (a₂ - a₀) := by
  have m0 : a₀ ∈ Icc a₀ a₂ := ⟨le_rfl, (h01.trans h12).le⟩
  have m1 : a₁ ∈ Icc a₀ a₂ := ⟨h01.le, h12.le⟩
  have m2 : a₂ ∈ Icc a₀ a₂ := ⟨(h01.trans h12).le, le_rfl⟩
  have g1 := hg.pos a₁ m1
  have hsum : resistance g a₀ a₂ = resistance g a₀ a₁ + resistance g a₁ a₂ :=
    (integral_add_adjacent_intervals (hg.integrable m0 m1) (hg.integrable m1 m2)).symm
  -- above and below `a₁`, the growth function is compared with its value there
  have A := length_div_le_resistance hg m0 m1 h01.le (M := g a₁) fun x hx =>
    hmono ⟨hx.1, hx.2.trans h12.le⟩ m1 hx.2
  have B := resistance_le_length_div hg m1 m2 h12.le g1 fun x hx =>
    hmono m1 ⟨h01.le.trans hx.1, hx.2⟩ hx.1
  have hA : 0 < resistance g a₀ a₁ := (div_pos (sub_pos.2 h01) g1).trans_le A
  have hB : 0 < resistance g a₁ a₂ := by
    have := resistance_lt hg m1 m1 m2 h12
    rwa [show resistance g a₁ a₁ = 0 from integral_same] at this
  rw [div_le_iff₀ g1] at A
  rw [le_div_iff₀ g1] at B
  rw [hsum, div_le_div_iff₀ (add_pos hA hB) (sub_pos.2 (h01.trans h12))]
  have h1 := mul_le_mul_of_nonneg_left A hB.le
  have h2 := mul_le_mul_of_nonneg_left B hA.le
  linarith

/-- **F7b (the share of life beyond a depth: the lower limit).** Let the growth function rise no
faster than in proportion to depth. Then the share spent beyond `a₁` is at least the ratio of the
logarithms. A crack that is deep against the wall does not meet this condition. -/
theorem share_of_life_ge {g : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (h0 : 0 < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hg : IsGrowthProfile g a₀ a₂) (hanti : AntitoneOn (fun x => g x / x) (Icc a₀ a₂)) :
    Real.log (a₂ / a₁) / Real.log (a₂ / a₀) ≤ resistance g a₁ a₂ / resistance g a₀ a₂ := by
  have m0 : a₀ ∈ Icc a₀ a₂ := ⟨le_rfl, (h01.trans h12).le⟩
  have m1 : a₁ ∈ Icc a₀ a₂ := ⟨h01.le, h12.le⟩
  have m2 : a₂ ∈ Icc a₀ a₂ := ⟨(h01.trans h12).le, le_rfl⟩
  have p1 : 0 < a₁ := h0.trans h01
  have p2 : 0 < a₂ := p1.trans h12
  have hpos := hg.pos
  have g1 := hpos a₁ m1
  have iA := hg.integrable m0 m1
  have iB := hg.integrable m1 m2
  have hsum : resistance g a₀ a₂ = resistance g a₀ a₁ + resistance g a₁ a₂ :=
    (integral_add_adjacent_intervals iA iB).symm
  -- above and below `a₁`, `x/g` is compared with its value there
  have pow : ∀ x y, 0 < x → x ≤ y → IntervalIntegrable (fun z => a₁ / g a₁ * z⁻¹) volume x y :=
    fun x y hx hxy => (intervalIntegrable_inv_iff.2 (Or.inr fun h => by
      rw [uIcc_of_le hxy] at h; exact absurd h.1 (not_le.2 hx))).const_mul _
  have A2 : resistance g a₀ a₁ ≤ a₁ / g a₁ * Real.log (a₁ / a₀) := by
    rw [← integral_inv_of_pos h0 p1, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on h01.le iA (pow a₀ a₁ h0 h01.le) fun x hx => ?_
    have hx2 : x ∈ Icc a₀ a₂ := ⟨hx.1, hx.2.trans h12.le⟩
    have px : 0 < x := h0.trans_le hx.1
    have := hanti hx2 m1 hx.2
    simp only at this
    rw [div_le_div_iff₀ p1 px] at this
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (hpos x hx2) (by positivity)]
    linarith
  have B2 : a₁ / g a₁ * Real.log (a₂ / a₁) ≤ resistance g a₁ a₂ := by
    rw [← integral_inv_of_pos p1 p2, ← intervalIntegral.integral_const_mul]
    refine integral_mono_on h12.le (pow a₁ a₂ p1 h12.le) iB fun x hx => ?_
    have hx2 : x ∈ Icc a₀ a₂ := ⟨h01.le.trans hx.1, hx.2⟩
    have px : 0 < x := p1.trans_le hx.1
    have := hanti m1 hx2 hx.1
    simp only at this
    rw [div_le_div_iff₀ px p1] at this
    rw [← div_eq_mul_inv, div_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (hpos x hx2)]
    linarith
  have L1 : 0 < Real.log (a₁ / a₀) := Real.log_pos ((one_lt_div h0).2 h01)
  have L2 : 0 < Real.log (a₂ / a₁) := Real.log_pos ((one_lt_div p1).2 h12)
  have hlog : Real.log (a₂ / a₀) = Real.log (a₁ / a₀) + Real.log (a₂ / a₁) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hA : 0 < resistance g a₀ a₁ := by
    have := resistance_lt hg m0 m0 m1 h01
    rwa [show resistance g a₀ a₀ = 0 from integral_same] at this
  have hB : 0 < resistance g a₁ a₂ := (mul_pos (div_pos p1 g1) L2).trans_le B2
  rw [hsum, hlog, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left A2 L2.le
  have h2 := mul_le_mul_of_nonneg_left B2 L1.le
  nlinarith

/-- **F7a (which cracks meet both conditions).** The driving length of a single shallow crack
is `κ·x`. That of a crack in a row is limited by a length `L` that the spacing sets. With the
smaller of the two and a growth exponent from 0 to 1, the growth function meets the conditions of
`F7` and of `F7b`. -/
theorem driving_length_meets_conditions {κ L D q ε l u : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hD : 0 < D)
    (hε : 0 < ε) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hl : 0 < l) (hlu : l ≤ u) :
    IsGrowthProfile (growthFunction D q (fun x => min (κ * x) L) fun _ => ε) l u ∧
      MonotoneOn (growthFunction D q (fun x => min (κ * x) L) fun _ => ε) (Icc l u) ∧
      AntitoneOn (fun x => growthFunction D q (fun x => min (κ * x) L) (fun _ => ε) x / x)
        (Icc l u) := by
  have hx0 : ∀ x ∈ Icc l u, 0 < x := fun x hx => hl.trans_le hx.1
  have hR : ∀ x ∈ Icc l u, 0 < min (κ * x) L := fun x hx => lt_min (mul_pos hκ (hx0 x hx)) hL
  refine ⟨.of_continuousOn hlu ?_ fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · refine (continuousOn_const.mul
      (ContinuousOn.rpow_const (by fun_prop) fun x hx => ?_)).div_const _
    exact Or.inl (hR x hx).ne'
  · exact div_pos (mul_pos hD (Real.rpow_pos_of_pos (hR x hx) q)) hε
  · unfold growthFunction
    gcongr
    · exact (hR x hx).le
    · exact min_le_min_right L (mul_le_mul_of_nonneg_left hxy hκ.le)
  · have px := hx0 x hx
    have py := hx0 y hy
    -- the driving length over the depth does not rise
    have h1 : min (κ * y) L / y ≤ min (κ * x) L / x := by
      rw [div_le_div_iff₀ py px, min_mul_of_nonneg _ _ px.le, min_mul_of_nonneg _ _ py.le]
      exact le_min ((min_le_left _ _).trans_eq (by ring))
        ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left hxy hL.le))
    have h2 : ∀ z, 0 < z → 0 < min (κ * z) L →
        growthFunction D q (fun x => min (κ * x) L) (fun _ => ε) z / z
          = D / ε * ((min (κ * z) L / z) ^ q * z ^ (q - 1)) := by
      intro z hz hm
      unfold growthFunction
      rw [Real.div_rpow hm.le hz.le, Real.rpow_sub hz, Real.rpow_one]
      have := (Real.rpow_pos_of_pos hz q).ne'
      field_simp
    simp only [h2 x px (hR x hx), h2 y py (hR y hy)]
    have h3 : y ^ (q - 1) ≤ x ^ (q - 1) := Real.rpow_le_rpow_of_nonpos px hxy (by linarith)
    have h4 := div_pos (hR y hy) py
    gcongr

/-- **F8 (the toughness that a wall needs).** A crack of depth `a` in a wall of thickness `T`,
under a stress `σ` that the ligament can still carry, has a stress intensity factor of at most
`2/(3·√3) = 0.385` times `Y·σy·√(π·T)`. A tougher wall fails by collapse, whatever the stress. -/
theorem intensity_below_collapse {Y σ σy a T : ℝ} (hY : 0 ≤ Y) (hσy : 0 ≤ σy) (ha : 0 ≤ a)
    (hT : 0 < T) (haT : a ≤ T) (h : σ ≤ σy * (1 - a / T)) :
    Y * σ * √(Real.pi * a) ≤ 2 / (3 * √3) * (Y * σy * √(Real.pi * T)) := by
  have hx0 : 0 ≤ a / T := div_nonneg ha hT.le
  have hx1 : a / T ≤ 1 := (div_le_one hT).2 haT
  have r3 : 0 < √(3 : ℝ) := by positivity
  have cube : (1 - a / T) * √(a / T) ≤ 2 / (3 * √3) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hx0, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [mul_nonneg (sq_nonneg (1 / 3 - a / T)) (by linarith : (0 : ℝ) ≤ 4 / 3 - a / T)]
  have hroot : √(Real.pi * a) = √(Real.pi * T) * √(a / T) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  calc Y * σ * √(Real.pi * a) ≤ Y * (σy * (1 - a / T)) * √(Real.pi * a) := by gcongr
    _ = (1 - a / T) * √(a / T) * (Y * σy * √(Real.pi * T)) := by rw [hroot]; ring
    _ ≤ _ := by gcongr

/-- **F9 (the wall for which toughness does not matter).** The wall has the thickness `T`, the
proof stress `σy` and the toughness `Kmat`, and `f` is an assessment curve that is lowest at the
load ratio 1. If `T` is at most `27/(4π)·(f(1)·Kmat/(Y·σy))²`, the point of every crack lies on or
below the curve until the ligament yields, whatever the depth and the stress. The limit is exact: in
a thicker wall a crack through a third of the wall lies above the curve when its ligament yields. -/
theorem collapse_first_iff {Y σy Kmat T : ℝ} {f : ℝ → ℝ} (hY : 0 < Y) (hσy : 0 < σy)
    (hK : 0 < Kmat) (hT : 0 < T) (hf1 : 0 < f 1) (hf : ∀ x ∈ Icc 0 1, f 1 ≤ f x) :
    (∀ a σ, 0 ≤ a → a < T → 0 ≤ σ → σ ≤ σy * (1 - a / T) →
      Y * σ * √(Real.pi * a) / Kmat ≤ f (σ / (σy * (1 - a / T)))) ↔
      T ≤ 27 / (4 * Real.pi) * (f 1 * Kmat / (Y * σy)) ^ 2 := by
  have hπ := Real.pi_pos
  have r3 : 0 < √(3 : ℝ) := by positivity
  have r3' : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : 2 / (3 * √3) * (Y * σy * √(Real.pi * T)) ≤ f 1 * Kmat ↔
      T ≤ 27 / (4 * Real.pi) * (f 1 * Kmat / (Y * σy)) ^ 2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity)]
    have e1 : (2 / (3 * √3) * (Y * σy * √(Real.pi * T))) ^ 2
        = 4 * Real.pi / 27 * (Y * σy) ^ 2 * T := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, r3',
        Real.sq_sqrt (by positivity : 0 ≤ Real.pi * T)]
      ring
    have e2 : 27 / (4 * Real.pi) * (f 1 * Kmat / (Y * σy)) ^ 2
        = (f 1 * Kmat) ^ 2 / (4 * Real.pi / 27 * (Y * σy) ^ 2) := by
      field_simp
    rw [e1, e2, le_div_iff₀ (by positivity), mul_comm T]
  rw [← key]
  constructor
  · intro h
    have third := h (T / 3) (σy * (2 / 3)) (by positivity) (by linarith) (by positivity)
      (le_of_eq (by field_simp; norm_num))
    have one : σy * (2 / 3) / (σy * (1 - T / 3 / T)) = 1 := by field_simp; norm_num
    rw [one, div_le_iff₀ hK] at third
    have hroot : √(Real.pi * (T / 3)) = √(Real.pi * T) / √3 := by
      rw [← Real.sqrt_div' _ (by norm_num)]
      congr 1
      ring
    calc _ = Y * (σy * (2 / 3)) * √(Real.pi * (T / 3)) := by rw [hroot]; field_simp
      _ ≤ _ := third
  · intro h a σ ha haT hσ0 hσ
    have hpos : 0 < σy * (1 - a / T) := mul_pos hσy (sub_pos.2 ((div_lt_one hT).2 haT))
    rw [div_le_iff₀ hK]
    calc _ ≤ _ := intensity_below_collapse hY.le hσy.le ha hT haT.le hσ
      _ ≤ f 1 * Kmat := h
      _ ≤ _ := by gcongr; exact hf _ ⟨div_nonneg hσ0 hpos.le, (div_le_one hpos).2 hσ⟩

/-- **F10 (the same with a geometry factor that varies with depth).** The factor `Y(x)` depends on
the depth over the wall `x`, which lies in a range `S`. Let `m` be the greatest value of
`Y(x)·(1 − x)·√x` in that range. The ligament yields before the crack fractures, for every depth in
the range and every stress, exactly when

    T ≤ (f(1)·Kmat/(m·σy))²/π.

For a constant factor and all depths `m = 2·Y/(3·√3)`, at a third of the wall, which gives `F9`. -/
theorem collapse_first_iff_factor {Y f : ℝ → ℝ} {S : Set ℝ} {m σy Kmat T : ℝ}
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 1) (hm0 : 0 < m)
    (hm : IsGreatest ((fun x => Y x * ((1 - x) * √x)) '' S) m) (hY : ∀ x ∈ S, 0 ≤ Y x)
    (hσy : 0 < σy) (hK : 0 < Kmat) (hT : 0 < T) (hf1 : 0 < f 1) (hf : ∀ x ∈ Icc 0 1, f 1 ≤ f x) :
    (∀ x ∈ S, ∀ σ, 0 ≤ σ → σ ≤ σy * (1 - x) →
      Y x * σ * √(Real.pi * (x * T)) / Kmat ≤ f (σ / (σy * (1 - x)))) ↔
      T ≤ (f 1 * Kmat / (m * σy)) ^ 2 / Real.pi := by
  have hπ := Real.pi_pos
  have hroot : ∀ x : ℝ, 0 ≤ x → √(Real.pi * (x * T)) = √x * √(Real.pi * T) := fun x hx => by
    rw [← Real.sqrt_mul hx]
    congr 1
    ring
  have key : m * σy * √(Real.pi * T) ≤ f 1 * Kmat ↔
      T ≤ (f 1 * Kmat / (m * σy)) ^ 2 / Real.pi := by
    rw [le_div_iff₀ hπ, mul_comm T, ← Real.sqrt_le_left (by positivity),
      le_div_iff₀ (by positivity), mul_comm (m * σy)]
  rw [← key]
  constructor
  · intro h
    obtain ⟨x, hx, hxm⟩ := hm.1
    obtain ⟨x0, x1⟩ := hS x hx
    have hpos : 0 < σy * (1 - x) := mul_pos hσy (sub_pos.2 x1)
    have h1 := h x hx _ hpos.le le_rfl
    rw [div_self hpos.ne', div_le_iff₀ hK, hroot x x0] at h1
    calc m * σy * √(Real.pi * T) = Y x * (σy * (1 - x)) * (√x * √(Real.pi * T)) := by
          rw [← hxm]; ring
      _ ≤ _ := h1
  · intro h x hx σ hσ0 hσ
    obtain ⟨x0, x1⟩ := hS x hx
    have hpos : 0 < σy * (1 - x) := mul_pos hσy (sub_pos.2 x1)
    have hYx := hY x hx
    have h1 : Y x * ((1 - x) * √x) ≤ m := hm.2 (mem_image_of_mem _ hx)
    rw [div_le_iff₀ hK, hroot x x0]
    calc Y x * σ * (√x * √(Real.pi * T))
        ≤ Y x * (σy * (1 - x)) * (√x * √(Real.pi * T)) := by gcongr
      _ = Y x * ((1 - x) * √x) * (σy * √(Real.pi * T)) := by ring
      _ ≤ m * (σy * √(Real.pi * T)) := by gcongr
      _ ≤ f 1 * Kmat := by rwa [← mul_assoc]
      _ ≤ _ := by gcongr; exact hf _ ⟨div_nonneg hσ0 hpos.le, (div_le_one hpos).2 hσ⟩

/-- The assessment curve Option 1B of the SINTAP/FITNET procedure, up to a load ratio of 1. -/
noncomputable def optionCurve (μ L : ℝ) : ℝ :=
  (0.3 + 0.7 * Real.exp (-(μ * L ^ 6))) / √(1 + L ^ 2 / 2)

/-- The curve does not rise with the load ratio, as `F4`, `F9` and `F10` ask. -/
theorem optionCurve_antitoneOn {μ : ℝ} (hμ : 0 ≤ μ) : AntitoneOn (optionCurve μ) (Ici 0) := by
  intro x hx y hy hxy
  have hx : 0 ≤ x := hx
  unfold optionCurve
  gcongr

/-- Geometry factor of the deepest point of a surface crack in a tube under uniform stress, against
the depth over the wall. The crack is ten times as long as it is deep, and the radius of the tube is
ten times its wall. The four values are those of the workbook of Zerbst, Schödel, Webster and
Ainsworth (2007), Table 5.1, with straight lines between them. -/
noncomputable def tubeFactor (x : ℝ) : ℝ :=
  if x ≤ 0.2 then 1.053 + (1.062 - 1.053) / 0.2 * x
  else if x ≤ 0.5 then 1.062 + (1.359 - 1.062) / 0.3 * (x - 0.2)
  else 1.359 + (1.783 - 1.359) / 0.3 * (x - 0.5)

theorem tubeFactor_continuous : Continuous tubeFactor := by
  unfold tubeFactor
  refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) fun x hx => ?_) (by fun_prop) (by fun_prop) fun x hx => ?_
  · subst hx; norm_num
  · subst hx; norm_num

/-- The greatest value of `Y(x)·(1 − x)·√x` for the tube, over depths up to 0.8 of the wall. -/
theorem tubeFactor_greatest :
    ∃ m, IsGreatest ((fun x => tubeFactor x * ((1 - x) * √x)) '' Icc 0 0.8) m ∧
      0.4832 < m ∧ m < 0.4834 := by
  have hc : ContinuousOn (fun x => tubeFactor x * ((1 - x) * √x)) (Icc 0 0.8) :=
    (tubeFactor_continuous.mul (by fun_prop)).continuousOn
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hc
  refine ⟨_, ⟨mem_image_of_mem _ hx, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  · -- the value at 0.4577 of the wall
    refine lt_of_lt_of_le ?_ (hmax (show (0.4577 : ℝ) ∈ Icc 0 0.8 by constructor <;> norm_num))
    have hr : (0.6765 : ℝ) ≤ √0.4577 := Real.le_sqrt_of_sq_le (by norm_num)
    have hY : tubeFactor 0.4577 = 1.317123 := by unfold tubeFactor; norm_num
    simp only [hY]
    nlinarith
  · -- the square root is at most its tangent at 0.6765²
    have hs : √x ≤ (x + 0.6765 ^ 2) / (2 * 0.6765) := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [sq_nonneg (√x - 0.6765), Real.sq_sqrt hx.1]
    have hY : 0 ≤ tubeFactor x := by
      have := hx.1
      unfold tubeFactor
      split_ifs with h1 h2 <;> nlinarith
    have h1x : 0 ≤ 1 - x := by linarith [hx.2, (by norm_num : (0.8 : ℝ) ≤ 1)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h1x) hY) ?_
    obtain ⟨x0, x8⟩ := hx
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by norm_num)]
    unfold tubeFactor
    split_ifs with h1 h2
    · nlinarith [mul_nonneg x0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg x0 x0) (sub_nonneg.2 h1)]
    · nlinarith [mul_nonneg x0 (sq_nonneg (x - 0.4577)), sq_nonneg (x - 0.4577)]
    · have h2 : 0.5 ≤ x := (not_le.1 h2).le
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (x - 0.5137)), sq_nonneg (x - 0.5137)]

/-- **F11 (the limit for tubes of Type 316H, as a number).** Take a surface crack in a tube with the
geometry factor of `tubeFactor`, up to 0.8 of the wall, and the curve `optionCurve`. For Type 316H
at 550 °C the modulus is 146 GPa, Poisson's ratio 0.3, the proof stress 189 MPa and so the
constant of the curve 0.6. Then there is one number `k` between 1.90 and 1.92 with this property: in
a wall of `T` mm of a steel with toughness `J` in kJ/m², the ligament yields before the crack
fractures, for every depth and every stress, exactly when `T ≤ k·J`. -/
theorem tube_wall_limit : ∃ k : ℝ, 1.90 < k ∧ k < 1.92 ∧ ∀ J T : ℝ, 0 < J → 0 < T →
    ((∀ x ∈ Icc (0 : ℝ) 0.8, ∀ σ, 0 ≤ σ → σ ≤ 189 * (1 - x) →
      tubeFactor x * σ * √(Real.pi * (x * (T / 1000))) / √(146000 * (J / 1000) / (1 - 0.3 ^ 2))
        ≤ optionCurve 0.6 (σ / (189 * (1 - x)))) ↔ T ≤ k * J) := by
  obtain ⟨m, hm, m1, m2⟩ := tubeFactor_greatest
  have hπ := Real.pi_pos
  have hm0 : 0 < m := lt_trans (by norm_num) m1
  -- the curve at 1
  have e1 : (0.54881 : ℝ) < Real.exp (-0.6) := by
    have := Real.exp_bound (x := -0.6) (by norm_num [abs_le]) (n := 9) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at this
    linarith [this.1]
  have e2 : Real.exp (-0.6) < (0.54882 : ℝ) := by
    have := Real.exp_bound (x := -0.6) (by norm_num [abs_le]) (n := 9) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at this
    linarith [this.2]
  set c := 0.3 + 0.7 * Real.exp (-0.6) with hc
  have hf1 : optionCurve 0.6 1 = c / √(3 / 2) := by unfold optionCurve; norm_num [hc]
  have hc0 : 0 < c := by positivity
  have hf0 : 0 < optionCurve 0.6 1 := by rw [hf1]; positivity
  have hfsq : optionCurve 0.6 1 ^ 2 = c ^ 2 / (3 / 2) := by
    rw [hf1, div_pow, Real.sq_sqrt (by norm_num)]
  have hden : 0 < 0.91 * 189 ^ 2 * Real.pi * m ^ 2 * (3 / 2) := by positivity
  have hcsq1 : (0.684167 : ℝ) ^ 2 < c ^ 2 := by gcongr; rw [hc]; linarith
  have hcsq2 : c ^ 2 < (0.684174 : ℝ) ^ 2 := by gcongr; rw [hc]; linarith
  have hmsq1 : (0.4832 : ℝ) ^ 2 < m ^ 2 := by gcongr
  have hmsq2 : m ^ 2 < (0.4834 : ℝ) ^ 2 := by gcongr
  have p1 : (3.1415 * 0.4832 ^ 2 : ℝ) < Real.pi * m ^ 2 :=
    mul_lt_mul Real.pi_gt_d4 hmsq1.le (by norm_num) hπ.le
  have p2 : Real.pi * m ^ 2 < (3.1416 * 0.4834 ^ 2 : ℝ) :=
    mul_lt_mul Real.pi_lt_d4 hmsq2.le (by positivity) (by norm_num)
  refine ⟨146000 * c ^ 2 / (0.91 * 189 ^ 2 * Real.pi * m ^ 2 * (3 / 2)), ?_, ?_,
    fun J T hJ hT => ?_⟩
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith
  · have hY : ∀ x ∈ Icc (0 : ℝ) 0.8, 0 ≤ tubeFactor x := by
      intro x hx
      have := hx.1
      unfold tubeFactor
      split_ifs with h1 h2 <;> nlinarith
    have hS : ∀ x ∈ Icc (0 : ℝ) 0.8, 0 ≤ x ∧ x < 1 := fun x hx =>
      ⟨hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
    have hKm : 0 < √(146000 * (J / 1000) / (1 - 0.3 ^ 2)) :=
      Real.sqrt_pos.2 (div_pos (by positivity) (by norm_num))
    rw [collapse_first_iff_factor (f := optionCurve 0.6) hS hm0 hm hY (by norm_num) hKm
      (by positivity) hf0 fun x hx => optionCurve_antitoneOn (by norm_num) hx.1 zero_le_one hx.2]
    rw [div_pow, mul_pow, hfsq, Real.sq_sqrt (div_pos (by positivity) (by norm_num)).le,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    refine iff_of_eq (congrArg (T ≤ ·) ?_)
    field_simp
    norm_num

/-- **F12 (weights that rise towards the tip).** `F1` asks for a weight that lies below its mean
near the mouth of the crack and above it near the tip. Every weight that does not fall from the
mouth to the tip meets this, whatever the mean is. -/
theorem rising_weight_crosses_mean {w : ℝ → ℝ} {a : ℝ} (m : ℝ) (ha : 0 < a)
    (hw : MonotoneOn w (Ioo 0 a)) :
    ∃ c ∈ Icc 0 a, (∀ x ∈ Ioo 0 c, w x ≤ m) ∧ ∀ x ∈ Ioo c a, m ≤ w x := by
  set S : Set ℝ := {x | x ∈ Ioo 0 a ∧ w x ≤ m} with hS
  have hb : BddAbove S := ⟨a, fun x hx => hx.1.2.le⟩
  rcases S.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · refine ⟨0, ⟨le_rfl, ha.le⟩, fun x hx => absurd hx.1 hx.2.not_gt, fun x hx => ?_⟩
    by_contra hlt
    have : x ∈ S := ⟨hx, (not_le.1 hlt).le⟩
    rw [h] at this
    exact this
  · have h0 : 0 < sSup S := hz.1.1.trans_le (le_csSup hb hz)
    have h1 : sSup S ≤ a := csSup_le ⟨z, hz⟩ fun x hx => hx.1.2.le
    refine ⟨sSup S, ⟨h0.le, h1⟩, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨z, hz⟩ hx.2
      exact (hw ⟨hx.1, hx.2.trans_le h1⟩ hy.1 hxy.le).trans hy.2
    · by_contra hlt
      have : x ∈ S := ⟨⟨h0.trans hx.1, hx.2⟩, (not_le.1 hlt).le⟩
      exact absurd (le_csSup hb this) (not_le.2 hx.1)

/-- **F13 (a crack round a tube).** A thin tube under a load that is the same all round deflects
like a beam on an elastic foundation: the fourth derivative of the deflection `w` is `−4·β⁴·w`,
with `β⁴ = 3·(1 − ν²)/(R·T)²`. A crack round the tube loads the wall beside it with a moment and
no shear. The solution that dies away from the crack is `w = c·e^(−β·x)·(cos β·x − sin β·x)`. The
wall turns at the crack by its curvature there times `1/β`, as a strip of the length `1/β` does
that is held straight at its far end. -/
theorem ring_crack_length {β : ℝ} (c : ℝ) (hβ : 0 < β) :
    ∃ w₁ w₂ w₃ : ℝ → ℝ,
      (∀ x, HasDerivAt
        (fun x => c * (Real.exp (-(β * x)) * (Real.cos (β * x) - Real.sin (β * x)))) (w₁ x) x) ∧
      (∀ x, HasDerivAt w₁ (w₂ x) x) ∧ (∀ x, HasDerivAt w₂ (w₃ x) x) ∧
      (∀ x, HasDerivAt w₃
        (-(4 * β ^ 4) * (c * (Real.exp (-(β * x)) * (Real.cos (β * x) - Real.sin (β * x))))) x) ∧
      w₃ 0 = 0 ∧ -w₁ 0 = w₂ 0 * (1 / β) := by
  have he : ∀ x, HasDerivAt (fun x => Real.exp (-(β * x))) (Real.exp (-(β * x)) * -β) x :=
    fun x => by simpa using ((hasDerivAt_id x).const_mul β).neg.exp
  have hc : ∀ x, HasDerivAt (fun x => Real.cos (β * x)) (-Real.sin (β * x) * β) x :=
    fun x => by simpa using ((hasDerivAt_id x).const_mul β).cos
  have hs : ∀ x, HasDerivAt (fun x => Real.sin (β * x)) (Real.cos (β * x) * β) x :=
    fun x => by simpa using ((hasDerivAt_id x).const_mul β).sin
  refine ⟨fun x => -(2 * β * c) * (Real.exp (-(β * x)) * Real.cos (β * x)),
    fun x => 2 * β ^ 2 * c * (Real.exp (-(β * x)) * (Real.cos (β * x) + Real.sin (β * x))),
    fun x => -(4 * β ^ 3 * c) * (Real.exp (-(β * x)) * Real.sin (β * x)),
    fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, by simp, ?_⟩
  · exact (((he x).mul ((hc x).sub (hs x))).const_mul c).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  · exact (((he x).mul (hc x)).const_mul _).congr_deriv (by ring)
  · exact (((he x).mul ((hc x).add (hs x))).const_mul _).congr_deriv
      (by simp only [Pi.add_apply]; ring)
  · exact (((he x).mul (hs x)).const_mul _).congr_deriv (by ring)
  · simp
    field_simp

/-- **F13a (the length in terms of the tube).** The tube has the mean radius `r`, the wall `T`, the
modulus `E` and Poisson's ratio `ν`. A deflection `w` of the wall stretches the tube and is pushed
back by the pressure `E·T·w/r²`, and the wall has the stiffness `E·T³/(12·(1 − ν²))` in bending. Let
the deflection, its slope, the moment and the shear die away from the crack, and let there be no
shear at the crack. Then the wall turns at the crack by its curvature times the length
`√(r·T)/(3·(1 − ν²))^(1/4)`. `F13` gives such a deflection. -/
theorem ring_crack_length_tube {r T E ν : ℝ} {w w₁ w₂ w₃ w₄ : ℝ → ℝ} (hr : 0 < r) (hT : 0 < T)
    (hE : 0 < E) (hν : ν ^ 2 < 1) (h1 : ∀ x, 0 < x → HasDerivAt w (w₁ x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt w₁ (w₂ x) x) (h3 : ∀ x, 0 < x → HasDerivAt w₂ (w₃ x) x)
    (h4 : ∀ x, 0 < x → HasDerivAt w₃ (w₄ x) x) (hc : ContinuousOn w (Ici 0))
    (hc1 : ContinuousOn w₁ (Ici 0)) (hc2 : ContinuousOn w₂ (Ici 0)) (hc3 : ContinuousOn w₃ (Ici 0))
    (hb : ∀ x, 0 < x → E * T ^ 3 / (12 * (1 - ν ^ 2)) * w₄ x = -(E * T * w x / r ^ 2))
    (t0 : Filter.Tendsto w Filter.atTop (nhds 0)) (t1 : Filter.Tendsto w₁ Filter.atTop (nhds 0))
    (t2 : Filter.Tendsto w₂ Filter.atTop (nhds 0)) (t3 : Filter.Tendsto w₃ Filter.atTop (nhds 0))
    (h0 : w₃ 0 = 0) : -w₁ 0 = w₂ 0 * (√(r * T) / (3 * (1 - ν ^ 2)) ^ (1 / 4 : ℝ)) := by
  have hrT : 0 < √(r * T) := Real.sqrt_pos.2 (mul_pos hr hT)
  have hk : 0 < 3 * (1 - ν ^ 2) := by linarith
  have hkr : 0 < (3 * (1 - ν ^ 2)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hk _
  set β := (3 * (1 - ν ^ 2)) ^ (1 / 4 : ℝ) / √(r * T) with hβ
  have hβ0 : 0 < β := div_pos hkr hrT
  have hβ4 : β ^ 4 = 3 * (1 - ν ^ 2) / (r * T) ^ 2 := by
    rw [hβ, div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk.le,
      show √(r * T) ^ 4 = (√(r * T) ^ 2) ^ 2 by ring, Real.sq_sqrt (mul_pos hr hT).le]
    norm_num
  have h4' : ∀ x, 0 < x → w₄ x = -(4 * β ^ 4) * w x := fun x hx => by
    have h := hb x hx
    have : 1 - ν ^ 2 ≠ 0 := by linarith
    rw [hβ4]
    field_simp at h ⊢
    linarith
  -- `P` and `Q` are the parts of `w` that grow with `x`: `P² + Q²` rises, and dies away
  set P : ℝ → ℝ := fun x => w₃ x + β * w₂ x - 2 * β ^ 3 * w x with hP
  set Q : ℝ → ℝ := fun x => β * w₂ x + 2 * β ^ 2 * w₁ x + 2 * β ^ 3 * w x with hQ
  have hmono : MonotoneOn (fun x => P x ^ 2 + Q x ^ 2) (Ici 0) := by
    have hPc : ContinuousOn P (Ici 0) := (hc3.add (hc2.const_mul β)).sub (hc.const_mul (2 * β ^ 3))
    have hQc : ContinuousOn Q (Ici 0) :=
      ((hc2.const_mul β).add (hc1.const_mul (2 * β ^ 2))).add (hc.const_mul (2 * β ^ 3))
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun s => 2 * β * (P s ^ 2 + Q s ^ 2)) ((hPc.pow 2).add (hQc.pow 2)) (fun s hs => ?_)
      (fun s _ => by positivity)
    rw [interior_Ici] at hs
    have hs0 : 0 < s := hs
    have dP := ((h4 s hs0).add ((h3 s hs0).const_mul β)).sub ((h1 s hs0).const_mul (2 * β ^ 3))
    have dQ := (((h3 s hs0).const_mul β).add ((h2 s hs0).const_mul (2 * β ^ 2))).add
      ((h1 s hs0).const_mul (2 * β ^ 3))
    refine (((dP.pow 2).add (dQ.pow 2)).congr_deriv ?_).hasDerivWithinAt
    simp only [hP, hQ, h4' s hs0, Pi.add_apply, Pi.sub_apply]
    push_cast
    ring
  have hlim : Filter.Tendsto (fun x => P x ^ 2 + Q x ^ 2) Filter.atTop (nhds 0) := by
    have tP := (t3.add (t2.const_mul β)).sub (t0.const_mul (2 * β ^ 3))
    have tQ := ((t2.const_mul β).add (t1.const_mul (2 * β ^ 2))).add (t0.const_mul (2 * β ^ 3))
    simpa using (tP.pow 2).add (tQ.pow 2)
  have hzero : P 0 ^ 2 + Q 0 ^ 2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  have p0 : P 0 = 0 := by nlinarith [sq_nonneg (P 0), sq_nonneg (Q 0)]
  have q0 : Q 0 = 0 := by nlinarith [sq_nonneg (P 0), sq_nonneg (Q 0)]
  simp only [hP, h0] at p0
  simp only [hQ] at q0
  have hsum : 2 * β * (w₂ 0 + β * w₁ 0) = 0 := by linear_combination p0 + q0
  have : w₂ 0 + β * w₁ 0 = 0 := (mul_eq_zero.1 hsum).resolve_left (by positivity)
  rw [show √(r * T) / (3 * (1 - ν ^ 2)) ^ (1 / 4 : ℝ) = 1 / β by rw [hβ, one_div_div]]
  field_simp
  linarith

/-- **F14 (a crack along a tube).** A crack along the whole tube loads the cross-section, a ring of
radius `R`, with a moment `M` at the crack and with a hoop force. At the angle `θ` from the crack
the moment is `M + N·(1 − cos θ)`. The force does no work when the crack only turns the wall, which
fixes `N`. Half of the ring then turns by `π·R/3` times the curvature at the crack, as a strip of
the length `π·R/3` does that is held straight at its far end. -/
theorem length_crack_ring {M N : ℝ}
    (h : ∫ θ in (0 : ℝ)..Real.pi, (M + N * (1 - Real.cos θ)) * (1 - Real.cos θ) = 0) :
    ∫ θ in (0 : ℝ)..Real.pi, (M + N * (1 - Real.cos θ)) = Real.pi / 3 * M := by
  have i1 : ∫ θ in (0 : ℝ)..Real.pi, (M + N * (1 - Real.cos θ)) = (M + N) * Real.pi := by
    have e : ∀ θ, M + N * (1 - Real.cos θ) = (M + N) - N * Real.cos θ := fun θ => by ring
    simp only [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos]
    simp [mul_comm]
  have i2 : ∫ θ in (0 : ℝ)..Real.pi, (M + N * (1 - Real.cos θ)) * (1 - Real.cos θ)
      = (M + 3 / 2 * N) * Real.pi := by
    have e : ∀ θ, (M + N * (1 - Real.cos θ)) * (1 - Real.cos θ)
        = (M + N) - (M + 2 * N) * Real.cos θ + N * Real.cos θ ^ 2 := fun θ => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
    simp
    ring
  rw [i2] at h
  have hN : M + 3 / 2 * N = 0 := (mul_eq_zero.1 h).resolve_right Real.pi_ne_zero
  rw [i1, show N = -(2 / 3) * M by linarith]
  ring

/-- **F14a (the length in terms of the tube).** The curvature is the moment over the stiffness `B`
of the wall, and a step `dθ` of the ring of mean radius `r` has the length `r·dθ`. Half of the ring
turns by the curvature `M/B` at the crack times the length `π·r/3`. -/
theorem length_crack_ring_tube {M N B r : ℝ}
    (h : ∫ θ in (0 : ℝ)..Real.pi, (M + N * (1 - Real.cos θ)) * (1 - Real.cos θ) = 0) :
    ∫ θ in (0 : ℝ)..Real.pi, (M + N * (1 - Real.cos θ)) / B * r = M / B * (Real.pi * r / 3) := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, length_crack_ring h]
  ring

end Part6
