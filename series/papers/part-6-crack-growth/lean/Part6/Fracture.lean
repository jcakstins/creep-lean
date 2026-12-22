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
* `F7`: how much of the life lies beyond a given depth.
* `F8`: the toughness that is needed for a wall to fail by collapse.

Status: every statement here is **proved** (no `sorry`).
* `F9`: the wall thickness up to which the toughness does not matter.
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

/-- **F2 (the layer as extra depth).** Let the stress on the crack be the bulk stress `σ` plus an
extra stress `s` near the surface that does not rise with depth, and let `V ≥ 0` be the factor
on the intensity of the extra stress. With `δ = V·∫ s / σ`, the stress intensity factor is at
most `1 + δ/a` times that of the bulk stress alone. For a crack with `K = Y·σ·√(π·a)` this is the
stress intensity factor of the bulk stress at the depth `(a + δ)²/a`. -/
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

/-- **F4 (an assessment with bulk properties is safe).** Take the crack, the weight function and
the extra stress of `F2`, a yield stress that is nowhere below its bulk value `σy` on the
ligament, and any failure assessment curve `f` that does not rise. If the point found with the
bulk stress at the depth `(a + δ)²/a` and with the bulk limit load lies under the curve, so does
the point found with the layer. -/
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
at or below the stress intensity factor at the edge until the depth is `(M − 1)²·t`. -/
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

/-- **F7 (the share of life beyond a depth).** Let the growth function not fall with depth, and
let it rise no faster than in proportion to depth. This covers a single crack, a crack in a row,
and all between them, for every growth exponent up to 1. Of the growth load that takes the crack
from `a₀` to `a₂`, the share spent beyond `a₁` lies between the ratio of the logarithms and the
ratio of the lengths. -/
theorem share_of_life {g : ℝ → ℝ} {a₀ a₁ a₂ : ℝ} (h0 : 0 < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hg : ContinuousOn g (Icc a₀ a₂)) (hpos : ∀ x ∈ Icc a₀ a₂, 0 < g x)
    (hmono : MonotoneOn g (Icc a₀ a₂)) (hanti : AntitoneOn (fun x => g x / x) (Icc a₀ a₂)) :
    Real.log (a₂ / a₁) / Real.log (a₂ / a₀) ≤ resistance g a₁ a₂ / resistance g a₀ a₂ ∧
      resistance g a₁ a₂ / resistance g a₀ a₂ ≤ (a₂ - a₁) / (a₂ - a₀) := by
  have m0 : a₀ ∈ Icc a₀ a₂ := ⟨le_rfl, (h01.trans h12).le⟩
  have m1 : a₁ ∈ Icc a₀ a₂ := ⟨h01.le, h12.le⟩
  have m2 : a₂ ∈ Icc a₀ a₂ := ⟨(h01.trans h12).le, le_rfl⟩
  have p1 : 0 < a₁ := h0.trans h01
  have p2 : 0 < a₂ := p1.trans h12
  have g1 := hpos a₁ m1
  have iA := intervalIntegrable_inv hg hpos m0 m1
  have iB := intervalIntegrable_inv hg hpos m1 m2
  have hsum : resistance g a₀ a₂ = resistance g a₀ a₁ + resistance g a₁ a₂ :=
    (integral_add_adjacent_intervals iA iB).symm
  -- above and below `a₁`, `1/g` is compared with its value there
  have A1 : (a₁ - a₀) * (g a₁)⁻¹ ≤ resistance g a₀ a₁ := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine integral_mono_on h01.le intervalIntegrable_const iA fun x hx => ?_
    have hx2 : x ∈ Icc a₀ a₂ := ⟨hx.1, hx.2.trans h12.le⟩
    exact inv_anti₀ (hpos x hx2) (hmono hx2 m1 hx.2)
  have B1 : resistance g a₁ a₂ ≤ (a₂ - a₁) * (g a₁)⁻¹ := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine integral_mono_on h12.le iB intervalIntegrable_const fun x hx => ?_
    exact inv_anti₀ g1 (hmono m1 ⟨h01.le.trans hx.1, hx.2⟩ hx.1)
  -- and `x/g` with its value there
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
  have hgi : 0 < (g a₁)⁻¹ := inv_pos.2 g1
  have hA : 0 < resistance g a₀ a₁ := (mul_pos (sub_pos.2 h01) hgi).trans_le A1
  have hk : 0 < a₁ / g a₁ := div_pos p1 g1
  have hB : 0 < resistance g a₁ a₂ := (mul_pos hk L2).trans_le B2
  rw [hsum, hlog]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left A2 L2.le
    have h2 := mul_le_mul_of_nonneg_left B2 L1.le
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (sub_pos.2 (h01.trans h12))]
    have h1 := mul_le_mul_of_nonneg_left A1 (sub_pos.2 h12).le
    have h2 := mul_le_mul_of_nonneg_left B1 (sub_pos.2 h01).le
    nlinarith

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
load ratio 1. If `T` is at most `27/(4π)·(f(1)·Kmat/(Y·σy))²`, the point of every crack lies on or below the
curve until the ligament yields, whatever the depth and the stress. The limit is exact: in a thicker
wall a crack through a third of the wall fractures no later than the ligament yields. -/
theorem collapse_first_iff {Y σy Kmat T : ℝ} {f : ℝ → ℝ} (hY : 0 < Y) (hσy : 0 < σy)
    (hK : 0 < Kmat) (hT : 0 < T) (hf1 : 0 < f 1) (hf : ∀ x ≤ 1, f 1 ≤ f x) :
    (∀ a σ, 0 ≤ a → a < T → σ ≤ σy * (1 - a / T) →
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
    have third := h (T / 3) (σy * (2 / 3)) (by positivity) (by linarith)
      (le_of_eq (by field_simp; norm_num))
    have one : σy * (2 / 3) / (σy * (1 - T / 3 / T)) = 1 := by field_simp; norm_num
    rw [one, div_le_iff₀ hK] at third
    have hroot : √(Real.pi * (T / 3)) = √(Real.pi * T) / √3 := by
      rw [← Real.sqrt_div' _ (by norm_num)]
      congr 1
      ring
    calc _ = Y * (σy * (2 / 3)) * √(Real.pi * (T / 3)) := by rw [hroot]; field_simp
      _ ≤ _ := third
  · intro h a σ ha haT hσ
    have hpos : 0 < σy * (1 - a / T) := mul_pos hσy (sub_pos.2 ((div_lt_one hT).2 haT))
    rw [div_le_iff₀ hK]
    calc _ ≤ _ := intensity_below_collapse hY.le hσy.le ha hT haT.le hσ
      _ ≤ f 1 * Kmat := h
      _ ≤ _ := by gcongr; exact hf _ ((div_le_one hpos).2 hσ)

end Part6
