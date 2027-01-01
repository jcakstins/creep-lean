module

public import Mathlib

/-!
# Energy balance at a growing crack tip: single steps and explicit fields

The theorems T1, T2 and T3 are in `crack-tip-energy/CrackTipEnergy.lean`. This file proves what the
textbook derives besides: the energy balance between two circles in anti-plane shear and in the plane, the single steps of the
proof of T1 with their constants, the crack-type field with its exact flux, the fields that show which conditions
the theorems need (a strip of high stress for T1, the elastic crack in the opening mode for T3), and the weighted mean of T3. The definitions of the fields are those of `CrackTipEnergy.lean`, written again here.

The tip lies at the origin, the crack on `y = 0`, `x < 0`, and the crack grows towards positive `x` with the speed `v`.
`G` is the shear modulus, `A` and `n` are the constant and the exponent of the creep law.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace CrackTipNotes

variable {A v n R G : ℝ} {τ c : ℂ → ℂ} {T : ℝ → ℝ}

/-! ## Definitions, as in `crack-tip-energy/CrackTipEnergy.lean` -/

/-- Envelope of finite dissipation: condition 3 of T1. -/
structure IsEnvelope (n R : ℝ) (τ : ℂ → ℂ) (T : ℝ → ℝ) : Prop where
  anti : AntitoneOn T (Ioc 0 R)
  bound : ∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ R → ‖τ z‖ ≤ T ‖z‖
  finite : IntervalIntegrable (fun r => T r ^ (n + 1) * r) volume 0 R

/-- Steady power-law creep with a bounded creep strain at the entry: conditions 1 and 2 of T1. -/
structure IsSteadyCreep (A v n R : ℝ) (τ c : ℂ → ℂ) : Prop where
  flow : ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 →
    HasDerivAt (fun s : ℝ => c ⟨s, y⟩) (-((A / v * ‖τ ⟨x, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, y⟩)) x
  entry : ∃ c₀ : ℝ, ∀ y : ℝ, y ≠ 0 → |y| ≤ R → ‖c ⟨√(R ^ 2 - y ^ 2), y⟩‖ ≤ c₀

/-- The point at the distance `r` from the tip, in the direction `θ`. -/
noncomputable def point (r θ : ℝ) : ℂ := ⟨r * cos θ, r * sin θ⟩

/-- Energy flux through the circle of radius `r`, per unit angle. `G` is the shear modulus. -/
noncomputable def fluxDensity (G : ℝ) (τ c : ℂ → ℂ) (r θ : ℝ) : ℝ :=
  (‖τ (point r θ)‖ ^ 2 / (2 * G) * cos θ
    - ((τ (point r θ)).re * cos θ + (τ (point r θ)).im * sin θ)
      * ((τ (point r θ)).re / G + (c (point r θ)).re)) * r

/-- Energy flux `Φ(r)` towards the tip, per unit area of new crack. -/
noncomputable def energyFlux (G : ℝ) (τ c : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (-π)..π, fluxDensity G τ c r θ

theorem norm_point {r θ : ℝ} (hr : 0 ≤ r) : ‖point r θ‖ = r := by
  have : ‖point r θ‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, point, Complex.normSq_mk]; nlinarith [sin_sq_add_cos_sq θ]
  exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 this

theorem point_measurable (r : ℝ) : Measurable (point r) :=
  Complex.equivRealProdCLM.symm.continuous.measurable.comp
    (by fun_prop : Measurable fun θ : ℝ => (r * cos θ, r * sin θ))

theorem abs_normal_le (w : ℂ) (θ : ℝ) : |w.re * cos θ + w.im * sin θ| ≤ ‖w‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg w)
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (w.re * sin θ - w.im * cos θ), sin_sq_add_cos_sq θ]

/-! ## The steps of the proof of T1, with their constants -/

/-- Condition 3 for a stress that is a power of the distance: `k·r^(-s)` has finite dissipation exactly
for `s < 2/(n+1)`. -/
theorem dissipation_iff {k s : ℝ} (hk : 0 < k) (hn : 0 < n + 1) (hR : 0 < R) :
    IntervalIntegrable (fun r => (k * r ^ (-s)) ^ (n + 1) * r) volume 0 R ↔ s < 2 / (n + 1) := by
  have e : ∀ r ∈ Ioo 0 R, (k * r ^ (-s)) ^ (n + 1) * r = k ^ (n + 1) * r ^ (1 - (n + 1) * s) := by
    intro r hr
    rw [mul_rpow hk.le (rpow_nonneg hr.1.le _), ← rpow_mul hr.1.le, mul_assoc, ← rpow_add_one hr.1.ne']
    ring_nf
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le, integrableOn_congr_fun e measurableSet_Ioo]
  have : IntegrableOn (fun r : ℝ => k ^ (n + 1) * r ^ (1 - (n + 1) * s)) (Ioo 0 R) ↔
      IntegrableOn (fun r : ℝ => r ^ (1 - (n + 1) * s)) (Ioo 0 R) :=
    integrable_const_mul_iff (isUnit_iff_ne_zero.2 (rpow_pos_of_pos hk _).ne') _
  rw [this, intervalIntegral.integrableOn_Ioo_rpow_iff hR, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

/-- The elastic field of a crack, `k·r^(-1/2)`, has finite dissipation exactly for `n < 3`. -/
theorem dissipation_crack_iff {k : ℝ} (hk : 0 < k) (hn : 0 < n + 1) (hR : 0 < R) :
    IntervalIntegrable (fun r => (k * r ^ (-(1 / 2) : ℝ)) ^ (n + 1) * r) volume 0 R ↔ n < 3 := by
  rw [dissipation_iff hk hn hR, lt_div_iff₀ hn]; constructor <;> intro h <;> linarith

/-- Step 1: the value of the envelope at `r`, from its integral up to `r`. -/
theorem stress_le (hT : AntitoneOn T (Ioc 0 R)) (h0 : ∀ r ∈ Ioc 0 R, 0 ≤ T r) (hn : 0 < n + 1)
    (hi : IntervalIntegrable (fun s => T s ^ (n + 1) * s) volume 0 R) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    T r ^ (n + 1) * r ^ 2 ≤ 4 * ∫ s in (0 : ℝ)..r, T s ^ (n + 1) * s := by
  have hr0 := hr.1
  have sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R → IntervalIntegrable (fun s => T s ^ (n + 1) * s) volume a b :=
    fun ha hab hb => hi.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc ha hb)
  have h1 : ∫ _ in (r / 2)..r, T r ^ (n + 1) * (r / 2) ≤ ∫ s in (r / 2)..r, T s ^ (n + 1) * s := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (sub (by linarith) (by linarith) hr.2) fun s hs => ?_
    have hs0 : 0 < s := by linarith [hs.1]
    have hsR : s ∈ Ioc 0 R := ⟨hs0, hs.2.trans hr.2⟩
    have := hT hsR hr hs.2
    exact mul_le_mul (rpow_le_rpow (h0 r hr) this hn.le) hs.1 (by linarith) (rpow_nonneg (h0 s hsR) _)
  have h2 : 0 ≤ ∫ s in (0 : ℝ)..(r / 2), T s ^ (n + 1) * s :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs => by
      rcases hs.1.eq_or_lt with h | h
      · simp [← h]
      · exact mul_nonneg (rpow_nonneg (h0 s ⟨h, by linarith [hs.2, hr.2]⟩) _) h.le
  have h3 := intervalIntegral.integral_add_adjacent_intervals (sub le_rfl (by linarith : (0 : ℝ) ≤ r / 2) (by linarith [hr.2]))
    (sub (by linarith) (by linarith : r / 2 ≤ r) hr.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  nlinarith

/-- Step 3: the distance from the tip is at least half of `|s| + |y|`. -/
theorem half_sum_le (s y : ℝ) : (|s| + |y|) / 2 ≤ √(s ^ 2 + y ^ 2) := by
  refine le_sqrt_of_sq_le ?_
  nlinarith [sq_abs s, sq_abs y, abs_nonneg s, abs_nonneg y, sq_nonneg (|s| - |y|)]

theorem integrable_abs_comp {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) : Integrable fun x : ℝ => f |x| := by
  have h1 : IntegrableOn (fun x : ℝ => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have h2 : IntegrableOn (fun x : ℝ => f |x|) (Iio 0) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x : ℝ => f |x|) (s := Ioi 0)
    have h3 := this.2 h1
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 by ext; simp] at h3
    exact h3.congr_fun (fun x _ => by simp) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_Iic_iff_integrableOn_Iio).2 h2).union h1

theorem half_line {q a : ℝ} (hq : 1 < q) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => (s + a) ^ (-q)) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), (s + a) ^ (-q) = a ^ (1 - q) / (q - 1) := by
  have hp := measurePreserving_add_right (volume : Measure ℝ) a
  have he : MeasurableEmbedding fun s : ℝ => s + a := measurableEmbedding_addRight a
  have hs : (fun s : ℝ => s + a) ⁻¹' Ioi a = Ioi 0 := by ext; simp
  have h := hp.integrableOn_comp_preimage he (f := fun s : ℝ => s ^ (-q)) (s := Ioi a)
  have h1 := hp.setIntegral_preimage_emb he (fun s : ℝ => s ^ (-q)) (Ioi a)
  rw [hs] at h h1
  refine ⟨h.2 (integrableOn_Ioi_rpow_of_lt (by linarith) ha),
    h1.trans ((integral_Ioi_rpow_of_lt (by linarith) ha).trans ?_)⟩
  rw [show -q + 1 = 1 - q by ring, ← neg_sub q 1, neg_div_neg_eq]

/-- Step 3: the integral over the whole material line, with its value. -/
theorem line_integral {q y : ℝ} (hq : 1 < q) (hy : y ≠ 0) :
    Integrable (fun s : ℝ => (|s| + |y|) ^ (-q)) ∧
    ∫ s : ℝ, (|s| + |y|) ^ (-q) = 2 / (q - 1) * |y| ^ (1 - q) := by
  obtain ⟨hi, hv⟩ := half_line hq (abs_pos.2 hy)
  have h3 : ∫ s : ℝ, (|s| + |y|) ^ (-q) = 2 * ∫ s in Ioi (0 : ℝ), (s + |y|) ^ (-q) :=
    integral_comp_abs (f := fun s : ℝ => (s + |y|) ^ (-q))
  refine ⟨integrable_abs_comp (f := fun s : ℝ => (s + |y|) ^ (-q)) hi, ?_⟩
  rw [h3, hv, mul_div_assoc', div_mul_eq_mul_div]

/-- Step 3: the creep rate `ρ^(-q)` on the line, `ρ` the distance from the tip, is below twice-`q`-th power
of two times the integrand of `line_integral`. -/
theorem rate_le {q : ℝ} (hq : 0 ≤ q) (s : ℝ) {y : ℝ} (hy : y ≠ 0) :
    √(s ^ 2 + y ^ 2) ^ (-q) ≤ 2 ^ q * (|s| + |y|) ^ (-q) := by
  have h0 : 0 < (|s| + |y|) / 2 := by have := abs_pos.2 hy; positivity
  refine (rpow_le_rpow_of_nonpos h0 (half_sum_le s y) (by linarith)).trans_eq ?_
  rw [div_rpow (by positivity) two_pos.le, rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]

/-- Step 3: **the creep strain on a material line.** If the strain changes at most at the rate
`a + b·ρ^(-q)`, it is at the position `x` at most the strain at the entry `X` plus
`a·(X - x) + b·2^(q+1)/(q-1)·|y|^(1-q)`. -/
theorem line_strain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
    {a b q x X y : ℝ} (hq : 1 < q) (hy : y ≠ 0) (hb : 0 ≤ b) (hxX : x ≤ X)
    (hf : ∀ s ∈ Icc x X, HasDerivAt f (f' s) s)
    (hr : ∀ s ∈ Icc x X, ‖f' s‖ ≤ a + b * √(s ^ 2 + y ^ 2) ^ (-q)) :
    ‖f x‖ ≤ ‖f X‖ + a * (X - x) + b * (2 ^ (q + 1) / (q - 1)) * |y| ^ (1 - q) := by
  obtain ⟨hi, hv⟩ := line_integral hq hy
  set g : ℝ → ℝ := fun s => (|s| + |y|) ^ (-q) with hg
  have hgc : Continuous g := by
    refine (continuous_abs.add continuous_const).rpow_const fun s => Or.inl ?_
    exact (add_pos_of_nonneg_of_pos (abs_nonneg s) (abs_pos.2 hy)).ne'
  have hB : ∀ s, HasDerivAt (fun t => a * (t - x) + b * 2 ^ q * ∫ u in x..t, g u) (a + b * 2 ^ q * g s) s := by
    intro s
    have h1 := ((hasDerivAt_id s).sub_const x).const_mul a
    have h2 := (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable x s)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_mul (b * 2 ^ q)
    rw [mul_one] at h1; exact h1.add h2
  have key : ‖f X - f x‖ ≤ a * (X - x) + b * 2 ^ q * ∫ u in x..X, g u := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => f t - f x) (f' := f')
      (fun s hs => ((hf s hs).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun s hs => ((hf s (Ico_subset_Icc_self hs)).sub_const (f x)).hasDerivWithinAt) (by simp) hB
      (fun s hs => (hr s (Ico_subset_Icc_self hs)).trans ?_) (right_mem_Icc.2 hxX)
    have := mul_le_mul_of_nonneg_left (rate_le (q := q) (by linarith) s hy) hb
    rw [← mul_assoc] at this; linarith
  have hle : ∫ u in x..X, g u ≤ 2 / (q - 1) * |y| ^ (1 - q) := by
    rw [← hv, intervalIntegral.integral_of_le hxX]
    exact setIntegral_le_integral hi (Eventually.of_forall fun s => by positivity)
  have h3 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ b * 2 ^ q)
  have h4 : ‖f x‖ ≤ ‖f X‖ + ‖f X - f x‖ := by
    have := norm_sub_le (f X) (f X - f x); rwa [sub_sub_cancel] at this
  have h5 : b * (2 ^ (q + 1) / (q - 1)) * |y| ^ (1 - q) = b * 2 ^ q * (2 / (q - 1) * |y| ^ (1 - q)) := by
    rw [rpow_add_one two_ne_zero]; ring
  rw [h5]; linarith

/-- Step 4: the integral over the circle is at most `2π/p`. With `p = 2/(n+1)` this is `π(n+1)`. -/
theorem sine_integral_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IntervalIntegrable (fun θ => |sin θ| ^ (p - 1)) volume (-π) π ∧
    ∫ θ in (-π)..π, |sin θ| ^ (p - 1) ≤ 2 * π / p := by
  have hπ := pi_pos
  set f : ℝ → ℝ := fun θ => |sin θ| ^ (p - 1) with hf
  have hm : Measurable f := (continuous_abs.comp continuous_sin).measurable.pow_const _
  have hg : IntervalIntegrable (fun θ : ℝ => (2 / π * θ) ^ (p - 1)) volume 0 (π / 2) := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (r := p - 1) (by linarith)).const_mul ((2 / π) ^ (p - 1))).congr ?_
    intro θ hθ
    rw [uIoc_of_le (by positivity)] at hθ
    exact (mul_rpow (by positivity) hθ.1.le).symm
  have hle : ∀ θ ∈ Ioc 0 (π / 2), ‖f θ‖ ≤ (2 / π * θ) ^ (p - 1) := by
    intro θ hθ
    have h1 := mul_le_sin hθ.1.le hθ.2
    have h0 : 0 < 2 / π * θ := mul_pos (by positivity) hθ.1
    rw [norm_eq_abs, abs_of_nonneg (by positivity), hf]
    exact rpow_le_rpow_of_nonpos h0 (h1.trans (le_abs_self _)) (by linarith)
  have q1 : IntervalIntegrable f volume 0 (π / 2) := by
    refine hg.mono_fun' hm.aestronglyMeasurable ?_
    rw [uIoc_of_le (by positivity)]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hle)
  have v1 : ∫ θ in (0 : ℝ)..(π / 2), f θ ≤ π / (2 * p) := by
    have h1 : ∫ θ in (0 : ℝ)..(π / 2), f θ ≤ ∫ θ in (0 : ℝ)..(π / 2), (2 / π * θ) ^ (p - 1) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (by positivity) q1 hg fun θ hθ => ?_
      have := hle θ ⟨hθ.1, hθ.2.le⟩
      rwa [norm_eq_abs, abs_of_nonneg (by positivity)] at this
    refine h1.trans_eq ?_
    have h2 := intervalIntegral.integral_comp_mul_left (a := 0) (b := π / 2) (fun u : ℝ => u ^ (p - 1))
      (by positivity : (2 / π : ℝ) ≠ 0)
    rw [h2, mul_zero, show 2 / π * (π / 2) = 1 by field_simp, integral_rpow (Or.inl (by linarith))]
    rw [sub_add_cancel, one_rpow, zero_rpow hp.ne', smul_eq_mul]; field_simp; ring
  have s1 : ∀ θ, f (π - θ) = f θ := fun θ => by simp only [hf, sin_pi_sub]
  have s2 : ∀ θ, f (-θ) = f θ := fun θ => by simp only [hf, sin_neg, abs_neg]
  have q2 : IntervalIntegrable f volume (π / 2) π := by
    have := q1.comp_sub_left π
    simp only [s1] at this
    rw [show π - 0 = π by ring, show π - π / 2 = π / 2 by ring] at this; exact this.symm
  have v2 : ∫ θ in (π / 2)..π, f θ = ∫ θ in (0 : ℝ)..(π / 2), f θ := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) f π
    simp only [s1] at this
    rw [this]; congr 1 <;> ring
  have q3 := q1.trans q2
  have v3 := intervalIntegral.integral_add_adjacent_intervals q1 q2
  have q4 : IntervalIntegrable f volume (-π) 0 := by
    have := (IntervalIntegrable.iff_comp_neg).1 q3; simp only [s2, neg_zero] at this; exact this.symm
  have v4 : ∫ θ in (-π)..0, f θ = ∫ θ in (0 : ℝ)..π, f θ := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) f
    simp only [s2, neg_zero] at this; exact this.symm
  have v5 := intervalIntegral.integral_add_adjacent_intervals q4 q3
  refine ⟨q4.trans q3, ?_⟩
  rw [← v5, v4, ← v3, v2, show 2 * π / p = 4 * (π / (2 * p)) by field_simp; ring]
  linarith

theorem ae_sin_ne_zero : ∀ᵐ θ : ℝ, sin θ ≠ 0 := by
  have : {θ : ℝ | sin θ = 0}.Countable := by
    refine (countable_range (fun k : ℤ => (k : ℝ) * π)).mono (fun θ hθ => ?_)
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hθ
    exact ⟨k, hk⟩
  simpa [ae_iff] using this.measure_zero volume

/-- Steps 5 and 6: **bound of the flux with its constants.** On a circle of radius `r ≤ 1` let the stress be
at most `t ≤ ε·r^(-p)`, `p = 2/(n+1)`, and the creep strain at most `M + |y|^(p-1)`. Then
`|Φ(r)| ≤ ε·(2πM + π(n+1)) + 3π/G·r·t²`. This holds for every `n > 1`. -/
theorem flux_le {r t ε M : ℝ} (hG : 0 < G) (hn : 1 < n) (hr0 : 0 < r) (hr1 : r ≤ 1) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (ht : t ≤ ε * r ^ (-(2 / (n + 1))))
    (hτ : ∀ θ ∈ Ioc (-π) π, sin θ ≠ 0 → ‖τ (point r θ)‖ ≤ t)
    (hc : ∀ θ ∈ Ioc (-π) π, sin θ ≠ 0 → ‖c (point r θ)‖ ≤ M + |r * sin θ| ^ (2 / (n + 1) - 1)) :
    |energyFlux G τ c r| ≤ ε * (2 * π * M + π * (n + 1)) + 3 * π / G * (r * t ^ 2) := by
  have hn1 : 0 < n + 1 := by linarith
  have hπ := pi_pos
  set p := 2 / (n + 1) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one hn1]; linarith
  obtain ⟨hJi, hJ⟩ := sine_integral_le hp0 hp1.le
  have hJ' : 2 * π / p = π * (n + 1) := by rw [hp]; field_simp
  rw [hJ'] at hJ
  set g : ℝ → ℝ := fun θ => 3 / (2 * G) * (r * t ^ 2) + (ε * M + ε * |sin θ| ^ (p - 1)) with hg
  have hgi : IntervalIntegrable g volume (-π) π :=
    intervalIntegrable_const.add (intervalIntegrable_const.add (hJi.const_mul ε))
  have hb : ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ‖fluxDensity G τ c r θ‖ ≤ g θ := by
    filter_upwards [ae_sin_ne_zero] with θ hs hθ
    have b1 := hτ θ hθ hs
    have b2 := hc θ hθ hs
    have ht0 : 0 ≤ t := (norm_nonneg _).trans b1
    rw [abs_mul, abs_of_pos hr0, mul_rpow hr0.le (abs_nonneg _)] at b2
    set w := τ (point r θ)
    set d := c (point r θ)
    have h1 := abs_normal_le w θ
    have h2 := Complex.abs_re_le_norm w
    have h3 := Complex.abs_re_le_norm d
    have e1 : r ^ (-p) * r ≤ 1 := by
      rw [← rpow_add_one hr0.ne']; exact rpow_le_one hr0.le hr1 (by linarith)
    have e2 : r ^ (-p) * r ^ (p - 1) * r = 1 := by
      rw [← rpow_add hr0, ← rpow_add_one hr0.ne']; ring_nf; exact rpow_zero r
    have s0 : 0 ≤ |sin θ| ^ (p - 1) := by positivity
    have c1 : ‖w‖ * ‖d‖ * r ≤ ε * M + ε * |sin θ| ^ (p - 1) := by
      calc ‖w‖ * ‖d‖ * r ≤ (ε * r ^ (-p)) * (M + r ^ (p - 1) * |sin θ| ^ (p - 1)) * r := by
            gcongr; exact b1.trans ht
        _ = ε * M * (r ^ (-p) * r) + ε * |sin θ| ^ (p - 1) * (r ^ (-p) * r ^ (p - 1) * r) := by ring
        _ ≤ ε * M * 1 + ε * |sin θ| ^ (p - 1) * 1 := by rw [e2]; gcongr
        _ = _ := by ring
    have c2 : |‖w‖ ^ 2 / (2 * G) * cos θ| ≤ t ^ 2 / (2 * G) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ‖w‖ ^ 2 / (2 * G) * |cos θ| ≤ t ^ 2 / (2 * G) * 1 := by gcongr; exact abs_cos_le_one θ
        _ = _ := mul_one _
    have c3 : |(w.re * cos θ + w.im * sin θ) * (w.re / G)| ≤ t ^ 2 / G := by
      rw [abs_mul, abs_div, abs_of_pos hG]
      calc |w.re * cos θ + w.im * sin θ| * (|w.re| / G) ≤ t * (t / G) := by
            gcongr
            · exact h1.trans b1
            · exact h2.trans b1
        _ = _ := by ring
    have c4 : |(w.re * cos θ + w.im * sin θ) * d.re| ≤ ‖w‖ * ‖d‖ := by rw [abs_mul]; gcongr
    have e : fluxDensity G τ c r θ = (‖w‖ ^ 2 / (2 * G) * cos θ - (w.re * cos θ + w.im * sin θ) * (w.re / G)) * r
        - (w.re * cos θ + w.im * sin θ) * d.re * r := by rw [fluxDensity]; ring
    rw [e, norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul _ r, abs_mul _ r, abs_of_pos hr0]
    have c5 := (abs_sub (‖w‖ ^ 2 / (2 * G) * cos θ) ((w.re * cos θ + w.im * sin θ) * (w.re / G))).trans (add_le_add c2 c3)
    have c6 : t ^ 2 / (2 * G) + t ^ 2 / G = 3 / (2 * G) * t ^ 2 := by field_simp; ring
    rw [c6] at c5
    have := mul_le_mul_of_nonneg_right c5 hr0.le
    have := mul_le_mul_of_nonneg_right c4 hr0.le
    rw [hg]; dsimp only; linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb hgi
  rw [energyFlux, ← norm_eq_abs]
  refine h.trans ?_
  rw [hg, intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_const.add (hJi.const_mul ε)),
    intervalIntegral.integral_add intervalIntegrable_const (hJi.const_mul ε), intervalIntegral.integral_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left hJ hε
  have e3 : (π - -π) * (3 / (2 * G) * (r * t ^ 2)) = 3 * π / G * (r * t ^ 2) := by field_simp; ring
  rw [e3]; linarith

/-- Step 6, **the only use of `n ≥ 3`**: then `r·t² ≤ ε²`, so that
`|Φ(r)| ≤ ε·(2πM + π(n+1)) + 3π/G·ε²`. -/
theorem flux_le_of_three_le {r ε M : ℝ} (hG : 0 < G) (hn : 3 ≤ n) (hr0 : 0 < r) (hr1 : r ≤ 1) (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (hτ : ∀ θ ∈ Ioc (-π) π, sin θ ≠ 0 → ‖τ (point r θ)‖ ≤ ε * r ^ (-(2 / (n + 1))))
    (hc : ∀ θ ∈ Ioc (-π) π, sin θ ≠ 0 → ‖c (point r θ)‖ ≤ M + |r * sin θ| ^ (2 / (n + 1) - 1)) :
    |energyFlux G τ c r| ≤ ε * (2 * π * M + π * (n + 1)) + 3 * π / G * ε ^ 2 := by
  refine (flux_le hG (by linarith) hr0 hr1 hε hM le_rfl hτ hc).trans ?_
  have hn1 : 0 < n + 1 := by linarith
  have h : r * (ε * r ^ (-(2 / (n + 1)))) ^ 2 ≤ ε ^ 2 := by
    have e : r * (ε * r ^ (-(2 / (n + 1)))) ^ 2 = ε ^ 2 * r ^ ((n - 3) / (n + 1)) := by
      rw [mul_pow, ← rpow_natCast (r ^ (-(2 / (n + 1)))) 2, ← rpow_mul hr0.le,
        show r * (ε ^ 2 * r ^ (-(2 / (n + 1)) * ((2 : ℕ) : ℝ))) = ε ^ 2 * (r ^ (-(2 / (n + 1)) * ((2 : ℕ) : ℝ)) * r) by ring,
        ← rpow_add_one hr0.ne']
      congr 2; push_cast; field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (rpow_le_one hr0.le hr1 (div_nonneg (by linarith) hn1.le))
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * π / G)
  linarith

/-- The powers of T1: `p = 2/(n+1)` and `q = n·p`. -/
theorem powers (hn : 1 < n) : n * (2 / (n + 1)) - 1 = 1 - 2 / (n + 1) ∧ 1 < n * (2 / (n + 1)) ∧
    n * (2 / (n + 1)) < 2 ∧ 2 / (n + 1) < 1 ∧ 1 - 2 * (2 / (n + 1)) = (n - 3) / (n + 1) := by
  have h : 0 < n + 1 := by linarith
  refine ⟨by field_simp; ring, ?_, ?_, ?_, by field_simp; ring⟩
  · rw [← mul_div_assoc, lt_div_iff₀ h]; linarith
  · rw [← mul_div_assoc, div_lt_iff₀ h]; linarith
  · rw [div_lt_iff₀ h]; linarith

/-- The power of the ratio of creep strain to elastic strain: at the limit `s = p` of condition 3, and for the elastic
field of a crack, `s = 1/2`. -/
theorem ratio_power (hn : n + 1 ≠ 0) :
    1 - (n - 1) * (2 / (n + 1)) = (3 - n) / (n + 1) ∧ 1 - (n - 1) * (1 / 2) = (3 - n) / 2 := by
  constructor
  · field_simp; ring
  · ring

/-! ## A stress that is a power of the distance -/

/-- The angular form of the elastic field of a crack in anti-plane shear. -/
noncomputable def crackAngle (z : ℂ) : ℂ := ⟨-sin (z.arg / 2), cos (z.arg / 2)⟩

/-- **The field of the worked example**: `τ = k·r^(-s)·(-sin(θ/2), cos(θ/2))`. -/
noncomputable def powerField (k s : ℝ) (z : ℂ) : ℂ := (k * ‖z‖ ^ (-s) : ℝ) • crackAngle z

theorem norm_crackAngle (z : ℂ) : ‖crackAngle z‖ = 1 := by
  have h : ‖crackAngle z‖ ^ 2 = 1 := by
    rw [crackAngle, Complex.sq_norm, Complex.normSq_mk]; nlinarith [sin_sq_add_cos_sq (z.arg / 2)]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_powerField {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (z : ℂ) : ‖powerField k s z‖ = k * ‖z‖ ^ (-s) := by
  rw [powerField, norm_smul, norm_crackAngle, mul_one, norm_eq_abs, abs_of_nonneg (by positivity)]

theorem line_ne_zero {y : ℝ} (hy : y ≠ 0) (x : ℝ) : (⟨x, y⟩ : ℂ) ≠ 0 := fun h =>
  hy (by simpa using congrArg Complex.im h)

theorem line_continuous (y : ℝ) : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, y))

theorem norm_line (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk]; ring_nf

theorem powerField_continuous (k s : ℝ) {y : ℝ} (hy : y ≠ 0) : Continuous fun x : ℝ => powerField k s ⟨x, y⟩ := by
  have ha : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ).arg := continuous_iff_continuousAt.2 fun x =>
    (Complex.continuousAt_arg (Or.inr hy)).comp (line_continuous y).continuousAt
  have hv : Continuous fun x : ℝ => crackAngle ⟨x, y⟩ :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun x : ℝ => (-sin ((⟨x, y⟩ : ℂ).arg / 2), cos ((⟨x, y⟩ : ℂ).arg / 2)))
  refine Continuous.smul (continuous_const.mul ((line_continuous y).norm.rpow_const fun x => Or.inl ?_)) hv
  exact norm_ne_zero_iff.2 (line_ne_zero hy x)

theorem powerField_measurable (k s : ℝ) : Measurable (powerField k s) := by
  have ha : Measurable fun z : ℂ => z.arg := Complex.measurable_arg
  refine Measurable.smul (f := fun z : ℂ => k * ‖z‖ ^ (-s)) (by fun_prop) ?_
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    (by fun_prop : Measurable fun z : ℂ => (-sin (z.arg / 2), cos (z.arg / 2)))

theorem arg_point {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) : (point r θ).arg = θ := by
  have := Complex.arg_mul_cos_add_sin_mul_I hr hθ
  rwa [show (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) = point r θ by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [point, Complex.cos_ofReal_re, Complex.sin_ofReal_re]] at this

theorem powerField_point (k s : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    powerField k s (point r θ) = ⟨-(k * r ^ (-s)) * sin (θ / 2), k * r ^ (-s) * cos (θ / 2)⟩ := by
  rw [powerField, crackAngle, arg_point hr hθ, norm_point hr.le]
  apply Complex.ext <;> simp

/-- The traction on the circle is `k·r^(-s)·sin(θ/2)`. -/
theorem traction (k s : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    (powerField k s (point r θ)).re * cos θ + (powerField k s (point r θ)).im * sin θ
      = k * r ^ (-s) * sin (θ / 2) := by
  have h1 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    have := cos_two_mul (θ / 2); rwa [mul_div_cancel₀ θ two_ne_zero] at this
  have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    have := sin_two_mul (θ / 2); rwa [mul_div_cancel₀ θ two_ne_zero] at this
  rw [powerField_point k s hr hθ]; dsimp only
  rw [h1, h2]; ring

/-- The elastic part of the flux per unit angle does not depend on the angle. -/
theorem elastic_density {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (hG : 0 < G) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    fluxDensity G (powerField k s) 0 r θ = k ^ 2 / (2 * G) * r ^ (1 - 2 * s) := by
  have h1 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have := cos_two_mul (θ / 2); rw [mul_div_cancel₀ θ two_ne_zero] at this
    nlinarith [sin_sq_add_cos_sq (θ / 2)]
  have e : (r ^ (-s)) ^ 2 * r = r ^ (1 - 2 * s) := by
    rw [← rpow_natCast, ← rpow_mul hr.le, ← rpow_add_one hr.ne']; congr 1; push_cast; ring
  rw [fluxDensity, traction k s hr hθ, norm_powerField hk, norm_point hr.le, powerField_point k s hr hθ, h1, ← e]
  simp only [Pi.zero_apply, Complex.zero_re, add_zero]
  field_simp; ring

/-- **Elastic part of the flux**: `π·k²/G·r^(1-2s)` on every circle. -/
theorem elastic_flux {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (hG : 0 < G) {r : ℝ} (hr : 0 < r) :
    energyFlux G (powerField k s) 0 r = π * k ^ 2 / G * r ^ (1 - 2 * s) := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  rw [energyFlux, intervalIntegral.integral_congr_ae (g := fun _ => k ^ 2 / (2 * G) * r ^ (1 - 2 * s))
    (Eventually.of_forall fun θ hθ => elastic_density hk s hG hr (by rwa [uIoc_of_le hπ] at hθ)),
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

/-- **The elastic field of a crack** with the stress intensity factor `K` has the flux `K²/(2G)` on every
circle. -/
theorem crack_flux {K : ℝ} (hK : 0 ≤ K) (hG : 0 < G) {r : ℝ} (hr : 0 < r) :
    energyFlux G (powerField (K / √(2 * π)) (1 / 2)) 0 r = K ^ 2 / (2 * G) := by
  rw [elastic_flux (by positivity) _ hG hr, div_pow, sq_sqrt (by positivity)]
  norm_num; field_simp

/-- The creep strain that a stress field leaves behind, if it extends ahead of the tip without an end. -/
noncomputable def frontCreep (A v n : ℝ) (τ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (A / v : ℝ) • ∫ x in Ioi z.re, (‖τ ⟨x, z.im⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, z.im⟩

/-- The creep strain at the distance 1 from the tip for `A·k^n/v = 1`, with `q = n·s`. -/
noncomputable def unitCreep (q θ : ℝ) : ℂ :=
  ∫ x in Ioi (cos θ), (√(x ^ 2 + sin θ ^ 2) ^ (-q) : ℝ) • crackAngle ⟨x, sin θ⟩

/-- The constant of the creep part of the flux, `∫ sin(θ/2)·∫ ρ^(-q)·sin(φ/2)`, with `φ` the angle of the
point `(x, sin θ)` and `ρ` its distance from the tip. -/
noncomputable def creepConstant (q : ℝ) : ℝ :=
  ∫ θ in (-π)..π, sin (θ / 2) * ∫ x in Ioi (cos θ),
    √(x ^ 2 + sin θ ^ 2) ^ (-q) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2)

theorem rate_powerField {k s : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ≠ 0) :
    (‖powerField k s z‖ ^ (n - 1) : ℝ) • powerField k s z = (k ^ n * ‖z‖ ^ (-(n * s)) : ℝ) • crackAngle z := by
  have h0 := norm_pos_iff.2 hz
  have h1 : 0 < k * ‖z‖ ^ (-s) := by positivity
  rw [norm_powerField hk.le, powerField, smul_smul, ← rpow_add_one h1.ne', sub_add_cancel,
    mul_rpow hk.le (by positivity), ← rpow_mul h0.le]
  ring_nf

theorem rate_integrable {k s : ℝ} (hk : 0 < k) (hq : 1 < n * s) {y : ℝ} (hy : y ≠ 0) :
    Integrable fun x : ℝ => (‖powerField k s ⟨x, y⟩‖ ^ (n - 1) : ℝ) • powerField k s ⟨x, y⟩ := by
  have hc := powerField_continuous k s hy
  have hm : Continuous fun x : ℝ => (k ^ n * ‖(⟨x, y⟩ : ℂ)‖ ^ (-(n * s)) : ℝ) • crackAngle ⟨x, y⟩ := by
    have h1 : (fun x : ℝ => (k ^ n * ‖(⟨x, y⟩ : ℂ)‖ ^ (-(n * s)) : ℝ) • crackAngle ⟨x, y⟩)
        = fun x : ℝ => powerField (k ^ n) (n * s) ⟨x, y⟩ := rfl
    rw [h1]; exact powerField_continuous _ _ hy
  simp only [rate_powerField hk (line_ne_zero hy _)]
  refine ((line_integral hq hy).1.const_mul (k ^ n * 2 ^ (n * s))).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, norm_crackAngle, mul_one, norm_eq_abs, abs_of_nonneg (by positivity), norm_line, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rate_le (by linarith) x hy) (by positivity)

/-- The creep strain `frontCreep` follows the creep law on each line along which the stress is continuous
and the creep rate has a finite integral. -/
theorem frontCreep_flow (hn : 1 ≤ n) {y : ℝ} (hc : Continuous fun x : ℝ => τ ⟨x, y⟩)
    (hi : Integrable fun x : ℝ => (‖τ ⟨x, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, y⟩) (x : ℝ) :
    HasDerivAt (fun t : ℝ => frontCreep A v n τ ⟨t, y⟩) (-((A / v * ‖τ ⟨x, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, y⟩)) x := by
  set f : ℝ → ℂ := fun x => (‖τ ⟨x, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, y⟩ with hf
  have hfc : Continuous f := (hc.norm.rpow_const fun _ => Or.inr (by linarith)).smul hc
  have e : (fun t : ℝ => frontCreep A v n τ ⟨t, y⟩)
      = fun t => (A / v : ℝ) • ((∫ u in Ioi (0 : ℝ), f u) - ∫ u in (0 : ℝ)..t, f u) := by
    funext t
    rw [frontCreep, ← intervalIntegral.integral_interval_add_Ioi (hi.integrableOn (s := Ioi (0 : ℝ)))
      (hi.integrableOn (s := Ioi t)), add_sub_cancel_left]
  rw [e]
  have := ((intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 x)
    (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_sub (∫ u in Ioi (0 : ℝ), f u)).const_smul (A / v)
  rwa [smul_neg, smul_smul] at this

/-- The creep strain of the field enters every disc around the tip with a bounded value, and follows the
creep law: conditions 1 and 2 of T1. -/
theorem frontCreep_steady {k s : ℝ} (hk : 0 < k) (hn : 1 ≤ n) (hq : 1 < n * s) (hR : 0 < R) :
    IsSteadyCreep A v n R (powerField k s) (frontCreep A v n (powerField k s)) where
  flow x y hy _ := frontCreep_flow hn (powerField_continuous k s hy) (rate_integrable hk hq hy) x
  entry := by
    refine ⟨|A / v| * (k ^ n * ∫ x : ℝ, (2 ^ (n * s) * (|x| + R) ^ (-(n * s)))), fun y hy hyR => ?_⟩
    have hi := rate_integrable hk hq hy
    have hX : 0 ≤ √(R ^ 2 - y ^ 2) := sqrt_nonneg _
    have hL := (line_integral hq hR.ne').1
    rw [abs_of_pos hR] at hL
    have hL' := hL.const_mul (2 ^ (n * s))
    rw [frontCreep, norm_smul, norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine le_trans (setIntegral_mono_on hi.norm.integrableOn (hL'.const_mul (k ^ n)).integrableOn
      measurableSet_Ioi fun x hx => ?_) (setIntegral_le_integral (hL'.const_mul _)
        (Eventually.of_forall fun x => by positivity))
    have hx0 : √(R ^ 2 - y ^ 2) < x := hx
    dsimp only
    rw [rate_powerField hk (line_ne_zero hy _), norm_smul, norm_crackAngle, mul_one, norm_eq_abs,
      abs_of_nonneg (by positivity), norm_line]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hxp : 0 < x := hX.trans_lt hx0
    have hy2 : y ^ 2 ≤ R ^ 2 := by rw [← sq_abs y]; gcongr
    have h1 : R ^ 2 - y ^ 2 < x ^ 2 := (sqrt_lt' hxp).1 hx0
    have h2 : (|x| + R) / 2 ≤ √(x ^ 2 + y ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      rw [abs_of_pos hxp]
      nlinarith [sq_nonneg (x - R), sq_nonneg y]
    have h0 : 0 < (|x| + R) / 2 := by positivity
    refine (rpow_le_rpow_of_nonpos h0 h2 (by linarith)).trans_eq ?_
    rw [div_rpow (by positivity) two_pos.le, rpow_neg two_pos.le, div_inv_eq_mul, mul_comm]

theorem scale_point {r : ℝ} (x y : ℝ) : (⟨r * x, r * y⟩ : ℂ) = (r : ℂ) * ⟨x, y⟩ := by
  apply Complex.ext <;> simp

theorem crackAngle_scale {r : ℝ} (hr : 0 < r) (x y : ℝ) : crackAngle ⟨r * x, r * y⟩ = crackAngle ⟨x, y⟩ := by
  rw [crackAngle, crackAngle, scale_point, Complex.arg_ofReal_mul hr]

/-- **Scaling of the creep strain**: in a fixed direction it changes with the distance like `r^(1-ns)`. -/
theorem creep_scaling {k s : ℝ} (hk : 0 < k) {r θ : ℝ} (hr : 0 < r) (hs : sin θ ≠ 0) :
    frontCreep A v n (powerField k s) (point r θ)
      = (A / v * k ^ n * r ^ (1 - n * s) : ℝ) • unitCreep (n * s) θ := by
  have h1 := integral_comp_mul_left_Ioi'
    (fun x : ℝ => (‖powerField k s ⟨x, r * sin θ⟩‖ ^ (n - 1) : ℝ) • powerField k s ⟨x, r * sin θ⟩) (cos θ) hr
  have h2 : ∀ x : ℝ, (‖powerField k s ⟨r * x, r * sin θ⟩‖ ^ (n - 1) : ℝ) • powerField k s ⟨r * x, r * sin θ⟩
      = (k ^ n * r ^ (-(n * s)) : ℝ) • ((√(x ^ 2 + sin θ ^ 2) ^ (-(n * s)) : ℝ) • crackAngle ⟨x, sin θ⟩) := by
    intro x
    rw [rate_powerField hk (line_ne_zero (mul_ne_zero hr.ne' hs) _), crackAngle_scale hr, scale_point, norm_mul,
      Complex.norm_real, norm_eq_abs, abs_of_pos hr, norm_line, mul_rpow hr.le (by positivity), smul_smul]
    ring_nf
  simp only [h2] at h1
  rw [integral_smul] at h1
  rw [frontCreep, show (point r θ).re = r * cos θ from rfl, show (point r θ).im = r * sin θ from rfl, ← h1, unitCreep,
    smul_smul, smul_smul]
  congr 1
  rw [show (1 : ℝ) - n * s = -(n * s) + 1 by ring, rpow_add_one hr.ne']; ring

theorem unitCreep_re (q θ : ℝ) (hq : 1 < q) (hs : sin θ ≠ 0) : (unitCreep q θ).re
    = -∫ x in Ioi (cos θ), √(x ^ 2 + sin θ ^ 2) ^ (-q) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2) := by
  have hi : Integrable fun x : ℝ => (√(x ^ 2 + sin θ ^ 2) ^ (-q) : ℝ) • crackAngle ⟨x, sin θ⟩ := by
    have := rate_integrable (n := 1) (k := 1) (s := q) one_pos (by linarith) hs
    refine this.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [rate_powerField one_pos (line_ne_zero hs _), norm_line, one_rpow, one_mul, one_mul]
  rw [unitCreep]
  have h := (Complex.reCLM).integral_comp_comm (hi.integrableOn (s := Ioi (cos θ)))
  simp only [Complex.reCLM_apply] at h
  rw [← h, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [crackAngle]

/-- bound of the creep strain of the field at the distance 1 -/
theorem unitCreep_bound (q θ : ℝ) (hq : 1 < q) (hs : sin θ ≠ 0) :
    ‖unitCreep q θ‖ ≤ 2 ^ q * (2 / (q - 1)) * |sin θ| ^ (1 - q) := by
  obtain ⟨h1, h2⟩ := line_integral hq hs
  have hL := h1.const_mul (2 ^ q)
  have : ‖unitCreep q θ‖ ≤ ∫ x in Ioi (cos θ), 2 ^ q * (|x| + |sin θ|) ^ (-q) := by
    refine norm_integral_le_of_norm_le hL.integrableOn (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_crackAngle, mul_one, norm_eq_abs, abs_of_nonneg (by positivity)]
    exact rate_le (by linarith) x hs
  refine this.trans ((setIntegral_le_integral hL (Eventually.of_forall fun x => by positivity)).trans_eq ?_)
  rw [integral_const_mul, h2]; ring

theorem crackAngle_measurable : Measurable crackAngle :=
  Complex.equivRealProdCLM.symm.continuous.measurable.comp
    (by
      have ha : Measurable fun z : ℂ => z.arg := Complex.measurable_arg
      fun_prop : Measurable fun z : ℂ => (-sin (z.arg / 2), cos (z.arg / 2)))

theorem unitCreep_measurable (q : ℝ) : Measurable (unitCreep q) := by
  have hg : Measurable fun w : ℝ × ℝ => (√(w.2 ^ 2 + sin w.1 ^ 2) ^ (-q) : ℝ) • crackAngle ⟨w.2, sin w.1⟩ := by
    have h1 : Measurable fun w : ℝ × ℝ => crackAngle ⟨w.2, sin w.1⟩ :=
      crackAngle_measurable.comp (Complex.equivRealProdCLM.symm.continuous.measurable.comp
        (by fun_prop : Measurable fun w : ℝ × ℝ => (w.2, sin w.1)))
    have h2 : Measurable fun w : ℝ × ℝ => √(w.2 ^ 2 + sin w.1 ^ 2) ^ (-q) := by fun_prop
    exact h2.smul h1
  have hS : MeasurableSet {w : ℝ × ℝ | cos w.1 < w.2} :=
    measurableSet_lt (measurable_cos.comp measurable_fst) measurable_snd
  have := (hg.indicator hS).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  convert this.measurable using 1
  funext θ
  rw [unitCreep, ← integral_indicator measurableSet_Ioi]
  rfl

theorem creepConstant_integrable {q : ℝ} (hq : 1 < q) (hq2 : q < 2) :
    IntervalIntegrable (fun θ => sin (θ / 2) * (unitCreep q θ).re) volume (-π) π := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  have hJ := (sine_integral_le (p := 2 - q) (by linarith) (by linarith)).1
  refine (hJ.const_mul (2 ^ q * (2 / (q - 1)))).mono_fun' ?_ ?_
  · have := Complex.measurable_re.comp (unitCreep_measurable q)
    exact ((by fun_prop : Measurable fun θ : ℝ => sin (θ / 2)).mul this).aestronglyMeasurable
  · rw [uIoc_of_le hπ]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [ae_sin_ne_zero] with θ hs _
    rw [norm_mul, show 2 - q - 1 = 1 - q by ring]
    calc ‖sin (θ / 2)‖ * ‖(unitCreep q θ).re‖ ≤ 1 * ‖unitCreep q θ‖ := by
          gcongr
          · rw [norm_eq_abs]; exact abs_sin_le_one _
          · rw [norm_eq_abs]; exact Complex.abs_re_le_norm _
      _ ≤ _ := by rw [one_mul]; exact unitCreep_bound q θ hq hs

theorem creepConstant_eq {q : ℝ} (hq : 1 < q) :
    creepConstant q = -∫ θ in (-π)..π, sin (θ / 2) * (unitCreep q θ).re := by
  rw [creepConstant, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_sin_ne_zero] with θ hs _
  rw [unitCreep_re q θ hq hs]; ring

/-- **Energy flux of the field `τ = k·r^(-s)·(-sin(θ/2), cos(θ/2))`** with the creep strain that it leaves
behind, on every circle around the tip: `Φ(r) = πk²/G·r^(1-2s) + (A/v)·k^(n+1)·C(ns)·r^(2-(n+1)s)`. -/
theorem power_flux {k s : ℝ} (hk : 0 < k) (hG : 0 < G) (hq : 1 < n * s) (hq2 : n * s < 2) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fluxDensity G (powerField k s) (frontCreep A v n (powerField k s)) r) volume (-π) π ∧
    energyFlux G (powerField k s) (frontCreep A v n (powerField k s)) r
      = π * k ^ 2 / G * r ^ (1 - 2 * s) + A / v * k ^ (n + 1) * creepConstant (n * s) * r ^ (2 - (n + 1) * s) := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  set a := A / v * k ^ (n + 1) * r ^ (2 - (n + 1) * s) with ha
  have hi := creepConstant_integrable hq hq2
  have e : ∀ᵐ θ : ℝ, θ ∈ uIoc (-π) π → fluxDensity G (powerField k s) (frontCreep A v n (powerField k s)) r θ
      = k ^ 2 / (2 * G) * r ^ (1 - 2 * s) - a * (sin (θ / 2) * (unitCreep (n * s) θ).re) := by
    filter_upwards [ae_sin_ne_zero] with θ hs hθ
    rw [uIoc_of_le hπ] at hθ
    have h1 := elastic_density hk.le s hG hr hθ
    have h2 : fluxDensity G (powerField k s) (frontCreep A v n (powerField k s)) r θ
        = fluxDensity G (powerField k s) 0 r θ - ((powerField k s (point r θ)).re * cos θ
          + (powerField k s (point r θ)).im * sin θ) * (frontCreep A v n (powerField k s) (point r θ)).re * r := by
      simp only [fluxDensity, Pi.zero_apply, Complex.zero_re, add_zero]; ring
    rw [h2, h1, traction k s hr hθ, creep_scaling hk hr hs, Complex.smul_re, smul_eq_mul, ha, rpow_add_one hk.ne']
    congr 1
    have h3 : r ^ (2 - (n + 1) * s) = r ^ (-s) * r ^ (1 - n * s) * r := by
      rw [← rpow_add hr, ← rpow_add_one hr.ne']; congr 1; ring
    rw [h3]; ring
  have hc : IntervalIntegrable (fun θ => k ^ 2 / (2 * G) * r ^ (1 - 2 * s)
      - a * (sin (θ / 2) * (unitCreep (n * s) θ).re)) volume (-π) π :=
    intervalIntegrable_const.sub (hi.const_mul a)
  refine ⟨hc.congr_ae ?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [e] with θ h hθ using (h hθ).symm
  · rw [energyFlux, intervalIntegral.integral_congr_ae e, intervalIntegral.integral_sub intervalIntegrable_const
      (hi.const_mul a), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      creepConstant_eq hq, ha]
    field_simp; ring

/-- The angle of a point is positive above the line `y = 0` and negative below it, so the two sines in
`creepConstant` have the same sign. -/
theorem sine_product_pos {θ x : ℝ} (hθ : θ ∈ Ioo (-π) π) (hs : sin θ ≠ 0) :
    0 < sin (θ / 2) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2) := by
  have h1 := Complex.neg_pi_lt_arg (⟨x, sin θ⟩ : ℂ)
  have h2 := Complex.arg_le_pi (⟨x, sin θ⟩ : ℂ)
  rcases lt_trichotomy θ 0 with h | h | h
  · have hs' : sin θ < 0 := sin_neg_of_neg_of_neg_pi_lt h hθ.1
    have h3 : (⟨x, sin θ⟩ : ℂ).arg < 0 := Complex.arg_neg_iff.2 hs'
    exact mul_pos_of_neg_of_neg (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hθ.1, pi_pos]))
      (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos]))
  · exact absurd (by rw [h, sin_zero]) hs
  · have hs' : 0 < sin θ := sin_pos_of_pos_of_lt_pi h hθ.2
    have h3 : 0 < (⟨x, sin θ⟩ : ℂ).arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hs'.le) fun h0 => ?_
      have := (Complex.arg_eq_zero_iff.1 h0.symm).2; exact hs'.ne' this
    exact mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, pi_pos]))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))

/-- The constant is positive: the creep part of the flux is not zero. -/
theorem creepConstant_pos {q : ℝ} (hq : 1 < q) (hq2 : q < 2) : 0 < creepConstant q := by
  have hπ : -π < π := by linarith [pi_pos]
  rw [creepConstant_eq hq, ← intervalIntegral.integral_neg]
  have hpos : ∀ θ ∈ Ioo (-π) π, sin θ ≠ 0 → 0 < -(sin (θ / 2) * (unitCreep q θ).re) := by
    intro θ hθ hs
    have hi : Integrable fun x : ℝ => √(x ^ 2 + sin θ ^ 2) ^ (-q) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2) := by
      have := rate_integrable (n := 1) (k := 1) (s := q) one_pos (by linarith) hs
      have h2 := ((Complex.reCLM).integrable_comp this).neg
      refine h2.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.neg_apply, Complex.reCLM_apply]
      rw [rate_powerField one_pos (line_ne_zero hs _), norm_line, one_rpow, one_mul, one_mul]
      simp [crackAngle]
    rw [unitCreep_re q θ hq hs, mul_neg, neg_neg, ← integral_const_mul]
    have hp : ∀ x : ℝ, 0 < sin (θ / 2) * (√(x ^ 2 + sin θ ^ 2) ^ (-q) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2)) := by
      intro x
      have h1 := sine_product_pos (x := x) hθ hs
      have h2 : 0 < √(x ^ 2 + sin θ ^ 2) ^ (-q) := by positivity
      nlinarith [mul_pos h1 h2]
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hp x).le)
      (hi.const_mul _).integrableOn]
    rw [show Function.support (fun x : ℝ => sin (θ / 2) * (√(x ^ 2 + sin θ ^ 2) ^ (-q)
      * sin ((⟨x, sin θ⟩ : ℂ).arg / 2))) = univ from eq_univ_of_forall fun x => (hp x).ne', univ_inter]
    simp
  have hi : IntervalIntegrable (fun θ => -(sin (θ / 2) * (unitCreep q θ).re)) volume (-π) π :=
    (creepConstant_integrable hq hq2).neg
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' ?_ hi]
  · refine ⟨hπ, ?_⟩
    have hsub : Ioo 0 π ⊆ Function.support (fun θ => -(sin (θ / 2) * (unitCreep q θ).re)) ∩ Ioc (-π) π := by
      intro θ hθ
      exact ⟨(hpos θ ⟨by linarith [hθ.1, pi_pos], hθ.2⟩ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne').ne',
        by linarith [hθ.1, pi_pos], hθ.2.le⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp [pi_pos]
  · rw [uIoc_of_le hπ.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [ae_sin_ne_zero] with θ hs hθ
    have : θ ≠ π := fun h => hs (by rw [h, sin_pi])
    exact (hpos θ ⟨hθ.1, lt_of_le_of_ne hθ.2 this⟩ hs).le

/-- **Creep strain against elastic strain**, in a fixed direction: the ratio changes with the distance like
`r^(1-(n-1)s)`. For the elastic field of a crack, `s = 1/2`, this is `r^((3-n)/2)`. -/
theorem strain_ratio {k s : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 ≤ A) (hv : 0 < v) {r θ : ℝ} (hr : 0 < r)
    (hs : sin θ ≠ 0) :
    ‖frontCreep A v n (powerField k s) (point r θ)‖ / (‖powerField k s (point r θ)‖ / G)
      = A * G / v * k ^ (n - 1) * r ^ (1 - (n - 1) * s) * ‖unitCreep (n * s) θ‖ := by
  have h1 : r ^ (1 - n * s) = r ^ (1 - (n - 1) * s) * r ^ (-s) := by rw [← rpow_add hr]; congr 1; ring
  have h2 : k ^ n = k ^ (n - 1) * k := by rw [← rpow_add_one hk.ne', sub_add_cancel]
  have h3 : 0 < r ^ (-s) := by positivity
  rw [creep_scaling hk hr hs, norm_smul, norm_powerField hk.le, norm_point hr.le, norm_eq_abs,
    abs_of_nonneg (by positivity), h1, h2]
  field_simp

/-- **The elastic field of a crack with its creep strain**, `2 < n < 4`: the flux relative to the elastic
value `K²/(2G)`, on every circle. `k = K/√(2π)`. -/
theorem crack_flux_creep {K : ℝ} (hK : 0 < K) (hG : 0 < G) (hv : 0 < v) (hn : 2 < n) (hn4 : n < 4)
    {r : ℝ} (hr : 0 < r) :
    energyFlux G (powerField (K / √(2 * π)) (1 / 2)) (frontCreep A v n (powerField (K / √(2 * π)) (1 / 2))) r
      = K ^ 2 / (2 * G) * (1 + creepConstant (n / 2) / π
        * (A * G / v * (K / √(2 * π)) ^ (n - 1) * r ^ ((3 - n) / 2))) := by
  have hk : 0 < K / √(2 * π) := by positivity
  rw [(power_flux hk hG (by linarith) (by linarith) hr).2, show n * (1 / 2) = n / 2 by ring]
  have h1 : (K / √(2 * π)) ^ (n + 1) = (K / √(2 * π)) ^ (n - 1) * (K ^ 2 / (2 * π)) := by
    have : (K / √(2 * π)) ^ 2 = K ^ 2 / (2 * π) := by rw [div_pow, sq_sqrt (by positivity)]
    rw [← this, ← rpow_natCast _ 2, ← rpow_add hk]; congr 1; push_cast; ring
  have h2 : (K / √(2 * π)) ^ 2 = K ^ 2 / (2 * π) := by rw [div_pow, sq_sqrt (by positivity)]
  rw [h1, h2, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring, rpow_zero, show 2 - (n + 1) * (1 / 2) = (3 - n) / 2 by ring]
  field_simp

/-- The distance `ℓ` from which the creep part is counted. -/
theorem creep_length {k r : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 < A) (hv : 0 < v) (hn : n ≠ 3) (hr : 0 < r) :
    A * G / v * k ^ (n - 1) * r ^ ((3 - n) / 2)
      = (r / (v / (A * G * k ^ (n - 1))) ^ (2 / (3 - n))) ^ ((3 - n) / 2) := by
  have h3 : 3 - n ≠ 0 := fun h => hn (by linarith)
  rw [div_rpow hr.le (by positivity), ← rpow_mul (by positivity), show 2 / (3 - n) * ((3 - n) / 2) = 1 by field_simp,
    rpow_one]
  field_simp

/-- **The exponent 3 separates two cases** for this field. For `2 < n < 3` the flux tends to the elastic
value, for `n = 3` it is larger and the same on every circle, and for `3 < n < 4` it grows without bound. -/
theorem crack_flux_cases {K : ℝ} (hK : 0 < K) (hG : 0 < G) (hA : 0 < A) (hv : 0 < v) :
    (∀ n, 2 < n → n < 3 → Tendsto (fun r => energyFlux G (powerField (K / √(2 * π)) (1 / 2))
      (frontCreep A v n (powerField (K / √(2 * π)) (1 / 2))) r) (𝓝[>] 0) (𝓝 (K ^ 2 / (2 * G)))) ∧
    (∀ r, 0 < r → energyFlux G (powerField (K / √(2 * π)) (1 / 2))
      (frontCreep A v 3 (powerField (K / √(2 * π)) (1 / 2))) r
        = K ^ 2 / (2 * G) * (1 + creepConstant (3 / 2) / π * (A * G / v * (K / √(2 * π)) ^ 2))) ∧
    (∀ n, 3 < n → n < 4 → Tendsto (fun r => energyFlux G (powerField (K / √(2 * π)) (1 / 2))
      (frontCreep A v n (powerField (K / √(2 * π)) (1 / 2))) r) (𝓝[>] 0) atTop) := by
  have hk : 0 < K / √(2 * π) := by positivity
  refine ⟨fun n h2 h3 => ?_, fun r hr => ?_, fun n h3 h4 => ?_⟩
  · have h0 : Tendsto (fun r : ℝ => r ^ ((3 - n) / 2)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuousAt_rpow_const (0 : ℝ) ((3 - n) / 2) (Or.inr (by linarith))).tendsto
      rw [zero_rpow (by linarith : (3 - n) / 2 ≠ 0)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := (((h0.const_mul (A * G / v * (K / √(2 * π)) ^ (n - 1))).const_mul (creepConstant (n / 2) / π)).const_add 1).const_mul
      (K ^ 2 / (2 * G))
    simp only [mul_zero, add_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (crack_flux_creep hK hG hv h2 (by linarith) hr).symm
  · rw [crack_flux_creep hK hG hv (by norm_num) (by norm_num) hr]
    norm_num
  · have h0 : Tendsto (fun r : ℝ => r ^ ((3 - n) / 2)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    have hC := creepConstant_pos (q := n / 2) (by linarith) (by linarith)
    have h1 := (tendsto_atTop_add_const_left _ 1 ((h0.const_mul_atTop
      (by positivity : 0 < A * G / v * (K / √(2 * π)) ^ (n - 1))).const_mul_atTop
        (by positivity : 0 < creepConstant (n / 2) / π))).const_mul_atTop (by positivity : 0 < K ^ 2 / (2 * G))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (crack_flux_creep hK hG hv (by linarith) h4 hr).symm

/-- The field satisfies condition 3 of T1 with the envelope `k·r^(-s)`, if `s < 2/(n+1)`. -/
theorem powerField_envelope {k s : ℝ} (hk : 0 < k) (hs0 : 0 ≤ s) (hn : 0 < n + 1) (hs : s < 2 / (n + 1)) (hR : 0 < R) :
    IsEnvelope n R (powerField k s) (fun r => k * r ^ (-s)) where
  anti x hx y _ hxy := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx.1 hxy (by linarith)) hk.le
  bound z _ _ := (norm_powerField hk.le s z).le
  finite := (dissipation_iff hk hn hR).2 hs

/-- **Below the exponent 3 the flux can even grow without bound.** For every `n` and `s` with `1/2 < s`,
`1/n < s < 2/(n+1)` the field satisfies conditions 1 to 3 of T1, and `Φ(r) → ∞`. Such `s` exist for
`1 < n < 3`. -/
theorem unbounded_flux {k s : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 ≤ A) (hv : 0 < v) (hR : 0 < R) (hn : 1 < n)
    (h1 : 1 / 2 < s) (h2 : 1 < n * s) (h3 : s < 2 / (n + 1)) :
    IsEnvelope n R (powerField k s) (fun r => k * r ^ (-s)) ∧
    IsSteadyCreep A v n R (powerField k s) (frontCreep A v n (powerField k s)) ∧
    Tendsto (energyFlux G (powerField k s) (frontCreep A v n (powerField k s))) (𝓝[>] 0) atTop := by
  have hn1 : 0 < n + 1 := by linarith
  have h4 := (lt_div_iff₀ hn1).1 h3
  have hq2 : n * s < 2 := by linarith
  refine ⟨powerField_envelope hk (by linarith) hn1 h3 hR, frontCreep_steady hk hn.le h2 hR, ?_⟩
  have h0 : Tendsto (fun r : ℝ => π * k ^ 2 / G * r ^ (1 - 2 * s)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop (by have := pi_pos; positivity)
  refine tendsto_atTop_mono' _ ?_ h0
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  rw [(power_flux hk hG h2 hq2 hr0).2]
  have := creepConstant_pos h2 hq2
  have : 0 ≤ A / v * k ^ (n + 1) * creepConstant (n * s) * r ^ (2 - (n + 1) * s) := by positivity
  linarith

/-- `n = 2` and the stress `r^(-3/5)`: conditions 1 to 3 hold, and the flux grows without bound. -/
theorem Example.unbounded_flux_applied : IsEnvelope 2 1 (powerField 1 (3 / 5)) (fun r => 1 * r ^ (-(3 / 5) : ℝ)) ∧
    Tendsto (energyFlux 1 (powerField 1 (3 / 5)) (frontCreep 1 1 2 (powerField 1 (3 / 5)))) (𝓝[>] 0) atTop :=
  have h := unbounded_flux (k := 1) (s := 3 / 5) (G := 1) (A := 1) (v := 1) (R := 1) (n := 2) one_pos one_pos
    zero_le_one one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨h.1, h.2.2⟩

/-- **The worked example**: `n = 5`, `s = 1/4`, all constants one. Conditions 1 to 3 of T1 hold, the integral of
condition 3 is 2, and `Φ(r) = (π + C(5/4))·r^(1/2)`. -/
theorem worked_example : IsEnvelope 5 1 (powerField 1 (1 / 4)) (fun r => 1 * r ^ (-(1 / 4) : ℝ)) ∧
    IsSteadyCreep 1 1 5 1 (powerField 1 (1 / 4)) (frontCreep 1 1 5 (powerField 1 (1 / 4))) ∧
    ∫ r in (0 : ℝ)..1, (1 * r ^ (-(1 / 4) : ℝ)) ^ ((5 : ℝ) + 1) * r = 2 ∧
    ∀ r, 0 < r → energyFlux 1 (powerField 1 (1 / 4)) (frontCreep 1 1 5 (powerField 1 (1 / 4))) r
      = (π + creepConstant (5 / 4)) * r ^ (1 / 2 : ℝ) := by
  refine ⟨powerField_envelope one_pos (by norm_num) (by norm_num) (by norm_num) one_pos,
    frontCreep_steady one_pos (by norm_num) (by norm_num) one_pos, ?_, fun r hr => ?_⟩
  · have : ∫ r in (0 : ℝ)..1, (1 * r ^ (-(1 / 4) : ℝ)) ^ ((5 : ℝ) + 1) * r = ∫ r in (0 : ℝ)..1, r ^ (-(1 / 2) : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
      rw [uIoc_of_le zero_le_one] at hr
      rw [one_mul, ← rpow_mul hr.1.le, ← rpow_add_one hr.1.ne']; norm_num
    rw [this, integral_rpow (Or.inl (by norm_num))]; norm_num
  · rw [(power_flux one_pos one_pos (by norm_num) (by norm_num) hr).2]; norm_num; ring

/-- The creep strain of the field is not zero in any direction off the line `y = 0`. -/
theorem unitCreep_pos {q θ : ℝ} (hq : 1 < q) (hs : sin θ ≠ 0) : 0 < ‖unitCreep q θ‖ := by
  have hi : Integrable fun x : ℝ => (√(x ^ 2 + sin θ ^ 2) ^ (-q) : ℝ) • crackAngle ⟨x, sin θ⟩ := by
    refine (rate_integrable (n := 1) (k := 1) (s := q) one_pos (by linarith) hs).congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [rate_powerField one_pos (line_ne_zero hs _), norm_line, one_rpow, one_mul, one_mul]
  have e : (unitCreep q θ).im
      = ∫ x in Ioi (cos θ), √(x ^ 2 + sin θ ^ 2) ^ (-q) * cos ((⟨x, sin θ⟩ : ℂ).arg / 2) := by
    have := ContinuousLinearMap.integral_comp_comm Complex.imCLM (hi.integrableOn (s := Ioi (cos θ)))
    rw [unitCreep, ← Complex.imCLM_apply, ← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [crackAngle]
  have hp : ∀ x : ℝ, 0 < √(x ^ 2 + sin θ ^ 2) ^ (-q) * cos ((⟨x, sin θ⟩ : ℂ).arg / 2) := fun x => by
    have h1 := Complex.neg_pi_lt_arg (⟨x, sin θ⟩ : ℂ)
    have h2 : (⟨x, sin θ⟩ : ℂ).arg < π := lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hs (Complex.arg_eq_pi_iff.1 h).2
    have : 0 < cos ((⟨x, sin θ⟩ : ℂ).arg / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    positivity
  have hi2 : Integrable fun x : ℝ => √(x ^ 2 + sin θ ^ 2) ^ (-q) * cos ((⟨x, sin θ⟩ : ℂ).arg / 2) :=
    ((Complex.imCLM).integrable_comp hi).congr (Eventually.of_forall fun x => by simp [crackAngle])
  have pos : 0 < (unitCreep q θ).im := by
    rw [e, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hp x).le) hi2.integrableOn,
      show Function.support (fun x : ℝ => √(x ^ 2 + sin θ ^ 2) ^ (-q) * cos ((⟨x, sin θ⟩ : ℂ).arg / 2)) = univ from
        eq_univ_of_forall fun x => (hp x).ne', univ_inter]
    simp
  exact pos.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- **Creep strain against elastic strain in the elastic field of a crack**, `s = 1/2`, in a fixed direction. For
`2 < n < 3` the ratio vanishes at the tip, for `n = 3` it is the same at every distance, and for `n > 3` it grows
without bound. -/
theorem strain_ratio_cases {k θ : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 < A) (hv : 0 < v) (hs : sin θ ≠ 0) :
    (∀ n, 2 < n → n < 3 → Tendsto (fun r => ‖frontCreep A v n (powerField k (1 / 2)) (point r θ)‖
      / (‖powerField k (1 / 2) (point r θ)‖ / G)) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ r, 0 < r → ‖frontCreep A v 3 (powerField k (1 / 2)) (point r θ)‖ / (‖powerField k (1 / 2) (point r θ)‖ / G)
      = A * G / v * k ^ 2 * ‖unitCreep (3 / 2) θ‖) ∧
    (∀ n, 3 < n → Tendsto (fun r => ‖frontCreep A v n (powerField k (1 / 2)) (point r θ)‖
      / (‖powerField k (1 / 2) (point r θ)‖ / G)) (𝓝[>] 0) atTop) := by
  have key : ∀ n : ℝ, (fun r => A * G / v * k ^ (n - 1) * r ^ ((3 - n) / 2) * ‖unitCreep (n * (1 / 2)) θ‖) =ᶠ[𝓝[>] 0]
      fun r => ‖frontCreep A v n (powerField k (1 / 2)) (point r θ)‖ / (‖powerField k (1 / 2) (point r θ)‖ / G) := fun n => by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [strain_ratio hk hG hA.le hv hr hs, show 1 - (n - 1) * (1 / 2) = (3 - n) / 2 by ring]
  refine ⟨fun n h2 h3 => ?_, fun r hr => ?_, fun n h3 => ?_⟩
  · refine Tendsto.congr' (key n) ?_
    have t : Tendsto (fun r : ℝ => r ^ ((3 - n) / 2)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuousAt_rpow_const 0 ((3 - n) / 2) (Or.inr (by linarith))).tendsto
      rw [zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (t.const_mul (A * G / v * k ^ (n - 1))).mul_const ‖unitCreep (n * (1 / 2)) θ‖
  · rw [strain_ratio hk hG hA.le hv hr hs, show (1 : ℝ) - (3 - 1) * (1 / 2) = 0 by norm_num, rpow_zero,
      show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast, show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num, mul_one]
  · refine Tendsto.congr' (key n) ?_
    have t : Tendsto (fun r : ℝ => r ^ ((3 - n) / 2)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (show (3 - n) / 2 < 0 by linarith)
    have c : 0 < A * G / v * k ^ (n - 1) := by positivity
    exact (t.const_mul_atTop c).atTop_mul_const (unitCreep_pos (by linarith) hs)

/-- **Limits of the ratio of the strains** for the stress `k·r^(-s)` with `n·s > 1`, in a fixed direction off the line
`y = 0`. The ratio vanishes at the tip for `(n-1)s < 1`, is the same at every distance for `(n-1)s = 1`, and grows without
bound for `(n-1)s > 1`. -/
theorem strain_ratio_limits {k s θ : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 < A) (hv : 0 < v) (hs : sin θ ≠ 0)
    (hns : 1 < n * s) :
    ((n - 1) * s < 1 → Tendsto (fun r => ‖frontCreep A v n (powerField k s) (point r θ)‖
      / (‖powerField k s (point r θ)‖ / G)) (𝓝[>] 0) (𝓝 0)) ∧
    ((n - 1) * s = 1 → ∀ r, 0 < r → ‖frontCreep A v n (powerField k s) (point r θ)‖ / (‖powerField k s (point r θ)‖ / G)
      = A * G / v * k ^ (n - 1) * ‖unitCreep (n * s) θ‖) ∧
    (1 < (n - 1) * s → Tendsto (fun r => ‖frontCreep A v n (powerField k s) (point r θ)‖
      / (‖powerField k s (point r θ)‖ / G)) (𝓝[>] 0) atTop) := by
  have key : (fun r => A * G / v * k ^ (n - 1) * r ^ (1 - (n - 1) * s) * ‖unitCreep (n * s) θ‖) =ᶠ[𝓝[>] 0]
      fun r => ‖frontCreep A v n (powerField k s) (point r θ)‖ / (‖powerField k s (point r θ)‖ / G) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [strain_ratio hk hG hA.le hv hr hs]
  refine ⟨fun h => Tendsto.congr' key ?_, fun h r hr => ?_, fun h => Tendsto.congr' key ?_⟩
  · have t : Tendsto (fun r : ℝ => r ^ (1 - (n - 1) * s)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuousAt_rpow_const 0 (1 - (n - 1) * s) (Or.inr (by linarith))).tendsto
      rw [zero_rpow (by linarith)] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using (t.const_mul (A * G / v * k ^ (n - 1))).mul_const ‖unitCreep (n * s) θ‖
  · rw [strain_ratio hk hG hA.le hv hr hs, h, sub_self, rpow_zero, mul_one]
  · have t : Tendsto (fun r : ℝ => r ^ (1 - (n - 1) * s)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (show 1 - (n - 1) * s < 0 by linarith)
    have c : 0 < A * G / v * k ^ (n - 1) := by positivity
    exact (t.const_mul_atTop c).atTop_mul_const (unitCreep_pos hns hs)

/-- **The same at the limit of condition 3**, `s = 2/(n+1)`: the ratio vanishes at the tip for `1 < n < 3`, is the same at
every distance for `n = 3`, and grows without bound for `n > 3`. -/
theorem strain_ratio_at_limit {k θ : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 < A) (hv : 0 < v) (hs : sin θ ≠ 0) :
    (∀ n, 1 < n → n < 3 → Tendsto (fun r => ‖frontCreep A v n (powerField k (2 / (n + 1))) (point r θ)‖
      / (‖powerField k (2 / (n + 1)) (point r θ)‖ / G)) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ r, 0 < r → ‖frontCreep A v 3 (powerField k (2 / (3 + 1))) (point r θ)‖
      / (‖powerField k (2 / (3 + 1)) (point r θ)‖ / G) = A * G / v * k ^ 2 * ‖unitCreep (3 / 2) θ‖) ∧
    (∀ n, 3 < n → Tendsto (fun r => ‖frontCreep A v n (powerField k (2 / (n + 1))) (point r θ)‖
      / (‖powerField k (2 / (n + 1)) (point r θ)‖ / G)) (𝓝[>] 0) atTop) := by
  have hp : ∀ n : ℝ, 1 < n → 1 < n * (2 / (n + 1)) := fun n h => by
    rw [← mul_div_assoc, one_lt_div (by linarith)]; linarith
  refine ⟨fun n h1 h3 => (strain_ratio_limits hk hG hA hv hs (hp n h1)).1 ?_, fun r hr => ?_,
    fun n h3 => (strain_ratio_limits hk hG hA hv hs (hp n (by linarith))).2.2 ?_⟩
  · rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith
  · rw [(strain_ratio_limits hk hG hA hv hs (hp 3 (by norm_num))).2.1 (by norm_num) r hr,
      show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast, show (3 : ℝ) * (2 / (3 + 1)) = 3 / 2 by norm_num]
  · rw [← mul_div_assoc, one_lt_div (by linarith)]; linarith

/-! ## Finite dissipation alone is not enough: a field with a strip of high stress ahead of the tip -/

/-- the profile of the strip along `x`: a triangle on `1/4 < x < 3/4` with the height 1 -/
noncomputable def tent (x : ℝ) : ℝ := max (1 - |4 * x - 2|) 0

/-- the stress behind the tip, `r^(-a)·max(-cos θ, 0)` -/
noncomputable def behind (a : ℝ) (z : ℂ) : ℝ := ‖z‖ ^ (-a) * max (-z.re / ‖z‖) 0

/-- the stress in the strip, `β(x)·|y|^(-b)` -/
noncomputable def strip (b : ℝ) (z : ℂ) : ℝ := tent z.re * |z.im| ^ (-b)

/-- **The field**: `τ_xz = r^(-a)·max(-cos θ, 0) + β(x)·|y|^(-b)`, `τ_yz = 0`. -/
noncomputable def stripField (a b : ℝ) (z : ℂ) : ℂ := ((behind a z + strip b z : ℝ) : ℂ)

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _
theorem tent_le_one (x : ℝ) : tent x ≤ 1 := max_le (by linarith [abs_nonneg (4 * x - 2)]) zero_le_one
theorem tent_continuous : Continuous tent := by unfold tent; fun_prop
theorem tent_zero {x : ℝ} (h : x ≤ 1 / 4 ∨ 3 / 4 ≤ x) : tent x = 0 := by
  refine max_eq_right ?_
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem behind_nonneg (a : ℝ) (z : ℂ) : 0 ≤ behind a z := mul_nonneg (by positivity) (le_max_right _ _)
theorem strip_nonneg (b : ℝ) (z : ℂ) : 0 ≤ strip b z := mul_nonneg (tent_nonneg _) (by positivity)

theorem behind_le (a : ℝ) (z : ℂ) : behind a z ≤ ‖z‖ ^ (-a) := by
  refine mul_le_of_le_one_right (by positivity) (max_le ?_ zero_le_one)
  rw [neg_div]
  have := abs_le.1 (Complex.abs_re_div_norm_le_one z)
  linarith [this.1]

theorem behind_zero (a : ℝ) {z : ℂ} (h : 0 ≤ z.re) : behind a z = 0 := by
  rw [behind, max_eq_right, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)

theorem strip_le (b : ℝ) (z : ℂ) : strip b z ≤ |z.im| ^ (-b) :=
  mul_le_of_le_one_left (by positivity) (tent_le_one _)

theorem norm_stripField (a b : ℝ) (z : ℂ) : ‖stripField a b z‖ = behind a z + strip b z := by
  rw [stripField, Complex.norm_real, norm_eq_abs, abs_of_nonneg (add_nonneg (behind_nonneg a z) (strip_nonneg b z))]

/-- the two stresses do not overlap -/
theorem add_rpow_split (a b : ℝ) {m : ℝ} (hm : 0 < m) (z : ℂ) :
    (behind a z + strip b z) ^ m = behind a z ^ m + strip b z ^ m := by
  rcases le_total 0 z.re with h | h
  · rw [behind_zero a h, zero_add, zero_rpow hm.ne', zero_add]
  · have : strip b z = 0 := by rw [strip, tent_zero (Or.inl (by linarith)), zero_mul]
    rw [this, add_zero, zero_rpow hm.ne', add_zero]

theorem rate_strip (a b : ℝ) (hn : 0 < n) (z : ℂ) :
    (‖stripField a b z‖ ^ (n - 1) : ℝ) • stripField a b z = ((behind a z ^ n + strip b z ^ n : ℝ) : ℂ) := by
  have h0 := add_nonneg (behind_nonneg a z) (strip_nonneg b z)
  rw [norm_stripField, stripField, Complex.real_smul, ← Complex.ofReal_mul, ← add_rpow_split a b hn z]
  congr 1
  rcases h0.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_rpow hn.ne']
  · rw [← rpow_add_one h.ne', sub_add_cancel]

theorem behind_continuous (a : ℝ) {y : ℝ} (hy : y ≠ 0) : Continuous fun x : ℝ => behind a ⟨x, y⟩ := by
  have hc := (line_continuous y).norm
  have h0 : ∀ x : ℝ, ‖(⟨x, y⟩ : ℂ)‖ ≠ 0 := fun x => norm_ne_zero_iff.2 (line_ne_zero hy x)
  exact (hc.rpow_const fun x => Or.inl (h0 x)).mul ((continuous_neg.div hc h0).max continuous_const)

theorem strip_continuous (b : ℝ) (y : ℝ) : Continuous fun x : ℝ => strip b ⟨x, y⟩ :=
  tent_continuous.mul (continuous_const (y := |y| ^ (-b)))

theorem behind_integrable {a : ℝ} (hn : 0 < n) (ha : 1 < n * a) {y : ℝ} (hy : y ≠ 0) :
    Integrable (fun x : ℝ => behind a ⟨x, y⟩ ^ n) ∧
    ∫ x : ℝ, behind a ⟨x, y⟩ ^ n ≤ 2 ^ (n * a) * (2 / (n * a - 1)) * |y| ^ (1 - n * a) := by
  obtain ⟨h1, h2⟩ := line_integral ha hy
  have hL := h1.const_mul (2 ^ (n * a))
  have hb : ∀ x : ℝ, behind a ⟨x, y⟩ ^ n ≤ 2 ^ (n * a) * (|x| + |y|) ^ (-(n * a)) := fun x => by
    have h3 := rpow_le_rpow (behind_nonneg a ⟨x, y⟩) (behind_le a ⟨x, y⟩) hn.le
    rw [← rpow_mul (norm_nonneg _), norm_line, show -a * n = -(n * a) by ring] at h3
    exact h3.trans (rate_le (by linarith) x hy)
  have hi : Integrable fun x : ℝ => behind a ⟨x, y⟩ ^ n :=
    hL.mono' ((behind_continuous a hy).rpow_const fun _ => Or.inr hn.le).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_eq_abs, abs_of_nonneg (rpow_nonneg (behind_nonneg a _) _)]; exact hb x)
  refine ⟨hi, (integral_mono hi hL hb).trans_eq ?_⟩
  rw [integral_const_mul, h2]; ring

/-- the integral of the `n`-th power of the triangle -/
theorem tent_integral (hn : 0 < n) : Integrable (fun x => tent x ^ n) ∧ ∫ x, tent x ^ n = 1 / (2 * (n + 1)) := by
  have hc : Continuous fun x => tent x ^ n := tent_continuous.rpow_const fun _ => Or.inr hn.le
  have hs : ∀ x, x ∉ Ioc (1 / 4 : ℝ) (3 / 4) → tent x ^ n = 0 := fun x hx => by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rw [tent_zero (hx.imp id le_of_lt), zero_rpow hn.ne']
  have hi : Integrable fun x => tent x ^ n :=
    (integrableOn_iff_integrable_of_support_subset fun x hx => by_contra fun h => hx (hs x h)).1
      ((hc.intervalIntegrable (1 / 4) (3 / 4)).1)
  refine ⟨hi, ?_⟩
  have e0 : ∫ x, tent x ^ n = ∫ x in (1 / 4 : ℝ)..(3 / 4), tent x ^ n := by
    rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  have e1 : ∫ x in (1 / 4 : ℝ)..(1 / 2), tent x ^ n = ∫ x in (1 / 4 : ℝ)..(1 / 2), (4 * x - 1) ^ n :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [tent, abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]; ring_nf
  have e2 : ∫ x in (1 / 2 : ℝ)..(3 / 4), tent x ^ n = ∫ x in (1 / 2 : ℝ)..(3 / 4), (3 - 4 * x) ^ n :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [tent, abs_of_nonneg (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]; ring_nf
  have h01 : ∫ u in (0 : ℝ)..1, u ^ n = 1 / (n + 1) := by
    rw [integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow (by linarith), sub_zero]
  rw [e0, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (1 / 2)) (hc.intervalIntegrable _ _),
    e1, e2, intervalIntegral.integral_comp_mul_sub (fun u : ℝ => u ^ n) four_ne_zero,
    intervalIntegral.integral_comp_sub_mul (fun u : ℝ => u ^ n) four_ne_zero]
  norm_num [h01]
  field_simp; ring

theorem strip_integrable (b : ℝ) (hn : 0 < n) (y : ℝ) : Integrable (fun x : ℝ => strip b ⟨x, y⟩ ^ n) ∧
    ∫ x : ℝ, strip b ⟨x, y⟩ ^ n = 1 / (2 * (n + 1)) * |y| ^ (-(n * b)) := by
  obtain ⟨h1, h2⟩ := tent_integral hn
  have e : (fun x : ℝ => strip b ⟨x, y⟩ ^ n) = fun x => tent x ^ n * |y| ^ (-(n * b)) := by
    funext x
    rw [strip, mul_rpow (tent_nonneg _) (by positivity), ← rpow_mul (abs_nonneg _), show -b * n = -(n * b) by ring]
  rw [e]
  exact ⟨h1.mul_const _, by rw [integral_mul_const, h2]⟩

/-- The creep strain of the field for `A = v = 1`. -/
theorem strip_creep {a b : ℝ} (hn : 0 < n) (ha : 1 < n * a) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    frontCreep 1 1 n (stripField a b) ⟨x, y⟩
      = (((∫ u in Ioi x, behind a ⟨u, y⟩ ^ n) + ∫ u in Ioi x, strip b ⟨u, y⟩ ^ n : ℝ) : ℂ) := by
  rw [frontCreep, div_one, one_smul]
  simp only [rate_strip a b hn]
  rw [integral_complex_ofReal, integral_add (behind_integrable hn ha hy).1.integrableOn
    (strip_integrable b hn y).1.integrableOn]

/-- behind the strip the material has crept in the whole strip -/
theorem strip_passed (b : ℝ) (hn : 0 < n) {x y : ℝ} (hx : x ≤ 1 / 4) :
    ∫ u in Ioi x, strip b ⟨u, y⟩ ^ n = 1 / (2 * (n + 1)) * |y| ^ (-(n * b)) := by
  rw [← (strip_integrable b hn y).2]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  have h : u ≤ x := not_lt.1 hu
  rw [strip, tent_zero (Or.inl (h.trans hx)), zero_mul, zero_rpow hn.ne']

/-- On a circle of radius `r < 1/4` the flux per unit angle is `(s²·m/2 + s·m·c)·r`, with `m = max(-cos θ, 0)`, the
stress `s = r^(-a)·m` and the creep strain `c`. All terms are positive. -/
theorem strip_density {a b : ℝ} (hn : 0 < n) (ha : 1 < n * a) {r θ : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4)
    (hs : sin θ ≠ 0) :
    fluxDensity 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) r θ
      = (r ^ (-a)) ^ 2 * max (-cos θ) 0 ^ 3 / 2 * r + r ^ (-a) * max (-cos θ) 0 ^ 2
        * ((∫ u in Ioi (r * cos θ), behind a ⟨u, r * sin θ⟩ ^ n)
          + 1 / (2 * (n + 1)) * |r * sin θ| ^ (-(n * b))) * r := by
  have hx : r * cos θ ≤ 1 / 4 := by nlinarith [cos_le_one θ]
  have hy : r * sin θ ≠ 0 := mul_ne_zero hr.ne' hs
  have h1 : behind a (point r θ) = r ^ (-a) * max (-cos θ) 0 := by
    rw [behind, norm_point hr.le, show (point r θ).re = r * cos θ from rfl, ← mul_neg, mul_div_cancel_left₀ _ hr.ne']
  have h2 : strip b (point r θ) = 0 := by
    rw [strip, show (point r θ).re = r * cos θ from rfl, tent_zero (Or.inl hx), zero_mul]
  have h3 : stripField a b (point r θ) = ((r ^ (-a) * max (-cos θ) 0 : ℝ) : ℂ) := by
    rw [stripField, h1, h2, add_zero]
  have h4 := strip_creep (b := b) hn ha (r * cos θ) hy
  rw [strip_passed b hn hx] at h4
  rw [fluxDensity, h3, show point r θ = ⟨r * cos θ, r * sin θ⟩ from rfl, h4, Complex.norm_real, norm_eq_abs, sq_abs]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  have h5 : max (-cos θ) 0 * cos θ = -max (-cos θ) 0 ^ 2 := by
    rcases le_total 0 (cos θ) with h | h
    · rw [max_eq_right (by linarith)]; simp
    · rw [max_eq_left (by linarith)]; ring
  have h6 : max (-cos θ) 0 ^ 2 * cos θ = -max (-cos θ) 0 ^ 3 := by rw [sq, mul_assoc, h5]; ring
  set m := max (-cos θ) 0
  set N := ∫ u in Ioi (r * cos θ), behind a ⟨u, r * sin θ⟩ ^ n
  set S := 1 / (2 * (n + 1)) * |r * sin θ| ^ (-(n * b))
  linear_combination (-(r ^ (-a)) ^ 2 * r / 2) * h6 - (r ^ (-a) * r * (N + S)) * h5

theorem cos_part : ∫ θ in (-π)..π, max (-cos θ) 0 ^ 2 = π / 2 := by
  have hc : Continuous fun θ : ℝ => max (-cos θ) 0 ^ 2 := by fun_prop
  have hs : Continuous fun θ : ℝ => cos θ ^ 2 := by fun_prop
  have hp := pi_pos
  have z : ∀ θ ∈ Icc (-(π / 2)) (π / 2), max (-cos θ) 0 ^ 2 = 0 := fun θ hθ => by
    rw [max_eq_right (by linarith [cos_nonneg_of_mem_Icc hθ])]; norm_num
  have w1 : ∀ θ ∈ Icc (-π) (-(π / 2)), max (-cos θ) 0 ^ 2 = cos θ ^ 2 := fun θ hθ => by
    have : cos θ ≤ 0 := by
      rw [← cos_neg]; exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.2]) (by linarith [hθ.1])
    rw [max_eq_left (by linarith)]; ring
  have w2 : ∀ θ ∈ Icc (π / 2) π, max (-cos θ) 0 ^ 2 = cos θ ^ 2 := fun θ hθ => by
    have : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
    rw [max_eq_left (by linarith)]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) (-(π / 2))) (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-(π / 2)) (π / 2)) (hc.intervalIntegrable _ _)]
  have i1 := intervalIntegral.integral_congr (μ := volume) (a := -π) (b := -(π / 2)) (f := fun θ => max (-cos θ) 0 ^ 2)
    (g := fun θ => cos θ ^ 2) fun θ hθ => w1 θ (by rwa [uIcc_of_le (by linarith)] at hθ)
  have i2 := intervalIntegral.integral_congr (μ := volume) (a := -(π / 2)) (b := π / 2) (f := fun θ => max (-cos θ) 0 ^ 2)
    (g := fun _ => 0) fun θ hθ => z θ (by rwa [uIcc_of_le (by linarith)] at hθ)
  have i3 := intervalIntegral.integral_congr (μ := volume) (a := π / 2) (b := π) (f := fun θ => max (-cos θ) 0 ^ 2)
    (g := fun θ => cos θ ^ 2) fun θ hθ => w2 θ (by rwa [uIcc_of_le (by linarith)] at hθ)
  rw [i1, i2, i3, integral_cos_sq, integral_cos_sq]
  simp; ring

/-- **Lower bound of the flux**: `Φ(r) ≥ π/(4(n+1))·r^(1-a-nb)` for `r < 1/4`, and the integral `Φ(r)` exists. -/
theorem strip_flux_ge {a b : ℝ} (hn : 1 < n) (ha : 1 < n * a) (ha2 : n * a < 2) (hb : 0 < b) (hb1 : n * b < 1)
    {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) :
    IntervalIntegrable (fluxDensity 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) r) volume (-π) π ∧
    π / (4 * (n + 1)) * r ^ (1 - a - n * b)
      ≤ energyFlux 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) r := by
  have hn0 : 0 < n := by linarith
  have hπ : -π ≤ π := by linarith [pi_pos]
  set B := 1 / (2 * (n + 1)) with hB
  have hB0 : 0 < B := by positivity
  set m : ℝ → ℝ := fun θ => max (-cos θ) 0 with hm
  have hm0 : ∀ θ, 0 ≤ m θ := fun θ => le_max_right _ _
  have hm1 : ∀ θ, m θ ≤ 1 := fun θ => max_le (by linarith [neg_one_le_cos θ]) zero_le_one
  set N : ℝ → ℝ := fun θ => ∫ u in Ioi (r * cos θ), behind a ⟨u, r * sin θ⟩ ^ n with hN
  have hN0 : ∀ θ, 0 ≤ N θ := fun θ => integral_nonneg fun u => rpow_nonneg (behind_nonneg a _) _
  have hNle : ∀ θ, sin θ ≠ 0 → N θ ≤ 2 ^ (n * a) * (2 / (n * a - 1)) * |r * sin θ| ^ (1 - n * a) := fun θ hs => by
    have := behind_integrable hn0 ha (mul_ne_zero hr.ne' hs)
    exact (setIntegral_le_integral this.1 (Eventually.of_forall fun u => rpow_nonneg (behind_nonneg a _) _)).trans this.2
  have hNm : Measurable N := by
    have hg : Measurable fun w : ℝ × ℝ => behind a ⟨w.2, r * sin w.1⟩ ^ n := by
      have h1 : Measurable (behind a) := by unfold behind; fun_prop
      exact (h1.comp (Complex.equivRealProdCLM.symm.continuous.measurable.comp
        (by fun_prop : Measurable fun w : ℝ × ℝ => (w.2, r * sin w.1)))).pow_const n
    have hS : MeasurableSet {w : ℝ × ℝ | r * cos w.1 < w.2} := measurableSet_lt (by fun_prop) measurable_snd
    have := (hg.indicator hS).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    convert this.measurable using 1
    funext θ
    rw [hN]; dsimp only; rw [← integral_indicator measurableSet_Ioi]; rfl
  set g : ℝ → ℝ := fun θ => (r ^ (-a)) ^ 2 * m θ ^ 3 / 2 * r
    + r ^ (-a) * m θ ^ 2 * (N θ + B * |r * sin θ| ^ (-(n * b))) * r with hg
  have hgm : Measurable g := by
    have : Measurable m := by rw [hm]; fun_prop
    fun_prop
  have e : ∀ᵐ θ : ℝ, fluxDensity 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) r θ = g θ := by
    filter_upwards [ae_sin_ne_zero] with θ hs
    exact strip_density hn0 ha hr hr4 hs
  have j1 := (sine_integral_le (p := 2 - n * a) (by linarith) (by linarith)).1
  have j2 := (sine_integral_le (p := 1 - n * b) (by linarith) (by nlinarith)).1
  have hgi : IntervalIntegrable g volume (-π) π := by
    set K := 2 ^ (n * a) * (2 / (n * a - 1)) * r ^ (1 - n * a) with hK
    have hK0 : 0 < K := by have : 0 < n * a - 1 := by linarith
                           positivity
    refine ((intervalIntegrable_const (c := (r ^ (-a)) ^ 2 / 2 * r)).add
      ((j1.const_mul (r ^ (-a) * r * K)).add (j2.const_mul (r ^ (-a) * r * (B * r ^ (-(n * b))))))).mono_fun'
      hgm.aestronglyMeasurable ?_
    rw [uIoc_of_le hπ]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [ae_sin_ne_zero] with θ hs _
    have h1 := hNle θ hs
    rw [abs_mul, abs_of_pos hr, mul_rpow hr.le (abs_nonneg _)] at h1
    have h0 : 0 ≤ g θ := by have := hm0 θ; have := hN0 θ; rw [hg]; positivity
    rw [norm_eq_abs, abs_of_nonneg h0, hg]
    dsimp only
    rw [abs_mul, abs_of_pos hr, mul_rpow hr.le (abs_nonneg _), show 2 - n * a - 1 = 1 - n * a by ring,
      show 1 - n * b - 1 = -(n * b) by ring]
    have h2 : m θ ^ 3 ≤ 1 := pow_le_one₀ (hm0 θ) (hm1 θ)
    have h3 : m θ ^ 2 ≤ 1 := pow_le_one₀ (hm0 θ) (hm1 θ)
    have h4 := hN0 θ
    have s1 : (r ^ (-a)) ^ 2 * m θ ^ 3 / 2 * r ≤ (r ^ (-a)) ^ 2 * 1 / 2 * r := by gcongr
    have s2 : r ^ (-a) * m θ ^ 2 * (N θ + B * (r ^ (-(n * b)) * |sin θ| ^ (-(n * b)))) * r
        ≤ r ^ (-a) * 1 * (2 ^ (n * a) * (2 / (n * a - 1)) * (r ^ (1 - n * a) * |sin θ| ^ (1 - n * a))
          + B * (r ^ (-(n * b)) * |sin θ| ^ (-(n * b)))) * r := by gcongr
    refine (add_le_add s1 s2).trans_eq ?_
    rw [hK]; ring
  refine ⟨hgi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 (by filter_upwards [e] with θ h _ using h.symm)), ?_⟩
  rw [energyFlux, intervalIntegral.integral_congr_ae (by filter_upwards [e] with θ h _ using h)]
  have h1 : π / (4 * (n + 1)) * r ^ (1 - a - n * b) = ∫ θ in (-π)..π, B * r ^ (1 - a - n * b) * m θ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, cos_part, hB]; field_simp; ring
  rw [h1]
  refine intervalIntegral.integral_mono_ae hπ ((by rw [hm]; fun_prop : Continuous fun θ => B * r ^ (1 - a - n * b) * m θ ^ 2).intervalIntegrable _ _)
    hgi ?_
  filter_upwards [ae_sin_ne_zero] with θ hs
  have h2 : r ^ (1 - a - n * b) = r ^ (-a) * r ^ (-(n * b)) * r := by
    rw [← rpow_add hr, ← rpow_add_one hr.ne']; congr 1; ring
  have h3 : 1 ≤ |sin θ| ^ (-(n * b)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.2 hs) (abs_sin_le_one θ) (by nlinarith)
  have h4 := hN0 θ
  have h5 := hm0 θ
  rw [h2, hg]
  dsimp only
  rw [abs_mul, abs_of_pos hr, mul_rpow hr.le (abs_nonneg _)]
  have h6 : B * (r ^ (-a) * r ^ (-(n * b)) * r) * m θ ^ 2 * 1
      ≤ B * (r ^ (-a) * r ^ (-(n * b)) * r) * m θ ^ 2 * |sin θ| ^ (-(n * b)) := by gcongr
  have h7 : 0 ≤ (r ^ (-a)) ^ 2 * m θ ^ 3 / 2 * r := by positivity
  have h8 : 0 ≤ r ^ (-a) * m θ ^ 2 * N θ * r := by positivity
  nlinarith

/-- The creep law and a bounded creep strain at the front of the disc of radius 1. -/
theorem strip_steady {a b : ℝ} (hn : 1 ≤ n) (ha : 1 < n * a) (hb : 0 < b) :
    IsSteadyCreep 1 1 n 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) where
  flow x y hy _ := by
    have hn0 : 0 < n := by linarith
    refine frontCreep_flow hn ?_ ?_ x
    · exact Complex.continuous_ofReal.comp ((behind_continuous a hy).add (strip_continuous b y))
    · simp only [rate_strip a b hn0]
      exact ((behind_integrable hn0 ha hy).1.add (strip_integrable b hn0 y).1).ofReal
  entry := by
    have hn0 : 0 < n := by linarith
    refine ⟨1 / (2 * (n + 1)) * (1 / 2 : ℝ) ^ (-(n * b)), fun y hy hy1 => ?_⟩
    have hX : 0 ≤ √((1 : ℝ) ^ 2 - y ^ 2) := sqrt_nonneg _
    have h1 : ∫ u in Ioi √((1 : ℝ) ^ 2 - y ^ 2), behind a ⟨u, y⟩ ^ n = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
        have h0 : (0 : ℝ) ≤ (⟨u, y⟩ : ℂ).re := hX.trans (le_of_lt hu)
        rw [behind_zero a h0, zero_rpow hn0.ne']
    rw [strip_creep hn0 ha _ hy, h1, zero_add, Complex.norm_real, norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun u => rpow_nonneg (strip_nonneg b _) _)]
    rcases le_total |y| (1 / 2) with h | h
    · have h2 : 3 / 4 ≤ √((1 : ℝ) ^ 2 - y ^ 2) := by
        refine le_sqrt_of_sq_le ?_
        have : y ^ 2 ≤ (1 / 2) ^ 2 := by rw [← sq_abs y]; gcongr
        linarith
      rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
        rw [strip, tent_zero (Or.inr (h2.trans (le_of_lt hu))), zero_mul, zero_rpow hn0.ne']]
      positivity
    · refine (setIntegral_le_integral (strip_integrable b hn0 y).1
        (Eventually.of_forall fun u => rpow_nonneg (strip_nonneg b _) _)).trans ?_
      rw [(strip_integrable b hn0 y).2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact rpow_le_rpow_of_nonpos (by norm_num) h (by nlinarith)

theorem integrable_abs_line {e : ℝ} (he : e < 1) : IntegrableOn (fun x : ℝ => |x| ^ (-e)) (Icc (-1) 1) := by
  have h0 : IntegrableOn (fun x : ℝ => x ^ (-e)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
  have h1 := h0.integrable_indicator measurableSet_Ioo
  have h2 := (integrable_abs_comp h1.integrableOn).integrableOn (s := Ioo (-1) 1)
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  refine h2.congr ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
  filter_upwards [(measure_singleton (0 : ℝ) : volume {(0 : ℝ)} = 0) |> compl_mem_ae_iff.2] with x hx hx1
  exact indicator_of_mem (⟨abs_pos.2 hx, abs_lt.2 hx1⟩ : |x| ∈ Ioo (0 : ℝ) 1) _

/-- **The dissipation of the field is finite**: `|τ|^(n+1)` is integrable over the disc of radius 1. -/
theorem strip_dissipation {a b : ℝ} (hn : 0 < n) (ha0 : 0 < a) (ha : (n + 1) * a < 2) (hb : (n + 1) * b < 1) :
    IntegrableOn (fun p : ℝ × ℝ => ‖stripField a b ⟨p.1, p.2⟩‖ ^ (n + 1)) {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  have hsub : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := fun p hp => by
    have h : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
    exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2])),
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1]))⟩
  refine IntegrableOn.mono_set ?_ hsub
  set e := (n + 1) * a / 2 with he
  have i1 : IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (-e) * |p.2| ^ (-e)) (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrable_abs_line (by rw [he]; linarith)).mul_prod (integrable_abs_line (by rw [he]; linarith))
  have i2 : IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) * |p.2| ^ (-((n + 1) * b))) (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrable_const (μ := volume.restrict (Icc (-1 : ℝ) 1)) (1 : ℝ)).mul_prod (integrable_abs_line hb)
  have hm : Measurable fun p : ℝ × ℝ => ‖stripField a b ⟨p.1, p.2⟩‖ ^ (n + 1) := by
    have h1 : Measurable (behind a) := by unfold behind; fun_prop
    have h2 : Measurable (strip b) := by
      have := tent_continuous.measurable
      unfold strip; fun_prop
    simp only [norm_stripField]
    exact ((h1.add h2).comp Complex.equivRealProdCLM.symm.continuous.measurable).pow_const _
  refine (i1.add i2).mono' hm.aestronglyMeasurable ?_
  have l1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_const).compl).2
      (by filter_upwards [(measure_singleton (0 : ℝ) : volume {(0 : ℝ)} = 0) |> compl_mem_ae_iff.2] with x hx
          exact Eventually.of_forall fun _ => hx)
  have l2 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).2
      (Eventually.of_forall fun _ => (measure_singleton (0 : ℝ) : volume {(0 : ℝ)} = 0) |> compl_mem_ae_iff.2)
  filter_upwards [ae_restrict_of_ae l1, ae_restrict_of_ae l2] with p hp1 hp2
  have hn1 : 0 < n + 1 := by linarith
  have q1 := abs_pos.2 hp1
  have q2 := abs_pos.2 hp2
  rw [norm_stripField, add_rpow_split a b hn1, norm_eq_abs,
    abs_of_nonneg (add_nonneg (rpow_nonneg (behind_nonneg a _) _) (rpow_nonneg (strip_nonneg b _) _))]
  refine add_le_add ?_ ?_
  · have h1 := rpow_le_rpow (behind_nonneg a ⟨p.1, p.2⟩) (behind_le a ⟨p.1, p.2⟩) hn1.le
    have h2 : (|p.1| * |p.2|) ^ (1 / 2 : ℝ) ≤ ‖(⟨p.1, p.2⟩ : ℂ)‖ := by
      rw [norm_line, ← sqrt_eq_rpow]
      exact sqrt_le_sqrt (by nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - |p.2|), mul_pos q1 q2])
    refine h1.trans ?_
    rw [← rpow_mul (norm_nonneg _)]
    refine (rpow_le_rpow_of_nonpos (by positivity) h2 (by nlinarith)).trans_eq ?_
    rw [← rpow_mul (by positivity), mul_rpow q1.le q2.le, he]
    ring_nf
  · have h1 := rpow_le_rpow (strip_nonneg b ⟨p.1, p.2⟩) (strip_le b ⟨p.1, p.2⟩) hn1.le
    refine h1.trans_eq ?_
    dsimp only
    rw [← rpow_mul (abs_nonneg _), one_mul]; ring_nf

/-- **No envelope**: no function of the distance that does not increase lies above the stress. -/
theorem strip_no_envelope {a b : ℝ} (hb : 0 < b) (T : ℝ → ℝ) (hT : AntitoneOn T (Ioc 0 1)) :
    ¬∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ 1 → ‖stripField a b z‖ ≤ T ‖z‖ := by
  intro H
  have h0 : Tendsto (fun y : ℝ => y ^ (-b)) (𝓝[>] 0) atTop := tendsto_rpow_neg_nhdsGT_zero (by linarith)
  obtain ⟨y, hy, hy2⟩ := ((h0.eventually_gt_atTop (T (1 / 2))).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have h1 : ‖(⟨1 / 2, y⟩ : ℂ)‖ ≤ 1 := by
    rw [norm_line]; exact sqrt_le_one.2 (by nlinarith [hy2.1, hy2.2])
  have h2 : (1 / 2 : ℝ) ≤ ‖(⟨1 / 2, y⟩ : ℂ)‖ := by
    rw [norm_line]; exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
  have h3 := H ⟨1 / 2, y⟩ hy2.1.ne' h1
  have h4 := hT ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ h2
  rw [norm_stripField, behind_zero a (by norm_num), zero_add, strip] at h3
  norm_num [tent, abs_of_pos hy2.1] at h3 h4 hy
  linarith

/-- **Finite dissipation of the field does not replace condition 3.** Let `n > 1` and
`1/n < a < 2/(n+1)`, `b < 1/(n+1)`, `a + n·b > 1`. Then the field satisfies conditions 1 and 2 of T1 in the disc of
radius 1 and has a finite dissipation there, no envelope exists, and the flux grows without bound. -/
theorem finite_dissipation_not_enough {a b : ℝ} (hn : 1 < n) (ha : 1 < n * a) (ha2 : (n + 1) * a < 2)
    (hb1 : (n + 1) * b < 1) (hab : 1 < a + n * b) :
    IsSteadyCreep 1 1 n 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) ∧
    IntegrableOn (fun p : ℝ × ℝ => ‖stripField a b ⟨p.1, p.2⟩‖ ^ (n + 1)) {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
    (∀ T : ℝ → ℝ, AntitoneOn T (Ioc 0 1) → ¬∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ 1 → ‖stripField a b z‖ ≤ T ‖z‖) ∧
    Tendsto (energyFlux 1 (stripField a b) (frontCreep 1 1 n (stripField a b))) (𝓝[>] 0) atTop := by
  have ha0 : 0 < a := by by_contra h; nlinarith
  have ha1 : a < 1 := by nlinarith
  have hb : 0 < b := by by_contra h; nlinarith
  refine ⟨strip_steady hn.le ha hb, strip_dissipation (by linarith) ha0 ha2 hb1,
    fun T hT => strip_no_envelope hb T hT, ?_⟩
  have h0 : Tendsto (fun r : ℝ => π / (4 * (n + 1)) * r ^ (1 - a - n * b)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop (by have := pi_pos; positivity)
  refine tendsto_atTop_mono' _ ?_ h0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
  exact (strip_flux_ge hn ha (by linarith) hb (by linarith) hr.1 hr.2).2

/-- **For every `n > 1` such a field exists**, also for `n ≥ 3`. -/
theorem exists_strip (hn : 1 < n) : ∃ a b : ℝ, 1 < n * a ∧ (n + 1) * a < 2 ∧ (n + 1) * b < 1 ∧ 1 < a + n * b := by
  have h1 : 0 < n + 1 := by linarith
  obtain ⟨t, ht, ht1⟩ : ∃ t : ℝ, max ((n + 1) / (2 * n)) ((n + 1) / (n + 2)) < t ∧ t < 1 :=
    exists_between (max_lt ((div_lt_one (by linarith)).2 (by linarith)) ((div_lt_one (by linarith)).2 (by linarith)))
  have t1 := (div_lt_iff₀ (by linarith)).1 ((le_max_left _ _).trans_lt ht)
  have t2 := (div_lt_iff₀ (by linarith)).1 ((le_max_right _ _).trans_lt ht)
  refine ⟨2 * t / (n + 1), t / (n + 1), ?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, lt_div_iff₀ h1]; linarith
  · rw [mul_div_cancel₀ _ h1.ne']; linarith
  · rw [mul_div_cancel₀ _ h1.ne']; exact ht1
  · rw [← mul_div_assoc, ← add_div, lt_div_iff₀ h1]; linarith

/-- The case drawn in the book: `n = 4`, `a = 0.38`, `b = 0.18`. -/
theorem Example.finite_dissipation_not_enough_applied : Tendsto (energyFlux 1 (stripField 0.38 0.18) (frontCreep 1 1 4 (stripField 0.38 0.18))) (𝓝[>] 0) atTop :=
  (finite_dissipation_not_enough (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2

/-- The field is not in equilibrium: with `τ_yz = 0` the stress `τ_xz` would have to be constant along `x`, and at
`x = 3/8` it has the slope `4·|y|^(-b)`. -/
theorem strip_gradient (a b : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun x : ℝ => (stripField a b ⟨x, y⟩).re) (4 * |y| ^ (-b)) (3 / 8) ∧ 0 < 4 * |y| ^ (-b) := by
  refine ⟨?_, by have := abs_pos.2 hy; positivity⟩
  have h : HasDerivAt (fun x : ℝ => (4 * x - 1) * |y| ^ (-b)) (4 * |y| ^ (-b)) (3 / 8) := by
    have := (((hasDerivAt_id' (3 / 8 : ℝ)).const_mul 4).sub_const 1).mul_const (|y| ^ (-b))
    simpa using this
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (1 / 4 : ℝ) < 3 / 8 by norm_num) (show (3 / 8 : ℝ) < 1 / 2 by norm_num)] with x hx
  have h1 : behind a ⟨x, y⟩ = 0 := behind_zero a (by simp only; linarith [hx.1])
  have h2 : tent x = 4 * x - 1 := by
    unfold tent; rw [abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]; ring
  simp only [stripField, h1, strip, h2, zero_add, Complex.ofReal_re]

/-! ## Energy balance -/

/-- A point of the plane in polar coordinates. -/
noncomputable def pol (r θ : ℝ) : ℝ × ℝ := (r * cos θ, r * sin θ)

/-- The flux of a vector field `(V, W)` through the circle of radius `r`. -/
noncomputable def circleFlux (V W : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (-π)..π, (V (pol r θ) * cos θ + W (pol r θ) * sin θ) * r

theorem pol_deriv (r θ : ℝ) : HasFDerivAt (fun q : ℝ × ℝ => pol q.1 q.2)
    ((cos θ • ContinuousLinearMap.fst ℝ ℝ ℝ - (r * sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (sin θ • ContinuousLinearMap.fst ℝ ℝ ℝ + (r * cos θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (r, θ) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := hasFDerivAt_snd
  have hc := h2.cos
  have hs := h2.sin
  refine HasFDerivAt.prodMk ((h1.mul hc).congr_fderiv ?_) ((h1.mul hs).congr_fderiv ?_)
  · ext <;> simp
  · ext <;> simp

/-- Divergence in polar coordinates. -/
theorem polar_divergence {V W : ℝ × ℝ → ℝ} {V' W' : ℝ × ℝ →L[ℝ] ℝ} {r θ : ℝ}
    (hV : HasFDerivAt V V' (pol r θ)) (hW : HasFDerivAt W W' (pol r θ)) :
    ∃ P' Q' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => (V (pol q.1 q.2) * cos q.2 + W (pol q.1 q.2) * sin q.2) * q.1) P' (r, θ) ∧
      HasFDerivAt (fun q : ℝ × ℝ => W (pol q.1 q.2) * cos q.2 - V (pol q.1 q.2) * sin q.2) Q' (r, θ) ∧
      P' (1, 0) + Q' (0, 1) = r * (V' (1, 0) + W' (0, 1)) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) := hasFDerivAt_snd
  have hc := h2.cos
  have hs := h2.sin
  have cV := HasFDerivAt.comp (f := fun q : ℝ × ℝ => pol q.1 q.2) (r, θ) hV (pol_deriv r θ)
  have cW := HasFDerivAt.comp (f := fun q : ℝ × ℝ => pol q.1 q.2) (r, θ) hW (pol_deriv r θ)
  refine ⟨_, _, (((cV.mul hc).add (cW.mul hs)).mul h1), ((cW.mul hc).sub (cV.mul hs)), ?_⟩
  have lin : ∀ (L : ℝ × ℝ →L[ℝ] ℝ) (x y : ℝ), L (x, y) = x * L (1, 0) + y * L (0, 1) := fun L x y => by
    have : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp [lin V' (cos θ) (sin θ), lin W' (cos θ) (sin θ), lin V' (-(r * sin θ)) (r * cos θ),
    lin W' (-(r * sin θ)) (r * cos θ)]
  linear_combination (r * V' (1, 0) + r * W' (0, 1)) * sin_sq_add_cos_sq θ

/-- The divergence theorem on a rectangle whose lower and upper edge are cut off by `h`. -/
theorem cut_rectangle {P Q E : ℝ × ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hd : ∀ q : ℝ × ℝ, q.1 ∈ Icc a b → q.2 ∈ Ioo α β → ∃ P' Q' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt P P' q ∧ HasFDerivAt Q Q' q ∧ P' (1, 0) + Q' (0, 1) = E q)
    (hE : IntegrableOn E (Icc a b ×ˢ Icc α β)) {h : ℝ} (h0 : 0 < h) (h1 : α + h ≤ β - h) :
    ∫ q in Icc a b ×ˢ Icc (α + h) (β - h), E q
      = (∫ r in a..b, (Q (r, β - h) - Q (r, α + h)))
        + ((∫ θ in (α + h)..(β - h), P (b, θ)) - ∫ θ in (α + h)..(β - h), P (a, θ)) := by
  classical
  choose! P' Q' hP hQ hPQ using hd
  have hin : ∀ q : ℝ × ℝ, q ∈ Icc a b ×ˢ Icc (α + h) (β - h) → q.1 ∈ Icc a b ∧ q.2 ∈ Ioo α β := fun q hq =>
    ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hprod : Icc ((a, α + h) : ℝ × ℝ) (b, β - h) = Icc a b ×ˢ Icc (α + h) (β - h) := (Icc_prod_Icc _ _ _ _).symm
  have hm : MeasurableSet (Icc a b ×ˢ Icc (α + h) (β - h)) := measurableSet_Icc.prod measurableSet_Icc
  have hcongr : EqOn (fun q => P' q (1, 0) + Q' q (0, 1)) E (Icc a b ×ˢ Icc (α + h) (β - h)) := fun q hq =>
    hPQ q (hin q hq).1 (hin q hq).2
  have hc : ∀ y ∈ Ioo α β, ContinuousOn (fun r => Q (r, y)) (Icc a b) := fun y hy r hr =>
    (ContinuousAt.comp (f := fun s : ℝ => (s, y)) (hQ (r, y) hr hy).continuousAt (by fun_prop)).continuousWithinAt
  have := integral_divergence_prod_Icc_of_hasFDerivAt_of_le P Q P' Q' (a, α + h) (b, β - h) ⟨hab, h1⟩
    (fun q hq => (hP q (hin q (hprod ▸ hq)).1 (hin q (hprod ▸ hq)).2).continuousAt.continuousWithinAt)
    (fun q hq => (hQ q (hin q (hprod ▸ hq)).1 (hin q (hprod ▸ hq)).2).continuousAt.continuousWithinAt)
    (fun q hq => hP q (Ioo_subset_Icc_self hq.1) ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
    (fun q hq => hQ q (Ioo_subset_Icc_self hq.1) ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
    (by rw [hprod]
        exact ((hE.mono_set (Set.prod_mono le_rfl (Icc_subset_Icc (by linarith) (by linarith)))).congr_fun hcongr.symm hm))
  rw [hprod, setIntegral_congr_fun hm hcongr] at this
  rw [this, intervalIntegral.integral_sub]
  · ring
  · exact (uIcc_of_le hab ▸ hc _ ⟨by linarith, by linarith⟩).intervalIntegrable
  · exact (uIcc_of_le hab ▸ hc _ ⟨by linarith, by linarith⟩).intervalIntegrable

theorem cut_limit {E : ℝ × ℝ → ℝ} {a b α β : ℝ} (hE : IntegrableOn E (Icc a b ×ˢ Icc α β)) :
    Tendsto (fun h => ∫ q in Icc a b ×ˢ Icc (α + h) (β - h), E q) (𝓝[>] 0) (𝓝 (∫ q in Icc a b ×ˢ Icc α β, E q)) := by
  have hS : MeasurableSet (Icc a b ×ˢ Icc α β) := measurableSet_Icc.prod measurableSet_Icc
  have hSh : ∀ h : ℝ, MeasurableSet (Icc a b ×ˢ Icc (α + h) (β - h)) := fun h => measurableSet_Icc.prod measurableSet_Icc
  simp only [← integral_indicator hS, ← integral_indicator (hSh _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖(Icc a b ×ˢ Icc α β).indicator E q‖) ?_ ?_
    (hE.integrable_indicator hS).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have h0 : 0 < h := hh
    exact ((hE.mono_set (Set.prod_mono le_rfl (Icc_subset_Icc (by linarith) (by linarith)))).integrable_indicator
      (hSh h)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have h0 : 0 < h := hh
    refine Eventually.of_forall fun q => ?_
    exact norm_indicator_le_of_subset (Set.prod_mono le_rfl (Icc_subset_Icc (by linarith) (by linarith))) E q
  · have n1 : ∀ y : ℝ, ∀ᵐ q : ℝ × ℝ, q.2 ≠ y := fun y => by
      rw [Measure.volume_eq_prod]
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).2
        (Eventually.of_forall fun _ => (measure_singleton y : volume {y} = 0) |> compl_mem_ae_iff.2)
    filter_upwards [n1 α, n1 β] with q hα hβ
    refine tendsto_const_nhds.congr' ?_
    by_cases hq : q ∈ Icc a b ×ˢ Icc α β
    · have l1 : 0 < q.2 - α := sub_pos.2 (lt_of_le_of_ne hq.2.1 (Ne.symm hα))
      have l2 : 0 < β - q.2 := sub_pos.2 (lt_of_le_of_ne hq.2.2 hβ)
      filter_upwards [Ioo_mem_nhdsGT (lt_min l1 l2)] with h hh
      have m1 := (lt_min_iff.1 hh.2).1
      have m2 := (lt_min_iff.1 hh.2).2
      rw [indicator_of_mem hq, indicator_of_mem]
      exact ⟨hq.1, by linarith, by linarith⟩
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have h0 : 0 < h := hh
      rw [indicator_of_notMem hq, indicator_of_notMem]
      exact fun h2 => hq ⟨h2.1, by linarith [h2.2.1], by linarith [h2.2.2]⟩

theorem cut_line {f : ℝ → ℝ} {α β : ℝ} (hf : IntervalIntegrable f volume α β) (hαβ : α < β) :
    Tendsto (fun h => ∫ θ in (α + h)..(β - h), f θ) (𝓝[>] 0) (𝓝 (∫ θ in α..β, f θ)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (β - α) := Ioo_mem_nhdsGT (by linarith)
  have t1 : Tendsto (fun h : ℝ => β - h) (𝓝[>] 0) (𝓝[uIcc α β] β) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ => β - h) (𝓝 0) (𝓝 (β - 0)) := (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with h hh; rw [uIcc_of_le hαβ.le]; exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have t2 : Tendsto (fun h : ℝ => α + h) (𝓝[>] 0) (𝓝[uIcc α β] α) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun h : ℝ => α + h) (𝓝 0) (𝓝 (α + 0)) := (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with h hh; rw [uIcc_of_le hαβ.le]; exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have := ((hc β right_mem_uIcc).tendsto.comp t1).sub ((hc α left_mem_uIcc).tendsto.comp t2)
  rw [intervalIntegral.integral_same, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [hev] with h hh
  have s : ∀ x ∈ Icc α β, IntervalIntegrable f volume α x := fun x hx =>
    hf.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hαβ.le]; exact Icc_subset_Icc le_rfl hx.2)
  exact intervalIntegral.integral_interval_sub_left (s _ ⟨by linarith [hh.2], by linarith [hh.1]⟩)
    (s _ ⟨by linarith [hh.1], by linarith [hh.2]⟩)

/-- **Balance of a vector field between two circles**, in the plane cut along `y = 0`. The field `(V, W)` is
differentiable off the line and bounded in the ring, its divergence is `D`, its component `W` vanishes at both
faces `θ = ±π` and does not jump over the line ahead, `θ = 0`, along every circle. Then the difference of the
fluxes is the integral of the divergence over the ring. -/
theorem polar_balance {V W D : ℝ × ℝ → ℝ} {V' W' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {r₁ r₂ C : ℝ} (h0 : 0 < r₁) (h12 : r₁ ≤ r₂)
    (hV : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → HasFDerivAt V (V' (pol r θ)) (pol r θ))
    (hW : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → HasFDerivAt W (W' (pol r θ)) (pol r θ))
    (hD : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → V' (pol r θ) (1, 0) + W' (pol r θ) (0, 1) = D (pol r θ))
    (hVb : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |V (pol r θ)| ≤ C)
    (hWb : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |W (pol r θ)| ≤ C)
    (hDi : IntegrableOn (fun q : ℝ × ℝ => q.1 * D (pol q.1 q.2)) (Icc r₁ r₂ ×ˢ Icc (-π) π))
    (up : ∀ r ∈ Icc r₁ r₂, Tendsto (fun h => W (pol r (π - h))) (𝓝[>] 0) (𝓝 0))
    (low : ∀ r ∈ Icc r₁ r₂, Tendsto (fun h => W (pol r (-π + h))) (𝓝[>] 0) (𝓝 0))
    (ahead : ∀ r ∈ Icc r₁ r₂, Tendsto (fun h => W (pol r h) - W (pol r (-h))) (𝓝[>] 0) (𝓝 0)) :
    circleFlux V W r₂ - circleFlux V W r₁ = ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * D (pol q.1 q.2) := by
  have hπ := pi_pos
  set P : ℝ × ℝ → ℝ := fun q => (V (pol q.1 q.2) * cos q.2 + W (pol q.1 q.2) * sin q.2) * q.1 with hP
  set Q : ℝ × ℝ → ℝ := fun q => W (pol q.1 q.2) * cos q.2 - V (pol q.1 q.2) * sin q.2 with hQ
  set E : ℝ × ℝ → ℝ := fun q => q.1 * D (pol q.1 q.2) with hE
  have sp : ∀ θ ∈ Ioo 0 π, sin θ ≠ 0 := fun θ hθ => (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have sm : ∀ θ ∈ Ioo (-π) 0, sin θ ≠ 0 := fun θ hθ => (sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1).ne
  have hd : ∀ q : ℝ × ℝ, q.1 ∈ Icc r₁ r₂ → sin q.2 ≠ 0 → ∃ P' Q' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt P P' q ∧ HasFDerivAt Q Q' q ∧ P' (1, 0) + Q' (0, 1) = E q := by
    rintro ⟨r, θ⟩ hr hs
    obtain ⟨P', Q', a1, a2, a3⟩ := polar_divergence (hV r hr θ hs) (hW r hr θ hs)
    exact ⟨P', Q', a1, a2, by rw [a3, hD r hr θ hs]⟩
  have hCb : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |P (r, θ)| ≤ 2 * C * r ∧ |Q (r, θ)| ≤ 2 * C := by
    intro r hr θ hs
    have v := hVb r hr θ hs
    have w := hWb r hr θ hs
    have c0 : 0 ≤ C := (abs_nonneg _).trans v
    have p1 : |V (pol r θ) * cos θ| ≤ C * 1 := by rw [abs_mul]; gcongr; exact abs_cos_le_one θ
    have p2 : |W (pol r θ) * sin θ| ≤ C * 1 := by rw [abs_mul]; gcongr; exact abs_sin_le_one θ
    have p3 : |W (pol r θ) * cos θ| ≤ C * 1 := by rw [abs_mul]; gcongr; exact abs_cos_le_one θ
    have p4 : |V (pol r θ) * sin θ| ≤ C * 1 := by rw [abs_mul]; gcongr; exact abs_sin_le_one θ
    have r0 : 0 < r := h0.trans_le hr.1
    constructor
    · simp only [hP]; rw [abs_mul, abs_of_pos r0]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) r0.le
    · simp only [hQ]; exact (abs_sub _ _).trans (by linarith)
  have hPi : ∀ r ∈ Icc r₁ r₂, ∀ α β : ℝ, α < β → (∀ θ ∈ Ioo α β, sin θ ≠ 0) →
      IntervalIntegrable (fun θ => P (r, θ)) volume α β := by
    intro r hr α β hαβ hs
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hαβ.le]
    have hc : ContinuousOn (fun θ => P (r, θ)) (Ioo α β) := fun θ hθ => by
      obtain ⟨P', _, a1, -⟩ := hd (r, θ) hr (hs θ hθ)
      exact (ContinuousAt.comp (f := fun t : ℝ => (r, t)) a1.continuousAt (by fun_prop)).continuousWithinAt
    refine (integrableOn_const (C := 2 * C * r) (by simp)).mono' (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun θ hθ => (hCb r hr θ (hs θ hθ)).1)
  have sub1 : IntegrableOn E (Icc r₁ r₂ ×ˢ Icc 0 π) := hDi.mono_set (Set.prod_mono le_rfl (Icc_subset_Icc (by linarith) le_rfl))
  have sub2 : IntegrableOn E (Icc r₁ r₂ ×ˢ Icc (-π) 0) := hDi.mono_set (Set.prod_mono le_rfl (Icc_subset_Icc le_rfl hπ.le))
  have m1 : r₁ ∈ Icc r₁ r₂ := ⟨le_rfl, h12⟩
  have m2 : r₂ ∈ Icc r₁ r₂ := ⟨h12, le_rfl⟩
  -- what crosses the cut
  have hJ : Tendsto (fun h => ∫ r in r₁..r₂, ((Q (r, π - h) - Q (r, 0 + h)) + (Q (r, 0 - h) - Q (r, -π + h))))
      (𝓝[>] 0) (𝓝 (∫ _ in r₁..r₂, (0 : ℝ))) := by
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (π / 2) := Ioo_mem_nhdsGT (by linarith)
    have nz : ∀ h ∈ Ioo 0 (π / 2), sin (π - h) ≠ 0 ∧ sin (0 + h) ≠ 0 ∧ sin (0 - h) ≠ 0 ∧ sin (-π + h) ≠ 0 := fun h hh =>
      ⟨sp _ ⟨by linarith [hh.2], by linarith [hh.1]⟩, sp _ ⟨by linarith [hh.1], by linarith [hh.2]⟩,
        sm _ ⟨by linarith [hh.2], by linarith [hh.1]⟩, sm _ ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩
    have cont : ∀ θ, sin θ ≠ 0 → ContinuousOn (fun r => Q (r, θ)) (uIoc r₁ r₂) := fun θ hs r hr => by
      rw [uIoc_of_le h12] at hr
      obtain ⟨_, Q', -, a2, -⟩ := hd (r, θ) (Ioc_subset_Icc_self hr) hs
      exact (ContinuousAt.comp (f := fun t : ℝ => (t, θ)) a2.continuousAt (by fun_prop)).continuousWithinAt
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 8 * C) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hev] with h hh
      obtain ⟨n1, n2, n3, n4⟩ := nz h hh
      exact (((cont _ n1).sub (cont _ n2)).add ((cont _ n3).sub (cont _ n4))).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hev] with h hh
      obtain ⟨n1, n2, n3, n4⟩ := nz h hh
      refine Eventually.of_forall fun r hr => ?_
      rw [uIoc_of_le h12] at hr
      have hr' := Ioc_subset_Icc_self hr
      rw [norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      have := (abs_sub (Q (r, π - h)) (Q (r, 0 + h))).trans (add_le_add (hCb r hr' _ n1).2 (hCb r hr' _ n2).2)
      have := (abs_sub (Q (r, 0 - h)) (Q (r, -π + h))).trans (add_le_add (hCb r hr' _ n3).2 (hCb r hr' _ n4).2)
      linarith
    · refine Eventually.of_forall fun r hr => ?_
      rw [uIoc_of_le h12] at hr
      have hr' := Ioc_subset_Icc_self hr
      have tc : Tendsto (fun h : ℝ => cos h) (𝓝[>] 0) (𝓝 1) := by
        have := continuous_cos.tendsto (0 : ℝ); rw [cos_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      have ts : Tendsto (fun h : ℝ => 4 * C * |sin h|) (𝓝[>] 0) (𝓝 0) := by
        have := (((continuous_abs.comp continuous_sin).const_mul (4 * C)).tendsto (0 : ℝ))
        simp only [Function.comp, sin_zero, abs_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have main := (((up r hr').neg.mul tc).sub ((ahead r hr').mul tc)).add ((low r hr').mul tc)
      simp only [neg_zero, zero_mul, sub_zero, add_zero] at main
      have rest : Tendsto (fun h => -(V (pol r (π - h)) * sin h) + V (pol r h) * sin h + V (pol r (-h)) * sin h
          - V (pol r (-π + h)) * sin h) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ts
        filter_upwards [hev] with h hh
        obtain ⟨n1, n2, n3, n4⟩ := nz h hh
        rw [zero_add] at n2; rw [zero_sub] at n3
        have e : ∀ θ, sin θ ≠ 0 → |V (pol r θ) * sin h| ≤ C * |sin h| := fun θ hs => by
          rw [abs_mul]; gcongr; exact hVb r hr' θ hs
        have k1 := abs_le.1 (e _ n1); have k2 := abs_le.1 (e _ n2)
        have k3 := abs_le.1 (e _ n3); have k4 := abs_le.1 (e _ n4)
        rw [norm_eq_abs, abs_le]
        constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
      have tot := main.add rest
      rw [add_zero] at tot
      refine tot.congr fun h => ?_
      simp only [hQ, zero_add, zero_sub]
      rw [cos_pi_sub, sin_pi_sub, cos_neg, sin_neg, show -π + h = -(π - h) by ring, cos_neg, sin_neg, cos_pi_sub, sin_pi_sub,
        show -(π - h) = -π + h by ring]
      ring
  rw [intervalIntegral.integral_zero] at hJ
  have l1 := (cut_limit sub1).add (cut_limit sub2)
  have b1 := ((cut_line (hPi r₂ m2 0 π hπ sp) hπ).sub (cut_line (hPi r₁ m1 0 π hπ sp) hπ)).add
    ((cut_line (hPi r₂ m2 (-π) 0 (by linarith) sm) (by linarith)).sub (cut_line (hPi r₁ m1 (-π) 0 (by linarith) sm) (by linarith)))
  have l2 := hJ.add b1
  have eq := tendsto_nhds_unique (l1.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < π / 2)] with h hh
    rw [cut_rectangle h12 (fun q h1 h2 => hd q h1 (sp _ h2)) sub1 hh.1 (by linarith [hh.2]),
      cut_rectangle h12 (fun q h1 h2 => hd q h1 (sm _ h2)) sub2 hh.1 (by linarith [hh.2])]
    have ii : ∀ θ₁ θ₂, sin θ₁ ≠ 0 → sin θ₂ ≠ 0 → IntervalIntegrable (fun r => Q (r, θ₁) - Q (r, θ₂)) volume r₁ r₂ := by
      have c : ∀ θ, sin θ ≠ 0 → IntervalIntegrable (fun r => Q (r, θ)) volume r₁ r₂ := fun θ hs => by
        refine ContinuousOn.intervalIntegrable fun r hr => ?_
        rw [uIcc_of_le h12] at hr
        obtain ⟨_, Q', -, a2, -⟩ := hd (r, θ) hr hs
        exact (ContinuousAt.comp (f := fun t : ℝ => (t, θ)) a2.continuousAt (by fun_prop)).continuousWithinAt
      exact fun θ₁ θ₂ n1 n2 => (c θ₁ n1).sub (c θ₂ n2)
    rw [intervalIntegral.integral_add
      (ii _ _ (sp _ ⟨by linarith [hh.2], by linarith [hh.1]⟩) (sp _ ⟨by linarith [hh.1], by linarith [hh.2]⟩))
      (ii _ _ (sm _ ⟨by linarith [hh.2], by linarith [hh.1]⟩) (sm _ ⟨by linarith [hh.1], by linarith [hh.2]⟩))]
    ring)) l2
  have join : ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, E q = (∫ q in Icc r₁ r₂ ×ˢ Icc 0 π, E q) + ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) 0, E q := by
    rw [← Icc_union_Icc_eq_Icc (by linarith : -π ≤ 0) hπ.le, prod_union, setIntegral_union₀ ?_ ?_ sub2 sub1, add_comm]
    · rw [AEDisjoint, prod_inter_prod, inter_self, Measure.volume_eq_prod, Measure.prod_prod]
      rw [Icc_inter_Icc_eq_singleton (by linarith) hπ.le]; simp
    · exact (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  have c2 := fun r (hr : r ∈ Icc r₁ r₂) => intervalIntegral.integral_add_adjacent_intervals
    (hPi r hr (-π) 0 (by linarith) sm) (hPi r hr 0 π hπ sp)
  have f1 : circleFlux V W r₂ = ∫ θ in (-π)..π, P (r₂, θ) := rfl
  have f2 : circleFlux V W r₁ = ∫ θ in (-π)..π, P (r₁, θ) := rfl
  rw [join, eq, f1, f2, ← c2 r₂ m2, ← c2 r₁ m1]; ring

/-- A bounded function that is continuous off the line `y = 0` is integrable over the ring. -/
theorem ring_integrable {D : ℝ × ℝ → ℝ} {r₁ r₂ C : ℝ} (h0 : 0 < r₁)
    (hc : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → ContinuousAt D (pol r θ))
    (hb : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |D (pol r θ)| ≤ C) :
    IntegrableOn (fun q : ℝ × ℝ => q.1 * D (pol q.1 q.2)) (Icc r₁ r₂ ×ˢ Icc (-π) π) := by
  set S : Set (ℝ × ℝ) := Icc r₁ r₂ ×ˢ Icc (-π) π with hS
  set U : Set (ℝ × ℝ) := {q | sin q.2 ≠ 0} with hU
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hUo : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have hUae : ∀ᵐ q : ℝ × ℝ, q ∈ U := by
    rw [Measure.volume_eq_prod]
    exact (Measure.ae_prod_iff_ae_ae hUo.measurableSet).2 (Eventually.of_forall fun _ => ae_sin_ne_zero)
  have hcont : ContinuousOn (fun q : ℝ × ℝ => q.1 * D (pol q.1 q.2)) (S ∩ U) := fun q hq => by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => pol q.1 q.2) q := (pol_deriv q.1 q.2).continuousAt
    exact (continuousAt_fst.mul (ContinuousAt.comp (f := fun q : ℝ × ℝ => pol q.1 q.2)
      (hc q.1 hq.1.1 q.2 hq.2) h1)).continuousWithinAt
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => q.1 * D (pol q.1 q.2)) (volume.restrict S) := by
    have := hcont.aestronglyMeasurable (μ := volume) (hSm.inter hUo.measurableSet)
    rwa [Measure.restrict_congr_set (show (S ∩ U : Set (ℝ × ℝ)) =ᵐ[volume] S from by
      filter_upwards [hUae] with q hq; exact ⟨fun h => h.1, fun h => ⟨h, hq⟩⟩)] at this
  have hfin : volume S ≠ ⊤ := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  refine (integrableOn_const (C := r₂ * C) hfin).mono' hm ?_
  refine (ae_restrict_iff' hSm).2 ?_
  filter_upwards [hUae] with q hq hqS
  have h1 := hb q.1 hqS.1 q.2 hq
  have h2 : 0 < q.1 := h0.trans_le hqS.1.1
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos h2]
  exact mul_le_mul hqS.1.2 h1 (abs_nonneg _) (by linarith [hqS.1.2])

/-- **A growing crack in anti-plane shear** with equilibrium and compatibility. `sx, sy` are the shear stresses
`τ_xz, τ_yz`, and `cx, cy` the creep strains. In the disc of radius `R`, off the line `y = 0`, the fields are
differentiable, the stresses are in equilibrium, the strains belong to a displacement, and the creep law holds. The
fields are bounded outside every circle around the tip. Along every circle the traction `τ_yz` vanishes at both
faces, and `τ_yz` and the strain `γ_xz` do not jump ahead of the tip. -/
structure IsAntiplaneCrack (G A v n R : ℝ) (sx sy cx cy : ℝ × ℝ → ℝ) : Prop where
  smooth : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → DifferentiableAt ℝ sx p ∧ DifferentiableAt ℝ sy p ∧
    DifferentiableAt ℝ cx p ∧ DifferentiableAt ℝ cy p
  equilibrium : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → fderiv ℝ sx p (1, 0) + fderiv ℝ sy p (0, 1) = 0
  compatible : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ sx p (0, 1) / G + fderiv ℝ cx p (0, 1) = fderiv ℝ sy p (1, 0) / G + fderiv ℝ cy p (1, 0)
  creep : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ cx p (1, 0) = -(A / v * √(sx p ^ 2 + sy p ^ 2) ^ (n - 1) * sx p) ∧
    fderiv ℝ cy p (1, 0) = -(A / v * √(sx p ^ 2 + sy p ^ 2) ^ (n - 1) * sy p)
  bounded : ∀ r₁ : ℝ, 0 < r₁ → ∃ C : ℝ, ∀ p : ℝ × ℝ, p.2 ≠ 0 → r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    |sx p| ≤ C ∧ |sy p| ≤ C ∧ |cx p| ≤ C
  faces : ∀ r ∈ Ioo 0 R, Tendsto (fun h => sy (pol r (π - h))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => sy (pol r (-π + h))) (𝓝[>] 0) (𝓝 0)
  ahead : ∀ r ∈ Ioo 0 R, Tendsto (fun h => sy (pol r h) - sy (pol r (-h))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => (sx (pol r h) / G + cx (pol r h)) - (sx (pol r (-h)) / G + cx (pol r (-h)))) (𝓝[>] 0) (𝓝 0)

/-- The energy flux in anti-plane shear, `Φ(r)`, for stresses and creep strains given by components. -/
noncomputable def antiplaneFlux (G : ℝ) (sx sy cx : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  circleFlux (fun p => (sx p ^ 2 + sy p ^ 2) / (2 * G) - sx p * (sx p / G + cx p))
    (fun p => -(sy p * (sx p / G + cx p))) r

/-- It is the flux of T1. -/
theorem antiplaneFlux_eq (τ c : ℂ → ℂ) (r : ℝ) :
    antiplaneFlux G (fun p => (τ ⟨p.1, p.2⟩).re) (fun p => (τ ⟨p.1, p.2⟩).im) (fun p => (c ⟨p.1, p.2⟩).re) r
      = energyFlux G τ c r := by
  rw [antiplaneFlux, circleFlux, energyFlux]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [fluxDensity, Complex.sq_norm, Complex.normSq_apply, point, pol]
  ring

theorem pol_sq (r θ : ℝ) : (pol r θ).1 ^ 2 + (pol r θ).2 ^ 2 = r ^ 2 := by
  simp only [pol]; linear_combination r ^ 2 * sin_sq_add_cos_sq θ

/-- jump of a product of two bounded quantities that do not jump -/
theorem jump_mul {a b a' b' : ℝ → ℝ} {C : ℝ} (ha : ∀ᶠ h in 𝓝[>] (0 : ℝ), |a' h| ≤ C) (hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), |b h| ≤ C)
    (h1 : Tendsto (fun h => a h - a' h) (𝓝[>] 0) (𝓝 0)) (h2 : Tendsto (fun h => b h - b' h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => a h * b h - a' h * b' h) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun h => |a h - a' h| * C + C * |b h - b' h|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.abs.mul_const C).add (h2.abs.const_mul C)
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [ha, hb] with h ha hb
  rw [show a h * b h - a' h * b' h = (a h - a' h) * b h + a' h * (b h - b' h) by ring, norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]; gcongr

theorem face_mul {a b : ℝ → ℝ} {C : ℝ} (hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), |b h| ≤ C) (h1 : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => a h * b h) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun h => |a h| * C) (𝓝[>] 0) (𝓝 0) := by simpa using h1.abs.mul_const C
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [hb] with h hb
  rw [norm_mul, norm_eq_abs, norm_eq_abs]; gcongr

/-- **Energy balance (1) in anti-plane shear.** Between two circles the flux falls by the energy that creep
dissipates, `A·|τ|^(n+1)` per volume and time, divided by the speed. So it does not increase towards the tip. -/
theorem antiplane_balance {sx sy cx cy : ℝ × ℝ → ℝ} (h : IsAntiplaneCrack G A v n R sx sy cx cy) (hG : 0 < G)
    (hA : 0 ≤ A) (hv : 0 < v) (hn : 1 ≤ n) {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ < R) :
    antiplaneFlux G sx sy cx r₂ - antiplaneFlux G sx sy cx r₁
      = 1 / v * ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * (A * √(sx (pol q.1 q.2) ^ 2 + sy (pol q.1 q.2) ^ 2) ^ (n + 1)) ∧
    antiplaneFlux G sx sy cx r₁ ≤ antiplaneFlux G sx sy cx r₂ := by
  obtain ⟨C, hC⟩ := h.bounded r₁ h0
  have reg : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → (pol r θ).2 ≠ 0 ∧ r₁ ^ 2 ≤ (pol r θ).1 ^ 2 + (pol r θ).2 ^ 2 ∧
      (pol r θ).1 ^ 2 + (pol r θ).2 ^ 2 < R ^ 2 := fun r hr θ hs => by
    have r0 : 0 < r := h0.trans_le hr.1
    rw [pol_sq]
    exact ⟨mul_ne_zero r0.ne' hs, pow_le_pow_left₀ h0.le hr.1 2, pow_lt_pow_left₀ (hr.2.trans_lt h2) r0.le two_ne_zero⟩
  set V : ℝ × ℝ → ℝ := fun p => (sx p ^ 2 + sy p ^ 2) / (2 * G) - sx p * (sx p / G + cx p) with hV
  set W : ℝ × ℝ → ℝ := fun p => -(sy p * (sx p / G + cx p)) with hW
  set D : ℝ × ℝ → ℝ := fun p => A / v * √(sx p ^ 2 + sy p ^ 2) ^ (n + 1) with hD
  have hdiv : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
      HasFDerivAt V (fderiv ℝ V p) p ∧ HasFDerivAt W (fderiv ℝ W p) p ∧ fderiv ℝ V p (1, 0) + fderiv ℝ W p (0, 1) = D p := by
    intro p hp hpR
    obtain ⟨d1, d2, d3, -⟩ := h.smooth p hp hpR
    have e1 := h.equilibrium p hp hpR
    have e2 := h.compatible p hp hpR
    obtain ⟨e3, e4⟩ := h.creep p hp hpR
    have a1 := d1.hasFDerivAt
    have a2 := d2.hasFDerivAt
    have a3 := d3.hasFDerivAt
    have g := (a1.mul_const G⁻¹).add a3
    have hVd := (((a1.pow 2).add (a2.pow 2)).mul_const (2 * G)⁻¹).sub (a1.mul g)
    have hWd := (a2.mul g).neg
    have kV := hVd.congr_of_eventuallyEq (f₁ := V) (Eventually.of_forall fun q => by
      simp only [hV, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv])
    have kW := hWd.congr_of_eventuallyEq (f₁ := W) (Eventually.of_forall fun q => by
      simp only [hW, Pi.neg_apply, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv])
    refine ⟨kV.fderiv ▸ kV, kW.fderiv ▸ kW, ?_⟩
    rw [kV.fderiv, kW.fderiv]
    simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, hD]
    have hT : 0 ≤ sx p ^ 2 + sy p ^ 2 := by positivity
    have key : √(sx p ^ 2 + sy p ^ 2) ^ (n + 1) = √(sx p ^ 2 + sy p ^ 2) ^ (n - 1) * (sx p ^ 2 + sy p ^ 2) := by
      rcases hT.eq_or_lt with h0 | h0
      · rw [← h0, sqrt_zero, mul_zero, zero_rpow (by linarith)]
      · rw [show n + 1 = n - 1 + 2 by ring, rpow_add (sqrt_pos.2 h0), rpow_two, sq_sqrt hT]
    rw [key]
    set m := √(sx p ^ 2 + sy p ^ 2) ^ (n - 1)
    have hG' : G ≠ 0 := hG.ne'
    simp only [div_eq_mul_inv] at *
    norm_num
    have hh : (2 * G)⁻¹ = 2⁻¹ * G⁻¹ := mul_inv _ _
    linear_combination (-(sx p * G⁻¹ + cx p)) * e1 - sy p * e2 - sx p * e3 - sy p * e4
  have hb : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |sx (pol r θ)| ≤ C ∧ |sy (pol r θ)| ≤ C ∧
      |sx (pol r θ) / G + cx (pol r θ)| ≤ C / G + C := fun r hr θ hs => by
    obtain ⟨g1, g2, g3⟩ := reg r hr θ hs
    obtain ⟨b1, b2, b3⟩ := hC _ g1 g2 g3
    refine ⟨b1, b2, (abs_add_le _ _).trans (add_le_add ?_ b3)⟩
    rw [abs_div, abs_of_pos hG]; gcongr
  have rng : ∀ r ∈ Icc r₁ r₂, r ∈ Ioo 0 R := fun r hr => ⟨h0.trans_le hr.1, hr.2.trans_lt h2⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  have snz : ∀ t ∈ Ioo 0 π, sin t ≠ 0 ∧ sin (-t) ≠ 0 ∧ sin (π - t) ≠ 0 ∧ sin (-π + t) ≠ 0 := fun t ht => by
    have := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    refine ⟨this, by rwa [sin_neg, neg_ne_zero], by rwa [sin_pi_sub], ?_⟩
    rw [show -π + t = -(π - t) by ring, sin_neg, sin_pi_sub, neg_ne_zero]; exact this
  set M := C / G + C with hM
  have cM : |C| ≤ |C| + |M| := by linarith [abs_nonneg M]
  have bal := polar_balance (V := V) (W := W) (D := D) (V' := fderiv ℝ V) (W' := fderiv ℝ W)
    (C := (C ^ 2 + C ^ 2) / (2 * G) + C * M) h0 h12
    (fun r hr θ hs => (hdiv _ (reg r hr θ hs).1 (reg r hr θ hs).2.2).1)
    (fun r hr θ hs => (hdiv _ (reg r hr θ hs).1 (reg r hr θ hs).2.2).2.1)
    (fun r hr θ hs => (hdiv _ (reg r hr θ hs).1 (reg r hr θ hs).2.2).2.2)
    (fun r hr θ hs => by
      obtain ⟨b1, b2, b3⟩ := hb r hr θ hs
      have c0 := (abs_nonneg _).trans b1
      simp only [hV]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * G), abs_of_nonneg (by positivity)]
        have := sq_le_sq' (abs_le.1 b1).1 (abs_le.1 b1).2
        have := sq_le_sq' (abs_le.1 b2).1 (abs_le.1 b2).2
        gcongr
      · rw [abs_mul]; gcongr)
    (fun r hr θ hs => by
      obtain ⟨b1, b2, b3⟩ := hb r hr θ hs
      have c0 := (abs_nonneg _).trans b1
      simp only [hW]
      rw [abs_neg, abs_mul]
      have : |sy (pol r θ)| * |sx (pol r θ) / G + cx (pol r θ)| ≤ C * M := by gcongr
      have : 0 ≤ (C ^ 2 + C ^ 2) / (2 * G) := by positivity
      linarith)
    (ring_integrable (C := A / v * √(C ^ 2 + C ^ 2) ^ (n + 1)) h0
      (fun r hr θ hs => by
        obtain ⟨g1, -, g3⟩ := reg r hr θ hs
        obtain ⟨d1, d2, -, -⟩ := h.smooth _ g1 g3
        exact continuousAt_const.mul (((d1.continuousAt.pow 2).add (d2.continuousAt.pow 2)).sqrt.rpow_const
          (Or.inr (by linarith))))
      (fun r hr θ hs => by
        obtain ⟨b1, b2, -⟩ := hb r hr θ hs
        simp only [hD]
        rw [abs_of_nonneg (by positivity)]
        have := sq_le_sq' (abs_le.1 b1).1 (abs_le.1 b1).2
        have := sq_le_sq' (abs_le.1 b2).1 (abs_le.1 b2).2
        gcongr))
    (fun r hr => by
      have := face_mul (b := fun t => sx (pol r (π - t)) / G + cx (pol r (π - t))) (C := M)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).2.2.1).2.2) (h.faces r (rng r hr)).1
      simpa [hW] using this.neg)
    (fun r hr => by
      have := face_mul (b := fun t => sx (pol r (-π + t)) / G + cx (pol r (-π + t))) (C := M)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).2.2.2).2.2) (h.faces r (rng r hr)).2
      simpa [hW] using this.neg)
    (fun r hr => by
      have := jump_mul (a := fun t => sy (pol r t)) (a' := fun t => sy (pol r (-t)))
        (b := fun t => sx (pol r t) / G + cx (pol r t)) (b' := fun t => sx (pol r (-t)) / G + cx (pol r (-t)))
        (C := max C M)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).2.1).2.1.trans (le_max_left _ _))
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).1).2.2.trans (le_max_right _ _))
        (h.ahead r (rng r hr)).1 (h.ahead r (rng r hr)).2
      have := this.neg
      rw [neg_zero] at this
      refine this.congr fun t => ?_
      simp only [hW]; ring)
  have e : ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * D (pol q.1 q.2)
      = 1 / v * ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * (A * √(sx (pol q.1 q.2) ^ 2 + sy (pol q.1 q.2) ^ 2) ^ (n + 1)) := by
    rw [← integral_const_mul]; congr 1; funext q; simp only [hD]; ring
  have hpos : 0 ≤ ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * D (pol q.1 q.2) :=
    setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun q hq => by
      have : 0 < q.1 := h0.trans_le hq.1.1
      simp only [hD]; positivity
  exact ⟨bal.trans e, by
    have : antiplaneFlux G sx sy cx r₂ - antiplaneFlux G sx sy cx r₁ = _ := bal
    linarith⟩

/-! ## Loading in the plane: definitions as in `crack-tip-energy/CrackTipEnergy.lean` -/

/-- The fields of a plane problem: the stresses, the creep strains in the plane and the displacements. -/
structure PlaneFields where
  (σxx σyy σxy σzz cxx cyy cxy ux uy : ℝ × ℝ → ℝ)

namespace PlaneFields
variable (F : PlaneFields) (E ν : ℝ) (p : ℝ × ℝ)

/-- von Mises stress -/
noncomputable def mises : ℝ :=
  √(((F.σxx p - F.σyy p) ^ 2 + (F.σyy p - F.σzz p) ^ 2 + (F.σzz p - F.σxx p) ^ 2) / 2 + 3 * F.σxy p ^ 2)

/-- mean normal stress -/
noncomputable def mean : ℝ := (F.σxx p + F.σyy p + F.σzz p) / 3

/-- elastic strains by Hooke's law -/
noncomputable def exx : ℝ := (F.σxx p - ν * (F.σyy p + F.σzz p)) / E
@[inherit_doc exx] noncomputable def eyy : ℝ := (F.σyy p - ν * (F.σxx p + F.σzz p)) / E
@[inherit_doc exx] noncomputable def ezz : ℝ := (F.σzz p - ν * (F.σxx p + F.σyy p)) / E
@[inherit_doc exx] noncomputable def exy : ℝ := (1 + ν) * F.σxy p / E

/-- elastic energy per unit volume -/
noncomputable def energy : ℝ :=
  (F.σxx p * F.exx E ν p + F.σyy p * F.eyy E ν p + F.σzz p * F.ezz E ν p + 2 * F.σxy p * F.exy E ν p) / 2

/-- `∂u_x/∂x` -/
noncomputable def uxx : ℝ := fderiv ℝ F.ux p (1, 0)
/-- `∂u_x/∂y` -/
noncomputable def uxy : ℝ := fderiv ℝ F.ux p (0, 1)
/-- `∂u_y/∂x` -/
noncomputable def uyx : ℝ := fderiv ℝ F.uy p (1, 0)
/-- `∂u_y/∂y` -/
noncomputable def uyy : ℝ := fderiv ℝ F.uy p (0, 1)

end PlaneFields

/-- **Steady growing crack in the plane**, plane strain or plane stress, with Young's modulus `E`, Poisson's
ratio `ν` and the von Mises form of Norton creep, `ċ_ij = 3/2·A·σ_e^(n-1)·s_ij`. A point `(x, y)` is seen from the
tip, the crack lies on `y = 0, x < 0` and grows towards positive `x` at the speed `v`. Everything is said within
the distance `R` of the tip and off the line `y = 0`.

* `smooth`: `σ_yy`, `σ_xy` and the displacements are differentiable.
* `equilibrium`: the vertical forces on a small element balance. Horizontal equilibrium is not needed.
* `strain`: the strain of the displacements is the elastic strain and the creep strain.
* `flow`: the field moves with the tip, so that `∂c/∂x = -ċ/v`.
* `entry`: material enters the front of the disc with a bounded creep strain.
* `faces`: the faces of the crack carry no normal traction.
* `ahead`: `σ_yy` and `u_y` do not jump over the line ahead of the tip.
* `bounded`, `integrable`: away from the tip the displacements are bounded and `∂u_y/∂x` is integrable.
* `measurable`: stresses and creep strains are measurable functions. -/
structure IsPlaneCrack (E ν A v n R : ℝ) (F : PlaneFields) : Prop where
  smooth : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → DifferentiableAt ℝ F.σyy p ∧
    DifferentiableAt ℝ F.σxy p ∧ DifferentiableAt ℝ F.ux p ∧ DifferentiableAt ℝ F.uy p
  equilibrium : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ F.σxy p (1, 0) + fderiv ℝ F.σyy p (0, 1) = 0
  strain : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → F.uxx p = F.exx E ν p + F.cxx p ∧
    F.uyy p = F.eyy E ν p + F.cyy p ∧ F.uxy p + F.uyx p = 2 * (F.exy E ν p + F.cxy p)
  flow : ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 →
    HasDerivAt (fun s => F.cxx (s, y)) (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σxx (x, y) - F.mean (x, y)))) x ∧
    HasDerivAt (fun s => F.cyy (s, y)) (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σyy (x, y) - F.mean (x, y)))) x ∧
    HasDerivAt (fun s => F.cxy (s, y)) (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * F.σxy (x, y))) x
  entry : ∃ c₀ : ℝ, ∀ y : ℝ, y ≠ 0 → |y| ≤ R → |F.cxx (√(R ^ 2 - y ^ 2), y)| ≤ c₀ ∧
    |F.cyy (√(R ^ 2 - y ^ 2), y)| ≤ c₀ ∧ |F.cxy (√(R ^ 2 - y ^ 2), y)| ≤ c₀
  faces : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => F.σyy (x, y)) (𝓝[≠] 0) (𝓝 0)
  ahead : ∀ x ∈ Ioo 0 R, Tendsto (fun y => F.σyy (x, y) - F.σyy (x, -y)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y => F.uy (x, y) - F.uy (x, -y)) (𝓝[>] 0) (𝓝 0)
  bounded : ∀ r ∈ Ioo 0 R, ∃ b : ℝ, ∀ p : ℝ × ℝ, p.2 ≠ 0 → r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    |F.ux p| ≤ b ∧ |F.uy p| ≤ b
  integrable : ∀ r ∈ Ioo 0 R, IntegrableOn F.uyx {p | r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2}
  measurable : Measurable F.σxx ∧ Measurable F.σyy ∧ Measurable F.σxy ∧ Measurable F.σzz ∧
    Measurable F.cxx ∧ Measurable F.cyy ∧ Measurable F.cxy

variable {E ν H : ℝ} {F : PlaneFields} {czz : ℝ × ℝ → ℝ} {κ κ₁ κ₂ : ℝ → ℝ}

/-- The deviatoric stress and the von Mises stress are of the order of the envelope. -/
theorem mises_bounds {a b c d t : ℝ} (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t) (hd : |d| ≤ t) :
    √(((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 + 3 * d ^ 2) ≤ 3 * t ∧
      |a - (a + b + c) / 3| ≤ 2 * t ∧ |b - (a + b + c) / 3| ≤ 2 * t ∧ |d| ≤ 2 * t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans ha
  rw [abs_le] at ha hb hc
  have hd2 : d ^ 2 ≤ t ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h1 : ∀ x y : ℝ, -t ≤ x ∧ x ≤ t → -t ≤ y ∧ y ≤ t → (x - y) ^ 2 ≤ (2 * t) ^ 2 := fun x y hx hy =>
    sq_le_sq' (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.1])
  refine ⟨sqrt_le_iff.2 ⟨by linarith, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, by linarith⟩
  · nlinarith [h1 a b ha hb, h1 b c hb hc, h1 c a hc ha]
  all_goals linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]

/-- The density on a circle of the energy that flows to the tip: `U n_x - n·σ·∂u/∂x`, times the radius -/
noncomputable def planeDensity (E ν : ℝ) (F : PlaneFields) (r θ : ℝ) : ℝ :=
  (F.energy E ν (r * cos θ, r * sin θ) * cos θ
    - (F.σxx (r * cos θ, r * sin θ) * cos θ + F.σxy (r * cos θ, r * sin θ) * sin θ) * F.uxx (r * cos θ, r * sin θ)
    - (F.σxy (r * cos θ, r * sin θ) * cos θ + F.σyy (r * cos θ, r * sin θ) * sin θ) * F.uyx (r * cos θ, r * sin θ)) * r

/-- The energy that flows to the tip through the circle of radius `r`, per unit length and width of new crack -/
noncomputable def planeFlux (E ν : ℝ) (F : PlaneFields) (r : ℝ) : ℝ := ∫ θ in (-π)..π, planeDensity E ν F r θ

/-- A smooth weight with its first two derivatives, zero outside `(1/4, 1)` -/
structure IsWeight (κ κ₁ κ₂ : ℝ → ℝ) (H : ℝ) : Prop where
  d₁ : ∀ s, HasDerivAt κ (κ₁ s) s
  d₂ : ∀ s, HasDerivAt κ₁ (κ₂ s) s
  zero : ∀ s, s ∉ Ioo (1 / 4 : ℝ) 1 → κ s = 0 ∧ κ₁ s = 0
  bound : ∀ s, |κ s| ≤ H ∧ |κ₁ s| ≤ H

theorem fderiv_fst_eq {f : ℝ × ℝ → ℝ} {x y d : ℝ} (hf : DifferentiableAt ℝ f (x, y))
    (h : HasDerivAt (fun t => f (t, y)) d x) : fderiv ℝ f (x, y) (1, 0) = d :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t => (t, y)) x hf.hasFDerivAt
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).unique h

theorem fderiv_snd_eq {f : ℝ × ℝ → ℝ} {x y d : ℝ} (hf : DifferentiableAt ℝ f (x, y))
    (h : HasDerivAt (fun t => f (x, t)) d y) : fderiv ℝ f (x, y) (0, 1) = d :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t => (x, t)) y hf.hasFDerivAt
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).unique h

variable {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}

/-- **Further conditions for the energy balance.** Horizontal equilibrium, displacements with continuous second
derivatives, the creep strain `czz` along the crack front, and plane stress or a constant strain `ε_zz`. Stresses and
`∂u/∂x` are bounded outside every circle. Along every circle both tractions `σ_yy`, `σ_xy` vanish at the faces, and the
tractions and `∂u/∂x` do not jump ahead of the tip. -/
structure IsBalancedCrack (E ν A v n R : ℝ) (F : PlaneFields) (czz : ℝ × ℝ → ℝ) : Prop where
  smooth : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → DifferentiableAt ℝ F.σxx p ∧ DifferentiableAt ℝ F.σyy p ∧
    DifferentiableAt ℝ F.σxy p ∧ DifferentiableAt ℝ F.σzz p ∧ ContDiffAt ℝ 2 F.ux p ∧ ContDiffAt ℝ 2 F.uy p
  horizontal : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ F.σxx p (1, 0) + fderiv ℝ F.σxy p (0, 1) = 0
  vertical : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    fderiv ℝ F.σxy p (1, 0) + fderiv ℝ F.σyy p (0, 1) = 0
  strain : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → F.uxx p = F.exx E ν p + F.cxx p ∧
    F.uyy p = F.eyy E ν p + F.cyy p ∧ F.uxy p + F.uyx p = 2 * (F.exy E ν p + F.cxy p)
  flow : ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 < R ^ 2 →
    HasDerivAt (fun s => F.cxx (s, y)) (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σxx (x, y) - F.mean (x, y)))) x ∧
    HasDerivAt (fun s => F.cyy (s, y)) (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σyy (x, y) - F.mean (x, y)))) x ∧
    HasDerivAt (fun s => F.cxy (s, y)) (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * F.σxy (x, y))) x ∧
    HasDerivAt (fun s => czz (s, y)) (-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σzz (x, y) - F.mean (x, y)))) x
  thickness : (∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → F.σzz p = 0) ∨
    ∃ k : ℝ, ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → F.ezz E ν p + czz p = k
  bounded : ∀ r₁ : ℝ, 0 < r₁ → ∃ C : ℝ, ∀ p : ℝ × ℝ, p.2 ≠ 0 → r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    |F.σxx p| ≤ C ∧ |F.σyy p| ≤ C ∧ |F.σxy p| ≤ C ∧ |F.σzz p| ≤ C ∧ |F.uxx p| ≤ C ∧ |F.uyx p| ≤ C
  faces : ∀ r ∈ Ioo 0 R, ∀ g ∈ ({F.σyy, F.σxy} : Set (ℝ × ℝ → ℝ)), Tendsto (fun h => g (pol r (π - h))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => g (pol r (-π + h))) (𝓝[>] 0) (𝓝 0)
  ahead : ∀ r ∈ Ioo 0 R, ∀ g ∈ ({F.σyy, F.σxy, F.uxx, F.uyx} : Set (ℝ × ℝ → ℝ)),
    Tendsto (fun h => g (pol r h) - g (pol r (-h))) (𝓝[>] 0) (𝓝 0)

/-- the derivatives of a column of the displacement gradient -/
theorem grad_deriv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 u p) :
    ∃ L M : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun q => fderiv ℝ u q (1, 0)) L p ∧
      HasFDerivAt (fun q => fderiv ℝ u q (0, 1)) M p ∧ L (0, 1) = M (1, 0) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) p := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := h.isSymmSndFDerivAt (by simp)
  have a := h1.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) p)
  have b := h1.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) p)
  refine ⟨_, _, a, b, ?_⟩
  have := hs (0, 1) (1, 0)
  simpa using this

/-- derivative along `x` -/
theorem along {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} {x y : ℝ} (h : HasFDerivAt f f' (x, y)) :
    HasDerivAt (fun s => f (s, y)) (f' (1, 0)) x :=
  HasFDerivAt.comp_hasDerivAt (f := fun t => (t, y)) x h ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

/-- **The divergence of the energy flux is the dissipation**, `A·σ_e^(n+1)` per volume and time, divided by the speed. -/
theorem plane_divergence (h : IsBalancedCrack E ν A v n R F czz) (hn : 1 ≤ n) {p : ℝ × ℝ} (hp : p.2 ≠ 0)
    (hpR : p.1 ^ 2 + p.2 ^ 2 < R ^ 2) :
    ∃ V' W' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p => F.energy E ν p - F.σxx p * F.uxx p - F.σxy p * F.uyx p) V' p ∧
      HasFDerivAt (fun p => -(F.σxy p * F.uxx p) - F.σyy p * F.uyx p) W' p ∧
      V' (1, 0) + W' (0, 1) = A / v * F.mises p ^ (n + 1) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := h.smooth _ hp hpR
  obtain ⟨X, X2, gX, gX2, sX⟩ := grad_deriv d5
  obtain ⟨Y, Y2, gY, gY2, sY⟩ := grad_deriv d6
  have a1 := d1.hasFDerivAt
  have a2 := d2.hasFDerivAt
  have a3 := d3.hasFDerivAt
  have a4 := d4.hasFDerivAt
  obtain ⟨f1, f2, f3, f4⟩ := h.flow x y hp hpR
  have e1 := h.horizontal _ hp hpR
  have e2 := h.vertical _ hp hpR
  -- the energy
  have hU := ((((a1.mul ((a1.sub ((a2.add a4).const_mul ν)).mul_const E⁻¹)).add
    (a2.mul ((a2.sub ((a1.add a4).const_mul ν)).mul_const E⁻¹))).add
    (a4.mul ((a4.sub ((a1.add a2).const_mul ν)).mul_const E⁻¹))).add
    ((a3.const_mul 2).mul ((a3.const_mul (1 + ν)).mul_const E⁻¹))).mul_const (2 : ℝ)⁻¹
  have hV := (hU.sub (a1.mul gX)).sub (a3.mul gY)
  have hW := (a3.mul gX).neg.sub (a2.mul gY)
  have kV := hV.congr_of_eventuallyEq (f₁ := fun p => F.energy E ν p - F.σxx p * F.uxx p - F.σxy p * F.uyx p)
    (Eventually.of_forall fun q => by
      simp only [PlaneFields.energy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.ezz, PlaneFields.exy, PlaneFields.uxx,
        PlaneFields.uyx, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv])
  have kW := hW.congr_of_eventuallyEq (f₁ := fun p => -(F.σxy p * F.uxx p) - F.σyy p * F.uyx p)
    (Eventually.of_forall fun q => by
      simp only [PlaneFields.uxx, PlaneFields.uyx, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply])
  refine ⟨_, _, kV, kW, ?_⟩
  -- the strains along the line
  have near : ∀ᶠ s in 𝓝 x, (s, y).1 ^ 2 + (s, y).2 ^ 2 < R ^ 2 :=
    (by fun_prop : Continuous fun s : ℝ => s ^ 2 + y ^ 2).continuousAt.eventually_lt continuousAt_const hpR
  have s1 : X (1, 0) = (fderiv ℝ F.σxx (x, y) (1, 0) - ν * (fderiv ℝ F.σyy (x, y) (1, 0) + fderiv ℝ F.σzz (x, y) (1, 0))) * E⁻¹
      + -(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σxx (x, y) - F.mean (x, y))) := by
    refine (along gX).unique ((((((along a1).sub (((along a2).add (along a4)).const_mul ν)).mul_const E⁻¹).add f1)).congr_of_eventuallyEq ?_)
    filter_upwards [near] with s hs
    have := (h.strain (s, y) hp hs).1
    simp only [PlaneFields.uxx, PlaneFields.exx, div_eq_mul_inv] at this
    simpa using this
  have s2 : Y2 (1, 0) = (fderiv ℝ F.σyy (x, y) (1, 0) - ν * (fderiv ℝ F.σxx (x, y) (1, 0) + fderiv ℝ F.σzz (x, y) (1, 0))) * E⁻¹
      + -(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σyy (x, y) - F.mean (x, y))) := by
    refine (along gY2).unique ((((((along a2).sub (((along a1).add (along a4)).const_mul ν)).mul_const E⁻¹).add f2)).congr_of_eventuallyEq ?_)
    filter_upwards [near] with s hs
    have := (h.strain (s, y) hp hs).2.1
    simp only [PlaneFields.uyy, PlaneFields.eyy, div_eq_mul_inv] at this
    simpa using this
  have s3 : X2 (1, 0) + Y (1, 0) = 2 * (((1 + ν) * fderiv ℝ F.σxy (x, y) (1, 0)) * E⁻¹
      + -(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * F.σxy (x, y))) := by
    refine ((along gX2).add (along gY)).unique ((((((along a3).const_mul (1 + ν)).mul_const E⁻¹).add f3).const_mul 2).congr_of_eventuallyEq ?_)
    filter_upwards [near] with s hs
    have := (h.strain (s, y) hp hs).2.2
    simp only [PlaneFields.uxy, PlaneFields.uyx, PlaneFields.exy, div_eq_mul_inv] at this
    simpa using this
  have s4 : F.σzz (x, y) * ((fderiv ℝ F.σzz (x, y) (1, 0) - ν * (fderiv ℝ F.σxx (x, y) (1, 0) + fderiv ℝ F.σyy (x, y) (1, 0))) * E⁻¹
      + -(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * (F.σzz (x, y) - F.mean (x, y)))) = 0 := by
    rcases h.thickness with h0 | ⟨k, hk⟩
    · rw [h0 _ hp hpR, zero_mul]
    · refine mul_eq_zero_of_right _ ?_
      refine ((((along a4).sub (((along a1).add (along a2)).const_mul ν)).mul_const E⁻¹).add f4).unique
        ((hasDerivAt_const x k).congr_of_eventuallyEq ?_)
      filter_upwards [near] with s hs
      have := hk (s, y) hp hs
      simp only [PlaneFields.ezz, div_eq_mul_inv] at this
      simpa using this
  have hm2 : F.mises (x, y) ^ 2 = ((F.σxx (x, y) - F.σyy (x, y)) ^ 2 + (F.σyy (x, y) - F.σzz (x, y)) ^ 2
      + (F.σzz (x, y) - F.σxx (x, y)) ^ 2) / 2 + 3 * F.σxy (x, y) ^ 2 := sq_sqrt (by positivity)
  have key : F.mises (x, y) ^ (n + 1) = F.mises (x, y) ^ (n - 1) * F.mises (x, y) ^ 2 := by
    have hm0 : 0 ≤ F.mises (x, y) := sqrt_nonneg _
    rcases hm0.eq_or_lt with h0 | h0
    · rw [← h0, zero_rpow (by linarith)]; norm_num
    · rw [show n + 1 = n - 1 + 2 by ring, rpow_add h0, rpow_two]
  simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  rw [key, hm2]
  simp only [PlaneFields.mean] at s1 s2 s3 s4
  set m := F.mises (x, y) ^ (n - 1)
  linear_combination (-(fderiv ℝ F.ux (x, y) (1, 0))) * e1 - (fderiv ℝ F.uy (x, y) (1, 0)) * e2
    - F.σxx (x, y) * s1 - F.σyy (x, y) * s2 - F.σxy (x, y) * s3 + s4 - F.σxy (x, y) * sX - F.σyy (x, y) * sY

theorem planeFlux_eq (F : PlaneFields) (r : ℝ) : planeFlux E ν F r
    = circleFlux (fun p => F.energy E ν p - F.σxx p * F.uxx p - F.σxy p * F.uyx p)
      (fun p => -(F.σxy p * F.uxx p) - F.σyy p * F.uyx p) r := by
  rw [planeFlux, circleFlux]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [planeDensity, pol]; ring

/-- **Energy balance (1) for loading in the plane.** Between two circles the flux falls by the energy that creep
dissipates, `A·σ_e^(n+1)` per volume and time, divided by the speed. So it does not increase towards the tip. -/
theorem plane_balance (h : IsBalancedCrack E ν A v n R F czz) (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 1 ≤ n)
    {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ < R) :
    planeFlux E ν F r₂ - planeFlux E ν F r₁
      = 1 / v * ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * (A * F.mises (pol q.1 q.2) ^ (n + 1)) ∧
    planeFlux E ν F r₁ ≤ planeFlux E ν F r₂ := by
  obtain ⟨C, hC⟩ := h.bounded r₁ h0
  have reg : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → (pol r θ).2 ≠ 0 ∧ r₁ ^ 2 ≤ (pol r θ).1 ^ 2 + (pol r θ).2 ^ 2 ∧
      (pol r θ).1 ^ 2 + (pol r θ).2 ^ 2 < R ^ 2 := fun r hr θ hs => by
    have r0 : 0 < r := h0.trans_le hr.1
    rw [pol_sq]
    exact ⟨mul_ne_zero r0.ne' hs, pow_le_pow_left₀ h0.le hr.1 2, pow_lt_pow_left₀ (hr.2.trans_lt h2) r0.le two_ne_zero⟩
  set V : ℝ × ℝ → ℝ := fun p => F.energy E ν p - F.σxx p * F.uxx p - F.σxy p * F.uyx p with hV
  set W : ℝ × ℝ → ℝ := fun p => -(F.σxy p * F.uxx p) - F.σyy p * F.uyx p with hW
  set D : ℝ × ℝ → ℝ := fun p => A / v * F.mises p ^ (n + 1) with hD
  have hdiv : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
      HasFDerivAt V (fderiv ℝ V p) p ∧ HasFDerivAt W (fderiv ℝ W p) p ∧ fderiv ℝ V p (1, 0) + fderiv ℝ W p (0, 1) = D p := by
    intro p hp hpR
    obtain ⟨V', W', k1, k2, k3⟩ := plane_divergence h hn hp hpR
    have e1 : fderiv ℝ V p = V' := k1.fderiv
    have e2 : fderiv ℝ W p = W' := k2.fderiv
    rw [e1, e2]; exact ⟨k1, k2, k3⟩
  have hb : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |F.σxx (pol r θ)| ≤ C ∧ |F.σyy (pol r θ)| ≤ C ∧ |F.σxy (pol r θ)| ≤ C ∧
      |F.σzz (pol r θ)| ≤ C ∧ |F.uxx (pol r θ)| ≤ C ∧ |F.uyx (pol r θ)| ≤ C := fun r hr θ hs =>
    hC _ (reg r hr θ hs).1 (reg r hr θ hs).2.1 (reg r hr θ hs).2.2
  have rng : ∀ r ∈ Icc r₁ r₂, r ∈ Ioo 0 R := fun r hr => ⟨h0.trans_le hr.1, hr.2.trans_lt h2⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 π := Ioo_mem_nhdsGT pi_pos
  have snz : ∀ t ∈ Ioo 0 π, sin t ≠ 0 ∧ sin (-t) ≠ 0 ∧ sin (π - t) ≠ 0 ∧ sin (-π + t) ≠ 0 := fun t ht => by
    have := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    refine ⟨this, by rwa [sin_neg, neg_ne_zero], by rwa [sin_pi_sub], ?_⟩
    rw [show -π + t = -(π - t) by ring, sin_neg, sin_pi_sub, neg_ne_zero]; exact this
  set K := 5 / 2 * C * ((1 + 2 * |ν|) * C / E) + 2 * (C * C) with hK
  have prod : ∀ {a b : ℝ}, |a| ≤ C → |b| ≤ C → |a * b| ≤ C * C := fun {a b} ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hU : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |F.energy E ν (pol r θ)| ≤ 5 / 2 * C * ((1 + 2 * |ν|) * C / E) := by
    intro r hr θ hs
    obtain ⟨b1, b2, b3, b4, -, -⟩ := hb r hr θ hs
    have c0 := (abs_nonneg _).trans b1
    have e : ∀ a b c : ℝ, |a| ≤ C → |b| ≤ C → |c| ≤ C → |a * ((a - ν * (b + c)) / E)| ≤ C * ((1 + 2 * |ν|) * C / E) := by
      intro a b c ha hb hc
      have n1 : |ν * (b + c)| ≤ |ν| * (C + C) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_le b c).trans (add_le_add hb hc)) (abs_nonneg ν)
      have n2 : |a - ν * (b + c)| ≤ (1 + 2 * |ν|) * C := (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_div, abs_of_pos hE]
      gcongr
    have e4 : |2 * F.σxy (pol r θ) * ((1 + ν) * F.σxy (pol r θ) / E)| ≤ 2 * (C * ((1 + 2 * |ν|) * C / E)) := by
      have n1 : |1 + ν| ≤ 1 + 2 * |ν| := (abs_add_le 1 ν).trans (by rw [abs_one]; linarith [abs_nonneg ν])
      rw [mul_assoc, abs_mul, abs_of_pos two_pos, abs_mul, abs_div, abs_of_pos hE, abs_mul]
      gcongr
    have t1 := abs_le.1 (e _ _ _ b1 b2 b4)
    have t2 := abs_le.1 (e _ _ _ b2 b1 b4)
    have t3 := abs_le.1 (e _ _ _ b4 b1 b2)
    have t4 := abs_le.1 e4
    simp only [PlaneFields.energy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.ezz, PlaneFields.exy]
    exact abs_le.2 ⟨by linarith [t1.1, t2.1, t3.1, t4.1], by linarith [t1.2, t2.2, t3.2, t4.2]⟩
  have bal := polar_balance (V := V) (W := W) (D := D) (V' := fderiv ℝ V) (W' := fderiv ℝ W) (C := K) h0 h12
    (fun r hr θ hs => (hdiv _ (reg r hr θ hs).1 (reg r hr θ hs).2.2).1)
    (fun r hr θ hs => (hdiv _ (reg r hr θ hs).1 (reg r hr θ hs).2.2).2.1)
    (fun r hr θ hs => (hdiv _ (reg r hr θ hs).1 (reg r hr θ hs).2.2).2.2)
    (fun r hr θ hs => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb r hr θ hs
      have u := abs_le.1 (hU r hr θ hs)
      have p1 := abs_le.1 (prod b1 b5)
      have p2 := abs_le.1 (prod b3 b6)
      simp only [hV]
      exact abs_le.2 ⟨by linarith [u.1, p1.2, p2.2], by linarith [u.2, p1.1, p2.1]⟩)
    (fun r hr θ hs => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb r hr θ hs
      have u := (abs_nonneg _).trans (hU r hr θ hs)
      have p1 := abs_le.1 (prod b3 b5)
      have p2 := abs_le.1 (prod b2 b6)
      simp only [hW]
      exact abs_le.2 ⟨by linarith [p1.2, p2.2], by linarith [p1.1, p2.1]⟩)
    (ring_integrable (C := A / v * (3 * C) ^ (n + 1)) h0
      (fun r hr θ hs => by
        obtain ⟨g1, -, g3⟩ := reg r hr θ hs
        obtain ⟨d1, d2, d3, d4, -, -⟩ := h.smooth _ g1 g3
        have c1 := d1.continuousAt
        have c2 := d2.continuousAt
        have c3 := d3.continuousAt
        have c4 := d4.continuousAt
        have cm : ContinuousAt F.mises (pol r θ) := by
          unfold PlaneFields.mises
          exact ((((((c1.sub c2).pow 2).add ((c2.sub c4).pow 2)).add ((c4.sub c1).pow 2)).div_const 2).add
            (continuousAt_const.mul (c3.pow 2))).sqrt
        exact continuousAt_const.mul (cm.rpow_const (Or.inr (by linarith))))
      (fun r hr θ hs => by
        obtain ⟨b1, b2, b3, b4, -, -⟩ := hb r hr θ hs
        have hm : F.mises (pol r θ) ≤ 3 * C := (mises_bounds b1 b2 b4 b3).1
        have hm0 : 0 ≤ F.mises (pol r θ) := sqrt_nonneg _
        simp only [hD]
        rw [abs_of_nonneg (by positivity)]
        gcongr))
    (fun r hr => by
      have f1 := face_mul (b := fun t => F.uxx (pol r (π - t))) (C := C)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).2.2.1).2.2.2.2.1) (h.faces r (rng r hr) F.σxy (by simp)).1
      have f2 := face_mul (b := fun t => F.uyx (pol r (π - t))) (C := C)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).2.2.1).2.2.2.2.2) (h.faces r (rng r hr) F.σyy (by simp)).1
      simpa [hW] using f1.neg.sub f2)
    (fun r hr => by
      have f1 := face_mul (b := fun t => F.uxx (pol r (-π + t))) (C := C)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).2.2.2).2.2.2.2.1) (h.faces r (rng r hr) F.σxy (by simp)).2
      have f2 := face_mul (b := fun t => F.uyx (pol r (-π + t))) (C := C)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).2.2.2).2.2.2.2.2) (h.faces r (rng r hr) F.σyy (by simp)).2
      simpa [hW] using f1.neg.sub f2)
    (fun r hr => by
      have j1 := jump_mul (a := fun t => F.σxy (pol r t)) (a' := fun t => F.σxy (pol r (-t)))
        (b := fun t => F.uxx (pol r t)) (b' := fun t => F.uxx (pol r (-t))) (C := C)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).2.1).2.2.1)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).1).2.2.2.2.1)
        (h.ahead r (rng r hr) F.σxy (by simp)) (h.ahead r (rng r hr) F.uxx (by simp))
      have j2 := jump_mul (a := fun t => F.σyy (pol r t)) (a' := fun t => F.σyy (pol r (-t)))
        (b := fun t => F.uyx (pol r t)) (b' := fun t => F.uyx (pol r (-t))) (C := C)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).2.1).2.1)
        (by filter_upwards [hev] with t ht; exact (hb r hr _ (snz t ht).1).2.2.2.2.2)
        (h.ahead r (rng r hr) F.σyy (by simp)) (h.ahead r (rng r hr) F.uyx (by simp))
      have := j1.neg.sub j2
      rw [neg_zero, sub_zero] at this
      refine this.congr fun t => ?_
      simp only [hW]; ring)
  have e : ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * D (pol q.1 q.2)
      = 1 / v * ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * (A * F.mises (pol q.1 q.2) ^ (n + 1)) := by
    rw [← integral_const_mul]; congr 1; funext q; simp only [hD]; ring
  have hpos : 0 ≤ ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * D (pol q.1 q.2) :=
    setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun q hq => by
      have : 0 < q.1 := h0.trans_le hq.1.1
      have : 0 ≤ F.mises (pol q.1 q.2) := sqrt_nonneg _
      simp only [hD]; positivity
  rw [planeFlux_eq, planeFlux_eq]
  exact ⟨bal.trans e, by linarith⟩

/-- So the flux does not increase towards the tip. This is the condition of T3 (c). -/
theorem plane_flux_monotone (h : IsBalancedCrack E ν A v n R F czz) (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 1 ≤ n) :
    MonotoneOn (planeFlux E ν F) (Ioo 0 R) :=
  fun _ h1 _ h2 h12 => (plane_balance h hE hA hv hn h1.1 h12 h2.2).2

/-! ## Cases with numbers -/

/-- A case with numbers: `n = 5`, `E = A = v = R = 1`, `ν = 3/10`, plane stress, a unit stress parallel to the crack. -/
noncomputable def parallel : PlaneFields where
  σxx _ := 1
  σyy _ := 0
  σxy _ := 0
  σzz _ := 0
  cxx p := -p.1
  cyy p := p.1 / 2
  cxy _ := 0
  ux p := p.1 - p.1 ^ 2 / 2 - p.2 ^ 2 / 4
  uy p := p.2 * (p.1 / 2 - 3 / 10)

theorem parallel_grad (p : ℝ × ℝ) : parallel.uxx p = 1 - p.1 ∧ parallel.uxy p = -p.2 / 2 ∧ parallel.uyx p = p.2 / 2 ∧
    parallel.uyy p = p.1 / 2 - 3 / 10 := by
  obtain ⟨x, y⟩ := p
  have d1 : DifferentiableAt ℝ parallel.ux (x, y) := by unfold parallel; fun_prop
  have d2 : DifferentiableAt ℝ parallel.uy (x, y) := by unfold parallel; fun_prop
  have ix := hasDerivAt_id' x
  have iy := hasDerivAt_id' y
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := fderiv_fst_eq d1 ((ix.sub ((ix.pow 2).div_const 2)).sub_const (y ^ 2 / 4))
    rw [PlaneFields.uxx, this]; ring
  · have := fderiv_snd_eq d1 (((iy.pow 2).div_const 4).const_sub (x - x ^ 2 / 2))
    rw [PlaneFields.uxy, this]; ring
  · have := fderiv_fst_eq d2 (((ix.div_const 2).sub_const (3 / 10)).const_mul y)
    rw [PlaneFields.uyx, this]; ring
  · have := fderiv_snd_eq d2 (iy.mul_const (x / 2 - 3 / 10))
    rw [PlaneFields.uyy, this]; ring

theorem parallel_flux (r : ℝ) : planeFlux 1 (3 / 10) parallel r = π * r ^ 2 := by
  have h : ∀ θ, planeDensity 1 (3 / 10) parallel r θ = r ^ 2 * cos θ ^ 2 - r / 2 * cos θ := by
    intro θ
    have hU : parallel.energy 1 (3 / 10) (r * cos θ, r * sin θ) = 1 / 2 := by
      norm_num [PlaneFields.energy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.ezz, PlaneFields.exy, parallel]
    rw [planeDensity, hU, (parallel_grad _).1, (parallel_grad _).2.2.1]
    simp only [parallel]
    ring
  simp only [planeFlux, h]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_cos]
  simp
  ring

/-- **The balance applied**: a unit stress parallel to the crack. The flux is `π·r²`, and the dissipation per volume is 1,
so that the balance says that the area of the ring is `π·(r₂² - r₁²)`. -/
theorem parallel_balanced : IsBalancedCrack 1 (3 / 10) 1 1 5 2 parallel (fun p => p.1 / 2) where
  smooth p _ _ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold parallel <;> fun_prop
  horizontal p _ _ := by simp [parallel]
  vertical p _ _ := by simp [parallel]
  strain p _ _ := by
    obtain ⟨h1, h2, h3, h4⟩ := parallel_grad p
    rw [h1, h2, h3, h4]
    simp only [PlaneFields.exx, PlaneFields.eyy, PlaneFields.exy, parallel]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  flow x y _ _ := by
    have hm : parallel.mises (x, y) = 1 := by norm_num [PlaneFields.mises, parallel]
    have ix := hasDerivAt_id' x
    rw [hm, one_rpow]
    simp only [PlaneFields.mean, parallel]
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert ix.neg using 1; norm_num
    · convert ix.div_const 2 using 1; norm_num
    · convert hasDerivAt_const x (0:ℝ) using 1; norm_num
    · convert ix.div_const 2 using 1; norm_num
  thickness := Or.inl fun _ _ _ => rfl
  bounded r₁ _ := by
    refine ⟨3, fun p _ _ hp => ?_⟩
    have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_two : |p.1| ≤ 2)
    have hy := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) zero_le_two : |p.2| ≤ 2)
    rw [(parallel_grad p).1, (parallel_grad p).2.2.1]
    simp only [parallel]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  faces r _ g hg := by
    rcases hg with rfl | rfl <;> simp [parallel]
  ahead r _ g hg := by
    have h1 : parallel.uxx = fun p => 1 - p.1 := funext fun p => (parallel_grad p).1
    have h2 : parallel.uyx = fun p => p.2 / 2 := funext fun p => (parallel_grad p).2.2.1
    have hc : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) := fun f hf h0 => by
      have := hf.tendsto 0; rw [h0] at this; exact this.mono_left nhdsWithin_le_nhds
    rcases hg with rfl | rfl | rfl | rfl
    · simp [parallel]
    · simp [parallel]
    · rw [h1]; exact hc _ (by unfold pol; fun_prop) (by simp)
    · rw [h2]; exact hc _ (by unfold pol; fun_prop) (by simp)

theorem Example.parallel_applied : planeFlux 1 (3 / 10) parallel (1 / 2) ≤ planeFlux 1 (3 / 10) parallel 1 :=
  (plane_balance parallel_balanced one_pos zero_le_one one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

/-- **The balance in anti-plane shear applied**: the uniform stress `τ_xz = 1`, parallel to the crack front. -/
theorem uniform_shear : IsAntiplaneCrack 1 1 1 4 2 (fun _ => 1) (fun _ => 0) (fun p => -p.1) (fun _ => 0) where
  smooth p _ _ := ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  equilibrium p _ _ := by simp
  compatible p _ _ := by
    simp [fderiv_fst]
  creep p _ _ := by
    simp [fderiv_fst]
  bounded r₁ _ := by
    refine ⟨2, fun p _ _ hp => ?_⟩
    have hx : |p.1| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_two
    exact ⟨by norm_num, by norm_num, by rwa [abs_neg]⟩
  faces r _ := by simp
  ahead r _ := by
    refine ⟨by simp, ?_⟩
    have hf : Continuous fun h : ℝ => (1 / 1 + -(pol r h).1) - (1 / 1 + -(pol r (-h)).1) := by unfold pol; fun_prop
    have := hf.tendsto 0
    simp only [neg_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds

theorem Example.antiplane_balance_applied : antiplaneFlux 1 (fun _ => 1) (fun _ => 0) (fun p => -p.1) (1 / 2)
    ≤ antiplaneFlux 1 (fun _ => 1) (fun _ => 0) (fun p => -p.1) 1 :=
  (antiplane_balance uniform_shear one_pos zero_le_one one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

/-- **The condition of T3 (c) is not a consequence of conditions 1 to 6.** Elastic field without creep:
`u_x = x + x²/2`, `u_y = 0`, `E = 1`, `ν = 0`. -/
noncomputable def stretched : PlaneFields where
  σxx p := 1 + p.1
  σyy _ := 0
  σxy _ := 0
  σzz _ := 0
  cxx _ := 0
  cyy _ := 0
  cxy _ := 0
  ux p := p.1 + p.1 ^ 2 / 2
  uy _ := 0

theorem stretched_grad (p : ℝ × ℝ) : stretched.uxx p = 1 + p.1 ∧ stretched.uxy p = 0 ∧ stretched.uyx p = 0 ∧
    stretched.uyy p = 0 := by
  obtain ⟨x, y⟩ := p
  have d1 : DifferentiableAt ℝ stretched.ux (x, y) := by unfold stretched; fun_prop
  have ix := hasDerivAt_id' x
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := fderiv_fst_eq d1 (ix.add ((ix.pow 2).div_const 2))
    rw [PlaneFields.uxx, this]; ring
  · exact fderiv_snd_eq d1 (hasDerivAt_const y (x + x ^ 2 / 2))
  · simp [PlaneFields.uyx, stretched]
  · simp [PlaneFields.uyy, stretched]

/-- Conditions 1, 2, 4, 5 and 6 of T3 hold for it. Condition 3 holds with the envelope `T = 2`. -/
theorem stretched_crack : IsPlaneCrack 1 0 0 1 3 1 stretched ∧
    ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → |stretched.σxx p| ≤ 2 ∧ |stretched.σyy p| ≤ 2 ∧ |stretched.σxy p| ≤ 2 ∧
      |stretched.σzz p| ≤ 2 := by
  refine ⟨?_, fun p hp => ?_⟩
  · exact
    { smooth := fun p _ _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold stretched; fun_prop)
      equilibrium := fun p _ _ => by simp [stretched]
      strain := fun p _ _ => by
        obtain ⟨h1, h2, h3, h4⟩ := stretched_grad p
        rw [h1, h2, h3, h4]
        simp [PlaneFields.exx, PlaneFields.eyy, PlaneFields.exy, stretched]
      flow := fun x y _ _ => by
        simp only [stretched, zero_div, mul_zero, zero_mul, neg_zero]
        exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
      entry := ⟨0, fun y _ _ => by simp [stretched]⟩
      faces := fun x _ => by simp [stretched]
      ahead := fun x _ => by simp [stretched]
      bounded := fun r _ => by
        refine ⟨2, fun p _ _ hp => ?_⟩
        have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one : |p.1| ≤ 1)
        simp only [stretched]
        exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by norm_num⟩
      integrable := fun r _ => by
        have h1 : stretched.uyx = fun _ => 0 := funext fun p => (stretched_grad p).2.2.1
        rw [h1]; exact integrableOn_zero
      measurable := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold stretched; fun_prop) }
  · have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one : |p.1| ≤ 1)
    simp only [stretched]
    exact ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num, by norm_num, by norm_num⟩

/-- Its flux is `-π·r²`: it increases towards the tip. -/
theorem stretched_flux (r : ℝ) : planeFlux 1 0 stretched r = -(π * r ^ 2) := by
  have h : ∀ θ, planeDensity 1 0 stretched r θ
      = -(r / 2) * cos θ - r ^ 2 * cos θ ^ 2 - r ^ 3 / 2 * cos θ ^ 3 := by
    intro θ
    rw [planeDensity, (stretched_grad _).1, (stretched_grad _).2.2.1]
    simp only [PlaneFields.energy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.ezz, PlaneFields.exy, stretched]
    ring
  have i1 : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-π) π := fun f hf => hf.intervalIntegrable _ _
  simp only [planeFlux, h]
  rw [intervalIntegral.integral_sub (i1 _ (by fun_prop)) (i1 _ (by fun_prop)),
    intervalIntegral.integral_sub (i1 _ (by fun_prop)) (i1 _ (by fun_prop)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_sq, integral_cos,
    integral_cos_pow_three]
  simp
  ring

/-- **A rigid rotation has no strain**, and its rotation is any number `ω`. -/
theorem rigid_rotation (ω : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => -ω * q.2) p (1, 0) = 0 ∧ fderiv ℝ (fun q : ℝ × ℝ => ω * q.1) p (0, 1) = 0 ∧
    fderiv ℝ (fun q : ℝ × ℝ => -ω * q.2) p (0, 1) + fderiv ℝ (fun q : ℝ × ℝ => ω * q.1) p (1, 0) = 0 ∧
    (fderiv ℝ (fun q : ℝ × ℝ => ω * q.1) p (1, 0) - fderiv ℝ (fun q : ℝ × ℝ => -ω * q.2) p (0, 1)) / 2 = ω := by
  obtain ⟨x, y⟩ := p
  have d1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => -ω * q.2) (x, y) := by fun_prop
  have d2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ω * q.1) (x, y) := by fun_prop
  have e1 := fderiv_fst_eq d1 (hasDerivAt_const x (-ω * y))
  have e2 := fderiv_snd_eq d2 (hasDerivAt_const y (ω * x))
  have e3 := fderiv_snd_eq d1 ((hasDerivAt_id' y).const_mul (-ω))
  have e4 := fderiv_fst_eq d2 ((hasDerivAt_id' x).const_mul ω)
  rw [e1, e2, e3, e4]
  exact ⟨rfl, rfl, by ring, by ring⟩

/-- The power of the flux that belongs to the stress `r^(-1/(n-1))`. -/
theorem flux_power (hn : n ≠ 1) : 1 - 2 * (1 / (n - 1)) = (n - 3) / (n - 1) := by
  have : n - 1 ≠ 0 := sub_ne_zero.2 hn
  field_simp; ring

/-! ## The weighted mean -/

/-- the weighted mean of a function over the circles between `r/2` and `r`, as in T3 -/
noncomputable def ringMean (κ Φ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ ρ in (0 : ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * Φ ρ

/-- The weight of the graphs, `c·((s - 1/4)(1 - s))³` between `1/4` and `1`, with `c = 140·(4/3)^7`. -/
noncomputable def cubic (s : ℝ) : ℝ := 140 * (4 / 3) ^ 7 * max ((s - 1 / 4) * (1 - s)) 0 ^ 3

theorem max_pow_deriv (k : ℕ) (x : ℝ) : HasDerivAt (fun t : ℝ => max t 0 ^ (k + 2)) ((k + 2) * max x 0 ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have : (fun t : ℝ => max t 0 ^ (k + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht; rw [max_eq_right (le_of_lt ht)]; simp
    rw [max_eq_right h.le]; simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq this
  · subst h
    rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero]
    rw [zero_pow (by omega)]
    simp only [sub_zero]
    have h1 : (fun t : ℝ => max t 0 ^ (k + 2)) =O[𝓝 0] fun t : ℝ => t ^ (k + 2) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self t) (abs_nonneg t)
    exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id (by omega))
  · have : (fun t : ℝ => max t 0 ^ (k + 2)) =ᶠ[𝓝 x] fun t => t ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with t ht; rw [max_eq_left (le_of_lt ht)]
    rw [max_eq_left h.le]
    have := (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq this
    simpa using this

/-- It is an admissible weight of T3, nowhere negative. -/
theorem cubic_weight : IsWeight cubic (fun s => 140 * (4 / 3) ^ 7 * (3 * max ((s - 1 / 4) * (1 - s)) 0 ^ 2 * (5 / 4 - 2 * s)))
    (fun s => 140 * (4 / 3) ^ 7 * (3 * (2 * max ((s - 1 / 4) * (1 - s)) 0 * (5 / 4 - 2 * s)) * (5 / 4 - 2 * s)
      + 3 * max ((s - 1 / 4) * (1 - s)) 0 ^ 2 * (-2))) (140 * (4 / 3) ^ 7) ∧ ∀ s, 0 ≤ cubic s := by
  have hu : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s - 1 / 4) * (1 - s)) (5 / 4 - 2 * s) s := fun s => by
    have := ((hasDerivAt_id' s).sub_const (1 / 4)).mul ((hasDerivAt_id' s).const_sub 1)
    convert this using 1; ring
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 5 / 4 - 2 * s) (-2) s := fun s => by
    have := ((hasDerivAt_id' s).const_mul 2).const_sub (5 / 4); convert this using 1; ring
  have hm : ∀ s : ℝ, max ((s - 1 / 4) * (1 - s)) 0 ≤ 9 / 64 := fun s =>
    max_le (by nlinarith [sq_nonneg (s - 5 / 8)]) (by norm_num)
  have hm0 : ∀ s : ℝ, 0 ≤ max ((s - 1 / 4) * (1 - s)) 0 := fun s => le_max_right _ _
  have hz : ∀ s : ℝ, s ∉ Ioo (1 / 4 : ℝ) 1 → max ((s - 1 / 4) * (1 - s)) 0 = 0 := fun s hs => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    refine max_eq_right ?_
    rcases hs with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  refine ⟨⟨fun s => ?_, fun s => ?_, fun s hs => ?_, fun s => ?_⟩, fun s => by have := hm0 s; unfold cubic; positivity⟩
  · exact (((max_pow_deriv 1 _).comp s (hu s)).const_mul (140 * (4 / 3) ^ 7)).congr_deriv (by push_cast; ring)
  · refine (((((max_pow_deriv 0 _).comp s (hu s)).const_mul 3).mul (hl s)).const_mul (140 * (4 / 3) ^ 7)).congr_deriv ?_
    push_cast; simp only [Function.comp]; ring
  · unfold cubic; rw [hz s hs]; norm_num
  · have h0 := hm0 s
    have h1 := hm s
    constructor
    · unfold cubic
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 (by linarith))
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 140 * (4 / 3) ^ 7)]
      refine mul_le_of_le_one_right (by positivity) ?_
      by_cases hs : s ∈ Ioo (1 / 4 : ℝ) 1
      · have h2 : |5 / 4 - 2 * s| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc 3 * max ((s - 1 / 4) * (1 - s)) 0 ^ 2 * |5 / 4 - 2 * s| ≤ 3 * (9 / 64) ^ 2 * (3 / 4) := by gcongr
          _ ≤ 1 := by norm_num
      · rw [hz s hs]; norm_num

/-- Its total is 1 and its mean value of `s` is `5/8`. -/
theorem cubic_moments : ∫ s in (1 / 4 : ℝ)..1, cubic s = 1 ∧ ∫ s in (1 / 4 : ℝ)..1, s * cubic s = 5 / 8 := by
  have e : ∀ s ∈ uIcc (1 / 4 : ℝ) 1, cubic s = 140 * (4 / 3) ^ 7 * (-(1 / 64) + 15 / 64 * s - 87 / 64 * s ^ 2
      + 245 / 64 * s ^ 3 - 87 / 16 * s ^ 4 + 15 / 4 * s ^ 5 - s ^ 6) := fun s hs => by
    rw [uIcc_of_le (by norm_num)] at hs
    unfold cubic
    rw [max_eq_left (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2]))]; ring
  have pr : ∀ x : ℝ, HasDerivAt (fun s : ℝ => 140 * (4 / 3) ^ 7 * (-(1 / 64) * s + 15 / 64 * s ^ 2 / 2 - 87 / 64 * s ^ 3 / 3
      + 245 / 64 * s ^ 4 / 4 - 87 / 16 * s ^ 5 / 5 + 15 / 4 * s ^ 6 / 6 - s ^ 7 / 7)) (140 * (4 / 3) ^ 7 * (-(1 / 64)
      + 15 / 64 * x - 87 / 64 * x ^ 2 + 245 / 64 * x ^ 3 - 87 / 16 * x ^ 4 + 15 / 4 * x ^ 5 - x ^ 6)) x := fun x => by
    have m : ∀ (k : ℕ) (a : ℝ), HasDerivAt (fun s : ℝ => a * s ^ (k + 1) / (k + 1)) (a * x ^ k) x := fun k a => by
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      refine (((hasDerivAt_pow (k + 1) x).const_mul a).div_const ((k : ℝ) + 1)).congr_deriv ?_
      push_cast; field_simp
    have := (((((((m 0 (-(1 / 64))).add (m 1 (15 / 64))).sub (m 2 (87 / 64))).add (m 3 (245 / 64))).sub (m 4 (87 / 16))).add
      (m 5 (15 / 4))).sub (m 6 1)).const_mul (140 * (4 / 3) ^ 7)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · ring
    · simp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring
  have pr2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ => 140 * (4 / 3) ^ 7 * (-(1 / 64) * s ^ 2 / 2 + 15 / 64 * s ^ 3 / 3
      - 87 / 64 * s ^ 4 / 4 + 245 / 64 * s ^ 5 / 5 - 87 / 16 * s ^ 6 / 6 + 15 / 4 * s ^ 7 / 7 - s ^ 8 / 8))
      (x * (140 * (4 / 3) ^ 7 * (-(1 / 64) + 15 / 64 * x - 87 / 64 * x ^ 2 + 245 / 64 * x ^ 3 - 87 / 16 * x ^ 4
      + 15 / 4 * x ^ 5 - x ^ 6))) x := fun x => by
    have m : ∀ (k : ℕ) (a : ℝ), HasDerivAt (fun s : ℝ => a * s ^ (k + 1) / (k + 1)) (a * x ^ k) x := fun k a => by
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      refine (((hasDerivAt_pow (k + 1) x).const_mul a).div_const ((k : ℝ) + 1)).congr_deriv ?_
      push_cast; field_simp
    have := (((((((m 1 (-(1 / 64))).add (m 2 (15 / 64))).sub (m 3 (87 / 64))).add (m 4 (245 / 64))).sub (m 5 (87 / 16))).add
      (m 6 (15 / 4))).sub (m 7 1)).const_mul (140 * (4 / 3) ^ 7)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · ring
    · simp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring
  constructor
  · rw [intervalIntegral.integral_congr e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => pr x)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num
  · rw [intervalIntegral.integral_congr (g := fun s => s * (140 * (4 / 3) ^ 7 * (-(1 / 64) + 15 / 64 * s - 87 / 64 * s ^ 2
      + 245 / 64 * s ^ 3 - 87 / 16 * s ^ 4 + 15 / 4 * s ^ 5 - s ^ 6))) (fun s hs => by simp only; rw [e s hs]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => pr2 x) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    norm_num

/-- The mean at the radius `c·r` is the mean at `r` of the function stretched by `c`. -/
theorem ringMean_scale (κ Φ : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    ringMean κ Φ (c * r) = ringMean κ (fun ρ => Φ (c * ρ)) r := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := r)
    (fun ρ => 2 * ρ / (c * r) ^ 2 * κ (ρ ^ 2 / (c * r) ^ 2) * Φ ρ) hc.ne'
  rw [mul_zero, smul_eq_mul] at h
  have h' : ringMean κ Φ (c * r) = c * (c⁻¹ * ringMean κ Φ (c * r)) := by field_simp
  rw [h', ringMean, ← h, ← intervalIntegral.integral_const_mul, ringMean]
  refine intervalIntegral.integral_congr fun ρ _ => ?_
  rw [show (c * ρ) ^ 2 / (c * r) ^ 2 = ρ ^ 2 / r ^ 2 by rw [mul_pow, mul_pow, mul_div_mul_left _ _ (by positivity)]]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · field_simp

/-- **A function that is periodic in the logarithm of the distance has a mean with the same period.** So the mean tends to
zero only if it is zero at every radius. -/
theorem ringMean_periodic (κ : ℝ → ℝ) {Φ : ℝ → ℝ} {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (hΦ : ∀ ρ, Φ (c * ρ) = Φ ρ) :
    (∀ r, ringMean κ Φ (c * r) = ringMean κ Φ r) ∧
      (Tendsto (ringMean κ Φ) (𝓝[>] 0) (𝓝 0) → ∀ r, 0 < r → ringMean κ Φ r = 0) := by
  have e : ∀ r, ringMean κ Φ (c * r) = ringMean κ Φ r := fun r => by rw [ringMean_scale κ Φ h0]; simp only [hΦ]
  refine ⟨e, fun ht r hr => ?_⟩
  have ek : ∀ k : ℕ, ringMean κ Φ (c ^ k * r) = ringMean κ Φ r := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, e, ih]
  have l : Tendsto (fun k : ℕ => c ^ k * r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => by simp only [mem_Ioi]; positivity⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const r
  exact tendsto_nhds_unique ((tendsto_const_nhds).congr fun k => (ek k).symm) (ht.comp l)

theorem weight_zero (hκ : IsWeight κ κ₁ κ₂ H) {r : ℝ} (hr : 0 < r) {ρ : ℝ} (hρ : ρ ∈ Icc 0 (r / 2)) :
    κ (ρ ^ 2 / r ^ 2) = 0 :=
  (hκ.zero _ fun hm => by
    have : ρ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ hρ.1 hρ.2 2
    have : ρ ^ 2 / r ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    exact absurd hm.1 (not_lt.2 this)).1

/-- the derivative of `2ρ³/r²·κ(ρ²/r²)` -/
noncomputable def partDeriv (κ κ₁ : ℝ → ℝ) (r ρ : ℝ) : ℝ :=
  6 * ρ ^ 2 / r ^ 2 * κ (ρ ^ 2 / r ^ 2) + 2 * ρ ^ 3 / r ^ 2 * (κ₁ (ρ ^ 2 / r ^ 2) * (2 * ρ / r ^ 2))

theorem partDeriv_deriv (hκ : IsWeight κ κ₁ κ₂ H) (r ρ : ℝ) :
    HasDerivAt (fun ρ => 2 * ρ ^ 3 / r ^ 2 * κ (ρ ^ 2 / r ^ 2)) (partDeriv κ κ₁ r ρ) ρ := by
  have a : HasDerivAt (fun ρ : ℝ => 2 * ρ ^ 3 / r ^ 2) (6 * ρ ^ 2 / r ^ 2) ρ :=
    (((hasDerivAt_pow 3 ρ).const_mul 2).div_const (r ^ 2)).congr_deriv (by push_cast; ring)
  have q : HasDerivAt (fun ρ : ℝ => ρ ^ 2 / r ^ 2) (2 * ρ / r ^ 2) ρ :=
    ((hasDerivAt_pow 2 ρ).div_const (r ^ 2)).congr_deriv (by push_cast; ring)
  have b : HasDerivAt (fun ρ : ℝ => κ (ρ ^ 2 / r ^ 2)) (κ₁ (ρ ^ 2 / r ^ 2) * (2 * ρ / r ^ 2)) ρ :=
    HasDerivAt.comp (h₂ := κ) (h := fun ρ : ℝ => ρ ^ 2 / r ^ 2) ρ (hκ.d₁ (ρ ^ 2 / r ^ 2)) q
  exact a.mul b

theorem partDeriv_le (hκ : IsWeight κ κ₁ κ₂ H) {r ρ : ℝ} (hr : 0 < r) (h0 : 0 < ρ) (h1 : ρ ≤ r) :
    |partDeriv κ κ₁ r ρ| ≤ 10 * H := by
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  have q1 : ρ ^ 2 / r ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ h0.le h1 2
  have q0 : 0 ≤ ρ ^ 2 / r ^ 2 := by positivity
  have k := hκ.bound (ρ ^ 2 / r ^ 2)
  have e : partDeriv κ κ₁ r ρ
      = 6 * (ρ ^ 2 / r ^ 2) * κ (ρ ^ 2 / r ^ 2) + 4 * (ρ ^ 2 / r ^ 2) ^ 2 * κ₁ (ρ ^ 2 / r ^ 2) := by
    unfold partDeriv
    generalize κ (ρ ^ 2 / r ^ 2) = a
    generalize κ₁ (ρ ^ 2 / r ^ 2) = b
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (6 * (ρ ^ 2 / r ^ 2)), abs_mul (4 * (ρ ^ 2 / r ^ 2) ^ 2), abs_of_nonneg (by positivity : 0 ≤ 6 * (ρ ^ 2 / r ^ 2)),
    abs_of_nonneg (by positivity : 0 ≤ 4 * (ρ ^ 2 / r ^ 2) ^ 2)]
  have a1 : 6 * (ρ ^ 2 / r ^ 2) * |κ (ρ ^ 2 / r ^ 2)| ≤ 6 * 1 * H := by gcongr; exact k.1
  have a2 : 4 * (ρ ^ 2 / r ^ 2) ^ 2 * |κ₁ (ρ ^ 2 / r ^ 2)| ≤ 4 * 1 * H := by
    gcongr
    · exact pow_le_one₀ q0 q1
    · exact k.2
  linarith

theorem swing_parts (hκ : IsWeight κ κ₁ κ₂ H) {r : ℝ} (hr : 0 < r) :
    ringMean κ (fun ρ => sin (1 / ρ)) r = -∫ ρ in (r / 2)..r, partDeriv κ κ₁ r ρ * cos (1 / ρ) := by
  have hk : Continuous κ := continuous_iff_continuousAt.2 fun s => (hκ.d₁ s).continuousAt
  have hc : Continuous κ₁ := continuous_iff_continuousAt.2 fun s => (hκ.d₂ s).continuousAt
  have hpos : ∀ ρ ∈ uIcc (r / 2) r, 0 < ρ := fun ρ hρ => by
    rw [uIcc_of_le (by linarith)] at hρ; linarith [hρ.1]
  have hne : ∀ ρ ∈ uIcc (r / 2) r, ρ ≠ 0 := fun ρ hρ => (hpos ρ hρ).ne'
  have sq : Continuous fun ρ : ℝ => ρ ^ 2 / r ^ 2 := by fun_prop
  have ck : Continuous fun ρ : ℝ => κ (ρ ^ 2 / r ^ 2) := hk.comp sq
  have ck₁ : Continuous fun ρ : ℝ => κ₁ (ρ ^ 2 / r ^ 2) := hc.comp sq
  have cs : ContinuousOn (fun ρ : ℝ => sin (1 / ρ)) (uIcc (r / 2) r) :=
    continuous_sin.comp_continuousOn (continuousOn_const.div continuousOn_id hne)
  have dv : ∀ ρ ∈ uIcc (r / 2) r, HasDerivAt (fun ρ => cos (1 / ρ)) (sin (1 / ρ) / ρ ^ 2) ρ := fun ρ hρ => by
    have := (hasDerivAt_inv (hne ρ hρ)).cos
    simp only [one_div]
    exact this.congr_deriv (by ring)
  have cu' : Continuous (partDeriv κ κ₁ r) := by unfold partDeriv; fun_prop
  have cv' : ContinuousOn (fun ρ => sin (1 / ρ) / ρ ^ 2) (uIcc (r / 2) r) :=
    cs.div (by fun_prop) fun x hx => pow_ne_zero 2 (hne x hx)
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun ρ _ => partDeriv_deriv hκ r ρ) dv
    (cu'.intervalIntegrable _ _) cv'.intervalIntegrable
  rw [weight_zero hκ hr ⟨by positivity, le_rfl⟩, div_self (by positivity), (hκ.zero 1 (by simp)).1, mul_zero, mul_zero,
    zero_mul, zero_mul, sub_zero, zero_sub] at ibp
  have z : ∀ ρ ∈ Icc 0 (r / 2), 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * sin (1 / ρ) = 0 := fun ρ hρ => by
    rw [weight_zero hκ hr hρ, mul_zero, zero_mul]
  have e0 : ∫ ρ in (0 : ℝ)..(r / 2), 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * sin (1 / ρ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun ρ hρ => z ρ (by rwa [uIcc_of_le (by positivity)] at hρ)]
    simp
  have i0 : IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * sin (1 / ρ)) volume 0 (r / 2) := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun ρ hρ => ?_
    rw [uIoc_of_le (by positivity)] at hρ
    exact (z ρ ⟨hρ.1.le, hρ.2⟩).symm
  have c1 : Continuous fun ρ : ℝ => 2 * ρ / r ^ 2 := by fun_prop
  have i1 : IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * sin (1 / ρ)) volume (r / 2) r :=
    ((c1.mul ck).continuousOn.mul cs).intervalIntegrable
  rw [ringMean, ← intervalIntegral.integral_add_adjacent_intervals i0 i1, e0, zero_add, ← ibp]
  refine intervalIntegral.integral_congr fun ρ hρ => ?_
  have := hpos ρ hρ
  generalize κ (ρ ^ 2 / r ^ 2) = a
  generalize sin (1 / ρ) = b
  field_simp

/-- **A mean that tends to zero does not give a limit of the function**: for `sin(1/ρ)` the mean is at most `5·H·r`, for
every admissible weight. -/
theorem ringMean_swing (hκ : IsWeight κ κ₁ κ₂ H) {r : ℝ} (hr : 0 < r) :
    |ringMean κ (fun ρ => sin (1 / ρ)) r| ≤ 5 * H * r := by
  have bd : ∀ ρ ∈ uIoc (r / 2) r, ‖partDeriv κ κ₁ r ρ * cos (1 / ρ)‖ ≤ 10 * H := fun ρ hρ => by
    rw [uIoc_of_le (by linarith)] at hρ
    have t := partDeriv_le hκ hr (by linarith [hρ.1]) hρ.2
    rw [norm_mul, norm_eq_abs, norm_eq_abs]
    exact (mul_le_mul t (abs_cos_le_one _) (abs_nonneg _) ((abs_nonneg _).trans t)).trans_eq (mul_one _)
  rw [swing_parts hκ hr, abs_neg, ← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const bd).trans_eq ?_
  rw [abs_of_pos (by linarith)]; ring

/-- `sin(1/ρ)` is 1 and -1 at radii as small as wanted. -/
theorem swing_values {δ : ℝ} (hδ : 0 < δ) :
    (∃ ρ ∈ Ioo 0 δ, sin (1 / ρ) = 1) ∧ ∃ ρ ∈ Ioo 0 δ, sin (1 / ρ) = -1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have key : ∀ a : ℝ, 0 ≤ a → 0 < a + (k + 1 : ℕ) * (2 * π) ∧ 1 / (a + (k + 1 : ℕ) * (2 * π)) < δ := fun a ha => by
    have h1 : (1 : ℝ) / δ < a + (k + 1 : ℕ) * (2 * π) := by
      push_cast
      have : (k : ℝ) ≤ k * (2 * π) := le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three])
      nlinarith [pi_pos]
    have h0 : 0 < a + (k + 1 : ℕ) * (2 * π) := (by positivity : (0 : ℝ) < 1 / δ).trans h1
    exact ⟨h0, (one_div_lt h0 hδ).2 h1⟩
  constructor
  · obtain ⟨a, b⟩ := key (π / 2) (by positivity)
    exact ⟨_, ⟨one_div_pos.2 a, b⟩, by rw [one_div_one_div, sin_add_nat_mul_two_pi, sin_pi_div_two]⟩
  · obtain ⟨a, b⟩ := key (3 * π / 2) (by positivity)
    exact ⟨_, ⟨one_div_pos.2 a, b⟩, by
      rw [one_div_one_div, sin_add_nat_mul_two_pi, show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]⟩

/-- The same with a unit of length `ℓ`: the mean of `sin(ℓ/ρ)` is at most `5·H·r/ℓ`, and the function is 1 and -1 at radii as
small as wanted. -/
theorem ringMean_swing_length (hκ : IsWeight κ κ₁ κ₂ H) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ r, 0 < r → |ringMean κ (fun ρ => sin (ℓ / ρ)) r| ≤ 5 * H * (r / ℓ)) ∧
    ∀ δ, 0 < δ → (∃ ρ ∈ Ioo 0 δ, sin (ℓ / ρ) = 1) ∧ ∃ ρ ∈ Ioo 0 δ, sin (ℓ / ρ) = -1 := by
  have e : ∀ ρ : ℝ, 1 / (1 / ℓ * ρ) = ℓ / ρ := fun ρ => by rw [one_div, mul_inv, one_div, inv_inv, div_eq_mul_inv]
  constructor
  · intro r hr
    have h1 := ringMean_scale κ (fun ρ => sin (1 / ρ)) (one_div_pos.2 hℓ) r
    have h2 := ringMean_swing hκ (r := 1 / ℓ * r) (by positivity)
    rw [h1] at h2
    simp only [e] at h2
    rwa [one_div_mul_eq_div] at h2
  · intro δ hδ
    have key : ∀ c : ℝ, (∃ ρ ∈ Ioo 0 (δ / ℓ), sin (1 / ρ) = c) → ∃ ρ ∈ Ioo 0 δ, sin (ℓ / ρ) = c := by
      rintro c ⟨ρ, ⟨h1, h2⟩, h3⟩
      refine ⟨ℓ * ρ, ⟨by positivity, by rw [lt_div_iff₀ hℓ] at h2; linarith⟩, ?_⟩
      rw [← h3]; congr 1; rw [div_mul_cancel_left₀ hℓ.ne', one_div]
    obtain ⟨a, b⟩ := swing_values (δ := δ / ℓ) (by positivity)
    exact ⟨key 1 a, key (-1) b⟩

/-- **The mean of the worked example**: for the flux `π·ρ²` and the weight `cubic` it is `5/8·π·r²`. -/
theorem cubic_mean {r : ℝ} (hr : 0 < r) : ringMean cubic (fun ρ => π * ρ ^ 2) r = 5 / 8 * (π * r ^ 2) := by
  have hc : Continuous cubic := by unfold cubic; fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := r) (f := fun ρ => ρ ^ 2 / r ^ 2)
    (f' := fun ρ => 2 * ρ / r ^ 2) (g := fun s => π * r ^ 2 * (s * cubic s))
    (fun ρ _ => ((hasDerivAt_pow 2 ρ).div_const (r ^ 2)).congr_deriv (by push_cast; ring)) (by fun_prop) (by fun_prop)
  have e : ringMean cubic (fun ρ => π * ρ ^ 2) r
      = ∫ ρ in (0 : ℝ)..r, ((fun s => π * r ^ 2 * (s * cubic s)) ∘ fun ρ => ρ ^ 2 / r ^ 2) ρ * (2 * ρ / r ^ 2) := by
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    simp only [Function.comp]
    generalize cubic (ρ ^ 2 / r ^ 2) = a
    field_simp
  have z : ∫ s in (0 : ℝ)..(1 / 4), s * cubic s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      have := (cubic_weight.1.zero s fun h => absurd h.1 (not_lt.2 hs.2)).1
      simp only [this, mul_zero]
  have i : ∀ a b : ℝ, IntervalIntegrable (fun s => s * cubic s) volume a b := fun a b =>
    (continuous_id.mul hc).intervalIntegrable a b
  rw [e, h, div_self (by positivity), zero_pow two_ne_zero, zero_div, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (i 0 (1 / 4)) (i (1 / 4) 1), z, cubic_moments.2]
  ring

/-- The total of the weight `cubic` between 0 and 1 is 1. -/
theorem cubic_total : ∫ s in (0 : ℝ)..1, cubic s = 1 := by
  have hc : Continuous cubic := by unfold cubic; fun_prop
  have z : ∫ s in (0 : ℝ)..(1 / 4), cubic s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le (by norm_num)] at hs
      exact (cubic_weight.1.zero s fun h => absurd h.1 (not_lt.2 hs.2)).1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 4)) (hc.intervalIntegrable (1 / 4) 1),
    z, cubic_moments.1, zero_add]

/-- For a weight that is nowhere negative and has the total 1, a lower bound of the function on the ring is a lower bound
of its mean. -/
theorem ringMean_ge (hκ : IsWeight κ κ₁ κ₂ H) (h0 : ∀ s, 0 ≤ κ s) (h1 : ∫ s in (0 : ℝ)..1, κ s = 1) {Φ : ℝ → ℝ} {r a : ℝ}
    (hr : 0 < r) (hi : IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * Φ ρ) volume 0 r)
    (ha : ∀ ρ ∈ Ioo (r / 2) r, a ≤ Φ ρ) : a ≤ ringMean κ Φ r := by
  have cκ : Continuous κ := continuous_iff_continuousAt.2 fun s => (hκ.d₁ s).continuousAt
  have cw : Continuous fun ρ : ℝ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) := by fun_prop
  have total : ∫ ρ in (0 : ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) = 1 := by
    have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := r) (f := fun ρ : ℝ => ρ ^ 2 / r ^ 2)
      (f' := fun ρ => 2 * ρ / r ^ 2) (g := κ) (fun ρ _ => by
        simpa using ((hasDerivAt_id' ρ).pow 2).div_const (r ^ 2)) (by fun_prop) cκ
    simp only [Function.comp] at this
    rw [show (0 : ℝ) ^ 2 / r ^ 2 = 0 by simp, div_self (by positivity), h1] at this
    rw [← this]; congr 1; ext ρ; ring
  have e : ∫ ρ in (0 : ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * a = a := by
    rw [intervalIntegral.integral_mul_const, total, one_mul]
  rw [← e, ringMean]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hr.le ((cw.mul_const a).intervalIntegrable _ _) hi fun ρ hρ => ?_
  by_cases h2 : r / 2 < ρ
  · exact mul_le_mul_of_nonneg_left (ha ρ ⟨h2, hρ.2⟩) (mul_nonneg (by have := hρ.1; positivity) (h0 _))
  · rw [weight_zero hκ hr ⟨hρ.1.le, not_lt.1 h2⟩, mul_zero, zero_mul, zero_mul]

/-- **A mean that tends to zero excludes an infinite limit.** Suppose that for every admissible weight the mean of `Φ` exists
on small circles and tends to zero. This is statement (a) of T3 for the energy flux. Then `Φ` tends neither to `+∞` nor to
`-∞` at the tip. -/
theorem no_infinite_limit {Φ : ℝ → ℝ}
    (h : ∀ (κ κ₁ κ₂ : ℝ → ℝ) (H : ℝ), IsWeight κ κ₁ κ₂ H →
      (∀ᶠ r in 𝓝[>] 0, IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * Φ ρ) volume 0 r) ∧
        Tendsto (ringMean κ Φ) (𝓝[>] 0) (𝓝 0)) :
    ¬ Tendsto Φ (𝓝[>] 0) atTop ∧ ¬ Tendsto Φ (𝓝[>] 0) atBot := by
  obtain ⟨m1, m2⟩ := h _ _ _ _ cubic_weight.1
  constructor <;> intro hG
  · obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hG (Ici_mem_atTop (1 : ℝ)))
    obtain ⟨r, ⟨a1, a2⟩, a3⟩ :=
      (((m2.eventually (Iio_mem_nhds (zero_lt_one' ℝ))).and (Ioo_mem_nhdsGT hδ)).and m1).exists
    exact absurd a1 (not_lt.2 (ringMean_ge cubic_weight.1 cubic_weight.2 cubic_total a2.1 a3 fun ρ hρ =>
      hs (⟨by linarith [hρ.1, a2.1], hρ.2.trans a2.2⟩ : ρ ∈ Ioo 0 δ)))
  · obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hG (Iic_mem_atBot (-1 : ℝ)))
    obtain ⟨r, ⟨a1, a2⟩, a3⟩ :=
      (((m2.eventually (Ioi_mem_nhds (neg_one_lt_zero (R := ℝ)))).and (Ioo_mem_nhdsGT hδ)).and m1).exists
    have e : ringMean cubic (fun ρ => -Φ ρ) r = -ringMean cubic Φ r := by
      simp only [ringMean, mul_neg, intervalIntegral.integral_neg]
    have b := ringMean_ge (Φ := fun ρ => -Φ ρ) (a := 1) cubic_weight.1 cubic_weight.2 cubic_total a2.1
      (by simp only [mul_neg]; exact a3.neg) fun ρ hρ => by
        have : Φ ρ ≤ -1 := hs (⟨by linarith [hρ.1, a2.1], hρ.2.trans a2.2⟩ : ρ ∈ Ioo 0 δ)
        linarith
    rw [e] at b
    have : (-1 : ℝ) < ringMean cubic Φ r := a1
    linarith

/-- The weight `cubic` and the function `sin (2/ρ)`. At the radius 1/10,000 its mean is below 0.27, while the function is 1
and -1 at smaller distances. -/
theorem Example.ringMean_swing_length_applied : |ringMean cubic (fun ρ => sin (2 / ρ)) (1 / 10000)| < 0.27 ∧
    (∃ ρ ∈ Ioo 0 (1 / 10000), sin (2 / ρ) = 1) ∧ ∃ ρ ∈ Ioo 0 (1 / 10000), sin (2 / ρ) = -1 := by
  obtain ⟨a, b⟩ := ringMean_swing_length cubic_weight.1 two_pos
  exact ⟨(a _ (by norm_num)).trans_lt (by norm_num), b _ (by norm_num)⟩

/-- The function `2 + sin (ln ρ)` has the same values at all distances that differ by the factor `exp (2 π)`. So has its mean
with the weight `cubic`. The mean is at least 1 and does not tend to zero. -/
theorem Example.ringMean_periodic_applied :
    (∀ r, ringMean cubic (fun ρ => 2 + sin (log ρ)) (exp (-(2 * π)) * r) = ringMean cubic (fun ρ => 2 + sin (log ρ)) r) ∧
      ¬ Tendsto (ringMean cubic fun ρ => 2 + sin (log ρ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, b⟩ := ringMean_periodic cubic (Φ := fun ρ => 2 + sin (log ρ)) (c := exp (-(2 * π))) (exp_pos _)
    (exp_lt_one_iff.2 (by linarith [pi_pos])) fun ρ => by
      rcases eq_or_ne ρ 0 with rfl | h
      · simp
      · rw [log_mul (exp_pos _).ne' h, log_exp, neg_add_eq_sub, sin_sub_two_pi]
  refine ⟨a, fun t => ?_⟩
  have cw : Continuous fun ρ : ℝ => 2 * ρ / 1 ^ 2 * cubic (ρ ^ 2 / 1 ^ 2) := by unfold cubic; fun_prop
  have low := ringMean_ge cubic_weight.1 cubic_weight.2 cubic_total (Φ := fun ρ => 2 + sin (log ρ)) (r := 1) (a := 1) one_pos
    (((cw.mul_const 3).intervalIntegrable 0 1).mono_fun
      (cw.measurable.mul (by fun_prop : Measurable fun ρ : ℝ => 2 + sin (log ρ))).aestronglyMeasurable
      (Eventually.of_forall fun ρ => by
        refine (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (norm_mul _ _).symm)
        rw [norm_eq_abs, norm_eq_abs, abs_le, abs_of_pos three_pos]
        constructor <;> linarith [neg_one_le_sin (log ρ), sin_le_one (log ρ)]))
    fun ρ _ => by linarith [neg_one_le_sin (log ρ)]
  linarith [b t 1 one_pos]

/-- The conditions of `no_infinite_limit` hold for `sin(1/ρ)`, a function without a limit. -/
theorem Example.no_infinite_limit_applied : ¬ Tendsto (fun ρ : ℝ => sin (1 / ρ)) (𝓝[>] 0) atTop ∧ ¬ Tendsto (fun ρ : ℝ => sin (1 / ρ)) (𝓝[>] 0) atBot := by
  refine no_infinite_limit fun κ κ₁ κ₂ H hκ => ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have cκ : Continuous κ := continuous_iff_continuousAt.2 fun s => (hκ.d₁ s).continuousAt
    have cw : Continuous fun ρ : ℝ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) := by fun_prop
    refine (cw.intervalIntegrable 0 r).mono_fun
      (cw.measurable.mul (measurable_sin.comp (measurable_const.div measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun ρ => ?_)
    exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_eq_abs]; exact abs_sin_le_one _))
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    have t : Tendsto (fun r : ℝ => 5 * H * r) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_const_mul (5 * H)).tendsto 0
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (Eventually.of_forall fun r => abs_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using ringMean_swing hκ hr

/-! ## The elastic crack in the opening mode: the exponent in T3 -/

/-- **Envelope of finite dissipation** in the plane problem: condition 3 of T3. -/
structure IsPlaneEnvelope (n R : ℝ) (F : PlaneFields) (T : ℝ → ℝ) : Prop where
  anti : AntitoneOn T (Ioc 0 R)
  bound : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 → |F.σxx p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)) ∧
    |F.σyy p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)) ∧ |F.σxy p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)) ∧
    |F.σzz p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2))
  finite : IntervalIntegrable (fun r => T r ^ (n + 1) * r) volume 0 R

/-- the square root of a point of the plane, `a = √r·cos(θ/2)` and `b = √r·sin(θ/2)` -/
noncomputable def root (p : ℝ × ℝ) : ℂ := (⟨p.1, p.2⟩ : ℂ) ^ ((2 : ℕ) : ℂ)⁻¹
@[inherit_doc root] noncomputable def ra (p : ℝ × ℝ) : ℝ := (root p).re
@[inherit_doc root] noncomputable def rb (p : ℝ × ℝ) : ℝ := (root p).im

theorem root_sq (p : ℝ × ℝ) : ra p ^ 2 - rb p ^ 2 = p.1 ∧ 2 * (ra p * rb p) = p.2 := by
  have h : root p ^ 2 = ⟨p.1, p.2⟩ := Complex.cpow_nat_inv_pow _ two_ne_zero
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im] at h1 h2
  exact ⟨by unfold ra rb; linarith, by unfold ra rb; linarith⟩

theorem root_norm (p : ℝ × ℝ) : ra p ^ 2 + rb p ^ 2 = √(p.1 ^ 2 + p.2 ^ 2) := by
  obtain ⟨h1, h2⟩ := root_sq p
  symm; rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← h1, ← h2]; ring

theorem root_pos {p : ℝ × ℝ} (hp : p.2 ≠ 0) : 0 < ra p ^ 2 + rb p ^ 2 := by
  rw [root_norm]; exact sqrt_pos.2 (by positivity)

theorem root_measurable : Measurable ra ∧ Measurable rb := by
  have h1 : Measurable fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous.measurable
  have h : Measurable root := h1.pow_const _
  exact ⟨Complex.measurable_re.comp h, Complex.measurable_im.comp h⟩

theorem root_deriv {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    HasFDerivAt ra ((ra p / (2 * (ra p ^ 2 + rb p ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (rb p / (2 * (ra p ^ 2 + rb p ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
    HasFDerivAt rb ((-rb p / (2 * (ra p ^ 2 + rb p ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (ra p / (2 * (ra p ^ 2 + rb p ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hq := root_pos hp
  have hz : (⟨p.1, p.2⟩ : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hp)
  have hr : root p ^ 2 = ⟨p.1, p.2⟩ := Complex.cpow_nat_inv_pow _ two_ne_zero
  have h0 : root p ≠ 0 := fun h => by
    unfold ra rb at hq; rw [h] at hq; simp at hq
  have hz0 : (⟨p.1, p.2⟩ : ℂ) ≠ 0 := by rw [← hr]; exact pow_ne_zero 2 h0
  have d1 := (Complex.hasStrictDerivAt_cpow_const (c := ((2 : ℕ) : ℂ)⁻¹) hz).hasDerivAt
  have e1 : ((2 : ℕ) : ℂ)⁻¹ * (⟨p.1, p.2⟩ : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹ - 1) = (2 * root p)⁻¹ := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one, show (⟨p.1, p.2⟩ : ℂ) ^ ((2 : ℕ) : ℂ)⁻¹ = root p from rfl, ← hr]
    push_cast; field_simp
  rw [e1] at d1
  have d2 : HasFDerivAt (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p :=
    Complex.equivRealProdCLM.symm.hasFDerivAt
  have d3 : HasFDerivAt root _ p := HasFDerivAt.comp (g := fun z : ℂ => z ^ ((2 : ℕ) : ℂ)⁻¹) p d1.complexToReal_fderiv d2
  have ei : ∀ q : ℝ × ℝ, (2 * root p)⁻¹ * (⟨q.1, q.2⟩ : ℂ)
      = ⟨(ra p * q.1 + rb p * q.2) / (2 * (ra p ^ 2 + rb p ^ 2)), (ra p * q.2 - rb p * q.1) / (2 * (ra p ^ 2 + rb p ^ 2))⟩ := by
    intro q
    have h2 : (2 * root p) ≠ 0 := mul_ne_zero two_ne_zero h0
    rw [inv_mul_eq_iff_eq_mul₀ h2]
    have er : root p = ⟨ra p, rb p⟩ := rfl
    rw [er]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; field_simp; ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]; field_simp; ring
  constructor
  · refine (HasFDerivAt.comp p Complex.reCLM.hasFDerivAt d3).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    have := congrArg Complex.re (ei q)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, smul_eq_mul, Complex.reCLM_apply]
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']; ring
  · refine (HasFDerivAt.comp p Complex.imCLM.hasFDerivAt d3).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    have := congrArg Complex.im (ei q)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, smul_eq_mul, Complex.imCLM_apply]
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']; ring

/-- derivatives of a function of `a` and `b` along `x` and `y` -/
theorem root_lines {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    HasDerivAt (fun s => ra (s, p.2)) (ra p / (2 * (ra p ^ 2 + rb p ^ 2))) p.1 ∧
    HasDerivAt (fun s => rb (s, p.2)) (-rb p / (2 * (ra p ^ 2 + rb p ^ 2))) p.1 ∧
    HasDerivAt (fun s => ra (p.1, s)) (rb p / (2 * (ra p ^ 2 + rb p ^ 2))) p.2 ∧
    HasDerivAt (fun s => rb (p.1, s)) (ra p / (2 * (ra p ^ 2 + rb p ^ 2))) p.2 := by
  obtain ⟨h1, h2⟩ := root_deriv hp
  have lx : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have ly : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 h1 lx).congr_deriv (by simp)
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 h2 lx).congr_deriv (by simp)
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2 h1 ly).congr_deriv (by simp)
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2 h2 ly).congr_deriv (by simp)

/-- **The elastic field of a crack in the opening mode**, plane strain, without creep. `k = K/√(2π)`. With
`a = √r·cos(θ/2)` and `b = √r·sin(θ/2)` the formulas of linear elastic fracture mechanics, for example
`σ_yy = k/√r·cos(θ/2)·(1 + sin(θ/2)·sin(3θ/2))`, are polynomials divided by powers of `r = a² + b²`. -/
noncomputable def openingField (E ν k : ℝ) : PlaneFields where
  σxx p := k * (ra p * (ra p ^ 4 - ra p ^ 2 * rb p ^ 2 + 2 * rb p ^ 4)) / (ra p ^ 2 + rb p ^ 2) ^ 3
  σyy p := k * (ra p ^ 3 * (ra p ^ 2 + 5 * rb p ^ 2)) / (ra p ^ 2 + rb p ^ 2) ^ 3
  σxy p := k * (rb p * ra p ^ 2 * (ra p ^ 2 - 3 * rb p ^ 2)) / (ra p ^ 2 + rb p ^ 2) ^ 3
  σzz p := 2 * ν * k * ra p / (ra p ^ 2 + rb p ^ 2)
  cxx _ := 0
  cyy _ := 0
  cxy _ := 0
  ux p := 2 * (1 + ν) * k / E * (ra p * (1 - 2 * ν) + ra p * rb p ^ 2 / (ra p ^ 2 + rb p ^ 2))
  uy p := 2 * (1 + ν) * k / E * (rb p * (2 - 2 * ν) - rb p * ra p ^ 2 / (ra p ^ 2 + rb p ^ 2))

/-- the gradient of the displacements -/
theorem opening_grad {k : ℝ} (hE : 0 < E) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    (openingField E ν k).uxx p = (openingField E ν k).exx E ν p ∧
    (openingField E ν k).uyy p = (openingField E ν k).eyy E ν p ∧
    (openingField E ν k).uxy p + (openingField E ν k).uyx p = 2 * (openingField E ν k).exy E ν p ∧
    (openingField E ν k).uyx p = (1 + ν) * k / E * (rb p * (ra p ^ 4 * (2 * ν - 1) + ra p ^ 2 * rb p ^ 2 * (4 * ν - 7)
      + rb p ^ 4 * (2 * ν - 2))) / (ra p ^ 2 + rb p ^ 2) ^ 3 := by
  obtain ⟨ax, bx, ay, bY⟩ := root_lines hp
  have hq := root_pos hp
  have hq' := hq.ne'
  obtain ⟨da, db⟩ := root_deriv hp
  have da' := da.differentiableAt
  have db' := db.differentiableAt
  have dux : DifferentiableAt ℝ (openingField E ν k).ux (p.1, p.2) := by
    unfold openingField; fun_prop (disch := exact hq')
  have duy : DifferentiableAt ℝ (openingField E ν k).uy (p.1, p.2) := by
    unfold openingField; fun_prop (disch := exact hq')
  have h1 := fderiv_fst_eq dux (((ax.mul_const (1 - 2 * ν)).add ((ax.mul (bx.pow 2)).div ((ax.pow 2).add (bx.pow 2)) hq')).const_mul (2 * (1 + ν) * k / E))
  have h2 := fderiv_snd_eq dux (((ay.mul_const (1 - 2 * ν)).add ((ay.mul (bY.pow 2)).div ((ay.pow 2).add (bY.pow 2)) hq')).const_mul (2 * (1 + ν) * k / E))
  have h3 := fderiv_fst_eq duy (((bx.mul_const (2 - 2 * ν)).sub ((bx.mul (ax.pow 2)).div ((ax.pow 2).add (bx.pow 2)) hq')).const_mul (2 * (1 + ν) * k / E))
  have h4 := fderiv_snd_eq duy (((bY.mul_const (2 - 2 * ν)).sub ((bY.mul (ay.pow 2)).div ((ay.pow 2).add (bY.pow 2)) hq')).const_mul (2 * (1 + ν) * k / E))
  simp only [PlaneFields.uxx, PlaneFields.uxy, PlaneFields.uyx, PlaneFields.uyy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.exy]
  rw [show p = (p.1, p.2) from rfl, h1, h2, h3, h4]
  simp only [openingField, Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
  generalize ra (p.1, p.2) = a at *
  generalize rb (p.1, p.2) = b at *
  have hE' := hE.ne'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp; push_cast; ring

theorem opening_smooth {k : ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    DifferentiableAt ℝ (openingField E ν k).σxx p ∧ DifferentiableAt ℝ (openingField E ν k).σyy p ∧
    DifferentiableAt ℝ (openingField E ν k).σxy p ∧ DifferentiableAt ℝ (openingField E ν k).ux p ∧
    DifferentiableAt ℝ (openingField E ν k).uy p := by
  have hq' := (root_pos hp).ne'
  have hq3 := pow_ne_zero 3 hq'
  have da := (root_deriv hp).1.differentiableAt
  have db := (root_deriv hp).2.differentiableAt
  unfold openingField
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only; fun_prop (disch := exact hq3)
  · simp only; fun_prop (disch := exact hq3)
  · simp only; fun_prop (disch := exact hq3)
  · simp only; fun_prop (disch := exact hq')
  · simp only; fun_prop (disch := exact hq')

/-- The stresses are in equilibrium in both directions. -/
theorem opening_equilibrium {k : ℝ} {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    fderiv ℝ (openingField E ν k).σxx p (1, 0) + fderiv ℝ (openingField E ν k).σxy p (0, 1) = 0 ∧
    fderiv ℝ (openingField E ν k).σxy p (1, 0) + fderiv ℝ (openingField E ν k).σyy p (0, 1) = 0 := by
  obtain ⟨ax, bx, ay, bY⟩ := root_lines hp
  have hq := root_pos hp
  have hq' := hq.ne'
  have hq3 := pow_ne_zero 3 hq'
  obtain ⟨s1, s2, s3, -, -⟩ := opening_smooth (E := E) (ν := ν) (k := k) hp
  have h1 := fderiv_fst_eq s1 (((ax.mul (((ax.pow 4).sub ((ax.pow 2).mul (bx.pow 2))).add ((bx.pow 4).const_mul 2))).const_mul k).div
    (((ax.pow 2).add (bx.pow 2)).pow 3) hq3)
  have h2 := fderiv_snd_eq s3 ((((bY.mul (ay.pow 2)).mul ((ay.pow 2).sub ((bY.pow 2).const_mul 3))).const_mul k).div
    (((ay.pow 2).add (bY.pow 2)).pow 3) hq3)
  have h3 := fderiv_fst_eq s3 ((((bx.mul (ax.pow 2)).mul ((ax.pow 2).sub ((bx.pow 2).const_mul 3))).const_mul k).div
    (((ax.pow 2).add (bx.pow 2)).pow 3) hq3)
  have h4 := fderiv_snd_eq s2 ((((ay.pow 3).mul ((ay.pow 2).add ((bY.pow 2).const_mul 5))).const_mul k).div
    (((ay.pow 2).add (bY.pow 2)).pow 3) hq3)
  rw [show p = (p.1, p.2) from rfl, h1, h2, h3, h4]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply]
  generalize ra (p.1, p.2) = a at *
  generalize rb (p.1, p.2) = b at *
  constructor <;> · field_simp; push_cast; ring

/-- bounds of the square root and of the stresses -/
theorem opening_bounds {k : ℝ} (hk : 0 ≤ k) {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    |(openingField E ν k).σxx p| ≤ 2 * (1 + |ν|) * k * √(p.1 ^ 2 + p.2 ^ 2) ^ (-(1 / 2) : ℝ) ∧
    |(openingField E ν k).σyy p| ≤ 2 * (1 + |ν|) * k * √(p.1 ^ 2 + p.2 ^ 2) ^ (-(1 / 2) : ℝ) ∧
    |(openingField E ν k).σxy p| ≤ 2 * (1 + |ν|) * k * √(p.1 ^ 2 + p.2 ^ 2) ^ (-(1 / 2) : ℝ) ∧
    |(openingField E ν k).σzz p| ≤ 2 * (1 + |ν|) * k * √(p.1 ^ 2 + p.2 ^ 2) ^ (-(1 / 2) : ℝ) := by
  have hq := root_pos hp
  rw [← root_norm]
  simp only [openingField]
  generalize ra p = a at *
  generalize rb p = b at *
  set q := a ^ 2 + b ^ 2 with hqd
  have e : q ^ (-(1 / 2) : ℝ) = (√q)⁻¹ := by rw [rpow_neg hq.le, sqrt_eq_rpow]
  have sq := sq_sqrt hq.le
  have s0 := sqrt_pos.2 hq
  have a1 : |a| ≤ √q := abs_le_sqrt (by rw [hqd]; nlinarith [sq_nonneg b])
  have b1 : |b| ≤ √q := abs_le_sqrt (by rw [hqd]; nlinarith [sq_nonneg a])
  have key : ∀ c m : ℝ, |c| ≤ √q → |m| ≤ 2 * q ^ 2 → |k * (c * m) / q ^ 3| ≤ 2 * (1 + |ν|) * k * (√q)⁻¹ := by
    intro c m hc hm
    have h1 : |c * m| ≤ √q * (2 * q ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hc hm (abs_nonneg _) s0.le
    rw [abs_div, abs_mul, abs_of_nonneg hk, abs_of_pos (by positivity : 0 < q ^ 3), div_le_iff₀ (by positivity)]
    have h2 : 2 * (1 + |ν|) * k * (√q)⁻¹ * q ^ 3 = (1 + |ν|) * (k * (√q * (2 * q ^ 2))) := by
      have : q ^ 3 = √q ^ 2 * q ^ 2 := by rw [sq]; ring
      rw [this]; field_simp
    rw [h2]
    have h3 : 0 ≤ k * (√q * (2 * q ^ 2)) := by positivity
    calc k * |c * m| ≤ k * (√q * (2 * q ^ 2)) := mul_le_mul_of_nonneg_left h1 hk
      _ ≤ (1 + |ν|) * (k * (√q * (2 * q ^ 2))) := le_mul_of_one_le_left h3 (by linarith [abs_nonneg ν])
  have pa := sq_nonneg a
  have pb := sq_nonneg b
  have pab := mul_nonneg pa pb
  have pa4 := sq_nonneg (a ^ 2)
  have pb4 := sq_nonneg (b ^ 2)
  rw [e]
  refine ⟨key a _ a1 (abs_le.2 ⟨by rw [hqd]; nlinarith, by rw [hqd]; nlinarith⟩), ?_, ?_, ?_⟩
  · rw [show a ^ 3 * (a ^ 2 + 5 * b ^ 2) = a * (a ^ 2 * (a ^ 2 + 5 * b ^ 2)) by ring]
    exact key a _ a1 (abs_le.2 ⟨by rw [hqd]; nlinarith, by rw [hqd]; nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]⟩)
  · rw [show b * a ^ 2 * (a ^ 2 - 3 * b ^ 2) = b * (a ^ 2 * (a ^ 2 - 3 * b ^ 2)) by ring]
    exact key b _ b1 (abs_le.2 ⟨by rw [hqd]; nlinarith, by rw [hqd]; nlinarith⟩)
  · rw [abs_div, abs_of_pos hq, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hk, div_le_iff₀ hq]
    have h2 : 2 * (1 + |ν|) * k * (√q)⁻¹ * q = 2 * (1 + |ν|) * k * √q := by
      nth_rewrite 2 [← sq]; field_simp
    rw [h2]
    have : 2 * |ν| * k ≤ 2 * (1 + |ν|) * k := by nlinarith [abs_nonneg ν]
    exact mul_le_mul this a1 (abs_nonneg _) (by positivity)

/-- the square root on both sides of the line `y = 0` -/
theorem root_conj {x y : ℝ} (hy : y ≠ 0) : ra (x, -y) = ra (x, y) ∧ rb (x, -y) = -rb (x, y) := by
  have h : root (x, -y) = (starRingEnd ℂ) (root (x, y)) := by
    have hz : (⟨x, y⟩ : ℂ).arg ≠ π := fun h => by
      rw [Complex.arg_eq_pi_iff] at h; exact hy h.2
    have hc : (starRingEnd ℂ) (((2 : ℕ) : ℂ)⁻¹) = ((2 : ℕ) : ℂ)⁻¹ := by rw [map_inv₀, map_natCast]
    unfold root
    simp only
    rw [show (⟨x, -y⟩ : ℂ) = (starRingEnd ℂ) ⟨x, y⟩ from rfl, Complex.conj_cpow _ _ hz, hc]
  exact ⟨by unfold ra; rw [h, Complex.conj_re], by unfold rb; rw [h, Complex.conj_im]⟩

/-- on the crack `a = √r·cos(θ/2)` vanishes, ahead of the tip `b = √r·sin(θ/2)` vanishes -/
theorem root_sides (x y : ℝ) : (x < 0 → |ra (x, y)| ≤ |y| / √(-x)) ∧ (0 < x → |rb (x, y)| ≤ |y| / √x) := by
  obtain ⟨h1, h2⟩ := root_sq (x, y)
  simp only at h1 h2
  have h3 : 2 * (|ra (x, y)| * |rb (x, y)|) = |y| := by
    have := congrArg abs h2
    rwa [abs_mul, abs_two, abs_mul] at this
  constructor
  · intro hx
    have hb : √(-x) ≤ |rb (x, y)| := by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg (ra (x, y))])
    have s0 := sqrt_pos.2 (neg_pos.2 hx)
    rw [le_div_iff₀ s0]
    have := mul_le_mul_of_nonneg_left hb (abs_nonneg (ra (x, y)))
    nlinarith [mul_nonneg (abs_nonneg (ra (x, y))) (abs_nonneg (rb (x, y)))]
  · intro hx
    have hb : √x ≤ |ra (x, y)| := by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt (by nlinarith [sq_nonneg (rb (x, y))])
    have s0 := sqrt_pos.2 hx
    rw [le_div_iff₀ s0]
    have := mul_le_mul_of_nonneg_left hb (abs_nonneg (rb (x, y)))
    nlinarith [mul_nonneg (abs_nonneg (ra (x, y))) (abs_nonneg (rb (x, y)))]

theorem line_null : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
  have h : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
  exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae h

/-- ratios of the square root -/
theorem ratio_le {a b : ℝ} (hq : 0 < a ^ 2 + b ^ 2) : 0 ≤ b ^ 2 / (a ^ 2 + b ^ 2) ∧ b ^ 2 / (a ^ 2 + b ^ 2) ≤ 1 ∧
    0 ≤ a ^ 2 / (a ^ 2 + b ^ 2) ∧ a ^ 2 / (a ^ 2 + b ^ 2) ≤ 1 := by
  refine ⟨by positivity, ?_, by positivity, ?_⟩ <;> rw [div_le_one hq] <;> nlinarith [sq_nonneg a, sq_nonneg b]

/-- **The elastic crack in the opening mode satisfies the conditions of T3** on the fields, with `A = 0`. -/
theorem opening_crack {k : ℝ} (hk : 0 ≤ k) (hE : 0 < E) (hR : 0 < R) :
    IsPlaneCrack E ν 0 v n R (openingField E ν k) where
  smooth p hp _ := by obtain ⟨-, h2, h3, h4, h5⟩ := opening_smooth (E := E) (ν := ν) (k := k) hp; exact ⟨h2, h3, h4, h5⟩
  equilibrium p hp _ := (opening_equilibrium hp).2
  strain p hp _ := by
    obtain ⟨h1, h2, h3, -⟩ := opening_grad (ν := ν) (k := k) hE hp
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [openingField]
    · rw [h2]; simp [openingField]
    · rw [h3]; simp [openingField]
  flow x y _ _ := by
    simp only [zero_div, mul_zero, zero_mul, neg_zero]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  entry := ⟨0, fun y _ _ => by simp [openingField]⟩
  faces x hx := by
    have hx0 : 0 < -x := neg_pos.2 hx.2
    have sx := sqrt_pos.2 hx0
    have lim : Tendsto (fun y : ℝ => 5 * k * (|y| / √(-x)) / (-x)) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun y : ℝ => 5 * k * (|y| / √(-x)) / (-x) := by fun_prop
      have := this.tendsto 0
      simp only [abs_zero, zero_div, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hq := root_pos (p := (x, y)) hy
    have h1 := (root_sides x y).1 hx.2
    have hqx : -x ≤ ra (x, y) ^ 2 + rb (x, y) ^ 2 := by
      have := (root_sq (x, y)).1; simp only at this; nlinarith [sq_nonneg (ra (x, y)), sq_nonneg (rb (x, y))]
    obtain ⟨-, -, r3, r4⟩ := ratio_le hq
    simp only [openingField]
    generalize ra (x, y) = a at *
    generalize rb (x, y) = b at *
    have e : k * (a ^ 3 * (a ^ 2 + 5 * b ^ 2)) / (a ^ 2 + b ^ 2) ^ 3
        = k * a * (a ^ 2 / (a ^ 2 + b ^ 2)) * ((a ^ 2 + 5 * b ^ 2) / (a ^ 2 + b ^ 2)) / (a ^ 2 + b ^ 2) := by field_simp
    have r5 : (a ^ 2 + 5 * b ^ 2) / (a ^ 2 + b ^ 2) ≤ 5 := by rw [div_le_iff₀ hq]; nlinarith [sq_nonneg a]
    have r6 : 0 ≤ (a ^ 2 + 5 * b ^ 2) / (a ^ 2 + b ^ 2) := by positivity
    rw [e, norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg r3, abs_of_nonneg r6, abs_of_pos hq]
    have n1 : k * |a| * (a ^ 2 / (a ^ 2 + b ^ 2)) * ((a ^ 2 + 5 * b ^ 2) / (a ^ 2 + b ^ 2)) ≤ k * (|y| / √(-x)) * 1 * 5 := by
      gcongr
    calc _ ≤ k * (|y| / √(-x)) * 1 * 5 / (-x) := div_le_div₀ (by positivity) n1 hx0 hqx
      _ = _ := by ring
  ahead x hx := by
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨h1, h2⟩ := root_conj (x := x) (ne_of_gt hy)
      simp only [openingField, h1, h2]; ring
    · set M := 2 * (1 + ν) * k / E with hM
      have lim : Tendsto (fun y : ℝ => 2 * |M| * (|y| / √x) * (|2 - 2 * ν| + 1)) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun y : ℝ => 2 * |M| * (|y| / √x) * (|2 - 2 * ν| + 1) := by fun_prop
        have := this.tendsto 0
        simp only [abs_zero, zero_div, mul_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ lim
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y ≠ 0 := ne_of_gt hy
      obtain ⟨h1, h2⟩ := root_conj (x := x) hy'
      have hq := root_pos (p := (x, y)) hy'
      have h3 := (root_sides x y).2 hx.1
      obtain ⟨-, -, r3, r4⟩ := ratio_le hq
      simp only [openingField, h1, h2, ← hM]
      generalize ra (x, y) = a at *
      generalize rb (x, y) = b at *
      have e : M * (b * (2 - 2 * ν) - b * a ^ 2 / (a ^ 2 + b ^ 2)) - M * (-b * (2 - 2 * ν) - -b * a ^ 2 / (a ^ 2 + (-b) ^ 2))
          = 2 * M * b * ((2 - 2 * ν) - a ^ 2 / (a ^ 2 + b ^ 2)) := by rw [neg_sq]; ring
      rw [e, norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two]
      have n1 : |2 - 2 * ν - a ^ 2 / (a ^ 2 + b ^ 2)| ≤ |2 - 2 * ν| + 1 :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg r3]; linarith)
      gcongr
  bounded r hr := by
    set M := 2 * (1 + ν) * k / E with hM
    refine ⟨|M| * ((1 + R) * (2 * |ν| + 3)), fun p hp _ hpR => ?_⟩
    have hq := root_pos hp
    have hqR : ra p ^ 2 + rb p ^ 2 ≤ R := by rw [root_norm]; exact (sqrt_le_sqrt hpR.le).trans_eq (sqrt_sq hR.le)
    obtain ⟨r1, r2, r3, r4⟩ := ratio_le hq
    simp only [openingField, ← hM]
    generalize ra p = a at *
    generalize rb p = b at *
    have a1 : |a| ≤ 1 + R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) (by linarith)
    have b1 : |b| ≤ 1 + R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by linarith)
    have n0 := abs_nonneg ν
    have t1 : |1 - 2 * ν + b ^ 2 / (a ^ 2 + b ^ 2)| ≤ 2 * |ν| + 3 := by
      obtain ⟨u1, u2⟩ := abs_le.1 (le_refl |ν|)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have t2 : |2 - 2 * ν - a ^ 2 / (a ^ 2 + b ^ 2)| ≤ 2 * |ν| + 3 := by
      obtain ⟨u1, u2⟩ := abs_le.1 (le_refl |ν|)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [show a * (1 - 2 * ν) + a * b ^ 2 / (a ^ 2 + b ^ 2) = a * (1 - 2 * ν + b ^ 2 / (a ^ 2 + b ^ 2)) by ring,
      show b * (2 - 2 * ν) - b * a ^ 2 / (a ^ 2 + b ^ 2) = b * (2 - 2 * ν - a ^ 2 / (a ^ 2 + b ^ 2)) by ring,
      abs_mul, abs_mul, abs_mul, abs_mul]
    constructor <;> gcongr
  integrable r hr := by
    obtain ⟨ma, mb⟩ := root_measurable
    have mq : Measurable fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
    have ms : MeasurableSet {p : ℝ × ℝ | r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2} :=
      (measurableSet_le measurable_const mq).inter (measurableSet_lt mq measurable_const)
    have fin : volume {p : ℝ × ℝ | r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2} < ⊤ := by
      refine (measure_mono (t := Icc (-R) R ×ˢ Icc (-R) R) fun p hp => ?_).trans_lt
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top
      have h1 := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [hp.2, sq_nonneg p.2]) hR.le : |p.1| ≤ R)
      have h2 := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [hp.2, sq_nonneg p.1]) hR.le : |p.2| ≤ R)
      exact ⟨⟨h1.1, h1.2⟩, h2.1, h2.2⟩
    set g : ℝ × ℝ → ℝ := fun p => (1 + ν) * k / E * (rb p * (ra p ^ 4 * (2 * ν - 1) + ra p ^ 2 * rb p ^ 2 * (4 * ν - 7)
      + rb p ^ 4 * (2 * ν - 2))) / (ra p ^ 2 + rb p ^ 2) ^ 3 with hg
    have eg : (openingField E ν k).uyx =ᵐ[volume] g := by
      filter_upwards [line_null] with p hp using (opening_grad hE hp).2.2.2
    have mg : Measurable g := by rw [hg]; fun_prop
    refine Integrable.congr ?_ (ae_restrict_of_ae eg.symm)
    refine Measure.integrableOn_of_bounded (M := |(1 + ν) * k / E| * ((1 + R) * (14 * (|ν| + 1))) / r) fin.ne mg.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem ms, ae_restrict_of_ae line_null] with p hp hp2
    have hq := root_pos hp2
    have hqR : ra p ^ 2 + rb p ^ 2 ≤ R := by rw [root_norm]; exact (sqrt_le_sqrt hp.2.le).trans_eq (sqrt_sq hR.le)
    have hqr : r ≤ ra p ^ 2 + rb p ^ 2 := by rw [root_norm]; exact (sqrt_sq hr.1.le).symm.trans_le (sqrt_le_sqrt hp.1)
    obtain ⟨r1, r2, r3, r4⟩ := ratio_le hq
    simp only [hg]
    generalize ra p = a at *
    generalize rb p = b at *
    have b1 : |b| ≤ 1 + R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by linarith)
    have hq' := hq.ne'
    have e : (1 + ν) * k / E * (b * (a ^ 4 * (2 * ν - 1) + a ^ 2 * b ^ 2 * (4 * ν - 7) + b ^ 4 * (2 * ν - 2))) / (a ^ 2 + b ^ 2) ^ 3
        = (1 + ν) * k / E * (b * ((a ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 * (2 * ν - 1) + a ^ 2 / (a ^ 2 + b ^ 2) * (b ^ 2 / (a ^ 2 + b ^ 2)) * (4 * ν - 7)
          + (b ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 * (2 * ν - 2))) / (a ^ 2 + b ^ 2) := by field_simp
    have n0 := abs_nonneg ν
    have h2 : ∀ u w c : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ w → w ≤ 1 → |u * w * c| ≤ |c| := fun u w c u0 u1 w0 w1 => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg u0 w0)]
      exact mul_le_of_le_one_left (abs_nonneg c) ((mul_le_mul u1 w1 w0 zero_le_one).trans_eq (one_mul 1))
    have t : |(a ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 * (2 * ν - 1) + a ^ 2 / (a ^ 2 + b ^ 2) * (b ^ 2 / (a ^ 2 + b ^ 2)) * (4 * ν - 7)
          + (b ^ 2 / (a ^ 2 + b ^ 2)) ^ 2 * (2 * ν - 2)| ≤ 14 * (|ν| + 1) := by
      have s1 := h2 _ _ (2 * ν - 1) r3 r4 r3 r4
      have s2 := h2 _ _ (4 * ν - 7) r3 r4 r1 r2
      have s3 := h2 _ _ (2 * ν - 2) r1 r2 r1 r2
      have c1 : |2 * ν - 1| ≤ 2 * |ν| + 1 := (abs_sub _ _).trans (by rw [abs_mul, abs_two, abs_one])
      have c2 : |4 * ν - 7| ≤ 4 * |ν| + 7 := (abs_sub _ _).trans (by rw [abs_mul]; norm_num)
      have c3 : |2 * ν - 2| ≤ 2 * |ν| + 2 := (abs_sub _ _).trans (by rw [abs_mul, abs_two])
      rw [pow_two (a ^ 2 / (a ^ 2 + b ^ 2)), pow_two (b ^ 2 / (a ^ 2 + b ^ 2))]
      refine (abs_add_three _ _ _).trans ?_
      linarith
    rw [e, norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hq]
    have hr0 := hr.1
    gcongr
  measurable := by
    obtain ⟨ma, mb⟩ := root_measurable
    unfold openingField
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · simp only; fun_prop

/-- Condition 3 of T3 holds for every exponent below 3. -/
theorem opening_envelope {k : ℝ} (hk : 0 < k) (hn : 1 < n) (hn3 : n < 3) (hR : 0 < R) :
    IsPlaneEnvelope n R (openingField E ν k) (fun r => 2 * (1 + |ν|) * k * r ^ (-(1 / 2) : ℝ)) where
  anti x hx y _ hxy := by
    have : 0 ≤ 2 * (1 + |ν|) * k := by positivity
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx.1 hxy (by norm_num)) this
  bound p hp _ := opening_bounds hk.le hp
  finite := (dissipation_crack_iff (by positivity) (by linarith) hR).2 hn3

/-- the square root in polar coordinates -/
theorem root_pol {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) :
    ra (r * cos θ, r * sin θ) = √r * cos (θ / 2) ∧ rb (r * cos θ, r * sin θ) = √r * sin (θ / 2) := by
  have e : ∀ t : ℝ, Complex.exp (t * Complex.I) = ⟨cos t, sin t⟩ := fun t =>
    Complex.ext (Complex.exp_ofReal_mul_I_re t) (Complex.exp_ofReal_mul_I_im t)
  have hz : ((√r : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I)) ^ 2 = ⟨r * cos θ, r * sin θ⟩ := by
    rw [mul_pow, ← Complex.exp_natCast_mul, ← Complex.ofReal_pow, sq_sqrt hr.le]
    have : ((2 : ℕ) : ℂ) * (((θ / 2 : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by push_cast; ring
    rw [this, e]
    apply Complex.ext <;> simp
  have h : root (r * cos θ, r * sin θ) = (√r : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
    have harg : ((√r : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I)).arg = θ / 2 := by
      rw [Complex.arg_ofReal_mul (sqrt_pos.2 hr), Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith [hθ.1, hθ.2, pi_pos]
    unfold root
    simp only
    rw [← hz]
    refine Complex.pow_cpow_nat_inv (n := 2) ?_ ?_ <;> rw [harg] <;> push_cast <;> linarith [hθ.1, hθ.2]
  rw [e] at h
  constructor
  · unfold ra; rw [h]; simp
  · unfold rb; rw [h]; simp

/-- The stresses in polar coordinates are those of linear elastic fracture mechanics. -/
theorem opening_stress {k : ℝ} {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) :
    (openingField E ν k).σxx (r * cos θ, r * sin θ) = k / √r * (cos (θ / 2) * (1 - sin (θ / 2) * sin (3 * (θ / 2)))) ∧
    (openingField E ν k).σyy (r * cos θ, r * sin θ) = k / √r * (cos (θ / 2) * (1 + sin (θ / 2) * sin (3 * (θ / 2)))) ∧
    (openingField E ν k).σxy (r * cos θ, r * sin θ) = k / √r * (sin (θ / 2) * cos (θ / 2) * cos (3 * (θ / 2))) ∧
    (openingField E ν k).σzz (r * cos θ, r * sin θ) = ν * ((openingField E ν k).σxx (r * cos θ, r * sin θ)
      + (openingField E ν k).σyy (r * cos θ, r * sin θ)) := by
  obtain ⟨h1, h2⟩ := root_pol hr hθ
  have s0 := sqrt_pos.2 hr
  have hs := sin_sq_add_cos_sq (θ / 2)
  simp only [openingField, h1, h2, sin_three_mul, cos_three_mul]
  generalize cos (θ / 2) = c at *
  generalize sin (θ / 2) = s at *
  generalize √r = w at *
  have hq : (w * c) ^ 2 + (w * s) ^ 2 = w ^ 2 := by linear_combination w ^ 2 * hs
  have hs' : s ^ 2 = 1 - c ^ 2 := by linarith
  have s4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [← hs']; ring
  rw [hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; ring_nf; simp only [hs', s4]; ring
  · field_simp; ring_nf; simp only [hs', s4]; ring
  · have e : w * s * (w * c) ^ 2 * ((w * c) ^ 2 - 3 * (w * s) ^ 2) = w ^ 5 * (s * c * (4 * c ^ 3 - 3 * c)) := by
      linear_combination (-3 * w ^ 5 * s * c ^ 2) * hs
    rw [e]; field_simp
  · field_simp; ring_nf; simp only [hs', s4]; ring

/-- The flux per unit angle, `2(1-ν²)k²/E·sin²θ`. -/
theorem opening_density {k : ℝ} (hE : 0 < E) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) (hs : sin θ ≠ 0) :
    planeDensity E ν (openingField E ν k) r θ = 2 * (1 - ν ^ 2) * k ^ 2 / E * sin θ ^ 2 := by
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℝ, 0 < w ∧ w ^ 2 = r := ⟨√r, sqrt_pos.2 hr, sq_sqrt hr.le⟩
  obtain ⟨h1, h2⟩ := root_pol hr hθ
  rw [sqrt_sq hw.le] at h1 h2
  have hp : ((w ^ 2 * cos θ, w ^ 2 * sin θ) : ℝ × ℝ).2 ≠ 0 := mul_ne_zero hr.ne' hs
  obtain ⟨g1, -, -, g4⟩ := opening_grad (ν := ν) (k := k) hE hp
  have hsc := sin_sq_add_cos_sq (θ / 2)
  have ec : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by rw [← cos_two_mul]; ring_nf
  have es : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; ring_nf
  rw [planeDensity, g1, g4]
  simp only [PlaneFields.energy, PlaneFields.exx, PlaneFields.eyy, PlaneFields.ezz, PlaneFields.exy, openingField, h1, h2]
  rw [ec, es]
  clear h1 h2 hp g1 g4 ec es hs hr hθ
  generalize cos (θ / 2) = c at *
  generalize sin (θ / 2) = s at *
  have hq : (w * c) ^ 2 + (w * s) ^ 2 = w ^ 2 := by linear_combination w ^ 2 * hsc
  have s2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have s4 : s ^ 4 = (1 - c ^ 2) ^ 2 := by rw [← s2]; ring
  have s6 : s ^ 6 = (1 - c ^ 2) ^ 3 := by rw [← s2]; ring
  have s8 : s ^ 8 = (1 - c ^ 2) ^ 4 := by rw [← s2]; ring
  rw [hq]
  field_simp
  ring_nf
  simp only [s2, s4, s6, s8]
  ring

/-- **Energy flux of the elastic crack in the opening mode**, plane strain: `(1-ν²)K²/E` on every circle. -/
theorem opening_flux {K : ℝ} (hE : 0 < E) {r : ℝ} (hr : 0 < r) :
    planeFlux E ν (openingField E ν (K / √(2 * π))) r = (1 - ν ^ 2) * K ^ 2 / E := by
  have h : planeFlux E ν (openingField E ν (K / √(2 * π))) r
      = ∫ θ in (-π)..π, 2 * (1 - ν ^ 2) * (K / √(2 * π)) ^ 2 / E * sin θ ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hp : ∀ᵐ θ : ℝ, θ ≠ π := by simp [ae_iff]
    filter_upwards [ae_sin_ne_zero, hp] with θ hs hne hθ
    rw [uIoc_of_le (by linarith [pi_pos])] at hθ
    exact opening_density hE hr ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩ hs
  rw [h, intervalIntegral.integral_const_mul, integral_sin_sq, div_pow, sq_sqrt (by positivity)]
  simp
  field_simp

/-- **The condition `n ≥ 3` cannot be left out of T3.** For every `1 < n < 3` the elastic crack in the opening mode,
plane strain and `A = 0`, satisfies conditions 1 to 6 of T3, and its flux has the limit `(1-ν²)K²/E`. -/
theorem opening_limit {K : ℝ} (hK : 0 < K) (hE : 0 < E) (hn : 1 < n) (hn3 : n < 3) (hR : 0 < R) :
    IsPlaneCrack E ν 0 v n R (openingField E ν (K / √(2 * π))) ∧
    IsPlaneEnvelope n R (openingField E ν (K / √(2 * π))) (fun r => 2 * (1 + |ν|) * (K / √(2 * π)) * r ^ (-(1 / 2) : ℝ)) ∧
    Tendsto (planeFlux E ν (openingField E ν (K / √(2 * π)))) (𝓝[>] 0) (𝓝 ((1 - ν ^ 2) * K ^ 2 / E)) := by
  have hk : 0 < K / √(2 * π) := by positivity
  refine ⟨opening_crack hk.le hE hR, opening_envelope hk hn hn3 hR, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr using (opening_flux hE hr).symm

/-- `n = 2`, `ν = 0.3`, `E = K = R = 1`: the limit is 0.91. -/
theorem Example.opening_limit_applied : Tendsto (planeFlux 1 0.3 (openingField 1 0.3 (1 / √(2 * π)))) (𝓝[>] 0) (𝓝 0.91) := by
  have := (opening_limit (E := 1) (ν := 0.3) (v := 1) (n := 2) one_pos one_pos one_lt_two (by norm_num) one_pos).2.2
  norm_num at this ⊢; exact this

/-- The envelope of the elastic field `stretched`: with `stretched_crack` and `stretched_flux` it satisfies conditions 1 to 6
of T3 for `n = 3`, and its flux increases towards the tip. -/
theorem stretched_envelope : IsPlaneEnvelope 3 1 stretched (fun _ => 2) where
  anti := antitoneOn_const
  bound p _ hp := stretched_crack.2 p (by simpa using hp)
  finite := Continuous.intervalIntegrable (by fun_prop) _ _

/-- Horizontal equilibrium fails for it. -/
theorem stretched_force (p : ℝ × ℝ) : fderiv ℝ stretched.σxx p (1, 0) + fderiv ℝ stretched.σxy p (0, 1) = 1 := by
  have h1 : DifferentiableAt ℝ stretched.σxx (p.1, p.2) := by unfold stretched; fun_prop
  have := fderiv_fst_eq h1 ((hasDerivAt_id' p.1).const_add 1)
  rw [show p = (p.1, p.2) from rfl, this]
  simp [stretched]

end CrackTipNotes
