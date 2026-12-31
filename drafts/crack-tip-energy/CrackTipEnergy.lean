import Mathlib

/-!
# Energy that reaches the tip of a crack growing in a creeping solid (DRAFT)

Anti-plane shear, steady growth at the speed `v`, no inertia. The plane is `ℂ`: the point `x + i·y`
is seen from the tip, the crack lies on `y = 0, x < 0` and grows towards positive `x`. A stress
`(τ_xz, τ_yz)` or a strain `(γ_xz, γ_yz)` is one complex number, `τ_xz + i·τ_yz`. The strain is
`τ/μ + c`, with the shear modulus `μ` and the creep strain `c`, and creep follows `ċ = A·|τ|^(n-1)·τ`.

* `energyFlux_tendsto_zero` (T1): if `n ≥ 3` and the stress has an envelope of finite dissipation, no
  energy reaches the tip.
* `energyFlux_tendsto_K` (T2): for `1 < n < 3` the same conditions admit a tip that takes up `K²/(2μ)`,
  so `n ≥ 3` cannot be left out of T1.

Equilibrium and compatibility are not needed for T1 and are not assumed. T2 therefore does not say
that its field is the solution for a real crack.
-/

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {A v n R μ : ℝ} {τ c : ℂ → ℂ} {T : ℝ → ℝ}

/-- **Envelope of finite dissipation.** Within the distance `R` of the tip the stress is nowhere above
`T(r)`, which does not increase with the distance `r`, and the integral of `T^(n+1)·r` is finite. For
`A > 0` this integral times `2π·A` is the creep dissipation that belongs to `T`. -/
structure IsEnvelope (n R : ℝ) (τ : ℂ → ℂ) (T : ℝ → ℝ) : Prop where
  anti : AntitoneOn T (Ioc 0 R)
  bound : ∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ R → ‖τ z‖ ≤ T ‖z‖
  finite : IntervalIntegrable (fun r => T r ^ (n + 1) * r) volume 0 R

/-- **Steady power-law creep.** The field moves with the tip, so the rate of a quantity at a material
point is `-v·∂/∂x`, and `ċ = A·|τ|^(n-1)·τ` reads `∂c/∂x = -(A/v)·|τ|^(n-1)·τ` (`flow`). The creep strain
with which the material enters the disc of radius `R` ahead of the tip is bounded (`entry`). -/
structure IsSteadyCreep (A v n R : ℝ) (τ c : ℂ → ℂ) : Prop where
  flow : ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 →
    HasDerivAt (fun s : ℝ => c ⟨s, y⟩) (-((A / v * ‖τ ⟨x, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, y⟩)) x
  entry : ∃ c₀ : ℝ, ∀ y : ℝ, y ≠ 0 → |y| ≤ R → ‖c ⟨√(R ^ 2 - y ^ 2), y⟩‖ ≤ c₀

theorem IsEnvelope.nonneg (h : IsEnvelope n R τ T) {r : ℝ} (hr : r ∈ Ioc 0 R) : 0 ≤ T r := by
  have := h.bound ⟨0, r⟩ (by simpa using hr.1.ne') (by
    rw [show (⟨0, r⟩ : ℂ) = r * Complex.I by apply Complex.ext <;> simp]
    simpa [abs_of_pos hr.1] using hr.2)
  rw [show (⟨0, r⟩ : ℂ) = r * Complex.I by apply Complex.ext <;> simp] at this
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, norm_eq_abs, abs_of_pos hr.1] at this
  exact (norm_nonneg _).trans this

/-- The condition of finite dissipation keeps the envelope below any multiple of `r^(-2/(n+1))` near the tip. -/
theorem IsEnvelope.small (h : IsEnvelope n R τ T) (hn : 1 < n) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 δ, T r ≤ ε * r ^ (-(2 / (n + 1))) := by
  have hn1 : 0 < n + 1 := by linarith
  have hcont : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, T s ^ (n + 1) * s) (Icc 0 R) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun r => T r ^ (n + 1) * r) (a := 0) (b := R) (by
        rw [uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 h.finite)
    rwa [uIcc_of_le hR.le] at this
  have hlim := (hcont 0 (left_mem_Icc.2 hR.le)).tendsto
  simp only [intervalIntegral.integral_same] at hlim
  have hev : ∀ᶠ r in 𝓝[Icc 0 R] (0 : ℝ), (∫ s in (0 : ℝ)..r, T s ^ (n + 1) * s) < ε ^ (n + 1) / 4 :=
    hlim.eventually_lt_const (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min (δ / 2) R, ⟨by positivity, min_le_right _ _⟩, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hrR : r ≤ R := hr.2.trans (min_le_right _ _)
  have hrδ : r < δ := by linarith [hr.2.trans (min_le_left _ _)]
  have hF : (∫ s in (0 : ℝ)..r, T s ^ (n + 1) * s) < ε ^ (n + 1) / 4 :=
    hball ⟨by simpa [abs_of_pos hr0] using hrδ, hr0.le, hrR⟩
  have hT : 0 ≤ T r := h.nonneg ⟨hr0, hrR⟩
  have hint : IntervalIntegrable (fun s => T s ^ (n + 1) * s) volume 0 r :=
    h.finite.mono_set (by rw [uIcc_of_le hr0.le, uIcc_of_le hR.le]; exact Icc_subset_Icc_right hrR)
  have hi1 : IntervalIntegrable (fun s => T s ^ (n + 1) * s) volume 0 (r / 2) :=
    hint.mono_set (by rw [uIcc_of_le hr0.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith))
  have hi2 : IntervalIntegrable (fun s => T s ^ (n + 1) * s) volume (r / 2) r :=
    hint.mono_set (by rw [uIcc_of_le hr0.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..(r / 2), T s ^ (n + 1) * s := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict (by linarith) ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    have : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with s hs hs'
    have hs0 : 0 < s := lt_of_le_of_ne hs'.1 (Ne.symm hs)
    exact mul_nonneg (rpow_nonneg (h.nonneg ⟨hs0, by linarith [hs'.2]⟩) _) hs0.le
  have h2 : T r ^ (n + 1) * (r / 2) * (r / 2) ≤ ∫ s in (r / 2)..r, T s ^ (n + 1) * s := by
    have := intervalIntegral.integral_mono_on (a := r / 2) (b := r) (by linarith)
      (intervalIntegrable_const (c := T r ^ (n + 1) * (r / 2)) (μ := volume)) hi2 (fun s hs => by
        have hs0 : 0 < s := by linarith [hs.1]
        have : T r ≤ T s := h.anti ⟨hs0, hs.2.trans hrR⟩ ⟨hr0, hrR⟩ hs.2
        exact mul_le_mul (rpow_le_rpow hT this hn1.le) hs.1 (by linarith) (rpow_nonneg (hT.trans this) _))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    calc _ = (r - r / 2) * (T r ^ (n + 1) * (r / 2)) := by ring
      _ ≤ _ := this
  have h3 : T r ^ (n + 1) * r ^ 2 ≤ ε ^ (n + 1) := by nlinarith
  have h4 : T r ^ (n + 1) ≤ (ε * r ^ (-(2 / (n + 1)))) ^ (n + 1) := by
    rw [mul_rpow hε.le (rpow_nonneg hr0.le _), ← rpow_mul hr0.le,
      show -(2 / (n + 1)) * (n + 1) = -2 by field_simp, rpow_neg hr0.le, rpow_two, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact h3
  exact (rpow_le_rpow_iff hT (by positivity) hn1).1 h4

/-- The creep strain near the tip is bounded but for a small multiple of `|y|^(-(n-1)/(n+1))`. -/
theorem creep_bound (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c) (hA : 0 ≤ A) (hv : 0 < v)
    (hn : 1 < n) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, 0 ≤ M ∧ ∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ R → ‖c z‖ ≤ M + ε * |z.im| ^ (1 - 2 * n / (n + 1)) := by
  have hn1 : 0 < n + 1 := by linarith
  obtain ⟨c₀, hc₀⟩ := hc.entry
  set q := 2 * n / (n + 1) with hq
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ hn1]; linarith
  -- a small envelope constant
  set K : ℝ := A / v * 2 ^ q * (2 / (q - 1)) + 1 with hK
  have hq0 : 0 < q - 1 := by linarith
  have hK0 : 0 < K := by positivity
  obtain ⟨δ, hδ, hsm⟩ := h.small hn hR (ε := (ε / K) ^ (1 / n)) (by positivity)
  have hTδ : 0 ≤ T δ := h.nonneg hδ
  -- the rate of creep strain along a line
  have hrate : ∀ r ∈ Ioc 0 R, T r ^ n ≤ T δ ^ n + ε / K * r ^ (-q) := by
    intro r hr
    have hr0 := hr.1
    rcases le_total r δ with hrδ | hrδ
    · have h1 : T r ^ n ≤ ((ε / K) ^ (1 / n) * r ^ (-(2 / (n + 1)))) ^ n :=
        rpow_le_rpow (h.nonneg hr) (hsm r ⟨hr.1, hrδ⟩) (by linarith)
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity), ← rpow_mul hr0.le,
        one_div_mul_cancel (by linarith), rpow_one, show -(2 / (n + 1)) * n = -q by rw [hq]; ring] at h1
      linarith [rpow_nonneg hTδ n]
    · have h1 : T r ^ n ≤ T δ ^ n := rpow_le_rpow (h.nonneg hr) (h.anti hδ hr hrδ) (by linarith)
      have : 0 ≤ ε / K * r ^ (-q) := by positivity
      linarith
  refine ⟨|c₀| + A / v * T δ ^ n * (2 * R), by positivity, ?_⟩
  intro z hz hzR
  obtain ⟨x, y⟩ := z
  simp only at hz ⊢
  set u := |y| with hu
  have hu0 : 0 < u := abs_pos.2 hz
  have hsq : x ^ 2 + y ^ 2 ≤ R ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hzR 2
    rw [Complex.sq_norm, Complex.normSq_mk] at this; nlinarith
  set X := √(R ^ 2 - y ^ 2) with hX
  have hXx : |x| ≤ X := by rw [hX]; exact abs_le_sqrt (by linarith)
  have hXR : X ≤ R := by rw [hX]; exact (sqrt_le_sqrt (by nlinarith [sq_nonneg y])).trans (sqrt_sq hR.le).le
  have hX2 : X ^ 2 = R ^ 2 - y ^ 2 := by rw [hX]; exact sq_sqrt (by nlinarith [sq_nonneg x])
  have hx1 : -X ≤ x := (abs_le.1 hXx).1
  have hx2 : x ≤ X := (abs_le.1 hXx).2
  -- majorant of the rate
  set g : ℝ → ℝ := fun s => (|s| + u) ^ (-q) with hg
  have hgc : Continuous g := by
    refine Continuous.rpow_const (by fun_prop) (fun s => Or.inl ?_); positivity
  have hyR : |y| ≤ R := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) hR.le
  set k : ℝ := ε / K * 2 ^ q with hk
  have hk0 : 0 ≤ k := by positivity
  have hAv : 0 ≤ A / v := by positivity
  -- march from the front of the disc into the wake
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t : ℝ => c ⟨X - t, y⟩) (a := 0) (b := X - x)
    (f' := fun t => (A / v * ‖τ ⟨X - t, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨X - t, y⟩)
    (B := fun t => |c₀| + A / v * (T δ ^ n * t + k * ∫ s in (X - t)..X, g s))
    (B' := fun t => A / v * (T δ ^ n + k * g (X - t)))
  have hin : ∀ t ∈ Icc 0 (X - x), (X - t) ^ 2 + y ^ 2 ≤ R ^ 2 := by
    intro t ht
    have : (X - t) ^ 2 ≤ X ^ 2 := sq_le_sq' (by linarith [ht.2]) (by linarith [ht.1])
    linarith
  have hder : ∀ t ∈ Icc 0 (X - x), HasDerivAt (fun t : ℝ => c ⟨X - t, y⟩)
      ((A / v * ‖τ ⟨X - t, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨X - t, y⟩) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => c ⟨X - t, y⟩)
        ((-1 : ℝ) • -((A / v * ‖τ ⟨X - t, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨X - t, y⟩)) t :=
      (hc.flow (X - t) y hz (hin t ht)).scomp t ((hasDerivAt_id t).const_sub X)
    rwa [neg_one_smul, neg_neg] at h1
  have key' := key (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simpa using (hc₀ y hz hyR).trans (le_abs_self c₀))
    (fun t => by
      have hI : HasDerivAt (fun t => ∫ s in (X - t)..X, g s) (g (X - t)) t := by
        have : HasDerivAt (fun t => ∫ s in (X - t)..X, g s) ((-1 : ℝ) • -g (X - t)) t :=
          (intervalIntegral.integral_hasDerivAt_left (hgc.intervalIntegrable (X - t) X)
          (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).scomp t ((hasDerivAt_id t).const_sub X)
        rwa [neg_one_smul, neg_neg] at this
      have := (((hasDerivAt_id t).const_mul (T δ ^ n)).add (hI.const_mul k)).const_mul (A / v)
      simpa using this.const_add |c₀|)
    (fun t ht => by
      have ht' : t ∈ Icc 0 (X - x) := ⟨ht.1, ht.2.le⟩
      set w : ℂ := ⟨X - t, y⟩ with hw
      have hwn : ‖w‖ ^ 2 = (X - t) ^ 2 + y ^ 2 := by rw [Complex.sq_norm, hw, Complex.normSq_mk]; ring
      have hwR : ‖w‖ ≤ R := abs_le_of_sq_le_sq (by rw [hwn]; exact hin t ht') hR.le |> (le_abs_self _).trans
      have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (fun h0 => hz (by simpa [hw] using congrArg Complex.im h0))
      have hτ : ‖τ w‖ ≤ T ‖w‖ := h.bound w (by simpa [hw] using hz) hwR
      have e1 : ‖τ w‖ ^ (n - 1) * ‖τ w‖ = ‖τ w‖ ^ n := by
        rcases (norm_nonneg (τ w)).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, zero_rpow (by linarith)]
        · rw [← rpow_add_one h0.ne', sub_add_cancel]
      have hsum : |X - t| + u ≤ 2 * ‖w‖ := by
        have a1 : |X - t| ≤ ‖w‖ := by simpa [hw] using Complex.abs_re_le_norm w
        have a2 : u ≤ ‖w‖ := by simpa [hw] using Complex.abs_im_le_norm w
        linarith
      have hpow : ‖w‖ ^ (-q) ≤ 2 ^ q * g (X - t) := by
        have b0 : 0 < |X - t| + u := by positivity
        have b1 : ‖w‖ ^ (-q) ≤ ((|X - t| + u) / 2) ^ (-q) :=
          rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        rw [div_rpow b0.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm] at b1
        exact b1
      rw [norm_smul, norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, e1]
      refine mul_le_mul_of_nonneg_left ?_ hAv
      calc ‖τ w‖ ^ n ≤ T ‖w‖ ^ n := rpow_le_rpow (norm_nonneg _) hτ (by linarith)
        _ ≤ T δ ^ n + ε / K * ‖w‖ ^ (-q) := hrate _ ⟨hw0, hwR⟩
        _ ≤ T δ ^ n + ε / K * (2 ^ q * g (X - t)) := by gcongr
        _ = T δ ^ n + k * g (X - t) := by rw [hk]; ring)
    (right_mem_Icc.2 (by linarith))
  simp only [sub_sub_cancel] at key'
  -- the integral of the majorant
  have hg0 : ∀ s, 0 ≤ g s := fun s => by positivity
  have half : ∫ s in (0 : ℝ)..X, g s ≤ u ^ (1 - q) / (q - 1) := by
    have hX0 : 0 ≤ X := sqrt_nonneg _
    have e : ∫ s in (0 : ℝ)..X, g s = ∫ s in (0 : ℝ)..X, (fun s => s ^ (-q)) (s + u) := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [uIcc_of_le hX0] at hs
      simp only [hg, abs_of_nonneg hs.1]
    rw [e, intervalIntegral.integral_comp_add_right (fun s => s ^ (-q)), zero_add,
      integral_rpow (Or.inr ⟨by linarith, by
        rw [uIcc_of_le (by linarith)]; exact fun h0 => absurd h0.1 (by linarith)⟩)]
    rw [show -q + 1 = -(q - 1) by ring, div_neg, ← neg_div, show 1 - q = -(q - 1) by ring]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    have : 0 ≤ (X + u) ^ (-(q - 1)) := by positivity
    linarith
  have full : ∫ s in x..X, g s ≤ 2 / (q - 1) * u ^ (1 - q) := by
    have ii := fun a b => hgc.intervalIntegrable (μ := volume) a b
    have e1 : ∫ s in (-X)..(0 : ℝ), g s = ∫ s in (0 : ℝ)..X, g s := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := X) g
      rw [neg_zero] at this
      rw [← this]; exact intervalIntegral.integral_congr (fun s _ => by simp [hg])
    have e2 := intervalIntegral.integral_add_adjacent_intervals (ii (-X) x) (ii x X)
    have e3 := intervalIntegral.integral_add_adjacent_intervals (ii (-X) 0) (ii 0 X)
    have e4 : 0 ≤ ∫ s in (-X)..x, g s := intervalIntegral.integral_nonneg hx1 (fun s _ => hg0 s)
    calc _ ≤ 2 * (u ^ (1 - q) / (q - 1)) := by linarith
      _ = _ := by ring
  refine key'.trans ?_
  have hu1 : 0 ≤ u ^ (1 - q) := by positivity
  have f1 : A / v * (T δ ^ n * (X - x)) ≤ A / v * T δ ^ n * (2 * R) := by
    rw [mul_assoc]; gcongr; linarith
  have f2 : A / v * (k * ∫ s in x..X, g s) ≤ ε * u ^ (1 - q) := by
    calc _ ≤ A / v * (k * (2 / (q - 1) * u ^ (1 - q))) := by gcongr
      _ = ε * u ^ (1 - q) * ((K - 1) / K) := by rw [hk, hK]; field_simp; ring
      _ ≤ ε * u ^ (1 - q) * 1 := by
        gcongr; rw [div_le_one hK0]; linarith
      _ = _ := mul_one _
  linarith [mul_add (A / v) (T δ ^ n * (X - x)) (k * ∫ s in x..X, g s)]

/-! ### the circle -/

theorem intervalIntegrable_abs_rpow {a : ℝ} (ha : -1 < a) (x y : ℝ) :
    IntervalIntegrable (fun s : ℝ => |s| ^ a) volume x y := by
  have pos : ∀ b, 0 ≤ b → IntervalIntegrable (fun s : ℝ => |s| ^ a) volume 0 b := fun b hb =>
    (intervalIntegral.intervalIntegrable_rpow' ha).congr (fun s hs => by
      rw [uIoc_of_le hb] at hs; simp only [abs_of_pos hs.1])
  have all : ∀ b, IntervalIntegrable (fun s : ℝ => |s| ^ a) volume 0 b := by
    intro b
    rcases le_total 0 b with hb | hb
    · exact pos b hb
    · have := IntervalIntegrable.comp_sub_left (pos (-b) (by linarith)) 0
      simpa using this
  exact (all x).symm.trans (all y)

/-- a majorant of `|sin θ| ^ a` for a negative power, one term for each point where the sine is zero -/
noncomputable def sineMajorant (a θ : ℝ) : ℝ := (2 / π) ^ a * (|θ| ^ a + |θ - π| ^ a + |θ + π| ^ a)

theorem sineMajorant_integrable {a : ℝ} (ha : -1 < a) :
    IntervalIntegrable (sineMajorant a) volume (-π) π := by
  have h0 := intervalIntegrable_abs_rpow ha
  have h1 : IntervalIntegrable (fun θ => |θ - π| ^ a) volume (-π) π := by
    simpa using (h0 (-π - π) (π - π)).comp_sub_right π
  have h2 : IntervalIntegrable (fun θ => |θ + π| ^ a) volume (-π) π := by
    simpa using (h0 (-π + π) (π + π)).comp_add_right π
  exact (((h0 _ _).add h1).add h2).const_mul _

theorem sineMajorant_nonneg (a θ : ℝ) : 0 ≤ sineMajorant a θ := by
  unfold sineMajorant; positivity

theorem abs_sin_rpow_le {a θ : ℝ} (ha : a ≤ 0) (h1 : -π ≤ θ) (h2 : θ ≤ π) (h : sin θ ≠ 0) :
    |sin θ| ^ a ≤ sineMajorant a θ := by
  have main : ∀ φ, 0 < φ → φ ≤ π / 2 → ∀ w, |sin θ| = sin φ → |w| = φ → |sin θ| ^ a ≤ (2 / π) ^ a * |w| ^ a := by
    intro φ h0 hφ w e1 e2
    rw [e1, e2, ← mul_rpow (by positivity) h0.le]
    exact rpow_le_rpow_of_nonpos (by positivity) (mul_le_sin h0.le hφ) ha
  have nn : ∀ w : ℝ, 0 ≤ (2 / π) ^ a * |w| ^ a := fun w => by positivity
  have hθ0 : θ ≠ 0 := fun h0 => h (by rw [h0, sin_zero])
  have hθ1 : θ ≠ π := fun h0 => h (by rw [h0, sin_pi])
  have hθ2 : θ ≠ -π := fun h0 => h (by rw [h0, sin_neg, sin_pi, neg_zero])
  have l1 := lt_of_le_of_ne h1 (Ne.symm hθ2)
  have l2 := lt_of_le_of_ne h2 hθ1
  have n0 := nn θ; have n1 := nn (θ - π); have n2 := nn (θ + π)
  unfold sineMajorant
  rw [mul_add, mul_add]
  rcases lt_or_gt_of_ne hθ0 with hs | hs
  · have sneg : |sin θ| = sin (-θ) := by
      rw [sin_neg]; exact abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le hs.le h1)
    rcases le_total (-θ) (π / 2) with hh | hh
    · linarith [main (-θ) (by linarith) hh θ sneg (abs_of_neg hs)]
    · linarith [main (θ + π) (by linarith) (by linarith) (θ + π)
        (by rw [sneg, sin_add_pi, sin_neg]) (abs_of_pos (by linarith))]
  · have spos : |sin θ| = sin θ := abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.le h2)
    rcases le_total θ (π / 2) with hh | hh
    · linarith [main θ hs hh θ spos (abs_of_pos hs)]
    · linarith [main (π - θ) (by linarith) (by linarith) (θ - π)
        (by rw [spos, sin_pi_sub]) (by rw [abs_of_neg (by linarith)]; ring)]

theorem ae_sin_ne_zero : ∀ᵐ θ : ℝ, sin θ ≠ 0 := by
  have : {θ : ℝ | sin θ = 0}.Countable := by
    refine (countable_range (fun k : ℤ => (k : ℝ) * π)).mono (fun θ hθ => ?_)
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hθ
    exact ⟨k, hk⟩
  simpa [ae_iff] using this.measure_zero volume

/-- The point at the distance `r` from the tip, in the direction `θ`. -/
noncomputable def point (r θ : ℝ) : ℂ := ⟨r * cos θ, r * sin θ⟩

theorem norm_point {r θ : ℝ} (hr : 0 ≤ r) : ‖point r θ‖ = r := by
  have : ‖point r θ‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, point, Complex.normSq_mk]; nlinarith [sin_sq_add_cos_sq θ]
  exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 this

/-- The part of the energy flux that contains the creep strain vanishes at the tip, for every `n > 1`. -/
theorem creep_part (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c) (hA : 0 ≤ A) (hv : 0 < v)
    (hn : 1 < n) (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 δ, ∃ g : ℝ → ℝ, IntervalIntegrable g volume (-π) π ∧
      ∫ θ in (-π)..π, g θ ≤ η ∧
      ∀ θ ∈ Icc (-π) π, sin θ ≠ 0 → ‖τ (point r θ)‖ * ‖c (point r θ)‖ * r ≤ g θ := by
  have hn1 : 0 < n + 1 := by linarith
  set p := 2 / (n + 1) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one hn1]; linarith
  set a := 1 - 2 * n / (n + 1) with ha
  have hap : a = p - 1 := by rw [ha, hp]; field_simp; ring
  have ha1 : -1 < a := by linarith
  have ha0 : a ≤ 0 := by linarith
  set J := ∫ θ in (-π)..π, sineMajorant a θ with hJ
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg (by linarith [pi_pos]) (fun θ _ => sineMajorant_nonneg a θ)
  obtain ⟨M, hM0, hM⟩ := creep_bound h hc hA hv hn hR (ε := 1) one_pos
  obtain ⟨δ, hδ, hs⟩ := h.small hn hR (ε := η / (2 * π * M + J + 1)) (by positivity)
  refine ⟨min δ 1, ⟨lt_min hδ.1 one_pos, (min_le_left _ _).trans hδ.2⟩, fun r hr => ?_⟩
  set ε := η / (2 * π * M + J + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hr0 : 0 < r := hr.1
  have hrδ : r ≤ δ := hr.2.trans (min_le_left _ _)
  have hr1 : r ≤ 1 := hr.2.trans (min_le_right _ _)
  have hrR : r ≤ R := hrδ.trans hδ.2
  refine ⟨fun θ => ε * M + ε * sineMajorant a θ,
    intervalIntegrable_const.add ((sineMajorant_integrable ha1).const_mul _), ?_, ?_⟩
  · rw [intervalIntegral.integral_add intervalIntegrable_const ((sineMajorant_integrable ha1).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, ← hJ, smul_eq_mul]
    calc (π - -π) * (ε * M) + ε * J = ε * (2 * π * M + J) := by ring
      _ ≤ ε * (2 * π * M + J + 1) := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      _ = η := by rw [hε]; field_simp
  · intro θ hθ hsin
    have him : (point r θ).im ≠ 0 := mul_ne_zero hr0.ne' hsin
    have hnm : ‖point r θ‖ = r := norm_point hr0.le
    have b1 : ‖τ (point r θ)‖ ≤ ε * r ^ (-p) := by
      have := h.bound _ him (by rw [hnm]; exact hrR)
      rw [hnm] at this; exact this.trans (hs r ⟨hr0, hrδ⟩)
    have b2 : ‖c (point r θ)‖ ≤ M + r ^ a * sineMajorant a θ := by
      have := hM _ him (by rw [hnm]; exact hrR)
      refine this.trans ?_
      rw [one_mul, show (point r θ).im = r * sin θ from rfl, abs_mul, abs_of_pos hr0, mul_rpow hr0.le (abs_nonneg _)]
      gcongr
      exact abs_sin_rpow_le ha0 hθ.1 hθ.2 hsin
    have e1 : r ^ (-p) * r ≤ 1 := by
      rw [← rpow_add_one hr0.ne']; exact rpow_le_one hr0.le hr1 (by linarith)
    have e2 : r ^ (-p) * r ^ a * r = 1 := by
      rw [← rpow_add hr0, ← rpow_add_one hr0.ne', hap]; ring_nf; exact rpow_zero r
    calc ‖τ (point r θ)‖ * ‖c (point r θ)‖ * r
        ≤ (ε * r ^ (-p)) * (M + r ^ a * sineMajorant a θ) * r := by gcongr
      _ = ε * M * (r ^ (-p) * r) + ε * sineMajorant a θ * (r ^ (-p) * r ^ a * r) := by ring
      _ ≤ ε * M * 1 + ε * sineMajorant a θ * 1 := by
          rw [e2]; gcongr
      _ = _ := by ring

/-- The energy that flows through the circle, per unit angle, at the point `(r, θ)`. -/
noncomputable def fluxDensity (μ : ℝ) (τ c : ℂ → ℂ) (r θ : ℝ) : ℝ :=
  (‖τ (point r θ)‖ ^ 2 / (2 * μ) * cos θ
    - ((τ (point r θ)).re * cos θ + (τ (point r θ)).im * sin θ)
      * ((τ (point r θ)).re / μ + (c (point r θ)).re)) * r

/-- **Energy flux.** The energy per unit area of new crack that flows through the circle of radius `r`
towards the tip: `∫ (U·n_x - τ_n·∂w/∂x) ds`. `U = |τ|²/(2μ)` is the elastic energy that the material
carries through the circle, `τ_n = τ·n` the traction on it, and `∂w/∂x = τ_x/μ + c_x` the strain. The
rate of displacement is `-v·∂w/∂x`. -/
noncomputable def energyFlux (μ : ℝ) (τ c : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (-π)..π, fluxDensity μ τ c r θ

theorem abs_normal_le (w : ℂ) (θ : ℝ) : |w.re * cos θ + w.im * sin θ| ≤ ‖w‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg w)
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (w.re * sin θ - w.im * cos θ), sin_sq_add_cos_sq θ]

/-- For `n ≥ 3` the flux density near the tip has a majorant with an integral as small as one likes. -/
theorem fluxDensity_majorant (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c) (hμ : 0 < μ)
    (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, ∃ G : ℝ → ℝ, IntervalIntegrable G volume (-π) π ∧ ∫ θ in (-π)..π, G θ < η ∧
      ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ‖fluxDensity μ τ c r θ‖ ≤ G θ := by
  have hn1 : 0 < n + 1 := by linarith
  obtain ⟨δ₁, hδ₁, hcr⟩ := creep_part h hc hA hv (by linarith) hR (η := η / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hs⟩ := h.small (by linarith) hR (ε := √(η * μ / (4 * (2 * π)))) (by positivity)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁.1 hδ₂.1) one_pos, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hd := hr.2
  have hr1 : r ≤ δ₁ := (hd.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr2 : r ≤ δ₂ := (hd.le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr3 : r ≤ 1 := hd.le.trans (min_le_right _ _)
  have hrR : r ≤ R := hr1.trans hδ₁.2
  obtain ⟨g, hg, hgη, hgb⟩ := hcr r ⟨hr0, hr1⟩
  set E := η / (4 * (2 * π)) with hE
  have hT2 : T r ^ 2 * r ≤ E * μ := by
    have h0 := h.nonneg ⟨hr0, hrR⟩
    have h1 := pow_le_pow_left₀ h0 (hs r ⟨hr0, hr2⟩) 2
    have hpw : (r ^ (-(2 / (n + 1)))) ^ 2 = r ^ (-(2 / (n + 1)) * (2 : ℕ)) := by
      rw [rpow_mul hr0.le, rpow_natCast]
    rw [mul_pow, sq_sqrt (by positivity), hpw] at h1
    have h2 : r ^ (-(2 / (n + 1)) * (2 : ℕ)) * r ≤ 1 := by
      rw [← rpow_add_one hr0.ne']
      refine rpow_le_one hr0.le hr3 ?_
      have : 2 / (n + 1) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn1 two_pos]; linarith
      push_cast; linarith
    calc T r ^ 2 * r ≤ η * μ / (4 * (2 * π)) * r ^ (-(2 / (n + 1)) * (2 : ℕ)) * r := by gcongr
      _ = η * μ / (4 * (2 * π)) * (r ^ (-(2 / (n + 1)) * (2 : ℕ)) * r) := by ring
      _ ≤ η * μ / (4 * (2 * π)) * 1 := by gcongr
      _ = E * μ := by rw [hE]; ring
  refine ⟨fun θ => 3 / 2 * E + g θ, intervalIntegrable_const.add hg, ?_, ?_⟩
  · rw [intervalIntegral.integral_add intervalIntegrable_const hg, intervalIntegral.integral_const, smul_eq_mul]
    have : (π - -π) * (3 / 2 * E) = 3 / 8 * η := by rw [hE]; field_simp; ring
    linarith
  · filter_upwards [ae_sin_ne_zero] with θ hsin hθ
    have him : (point r θ).im ≠ 0 := mul_ne_zero hr0.ne' hsin
    have hnm : ‖point r θ‖ = r := norm_point hr0.le
    have hgθ := hgb θ ⟨hθ.1.le, hθ.2⟩ hsin
    have hτ := h.bound _ him (by rw [hnm]; exact hrR)
    rw [hnm] at hτ
    set w := τ (point r θ)
    set d := c (point r θ)
    have a1 := abs_normal_le w θ
    have a2 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have a3 : |d.re| ≤ ‖d‖ := Complex.abs_re_le_norm d
    have a4 := abs_cos_le_one θ
    have hw2 : ‖w‖ ^ 2 * r ≤ E * μ := le_trans (by gcongr) hT2
    rw [fluxDensity, norm_eq_abs, abs_mul, abs_of_pos hr0]
    have b1 : |‖w‖ ^ 2 / (2 * μ) * cos θ| ≤ ‖w‖ ^ 2 / (2 * μ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity) a4
    have b2 : |(w.re * cos θ + w.im * sin θ) * (w.re / μ + d.re)| ≤ ‖w‖ * (‖w‖ / μ + ‖d‖) := by
      rw [abs_mul]
      have : |w.re / μ + d.re| ≤ ‖w‖ / μ + ‖d‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hμ]; gcongr
      gcongr
    calc _ ≤ (‖w‖ ^ 2 / (2 * μ) + ‖w‖ * (‖w‖ / μ + ‖d‖)) * r := by
          gcongr; exact (abs_sub _ _).trans (add_le_add b1 b2)
      _ = 3 / 2 * (‖w‖ ^ 2 * r / μ) + ‖w‖ * ‖d‖ * r := by field_simp; ring
      _ ≤ 3 / 2 * E + g θ := by
          have : ‖w‖ ^ 2 * r / μ ≤ E := by rw [div_le_iff₀ hμ]; exact hw2
          linarith

/-- **T1 (no energy for the tip).** Steady growth with power-law creep of exponent `n ≥ 3`, in which the
stress has an envelope of finite dissipation (`IsEnvelope`): the energy that flows through a circle
around the tip tends to zero with its radius. -/
theorem energyFlux_tendsto_zero (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c) (hμ : 0 < μ)
    (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) :
    Tendsto (energyFlux μ τ c) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, H⟩ := fluxDensity_majorant h hc hμ hA hv hn hR hη
  refine ⟨δ, hδ, fun {r} hr hd => ?_⟩
  have hr0 : 0 < r := hr
  rw [dist_zero_right, norm_eq_abs, abs_of_pos hr0] at hd
  obtain ⟨G, hG, hGη, hb⟩ := H r ⟨hr0, hd⟩
  rw [dist_zero_right]
  exact (intervalIntegral.norm_integral_le_of_norm_le (by linarith [pi_pos]) hb hG).trans_lt hGη

theorem point_measurable (r : ℝ) : Measurable (point r) :=
  Complex.equivRealProdCLM.symm.continuous.measurable.comp
    (by fun_prop : Measurable fun θ : ℝ => (r * cos θ, r * sin θ))

/-- Lean gives the integral of a function that is not integrable the value zero. T1 does not rest on
that: for measurable fields the flux density is integrable on every circle close enough to the tip. -/
theorem fluxDensity_integrable (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c) (hμ : 0 < μ)
    (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) (hτm : Measurable τ) (hcm : Measurable c) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, IntervalIntegrable (fluxDensity μ τ c r) volume (-π) π := by
  obtain ⟨δ, hδ, H⟩ := fluxDensity_majorant h hc hμ hA hv hn hR one_pos
  refine ⟨δ, hδ, fun r hr => ?_⟩
  obtain ⟨G, hG, -, hb⟩ := H r hr
  have m1 : Measurable fun θ => τ (point r θ) := hτm.comp (point_measurable r)
  have m2 : Measurable fun θ => c (point r θ) := hcm.comp (point_measurable r)
  have m3 := Complex.measurable_re.comp m1
  have m4 := Complex.measurable_im.comp m1
  have m5 := Complex.measurable_re.comp m2
  have hm : Measurable (fluxDensity μ τ c r) :=
    ((((m1.norm.pow_const 2).div_const _).mul measurable_cos).sub
      (((m3.mul measurable_cos).add (m4.mul measurable_sin)).mul ((m3.div_const μ).add m5))).mul_const r
  refine hG.mono_fun' hm.aestronglyMeasurable ?_
  rw [uIoc_of_le (by linarith [pi_pos])]
  exact (ae_restrict_iff' measurableSet_Ioc).2 hb

/-! ### the condition `n ≥ 3` cannot be left out -/

/-- the creep strain that a stress field leaves behind, counted from the front of the disc -/
noncomputable def creepOf (A v n R : ℝ) (τ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (A / v : ℝ) • ∫ s in z.re..√(R ^ 2 - z.im ^ 2), (‖τ ⟨s, z.im⟩‖ ^ (n - 1) : ℝ) • τ ⟨s, z.im⟩

theorem creepOf_steady (hn : 1 ≤ n) (hτ : ∀ y : ℝ, y ≠ 0 → Continuous fun s : ℝ => τ ⟨s, y⟩) :
    IsSteadyCreep A v n R τ (creepOf A v n R τ) where
  flow x y hy _ := by
    have hq : Continuous fun s : ℝ => (‖τ ⟨s, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨s, y⟩ :=
      ((hτ y hy).norm.rpow_const fun _ => Or.inr (by linarith)).smul (hτ y hy)
    have := (intervalIntegral.integral_hasDerivAt_left (hq.intervalIntegrable x (√(R ^ 2 - y ^ 2)))
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).const_smul (A / v)
    rw [smul_neg, smul_smul] at this
    exact this
  entry := ⟨0, fun y _ _ => by simp [creepOf]⟩

theorem creepOf_measurable (hτ : Measurable τ) : Measurable (creepOf A v n R τ) := by
  have hq : Measurable fun w : ℂ × ℝ => (‖τ ⟨w.2, w.1.im⟩‖ ^ (n - 1) : ℝ) • τ ⟨w.2, w.1.im⟩ := by
    have : Measurable fun w : ℂ × ℝ => τ ⟨w.2, w.1.im⟩ :=
      hτ.comp (Complex.equivRealProdCLM.symm.continuous.measurable.comp
        (measurable_snd.prodMk (Complex.measurable_im.comp measurable_fst)))
    exact (this.norm.pow_const _).smul this
  have part : ∀ {f g : ℂ → ℝ}, Measurable f → Measurable g →
      Measurable fun z : ℂ => ∫ s in Ioc (f z) (g z), (‖τ ⟨s, z.im⟩‖ ^ (n - 1) : ℝ) • τ ⟨s, z.im⟩ := by
    intro f g hf hg
    have hS : MeasurableSet {w : ℂ × ℝ | f w.1 < w.2 ∧ w.2 ≤ g w.1} :=
      (measurableSet_lt (hf.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hg.comp measurable_fst))
    have := (hq.indicator hS).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    convert this.measurable using 1
    funext z
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  have hb : Measurable fun z : ℂ => √(R ^ 2 - z.im ^ 2) := by fun_prop
  exact ((part Complex.measurable_re hb).sub (part hb Complex.measurable_re)).const_smul (A / v)

/-- the elastic crack-tip field of mode III with the stress intensity factor `K` -/
noncomputable def fieldK (K : ℝ) (z : ℂ) : ℂ :=
  (K / √(2 * π * ‖z‖) : ℝ) • (⟨-sin (z.arg / 2), cos (z.arg / 2)⟩ : ℂ)

theorem norm_fieldK (K : ℝ) (z : ℂ) : ‖fieldK K z‖ = |K| / √(2 * π * ‖z‖) := by
  have : ‖(⟨-sin (z.arg / 2), cos (z.arg / 2)⟩ : ℂ)‖ = 1 := by
    have h : ‖(⟨-sin (z.arg / 2), cos (z.arg / 2)⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]; nlinarith [sin_sq_add_cos_sq (z.arg / 2)]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  rw [fieldK, norm_smul, this, mul_one, norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _)]

theorem fieldK_continuous (K : ℝ) {y : ℝ} (hy : y ≠ 0) : Continuous fun s : ℝ => fieldK K ⟨s, y⟩ := by
  have hm : Continuous fun s : ℝ => (⟨s, y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, y))
  have ha : Continuous fun s : ℝ => (⟨s, y⟩ : ℂ).arg := continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_arg (Or.inr hy)).comp hm.continuousAt
  have hv : Continuous fun s : ℝ => (⟨-sin ((⟨s, y⟩ : ℂ).arg / 2), cos ((⟨s, y⟩ : ℂ).arg / 2)⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun s : ℝ => (-sin ((⟨s, y⟩ : ℂ).arg / 2), cos ((⟨s, y⟩ : ℂ).arg / 2)))
  refine Continuous.smul (continuous_const.div (continuous_const.mul hm.norm).sqrt fun s => ?_) hv
  have : 0 < ‖(⟨s, y⟩ : ℂ)‖ := norm_pos_iff.2 fun h => hy (by simpa using congrArg Complex.im h)
  exact (sqrt_pos.2 (mul_pos (by positivity) this)).ne'

theorem fieldK_measurable (K : ℝ) : Measurable (fieldK K) := by
  have ha : Measurable fun z : ℂ => z.arg := Complex.measurable_arg
  refine Measurable.smul (f := fun z : ℂ => K / √(2 * π * ‖z‖)) (by fun_prop) ?_
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp
    (by fun_prop : Measurable fun z : ℂ => (-sin (z.arg / 2), cos (z.arg / 2)))

theorem fieldK_envelope (K : ℝ) (hR : 0 < R) (hn : n < 3) :
    IsEnvelope n R (fieldK K) (fun r => |K| / √(2 * π * r)) where
  anti x hx y hy hxy := by
    have := hx.1
    dsimp only
    gcongr
  bound z _ _ := (norm_fieldK K z).le
  finite := by
    have h0 : IntervalIntegrable (fun r : ℝ => (|K| / √(2 * π)) ^ (n + 1) * r ^ (-(n - 1) / 2)) volume 0 R :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    refine h0.congr fun r hr => ?_
    rw [uIoc_of_le hR.le] at hr
    have hr0 := hr.1
    have e : √(2 * π * r) = √(2 * π) * r ^ (1 / 2 : ℝ) := by
      rw [sqrt_mul (by positivity), sqrt_eq_rpow r]
    rw [e, ← div_div, div_rpow (x := |K| / √(2 * π)) (by positivity) (by positivity), ← rpow_mul hr0.le,
      div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    rw [eq_div_iff (by positivity), ← rpow_add hr0]
    rw [show -(n - 1) / 2 + 1 / 2 * (n + 1) = 1 by ring, rpow_one]

theorem fieldK_point (K : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    fieldK K (point r θ) = ⟨-(K / √(2 * π * r)) * sin (θ / 2), K / √(2 * π * r) * cos (θ / 2)⟩ := by
  have h1 : (point r θ).arg = θ := by
    have := Complex.arg_mul_cos_add_sin_mul_I hr hθ
    rwa [show (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) = point r θ by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      apply Complex.ext <;> simp [point, Complex.cos_ofReal_re, Complex.sin_ofReal_re]] at this
  rw [fieldK, h1, norm_point hr.le]
  apply Complex.ext <;> simp

/-- **T2.** For `1 < n < 3` the same conditions admit a tip that takes up the energy `K²/(2μ)`. -/
theorem energyFlux_tendsto_K (K : ℝ) (hμ : 0 < μ) (hA : 0 ≤ A) (hv : 0 < v) (hR : 0 < R)
    (hn1 : 1 < n) (hn : n < 3) :
    IsEnvelope n R (fieldK K) (fun r => |K| / √(2 * π * r)) ∧
    IsSteadyCreep A v n R (fieldK K) (creepOf A v n R (fieldK K)) ∧
    Tendsto (energyFlux μ (fieldK K) (creepOf A v n R (fieldK K))) (𝓝[>] 0) (𝓝 (K ^ 2 / (2 * μ))) := by
  have h := fieldK_envelope (R := R) K hR hn
  have hc : IsSteadyCreep A v n R (fieldK K) (creepOf A v n R (fieldK K)) :=
    creepOf_steady hn1.le fun y hy => fieldK_continuous K hy
  refine ⟨h, hc, ?_⟩
  set c := creepOf A v n R (fieldK K) with hcdef
  have hcm : Measurable c := creepOf_measurable (fieldK_measurable K)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, hcr⟩ := creep_part h hc hA hv hn1 hR (η := η / 2) (by positivity)
  refine ⟨δ, hδ.1, fun {r} hr hd => ?_⟩
  have hr0 : 0 < r := hr
  rw [dist_zero_right, norm_eq_abs, abs_of_pos hr0] at hd
  obtain ⟨g, hg, hgη, hgb⟩ := hcr r ⟨hr0, hd.le⟩
  set d : ℝ → ℝ := fun θ => ((fieldK K (point r θ)).re * cos θ + (fieldK K (point r θ)).im * sin θ)
    * (c (point r θ)).re * r with hdd
  have hpt := point_measurable r
  have hdm : Measurable d := by
    have m1 : Measurable fun θ => fieldK K (point r θ) := (fieldK_measurable K).comp hpt
    have m2 : Measurable fun θ => c (point r θ) := hcm.comp hpt
    fun_prop
  have hdg : ∀ᵐ θ : ℝ, θ ∈ Ioc (-π) π → ‖d θ‖ ≤ g θ := by
    filter_upwards [ae_sin_ne_zero] with θ hs hθ
    refine le_trans ?_ (hgb θ ⟨hθ.1.le, hθ.2⟩ hs)
    rw [hdd, norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, norm_eq_abs, abs_of_pos hr0]
    gcongr
    · exact abs_normal_le _ θ
    · exact Complex.abs_re_le_norm _
  have hπ : -π ≤ π := by linarith [pi_pos]
  have hdi : IntervalIntegrable d volume (-π) π := by
    refine hg.mono_fun' hdm.aestronglyMeasurable ?_
    rw [uIoc_of_le hπ]
    exact (ae_restrict_iff' measurableSet_Ioc).2 hdg
  have hflux : energyFlux μ (fieldK K) c r = K ^ 2 / (2 * μ) - ∫ θ in (-π)..π, d θ := by
    have : energyFlux μ (fieldK K) c r = ∫ θ in (-π)..π, (K ^ 2 / (4 * π * μ) - d θ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ => ?_)
      rw [uIoc_of_le hπ] at hθ
      have hsq : (K / √(2 * π * r)) ^ 2 = K ^ 2 / (2 * π * r) := by
        rw [div_pow, sq_sqrt (by positivity)]
      have h1 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
        have := cos_two_mul (θ / 2); rw [mul_div_cancel₀ θ two_ne_zero] at this
        nlinarith [sin_sq_add_cos_sq (θ / 2)]
      have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
        have := sin_two_mul (θ / 2); rwa [mul_div_cancel₀ θ two_ne_zero] at this
      have hnn : ‖fieldK K (point r θ)‖ ^ 2 = (K / √(2 * π * r)) ^ 2 := by
        rw [norm_fieldK, norm_point hr0.le, div_pow, div_pow, sq_abs]
      simp only [fluxDensity, hdd]
      rw [hnn, fieldK_point K hr0 hθ]
      dsimp only
      set k := K / √(2 * π * r)
      have hk : K ^ 2 / (4 * π * μ) = k ^ 2 * r / (2 * μ) := by rw [hsq]; field_simp; ring
      have h3 : -k * sin (θ / 2) * cos θ + k * cos (θ / 2) * sin θ = k * sin (θ / 2) := by
        rw [h1, h2]
        linear_combination (2 * k * sin (θ / 2)) * sin_sq_add_cos_sq (θ / 2)
      rw [hk, h3, h1]
      field_simp
      ring
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const hdi, intervalIntegral.integral_const, smul_eq_mul]
    congr 1; field_simp; ring
  rw [hflux, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact ((intervalIntegral.norm_integral_le_of_norm_le hπ hdg hg).trans hgη).trans_lt (by linarith)

/-- **T1 applied**: `n = 5`, all constants one, and a stress `r^(-1/4)` that is infinite at the tip. -/
example : ∃ (τ c : ℂ → ℂ) (T : ℝ → ℝ), IsEnvelope 5 1 τ T ∧ IsSteadyCreep 1 1 5 1 τ c ∧
    (∀ z, ‖τ z‖ = ‖z‖ ^ (-(1 / 4) : ℝ)) ∧ Tendsto (energyFlux 1 τ c) (𝓝[>] 0) (𝓝 0) := by
  have h : IsEnvelope 5 1 (fun z => ((‖z‖ ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * Complex.I) (fun r => r ^ (-(1 / 4) : ℝ)) :=
    { anti := fun x hx y _ hxy => rpow_le_rpow_of_nonpos hx.1 hxy (by norm_num)
      bound := fun z _ _ => by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, abs_of_nonneg (by positivity)]
      finite := by
        refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).congr fun r hr => ?_
        rw [uIoc_of_le zero_le_one] at hr
        rw [← rpow_mul hr.1.le, ← rpow_add_one hr.1.ne']; norm_num }
  have hc : IsSteadyCreep 1 1 5 1 _ (creepOf 1 1 5 1 fun z => ((‖z‖ ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * Complex.I) :=
    creepOf_steady (by norm_num) fun y hy => by
      have hm : Continuous fun s : ℝ => (⟨s, y⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, y))
      refine (Complex.continuous_ofReal.comp (hm.norm.rpow_const fun s => Or.inl ?_)).mul continuous_const
      exact norm_ne_zero_iff.2 fun h => hy (by simpa using congrArg Complex.im h)
  exact ⟨_, _, _, h, hc, fun z => by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, abs_of_nonneg (by positivity)],
    energyFlux_tendsto_zero h hc one_pos zero_le_one one_pos (by norm_num) one_pos⟩
end GrowingCrack
#print axioms GrowingCrack.energyFlux_tendsto_zero
#print axioms GrowingCrack.fluxDensity_integrable
#print axioms GrowingCrack.energyFlux_tendsto_K
