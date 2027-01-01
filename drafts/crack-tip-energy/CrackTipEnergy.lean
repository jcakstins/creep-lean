module

public import Mathlib

/-!
# Energy that reaches the tip of a crack growing in a creeping solid (DRAFT)

Steady growth at the speed `v`, no inertia. A point `(x, y)` is seen from the tip, the crack lies on
`y = 0, x < 0` and grows towards positive `x`. The solid is elastic and creeps by a power law with the
exponent `n`.

**Anti-plane shear.** The plane is `ℂ`. A stress `(τ_xz, τ_yz)` or a strain `(γ_xz, γ_yz)` is one complex
number, `τ_xz + i·τ_yz`. The strain is `τ/μ + c`, with the shear modulus `μ` and the creep strain `c`, and
creep follows `ċ = A·|τ|^(n-1)·τ`.

* `energyFlux_tendsto_zero` (T1): if `n ≥ 3` and the stress has an envelope of finite dissipation, no
  energy reaches the tip.
* `energyFlux_tendsto_K` (T2): for `1 < n < 3` the same conditions admit a tip that takes up `K²/(2μ)`,
  so `n ≥ 3` cannot be left out of T1.

Equilibrium and compatibility are not needed for T1 and are not assumed. T2 therefore does not say
that its field is the solution for a real crack.

**Loading in the plane**, the opening mode and any mixture with in-plane shear. The conditions are in
`IsPlaneCrack` and `IsPlaneEnvelope`.

* `meanFlux_tendsto_zero` (T3a): if `n ≥ 3`, the mean of the energy flux over the circles between `r/2` and
  `r` vanishes with `r`.
* `planeFlux_limit_eq_zero` (T3b): so if the flux has a limit at the tip, the limit is zero.
* `planeFlux_tendsto_zero` (T3c): if the flux does not increase towards the tip, it vanishes there.

The flux contains `∂u_y/∂x` and with it the rotation, which the strains do not bound. Vertical equilibrium and
faces without normal traction give a force function (`exists_force`). With it the rotation is part of a
divergence (`hasFDerivAt_jacobian`), whose integral is zero (`integral_rotPart`).
-/

@[expose] public section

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

/-- A strain whose derivative along the lines `y = const` is at most `B·T^n`, and which is bounded where
the lines enter the disc, is bounded near the tip but for a small multiple of `|y|^(-(n-1)/(n+1))`. -/
theorem line_bound (h : IsEnvelope n R τ T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c c' : ℝ → ℝ → E} {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 → HasDerivAt (fun s => c s y) (c' x y) x)
    (hle : ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 → ‖c' x y‖ ≤ B * T (√(x ^ 2 + y ^ 2)) ^ n)
    (hentry : ∃ c₀ : ℝ, ∀ y : ℝ, y ≠ 0 → |y| ≤ R → ‖c (√(R ^ 2 - y ^ 2)) y‖ ≤ c₀)
    (hn : 1 < n) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, 0 ≤ M ∧ ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 →
      ‖c x y‖ ≤ M + ε * |y| ^ (1 - 2 * n / (n + 1)) := by
  have hn1 : 0 < n + 1 := by linarith
  obtain ⟨c₀, hc₀⟩ := hentry
  set q := 2 * n / (n + 1) with hq
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ hn1]; linarith
  -- a small envelope constant
  set K : ℝ := B * 2 ^ q * (2 / (q - 1)) + 1 with hK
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
  refine ⟨|c₀| + B * T δ ^ n * (2 * R), by positivity, ?_⟩
  intro x y hz hsq
  set u := |y| with hu
  have hu0 : 0 < u := abs_pos.2 hz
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
  -- march from the front of the disc into the wake
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t : ℝ => c (X - t) y) (a := 0) (b := X - x)
    (f' := fun t => -c' (X - t) y)
    (B := fun t => |c₀| + B * (T δ ^ n * t + k * ∫ s in (X - t)..X, g s))
    (B' := fun t => B * (T δ ^ n + k * g (X - t)))
  have hin : ∀ t ∈ Icc 0 (X - x), (X - t) ^ 2 + y ^ 2 ≤ R ^ 2 := by
    intro t ht
    have : (X - t) ^ 2 ≤ X ^ 2 := sq_le_sq' (by linarith [ht.2]) (by linarith [ht.1])
    linarith
  have hder : ∀ t ∈ Icc 0 (X - x), HasDerivAt (fun t : ℝ => c (X - t) y) (-c' (X - t) y) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => c (X - t) y) ((-1 : ℝ) • c' (X - t) y) t :=
      (hd (X - t) y hz (hin t ht)).scomp t ((hasDerivAt_id t).const_sub X)
    rwa [neg_one_smul] at h1
  have key' := key (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (by simpa using (hc₀ y hz hyR).trans (le_abs_self c₀))
    (fun t => by
      have hI : HasDerivAt (fun t => ∫ s in (X - t)..X, g s) (g (X - t)) t := by
        have : HasDerivAt (fun t => ∫ s in (X - t)..X, g s) ((-1 : ℝ) • -g (X - t)) t :=
          (intervalIntegral.integral_hasDerivAt_left (hgc.intervalIntegrable (X - t) X)
          (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).scomp t ((hasDerivAt_id t).const_sub X)
        rwa [neg_one_smul, neg_neg] at this
      have := (((hasDerivAt_id t).const_mul (T δ ^ n)).add (hI.const_mul k)).const_mul B
      simpa using this.const_add |c₀|)
    (fun t ht => by
      have ht' : t ∈ Icc 0 (X - x) := ⟨ht.1, ht.2.le⟩
      set ρ := √((X - t) ^ 2 + y ^ 2) with hρ
      have hy2 : 0 < y ^ 2 := by positivity
      have hw0 : 0 < ρ := sqrt_pos.2 (by positivity)
      have hwR : ρ ≤ R := (sqrt_le_sqrt (hin t ht')).trans (sqrt_sq hR.le).le
      have hsum : |X - t| + u ≤ 2 * ρ := by
        have a1 : |X - t| ≤ ρ := abs_le_sqrt (by linarith)
        have a2 : u ≤ ρ := abs_le_sqrt (by nlinarith [sq_nonneg (X - t)])
        linarith
      have hpow : ρ ^ (-q) ≤ 2 ^ q * g (X - t) := by
        have b0 : 0 < |X - t| + u := by positivity
        have b1 : ρ ^ (-q) ≤ ((|X - t| + u) / 2) ^ (-q) :=
          rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        rw [div_rpow b0.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm] at b1
        exact b1
      rw [norm_neg]
      refine (hle (X - t) y hz (hin t ht')).trans (mul_le_mul_of_nonneg_left ?_ hB)
      calc T ρ ^ n
          ≤ T δ ^ n + ε / K * ρ ^ (-q) := hrate _ ⟨hw0, hwR⟩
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
  have f1 : B * (T δ ^ n * (X - x)) ≤ B * T δ ^ n * (2 * R) := by
    rw [mul_assoc]; gcongr; linarith
  have f2 : B * (k * ∫ s in x..X, g s) ≤ ε * u ^ (1 - q) := by
    calc _ ≤ B * (k * (2 / (q - 1) * u ^ (1 - q))) := by gcongr
      _ = ε * u ^ (1 - q) * ((K - 1) / K) := by rw [hk, hK]; field_simp; ring
      _ ≤ ε * u ^ (1 - q) * 1 := by
        gcongr; rw [div_le_one hK0]; linarith
      _ = _ := mul_one _
  linarith [mul_add B (T δ ^ n * (X - x)) (k * ∫ s in x..X, g s)]

/-- The creep strain near the tip is bounded but for a small multiple of `|y|^(-(n-1)/(n+1))`. -/
theorem creep_bound (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c) (hA : 0 ≤ A) (hv : 0 < v)
    (hn : 1 < n) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, 0 ≤ M ∧ ∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ R → ‖c z‖ ≤ M + ε * |z.im| ^ (1 - 2 * n / (n + 1)) := by
  have hnorm : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := fun x y => by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  obtain ⟨M, hM, H⟩ := line_bound h (c := fun x y => c ⟨x, y⟩) (div_nonneg hA hv.le) hc.flow
    (fun x y hy hxy => by
      have hw := h.bound ⟨x, y⟩ hy (by
        rw [hnorm]; exact (sqrt_le_sqrt hxy).trans (sqrt_sq hR.le).le)
      rw [← hnorm]
      set w := τ ⟨x, y⟩
      have e1 : ‖w‖ ^ (n - 1) * ‖w‖ = ‖w‖ ^ n := by
        rcases (norm_nonneg w).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, zero_rpow (by linarith)]
        · rw [← rpow_add_one h0.ne', sub_add_cancel]
      rw [norm_neg, norm_smul, norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, e1]
      gcongr) hc.entry hn hR hε
  refine ⟨M, hM, fun z hz hzR => H z.re z.im hz ?_⟩
  have := pow_le_pow_left₀ (norm_nonneg _) hzR 2
  rw [Complex.sq_norm, Complex.normSq_apply] at this; nlinarith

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
theorem Example.bound_applied : ∃ (τ c : ℂ → ℂ) (T : ℝ → ℝ), IsEnvelope 5 1 τ T ∧ IsSteadyCreep 1 1 5 1 τ c ∧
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

/-- A mode III field with the directions of the elastic field and a weaker rise of the stress at the tip, `r ^ (-1/4)`. The
faces of the crack are free. The field is not in equilibrium, which `fluxDensity_integrable` does not ask for. -/
noncomputable def Example.weaker (z : ℂ) : ℂ := (‖z‖ ^ (1 / 4 : ℝ)) • fieldK √(2 * π) z

/-- `fluxDensity_integrable` applied to this field and its creep strain, with all constants one. The exponent `n = 3` is the
smallest that the theorem allows. The elastic field itself does not meet the conditions there. -/
theorem Example.fluxDensity_integrable_applied : (∀ z, ‖Example.weaker z‖ = ‖z‖ ^ (-(1 / 4) : ℝ)) ∧ ∃ δ > 0, ∀ r ∈ Ioo 0 δ,
    IntervalIntegrable (fluxDensity 1 Example.weaker (creepOf 1 1 3 1 Example.weaker) r) volume (-π) π := by
  have nm : ∀ z, ‖Example.weaker z‖ = ‖z‖ ^ (-(1 / 4) : ℝ) := fun z => by
    rw [Example.weaker, norm_smul, norm_fieldK, abs_of_nonneg (sqrt_nonneg _), sqrt_mul (x := 2 * π) (by positivity), norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel_left₀ (by positivity)]
    rcases (norm_nonneg z).eq_or_lt with h | h
    · rw [← h, zero_rpow (by norm_num), zero_rpow (by norm_num), zero_mul]
    · rw [sqrt_eq_rpow, ← rpow_neg h.le, ← rpow_add h]; norm_num
  have ms : Measurable Example.weaker := (measurable_norm.pow_const _).smul (fieldK_measurable _)
  have env : IsEnvelope 3 1 Example.weaker (fun r => r ^ (-(1 / 4) : ℝ)) :=
    { anti := fun x hx y _ hxy => rpow_le_rpow_of_nonpos hx.1 hxy (by norm_num)
      bound := fun z _ _ => (nm z).le
      finite := by
        refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun r hr => ?_
        rw [uIoc_of_le zero_le_one] at hr
        rw [← rpow_mul hr.1.le, ← rpow_add_one hr.1.ne']; norm_num }
  have cr : IsSteadyCreep 1 1 3 1 Example.weaker (creepOf 1 1 3 1 Example.weaker) :=
    creepOf_steady (by norm_num) fun y hy => by
      have hm : Continuous fun s : ℝ => (⟨s, y⟩ : ℂ) :=
        Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, y))
      exact (hm.norm.rpow_const fun s => Or.inr (by norm_num)).smul (fieldK_continuous _ hy)
  exact ⟨nm, fluxDensity_integrable env cr one_pos zero_le_one one_pos le_rfl one_pos ms (creepOf_measurable ms)⟩

section

/-! ### a force function, and a divergence without net sum -/

theorem continuousAt_line {f : ℝ × ℝ → ℝ} {x y : ℝ} (h : ContinuousAt f (x, y)) :
    ContinuousAt (fun s => f (s, y)) x :=
  ContinuousAt.comp (f := fun s : ℝ => (s, y)) h (by fun_prop)

/-- No net divergence in the plane cut along `y = 0`, if nothing jumps over the cut. -/
theorem integral_div_eq_zero {K G D : ℝ × ℝ → ℝ} {K' G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {L C : ℝ} (hL : 0 < L)
    (hK : ∀ p : ℝ × ℝ, p.2 ≠ 0 → HasFDerivAt K (K' p) p)
    (hG : ∀ p : ℝ × ℝ, p.2 ≠ 0 → HasFDerivAt G (G' p) p)
    (hD : ∀ p : ℝ × ℝ, p.2 ≠ 0 → K' p (1, 0) + G' p (0, 1) = D p)
    (hK0 : ∀ y, K (L, y) = 0 ∧ K (-L, y) = 0) (hG0 : ∀ x, G (x, L) = 0 ∧ G (x, -L) = 0)
    (hi : IntegrableOn D (Icc (-L) L ×ˢ Icc (-L) L)) (hC : ∀ p : ℝ × ℝ, p.2 ≠ 0 → |G p| ≤ C)
    (hj : ∀ x, x ≠ 0 → Tendsto (fun y => G (x, y) - G (x, -y)) (𝓝[>] 0) (𝓝 0)) :
    ∫ p in Icc (-L) L ×ˢ Icc (-L) L, D p = 0 := by
  set S : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc (-L) L with hS
  have rect : ∀ c d : ℝ, c ≤ d → -L ≤ c → d ≤ L → (∀ y ∈ Icc c d, y ≠ 0) →
      ∫ p in Icc (-L) L ×ˢ Icc c d, D p = (∫ x in (-L)..L, G (x, d)) - ∫ x in (-L)..L, G (x, c) := by
    intro c d hcd hc hd h0
    have hsub : Icc (-L) L ×ˢ Icc c d ⊆ S := prod_mono le_rfl (Icc_subset_Icc hc hd)
    have hm : MeasurableSet (Icc (-L) L ×ˢ Icc c d) := measurableSet_Icc.prod measurableSet_Icc
    have hprod : Icc ((-L, c) : ℝ × ℝ) (L, d) = Icc (-L) L ×ˢ Icc c d := (Icc_prod_Icc _ _ _ _).symm
    have hcongr : EqOn (fun p => K' p (1, 0) + G' p (0, 1)) D (Icc (-L) L ×ˢ Icc c d) :=
      fun p hp => hD p (h0 p.2 hp.2)
    have := integral_divergence_prod_Icc_of_hasFDerivAt_of_le K G K' G' (-L, c) (L, d)
      ⟨by simp only; linarith, hcd⟩
      (fun p hp => ((hK p (h0 p.2 (hprod ▸ hp).2)).continuousAt).continuousWithinAt)
      (fun p hp => ((hG p (h0 p.2 (hprod ▸ hp).2)).continuousAt).continuousWithinAt)
      (fun p hp => hK p (h0 p.2 (Ioo_subset_Icc_self hp.2)))
      (fun p hp => hG p (h0 p.2 (Ioo_subset_Icc_self hp.2)))
      (by rw [hprod]; exact ((hi.mono_set hsub).congr_fun hcongr.symm hm))
    rw [hprod, setIntegral_congr_fun hm hcongr] at this
    simpa [hK0] using this
  -- the plane without a strip of the height `2δ`
  have hcut : ∀ δ ∈ Ioo 0 L, ∫ p in S, {p : ℝ × ℝ | δ ≤ |p.2|}.indicator D p
      = -∫ x in (-L)..L, (G (x, δ) - G (x, -δ)) := by
    intro δ hδ
    have hGc : ∀ y : ℝ, y ≠ 0 → IntervalIntegrable (fun x => G (x, y)) volume (-L) L := fun y hy =>
      (continuous_iff_continuousAt.2 fun x => continuousAt_line (hG (x, y) hy).continuousAt).intervalIntegrable _ _
    have hset : S ∩ {p : ℝ × ℝ | δ ≤ |p.2|} = Icc (-L) L ×ˢ Icc δ L ∪ Icc (-L) L ×ˢ Icc (-L) (-δ) := by
      ext ⟨x, y⟩
      simp only [hS, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq, mem_union, le_abs]
      have := hδ.1; have := hδ.2
      constructor
      · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
        · exact Or.inl ⟨h1, h3, h2.2⟩
        · exact Or.inr ⟨h1, h2.1, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith [h2.1], h2.2⟩, Or.inl h2.1⟩
        · exact ⟨⟨h1, h2.1, by linarith [h2.2]⟩, Or.inr (by linarith [h2.2])⟩
    have hm : MeasurableSet {p : ℝ × ℝ | δ ≤ |p.2|} := measurableSet_le measurable_const (by fun_prop)
    have hd : Disjoint (Icc (-L) L ×ˢ Icc δ L) (Icc (-L) L ×ˢ Icc (-L) (-δ)) := by
      rw [Set.disjoint_left]; rintro ⟨x, y⟩ h1 h2
      have := h1.2.1; have := h2.2.2; have := hδ.1; simp only at *; linarith
    rw [setIntegral_indicator hm, hset, setIntegral_union hd (measurableSet_Icc.prod measurableSet_Icc)
        (hi.mono_set (prod_mono le_rfl (Icc_subset_Icc (by linarith [hδ.1]) le_rfl)))
        (hi.mono_set (prod_mono le_rfl (Icc_subset_Icc le_rfl (by linarith [hδ.1])))),
      rect δ L hδ.2.le (by linarith [hδ.1]) le_rfl (fun y hy => by linarith [hδ.1, hy.1] |> ne_of_gt),
      rect (-L) (-δ) (by linarith [hδ.2]) le_rfl (by linarith [hδ.1])
        (fun y hy => ne_of_lt (by linarith [hδ.1, hy.2])),
      intervalIntegral.integral_sub (hGc δ hδ.1.ne') (hGc (-δ) (by linarith [hδ.1] |> ne_of_lt))]
    simp only [hG0, intervalIntegral.integral_zero]; ring
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 L := Ioo_mem_nhdsGT hL
  have l1 : Tendsto (fun δ => ∫ p in S, {p : ℝ × ℝ | δ ≤ |p.2|}.indicator D p) (𝓝[>] 0) (𝓝 (∫ p in S, D p)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖D p‖) ?_ ?_ hi.norm ?_
    · exact Eventually.of_forall fun δ => hi.aestronglyMeasurable.indicator
        (measurableSet_le measurable_const (by fun_prop))
    · exact Eventually.of_forall fun δ => ae_of_all _ fun p => norm_indicator_le_norm_self _ _
    · have h0 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
        have : (volume : Measure (ℝ × ℝ)) (univ ×ˢ {0}) = 0 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
        rw [ae_iff]; convert this using 2; ext p; simp
      filter_upwards [ae_restrict_of_ae h0] with p hp
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hp)] with δ hδ
      rw [indicator_of_mem]; exact hδ.2.le
  have l2 : Tendsto (fun δ => -∫ x in (-L)..L, (G (x, δ) - G (x, -δ))) (𝓝[>] 0) (𝓝 (-∫ _x in (-L)..L, (0:ℝ))) := by
    refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * C) ?_ ?_
      intervalIntegrable_const ?_).neg
    · filter_upwards [hev] with δ hδ
      have hc : ∀ y : ℝ, y ≠ 0 → Continuous fun x => G (x, y) := fun y hy =>
        continuous_iff_continuousAt.2 fun x => continuousAt_line (hG (x, y) hy).continuousAt
      exact ((hc δ hδ.1.ne').sub (hc (-δ) (by linarith [hδ.1] |> ne_of_lt))).aestronglyMeasurable
    · filter_upwards [hev] with δ hδ
      refine ae_of_all _ fun x _ => ?_
      have a1 := hC (x, δ) hδ.1.ne'
      have a2 := hC (x, -δ) (by simpa using hδ.1.ne')
      exact (abs_sub _ _).trans (by linarith)
    · have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with x hx _ using hj x hx
  have := tendsto_nhds_unique (l1.congr' (hev.mono hcut)) l2
  simpa using this

end

section

variable {R : ℝ} {T : ℝ → ℝ}

/-- the upper half of the disc -/
def upper (R : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2}

theorem upper_convex (R : ℝ) : Convex ℝ (upper R) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hq
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · rw [← h]; simpa using h3
    · nlinarith [mul_pos h h1, mul_nonneg hb h3.le]
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have e : (a * p.1 + (1 - a) * q.1) ^ 2 + (a * p.2 + (1 - a) * q.2) ^ 2
        = a * (p.1 ^ 2 + p.2 ^ 2) + (1 - a) * (q.1 ^ 2 + q.2 ^ 2)
          - a * (1 - a) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by ring
    have e1 : 0 ≤ a * (1 - a) * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
    rcases ha.eq_or_lt with h | h
    · rw [e, ← h]; nlinarith
    · nlinarith [mul_lt_mul_of_pos_left h2 h, mul_le_mul_of_nonneg_left h4.le hb]

theorem upper_open (R : ℝ) : IsOpen (upper R) := by
  have : upper R = {p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} := by
    ext p; simp [upper]
  rw [this]
  exact (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (by fun_prop) continuous_const)

/-- A linear function of the plane is fixed by its two values on the axes. -/
theorem linear_eq (L : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) : L w = w.1 * L (1, 0) + w.2 * L (0, 1) := by
  have : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul]

/-- **Force function in the upper half of the disc.** `S` is the stress `σ_yy`, `Q` the stress `σ_xy`. If they
are in equilibrium and the face carries no normal traction, the vertical force that is transmitted between
the face and a point is a function `ψ` of the point, and it is at most of the order of stress times distance. -/
theorem exists_force_upper {S Q : ℝ × ℝ → ℝ} (hR : 0 < R) (hT : AntitoneOn T (Ioc 0 R))
    (hS : ∀ p ∈ upper R, DifferentiableAt ℝ S p) (hQ : ∀ p ∈ upper R, DifferentiableAt ℝ Q p)
    (heq : ∀ p ∈ upper R, fderiv ℝ Q p (1, 0) + fderiv ℝ S p (0, 1) = 0)
    (bS : ∀ p ∈ upper R, |S p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)))
    (bQ : ∀ p ∈ upper R, |Q p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)))
    (face : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => S (x, y)) (𝓝[>] 0) (𝓝 0)) :
    ∃ ψ : ℝ × ℝ → ℝ,
      (∀ p ∈ upper R, HasFDerivAt ψ (S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) ∧
      (∀ a x y, 0 < a → 2 * a ^ 2 < R ^ 2 → 0 < y → max |x| y = a → |ψ (x, y)| ≤ 4 * (a * T a)) ∧
      ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => ψ (x, y)) (𝓝[>] 0) (𝓝 0) := by
  -- the closed form `σ_yy dx - σ_xy dy` has a primitive
  have hω : ∀ p ∈ upper R, DifferentiableAt ℝ
      (fun p => S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := fun p hp =>
    ((hS p hp).smul_const _).sub ((hQ p hp).smul_const _)
  obtain ⟨ψ₀, hψ₀⟩ := (upper_convex R).exists_forall_hasFDerivAt_of_fderiv_symmetric (upper_open R)
    (ω := fun p => S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (fun p hp => (hω p hp).differentiableWithinAt) (by
      intro p hp a b
      have hd : HasFDerivAt (fun p => S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((fderiv ℝ S p).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
            - (fderiv ℝ Q p).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
        ((hS p hp).hasFDerivAt.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).sub
          ((hQ p hp).hasFDerivAt.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
      rw [hd.fderiv]
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
      rw [linear_eq (fderiv ℝ S p) a, linear_eq (fderiv ℝ S p) b, linear_eq (fderiv ℝ Q p) a, linear_eq (fderiv ℝ Q p) b]
      linear_combination (a.2 * b.1 - a.1 * b.2) * heq p hp)
  have hx : ∀ p ∈ upper R, HasDerivAt (fun s => ψ₀ (s, p.2)) (S p) p.1 := by
    intro p hp
    have := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1 (hψ₀ p hp)
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    simpa [Function.comp_def] using this
  have hy : ∀ p ∈ upper R, HasDerivAt (fun s => ψ₀ (p.1, s)) (-Q p) p.2 := by
    intro p hp
    have := HasFDerivAt.comp_hasDerivAt (f := fun s => (p.1, s)) p.2 (hψ₀ p hp)
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    simpa [Function.comp_def] using this
  have rad : ∀ p ∈ upper R, ∀ d, 0 < d → d ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → T (√(p.1 ^ 2 + p.2 ^ 2)) ≤ T d := by
    intro p hp d hd hdp
    have h1 : d ≤ √(p.1 ^ 2 + p.2 ^ 2) := le_sqrt_of_sq_le hdp
    have h2 : √(p.1 ^ 2 + p.2 ^ 2) ≤ R := (sqrt_le_sqrt hp.2.le).trans (sqrt_sq hR.le).le
    exact hT ⟨hd, h1.trans h2⟩ ⟨hd.trans_le h1, h2⟩ h1
  have vert : ∀ x y₁ y₂, x ≠ 0 → (x, y₁) ∈ upper R → (x, y₂) ∈ upper R →
      |ψ₀ (x, y₂) - ψ₀ (x, y₁)| ≤ T |x| * |y₂ - y₁| := by
    intro x y₁ y₂ hx0 h1 h2
    have hs : ∀ y ∈ uIcc y₁ y₂, (x, y) ∈ upper R := by
      intro y hy
      have hp : 0 < y := (lt_min h1.1 h2.1).trans_le hy.1
      refine ⟨hp, ?_⟩
      have e1 := h1.2; have e2 := h2.2; have e3 := h1.1; have e4 := h2.1
      simp only at e1 e2 e3 e4 ⊢
      rcases le_max_iff.1 hy.2 with h | h <;> nlinarith
    refine (convex_uIcc y₁ y₂).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => ψ₀ (x, s))
      (f' := fun s => -Q (x, s)) (fun y hy' => (hy (x, y) (hs y hy')).hasDerivWithinAt) (fun y hy' => ?_)
      left_mem_uIcc right_mem_uIcc
    rw [norm_neg]
    exact (bQ _ (hs y hy')).trans (rad _ (hs y hy') _ (abs_pos.2 hx0) (by rw [sq_abs]; nlinarith [sq_nonneg y]))
  have hori : ∀ x₁ x₂ y, (x₁, y) ∈ upper R → (x₂, y) ∈ upper R →
      |ψ₀ (x₂, y) - ψ₀ (x₁, y)| ≤ T y * |x₂ - x₁| := by
    intro x₁ x₂ y h1 h2
    have hs : ∀ x ∈ uIcc x₁ x₂, (x, y) ∈ upper R := by
      intro x hx'
      refine ⟨h1.1, ?_⟩
      have e1 := h1.2; have e2 := h2.2
      simp only at e1 e2 ⊢
      rcases le_total 0 x with h | h
      · rcases le_max_iff.1 hx'.2 with h' | h' <;> nlinarith
      · rcases min_le_iff.1 hx'.1 with h' | h' <;> nlinarith
    refine (convex_uIcc x₁ x₂).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => ψ₀ (s, y))
      (f' := fun s => S (s, y)) (fun x hx' => (hx (x, y) (hs x hx')).hasDerivWithinAt) (fun x hx' => ?_)
      left_mem_uIcc right_mem_uIcc
    exact (bS _ (hs x hx')).trans (rad _ (hs x hx') _ h1.1 (by nlinarith [sq_nonneg x]))
  -- the value on the face
  have hm : -(R / 2) ≠ 0 := by linarith |> ne_of_lt
  have hmem : ∀ x ∈ Ioo (-R) R, ∀ᶠ y in 𝓝[>] (0 : ℝ), (x, y) ∈ upper R := by
    intro x hx'
    have h0 : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
    filter_upwards [Ioo_mem_nhdsGT (sqrt_pos.2 h0)] with y hy'
    refine ⟨hy'.1, ?_⟩
    have := (lt_sqrt hy'.1.le).1 hy'.2
    simp only; linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, Tendsto (fun y => ψ₀ (-(R / 2), y)) (𝓝[>] 0) (𝓝 ℓ) := by
    have hlip : LipschitzOnWith (T |(-(R / 2))|).toNNReal (fun y => ψ₀ (-(R / 2), y)) (Ioo 0 (R / 2)) := by
      refine LipschitzOnWith.of_dist_le_mul fun y₂ h2 y₁ h1 => ?_
      have hu : ∀ y ∈ Ioo 0 (R / 2), (-(R / 2), y) ∈ upper R := fun y hy' =>
        ⟨hy'.1, by simp only; nlinarith [hy'.1, hy'.2]⟩
      have := vert _ y₁ y₂ hm (hu _ h1) (hu _ h2)
      rw [dist_eq, dist_eq]
      exact this.trans (mul_le_mul_of_nonneg_right (le_coe_toNNReal _) (abs_nonneg _))
    obtain ⟨g, hg, hgeq⟩ := hlip.extend_real
    refine ⟨g 0, ((hg.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with y hy' using (hgeq hy').symm
  have hface : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => ψ₀ (x, y) - ℓ) (𝓝[>] 0) (𝓝 0) := by
    intro x hx'
    set b := min |x| (R / 2) with hb
    have hb0 : 0 < b := lt_min (abs_pos.2 hx'.2.ne) (half_pos hR)
    have hseg : ∀ s ∈ uIcc (-(R / 2)) x, s ≤ -b ∧ -(max |x| (R / 2)) ≤ s := by
      intro s hs
      rw [abs_of_neg hx'.2] at *
      constructor
      · rcases le_max_iff.1 hs.2 with h | h
        · linarith [min_le_right (-x) (R / 2)]
        · linarith [min_le_left (-x) (R / 2)]
      · rcases min_le_iff.1 hs.1 with h | h
        · linarith [le_max_right (-x) (R / 2)]
        · linarith [le_max_left (-x) (R / 2)]
    have hup : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ s ∈ uIcc (-(R / 2)) x, (s, y) ∈ upper R := by
      have hM : -(max |x| (R / 2)) ∈ Ioo (-R) R := by
        rw [abs_of_neg hx'.2]
        have h1 : max (-x) (R / 2) < R := max_lt (by linarith [hx'.1]) (by linarith)
        have h2 : 0 < max (-x) (R / 2) := lt_max_of_lt_right (half_pos hR)
        exact ⟨by linarith, by linarith⟩
      filter_upwards [hmem _ hM] with y hy' s hs
      refine ⟨hy'.1, ?_⟩
      have := hseg s hs
      have h2 := hy'.2
      simp only at h2 ⊢
      nlinarith
    have key : Tendsto (fun y => ∫ s in (-(R / 2))..x, S (s, y)) (𝓝[>] 0) (𝓝 (∫ _s in (-(R / 2))..x, (0:ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => T b) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [hup] with y hy'
        have : ContinuousOn (fun s => S (s, y)) (uIcc (-(R / 2)) x) := fun s hs =>
          (continuousAt_line (hS _ (hy' s hs)).continuousAt).continuousWithinAt
        exact (this.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [hup] with y hy'
        refine ae_of_all _ fun s hs => ?_
        have hs' := uIoc_subset_uIcc hs
        refine (bS _ (hy' s hs')).trans (rad _ (hy' s hs') b hb0 ?_)
        have := (hseg s hs').1
        simp only; nlinarith [sq_nonneg y]
      · refine ae_of_all _ fun s hs => face s ?_
        have hs' := hseg s (uIoc_subset_uIcc hs)
        rw [abs_of_neg hx'.2] at hs'
        have h1 : max (-x) (R / 2) < R := max_lt (by linarith [hx'.1]) (by linarith)
        exact ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    rw [intervalIntegral.integral_zero] at key
    have hsum := key.add (hℓ.sub_const ℓ)
    rw [sub_self, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hup] with y hy'
    have hint : IntervalIntegrable (fun s => S (s, y)) volume (-(R / 2)) x := by
      refine ContinuousOn.intervalIntegrable fun s hs => ?_
      exact (continuousAt_line (hS _ (hy' s hs)).continuousAt).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => ψ₀ (s, y))
      (fun s hs => hx (s, y) (hy' s hs)) hint]
    ring
  refine ⟨fun p => ψ₀ p - ℓ, fun p hp => (hψ₀ p hp).sub_const ℓ, ?_, hface⟩
  intro a x y ha haR hy0 hmax
  have hxa : |x| ≤ a := hmax ▸ le_max_left _ _
  have hya : y ≤ a := hmax ▸ le_max_right _ _
  have hin : ∀ s t, |s| ≤ a → 0 < t → t ≤ a → (s, t) ∈ upper R := fun s t hs ht hta => by
    refine ⟨ht, ?_⟩
    have h1 : s ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
    simp only; nlinarith
  have haa : |(-a)| = a := by rw [abs_neg, abs_of_pos ha]
  have haR' : a < R := by nlinarith
  have hTa : 0 ≤ T a := by
    have h1 := (abs_nonneg _).trans (bS _ (hin 0 a (by simpa using ha.le) ha le_rfl))
    simpa [sqrt_sq ha.le] using h1
  -- up along the line x = -a
  have v1 : ∀ t, 0 < t → t ≤ a → |ψ₀ (-a, t) - ℓ| ≤ T a * a := by
    intro t ht hta
    have hl : Tendsto (fun s => |ψ₀ (-a, t) - ψ₀ (-a, s)|) (𝓝[>] 0) (𝓝 |ψ₀ (-a, t) - ℓ|) := by
      have h1 := hface (-a) ⟨by linarith, by linarith⟩
      have h2 := (h1.const_sub (ψ₀ (-a, t) - ℓ)).abs
      simpa using h2
    refine le_of_tendsto hl ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    refine (vert (-a) s t (by linarith |> ne_of_lt) (hin _ _ haa.le hs.1 (hs.2.le.trans hta))
      (hin _ _ haa.le ht hta)).trans ?_
    rw [haa, abs_of_pos (by linarith [hs.2])]
    exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) hTa
  have v2 : ∀ s, |s| ≤ a → |ψ₀ (s, a) - ℓ| ≤ T a * (3 * a) := by
    intro s hs
    have h1 := hori (-a) s a (hin _ _ haa.le ha le_rfl) (hin _ _ hs ha le_rfl)
    have h2 := v1 a ha le_rfl
    have h3 : |s - -a| ≤ 2 * a := by rw [abs_le] at hs ⊢; constructor <;> linarith [hs.1, hs.2]
    have h4 := mul_le_mul_of_nonneg_left h3 hTa
    have h5 := abs_add_le (ψ₀ (s, a) - ψ₀ (-a, a)) (ψ₀ (-a, a) - ℓ)
    rw [sub_add_sub_cancel] at h5
    linarith
  have hTaa : 0 ≤ T a * a := mul_nonneg hTa ha.le
  simp only
  rcases max_choice |x| y with h | h
  · rw [h] at hmax
    rcases abs_choice x with h' | h'
    · have hxa' : x = a := by rw [← h', hmax]
      have hmax' : |a| = a := abs_of_pos ha
      rw [hxa'] at hxa ⊢
      have h1 := vert a a y ha.ne' (hin _ _ hxa ha le_rfl) (hin _ _ hxa hy0 hya)
      have h2 := v2 a hxa
      have h3 : |y - a| ≤ a := by rw [abs_le]; constructor <;> linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hTa
      rw [hmax'] at h1
      have h5 := abs_add_le (ψ₀ (a, y) - ψ₀ (a, a)) (ψ₀ (a, a) - ℓ)
      rw [sub_add_sub_cancel] at h5
      linarith
    · have hxa' : x = -a := by linarith
      rw [hxa']; linarith [v1 y hy0 hya]
  · rw [h] at hmax
    rw [hmax]; linarith [v2 x hxa]

/-- **Force function around the tip.** The same on both sides of the crack. It vanishes on both faces and does
not jump ahead of the tip, because the stress there does not jump and no force acts on the tip itself. -/
theorem exists_force {n : ℝ} {S Q : ℝ × ℝ → ℝ} (hR : 0 < R) (hn : 1 < n) (hT : AntitoneOn T (Ioc 0 R))
    (hT0 : ∀ r ∈ Ioc 0 R, 0 ≤ T r) (hfin : IntervalIntegrable (fun r => T r ^ (n + 1) * r) volume 0 R)
    (hS : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → DifferentiableAt ℝ S p)
    (hQ : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → DifferentiableAt ℝ Q p)
    (heq : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → fderiv ℝ Q p (1, 0) + fderiv ℝ S p (0, 1) = 0)
    (bS : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → |S p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)))
    (bQ : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → |Q p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)))
    (face : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => S (x, y)) (𝓝[≠] 0) (𝓝 0))
    (ahead : ∀ x ∈ Ioo 0 R, Tendsto (fun y => S (x, y) - S (x, -y)) (𝓝[>] 0) (𝓝 0)) :
    ∃ ψ : ℝ × ℝ → ℝ,
      (∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
        HasFDerivAt ψ (S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p) ∧
      (∀ a x y, 0 < a → 2 * a ^ 2 < R ^ 2 → y ≠ 0 → max |x| |y| = a → |ψ (x, y)| ≤ 4 * (a * T a)) ∧
      (∀ x ∈ Ioo (-R) 0, Tendsto (fun y => ψ (x, y)) (𝓝[≠] 0) (𝓝 0)) ∧
      ∀ x ∈ Ioo 0 R, Tendsto (fun y => ψ (x, y) - ψ (x, -y)) (𝓝[>] 0) (𝓝 0) := by
  have hflip : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => (q.1, -q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p =>
    (hasFDerivAt_fst).prodMk (hasFDerivAt_snd.neg)
  have hneg : Tendsto (fun y : ℝ => -y) (𝓝[>] 0) (𝓝[<] 0) := by
    simpa using tendsto_neg_nhdsGT (a := (0:ℝ))
  have hgt : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun y hy => ne_of_gt hy
  have hlt : 𝓝[<] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun y hy => ne_of_lt hy
  obtain ⟨ψ₁, d₁, b₁, f₁⟩ := exists_force_upper (S := S) (Q := Q) hR hT (fun p hp => hS p hp.1.ne' hp.2)
    (fun p hp => hQ p hp.1.ne' hp.2) (fun p hp => heq p hp.1.ne' hp.2) (fun p hp => bS p hp.1.ne' hp.2)
    (fun p hp => bQ p hp.1.ne' hp.2) (fun x hx => (face x hx).mono_left hgt)
  have low : ∀ p ∈ upper R, (p.1, -p.2).2 ≠ 0 ∧ (p.1, -p.2).1 ^ 2 + (p.1, -p.2).2 ^ 2 < R ^ 2 := fun p hp =>
    ⟨by simpa using hp.1.ne', by simpa using hp.2⟩
  have cS : ∀ p ∈ upper R, HasFDerivAt (fun q : ℝ × ℝ => S (q.1, -q.2)) ((fderiv ℝ S (p.1, -p.2)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))) p := fun p hp =>
    HasFDerivAt.comp (f := fun q : ℝ × ℝ => (q.1, -q.2)) p (hS _ (low p hp).1 (low p hp).2).hasFDerivAt (hflip p)
  have cQ : ∀ p ∈ upper R, HasFDerivAt (fun q : ℝ × ℝ => -Q (q.1, -q.2)) (-(fderiv ℝ Q (p.1, -p.2)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))) p := fun p hp =>
    (HasFDerivAt.comp (f := fun q : ℝ × ℝ => (q.1, -q.2)) p
      (hQ _ (low p hp).1 (low p hp).2).hasFDerivAt (hflip p)).neg
  obtain ⟨ψ₂, d₂, b₂, f₂⟩ := exists_force_upper (S := fun q => S (q.1, -q.2)) (Q := fun q => -Q (q.1, -q.2)) hR hT
    (fun p hp => (cS p hp).differentiableAt) (fun p hp => (cQ p hp).differentiableAt)
    (fun p hp => by
      rw [(cS p hp).fderiv, (cQ p hp).fderiv]
      have h1 := heq _ (low p hp).1 (low p hp).2
      have h2 : fderiv ℝ S (p.1, -p.2) (0, -1) = -fderiv ℝ S (p.1, -p.2) (0, 1) := by
        rw [← map_neg]; simp
      simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_zero]
      rw [h2]; linarith)
    (fun p hp => by simpa using bS _ (low p hp).1 (low p hp).2)
    (fun p hp => by simpa using bQ _ (low p hp).1 (low p hp).2)
    (fun x hx => ((face x hx).mono_left hlt).comp hneg)
  refine ⟨fun p => if 0 < p.2 then ψ₁ p else ψ₂ (p.1, -p.2), ?_, ?_, ?_, ?_⟩
  · intro p hp hpR
    rcases lt_or_gt_of_ne hp with h | h
    · have hu : (p.1, -p.2) ∈ upper R := ⟨by simpa using h, by simpa using hpR⟩
      have h1 := HasFDerivAt.comp (f := fun q : ℝ × ℝ => (q.1, -q.2)) p (d₂ _ hu) (hflip p)
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => ψ₂ (q.1, -q.2))
          (S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have e : ((S ((p.1, -p.2).1, -(p.1, -p.2).2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            -Q ((p.1, -p.2).1, -(p.1, -p.2).2) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)))
            = S p • ContinuousLinearMap.fst ℝ ℝ ℝ - Q p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          apply ContinuousLinearMap.ext
          intro q
          simp [sub_eq_add_neg]
        rw [e] at h1
        exact h1
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds (by simpa using h)] with q hq
      exact ite_eq_right (not_lt.2 (le_of_lt hq))
    · refine (d₁ p ⟨h, hpR⟩).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds (by simpa using h)] with q hq
      exact ite_eq_left hq
  · intro a x y ha haR hy hmax
    rcases lt_or_gt_of_ne hy with h | h
    · simp only [ite_eq_right (not_lt.2 h.le)]
      exact b₂ a x (-y) ha haR (by linarith) (by rwa [abs_of_neg h] at hmax)
    · simp only [ite_eq_left h]
      exact b₁ a x y ha haR h (by rwa [abs_of_pos h] at hmax)
  · intro x hx
    have hne : 𝓝[≠] (0:ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by rw [← nhdsWithin_union, Iio_union_Ioi]
    rw [hne, tendsto_sup]
    constructor
    · have hneg' : Tendsto (fun y : ℝ => -y) (𝓝[<] 0) (𝓝[>] 0) := by
        simpa using tendsto_neg_nhdsLT (a := (0:ℝ))
      refine ((f₂ x hx).comp hneg').congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y < 0 := hy
      simp [not_lt.2 hy'.le]
    · refine (f₁ x hx).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [ite_eq_left (show 0 < y from hy)]
  · intro x hx
    have e : (fun y => ψ₁ (x, y) - ψ₂ (x, y)) =ᶠ[𝓝[>] 0] fun y : ℝ => (if 0 < (x, y).2 then ψ₁ (x, y) else
        ψ₂ ((x, y).1, -(x, y).2)) - (if 0 < (x, -y).2 then ψ₁ (x, -y) else ψ₂ ((x, -y).1, -(x, -y).2)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : 0 < y := hy
      simp [hy', hy'.le]
    refine Tendsto.congr' e ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- a point `t` close to the tip, where the force is small
    have henv : IsEnvelope n R (fun z => if z.im = 0 then 0 else ((T ‖z‖ : ℝ) : ℂ)) T := ⟨hT, fun z hz hzR => by
      have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hz (by simp [h])
      rw [ite_eq_right hz, Complex.norm_real, norm_eq_abs, abs_of_nonneg (hT0 _ ⟨hz0, hzR⟩)], hfin⟩
    obtain ⟨δ, hδ, hs⟩ := henv.small hn hR (ε := ε / 32) (by positivity)
    set t := min (min δ 1) (min x (R / 2)) with ht
    have ht0 : 0 < t := lt_min (lt_min hδ.1 one_pos) (lt_min hx.1 (half_pos hR))
    have htδ : t ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have htx : t ≤ x := (min_le_right _ _).trans (min_le_left _ _)
    have htR : t ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have htT : t * T t ≤ ε / 32 := by
      have h1 := hs t ⟨ht0, htδ⟩
      have h2 : t * t ^ (-(2 / (n + 1))) ≤ 1 := by
        rw [mul_comm, ← rpow_add_one ht0.ne']
        refine rpow_le_one ht0.le ht1 ?_
        have : 2 / (n + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      calc t * T t ≤ t * (ε / 32 * t ^ (-(2 / (n + 1)))) := by gcongr
        _ = ε / 32 * (t * t ^ (-(2 / (n + 1)))) := by ring
        _ ≤ ε / 32 * 1 := by gcongr
        _ = ε / 32 := mul_one _
    have hup : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ s ∈ uIcc t x, (s, y) ∈ upper R := by
      have h0 : 0 < R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      filter_upwards [Ioo_mem_nhdsGT (sqrt_pos.2 h0)] with y hy s hs
      rw [uIcc_of_le htx] at hs
      refine ⟨hy.1, ?_⟩
      have := (lt_sqrt hy.1.le).1 hy.2
      simp only; nlinarith [hs.1, hs.2]
    have hdx : ∀ p ∈ upper R, HasDerivAt (fun s => ψ₁ (s, p.2) - ψ₂ (s, p.2)) (S p - S (p.1, -p.2)) p.1 := by
      intro p hp
      have g1 := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1 (d₁ p hp)
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      have g2 := HasFDerivAt.comp_hasDerivAt (f := fun s => (s, p.2)) p.1 (d₂ p hp)
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      have g3 := g1.sub g2
      simpa [Function.comp_def, Pi.sub_def] using g3
    have hcont : ∀ y, (∀ s ∈ uIcc t x, (s, y) ∈ upper R) →
        ContinuousOn (fun s => S (s, y) - S (s, -y)) (uIcc t x) := fun y hy s hs' => by
      have h1 := hy s hs'
      exact ((continuousAt_line (hS _ h1.1.ne' h1.2).continuousAt).sub
        (continuousAt_line (hS _ (low _ h1).1 (low _ h1).2).continuousAt)).continuousWithinAt
    have key : Tendsto (fun y => ∫ s in t..x, (S (s, y) - S (s, -y))) (𝓝[>] 0) (𝓝 (∫ _s in t..x, (0:ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * T t) ?_ ?_
        intervalIntegrable_const ?_
      · filter_upwards [hup] with y hy
        exact ((hcont y hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [hup] with y hy
        refine ae_of_all _ fun s hs' => ?_
        have hs'' := uIoc_subset_uIcc hs'
        have h1 := hy s hs''
        rw [uIcc_of_le htx] at hs''
        have h3 : t ≤ √(s ^ 2 + y ^ 2) := le_sqrt_of_sq_le (by nlinarith [hs''.1, sq_nonneg y])
        have h4 : √(s ^ 2 + y ^ 2) ≤ R := (sqrt_le_sqrt h1.2.le).trans (sqrt_sq hR.le).le
        have h5 := hT ⟨ht0, h3.trans h4⟩ ⟨ht0.trans_le h3, h4⟩ h3
        have a1 := bS _ h1.1.ne' h1.2
        have a2 := bS _ (low _ h1).1 (low _ h1).2
        simp only [neg_sq] at a1 a2
        exact (abs_sub _ _).trans (by linarith)
      · refine ae_of_all _ fun s hs' => ahead s ?_
        have hs'' := uIoc_subset_uIcc hs'
        rw [uIcc_of_le htx] at hs''
        exact ⟨ht0.trans_le hs''.1, hs''.2.trans_lt hx.2⟩
    rw [intervalIntegral.integral_zero, Metric.tendsto_nhds] at key
    filter_upwards [key (ε / 2) (half_pos hε), hup, Ioo_mem_nhdsGT ht0] with y h1 h2 h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => ψ₁ (s, y) - ψ₂ (s, y))
      (fun s hs' => hdx (s, y) (h2 s hs')) (hcont y h2).intervalIntegrable] at h1
    rw [dist_zero_right, norm_eq_abs] at h1 ⊢
    have hmax : max |t| y = t := by rw [abs_of_pos ht0]; exact max_eq_left h3.2.le
    have c1 := b₁ t t y ht0 (by nlinarith) h3.1 hmax
    have c2 := b₂ t t y ht0 (by nlinarith) h3.1 hmax
    rw [abs_lt] at h1 ⊢
    rw [abs_le] at c1 c2
    constructor <;> linarith [h1.1, h1.2, c1.1, c1.2, c2.1, c2.2]

end

section

/-! ### the plane problem -/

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

/-- **Envelope of finite dissipation** in the plane problem. No stress component is above `T(r)` in size, `T` does
not increase with the distance `r` from the tip, and the integral of `T^(n+1)·r` is finite. -/
structure IsPlaneEnvelope (n R : ℝ) (F : PlaneFields) (T : ℝ → ℝ) : Prop where
  anti : AntitoneOn T (Ioc 0 R)
  bound : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 → |F.σxx p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)) ∧
    |F.σyy p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)) ∧ |F.σxy p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2)) ∧
    |F.σzz p| ≤ T (√(p.1 ^ 2 + p.2 ^ 2))
  finite : IntervalIntegrable (fun r => T r ^ (n + 1) * r) volume 0 R

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ}

theorem IsPlaneEnvelope.nonneg (h : IsPlaneEnvelope n R F T) {r : ℝ} (hr : r ∈ Ioc 0 R) : 0 ≤ T r := by
  have := (h.bound (0, r) hr.1.ne' (by simpa using pow_le_pow_left₀ hr.1.le hr.2 2)).1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, sqrt_sq hr.1.le] at this
  exact (abs_nonneg _).trans this

theorem IsPlaneEnvelope.scalar (h : IsPlaneEnvelope n R F T) :
    IsEnvelope n R (fun z => if z.im = 0 then 0 else ((T ‖z‖ : ℝ) : ℂ)) T :=
  ⟨h.anti, fun z hz hzR => by
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hz (by simp [h])
    simp only [hz, ite_false]
    rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (h.nonneg ⟨hz0, hzR⟩)], h.finite⟩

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

/-- The creep strains near the tip are bounded but for a multiple of `|y|^(-(n-1)/(n+1))`. -/
theorem plane_creep_bound (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F) (hA : 0 ≤ A) (hv : 0 < v)
    (hn : 1 < n) (hR : 0 < R) :
    ∃ M, 0 ≤ M ∧ ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 →
      |F.cxx p| ≤ M + |p.2| ^ (1 - 2 * n / (n + 1)) ∧ |F.cyy p| ≤ M + |p.2| ^ (1 - 2 * n / (n + 1)) ∧
      |F.cxy p| ≤ M + |p.2| ^ (1 - 2 * n / (n + 1)) := by
  obtain ⟨c₀, hc₀⟩ := hc.entry
  set B := 3 / 2 * (A / v) * 3 ^ (n - 1) * 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have rate : ∀ x y s : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 → |s| ≤ 2 * T (√(x ^ 2 + y ^ 2)) →
      ‖-(3 / 2 * (A / v) * F.mises (x, y) ^ (n - 1) * s)‖ ≤ B * T (√(x ^ 2 + y ^ 2)) ^ n := by
    intro x y s hy hxy hs
    obtain ⟨b1, b2, b3, b4⟩ := h.bound (x, y) hy hxy
    simp only at b1 b2 b3 b4
    set t := T (√(x ^ 2 + y ^ 2))
    have ht : 0 ≤ t := (abs_nonneg _).trans b1
    have hm : F.mises (x, y) ≤ 3 * t := (mises_bounds b1 b2 b4 b3).1
    have hm0 : 0 ≤ F.mises (x, y) := sqrt_nonneg _
    have ht1 : t ^ (n - 1) * t = t ^ n := by
      rcases ht.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, zero_rpow (by linarith)]
      · rw [← rpow_add_one h0.ne', sub_add_cancel]
    have hp : F.mises (x, y) ^ (n - 1) ≤ 3 ^ (n - 1) * t ^ (n - 1) := by
      rw [← mul_rpow (by norm_num) ht]; exact rpow_le_rpow hm0 hm (by linarith)
    rw [norm_neg, norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 3 / 2 * (A / v) * (3 ^ (n - 1) * t ^ (n - 1)) * (2 * t) := by gcongr
      _ = B * (t ^ (n - 1) * t) := by rw [hB]; ring
      _ = _ := by rw [ht1]
  obtain ⟨M₁, hM₁, H₁⟩ := line_bound h.scalar (c := fun x y => F.cxx (x, y)) hB0
    (fun x y hy hxy => (hc.flow x y hy hxy).1)
    (fun x y hy hxy => by
      obtain ⟨b1, b2, b3, b4⟩ := h.bound (x, y) hy hxy
      exact rate x y _ hy hxy (mises_bounds b1 b2 b4 b3).2.1)
    ⟨c₀, fun y hy hyR => (hc₀ y hy hyR).1⟩ hn hR one_pos
  obtain ⟨M₂, hM₂, H₂⟩ := line_bound h.scalar (c := fun x y => F.cyy (x, y)) hB0
    (fun x y hy hxy => (hc.flow x y hy hxy).2.1)
    (fun x y hy hxy => by
      obtain ⟨b1, b2, b3, b4⟩ := h.bound (x, y) hy hxy
      exact rate x y _ hy hxy (mises_bounds b1 b2 b4 b3).2.2.1)
    ⟨c₀, fun y hy hyR => (hc₀ y hy hyR).2.1⟩ hn hR one_pos
  obtain ⟨M₃, hM₃, H₃⟩ := line_bound h.scalar (c := fun x y => F.cxy (x, y)) hB0
    (fun x y hy hxy => (hc.flow x y hy hxy).2.2)
    (fun x y hy hxy => by
      obtain ⟨b1, b2, b3, b4⟩ := h.bound (x, y) hy hxy
      exact rate x y _ hy hxy (mises_bounds b1 b2 b4 b3).2.2.2)
    ⟨c₀, fun y hy hyR => (hc₀ y hy hyR).2.2⟩ hn hR one_pos
  refine ⟨M₁ + M₂ + M₃, by positivity, fun p hp hpR => ⟨?_, ?_, ?_⟩⟩
  · have := H₁ p.1 p.2 hp hpR; rw [one_mul, norm_eq_abs] at this; linarith
  · have := H₂ p.1 p.2 hp hpR; rw [one_mul, norm_eq_abs] at this; linarith
  · have := H₃ p.1 p.2 hp hpR; rw [one_mul, norm_eq_abs] at this; linarith

/-- The part of the flux that contains the rotation differs from an expression in the strains by a divergence. -/
theorem hasFDerivAt_jacobian {a b c w₁ w₂ ψ S Q u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {a' b' c' w₁' w₂' ψ' S' Q' u₁' u₂' : ℝ × ℝ →L[ℝ] ℝ}
    (ha : HasFDerivAt a a' p) (hb : HasFDerivAt b b' p) (hc : HasFDerivAt c c' p)
    (hw₁ : HasFDerivAt w₁ w₁' p) (hw₂ : HasFDerivAt w₂ w₂' p) (hψ : HasFDerivAt ψ ψ' p)
    (hS : HasFDerivAt S S' p) (hQ : HasFDerivAt Q Q' p) (hu₁ : HasFDerivAt u₁ u₁' p) (hu₂ : HasFDerivAt u₂ u₂' p)
    (hab : a' (0, 1) = b' (1, 0)) (hbc : b' (0, 1) = c' (1, 0)) (h1x : w₁' (1, 0) = a p) (h1y : w₁' (0, 1) = b p)
    (h2x : w₂' (1, 0) = b p) (h2y : w₂' (0, 1) = c p) (hψx : ψ' (1, 0) = S p) (hψy : ψ' (0, 1) = -Q p)
    (heq : Q' (1, 0) + S' (0, 1) = 0) :
    ∃ K' G' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun p => (c p * ψ p - w₂ p * Q p) * u₁ p - (b p * ψ p - w₁ p * Q p) * u₂ p) K' p ∧
      HasFDerivAt (fun p => (a p * ψ p + w₁ p * S p) * u₂ p - (b p * ψ p + w₂ p * S p) * u₁ p) G' p ∧
      K' (1, 0) + G' (0, 1) = (c p * ψ p - w₂ p * Q p) * u₁' (1, 0) - (b p * ψ p + w₂ p * S p) * u₁' (0, 1)
        - (b p * ψ p - w₁ p * Q p) * u₂' (1, 0) + (a p * ψ p + w₁ p * S p) * u₂' (0, 1) := by
  refine ⟨_, _, (((hc.mul hψ).sub (hw₂.mul hQ)).mul hu₁).sub (((hb.mul hψ).sub (hw₁.mul hQ)).mul hu₂),
    (((ha.mul hψ).add (hw₁.mul hS)).mul hu₂).sub (((hb.mul hψ).add (hw₂.mul hS)).mul hu₁), ?_⟩
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hab, hbc, h1x, h1y, h2x, h2y, hψx, hψy, Pi.sub_apply,
    Pi.add_apply, Pi.mul_apply]
  linear_combination (w₁ p * u₂ p - w₂ p * u₁ p) * heq

end

section

/-! ### the mean of the flux over the circles between `r/2` and `r` -/

/-- A smooth weight with its first two derivatives, zero outside `(1/4, 1)` -/
structure IsWeight (κ κ₁ κ₂ : ℝ → ℝ) (H : ℝ) : Prop where
  d₁ : ∀ s, HasDerivAt κ (κ₁ s) s
  d₂ : ∀ s, HasDerivAt κ₁ (κ₂ s) s
  zero : ∀ s, s ∉ Ioo (1 / 4 : ℝ) 1 → κ s = 0 ∧ κ₁ s = 0
  bound : ∀ s, |κ s| ≤ H ∧ |κ₁ s| ≤ H

/-- squared distance from the tip, divided by `r²` -/
noncomputable def sq (r : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2) / r ^ 2

noncomputable def w₁ (κ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ := 2 * p.1 / r ^ 2 * κ (sq r p)
noncomputable def w₂ (κ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ := 2 * p.2 / r ^ 2 * κ (sq r p)
noncomputable def w₁₁ (κ κ₁ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 / r ^ 2 * κ (sq r p) + 4 * p.1 ^ 2 / r ^ 4 * κ₁ (sq r p)
noncomputable def w₁₂ (κ₁ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ := 4 * p.1 * p.2 / r ^ 4 * κ₁ (sq r p)
noncomputable def w₂₂ (κ κ₁ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 / r ^ 2 * κ (sq r p) + 4 * p.2 ^ 2 / r ^ 4 * κ₁ (sq r p)

theorem fderiv_fst_eq {f : ℝ × ℝ → ℝ} {x y d : ℝ} (hf : DifferentiableAt ℝ f (x, y))
    (h : HasDerivAt (fun t => f (t, y)) d x) : fderiv ℝ f (x, y) (1, 0) = d :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t => (t, y)) x hf.hasFDerivAt
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).unique h

theorem fderiv_snd_eq {f : ℝ × ℝ → ℝ} {x y d : ℝ} (hf : DifferentiableAt ℝ f (x, y))
    (h : HasDerivAt (fun t => f (x, t)) d y) : fderiv ℝ f (x, y) (0, 1) = d :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t => (x, t)) y hf.hasFDerivAt
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).unique h

variable {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}

theorem sq_deriv (r x y : ℝ) : HasDerivAt (fun t => sq r (t, y)) (2 * x / r ^ 2) x ∧
    HasDerivAt (fun t => sq r (x, t)) (2 * y / r ^ 2) y := by
  constructor
  · have := (((hasDerivAt_id x).pow 2).add_const (y ^ 2)).div_const (r ^ 2)
    simpa [sq] using this
  · have := (((hasDerivAt_id y).pow 2).const_add (x ^ 2)).div_const (r ^ 2)
    simpa [sq] using this

/-- partial derivatives of a product of a function of the point and a function of its distance -/
theorem radial_deriv {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) {g : ℝ × ℝ → ℝ} {x y gx gy : ℝ}
    (hg : DifferentiableAt ℝ g (x, y)) (hx : HasDerivAt (fun t => g (t, y)) gx x)
    (hy : HasDerivAt (fun t => g (x, t)) gy y) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun p => g p * f (sq r p)) L (x, y) ∧
      L (1, 0) = gx * f (sq r (x, y)) + g (x, y) * (f' (sq r (x, y)) * (2 * x / r ^ 2)) ∧
      L (0, 1) = gy * f (sq r (x, y)) + g (x, y) * (f' (sq r (x, y)) * (2 * y / r ^ 2)) := by
  have ds : DifferentiableAt ℝ (sq r) (x, y) := by unfold sq; fun_prop
  have d : DifferentiableAt ℝ (fun p => g p * f (sq r p)) (x, y) :=
    hg.mul (DifferentiableAt.comp (g := f) (x, y) (hf _).differentiableAt ds)
  refine ⟨_, d.hasFDerivAt, ?_, ?_⟩
  · exact fderiv_fst_eq d (hx.mul (HasDerivAt.comp (h₂ := f) x (hf _) (sq_deriv r x y).1))
  · exact fderiv_snd_eq d (hy.mul (HasDerivAt.comp (h₂ := f) y (hf _) (sq_deriv r x y).2))

theorem cutoff_deriv (hκ : IsWeight κ κ₁ κ₂ H) (hr : 0 < r) (p : ℝ × ℝ) :
    ∃ a' b' c' u' v' : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (w₁₁ κ κ₁ r) a' p ∧ HasFDerivAt (w₁₂ κ₁ r) b' p ∧
      HasFDerivAt (w₂₂ κ κ₁ r) c' p ∧ HasFDerivAt (w₁ κ r) u' p ∧ HasFDerivAt (w₂ κ r) v' p ∧
      a' (0, 1) = b' (1, 0) ∧ b' (0, 1) = c' (1, 0) ∧ u' (1, 0) = w₁₁ κ κ₁ r p ∧ u' (0, 1) = w₁₂ κ₁ r p ∧
      v' (1, 0) = w₁₂ κ₁ r p ∧ v' (0, 1) = w₂₂ κ κ₁ r p := by
  obtain ⟨x, y⟩ := p
  have hr0 := hr.ne'
  have idx := hasDerivAt_id' x
  have idy := hasDerivAt_id' y
  have const : ∀ c z : ℝ, HasDerivAt (fun _ : ℝ => c) 0 z := fun c z => hasDerivAt_const z c
  obtain ⟨A₁, hA₁, A₁x, A₁y⟩ := radial_deriv (r := r) hκ.d₁ (g := fun _ => 2 / r ^ 2) (x := x) (y := y)
    (by fun_prop) (const _ _) (const _ _)
  obtain ⟨A₂, hA₂, A₂x, A₂y⟩ := radial_deriv (r := r) hκ.d₂ (g := fun p => 4 * p.1 ^ 2 / r ^ 4) (x := x) (y := y)
    (by fun_prop) (((idx.pow 2).const_mul 4).div_const (r ^ 4)) (const (4 * x ^ 2 / r ^ 4) _)
  obtain ⟨C₂, hC₂, C₂x, C₂y⟩ := radial_deriv (r := r) hκ.d₂ (g := fun p => 4 * p.2 ^ 2 / r ^ 4) (x := x) (y := y)
    (by fun_prop) (const (4 * y ^ 2 / r ^ 4) _) (((idy.pow 2).const_mul 4).div_const (r ^ 4))
  obtain ⟨B, hB, Bx, By⟩ := radial_deriv (r := r) hκ.d₂ (g := fun p => 4 * p.1 * p.2 / r ^ 4) (x := x) (y := y)
    (by fun_prop) (((idx.const_mul 4).mul_const y).div_const (r ^ 4)) ((idy.const_mul (4 * x)).div_const (r ^ 4))
  obtain ⟨U, hU, Ux, Uy⟩ := radial_deriv (r := r) hκ.d₁ (g := fun p => 2 * p.1 / r ^ 2) (x := x) (y := y)
    (by fun_prop) ((idx.const_mul 2).div_const (r ^ 2)) (const (2 * x / r ^ 2) _)
  obtain ⟨V, hV, Vx, Vy⟩ := radial_deriv (r := r) hκ.d₁ (g := fun p => 2 * p.2 / r ^ 2) (x := x) (y := y)
    (by fun_prop) (const (2 * y / r ^ 2) _) ((idy.const_mul 2).div_const (r ^ 2))
  refine ⟨A₁ + A₂, B, A₁ + C₂, U, V, hA₁.add hA₂, hB, hA₁.add hC₂, hU, hV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_apply, A₁y, A₂y, Bx]; field_simp; ring
  · rw [add_apply, A₁x, C₂x, By]; field_simp; ring
  · rw [Ux, w₁₁]; field_simp; ring
  · rw [Uy, w₁₂]; field_simp; ring
  · rw [Vx, w₁₂]; field_simp; ring
  · rw [Vy, w₂₂]; field_simp; ring

theorem cutoff_zero (hκ : IsWeight κ κ₁ κ₂ H) (hr : 0 < r) {p : ℝ × ℝ}
    (hp : ¬(r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2)) :
    w₁ κ r p = 0 ∧ w₂ κ r p = 0 ∧ w₁₁ κ κ₁ r p = 0 ∧ w₁₂ κ₁ r p = 0 ∧ w₂₂ κ κ₁ r p = 0 := by
  have hs : sq r p ∉ Ioo (1 / 4 : ℝ) 1 := by
    rintro ⟨h1, h2⟩
    refine hp ⟨?_, ?_⟩
    · rw [sq, lt_div_iff₀ (by positivity)] at h1; linarith
    · rw [sq, div_lt_one (by positivity)] at h2; exact h2
  obtain ⟨h1, h2⟩ := hκ.zero _ hs
  simp [w₁, w₂, w₁₁, w₁₂, w₂₂, h1, h2]

theorem cutoff_bound (hκ : IsWeight κ κ₁ κ₂ H) (hr : 0 < r) (p : ℝ × ℝ) :
    |w₁ κ r p| ≤ 2 * H / r ∧ |w₂ κ r p| ≤ 2 * H / r ∧ |w₁₁ κ κ₁ r p| ≤ 6 * H / r ^ 2 ∧
      |w₁₂ κ₁ r p| ≤ 6 * H / r ^ 2 ∧ |w₂₂ κ κ₁ r p| ≤ 6 * H / r ^ 2 ∧
      |w₂ κ r p| ≤ 2 * H / r ^ 2 * |p.2| ∧ |w₁₂ κ₁ r p| ≤ 4 * H / r ^ 3 * |p.2| := by
  obtain ⟨b0, b1⟩ := hκ.bound (sq r p)
  have hH : 0 ≤ H := (abs_nonneg _).trans b0
  by_cases hp : r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2
  · have hx : |p.1| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hr.le
    have hy : |p.2| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hr.le
    have hx2 : p.1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg p.2]
    have hy2 : p.2 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg p.1]
    have e2 : |w₂ κ r p| ≤ 2 * H / r ^ 2 * |p.2| := by
      rw [w₂, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < r ^ 2), abs_two]
      calc _ ≤ 2 * |p.2| / r ^ 2 * H := by gcongr
        _ = _ := by ring
    have e12 : |w₁₂ κ₁ r p| ≤ 4 * H / r ^ 3 * |p.2| := by
      rw [w₁₂, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < r ^ 4),
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      calc _ ≤ 4 * r * |p.2| / r ^ 4 * H := by gcongr
        _ = _ := by field_simp
    have diag : ∀ z : ℝ, z ^ 2 ≤ r ^ 2 → |2 / r ^ 2 * κ (sq r p) + 4 * z ^ 2 / r ^ 4 * κ₁ (sq r p)| ≤ 6 * H / r ^ 2 := by
      intro z hz
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / r ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ 4 * z ^ 2 / r ^ 4)]
      calc _ ≤ 2 / r ^ 2 * H + 4 * r ^ 2 / r ^ 4 * H := by gcongr
        _ = _ := by field_simp; ring
    refine ⟨?_, ?_, diag _ hx2, ?_, diag _ hy2, e2, e12⟩
    · rw [w₁, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < r ^ 2), abs_two]
      calc _ ≤ 2 * r / r ^ 2 * H := by gcongr
        _ = _ := by field_simp
    · calc _ ≤ 2 * H / r ^ 2 * |p.2| := e2
        _ ≤ 2 * H / r ^ 2 * r := by gcongr
        _ = _ := by field_simp
    · calc _ ≤ 4 * H / r ^ 3 * |p.2| := e12
        _ ≤ 4 * H / r ^ 3 * r := by gcongr
        _ = 4 * H / r ^ 2 := by field_simp
        _ ≤ _ := by gcongr; norm_num
  · obtain ⟨h1, h2, h3, h4, h5⟩ := cutoff_zero hκ hr hp
    simp only [h1, h2, h3, h4, h5, abs_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

end

section

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ} {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}

/-- The energy flux vector `U·e_x - σ·∂u/∂x`, multiplied by the vector from the tip to the point -/
noncomputable def fluxTerm (E ν : ℝ) (F : PlaneFields) (p : ℝ × ℝ) : ℝ :=
  p.1 * (F.energy E ν p - F.σxx p * F.uxx p - F.σxy p * F.uyx p)
    - p.2 * (F.σxy p * F.uxx p + F.σyy p * F.uyx p)

theorem hooke_bounds (F : PlaneFields) (hE : 0 < E) (p : ℝ × ℝ) {t : ℝ} (hxx : |F.σxx p| ≤ t) (hyy : |F.σyy p| ≤ t)
    (hxy : |F.σxy p| ≤ t) (hzz : |F.σzz p| ≤ t) :
    |F.exx E ν p| ≤ (1 + 2 * |ν|) / E * t ∧ |F.eyy E ν p| ≤ (1 + 2 * |ν|) / E * t ∧
      |F.exy E ν p| ≤ (1 + 2 * |ν|) / E * t ∧ |F.energy E ν p| ≤ 5 / 2 * t * ((1 + 2 * |ν|) / E * t) := by
  have ht : 0 ≤ t := (abs_nonneg _).trans hxx
  have normal : ∀ a b c : ℝ, |a| ≤ t → |b| ≤ t → |c| ≤ t → |(a - ν * (b + c)) / E| ≤ (1 + 2 * |ν|) / E * t := by
    intro a b c ha hb hc
    rw [abs_div, abs_of_pos hE, div_mul_eq_mul_div]
    gcongr
    calc |a - ν * (b + c)| ≤ |a| + |ν * (b + c)| := abs_sub _ _
      _ ≤ t + |ν| * (t + t) := by
        rw [abs_mul]; gcongr; exact (abs_add_le _ _).trans (add_le_add hb hc)
      _ = _ := by ring
  have s1 : |F.exx E ν p| ≤ (1 + 2 * |ν|) / E * t := normal _ _ _ hxx hyy hzz
  have s2 : |F.eyy E ν p| ≤ (1 + 2 * |ν|) / E * t := normal _ _ _ hyy hxx hzz
  have s3 : |F.ezz E ν p| ≤ (1 + 2 * |ν|) / E * t := normal _ _ _ hzz hxx hyy
  have s4 : |F.exy E ν p| ≤ (1 + 2 * |ν|) / E * t := by
    rw [PlaneFields.exy, abs_div, abs_of_pos hE, abs_mul, div_mul_eq_mul_div]
    gcongr
    calc |1 + ν| ≤ |1| + |ν| := abs_add_le _ _
      _ ≤ 1 + 2 * |ν| := by rw [abs_one]; linarith [abs_nonneg ν]
  refine ⟨s1, s2, s4, ?_⟩
  set e := (1 + 2 * |ν|) / E * t
  have m : ∀ a b : ℝ, |a| ≤ t → |b| ≤ e → |a * b| ≤ t * e := fun a b ha hb => by rw [abs_mul]; gcongr
  have m1 := abs_le.1 (m _ _ hxx s1); have m2 := abs_le.1 (m _ _ hyy s2)
  have m3 := abs_le.1 (m _ _ hzz s3); have m4 := abs_le.1 (m _ _ hxy s4)
  rw [PlaneFields.energy, abs_le]
  constructor <;> nlinarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2]

theorem integral_abs_rpow {a : ℝ} (ha : -1 < a) (hr : 0 < r) :
    ∫ y in (-r)..r, |y| ^ a = 2 * (r ^ (a + 1) / (a + 1)) := by
  have half : ∫ y in (0:ℝ)..r, |y| ^ a = r ^ (a + 1) / (a + 1) := by
    rw [intervalIntegral.integral_congr (g := fun y => y ^ a) (fun y hy => by
      rw [uIcc_of_le hr.le] at hy; simp only [abs_of_nonneg hy.1]), integral_rpow (Or.inl ha),
      zero_rpow (by linarith), sub_zero]
  have other : ∫ y in (-r)..(0:ℝ), |y| ^ a = r ^ (a + 1) / (a + 1) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := r) (fun y : ℝ => |y| ^ a)
    simp only [abs_neg, neg_zero] at this
    rw [← this, half]
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_abs_rpow ha _ 0)
    (intervalIntegrable_abs_rpow ha 0 _), half, other]
  ring

/-- the ring between the circles of radius `r/2` and `r` -/
def annulus (r : ℝ) : Set (ℝ × ℝ) := {p | r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2}

theorem mem_annulus {p : ℝ × ℝ} : p ∈ annulus r ↔ r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2 := by
  simp [annulus]

/-- What the proof uses of a crack in the ring: a force function `ψ`, a bound `t` for the stress, `b` for the
displacement and `C + |y|^a` for the strain. -/
structure RingData (E ν : ℝ) (F : PlaneFields) (R r t b C a : ℝ) (ψ : ℝ × ℝ → ℝ) : Prop where
  hr : 0 < r
  hrR : r < R
  ht : 0 ≤ t
  hb : 0 ≤ b
  hC : 0 ≤ C
  deriv : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
    HasFDerivAt ψ (F.σyy p • ContinuousLinearMap.fst ℝ ℝ ℝ - F.σxy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p
  size : ∀ p ∈ annulus r, p.2 ≠ 0 → |F.σxx p| ≤ t ∧ |F.σyy p| ≤ t ∧ |F.σxy p| ≤ t ∧ |F.σzz p| ≤ t ∧
      |ψ p| ≤ 4 * (r * t) ∧ |F.ux p| ≤ b ∧ |F.uy p| ≤ b
  strain : ∀ p ∈ annulus r, p.2 ≠ 0 → |F.uxx p| ≤ C + |p.2| ^ a ∧ |F.uyy p| ≤ C + |p.2| ^ a ∧
      |F.uxy p + F.uyx p| ≤ 2 * (C + |p.2| ^ a) ∧ |F.energy E ν p| ≤ 5 / 2 * t * C
  face : ∀ x ∈ Ioo (-R) 0, Tendsto (fun y => ψ (x, y)) (𝓝[≠] 0) (𝓝 0)
  ahead : ∀ x ∈ Ioo 0 R, Tendsto (fun y => ψ (x, y) - ψ (x, -y)) (𝓝[>] 0) (𝓝 0)

theorem exists_ringData (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hE : 0 < E) (hn : 1 < n) (hR : 0 < R) {M a₀ : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 →
      |F.cxx p| ≤ M + |p.2| ^ a₀ ∧ |F.cyy p| ≤ M + |p.2| ^ a₀ ∧ |F.cxy p| ≤ M + |p.2| ^ a₀)
    (hr : 0 < r) (hrR : r < R / 2) :
    ∃ ψ b, RingData E ν F R r (T (r / 4)) b ((1 + 2 * |ν|) / E * T (r / 4) + M) a₀ ψ := by
  set t := T (r / 4) with ht
  have hr4 : r / 4 ∈ Ioc 0 R := ⟨by positivity, by linarith⟩
  have ht0 : 0 ≤ t := h.nonneg hr4
  set ce := (1 + 2 * |ν|) / E with hce
  have hce0 : 0 ≤ ce := by positivity
  have hrR2 : r ^ 2 < R ^ 2 := by nlinarith
  obtain ⟨ψ, dψ, bψ, fψ, aψ⟩ := exists_force (S := F.σyy) (Q := F.σxy) hR hn h.anti (fun r hr => h.nonneg hr) h.finite
    (fun p hp hpR => (hc.smooth p hp hpR).1) (fun p hp hpR => (hc.smooth p hp hpR).2.1) hc.equilibrium
    (fun p hp hpR => (h.bound p hp hpR.le).2.1) (fun p hp hpR => (h.bound p hp hpR.le).2.2.1) hc.faces
    (fun x hx => (hc.ahead x hx).1)
  obtain ⟨b, hb⟩ := hc.bounded (r / 2) ⟨by positivity, by linarith⟩
  have hb0 : 0 ≤ b := by
    have := (hb (0, 3 / 4 * r) (by simp only; positivity) (by simp only; nlinarith) (by simp only; nlinarith)).1
    exact (abs_nonneg _).trans this
  have ring_facts : ∀ p ∈ annulus r, p.2 ≠ 0 → |F.σxx p| ≤ t ∧ |F.σyy p| ≤ t ∧ |F.σxy p| ≤ t ∧ |F.σzz p| ≤ t ∧
      |ψ p| ≤ 4 * (r * t) ∧ |F.ux p| ≤ b ∧ |F.uy p| ≤ b := by
    intro p hp hp2
    obtain ⟨h1, h2⟩ := mem_annulus.1 hp
    have h3 : p.1 ^ 2 + p.2 ^ 2 < R ^ 2 := h2.trans hrR2
    have h4 : r / 4 ≤ √(p.1 ^ 2 + p.2 ^ 2) := le_sqrt_of_sq_le (by nlinarith)
    have h5 : √(p.1 ^ 2 + p.2 ^ 2) ≤ R := (sqrt_le_sqrt h3.le).trans (sqrt_sq hR.le).le
    have h6 : T (√(p.1 ^ 2 + p.2 ^ 2)) ≤ t := h.anti hr4 ⟨hr4.1.trans_le h4, h5⟩ h4
    obtain ⟨b1, b2, b3, b4⟩ := h.bound p hp2 h3.le
    obtain ⟨b5, b6⟩ := hb p hp2 (by nlinarith) h3
    refine ⟨b1.trans h6, b2.trans h6, b3.trans h6, b4.trans h6, ?_, b5, b6⟩
    set a := max |p.1| |p.2| with ha
    have x1 : p.1 ^ 2 ≤ a ^ 2 := by rw [← sq_abs p.1]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have x2 : p.2 ^ 2 ≤ a ^ 2 := by rw [← sq_abs p.2]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    have a0 : 0 < a := lt_max_of_lt_right (abs_pos.2 hp2)
    have a1 : a ≤ r := max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hr.le)
      (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hr.le)
    have a2 : r / 4 ≤ a := by
      by_contra hlt; push Not at hlt
      nlinarith
    have a3 : T a ≤ t := h.anti hr4 ⟨a0, by linarith⟩ a2
    have := bψ a p.1 p.2 a0 (by nlinarith) hp2 rfl
    refine this.trans ?_
    have : 0 ≤ T a := h.nonneg ⟨a0, by linarith⟩
    gcongr
  have ring_strain : ∀ p ∈ annulus r, p.2 ≠ 0 → |F.uxx p| ≤ ce * t + M + |p.2| ^ a₀ ∧ |F.uyy p| ≤ ce * t + M + |p.2| ^ a₀ ∧
      |F.uxy p + F.uyx p| ≤ 2 * (ce * t + M + |p.2| ^ a₀) ∧ |F.energy E ν p| ≤ 5 / 2 * t * (ce * t + M) := by
    intro p hp hp2
    obtain ⟨b1, b2, b3, b4, -⟩ := ring_facts p hp hp2
    have h3 : p.1 ^ 2 + p.2 ^ 2 < R ^ 2 := (mem_annulus.1 hp).2.trans hrR2
    obtain ⟨e1, e2, e3, e4⟩ := hooke_bounds (ν := ν) F hE p b1 b2 b3 b4
    obtain ⟨c1, c2, c3⟩ := hM p hp2 h3.le
    obtain ⟨s1, s2, s3⟩ := hc.strain p hp2 h3
    refine ⟨?_, ?_, ?_, e4.trans (by gcongr; linarith)⟩
    · rw [s1]; exact (abs_add_le _ _).trans (by linarith)
    · rw [s2]; exact (abs_add_le _ _).trans (by linarith)
    · rw [s3, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (by norm_num)
  exact ⟨ψ, b, hr, by linarith, ht0, hb0, by positivity, dψ, ring_facts, ring_strain, fψ, aψ⟩

/-- The part of the flux that contains the rotation. It is a divergence. -/
noncomputable def rotPart (κ κ₁ : ℝ → ℝ) (r : ℝ) (F : PlaneFields) (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p) * F.uxx p
    - (w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p) * F.uxy p - (w₁₂ κ₁ r p * ψ p - w₁ κ r p * F.σxy p) * F.uyx p
    + (w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p) * F.uyy p

/-- The rest of the flux. It contains strains only. -/
noncomputable def strainPart (κ κ₁ : ℝ → ℝ) (E ν r : ℝ) (F : PlaneFields) (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  w₁ κ r p * F.energy E ν p - (w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p
    - (w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p) * (F.uxy p + F.uyx p)
    + (w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p) * F.uxx p
    + (w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p) * F.uyy p

theorem flux_split (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p
    = strainPart κ κ₁ E ν r F ψ p - rotPart κ κ₁ r F ψ p := by
  simp only [strainPart, rotPart, w₁, w₂, fluxTerm]; ring

theorem parts_zero (hκ : IsWeight κ κ₁ κ₂ H) (hr : 0 < r) (ψ : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∉ annulus r) :
    strainPart κ κ₁ E ν r F ψ p = 0 ∧ rotPart κ κ₁ r F ψ p = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := cutoff_zero hκ hr (fun h => hp (mem_annulus.2 h))
  simp [strainPart, rotPart, h1, h2, h3, h4, h5]

variable {t b C a : ℝ} {ψ : ℝ × ℝ → ℝ}

theorem force_terms (hκ : IsWeight κ κ₁ κ₂ H) (d : RingData E ν F R r t b C a ψ) {p : ℝ × ℝ} (hp : p ∈ annulus r)
    (hp2 : p.2 ≠ 0) : |w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p| ≤ 26 * (H * t / r) ∧
      |w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p| ≤ 26 * (H * t / r) ∧
      |w₁₂ κ₁ r p * ψ p - w₁ κ r p * F.σxy p| ≤ 26 * (H * t / r) ∧
      |w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p| ≤ 26 * (H * t / r) := by
  have hr := d.hr
  have ht := d.ht
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  obtain ⟨-, b2, b3, -, b5, -⟩ := d.size p hp hp2
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := cutoff_bound hκ hr p
  have key : ∀ x y z w : ℝ, |x| ≤ 6 * H / r ^ 2 → |y| ≤ 4 * (r * t) → |z| ≤ 2 * H / r → |w| ≤ t →
      |x * y| + |z * w| ≤ 26 * (H * t / r) := by
    intro x y z w hx hy hz hw
    rw [abs_mul, abs_mul]
    calc _ ≤ 6 * H / r ^ 2 * (4 * (r * t)) + 2 * H / r * t := by gcongr
      _ = _ := by field_simp; ring
  exact ⟨(abs_add_le _ _).trans (key _ _ _ _ c3 b5 c1 b2), (abs_add_le _ _).trans (key _ _ _ _ c4 b5 c2 b2),
    (abs_sub _ _).trans (key _ _ _ _ c4 b5 c1 b3), (abs_sub _ _).trans (key _ _ _ _ c5 b5 c2 b3)⟩

theorem strainPart_bound (hκ : IsWeight κ κ₁ κ₂ H) (d : RingData E ν F R r t b C a ψ) {p : ℝ × ℝ} (hp2 : p.2 ≠ 0) :
    |strainPart κ κ₁ E ν r F ψ p| ≤ 113 * (H * t / r) * (C + |p.2| ^ a) := by
  have hr := d.hr
  have ht := d.ht
  have hC := d.hC
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  have hHt : 0 ≤ H * t / r := by positivity
  have he : 0 ≤ C + |p.2| ^ a := by positivity
  by_cases hp : p ∈ annulus r
  · obtain ⟨b1, b2, b3, b4, -⟩ := d.size p hp hp2
    obtain ⟨s1, s2, s3, s4⟩ := d.strain p hp hp2
    obtain ⟨g1, g2, g3, g4⟩ := force_terms hκ d hp hp2
    obtain ⟨c1, c2, -⟩ := cutoff_bound hκ hr p
    set e := C + |p.2| ^ a with hedef
    have hcte : C ≤ e := le_add_of_nonneg_right (by positivity)
    have x1 : |w₁ κ r p * F.energy E ν p| ≤ 5 * (H * t / r) * e := by
      rw [abs_mul]
      calc _ ≤ 2 * H / r * (5 / 2 * t * (C)) := by gcongr
        _ ≤ 2 * H / r * (5 / 2 * t * e) := by gcongr
        _ = _ := by ring
    have x2 : |(w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p| ≤ 4 * (H * t / r) * e := by
      rw [abs_mul]
      have : |w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p| ≤ 4 * (H * t / r) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc _ ≤ 2 * H / r * t + 2 * H / r * t := by gcongr
          _ = _ := by ring
      gcongr
    have x3 : |(w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p) * (F.uxy p + F.uyx p)| ≤ 26 * (H * t / r) * (2 * e) := by
      rw [abs_mul]; gcongr
    have x4 : |(w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p) * F.uxx p| ≤ 26 * (H * t / r) * e := by
      rw [abs_mul]; gcongr
    have x5 : |(w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p) * F.uyy p| ≤ 26 * (H * t / r) * e := by
      rw [abs_mul]; gcongr
    rw [abs_le] at x1 x2 x3 x4 x5 ⊢
    simp only [strainPart]
    constructor <;> linarith [x1.1, x1.2, x2.1, x2.2, x3.1, x3.2, x4.1, x4.2, x5.1, x5.2]
  · rw [(parts_zero hκ hr ψ hp).1, abs_zero]; positivity

end

section

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ} {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}
variable {t b C a : ℝ} {ψ : ℝ × ℝ → ℝ}

/-- The function of which `rotPart` is the divergence, its `y` component -/
noncomputable def potential (κ κ₁ : ℝ → ℝ) (r : ℝ) (F : PlaneFields) (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (w₁₁ κ κ₁ r p * ψ p + w₁ κ r p * F.σyy p) * F.uy p - (w₁₂ κ₁ r p * ψ p + w₂ κ r p * F.σyy p) * F.ux p

/-- It vanishes on the faces of the crack, where the force function and the traction are zero ... -/
theorem potential_face (hκ : IsWeight κ κ₁ κ₂ H) (d : RingData E ν F R r t b C a ψ) {p : ℝ × ℝ} (hp2 : p.2 ≠ 0) :
    |potential κ κ₁ r F ψ p| ≤ 2 * b * (6 * H / r ^ 2 * |ψ p| + 2 * H / r * |F.σyy p|) := by
  have hr := d.hr
  have hb := d.hb
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  by_cases hp : p ∈ annulus r
  · obtain ⟨-, -, -, -, -, b6, b7⟩ := d.size p hp hp2
    obtain ⟨c1, c2, c3, c4, c5, -⟩ := cutoff_bound hκ hr p
    have key : ∀ x z u : ℝ, |x| ≤ 6 * H / r ^ 2 → |z| ≤ 2 * H / r → |u| ≤ b →
        |(x * ψ p + z * F.σyy p) * u| ≤ (6 * H / r ^ 2 * |ψ p| + 2 * H / r * |F.σyy p|) * b := by
      intro x z u hx hz hu
      rw [abs_mul]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; gcongr
    refine (abs_sub _ _).trans ?_
    linarith [key _ _ _ c3 c1 b7, key _ _ _ c4 c2 b6]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := cutoff_zero hκ hr (fun h => hp (mem_annulus.2 h))
    rw [potential, h1, h2, h3, h4]
    simp only [zero_mul, add_zero, sub_zero, abs_zero]
    positivity

/-- ... and does not jump ahead of the tip. -/
theorem potential_ahead (hκ : IsWeight κ κ₁ κ₂ H) (d : RingData E ν F R r t b C a ψ) {x y : ℝ} (hy : y ≠ 0) :
    |potential κ κ₁ r F ψ (x, y) - potential κ κ₁ r F ψ (x, -y)| ≤
      6 * H / r ^ 2 * (|ψ (x, y) - ψ (x, -y)| * b + 4 * (r * t) * |F.uy (x, y) - F.uy (x, -y)|)
      + 2 * H / r * (|F.σyy (x, y) - F.σyy (x, -y)| * b + t * |F.uy (x, y) - F.uy (x, -y)|)
      + 2 * ((4 * H / r ^ 3 * |y| * (4 * (r * t)) + 2 * H / r ^ 2 * |y| * t) * b) := by
  have hr := d.hr
  have hb := d.hb
  have ht := d.ht
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  have iff : (x, -y) ∈ annulus r ↔ (x, y) ∈ annulus r := by simp [mem_annulus]
  by_cases hp : (x, y) ∈ annulus r
  · obtain ⟨-, s1, -, -, f1, v1, u1⟩ := d.size _ hp hy
    obtain ⟨-, s2, -, -, f2, v2, u2⟩ := d.size _ (iff.2 hp) (by simpa using hy)
    obtain ⟨c1, -, c3, -, -, c6, c7⟩ := cutoff_bound hκ hr (x, y)
    have hs : sq r (x, -y) = sq r (x, y) := by simp [sq]
    have e1 : w₁ κ r (x, -y) = w₁ κ r (x, y) := by simp [w₁, hs]
    have e2 : w₂ κ r (x, -y) = -w₂ κ r (x, y) := by simp only [w₂, hs]; ring
    have e3 : w₁₁ κ κ₁ r (x, -y) = w₁₁ κ κ₁ r (x, y) := by simp [w₁₁, hs]
    have e4 : w₁₂ κ₁ r (x, -y) = -w₁₂ κ₁ r (x, y) := by simp only [w₁₂, hs]; ring
    simp only at c6 c7
    rw [potential, potential, e1, e2, e3, e4]
    set w := w₁ κ r (x, y); set z := w₂ κ r (x, y); set g := w₁₁ κ κ₁ r (x, y); set k := w₁₂ κ₁ r (x, y)
    set ψ₁ := ψ (x, y); set ψ₂ := ψ (x, -y); set S₁ := F.σyy (x, y); set S₂ := F.σyy (x, -y)
    set p₁ := F.uy (x, y); set p₂ := F.uy (x, -y); set q₁ := F.ux (x, y); set q₂ := F.ux (x, -y)
    have m1 : |g * ((ψ₁ - ψ₂) * p₁ + ψ₂ * (p₁ - p₂))| ≤ 6 * H / r ^ 2 * (|ψ₁ - ψ₂| * b + 4 * (r * t) * |p₁ - p₂|) := by
      rw [abs_mul]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; gcongr
    have m2 : |w * ((S₁ - S₂) * p₁ + S₂ * (p₁ - p₂))| ≤ 2 * H / r * (|S₁ - S₂| * b + t * |p₁ - p₂|) := by
      rw [abs_mul]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; gcongr
    have m3 : ∀ f s q : ℝ, |f| ≤ 4 * (r * t) → |s| ≤ t → |q| ≤ b →
        |(k * f + z * s) * q| ≤ (4 * H / r ^ 3 * |y| * (4 * (r * t)) + 2 * H / r ^ 2 * |y| * t) * b := by
      intro f s q hf hs hq
      rw [abs_mul]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]; gcongr
    have m4 := m3 ψ₁ S₁ q₁ f1 s1 v1
    have m5 := m3 ψ₂ S₂ q₂ f2 s2 v2
    have e : (g * ψ₁ + w * S₁) * p₁ - (k * ψ₁ + z * S₁) * q₁ - ((g * ψ₂ + w * S₂) * p₂ - (-k * ψ₂ + -z * S₂) * q₂)
        = g * ((ψ₁ - ψ₂) * p₁ + ψ₂ * (p₁ - p₂)) + w * ((S₁ - S₂) * p₁ + S₂ * (p₁ - p₂))
          - (k * ψ₁ + z * S₁) * q₁ - (k * ψ₂ + z * S₂) * q₂ := by ring
    rw [e, abs_le]
    rw [abs_le] at m1 m2 m4 m5
    constructor <;> linarith [m1.1, m1.2, m2.1, m2.2, m4.1, m4.2, m5.1, m5.2]
  · obtain ⟨h1, h2, h3, h4, -⟩ := cutoff_zero hκ hr (fun h => hp (mem_annulus.2 h))
    obtain ⟨g1, g2, g3, g4, -⟩ := cutoff_zero hκ hr (fun h => hp (iff.1 (mem_annulus.2 h)))
    rw [potential, potential, h1, h2, h3, h4, g1, g2, g3, g4]
    simp only [zero_mul, add_zero, sub_zero, abs_zero]
    positivity

/-- **The rotation drops out.** -/
theorem integral_rotPart (hκ : IsWeight κ κ₁ κ₂ H) (hc : IsPlaneCrack E ν A v n R F) (d : RingData E ν F R r t b C a ψ)
    (hi : IntegrableOn (rotPart κ κ₁ r F ψ) (Icc (-r) r ×ˢ Icc (-r) r)) :
    ∫ p in Icc (-r) r ×ˢ Icc (-r) r, rotPart κ κ₁ r F ψ p = 0 := by
  have hr := d.hr
  have hb := d.hb
  have ht := d.ht
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  set K : ℝ × ℝ → ℝ := fun p => (w₂₂ κ κ₁ r p * ψ p - w₂ κ r p * F.σxy p) * F.ux p
    - (w₁₂ κ₁ r p * ψ p - w₁ κ r p * F.σxy p) * F.uy p with hK
  have out : ∀ p : ℝ × ℝ, r ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → K p = 0 ∧ potential κ κ₁ r F ψ p = 0 ∧ rotPart κ κ₁ r F ψ p = 0 := by
    intro p hp
    have hp' : ¬(r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2) := fun h => absurd h.2 (not_lt.2 hp)
    obtain ⟨h1, h2, h3, h4, h5⟩ := cutoff_zero hκ hr hp'
    refine ⟨?_, ?_, (parts_zero (E := E) (ν := ν) hκ hr ψ (fun h => hp' (mem_annulus.1 h))).2⟩
    · simp [hK, h1, h2, h4, h5]
    · simp [potential, h1, h2, h3, h4]
  have hder : ∀ p : ℝ × ℝ, ∃ K' G' : ℝ × ℝ →L[ℝ] ℝ, p.2 ≠ 0 → HasFDerivAt K K' p ∧
      HasFDerivAt (potential κ κ₁ r F ψ) G' p ∧ K' (1, 0) + G' (0, 1) = rotPart κ κ₁ r F ψ p := by
    intro p
    by_cases hp : p.1 ^ 2 + p.2 ^ 2 < R ^ 2
    · by_cases hp2 : p.2 = 0
      · exact ⟨0, 0, fun h => absurd hp2 h⟩
      obtain ⟨a', b', c', u', v', ha, hb', hc', hu, hv, e1, e2, e3, e4, e5, e6⟩ := cutoff_deriv hκ hr p
      obtain ⟨s1, s2, s3, s4⟩ := hc.smooth p hp2 hp
      obtain ⟨K', G', g1, g2, g3⟩ := hasFDerivAt_jacobian ha hb' hc' hu hv (d.deriv p hp2 hp) s1.hasFDerivAt
        s2.hasFDerivAt s3.hasFDerivAt s4.hasFDerivAt e1 e2 e3 e4 e5 e6 (by simp) (by simp) (hc.equilibrium p hp2 hp)
      exact ⟨K', G', fun _ => ⟨g1, g2, g3⟩⟩
    · refine ⟨0, 0, fun _ => ?_⟩
      have hrR : r ^ 2 < R ^ 2 := by nlinarith [d.hrR]
      have hp' : r ^ 2 < p.1 ^ 2 + p.2 ^ 2 := hrR.trans_le (not_lt.1 hp)
      have near : ∀ᶠ q : ℝ × ℝ in 𝓝 p, r ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by
        have : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) p := by fun_prop
        filter_upwards [this.eventually (lt_mem_nhds hp')] with q hq using hq.le
      refine ⟨(hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq (near.mono fun q hq => (out q hq).1),
        (hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq (near.mono fun q hq => (out q hq).2.1), ?_⟩
      rw [(out p hp'.le).2.2]; simp
  choose K' G' hKG using hder
  refine integral_div_eq_zero (K := K) (G := potential κ κ₁ r F ψ) (K' := K') (G' := G')
    (C := 2 * b * (6 * H / r ^ 2 * (4 * (r * t)) + 2 * H / r * t)) hr (fun p hp => (hKG p hp).1)
    (fun p hp => (hKG p hp).2.1) (fun p hp => (hKG p hp).2.2)
    (fun y => ⟨(out (r, y) (by simp only; nlinarith [sq_nonneg y])).1, (out (-r, y) (by simp only; nlinarith [sq_nonneg y])).1⟩)
    (fun x => ⟨(out (x, r) (by simp only; nlinarith [sq_nonneg x])).2.1,
      (out (x, -r) (by simp only; nlinarith [sq_nonneg x])).2.1⟩) hi ?_ ?_
  · intro p hp2
    by_cases hp : p ∈ annulus r
    · obtain ⟨-, b2, -, -, b5, -⟩ := d.size p hp hp2
      refine (potential_face hκ d hp2).trans ?_
      gcongr
    · obtain ⟨h1, h2, h3, h4, -⟩ := cutoff_zero hκ hr (fun h => hp (mem_annulus.2 h))
      rw [potential, h1, h2, h3, h4]
      simp only [zero_mul, add_zero, sub_zero, abs_zero]
      positivity
  · intro x hx
    rcases le_or_gt r |x| with hxr | hxr
    · refine tendsto_const_nhds.congr fun y => ?_
      have h2 : r ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hr.le hxr 2
      rw [(out (x, y) (by simp only; nlinarith [sq_nonneg y])).2.1, (out (x, -y) (by simp only; nlinarith [sq_nonneg y])).2.1,
        sub_zero]
    · have hxR := hxr.trans d.hrR
      rw [abs_lt] at hxR
      rcases lt_or_gt_of_ne hx with h | h
      · have f1 := d.face x ⟨hxR.1, h⟩
        have f2 := hc.faces x ⟨hxR.1, h⟩
        have f3 : Tendsto (fun y => potential κ κ₁ r F ψ (x, y)) (𝓝[≠] 0) (𝓝 0) := by
          rw [tendsto_zero_iff_abs_tendsto_zero]
          have lim : Tendsto (fun y => 2 * b * (6 * H / r ^ 2 * |ψ (x, y)| + 2 * H / r * |F.σyy (x, y)|)) (𝓝[≠] 0) (𝓝 0) := by
            have := ((f1.abs.const_mul (6 * H / r ^ 2)).add (f2.abs.const_mul (2 * H / r))).const_mul (2 * b)
            simpa using this
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
            (Eventually.of_forall fun y => abs_nonneg _) ?_
          filter_upwards [self_mem_nhdsWithin] with y hy using potential_face hκ d (p := (x, y)) hy
        have g1 := f3.mono_left (nhdsWithin_mono (0:ℝ) (s := Ioi 0) (t := {0}ᶜ) fun y hy => ne_of_gt hy)
        have g2 := f3.comp ((tendsto_nhdsWithin_iff.2 ⟨by
          simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)), by
          filter_upwards [self_mem_nhdsWithin] with y hy
          simpa using ne_of_gt hy⟩ : Tendsto (fun y : ℝ => -y) (𝓝[>] 0) (𝓝[≠] 0)))
        simpa using g1.sub g2
      · obtain ⟨j1, j3⟩ := hc.ahead x ⟨h, hxR.2⟩
        have j0 := d.ahead x ⟨h, hxR.2⟩
        have hy0 : Tendsto (fun y : ℝ => |y|) (𝓝[>] 0) (𝓝 0) := by
          simpa using (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rw [tendsto_zero_iff_abs_tendsto_zero]
        have lim : Tendsto (fun y => 6 * H / r ^ 2 * (|ψ (x, y) - ψ (x, -y)| * b + 4 * (r * t) * |F.uy (x, y) - F.uy (x, -y)|)
            + 2 * H / r * (|F.σyy (x, y) - F.σyy (x, -y)| * b + t * |F.uy (x, y) - F.uy (x, -y)|)
            + 2 * ((4 * H / r ^ 3 * |y| * (4 * (r * t)) + 2 * H / r ^ 2 * |y| * t) * b)) (𝓝[>] 0) (𝓝 0) := by
          have l1 := ((j0.abs.mul_const b).add (j3.abs.const_mul (4 * (r * t)))).const_mul (6 * H / r ^ 2)
          have l2 := ((j1.abs.mul_const b).add (j3.abs.const_mul t)).const_mul (2 * H / r)
          have l3 := ((((hy0.const_mul (4 * H / r ^ 3)).mul_const (4 * (r * t))).add
            ((hy0.const_mul (2 * H / r ^ 2)).mul_const t)).mul_const b).const_mul 2
          simpa using (l1.add l2).add l3
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
          (Eventually.of_forall fun y => abs_nonneg _) ?_
        filter_upwards [self_mem_nhdsWithin] with y hy using potential_ahead hκ d (ne_of_gt hy)

end

section

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ} {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}
variable {t b C a : ℝ} {ψ : ℝ × ℝ → ℝ}

theorem ae_line : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := by
  have : (volume : Measure (ℝ × ℝ)) (univ ×ˢ {0}) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  rw [ae_iff]; convert this using 2; ext p; simp

theorem measurable_annulus (r : ℝ) : MeasurableSet (annulus r) := by
  have : annulus r = {p : ℝ × ℝ | r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2} ∩ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < r ^ 2} := by
    ext p; simp [annulus]
  rw [this]
  exact (measurableSet_lt measurable_const (by fun_prop)).inter (measurableSet_lt (by fun_prop) measurable_const)

theorem measurable_cutoff (hκ : IsWeight κ κ₁ κ₂ H) (r : ℝ) : Measurable (w₁ κ r) ∧ Measurable (w₂ κ r) ∧
    Measurable (w₁₁ κ κ₁ r) ∧ Measurable (w₁₂ κ₁ r) ∧ Measurable (w₂₂ κ κ₁ r) := by
  have mκ : Measurable κ := (continuous_iff_continuousAt.2 fun s => (hκ.d₁ s).continuousAt).measurable
  have mκ₁ : Measurable κ₁ := (continuous_iff_continuousAt.2 fun s => (hκ.d₂ s).continuousAt).measurable
  have ms : Measurable (sq r) := by unfold sq; fun_prop
  have mκs : Measurable fun p => κ (sq r p) := mκ.comp ms
  have mκ₁s : Measurable fun p => κ₁ (sq r p) := mκ₁.comp ms
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold w₁; fun_prop
  · unfold w₂; fun_prop
  · unfold w₁₁; fun_prop
  · unfold w₁₂; fun_prop
  · unfold w₂₂; fun_prop

theorem measurable_fields (hc : IsPlaneCrack E ν A v n R F) : Measurable (F.energy E ν) ∧ Measurable F.uxx ∧
    Measurable F.uxy ∧ Measurable F.uyx ∧ Measurable F.uyy := by
  obtain ⟨n1, n2, n3, n4, -⟩ := hc.measurable
  refine ⟨?_, measurable_fderiv_apply_const ℝ F.ux (1, 0), measurable_fderiv_apply_const ℝ F.ux (0, 1),
    measurable_fderiv_apply_const ℝ F.uy (1, 0), measurable_fderiv_apply_const ℝ F.uy (0, 1)⟩
  unfold PlaneFields.energy PlaneFields.exx PlaneFields.eyy PlaneFields.ezz PlaneFields.exy; fun_prop

theorem aemeasurable_force (d : RingData E ν F R r t b C a ψ) : AEMeasurable ψ (volume.restrict (annulus r)) := by
  have h1 : (annulus r ∩ {p : ℝ × ℝ | p.2 ≠ 0} : Set (ℝ × ℝ)) =ᵐ[volume] annulus r := by
    filter_upwards [ae_line] with p hp
    exact ⟨fun h => h.1, fun h => ⟨h, by simpa using hp⟩⟩
  rw [← Measure.restrict_congr_set h1]
  refine ContinuousOn.aemeasurable (fun p hp => ?_) ((measurable_annulus r).inter ?_)
  · have hrR : r ^ 2 < R ^ 2 := by nlinarith [d.hrR, d.hr]
    exact (d.deriv p (by simpa using hp.2) ((mem_annulus.1 hp.1).2.trans hrR)).continuousAt.continuousWithinAt
  · exact (measurableSet_eq_fun measurable_snd measurable_const).compl

theorem aemeasurable_strainPart (hκ : IsWeight κ κ₁ κ₂ H) (hc : IsPlaneCrack E ν A v n R F)
    (d : RingData E ν F R r t b C a ψ) : AEMeasurable (strainPart κ κ₁ E ν r F ψ) (volume.restrict (annulus r)) := by
  have mψ := aemeasurable_force d
  obtain ⟨m1, m2, m3, m4, m5⟩ := measurable_cutoff hκ r
  obtain ⟨u0, u1, u2, u3, u4⟩ := measurable_fields hc
  obtain ⟨n1, n2, n3, n4, -⟩ := hc.measurable
  have := m1.aemeasurable (μ := volume.restrict (annulus r)); have := m2.aemeasurable (μ := volume.restrict (annulus r))
  have := m3.aemeasurable (μ := volume.restrict (annulus r)); have := m4.aemeasurable (μ := volume.restrict (annulus r))
  have := m5.aemeasurable (μ := volume.restrict (annulus r))
  unfold strainPart
  fun_prop

/-- the integral of the bound of the strain over a square -/
theorem strain_bound_integral (hr : 0 < r) (ha : -1 < a) :
    IntegrableOn (fun p : ℝ × ℝ => C + |p.2| ^ a) (Icc (-r) r ×ˢ Icc (-r) r) ∧
      ∫ p in Icc (-r) r ×ˢ Icc (-r) r, (C + |p.2| ^ a) = 4 * r * (r * C + r ^ (a + 1) / (a + 1)) := by
  have hrr : -r ≤ r := by linarith
  set e : ℝ → ℝ := fun y => C + |y| ^ a with he
  have eint : IntervalIntegrable e volume (-r) r := intervalIntegrable_const.add (intervalIntegrable_abs_rpow ha _ _)
  have eval : ∫ y in Icc (-r) r, e y = 2 * (r * C + r ^ (a + 1) / (a + 1)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrr,
      intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_abs_rpow ha _ _),
      intervalIntegral.integral_const, integral_abs_rpow ha hr, smul_eq_mul]
    ring
  have eon : IntegrableOn e (Icc (-r) r) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hrr).1 eint
  constructor
  · rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.comp_snd eon _
  · have h1 : (volume.restrict (Icc (-r) r)).real univ = 2 * r := by
      rw [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hrr]; ring
    have h2 := integral_fun_snd (μ := volume.restrict (Icc (-r) r)) (ν := volume.restrict (Icc (-r) r)) e
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, h1, eval, smul_eq_mul] at h2
    rw [h2]; ring

/-- **Mean flux at a given radius**, bounded by the stress and the strain in the ring. -/
theorem mean_flux_le (hκ : IsWeight κ κ₁ κ₂ H) (hc : IsPlaneCrack E ν A v n R F) (d : RingData E ν F R r t b C a ψ)
    (ha : -1 < a) : Integrable (fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p) ∧
      |∫ p, 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p| ≤ 452 * H * t * (r * C + r ^ (a + 1) / (a + 1)) := by
  have hr := d.hr
  have ht := d.ht
  have hC := d.hC
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  have hHt : 0 ≤ H * t / r := by positivity
  obtain ⟨eS, eSval⟩ := strain_bound_integral (C := C) hr ha
  set S : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r with hS
  have QS : annulus r ⊆ S := by
    intro p hp
    have h2 := (mem_annulus.1 hp).2
    exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hr.le),
      abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hr.le)⟩
  have hae : ∀ᵐ p ∂(volume.restrict (annulus r)), p ∈ annulus r ∧ p.2 ≠ 0 :=
    (ae_restrict_mem (measurable_annulus r)).and (ae_restrict_of_ae ae_line)
  have eQ := (eS.mono_set QS).const_mul (113 * (H * t / r))
  have iN : IntegrableOn (strainPart κ κ₁ E ν r F ψ) (annulus r) := by
    refine eQ.mono' (aemeasurable_strainPart hκ hc d).aestronglyMeasurable ?_
    filter_upwards [hae] with p hp using strainPart_bound hκ d hp.2
  obtain ⟨m1, m2, m3, m4, m5⟩ := measurable_cutoff hκ r
  obtain ⟨u0, u1, u2, u3, u4⟩ := measurable_fields hc
  obtain ⟨n1, n2, n3, n4, -⟩ := hc.measurable
  have mix : ∀ p ∈ annulus r, p.2 ≠ 0 → ∀ x y : ℝ, |x| ≤ t → |y| ≤ t →
      |w₁ κ r p * x + w₂ κ r p * y| ≤ 4 * (H * t / r) := by
    intro p hp hp2 x y hx hy
    obtain ⟨c1, c2, -⟩ := cutoff_bound hκ hr p
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ 2 * H / r * t + 2 * H / r * t := by gcongr
      _ = _ := by ring
  have iR : IntegrableOn (fun p => w₁ κ r p * F.energy E ν p
      - (w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p) (annulus r) := by
    have hm : Measurable (fun p => w₁ κ r p * F.energy E ν p
        - (w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p) := by fun_prop
    refine eQ.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hae] with p hp
    obtain ⟨b1, b2, b3, b4, -⟩ := d.size p hp.1 hp.2
    obtain ⟨s1, s2, s3, s4⟩ := d.strain p hp.1 hp.2
    obtain ⟨c1, c2, -⟩ := cutoff_bound hκ hr p
    have he0 : 0 ≤ |p.2| ^ a := by positivity
    calc _ ≤ |w₁ κ r p * F.energy E ν p| + |(w₁ κ r p * F.σxx p + w₂ κ r p * F.σxy p) * F.uxx p| := abs_sub _ _
      _ ≤ 2 * H / r * (5 / 2 * t * C) + 4 * (H * t / r) * (C + |p.2| ^ a) := by
        rw [abs_mul, abs_mul]
        have := mix p hp.1 hp.2 _ _ b1 b3
        gcongr
      _ = 9 * (H * t / r) * C + 4 * (H * t / r) * |p.2| ^ a := by ring
      _ ≤ 113 * (H * t / r) * C + 113 * (H * t / r) * |p.2| ^ a := by gcongr <;> norm_num
      _ = _ := by ring
  have iX : IntegrableOn (fun p => (w₁ κ r p * F.σxy p + w₂ κ r p * F.σyy p) * F.uyx p) (annulus r) := by
    have hu : IntegrableOn F.uyx (annulus r) :=
      (hc.integrable (r / 2) ⟨by positivity, by linarith [d.hrR]⟩).mono_set fun p hp => by
        have := mem_annulus.1 hp
        have hrR : r ^ 2 < R ^ 2 := by nlinarith [d.hrR]
        simp only [mem_ofPred_eq]
        exact ⟨by nlinarith, this.2.trans hrR⟩
    have hm : Measurable (fun p => w₁ κ r p * F.σxy p + w₂ κ r p * F.σyy p) := by fun_prop
    refine Integrable.bdd_mul (c := 4 * (H * t / r)) hu hm.aestronglyMeasurable ?_
    filter_upwards [hae] with p hp
    obtain ⟨b1, b2, b3, b4, -⟩ := d.size p hp.1 hp.2
    exact mix p hp.1 hp.2 _ _ b3 b2
  have iD : IntegrableOn (rotPart κ κ₁ r F ψ) (annulus r) := by
    refine ((iN.sub iR).add iX).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, strainPart, rotPart]; ring
  have supp : ∀ {f : ℝ × ℝ → ℝ}, (∀ p ∉ annulus r, f p = 0) → Function.support f ⊆ annulus r := fun hf p hp => by
    by_contra h; exact hp (hf p h)
  have N0 : ∀ p ∉ annulus r, strainPart κ κ₁ E ν r F ψ p = 0 := fun p hp => (parts_zero hκ hr ψ hp).1
  have D0 : ∀ p ∉ annulus r, rotPart κ κ₁ r F ψ p = 0 := fun p hp => (parts_zero (E := E) (ν := ν) hκ hr ψ hp).2
  have iDS : IntegrableOn (rotPart κ κ₁ r F ψ) S :=
    ((integrableOn_iff_integrable_of_support_subset (supp D0)).1 iD).integrableOn
  have hDzero : ∫ p, rotPart κ κ₁ r F ψ p = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => D0 p fun h => hp (QS h))]
    exact integral_rotPart hκ hc d iDS
  have hf : (fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p)
      = fun p => strainPart κ κ₁ E ν r F ψ p - rotPart κ κ₁ r F ψ p := funext (flux_split ψ)
  have iN' := (integrableOn_iff_integrable_of_support_subset (supp N0)).1 iN
  have iD' := (integrableOn_iff_integrable_of_support_subset (supp D0)).1 iD
  rw [hf]
  refine ⟨iN'.sub iD', ?_⟩
  rw [integral_sub iN' iD', hDzero, sub_zero, ← setIntegral_eq_integral_of_forall_compl_eq_zero N0]
  calc |∫ p in annulus r, strainPart κ κ₁ E ν r F ψ p|
      ≤ ∫ p in annulus r, 113 * (H * t / r) * (C + |p.2| ^ a) := by
        have key : ∀ᵐ p ∂(volume.restrict (annulus r)),
            ‖strainPart κ κ₁ E ν r F ψ p‖ ≤ 113 * (H * t / r) * (C + |p.2| ^ a) := by
          filter_upwards [hae] with p hp using strainPart_bound hκ d hp.2
        exact norm_integral_le_of_norm_le eQ key
    _ ≤ ∫ p in S, 113 * (H * t / r) * (C + |p.2| ^ a) :=
        setIntegral_mono_set (eS.const_mul _) (ae_of_all _ fun p => by positivity) (Eventually.of_forall fun p hp => QS hp)
    _ = _ := by rw [integral_const_mul, eSval]; field_simp; ring

/-- **The mean flux vanishes at the tip** for `n ≥ 3`. -/
theorem mean_flux_small (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F) (hκ : IsWeight κ κ₁ κ₂ H)
    (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ r ∈ Ioo 0 δ, Integrable (fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p) ∧
      |∫ p, 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p| < η := by
  have hn1 : 0 < n + 1 := by linarith
  have hH : 0 ≤ H := (abs_nonneg _).trans (hκ.bound 0).1
  obtain ⟨M, hM0, hM⟩ := plane_creep_bound h hc hA hv (by linarith) hR
  set a₀ := 1 - 2 * n / (n + 1) with ha₀
  set q := 2 / (n + 1) with hq
  have ha1 : a₀ + 1 = q := by rw [ha₀, hq]; field_simp; ring
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 2 := by rw [hq, div_le_div_iff₀ hn1 two_pos]; linarith
  set ce := (1 + 2 * |ν|) / E with hce
  have hce0 : 0 ≤ ce := by positivity
  set B := 452 * H * (16 * ce + 4 * M + 4 / q) + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨δ, hδ, hs⟩ := h.scalar.small (by linarith) hR (ε := min 1 (η / (2 * B))) (by positivity)
  set ε := min 1 (η / (2 * B)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  refine ⟨min (min δ 1) (R / 2), by have := hδ.1; positivity, fun r hr => ?_⟩
  have hr0 := hr.1
  have hrδ : r < δ := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hr1 : r < 1 := hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrR : r < R / 2 := hr.2.trans_le (min_le_right _ _)
  obtain ⟨ψ, b, d⟩ := exists_ringData h hc hE (by linarith) hR hM0 hM hr0 hrR
  obtain ⟨g1, g2⟩ := mean_flux_le hκ hc d (by linarith)
  refine ⟨g1, g2.trans_lt ?_⟩
  set t := T (r / 4) with ht
  have ht0 : 0 ≤ t := d.ht
  have htle : t ≤ 4 * ε * r ^ (-q) := by
    have h1 := hs (r / 4) ⟨by positivity, by linarith⟩
    have h2 : (r / 4) ^ (-q) ≤ 4 * r ^ (-q) := by
      rw [div_rpow hr0.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
      gcongr
      calc (4:ℝ) ^ q ≤ 4 ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 4 := rpow_one _
    calc t ≤ ε * (r / 4) ^ (-q) := h1
      _ ≤ ε * (4 * r ^ (-q)) := by gcongr
      _ = _ := by ring
  have p1 : r ^ (-q) * r ≤ 1 := by
    rw [← rpow_add_one hr0.ne']; exact rpow_le_one hr0.le hr1.le (by linarith)
  have p2 : r ^ (-q) * r ^ (-q) * r ≤ 1 := by
    rw [← rpow_add hr0, ← rpow_add_one hr0.ne']; exact rpow_le_one hr0.le hr1.le (by linarith)
  have p3 : r ^ (-q) * r ^ q = 1 := by rw [← rpow_add hr0, neg_add_cancel, rpow_zero]
  have k1 : t * r ≤ 4 * ε := by
    calc t * r ≤ 4 * ε * r ^ (-q) * r := by gcongr
      _ = 4 * ε * (r ^ (-q) * r) := by ring
      _ ≤ 4 * ε * 1 := by gcongr
      _ = _ := mul_one _
  have k2 : t * t * r ≤ 16 * ε := by
    calc t * t * r ≤ (4 * ε * r ^ (-q)) * (4 * ε * r ^ (-q)) * r := by gcongr
      _ = 16 * ε * ε * (r ^ (-q) * r ^ (-q) * r) := by ring
      _ ≤ 16 * ε * 1 * 1 := by gcongr
      _ = _ := by ring
  have k3 : t * r ^ q ≤ 4 * ε := by
    calc t * r ^ q ≤ 4 * ε * r ^ (-q) * r ^ q := by gcongr
      _ = 4 * ε * (r ^ (-q) * r ^ q) := by ring
      _ = _ := by rw [p3, mul_one]
  rw [ha1]
  calc 452 * H * t * (r * (ce * t + M) + r ^ q / q)
      = 452 * H * (ce * (t * t * r) + M * (t * r) + (t * r ^ q) / q) := by ring
    _ ≤ 452 * H * (ce * (16 * ε) + M * (4 * ε) + 4 * ε / q) := by gcongr
    _ = ε * (452 * H * (16 * ce + 4 * M + 4 / q)) := by ring
    _ ≤ ε * B := by gcongr; rw [hB]; linarith
    _ ≤ η / (2 * B) * B := by gcongr; exact min_le_right _ _
    _ = η / 2 := by field_simp
    _ < η := by linarith

end

section

variable {E ν A v n R : ℝ} {F : PlaneFields} {T : ℝ → ℝ} {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}

/-- The density on a circle of the energy that flows to the tip: `U n_x - n·σ·∂u/∂x`, times the radius -/
noncomputable def planeDensity (E ν : ℝ) (F : PlaneFields) (r θ : ℝ) : ℝ :=
  (F.energy E ν (r * cos θ, r * sin θ) * cos θ
    - (F.σxx (r * cos θ, r * sin θ) * cos θ + F.σxy (r * cos θ, r * sin θ) * sin θ) * F.uxx (r * cos θ, r * sin θ)
    - (F.σxy (r * cos θ, r * sin θ) * cos θ + F.σyy (r * cos θ, r * sin θ) * sin θ) * F.uyx (r * cos θ, r * sin θ)) * r

/-- The energy that flows to the tip through the circle of radius `r`, per unit length and width of new crack -/
noncomputable def planeFlux (E ν : ℝ) (F : PlaneFields) (r : ℝ) : ℝ := ∫ θ in (-π)..π, planeDensity E ν F r θ

/-- The weighted mean of the flux over the circles between `r/2` and `r` -/
noncomputable def meanFlux (E ν : ℝ) (F : PlaneFields) (κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ ρ in (0:ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ

theorem polar_link (hr : 0 < r) (hκ : IsWeight κ κ₁ κ₂ H)
    (hi : Integrable (fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p)) :
    (∀ᵐ ρ : ℝ, 0 < ρ → κ (ρ ^ 2 / r ^ 2) ≠ 0 → IntervalIntegrable (planeDensity E ν F ρ) volume (-π) π) ∧
      IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ) volume 0 r ∧
      meanFlux E ν F κ r = ∫ p, 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p := by
  set f : ℝ × ℝ → ℝ := fun p => 2 / r ^ 2 * κ (sq r p) * fluxTerm E ν F p with hf
  have hpp : -π ≤ π := by linarith [pi_pos]
  have form : ∀ ρ θ : ℝ, ρ * f (ρ * cos θ, ρ * sin θ) = 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeDensity E ν F ρ θ := by
    intro ρ θ
    have : sq r (ρ * cos θ, ρ * sin θ) = ρ ^ 2 / r ^ 2 := by
      simp only [sq]; congr 1; nlinarith [sin_sq_add_cos_sq θ]
    simp only [hf, this, fluxTerm, planeDensity]; ring
  have target : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π := rfl
  have hpol : IntegrableOn (fun q : ℝ × ℝ => 2 * q.1 / r ^ 2 * κ (q.1 ^ 2 / r ^ 2) * planeDensity E ν F q.1 q.2)
      (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (s := polarCoord.target)
      (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn f).1 hi.integrableOn
    rw [target] at h1
    refine h1.congr_fun (fun q hq => ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    have hq0 : 0 < q.1 := hq.1
    simp only [det_fderivPolarCoordSymm, smul_eq_mul, abs_of_pos hq0]
    exact form q.1 q.2
  have hprod := hpol
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
  have inner : ∀ ρ : ℝ, ∫ θ in Ioo (-π) π, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeDensity E ν F ρ θ
      = 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ := by
    intro ρ
    rw [integral_const_mul, planeFlux, intervalIntegral.integral_of_le hpp, integral_Ioc_eq_integral_Ioo]
  have hout := hprod.integral_prod_left
  simp only [inner] at hout
  have vanish : ∀ ρ ∈ Ioi r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ = 0 := by
    intro ρ hρ
    have hρ' : r < ρ := hρ
    have : ρ ^ 2 / r ^ 2 ∉ Ioo (1 / 4 : ℝ) 1 := fun h => by
      have := h.2; rw [div_lt_one (by positivity)] at this; nlinarith
    rw [(hκ.zero _ this).1]; ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (ae_restrict_iff' measurableSet_Ioi).1 hprod.prod_right_ae
    filter_upwards [h1] with ρ h2 hρ hk
    have h3 := h2 hρ
    have hc : 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) ≠ 0 := mul_ne_zero (by positivity) hk
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hpp]
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc) _).1 h3
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
    exact IntegrableOn.mono_set hout Ioc_subset_Ioi_self
  · rw [meanFlux, intervalIntegral.integral_of_le hr.le, ← integral_comp_polarCoord_symm f, target]
    have h1 : ∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π, q.1 • f (polarCoord.symm q)
        = ∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π, 2 * q.1 / r ^ 2 * κ (q.1 ^ 2 / r ^ 2) * planeDensity E ν F q.1 q.2 :=
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ => form q.1 q.2
    rw [h1, Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hpol)]
    simp only [inner]
    rw [← Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (IntegrableOn.mono_set hout Ioc_subset_Ioi_self) (IntegrableOn.mono_set hout (Ioi_subset_Ioi hr.le)),
      setIntegral_congr_fun measurableSet_Ioi vanish]
    simp

/-- **Theorem 3a.** The mean of the energy flux over the circles between `r/2` and `r` vanishes with `r`. -/
theorem meanFlux_tendsto_zero (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hκ : IsWeight κ κ₁ κ₂ H) (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) :
    (∀ᶠ r in 𝓝[>] 0, IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ) volume 0 r) ∧
      Tendsto (meanFlux E ν F κ) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · obtain ⟨δ, hδ, hs⟩ := mean_flux_small h hc hκ hE hA hv hn hR one_pos
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr using (polar_link hr.1 hκ (hs r hr).1).2.1
  · rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, hs⟩ := mean_flux_small h hc hκ hE hA hv hn hR hη
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [(polar_link hr.1 hκ (hs r hr).1).2.2, dist_zero_right, norm_eq_abs]
    exact (hs r hr).2

/-- A weight exists: a bump with integral one, positive for `3/8 < s < 7/8`. -/
theorem exists_weight : ∃ κ κ₁ κ₂ H, IsWeight κ κ₁ κ₂ H ∧ (∀ s, 0 ≤ κ s) ∧ ∫ s in (0:ℝ)..1, κ s = 1 ∧
    ∀ s ∈ Ioo (3 / 8 : ℝ) (7 / 8), κ s ≠ 0 := by
  let f : ContDiffBump (5 / 8 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  set κ : ℝ → ℝ := f.normed volume with hκ
  have smooth : ContDiff ℝ 2 κ := f.contDiff_normed
  have d1 : Differentiable ℝ κ := smooth.differentiable (by norm_num)
  have sm1 : ContDiff ℝ 1 (deriv κ) := by
    have : ContDiff ℝ (1 + 1) κ := by simpa [one_add_one_eq_two] using smooth
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have d2 : Differentiable ℝ (deriv κ) := sm1.differentiable (by norm_num)
  have ts : tsupport κ = Metric.closedBall (5 / 8) (1 / 4) := f.tsupport_normed_eq
  have cs : HasCompactSupport κ := f.hasCompactSupport_normed
  obtain ⟨H₁, h1⟩ := cs.exists_bound_of_continuous d1.continuous
  obtain ⟨H₂, h2⟩ := cs.deriv.exists_bound_of_continuous d2.continuous
  have out : ∀ s, s ∉ Ioo (1 / 4 : ℝ) 1 → s ∉ tsupport κ := by
    intro s hs hs'
    rw [ts, Metric.mem_closedBall, Real.dist_eq, abs_le] at hs'
    exact hs ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  have k0 : ∀ s, s ∉ Ioo (1 / 4 : ℝ) 1 → κ s = 0 := fun s hs => image_eq_zero_of_notMem_tsupport (out s hs)
  refine ⟨κ, deriv κ, deriv (deriv κ), max H₁ H₂, ⟨fun s => (d1 s).hasDerivAt, fun s => (d2 s).hasDerivAt, fun s hs =>
    ⟨k0 s hs, ?_⟩, fun s => ⟨(h1 s).trans (le_max_left _ _), (h2 s).trans (le_max_right _ _)⟩⟩,
    f.nonneg_normed, ?_, ?_⟩
  · exact image_eq_zero_of_notMem_tsupport fun h => out s hs (tsupport_deriv_subset h)
  · rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact f.integral_normed
    · intro s hs
      exact k0 s fun h => hs ⟨by linarith [h.1], h.2.le⟩
  · intro s hs
    have : s ∈ Function.support κ := by
      rw [hκ, f.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact this

/-- the mean lies between the bounds of the flux -/
theorem meanFlux_between (hκ : IsWeight κ κ₁ κ₂ H) (h0 : ∀ s, 0 ≤ κ s) (h1 : ∫ s in (0 : ℝ)..1, κ s = 1) (hr : 0 < r)
    (hi : IntervalIntegrable (fun ρ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * planeFlux E ν F ρ) volume 0 r) {a b : ℝ}
    (hab : ∀ ρ ∈ Ioo (r / 2) r, a ≤ planeFlux E ν F ρ ∧ planeFlux E ν F ρ ≤ b) :
    a ≤ meanFlux E ν F κ r ∧ meanFlux E ν F κ r ≤ b := by
  have cκ : Continuous κ := continuous_iff_continuousAt.2 fun s => (hκ.d₁ s).continuousAt
  have cw : Continuous fun ρ : ℝ => 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) := by fun_prop
  have total : ∫ ρ in (0:ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) = 1 := by
    have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := r) (f := fun ρ : ℝ => ρ ^ 2 / r ^ 2)
      (f' := fun ρ => 2 * ρ / r ^ 2) (g := κ) (fun ρ _ => by
        simpa using ((hasDerivAt_id' ρ).pow 2).div_const (r ^ 2)) (by fun_prop) cκ
    simp only [Function.comp] at this
    rw [show (0:ℝ) ^ 2 / r ^ 2 = 0 by simp, div_self (by positivity), h1] at this
    rw [← this]; congr 1; ext ρ; ring
  have point : ∀ ρ ∈ Ioo 0 r, 0 ≤ 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) ∧
      (ρ ∈ Ioo (r / 2) r ∨ 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) = 0) := by
    intro ρ hρ
    refine ⟨mul_nonneg (by have := hρ.1; positivity) (h0 _), ?_⟩
    by_cases hρ2 : r / 2 < ρ
    · exact Or.inl ⟨hρ2, hρ.2⟩
    · right
      have : ρ ^ 2 / r ^ 2 ∉ Ioo (1 / 4 : ℝ) 1 := fun h => by
        have := h.1; rw [lt_div_iff₀ (by positivity)] at this; nlinarith [hρ.1]
      rw [(hκ.zero _ this).1, mul_zero]
  have const : ∀ c : ℝ, ∫ ρ in (0:ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) * c = c := fun c => by
    rw [intervalIntegral.integral_mul_const, total, one_mul]
  constructor
  · rw [← const a]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hr.le ((cw.mul_const a).intervalIntegrable _ _) hi fun ρ hρ => ?_
    obtain ⟨p0, p1 | p1⟩ := point ρ hρ
    · exact mul_le_mul_of_nonneg_left (hab ρ p1).1 p0
    · rw [p1, zero_mul, zero_mul]
  · rw [← const b]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hr.le hi ((cw.mul_const b).intervalIntegrable _ _) fun ρ hρ => ?_
    obtain ⟨p0, p1 | p1⟩ := point ρ hρ
    · exact mul_le_mul_of_nonneg_left (hab ρ p1).2 p0
    · rw [p1, zero_mul, zero_mul]

/-- **Theorem 3b.** If the energy flux has a limit at the tip, the limit is zero. -/
theorem planeFlux_limit_eq_zero (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) {G : ℝ}
    (hG : Tendsto (planeFlux E ν F) (𝓝[>] 0) (𝓝 G)) : G = 0 := by
  obtain ⟨κ, κ₁, κ₂, H, hκ, h0, h1, -⟩ := exists_weight
  obtain ⟨m1, m2⟩ := meanFlux_tendsto_zero h hc hκ hE hA hv hn hR
  refine tendsto_nhds_unique (?_ : Tendsto (meanFlux E ν F κ) (𝓝[>] 0) (𝓝 G)) m2
  rw [Metric.tendsto_nhds] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hG (ε / 2) (by positivity))
  filter_upwards [m1, Ioo_mem_nhdsGT hδ] with r hi hr
  have := meanFlux_between (a := G - ε / 2) (b := G + ε / 2) hκ h0 h1 hr.1 hi fun ρ hρ => by
    have h2 := hs (⟨by linarith [hρ.1, hr.1], hρ.2.trans hr.2⟩ : ρ ∈ Ioo 0 δ)
    simp only [mem_ofPred_eq, Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- **Theorem 3c.** If the energy flux does not increase towards the tip, it vanishes there. -/
theorem planeFlux_tendsto_zero (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R)
    (hm : MonotoneOn (planeFlux E ν F) (Ioo 0 R)) : Tendsto (planeFlux E ν F) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨κ, κ₁, κ₂, H, hκ, h0, h1, -⟩ := exists_weight
  obtain ⟨m1, m2⟩ := meanFlux_tendsto_zero h hc hκ hE hA hv hn hR
  have key : ∀ᶠ r in 𝓝[>] (0:ℝ), planeFlux E ν F (r / 2) ≤ meanFlux E ν F κ r ∧
      meanFlux E ν F κ r ≤ planeFlux E ν F r := by
    filter_upwards [m1, Ioo_mem_nhdsGT hR] with r hi hr
    exact meanFlux_between hκ h0 h1 hr.1 hi fun ρ hρ =>
      ⟨hm ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩ ⟨by linarith [hρ.1, hr.1], hρ.2.trans hr.2⟩ hρ.1.le,
        hm ⟨by linarith [hρ.1, hr.1], hρ.2.trans hr.2⟩ hr hρ.2.le⟩
  have dbl : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have : 0 < r := hr
      simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' m2 (m2.comp dbl) (key.mono fun r hr => hr.2) ?_
  filter_upwards [dbl.eventually key] with r hr
  simpa using hr.1

/-- The flux is a true integral on almost every small circle. -/
theorem planeDensity_integrable (h : IsPlaneEnvelope n R F T) (hc : IsPlaneCrack E ν A v n R F)
    (hE : 0 < E) (hA : 0 ≤ A) (hv : 0 < v) (hn : 3 ≤ n) (hR : 0 < R) :
    ∃ δ > 0, ∀ᵐ ρ : ℝ, ρ ∈ Ioo 0 δ → IntervalIntegrable (planeDensity E ν F ρ) volume (-π) π := by
  obtain ⟨κ, κ₁, κ₂, H, hκ, -, -, h3⟩ := exists_weight
  obtain ⟨δ, hδ, hs⟩ := mean_flux_small h hc hκ hE hA hv hn hR one_pos
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have all : ∀ᵐ ρ : ℝ, ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 δ → 0 < ρ → κ (ρ ^ 2 / (q:ℝ) ^ 2) ≠ 0 →
      IntervalIntegrable (planeDensity E ν F ρ) volume (-π) π := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (q : ℝ) ∈ Ioo 0 δ
    · filter_upwards [(polar_link hq.1 hκ (hs q hq).1).1] with ρ h4 _ using h4
    · exact ae_of_all _ fun ρ h => absurd h hq
  filter_upwards [all] with ρ h4 hρ
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show 11 / 10 * ρ < 3 / 2 * ρ by linarith [hρ.1])
  have q0 : (0:ℝ) < q := by linarith [hρ.1]
  refine h4 q ⟨q0, by linarith [hρ.2]⟩ hρ.1 (h3 _ ⟨?_, ?_⟩)
  · rw [lt_div_iff₀ (by positivity)]; nlinarith [hρ.1]
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [hρ.1]

end

section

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

theorem parallel_envelope : IsPlaneEnvelope 5 1 parallel fun _ => 1 where
  anti := antitoneOn_const
  bound p _ _ := by simp [parallel]
  finite := by simp

theorem parallel_crack : IsPlaneCrack 1 (3 / 10) 1 1 5 1 parallel where
  smooth p _ _ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold parallel; fun_prop)
  equilibrium p _ _ := by simp [parallel]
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
    refine ⟨?_, ?_, ?_⟩
    · convert ix.neg using 1; norm_num
    · convert ix.div_const 2 using 1; norm_num
    · convert hasDerivAt_const x (0:ℝ) using 1; norm_num
  entry := by
    refine ⟨1, fun y _ _ => ?_⟩
    have h0 := sqrt_nonneg (1 ^ 2 - y ^ 2)
    have h1 : √(1 ^ 2 - y ^ 2) ≤ 1 := sqrt_le_one.2 (by nlinarith [sq_nonneg y])
    simp only [parallel, abs_neg, abs_zero, zero_le_one, and_true]
    exact ⟨by rw [abs_of_nonneg h0]; exact h1, by
      rw [abs_of_nonneg (by positivity)]
      generalize √(1 ^ 2 - y ^ 2) = z at h0 h1 ⊢
      linarith⟩
  faces x _ := by simp [parallel]
  ahead x _ := by
    have h1 : Tendsto (fun y : ℝ => y * (x / 2 - 3 / 10) - -y * (x / 2 - 3 / 10)) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun y : ℝ => y * (x / 2 - 3 / 10) - -y * (x / 2 - 3 / 10) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ⟨by simp [parallel], h1⟩
  bounded r _ := by
    refine ⟨2, fun p _ _ hp => ?_⟩
    have hx := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one : |p.1| ≤ 1)
    have hy := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) zero_le_one : |p.2| ≤ 1)
    simp only [parallel]
    refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [abs_mul]
    have h1 : |p.2| ≤ 1 := abs_le.2 hy
    have h2 : |p.1 / 2 - 3 / 10| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc |p.2| * |p.1 / 2 - 3 / 10| ≤ 1 * 1 := by gcongr
      _ ≤ 2 := by norm_num
  integrable r _ := by
    have h1 : parallel.uyx = fun p => p.2 / 2 := funext fun p => (parallel_grad p).2.2.1
    rw [h1]
    have c : Continuous fun p : ℝ × ℝ => p.2 / 2 := by fun_prop
    refine (c.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) 1)).mono_set fun p hp => ?_
    simp only [mem_ofPred_eq] at hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) zero_le_one)
      (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) zero_le_one)
  measurable := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold parallel; fun_prop)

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

/-- **T3b applied.** The flux of the example has a limit. -/
theorem Example.parallel_applied : ∃ G, Tendsto (planeFlux 1 (3 / 10) parallel) (𝓝[>] 0) (𝓝 G) ∧ G = 0 := by
  have h : Tendsto (planeFlux 1 (3 / 10) parallel) (𝓝[>] 0) (𝓝 (π * 0 ^ 2)) := by
    have : Continuous fun r : ℝ => π * r ^ 2 := by fun_prop
    exact ((this.tendsto 0).mono_left nhdsWithin_le_nhds).congr fun r => (parallel_flux r).symm
  exact ⟨_, h, planeFlux_limit_eq_zero parallel_envelope parallel_crack one_pos zero_le_one one_pos (by norm_num)
    one_pos h⟩

/-- **T3c applied.** The flux of the example does not increase towards the tip. -/
theorem Example.parallel_applied_2 : Tendsto (planeFlux 1 (3 / 10) parallel) (𝓝[>] 0) (𝓝 0) :=
  planeFlux_tendsto_zero parallel_envelope parallel_crack one_pos zero_le_one one_pos (by norm_num) one_pos
    fun a ha b _ hab => by
      rw [parallel_flux, parallel_flux]
      have := ha.1
      gcongr

end

end GrowingCrack

