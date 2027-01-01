module

public import Mathlib

/-!
# Envelope of the stress and steady creep

These are the conditions of T1 and T2 for anti-plane shear. The plane is `ℂ`, the tip lies at the
origin and the crack on `y = 0`, `x < 0`. A stress `(τ_xz, τ_yz)` or a strain `(γ_xz, γ_yz)` is one
complex number. `stress_le` and `IsEnvelope.small` say how finite dissipation limits the stress near
the tip.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {A v n R : ℝ} {τ c : ℂ → ℂ} {T : ℝ → ℝ}

/-- **Envelope of finite dissipation.** Within the distance `R` of the tip the stress is nowhere
above `T(r)`, which does not increase with the distance `r`, and the integral of `T^(n+1)·r` is
finite. For `A > 0` this integral times `2π·A` is the creep dissipation that belongs to `T`. -/
structure IsEnvelope (n R : ℝ) (τ : ℂ → ℂ) (T : ℝ → ℝ) : Prop where
  /-- The envelope does not increase with the distance from the tip. -/
  anti : AntitoneOn T (Ioc 0 R)
  /-- The stress off the line `y = 0` is at most the envelope at the same distance. -/
  bound : ∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ R → ‖τ z‖ ≤ T ‖z‖
  /-- The dissipation that belongs to the envelope is finite. -/
  finite : IntervalIntegrable (fun r => T r ^ (n + 1) * r) volume 0 R

/-- **Steady power-law creep.** The field moves with the tip, so the rate of a quantity at a
material point is `-v·∂/∂x`, and `ċ = A·|τ|^(n-1)·τ` reads `∂c/∂x = -(A/v)·|τ|^(n-1)·τ` (`flow`).
The creep strain with which the material enters the disc of radius `R` ahead of the tip is bounded
(`entry`). -/
structure IsSteadyCreep (A v n R : ℝ) (τ c : ℂ → ℂ) : Prop where
  /-- The creep law along the lines `y = const ≠ 0` inside the disc. -/
  flow : ∀ x y : ℝ, y ≠ 0 → x ^ 2 + y ^ 2 ≤ R ^ 2 →
    HasDerivAt (fun s : ℝ => c ⟨s, y⟩) (-((A / v * ‖τ ⟨x, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, y⟩)) x
  /-- One bound holds for the creep strain at all points of entry. -/
  entry : ∃ c₀ : ℝ, ∀ y : ℝ, y ≠ 0 → |y| ≤ R → ‖c ⟨√(R ^ 2 - y ^ 2), y⟩‖ ≤ c₀

theorem IsEnvelope.nonneg (h : IsEnvelope n R τ T) {r : ℝ} (hr : r ∈ Ioc 0 R) : 0 ≤ T r := by
  have e : ‖(⟨0, r⟩ : ℂ)‖ = r := by
    rw [Complex.norm_def, Complex.normSq_mk]
    simp [sqrt_mul_self hr.1.le]
  have := h.bound ⟨0, r⟩ hr.1.ne' (e.trans_le hr.2)
  rw [e] at this
  exact (norm_nonneg _).trans this

/-- Step 1 of T1: the value of the envelope at `r`, from its integral up to `r`. -/
theorem stress_le (hT : AntitoneOn T (Ioc 0 R)) (h0 : ∀ r ∈ Ioc 0 R, 0 ≤ T r) (hn : 0 < n + 1)
    (hi : IntervalIntegrable (fun s => T s ^ (n + 1) * s) volume 0 R) {r : ℝ} (hr : r ∈ Ioc 0 R) :
    T r ^ (n + 1) * r ^ 2 ≤ 4 * ∫ s in (0 : ℝ)..r, T s ^ (n + 1) * s := by
  have hr0 := hr.1
  have sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ R →
      IntervalIntegrable (fun s => T s ^ (n + 1) * s) volume a b := fun ha hab hb =>
    hi.mono_set <| by
      rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
      exact Icc_subset_Icc ha hb
  -- between `r/2` and `r` the integrand is at least its value at `r`, with `r/2` for the distance
  have outer : ∫ _ in (r / 2)..r, T r ^ (n + 1) * (r / 2) ≤
      ∫ s in (r / 2)..r, T s ^ (n + 1) * s := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (sub (by linarith) (by linarith) hr.2) fun s hs => ?_
    have hs0 : 0 < s := by linarith [hs.1]
    have hsR : s ∈ Ioc 0 R := ⟨hs0, hs.2.trans hr.2⟩
    have := h0 r hr
    have := h0 s hsR
    have := hT hsR hr hs.2
    gcongr
    exact hs.1
  have inner : 0 ≤ ∫ s in (0 : ℝ)..(r / 2), T s ^ (n + 1) * s :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs => by
      rcases hs.1.eq_or_lt with h | h
      · simp [← h]
      · exact mul_nonneg (rpow_nonneg (h0 s ⟨h, by linarith [hs.2, hr.2]⟩) _) h.le
  have sum := intervalIntegral.integral_add_adjacent_intervals
    (sub le_rfl (by linarith : (0 : ℝ) ≤ r / 2) (by linarith [hr.2]))
    (sub (by linarith) (by linarith : r / 2 ≤ r) hr.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at outer
  nlinarith

/-- A function `T` that does not increase with the distance, with a finite integral of `T^(n+1)·r`,
is below any multiple of `r^(-2/(n+1))` near the tip. -/
theorem small_of_finite (hT : AntitoneOn T (Ioc 0 R)) (h0 : ∀ r ∈ Ioc 0 R, 0 ≤ T r)
    (hi : IntervalIntegrable (fun r => T r ^ (n + 1) * r) volume 0 R) (hn : 1 < n) (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 δ, T r ≤ ε * r ^ (-(2 / (n + 1))) := by
  have hn1 : 0 < n + 1 := by linarith
  -- the integral up to `r` vanishes with `r`
  have hcont : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, T s ^ (n + 1) * s) (Icc 0 R) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun r => T r ^ (n + 1) * r) (a := 0) (b := R) (by
        rw [uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 hi)
    rwa [uIcc_of_le hR.le] at this
  have hlim := (hcont 0 (left_mem_Icc.2 hR.le)).tendsto
  simp only [intervalIntegral.integral_same] at hlim
  have hev : ∀ᶠ r in 𝓝[Icc 0 R] (0 : ℝ),
      (∫ s in (0 : ℝ)..r, T s ^ (n + 1) * s) < ε ^ (n + 1) / 4 :=
    hlim.eventually_lt_const (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min (δ / 2) R, ⟨by positivity, min_le_right _ _⟩, fun r hr => ?_⟩
  have hr0 : 0 < r := hr.1
  have hrR : r ≤ R := hr.2.trans (min_le_right _ _)
  have hrδ : r < δ := by linarith [hr.2.trans (min_le_left _ _)]
  have hF : (∫ s in (0 : ℝ)..r, T s ^ (n + 1) * s) < ε ^ (n + 1) / 4 :=
    hball ⟨by simpa [abs_of_pos hr0] using hrδ, hr0.le, hrR⟩
  have h1 : T r ^ (n + 1) * r ^ 2 ≤ ε ^ (n + 1) := by
    linarith [stress_le hT h0 hn1 hi ⟨hr0, hrR⟩]
  have h2 : T r ^ (n + 1) ≤ (ε * r ^ (-(2 / (n + 1)))) ^ (n + 1) := by
    rw [mul_rpow hε.le (rpow_nonneg hr0.le _), ← rpow_mul hr0.le,
      show -(2 / (n + 1)) * (n + 1) = -2 by field_simp, rpow_neg hr0.le, rpow_two,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h1
  exact (rpow_le_rpow_iff (h0 r ⟨hr0, hrR⟩) (by positivity) hn1).1 h2

/-- The condition of finite dissipation keeps the envelope below any multiple of `r^(-2/(n+1))` near
the tip. -/
theorem IsEnvelope.small (h : IsEnvelope n R τ T) (hn : 1 < n) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioc 0 R, ∀ r ∈ Ioc 0 δ, T r ≤ ε * r ^ (-(2 / (n + 1))) :=
  small_of_finite h.anti (fun _ => h.nonneg) h.finite hn hR hε

end GrowingCrack
