module

public import CrackTipEnergy.Flux

/-!
# The proof of T1 with its constants

The draft proves T1 with limits. Here are the same steps with numbers: when a power of the distance
has finite dissipation (`dissipation_iff`), the bound of the flux at a radius (`flux_le`), where the
proof needs `n ≥ 3` (`flux_le_of_three_le`), and the powers that it uses (`powers`, `ratio_power`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

variable {n R G : ℝ} {τ c : ℂ → ℂ}

/-- Condition 3 for a stress that is a power of the distance: `k·r^(-s)` has finite dissipation
exactly for `s < 2/(n+1)`. -/
theorem dissipation_iff {k s : ℝ} (hk : 0 < k) (hn : 0 < n + 1) (hR : 0 < R) :
    IntervalIntegrable (fun r => (k * r ^ (-s)) ^ (n + 1) * r) volume 0 R ↔ s < 2 / (n + 1) := by
  have e : ∀ r ∈ Ioo 0 R, (k * r ^ (-s)) ^ (n + 1) * r = k ^ (n + 1) * r ^ (1 - (n + 1) * s) := by
    intro r hr
    rw [mul_rpow hk.le (rpow_nonneg hr.1.le _), ← rpow_mul hr.1.le, mul_assoc,
      ← rpow_add_one hr.1.ne']
    ring_nf
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le,
    integrableOn_congr_fun e measurableSet_Ioo]
  have : IntegrableOn (fun r : ℝ => k ^ (n + 1) * r ^ (1 - (n + 1) * s)) (Ioo 0 R) ↔
      IntegrableOn (fun r : ℝ => r ^ (1 - (n + 1) * s)) (Ioo 0 R) :=
    integrable_const_mul_iff (isUnit_iff_ne_zero.2 (rpow_pos_of_pos hk _).ne') _
  rw [this, intervalIntegral.integrableOn_Ioo_rpow_iff hR, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

/-- The elastic field of a crack, `k·r^(-1/2)`, has finite dissipation exactly for `n < 3`. -/
theorem dissipation_crack_iff {k : ℝ} (hk : 0 < k) (hn : 0 < n + 1) (hR : 0 < R) :
    IntervalIntegrable (fun r => (k * r ^ (-(1 / 2) : ℝ)) ^ (n + 1) * r) volume 0 R ↔ n < 3 := by
  rw [dissipation_iff hk hn hR, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

/-- Steps 5 and 6: **bound of the flux with its constants.** On a circle of radius `r ≤ 1` let the
stress be at most `t ≤ ε·r^(-p)`, `p = 2/(n+1)`, and the creep strain at most `M + |y|^(p-1)`. Then
`|Φ(r)| ≤ ε·(2πM + π(n+1)) + 3π/G·r·t²`. This holds for every `n > 1`. -/
theorem flux_le {r t ε M : ℝ} (hG : 0 < G) (hn : 1 < n) (hr0 : 0 < r) (hr1 : r ≤ 1) (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (ht : t ≤ ε * r ^ (-(2 / (n + 1))))
    (hτ : ∀ θ ∈ Ioc (-π) π, sin θ ≠ 0 → ‖τ (point r θ)‖ ≤ t)
    (hc : ∀ θ ∈ Ioc (-π) π, sin θ ≠ 0 → ‖c (point r θ)‖ ≤ M + |r * sin θ| ^ (2 / (n + 1) - 1)) :
    |energyFlux G τ c r| ≤ ε * (2 * π * M + π * (n + 1)) + 3 * π / G * (r * t ^ 2) := by
  have hn1 : 0 < n + 1 := by linarith
  have hπ := pi_pos
  set p := 2 / (n + 1) with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    rw [hp, div_lt_one hn1]
    linarith
  obtain ⟨hJi, hJ⟩ := sine_integral_le hp0 hp1.le
  have hJ' : 2 * π / p = π * (n + 1) := by
    rw [hp]
    field_simp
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
    have e1 : r ^ (-p) * r ≤ 1 := by
      rw [← rpow_add_one hr0.ne']
      exact rpow_le_one hr0.le hr1 (by linarith)
    have e2 : r ^ (-p) * r ^ (p - 1) * r = 1 := by
      rw [← rpow_add hr0, ← rpow_add_one hr0.ne']
      ring_nf
      exact rpow_zero r
    have c1 : ‖w‖ * ‖d‖ * r ≤ ε * M + ε * |sin θ| ^ (p - 1) := by
      calc ‖w‖ * ‖d‖ * r ≤ (ε * r ^ (-p)) * (M + r ^ (p - 1) * |sin θ| ^ (p - 1)) * r := by
            gcongr
            exact b1.trans ht
        _ = ε * M * (r ^ (-p) * r) + ε * |sin θ| ^ (p - 1) * (r ^ (-p) * r ^ (p - 1) * r) := by ring
        _ ≤ ε * M * 1 + ε * |sin θ| ^ (p - 1) * 1 := by
            rw [e2]
            gcongr
        _ = _ := by ring
    calc ‖fluxDensity G τ c r θ‖ ≤ (3 / (2 * G) * ‖w‖ ^ 2 + ‖w‖ * ‖d‖) * r :=
          abs_fluxDensity_le hG hr0.le θ
      _ = 3 / (2 * G) * (r * ‖w‖ ^ 2) + ‖w‖ * ‖d‖ * r := by ring
      _ ≤ 3 / (2 * G) * (r * t ^ 2) + (ε * M + ε * |sin θ| ^ (p - 1)) := by gcongr
  have h := intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb hgi
  rw [energyFlux, ← norm_eq_abs]
  refine h.trans ?_
  rw [hg, intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_const.add (hJi.const_mul ε)),
    intervalIntegral.integral_add intervalIntegrable_const (hJi.const_mul ε),
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, smul_eq_mul, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left hJ hε
  have e3 : (π - -π) * (3 / (2 * G) * (r * t ^ 2)) = 3 * π / G * (r * t ^ 2) := by
    field_simp
    ring
  rw [e3]
  linarith

/-- Step 6, **the only use of `n ≥ 3`**: then `r·t² ≤ ε²`, so that
`|Φ(r)| ≤ ε·(2πM + π(n+1)) + 3π/G·ε²`. -/
theorem flux_le_of_three_le {r ε M : ℝ} (hG : 0 < G) (hn : 3 ≤ n) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hτ : ∀ θ ∈ Ioc (-π) π, sin θ ≠ 0 → ‖τ (point r θ)‖ ≤ ε * r ^ (-(2 / (n + 1))))
    (hc : ∀ θ ∈ Ioc (-π) π, sin θ ≠ 0 → ‖c (point r θ)‖ ≤ M + |r * sin θ| ^ (2 / (n + 1) - 1)) :
    |energyFlux G τ c r| ≤ ε * (2 * π * M + π * (n + 1)) + 3 * π / G * ε ^ 2 := by
  refine (flux_le hG (by linarith) hr0 hr1 hε hM le_rfl hτ hc).trans ?_
  have hn1 : 0 < n + 1 := by linarith
  have h : r * (ε * r ^ (-(2 / (n + 1)))) ^ 2 ≤ ε ^ 2 := by
    have e : r * (ε * r ^ (-(2 / (n + 1)))) ^ 2 = ε ^ 2 * r ^ ((n - 3) / (n + 1)) := by
      rw [mul_pow, ← rpow_natCast (r ^ (-(2 / (n + 1)))) 2, ← rpow_mul hr0.le,
        show r * (ε ^ 2 * r ^ (-(2 / (n + 1)) * ((2 : ℕ) : ℝ))) =
            ε ^ 2 * (r ^ (-(2 / (n + 1)) * ((2 : ℕ) : ℝ)) * r) by ring,
        ← rpow_add_one hr0.ne']
      congr 2
      push_cast
      field_simp
      ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity)
      (rpow_le_one hr0.le hr1 (div_nonneg (by linarith) hn1.le))
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 3 * π / G)
  linarith

/-- The powers of T1: `p = 2/(n+1)` and `q = n·p`. -/
theorem powers (hn : 1 < n) : n * (2 / (n + 1)) - 1 = 1 - 2 / (n + 1) ∧ 1 < n * (2 / (n + 1)) ∧
    n * (2 / (n + 1)) < 2 ∧ 2 / (n + 1) < 1 ∧ 1 - 2 * (2 / (n + 1)) = (n - 3) / (n + 1) := by
  have h : 0 < n + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · rw [← mul_div_assoc, lt_div_iff₀ h]
    linarith
  · rw [← mul_div_assoc, div_lt_iff₀ h]
    linarith
  · rw [div_lt_iff₀ h]
    linarith
  · field_simp
    ring

/-- The power of the ratio of creep strain to elastic strain: at the limit `s = p` of condition 3,
and for the elastic field of a crack, `s = 1/2`. -/
theorem ratio_power (hn : n + 1 ≠ 0) :
    1 - (n - 1) * (2 / (n + 1)) = (3 - n) / (n + 1) ∧ 1 - (n - 1) * (1 / 2) = (3 - n) / 2 := by
  constructor
  · field_simp
    ring
  · ring

/-- The power of the flux that belongs to the stress `r^(-1/(n-1))`. -/
theorem flux_power (hn : n ≠ 1) : 1 - 2 * (1 / (n - 1)) = (n - 3) / (n - 1) := by
  have : n - 1 ≠ 0 := sub_ne_zero.2 hn
  field_simp
  ring

end CrackTipNotes
