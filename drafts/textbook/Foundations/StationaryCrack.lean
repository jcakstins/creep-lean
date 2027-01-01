module

public import Foundations.PathIntegral

/-!
# Field at a stationary crack

The integral of `C*` on a circle, the exponent of the stress near the tip, and the creep zone that
grows after loading.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Exponent of the field at a stationary tip.** `F r` is the integral over the angle of the
integrand of `C*` on the circle of the radius `r`. If `r F r` has the same value `C` on all small
circles, and if `r ^ ((n + 1) p) F r` tends to a number `I` that is not zero, then
`p = 1 / (n + 1)`. -/
theorem stationaryExponent {C I n p : ℝ} {F : ℝ → ℝ} (hn : 0 < n) (hC : C ≠ 0) (hI : I ≠ 0)
    (path : ∀ᶠ r in 𝓝[>] (0 : ℝ), C = r * F r)
    (order : Tendsto (fun r => r ^ ((n + 1) * p) * F r) (𝓝[>] 0) (𝓝 I)) : p = 1 / (n + 1) := by
  have key : Tendsto (fun r => C * r ^ ((n + 1) * p - 1)) (𝓝[>] 0) (𝓝 I) := by
    refine order.congr' ?_
    filter_upwards [path, self_mem_nhdsWithin] with r h (hr : 0 < r)
    rw [h, rpow_sub_one hr.ne']; field_simp
  rw [eq_div_iff (by linarith), mul_comm]
  rcases lt_trichotomy ((n + 1) * p - 1) 0 with h | h | h
  · exfalso
    have h1 : Tendsto (fun r => C⁻¹ * (C * r ^ ((n + 1) * p - 1))) (𝓝[>] 0) (𝓝 (C⁻¹ * I)) :=
      key.const_mul _
    have h2 : Tendsto (fun r : ℝ => r ^ ((n + 1) * p - 1)) (𝓝[>] 0) (𝓝 (C⁻¹ * I)) := by
      refine h1.congr fun r => ?_
      field_simp
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_neg_nhdsGT_zero h) _ h2
  · linarith
  · exfalso
    have h1 : Tendsto (fun r : ℝ => r ^ ((n + 1) * p - 1)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuousAt_rpow_const 0 ((n + 1) * p - 1) (Or.inr h.le)).tendsto
      rw [zero_rpow h.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := h1.const_mul C
    rw [mul_zero] at h2
    exact hI (tendsto_nhds_unique key h2)

/-- **Integral on a circle.** On the circle of the radius `r` the position is `(r cos θ, r sin θ)`.
The integral of `W dy - T dℓ` with the element of length `dℓ` is `r` times the integral of
`W cos θ - T` over the angle. -/
theorem circle (W : ℝ × ℝ → ℝ) (T : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ θ in -π..π, (W (r * cos θ, r * sin θ) * deriv (fun θ => r * sin θ) θ -
      T θ * √(deriv (fun θ => r * cos θ) θ ^ 2 + deriv (fun θ => r * sin θ) θ ^ 2)) =
    r * ∫ θ in -π..π, (W (r * cos θ, r * sin θ) * cos θ - T θ) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h₁ : deriv (fun θ => r * sin θ) θ = r * cos θ := ((hasDerivAt_sin θ).const_mul r).deriv
  have h₂ : deriv (fun θ => r * cos θ) θ = r * -sin θ := ((hasDerivAt_cos θ).const_mul r).deriv
  have h₃ : √((r * -sin θ) ^ 2 + (r * cos θ) ^ 2) = r := by
    rw [show (r * -sin θ) ^ 2 + (r * cos θ) ^ 2 = r ^ 2 by
      linear_combination r ^ 2 * sin_sq_add_cos_sq θ, sqrt_sq hr.le]
  simp only [h₁, h₂, h₃]; ring

/-- **Definition.** Integrand of `C*` over the angle on the circle of the radius `r`, for the stress
`S` and the velocities `u` in the directions `x`, `y` and `z`: the density times `cos θ` without the
traction times the derivative of the velocity with respect to `x`. -/
def integrand (A n : ℝ) (S : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 3 → ℝ × ℝ → ℝ) (r θ : ℝ) : ℝ :=
  density A n (S (r * cos θ, r * sin θ)) * cos θ -
    ∑ i, (S (r * cos θ, r * sin θ) i 0 * cos θ + S (r * cos θ, r * sin θ) i 1 * sin θ) *
      dx (u i) (r * cos θ, r * sin θ)

/-- **Order of the integral.** If both coordinates are multiplied by `c > 0`, the stress is
multiplied by `c ^ (-p)` and the velocities by `c ^ (1 - n p)`. Then the integral over the
angle on the circle of the radius `r` is `r ^ (-(n + 1) p)` times that on the circle of the
radius 1. -/
theorem orderOfField {A n p : ℝ} {S : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {u : Fin 3 → ℝ × ℝ → ℝ}
    (stress : ∀ c > 0, ∀ q : ℝ × ℝ, S (c * q.1, c * q.2) = c ^ (-p) • S q)
    (velocity : ∀ i, ∀ c > 0, ∀ q : ℝ × ℝ, u i (c * q.1, c * q.2) = c ^ (1 - n * p) * u i q)
    {r : ℝ} (hr : 0 < r) :
    ∫ θ in -π..π, integrand A n S u r θ =
      r ^ (-((n + 1) * p)) * ∫ θ in -π..π, integrand A n S u 1 θ := by
  have hdx : ∀ i, ∀ q : ℝ × ℝ, dx (u i) (r * q.1, r * q.2) = r ^ (-(n * p)) * dx (u i) q := by
    intro i q
    have h1 : (fun q : ℝ × ℝ => u i (r • q)) = fun q => r ^ (1 - n * p) * u i q := by
      funext q; exact velocity i r hr q
    have h2 := fderiv_comp_smul (𝕜 := ℝ) (f := u i) (x := q) r
    have : Invertible (r ^ (1 - n * p)) := invertibleOfNonzero (by positivity)
    rw [h1, show (fun q => r ^ (1 - n * p) * u i q) = r ^ (1 - n * p) • u i from rfl,
      fderiv_const_smul_of_invertible] at h2
    have h3 : r ^ (1 - n * p) * fderiv ℝ (u i) q (1, 0) = r * fderiv ℝ (u i) (r • q) (1, 0) := by
      simpa using congrArg (fun L => L (1, 0)) h2
    have h4 : r ^ (1 - n * p) = r * r ^ (-(n * p)) := by
      rw [sub_eq_add_neg, rpow_add hr, rpow_one]
    rw [h4, mul_assoc] at h3
    have h5 := mul_left_cancel₀ hr.ne' h3
    rw [dx, dx, h5]; rfl
  have hd : ∀ s : Matrix (Fin 3) (Fin 3) ℝ,
      density A n (r ^ (-p) • s) = r ^ (-((n + 1) * p)) * density A n s := by
    intro s
    have e : r ^ (-((n + 1) * p)) = r ^ (-p) * (r ^ (-p)) ^ n := by
      rw [← rpow_mul hr.le, ← rpow_add hr]; congr 1; ring
    rw [density, density, creepRate_smul A n (by positivity), e]
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have e : r ^ (-((n + 1) * p)) = r ^ (-p) * r ^ (-(n * p)) := by
    rw [← rpow_add hr]; congr 1; ring
  have h1 := stress r hr (cos θ, sin θ)
  have h2 := fun i => hdx i (cos θ, sin θ)
  simp only at h1 h2
  simp only [integrand, one_mul, h1, h2, hd]
  rw [mul_sub, ← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e]; simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- **Exponent of a field of powers at a stationary tip.** Stress and velocities are the
powers of `orderOfField`. If `C*`, the radius times the integral over the angle, has the same
value `C ≠ 0` on all small circles, then `p = 1 / (n + 1)`. -/
theorem fieldExponent {A C n p : ℝ} {S : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {u : Fin 3 → ℝ × ℝ → ℝ} (hn : 0 < n) (hC : C ≠ 0)
    (stress : ∀ c > 0, ∀ q : ℝ × ℝ, S (c * q.1, c * q.2) = c ^ (-p) • S q)
    (velocity : ∀ i, ∀ c > 0, ∀ q : ℝ × ℝ, u i (c * q.1, c * q.2) = c ^ (1 - n * p) * u i q)
    (path : ∀ᶠ r in 𝓝[>] (0 : ℝ), C = r * ∫ θ in -π..π, integrand A n S u r θ) :
    p = 1 / (n + 1) := by
  refine stationaryExponent hn hC (I := ∫ θ in -π..π, integrand A n S u 1 θ) ?_ path ?_
  · intro h
    obtain ⟨r, h1, hr⟩ := (path.and self_mem_nhdsWithin).exists
    rw [orderOfField stress velocity hr, h] at h1
    exact hC (by simpa using h1)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [orderOfField stress velocity hr, ← mul_assoc, ← rpow_add hr, add_neg_cancel, rpow_zero,
      one_mul]

/-- **Product of stress and creep rate.** If the stress is `h r ^ (-p)`, the creep rate
`g r ^ (-n p)` and `p = 1 / (n + 1)`, their product is `h g / r`. -/
theorem productOfPowers {g h n p r : ℝ} (hn : 0 < n) (hr : 0 < r) (hp : p = 1 / (n + 1)) :
    h * r ^ (-p) * (g * r ^ (-(n * p))) = h * g / r := by
  have e : -p + -(n * p) = -1 := by rw [hp]; field_simp; ring
  rw [show h * r ^ (-p) * (g * r ^ (-(n * p))) = h * g * (r ^ (-p) * r ^ (-(n * p))) by ring,
    ← rpow_add hr, e, rpow_neg_one]; rfl

/-- **Stress from the product.** If stress `s` and creep rate `A s ^ n` have the product `c / r`,
the stress is `(c / (A r)) ^ (1 / (n + 1))`. -/
theorem stationaryStress {A c n r s : ℝ} (hA : 0 < A) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (product : s * (A * s ^ n) = c / r) : s = (c / (A * r)) ^ (1 / (n + 1)) := by
  have h : s ^ (n + 1) = c / (A * r) := by
    rw [rpow_add_one hs.ne', eq_div_iff (by positivity)]
    rw [eq_div_iff hr.ne'] at product; linarith
  rw [← h, ← rpow_mul hs.le, mul_one_div_cancel (by linarith), rpow_one]

/-- **Distance and stress.** If the stress is `h r ^ (-p)` and the distance is divided by `q`,
the stress is multiplied by `q ^ p`. -/
theorem nearer {h p q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    h * (r / q) ^ (-p) = q ^ p * (h * r ^ (-p)) := by
  rw [div_rpow hr.le hq.le, rpow_neg hq.le]; field_simp

/-- **Creep power inside a circle.** The function `r ^ (1 - (n + 1) p)` is integrable between 0
and `R` if and only if `(n + 1) p < 2`. -/
theorem finitePower {n p R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => r ^ (1 - (n + 1) * p)) (Ioo 0 R) ↔ (n + 1) * p < 2 := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR]; constructor <;> intro h <;> linarith

/-- For `p = 1 / (n + 1)` the creep power is finite for every `n > 0`, for `p = 1 / (n - 1)` and
`n > 1` if and only if `n > 3`. -/
theorem finitePowerCases {n R : ℝ} (hR : 0 < R) (hn : 1 < n) :
    IntegrableOn (fun r : ℝ => r ^ (1 - (n + 1) * (1 / (n + 1)))) (Ioo 0 R) ∧
    (IntegrableOn (fun r : ℝ => r ^ (1 - (n + 1) * (1 / (n - 1)))) (Ioo 0 R) ↔ 3 < n) := by
  have h1 : 0 < n - 1 := by linarith
  constructor
  · rw [finitePower hR, mul_one_div_cancel (by linarith)]; norm_num
  · rw [finitePower hR, mul_one_div, div_lt_iff₀ h1]; constructor <;> intro h <;> linarith

/-- **Size of the creep zone.** At the distance `r` ahead of the tip the elastic field has the
stress `K / √(2 π r)`. If the creep strain `A s ^ n t` at this stress equals the elastic strain
`s / E`, then `r = K² / (2 π) (E A t) ^ (2 / (n - 1))`. -/
theorem creepZone {A E K n r s t : ℝ} (hA : 0 < A) (hE : 0 < E) (hK : 0 < K) (hn : 1 < n)
    (hr : 0 < r) (ht : 0 < t) (elastic : s = K / √(2 * π * r)) (equal : A * s ^ n * t = s / E) :
    s = (E * A * t) ^ (-(1 / (n - 1))) ∧ r = K ^ 2 / (2 * π) * (E * A * t) ^ (2 / (n - 1)) := by
  have hpi := pi_pos
  have hs : 0 < s := by rw [elastic]; positivity
  have h1 : 0 < n - 1 := by linarith
  have hx : 0 < E * A * t := by positivity
  have h : s ^ (n - 1) = (E * A * t)⁻¹ := by
    rw [rpow_sub_one hs.ne']; field_simp; rw [eq_div_iff hE.ne'] at equal; linarith
  have e : s = (E * A * t) ^ (-(1 / (n - 1))) := by
    rw [rpow_neg hx.le, ← inv_rpow hx.le, ← h, ← rpow_mul hs.le, mul_one_div_cancel h1.ne',
      rpow_one]
  refine ⟨e, ?_⟩
  have h2 : (E * A * t) ^ (2 / (n - 1)) = (s ^ 2)⁻¹ := by
    rw [e, ← rpow_natCast, ← rpow_mul hx.le, ← rpow_neg hx.le]; congr 1; push_cast; ring
  have h3 : s ^ 2 * (2 * π * r) = K ^ 2 := by
    rw [elastic, div_pow, sq_sqrt (by positivity)]; field_simp
  rw [h2, ← h3]; field_simp

/-- **Distance of equal stress.** At the distance `r` the elastic stress `K / √(2 π r)` equals
the stress `(C / (A I r)) ^ (1 / (n + 1))` with the amplitude `C = K² / ((n + 1) E' t)`. Then
`r` is `((n + 1) I E' / (2 π E)) ^ (2 / (n - 1))` times the distance of equal strains. -/
theorem creepZoneStress {A E E' I K n r t : ℝ} (hA : 0 < A) (hE : 0 < E) (hE' : 0 < E')
    (hI : 0 < I) (hK : 0 < K) (hn : 1 < n) (hr : 0 < r) (ht : 0 < t)
    (equal : K / √(2 * π * r) =
      (K ^ 2 / ((n + 1) * E' * t) / (A * I * r)) ^ (1 / (n + 1))) :
    r = ((n + 1) * I * E' / (2 * π * E)) ^ (2 / (n - 1)) *
      (K ^ 2 / (2 * π) * (E * A * t) ^ (2 / (n - 1))) := by
  have hpi := pi_pos
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n + 1 := by linarith
  have l := congrArg log equal
  rw [log_div hK.ne' (by positivity), log_sqrt (by positivity), log_mul (by positivity) hr.ne',
    log_rpow (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_pow, log_mul (by positivity) ht.ne',
    log_mul h2.ne' hE'.ne', log_mul (by positivity) hr.ne', log_mul hA.ne' hI.ne'] at l
  refine log_injOn_pos (mem_Ioi.2 hr) (mem_Ioi.2 (by positivity)) ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_pow, log_mul (by positivity) hE'.ne',
    log_mul h2.ne' hI.ne', log_mul (by positivity) hE.ne', log_mul (by positivity) ht.ne',
    log_mul hE.ne' hA.ne']
  push_cast at l ⊢
  field_simp at l ⊢
  linarith

/-- **Transition time.** Let `K` not be zero. The amplitude `K² / ((n + 1) E' t)` equals `C*`
at the positive time `K² / ((n + 1) E' C*)` and at no other positive time. -/
theorem transitionTime {C E K n : ℝ} (hC : 0 < C) (hE : 0 < E) (hK : K ≠ 0) (hn : 0 < n) :
    0 < K ^ 2 / ((n + 1) * E * C) ∧
    ∀ t > 0, K ^ 2 / ((n + 1) * E * t) = C ↔ t = K ^ 2 / ((n + 1) * E * C) := by
  refine ⟨by positivity, fun t ht => ?_⟩
  rw [div_eq_iff (by positivity), eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

end Foundations
