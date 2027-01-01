module

public import CrackTipEnergy.Flux
public import CrackTipEnergy.ElasticField

/-!
# A stress that is a power of the distance

The field `powerField` has the stress `k·r^(-s)` and the directions of the elastic field of a crack.
`frontCreep` is the creep strain that it leaves behind. The energy flux has an elastic part, which
is `K²/(2G)` for the elastic field itself (`crack_flux`), and a creep part with the constant
`creepConstant` (`power_flux`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

variable {A v n R G : ℝ} {τ : ℂ → ℂ}

/-- **The field of the worked example**: `τ = k·r^(-s)·(-sin(θ/2), cos(θ/2))`. -/
noncomputable def powerField (k s : ℝ) (z : ℂ) : ℂ := (k * ‖z‖ ^ (-s) : ℝ) • crackAngle z

theorem norm_powerField {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (z : ℂ) :
    ‖powerField k s z‖ = k * ‖z‖ ^ (-s) := by
  rw [powerField, norm_smul, norm_crackAngle, mul_one, norm_eq_abs, abs_of_nonneg (by positivity)]

theorem powerField_continuous (k s : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ => powerField k s ⟨x, y⟩ := by
  refine Continuous.smul (continuous_const.mul
    ((line_continuous y).norm.rpow_const fun x => Or.inl ?_)) (crackAngle_continuous hy)
  exact norm_ne_zero_iff.2 (line_ne_zero hy x)

theorem powerField_measurable (k s : ℝ) : Measurable (powerField k s) :=
  Measurable.smul (f := fun z : ℂ => k * ‖z‖ ^ (-s)) (by fun_prop) crackAngle_measurable

theorem powerField_point (k s : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    powerField k s (point r θ) = ⟨-(k * r ^ (-s)) * sin (θ / 2), k * r ^ (-s) * cos (θ / 2)⟩ := by
  rw [powerField, crackAngle, arg_point hr hθ, norm_point hr.le]
  apply Complex.ext <;> simp

/-- The traction on the circle is `k·r^(-s)·sin(θ/2)`. -/
theorem traction (k s : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-π) π) :
    (powerField k s (point r θ)).re * cos θ + (powerField k s (point r θ)).im * sin θ
      = k * r ^ (-s) * sin (θ / 2) := by
  have h1 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    have := cos_two_mul (θ / 2)
    rwa [mul_div_cancel₀ θ two_ne_zero] at this
  have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    have := sin_two_mul (θ / 2)
    rwa [mul_div_cancel₀ θ two_ne_zero] at this
  rw [powerField_point k s hr hθ]
  dsimp only
  rw [h1, h2]
  ring

/-- The elastic part of the flux per unit angle does not depend on the angle. -/
theorem elastic_density {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (hG : 0 < G) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioc (-π) π) :
    fluxDensity G (powerField k s) 0 r θ = k ^ 2 / (2 * G) * r ^ (1 - 2 * s) := by
  have h1 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have := cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at this
    nlinarith [sin_sq_add_cos_sq (θ / 2)]
  have e : (r ^ (-s)) ^ 2 * r = r ^ (1 - 2 * s) := by
    rw [← rpow_natCast, ← rpow_mul hr.le, ← rpow_add_one hr.ne']
    congr 1
    push_cast
    ring
  rw [fluxDensity, traction k s hr hθ, norm_powerField hk, norm_point hr.le,
    powerField_point k s hr hθ, h1, ← e]
  simp only [Pi.zero_apply, Complex.zero_re, add_zero]
  field_simp
  ring

/-- **Elastic part of the flux**: `π·k²/G·r^(1-2s)` on every circle. -/
theorem elastic_flux {k : ℝ} (hk : 0 ≤ k) (s : ℝ) (hG : 0 < G) {r : ℝ} (hr : 0 < r) :
    energyFlux G (powerField k s) 0 r = π * k ^ 2 / G * r ^ (1 - 2 * s) := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  rw [energyFlux, intervalIntegral.integral_congr_ae
    (g := fun _ => k ^ 2 / (2 * G) * r ^ (1 - 2 * s))
    (Eventually.of_forall fun θ hθ => elastic_density hk s hG hr (by rwa [uIoc_of_le hπ] at hθ)),
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

/-- **The elastic field of a crack** with the stress intensity factor `K` has the flux `K²/(2G)` on
every circle. -/
theorem crack_flux {K : ℝ} (hK : 0 ≤ K) (hG : 0 < G) {r : ℝ} (hr : 0 < r) :
    energyFlux G (powerField (K / √(2 * π)) (1 / 2)) 0 r = K ^ 2 / (2 * G) := by
  rw [elastic_flux (by positivity) _ hG hr, div_pow, sq_sqrt (by positivity)]
  norm_num
  field_simp

/-- The creep strain that a stress field leaves behind, if it extends ahead of the tip without an
end. -/
noncomputable def frontCreep (A v n : ℝ) (τ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (A / v : ℝ) • ∫ x in Ioi z.re, (‖τ ⟨x, z.im⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, z.im⟩

/-- The creep strain at the distance 1 from the tip for `A·k^n/v = 1`, with `q = n·s`. -/
noncomputable def unitCreep (q θ : ℝ) : ℂ :=
  ∫ x in Ioi (cos θ), (√(x ^ 2 + sin θ ^ 2) ^ (-q) : ℝ) • crackAngle ⟨x, sin θ⟩

/-- The constant of the creep part of the flux, `∫ sin(θ/2)·∫ ρ^(-q)·sin(φ/2)`, with `φ` the angle
of the point `(x, sin θ)` and `ρ` its distance from the tip. -/
noncomputable def creepConstant (q : ℝ) : ℝ :=
  ∫ θ in (-π)..π, sin (θ / 2) * ∫ x in Ioi (cos θ),
    √(x ^ 2 + sin θ ^ 2) ^ (-q) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2)

theorem rate_powerField {k s : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ≠ 0) :
    (‖powerField k s z‖ ^ (n - 1) : ℝ) • powerField k s z =
      (k ^ n * ‖z‖ ^ (-(n * s)) : ℝ) • crackAngle z := by
  have h0 := norm_pos_iff.2 hz
  have h1 : 0 < k * ‖z‖ ^ (-s) := by positivity
  rw [norm_powerField hk.le, powerField, smul_smul, ← rpow_add_one h1.ne', sub_add_cancel,
    mul_rpow hk.le (by positivity), ← rpow_mul h0.le]
  ring_nf

theorem rate_integrable {k s : ℝ} (hk : 0 < k) (hq : 1 < n * s) {y : ℝ} (hy : y ≠ 0) :
    Integrable fun x : ℝ => (‖powerField k s ⟨x, y⟩‖ ^ (n - 1) : ℝ) • powerField k s ⟨x, y⟩ := by
  have hm : Continuous fun x : ℝ =>
      (k ^ n * ‖(⟨x, y⟩ : ℂ)‖ ^ (-(n * s)) : ℝ) • crackAngle ⟨x, y⟩ :=
    powerField_continuous (k ^ n) (n * s) hy
  simp only [rate_powerField hk (line_ne_zero hy _)]
  refine ((line_integral hq hy).1.const_mul (k ^ n * 2 ^ (n * s))).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_smul, norm_crackAngle, mul_one, norm_eq_abs, abs_of_nonneg (by positivity), norm_line,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (rate_le (by linarith) x hy) (by positivity)

/-- The creep strain `frontCreep` follows the creep law on each line along which the stress is
continuous and the creep rate has a finite integral. -/
theorem frontCreep_flow (hn : 1 ≤ n) {y : ℝ} (hc : Continuous fun x : ℝ => τ ⟨x, y⟩)
    (hi : Integrable fun x : ℝ => (‖τ ⟨x, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, y⟩) (x : ℝ) :
    HasDerivAt (fun t : ℝ => frontCreep A v n τ ⟨t, y⟩)
      (-((A / v * ‖τ ⟨x, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, y⟩)) x := by
  set f : ℝ → ℂ := fun x => (‖τ ⟨x, y⟩‖ ^ (n - 1) : ℝ) • τ ⟨x, y⟩ with hf
  have hfc : Continuous f := (hc.norm.rpow_const fun _ => Or.inr (by linarith)).smul hc
  have e : (fun t : ℝ => frontCreep A v n τ ⟨t, y⟩)
      = fun t => (A / v : ℝ) • ((∫ u in Ioi (0 : ℝ), f u) - ∫ u in (0 : ℝ)..t, f u) := by
    funext t
    rw [frontCreep, ← intervalIntegral.integral_interval_add_Ioi
      (hi.integrableOn (s := Ioi (0 : ℝ))) (hi.integrableOn (s := Ioi t)), add_sub_cancel_left]
  rw [e]
  have := ((intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable 0 x)
    (hfc.stronglyMeasurableAtFilter _ _) hfc.continuousAt).const_sub
    (∫ u in Ioi (0 : ℝ), f u)).const_smul (A / v)
  rwa [smul_neg, smul_smul] at this

/-- The creep strain of the field enters every disc around the tip with a bounded value, and follows
the creep law: conditions 1 and 2 of T1. -/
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

theorem crackAngle_scale {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    crackAngle ⟨r * x, r * y⟩ = crackAngle ⟨x, y⟩ := by
  rw [crackAngle, crackAngle, scale_point, Complex.arg_ofReal_mul hr]

/-- **Scaling of the creep strain**: in a fixed direction it changes with the distance like
`r^(1-ns)`. -/
theorem creep_scaling {k s : ℝ} (hk : 0 < k) {r θ : ℝ} (hr : 0 < r) (hs : sin θ ≠ 0) :
    frontCreep A v n (powerField k s) (point r θ)
      = (A / v * k ^ n * r ^ (1 - n * s) : ℝ) • unitCreep (n * s) θ := by
  have h1 := integral_comp_mul_left_Ioi'
    (fun x : ℝ => (‖powerField k s ⟨x, r * sin θ⟩‖ ^ (n - 1) : ℝ) • powerField k s ⟨x, r * sin θ⟩)
    (cos θ) hr
  have h2 : ∀ x : ℝ, (‖powerField k s ⟨r * x, r * sin θ⟩‖ ^ (n - 1) : ℝ) •
      powerField k s ⟨r * x, r * sin θ⟩
      = (k ^ n * r ^ (-(n * s)) : ℝ) •
        ((√(x ^ 2 + sin θ ^ 2) ^ (-(n * s)) : ℝ) • crackAngle ⟨x, sin θ⟩) := by
    intro x
    rw [rate_powerField hk (line_ne_zero (mul_ne_zero hr.ne' hs) _), crackAngle_scale hr,
      scale_point, norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hr, norm_line,
      mul_rpow hr.le (by positivity), smul_smul]
    ring_nf
  simp only [h2] at h1
  rw [integral_smul] at h1
  rw [frontCreep, show (point r θ).re = r * cos θ from rfl,
    show (point r θ).im = r * sin θ from rfl, ← h1, unitCreep, smul_smul, smul_smul]
  congr 1
  rw [show (1 : ℝ) - n * s = -(n * s) + 1 by ring, rpow_add_one hr.ne']
  ring

theorem unitRate_integrable {q θ : ℝ} (hq : 1 < q) (hs : sin θ ≠ 0) :
    Integrable fun x : ℝ => (√(x ^ 2 + sin θ ^ 2) ^ (-q) : ℝ) • crackAngle ⟨x, sin θ⟩ := by
  refine (rate_integrable (n := 1) (k := 1) (s := q) one_pos (by linarith) hs).congr
    (Eventually.of_forall fun x => ?_)
  simp only
  rw [rate_powerField one_pos (line_ne_zero hs _), norm_line, one_rpow, one_mul, one_mul]

theorem unitCreep_re (q θ : ℝ) (hq : 1 < q) (hs : sin θ ≠ 0) : (unitCreep q θ).re
    = -∫ x in Ioi (cos θ), √(x ^ 2 + sin θ ^ 2) ^ (-q) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2) := by
  rw [unitCreep]
  have h := Complex.reCLM.integral_comp_comm
    ((unitRate_integrable hq hs).integrableOn (s := Ioi (cos θ)))
  simp only [Complex.reCLM_apply] at h
  rw [← h, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [crackAngle]

/-- The bound of the creep strain of the field at the distance 1. -/
theorem unitCreep_bound (q θ : ℝ) (hq : 1 < q) (hs : sin θ ≠ 0) :
    ‖unitCreep q θ‖ ≤ 2 ^ q * (2 / (q - 1)) * |sin θ| ^ (1 - q) := by
  obtain ⟨h1, h2⟩ := line_integral hq hs
  have hL := h1.const_mul (2 ^ q)
  have : ‖unitCreep q θ‖ ≤ ∫ x in Ioi (cos θ), 2 ^ q * (|x| + |sin θ|) ^ (-q) := by
    refine norm_integral_le_of_norm_le hL.integrableOn (Eventually.of_forall fun x => ?_)
    rw [norm_smul, norm_crackAngle, mul_one, norm_eq_abs, abs_of_nonneg (by positivity)]
    exact rate_le (by linarith) x hs
  refine this.trans
    ((setIntegral_le_integral hL (Eventually.of_forall fun x => by positivity)).trans_eq ?_)
  rw [integral_const_mul, h2]
  ring

theorem unitCreep_measurable (q : ℝ) : Measurable (unitCreep q) := by
  have hg : Measurable fun w : ℝ × ℝ =>
      (√(w.2 ^ 2 + sin w.1 ^ 2) ^ (-q) : ℝ) • crackAngle ⟨w.2, sin w.1⟩ := by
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
          · rw [norm_eq_abs]
            exact abs_sin_le_one _
          · rw [norm_eq_abs]
            exact Complex.abs_re_le_norm _
      _ ≤ _ := by
          rw [one_mul]
          exact unitCreep_bound q θ hq hs

theorem creepConstant_eq {q : ℝ} (hq : 1 < q) :
    creepConstant q = -∫ θ in (-π)..π, sin (θ / 2) * (unitCreep q θ).re := by
  rw [creepConstant, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_sin_ne_zero] with θ hs _
  rw [unitCreep_re q θ hq hs]
  ring

/-- **Energy flux of the field `τ = k·r^(-s)·(-sin(θ/2), cos(θ/2))`** with the creep strain that it
leaves behind, on every circle around the tip:
`Φ(r) = πk²/G·r^(1-2s) + (A/v)·k^(n+1)·C(ns)·r^(2-(n+1)s)`. -/
theorem power_flux {k s : ℝ} (hk : 0 < k) (hG : 0 < G) (hq : 1 < n * s) (hq2 : n * s < 2) {r : ℝ}
    (hr : 0 < r) :
    IntervalIntegrable (fluxDensity G (powerField k s) (frontCreep A v n (powerField k s)) r)
      volume (-π) π ∧
    energyFlux G (powerField k s) (frontCreep A v n (powerField k s)) r =
      π * k ^ 2 / G * r ^ (1 - 2 * s)
        + A / v * k ^ (n + 1) * creepConstant (n * s) * r ^ (2 - (n + 1) * s) := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  set a := A / v * k ^ (n + 1) * r ^ (2 - (n + 1) * s) with ha
  have hi := creepConstant_integrable hq hq2
  have e : ∀ᵐ θ : ℝ, θ ∈ uIoc (-π) π →
      fluxDensity G (powerField k s) (frontCreep A v n (powerField k s)) r θ
      = k ^ 2 / (2 * G) * r ^ (1 - 2 * s) - a * (sin (θ / 2) * (unitCreep (n * s) θ).re) := by
    filter_upwards [ae_sin_ne_zero] with θ hs hθ
    rw [uIoc_of_le hπ] at hθ
    have h1 := elastic_density hk.le s hG hr hθ
    have h2 : fluxDensity G (powerField k s) (frontCreep A v n (powerField k s)) r θ
        = fluxDensity G (powerField k s) 0 r θ
          - ((powerField k s (point r θ)).re * cos θ + (powerField k s (point r θ)).im * sin θ) *
            (frontCreep A v n (powerField k s) (point r θ)).re * r := by
      simp only [fluxDensity, Pi.zero_apply, Complex.zero_re, add_zero]
      ring
    rw [h2, h1, traction k s hr hθ, creep_scaling hk hr hs, Complex.smul_re, smul_eq_mul, ha,
      rpow_add_one hk.ne']
    congr 1
    have h3 : r ^ (2 - (n + 1) * s) = r ^ (-s) * r ^ (1 - n * s) * r := by
      rw [← rpow_add hr, ← rpow_add_one hr.ne']
      ring_nf
    rw [h3]
    ring
  have hc : IntervalIntegrable (fun θ => k ^ 2 / (2 * G) * r ^ (1 - 2 * s)
      - a * (sin (θ / 2) * (unitCreep (n * s) θ).re)) volume (-π) π :=
    intervalIntegrable_const.sub (hi.const_mul a)
  refine ⟨hc.congr_ae ?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
    filter_upwards [e] with θ h hθ using (h hθ).symm
  · rw [energyFlux, intervalIntegral.integral_congr_ae e,
      intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul a),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      creepConstant_eq hq, ha]
    field_simp
    ring

end CrackTipNotes
