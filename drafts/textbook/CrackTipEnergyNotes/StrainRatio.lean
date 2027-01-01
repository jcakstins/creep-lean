module

public import CrackTipEnergyNotes.PowerField
public import CrackTipEnergyNotes.Steps

/-!
# Creep strain against elastic strain, and the exponent 3

For the field `k·r^(-s)` with the creep strain that it leaves behind: the constant of the creep part
of the flux is positive (`creepConstant_pos`), the flux near the tip has three cases that the
exponent 3 separates (`crack_flux_cases`), and so has the ratio of creep strain to elastic strain
(`strain_ratio_cases`, `strain_ratio_limits`, `strain_ratio_at_limit`). For `n < 3` the flux of a
field that meets the conditions of T1 can grow without bound (`unbounded_flux`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

variable {A v n R G : ℝ}

/-- The angle of a point is positive above the line `y = 0` and negative below it, so the two sines
in `creepConstant` have the same sign. -/
theorem sine_product_pos {θ x : ℝ} (hθ : θ ∈ Ioo (-π) π) (hs : sin θ ≠ 0) :
    0 < sin (θ / 2) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2) := by
  have h1 := Complex.neg_pi_lt_arg (⟨x, sin θ⟩ : ℂ)
  have h2 := Complex.arg_le_pi (⟨x, sin θ⟩ : ℂ)
  rcases lt_trichotomy θ 0 with h | h | h
  · have hs' : sin θ < 0 := sin_neg_of_neg_of_neg_pi_lt h hθ.1
    have h3 : (⟨x, sin θ⟩ : ℂ).arg < 0 := Complex.arg_neg_iff.2 hs'
    exact mul_pos_of_neg_of_neg
      (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hθ.1, pi_pos]))
      (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos]))
  · exact absurd (by rw [h, sin_zero]) hs
  · have hs' : 0 < sin θ := sin_pos_of_pos_of_lt_pi h hθ.2
    have h3 : 0 < (⟨x, sin θ⟩ : ℂ).arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hs'.le) fun h0 => ?_
      exact hs'.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2
    exact mul_pos (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ.2, pi_pos]))
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))

/-- The constant is positive: the creep part of the flux is not zero. -/
theorem creepConstant_pos {q : ℝ} (hq : 1 < q) (hq2 : q < 2) : 0 < creepConstant q := by
  have hπ : -π < π := by linarith [pi_pos]
  rw [creepConstant_eq hq, ← intervalIntegral.integral_neg]
  have hpos : ∀ θ ∈ Ioo (-π) π, sin θ ≠ 0 → 0 < -(sin (θ / 2) * (unitCreep q θ).re) := by
    intro θ hθ hs
    have hi : Integrable fun x : ℝ =>
        √(x ^ 2 + sin θ ^ 2) ^ (-q) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2) :=
      (Complex.reCLM.integrable_comp (unitRate_integrable hq hs)).neg.congr
        (Eventually.of_forall fun x => by simp [crackAngle])
    rw [unitCreep_re q θ hq hs, mul_neg, neg_neg, ← integral_const_mul]
    have hp : ∀ x : ℝ,
        0 < sin (θ / 2) * (√(x ^ 2 + sin θ ^ 2) ^ (-q) * sin ((⟨x, sin θ⟩ : ℂ).arg / 2)) := by
      intro x
      have h1 := sine_product_pos (x := x) hθ hs
      have h2 : 0 < √(x ^ 2 + sin θ ^ 2) ^ (-q) := by positivity
      nlinarith [mul_pos h1 h2]
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hp x).le)
      (hi.const_mul _).integrableOn]
    rw [Function.support_eq_univ fun x => (hp x).ne', univ_inter]
    simp
  have hi : IntervalIntegrable (fun θ => -(sin (θ / 2) * (unitCreep q θ).re)) volume (-π) π :=
    (creepConstant_integrable hq hq2).neg
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' ?_ hi]
  · refine ⟨hπ, ?_⟩
    have hsub : Ioo 0 π ⊆
        Function.support (fun θ => -(sin (θ / 2) * (unitCreep q θ).re)) ∩ Ioc (-π) π := by
      intro θ hθ
      have h0 : -π < θ := by linarith [hθ.1, pi_pos]
      exact ⟨(hpos θ ⟨h0, hθ.2⟩ (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne').ne', h0, hθ.2.le⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    simp [pi_pos]
  · rw [uIoc_of_le hπ.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [ae_sin_ne_zero] with θ hs hθ
    have : θ ≠ π := fun h => hs (by rw [h, sin_pi])
    exact (hpos θ ⟨hθ.1, lt_of_le_of_ne hθ.2 this⟩ hs).le

/-- **Creep strain against elastic strain**, in a fixed direction: the ratio changes with the
distance like `r^(1-(n-1)s)`. For the elastic field of a crack, `s = 1/2`, this is `r^((3-n)/2)`. -/
theorem strain_ratio {k s : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 ≤ A) (hv : 0 < v) {r θ : ℝ}
    (hr : 0 < r) (hs : sin θ ≠ 0) :
    ‖frontCreep A v n (powerField k s) (point r θ)‖ / (‖powerField k s (point r θ)‖ / G) =
      A * G / v * k ^ (n - 1) * r ^ (1 - (n - 1) * s) * ‖unitCreep (n * s) θ‖ := by
  have h1 : r ^ (1 - n * s) = r ^ (1 - (n - 1) * s) * r ^ (-s) := by
    rw [← rpow_add hr]
    congr 1
    ring
  have h2 : k ^ n = k ^ (n - 1) * k := by rw [← rpow_add_one hk.ne', sub_add_cancel]
  have h3 : 0 < r ^ (-s) := by positivity
  rw [creep_scaling hk hr hs, norm_smul, norm_powerField hk.le, norm_point hr.le, norm_eq_abs,
    abs_of_nonneg (by positivity), h1, h2]
  field_simp

/-- **The elastic field of a crack with its creep strain**, `2 < n < 4`: the flux relative to the
elastic value `K²/(2G)`, on every circle. `k = K/√(2π)`. -/
theorem crack_flux_creep {K : ℝ} (hK : 0 < K) (hG : 0 < G) (hv : 0 < v) (hn : 2 < n) (hn4 : n < 4)
    {r : ℝ} (hr : 0 < r) :
    energyFlux G (powerField (K / √(2 * π)) (1 / 2))
      (frontCreep A v n (powerField (K / √(2 * π)) (1 / 2))) r =
      K ^ 2 / (2 * G) * (1 + creepConstant (n / 2) / π *
        (A * G / v * (K / √(2 * π)) ^ (n - 1) * r ^ ((3 - n) / 2))) := by
  have hk : 0 < K / √(2 * π) := by positivity
  rw [(power_flux hk hG (by linarith) (by linarith) hr).2, show n * (1 / 2) = n / 2 by ring]
  have h2 : (K / √(2 * π)) ^ 2 = K ^ 2 / (2 * π) := by rw [div_pow, sq_sqrt (by positivity)]
  have h1 : (K / √(2 * π)) ^ (n + 1) = (K / √(2 * π)) ^ (n - 1) * (K ^ 2 / (2 * π)) := by
    rw [← h2, ← rpow_natCast _ 2, ← rpow_add hk]
    congr 1
    push_cast
    ring
  rw [h1, h2, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring, rpow_zero,
    show 2 - (n + 1) * (1 / 2) = (3 - n) / 2 by ring]
  field_simp

/-- The distance `ℓ` from which the creep part is counted. -/
theorem creep_length {k r : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 < A) (hv : 0 < v) (hn : n ≠ 3)
    (hr : 0 < r) :
    A * G / v * k ^ (n - 1) * r ^ ((3 - n) / 2) =
      (r / (v / (A * G * k ^ (n - 1))) ^ (2 / (3 - n))) ^ ((3 - n) / 2) := by
  have h3 : 3 - n ≠ 0 := fun h => hn (by linarith)
  rw [div_rpow hr.le (by positivity), ← rpow_mul (by positivity),
    show 2 / (3 - n) * ((3 - n) / 2) = 1 by field_simp, rpow_one]
  field_simp

theorem rpow_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => r ^ a) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero ha

/-- **The exponent 3 separates two cases** for this field. For `2 < n < 3` the flux tends to the
elastic value, for `n = 3` it is larger and the same on every circle, and for `3 < n < 4` it grows
without bound. -/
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
  · have h0 := rpow_tendsto_zero (show 0 < (3 - n) / 2 by linarith)
    have h1 := (((h0.const_mul (A * G / v * (K / √(2 * π)) ^ (n - 1))).const_mul
      (creepConstant (n / 2) / π)).const_add 1).const_mul (K ^ 2 / (2 * G))
    simp only [mul_zero, add_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (crack_flux_creep hK hG hv h2 (by linarith) hr).symm
  · rw [crack_flux_creep hK hG hv (by norm_num) (by norm_num) hr]
    norm_num
  · have h0 : Tendsto (fun r : ℝ => r ^ ((3 - n) / 2)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    have hC := creepConstant_pos (q := n / 2) (by linarith) (by linarith)
    have c1 : 0 < A * G / v * (K / √(2 * π)) ^ (n - 1) := by positivity
    have c2 : 0 < creepConstant (n / 2) / π := by positivity
    have c3 : 0 < K ^ 2 / (2 * G) := by positivity
    have h1 := (tendsto_atTop_add_const_left _ 1
      ((h0.const_mul_atTop c1).const_mul_atTop c2)).const_mul_atTop c3
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (crack_flux_creep hK hG hv (by linarith) h4 hr).symm

/-- The field satisfies condition 3 of T1 with the envelope `k·r^(-s)`, if `s < 2/(n+1)`. -/
theorem powerField_envelope {k s : ℝ} (hk : 0 < k) (hs0 : 0 ≤ s) (hn : 0 < n + 1)
    (hs : s < 2 / (n + 1)) (hR : 0 < R) :
    IsEnvelope n R (powerField k s) (fun r => k * r ^ (-s)) where
  anti x hx y _ hxy :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx.1 hxy (by linarith)) hk.le
  bound z _ _ := (norm_powerField hk.le s z).le
  finite := (dissipation_iff hk hn hR).2 hs

/-- **Below the exponent 3 the flux can even grow without bound.** For every `n` and `s` with
`1/2 < s`, `1/n < s < 2/(n+1)` the field satisfies conditions 1 to 3 of T1, and `Φ(r) → ∞`. Such `s`
exist for `1 < n < 3`. -/
theorem unbounded_flux {k s : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 ≤ A) (hv : 0 < v) (hR : 0 < R)
    (hn : 1 < n) (h1 : 1 / 2 < s) (h2 : 1 < n * s) (h3 : s < 2 / (n + 1)) :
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

/-- The creep strain of the field is not zero in any direction off the line `y = 0`. -/
theorem unitCreep_pos {q θ : ℝ} (hq : 1 < q) (hs : sin θ ≠ 0) : 0 < ‖unitCreep q θ‖ := by
  have hi := unitRate_integrable hq hs
  have e : (unitCreep q θ).im
      = ∫ x in Ioi (cos θ), √(x ^ 2 + sin θ ^ 2) ^ (-q) * cos ((⟨x, sin θ⟩ : ℂ).arg / 2) := by
    have := Complex.imCLM.integral_comp_comm (hi.integrableOn (s := Ioi (cos θ)))
    rw [unitCreep, ← Complex.imCLM_apply, ← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [crackAngle]
  have hp : ∀ x : ℝ, 0 < √(x ^ 2 + sin θ ^ 2) ^ (-q) * cos ((⟨x, sin θ⟩ : ℂ).arg / 2) := by
    intro x
    have h1 := Complex.neg_pi_lt_arg (⟨x, sin θ⟩ : ℂ)
    have h2 : (⟨x, sin θ⟩ : ℂ).arg < π := lt_of_le_of_ne (Complex.arg_le_pi _) fun h =>
      hs (Complex.arg_eq_pi_iff.1 h).2
    have : 0 < cos ((⟨x, sin θ⟩ : ℂ).arg / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    positivity
  have hi2 : Integrable fun x : ℝ =>
      √(x ^ 2 + sin θ ^ 2) ^ (-q) * cos ((⟨x, sin θ⟩ : ℂ).arg / 2) :=
    (Complex.imCLM.integrable_comp hi).congr (Eventually.of_forall fun x => by simp [crackAngle])
  have pos : 0 < (unitCreep q θ).im := by
    rw [e, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hp x).le)
      hi2.integrableOn, Function.support_eq_univ fun x => (hp x).ne', univ_inter]
    simp
  exact pos.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- **Limits of the ratio of the strains** for the stress `k·r^(-s)` with `n·s > 1`, in a fixed
direction off the line `y = 0`. The ratio vanishes at the tip for `(n-1)s < 1`, is the same at every
distance for `(n-1)s = 1`, and grows without bound for `(n-1)s > 1`. -/
theorem strain_ratio_limits {k s θ : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 < A) (hv : 0 < v)
    (hs : sin θ ≠ 0) (hns : 1 < n * s) :
    ((n - 1) * s < 1 →
      Tendsto (fun r => ‖frontCreep A v n (powerField k s) (point r θ)‖ /
        (‖powerField k s (point r θ)‖ / G)) (𝓝[>] 0) (𝓝 0)) ∧
    ((n - 1) * s = 1 → ∀ r, 0 < r →
      ‖frontCreep A v n (powerField k s) (point r θ)‖ /
        (‖powerField k s (point r θ)‖ / G) =
        A * G / v * k ^ (n - 1) * ‖unitCreep (n * s) θ‖) ∧
    (1 < (n - 1) * s →
      Tendsto (fun r => ‖frontCreep A v n (powerField k s) (point r θ)‖ /
        (‖powerField k s (point r θ)‖ / G)) (𝓝[>] 0) atTop) := by
  have key : (fun r => A * G / v * k ^ (n - 1) * r ^ (1 - (n - 1) * s) * ‖unitCreep (n * s) θ‖)
      =ᶠ[𝓝[>] 0] fun r => ‖frontCreep A v n (powerField k s) (point r θ)‖ /
        (‖powerField k s (point r θ)‖ / G) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [strain_ratio hk hG hA.le hv hr hs]
  refine ⟨fun h => Tendsto.congr' key ?_, fun h r hr => ?_, fun h => Tendsto.congr' key ?_⟩
  · have t := rpow_tendsto_zero (show 0 < 1 - (n - 1) * s by linarith)
    simpa using (t.const_mul (A * G / v * k ^ (n - 1))).mul_const ‖unitCreep (n * s) θ‖
  · rw [strain_ratio hk hG hA.le hv hr hs, h, sub_self, rpow_zero, mul_one]
  · have t : Tendsto (fun r : ℝ => r ^ (1 - (n - 1) * s)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (show 1 - (n - 1) * s < 0 by linarith)
    have c : 0 < A * G / v * k ^ (n - 1) := by positivity
    exact (t.const_mul_atTop c).atTop_mul_const (unitCreep_pos hns hs)

/-- **Creep strain against elastic strain in the elastic field of a crack**, `s = 1/2`, in a fixed
direction. For `2 < n < 3` the ratio vanishes at the tip, for `n = 3` it is the same at every
distance, and for `n > 3` it grows without bound. -/
theorem strain_ratio_cases {k θ : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 < A) (hv : 0 < v)
    (hs : sin θ ≠ 0) :
    (∀ n, 2 < n → n < 3 →
      Tendsto (fun r => ‖frontCreep A v n (powerField k (1 / 2)) (point r θ)‖ /
        (‖powerField k (1 / 2) (point r θ)‖ / G)) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ r, 0 < r →
      ‖frontCreep A v 3 (powerField k (1 / 2)) (point r θ)‖ /
        (‖powerField k (1 / 2) (point r θ)‖ / G) =
        A * G / v * k ^ 2 * ‖unitCreep (3 / 2) θ‖) ∧
    (∀ n, 3 < n →
      Tendsto (fun r => ‖frontCreep A v n (powerField k (1 / 2)) (point r θ)‖ /
        (‖powerField k (1 / 2) (point r θ)‖ / G)) (𝓝[>] 0) atTop) := by
  refine ⟨fun n h2 h3 => ?_, fun r hr => ?_, fun n h3 => ?_⟩
  · exact (strain_ratio_limits hk hG hA hv hs (by linarith)).1 (by linarith)
  · rw [(strain_ratio_limits hk hG hA hv hs (by norm_num)).2.1 (by norm_num) r hr,
      show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast,
      show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num]
  · exact (strain_ratio_limits hk hG hA hv hs (by linarith)).2.2 (by linarith)

/-- **The same at the limit of condition 3**, `s = 2/(n+1)`: the ratio vanishes at the tip for
`1 < n < 3`, is the same at every distance for `n = 3`, and grows without bound for `n > 3`. -/
theorem strain_ratio_at_limit {k θ : ℝ} (hk : 0 < k) (hG : 0 < G) (hA : 0 < A) (hv : 0 < v)
    (hs : sin θ ≠ 0) :
    (∀ n, 1 < n → n < 3 →
      Tendsto (fun r => ‖frontCreep A v n (powerField k (2 / (n + 1))) (point r θ)‖ /
        (‖powerField k (2 / (n + 1)) (point r θ)‖ / G)) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ r, 0 < r →
      ‖frontCreep A v 3 (powerField k (2 / (3 + 1))) (point r θ)‖ /
        (‖powerField k (2 / (3 + 1)) (point r θ)‖ / G) =
        A * G / v * k ^ 2 * ‖unitCreep (3 / 2) θ‖) ∧
    (∀ n, 3 < n →
      Tendsto (fun r => ‖frontCreep A v n (powerField k (2 / (n + 1))) (point r θ)‖ /
        (‖powerField k (2 / (n + 1)) (point r θ)‖ / G)) (𝓝[>] 0) atTop) := by
  have hp : ∀ n : ℝ, 1 < n → 1 < n * (2 / (n + 1)) := fun n h => by
    rw [← mul_div_assoc, one_lt_div (by linarith)]
    linarith
  refine ⟨fun n h1 h3 => (strain_ratio_limits hk hG hA hv hs (hp n h1)).1 ?_, fun r hr => ?_,
    fun n h3 => (strain_ratio_limits hk hG hA hv hs (hp n (by linarith))).2.2 ?_⟩
  · rw [← mul_div_assoc, div_lt_one (by linarith)]
    linarith
  · rw [(strain_ratio_limits hk hG hA hv hs (hp 3 (by norm_num))).2.1 (by norm_num) r hr,
      show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast,
      show (3 : ℝ) * (2 / (3 + 1)) = 3 / 2 by norm_num]
  · rw [← mul_div_assoc, one_lt_div (by linarith)]
    linarith

end CrackTipNotes
