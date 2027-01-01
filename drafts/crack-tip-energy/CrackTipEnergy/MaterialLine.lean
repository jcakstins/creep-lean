module

public import CrackTipEnergy.Envelope

/-!
# Creep strain on a material line

Seen from the tip, a material point moves along a line `y = const` from the front of the disc into
the wake. Its creep rate is at most of the order `ρ^(-q)` with `q = 2n/(n+1)`, where `ρ` is the
distance from the tip. The integral of this rate along the line is of the order `|y|^(1-q)`
(`line_integral`, `line_strain`). With an envelope of finite dissipation the factor can be made as
small as one likes (`line_bound`, `creep_bound`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

variable {A v n R : ℝ} {τ c : ℂ → ℂ} {T : ℝ → ℝ}

theorem line_ne_zero {y : ℝ} (hy : y ≠ 0) (x : ℝ) : (⟨x, y⟩ : ℂ) ≠ 0 := fun h =>
  hy (congrArg Complex.im h)

theorem line_continuous (y : ℝ) : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, y))

theorem norm_line (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk, sq, sq]

/-- Step 3 of T1: the distance from the tip is at least half of `|s| + |y|`. -/
theorem half_sum_le (s y : ℝ) : (|s| + |y|) / 2 ≤ √(s ^ 2 + y ^ 2) := by
  refine le_sqrt_of_sq_le ?_
  nlinarith [sq_abs s, sq_abs y, abs_nonneg s, abs_nonneg y, sq_nonneg (|s| - |y|)]

theorem integrable_abs_comp {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable fun x : ℝ => f |x| := by
  have right : IntegrableOn (fun x : ℝ => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have left : IntegrableOn (fun x : ℝ => f |x|) (Iio 0) := by
    have := IntegrableOn.comp_neg_Iio (c := 0) (f := fun x : ℝ => f |x|) (by rwa [neg_zero])
    simpa only [abs_neg] using this
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_Iic_iff_integrableOn_Iio).2 left).union right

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

/-- Step 3: the creep rate `ρ^(-q)` on the line, `ρ` the distance from the tip, is at most `2^q`
times the integrand of `line_integral`. -/
theorem rate_le {q : ℝ} (hq : 0 ≤ q) (s : ℝ) {y : ℝ} (hy : y ≠ 0) :
    √(s ^ 2 + y ^ 2) ^ (-q) ≤ 2 ^ q * (|s| + |y|) ^ (-q) := by
  have := abs_pos.2 hy
  have h0 : 0 < (|s| + |y|) / 2 := by positivity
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
  -- the change of the strain is at most the integral of the bound of its rate
  have hB : ∀ s, HasDerivAt (fun t => a * (t - x) + b * 2 ^ q * ∫ u in x..t, g u)
      (a + b * 2 ^ q * g s) s := by
    intro s
    have h1 := ((hasDerivAt_id s).sub_const x).const_mul a
    have h2 := (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable x s)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_mul (b * 2 ^ q)
    rw [mul_one] at h1
    exact h1.add h2
  have key : ‖f X - f x‖ ≤ a * (X - x) + b * 2 ^ q * ∫ u in x..X, g u := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => f t - f x) (f' := f')
      (fun s hs => ((hf s hs).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun s hs => ((hf s (Ico_subset_Icc_self hs)).sub_const (f x)).hasDerivWithinAt) (by simp) hB
      (fun s hs => (hr s (Ico_subset_Icc_self hs)).trans ?_) (right_mem_Icc.2 hxX)
    have := mul_le_mul_of_nonneg_left (rate_le (q := q) (by linarith) s hy) hb
    rw [← mul_assoc] at this
    linarith
  have hle : ∫ u in x..X, g u ≤ 2 / (q - 1) * |y| ^ (1 - q) := by
    rw [← hv, intervalIntegral.integral_of_le hxX]
    exact setIntegral_le_integral hi (Eventually.of_forall fun s => by positivity)
  have h3 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ b * 2 ^ q)
  have h4 : ‖f x‖ ≤ ‖f X‖ + ‖f X - f x‖ := by
    have := norm_sub_le (f X) (f X - f x)
    rwa [sub_sub_cancel] at this
  have h5 : b * (2 ^ (q + 1) / (q - 1)) * |y| ^ (1 - q) =
      b * 2 ^ q * (2 / (q - 1) * |y| ^ (1 - q)) := by
    rw [rpow_add_one two_ne_zero]
    ring
  rw [h5]
  linarith

/-- A strain whose derivative along the lines `y = const` is at most `B·T^n`, and which is bounded
where the lines enter the disc, is bounded near the tip but for a small multiple of
`|y|^(-(n-1)/(n+1))`. -/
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
  have hq1 : 1 < q := by
    rw [hq, lt_div_iff₀ hn1]
    linarith
  have hq0 : 0 < q - 1 := by linarith
  -- a small envelope constant
  set K : ℝ := B * (2 ^ (q + 1) / (q - 1)) + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨δ, hδ, hsm⟩ := h.small hn hR (ε := (ε / K) ^ (1 / n)) (by positivity)
  have hTδ : 0 ≤ T δ := h.nonneg hδ
  -- the rate of creep strain at the distance `r`
  have hrate : ∀ r ∈ Ioc 0 R, T r ^ n ≤ T δ ^ n + ε / K * r ^ (-q) := by
    intro r hr
    have hr0 := hr.1
    rcases le_total r δ with hrδ | hrδ
    · have h1 : T r ^ n ≤ ((ε / K) ^ (1 / n) * r ^ (-(2 / (n + 1)))) ^ n :=
        rpow_le_rpow (h.nonneg hr) (hsm r ⟨hr.1, hrδ⟩) (by linarith)
      have e : -(2 / (n + 1)) * n = -q := by
        rw [hq]
        ring
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity), ← rpow_mul hr0.le,
        one_div_mul_cancel (by linarith), rpow_one, e] at h1
      linarith [rpow_nonneg hTδ n]
    · have h1 : T r ^ n ≤ T δ ^ n :=
        rpow_le_rpow (h.nonneg hr) (h.anti hδ hr hrδ) (by linarith)
      have : 0 ≤ ε / K * r ^ (-q) := by positivity
      linarith
  refine ⟨|c₀| + B * T δ ^ n * (2 * R), by positivity, fun x y hy hsq => ?_⟩
  -- the line enters the disc at `X`
  set X := √(R ^ 2 - y ^ 2)
  have hxX : |x| ≤ X := abs_le_sqrt (by linarith)
  have hXR : X ≤ R := (sqrt_le_sqrt (by nlinarith [sq_nonneg y])).trans (sqrt_sq hR.le).le
  have hX2 : X ^ 2 = R ^ 2 - y ^ 2 := sq_sqrt (by nlinarith [sq_nonneg x])
  have hin : ∀ s ∈ Icc x X, s ^ 2 + y ^ 2 ≤ R ^ 2 := fun s hs => by
    have : s ^ 2 ≤ X ^ 2 := sq_le_sq' (by linarith [hs.1, (abs_le.1 hxX).1]) hs.2
    linarith
  have main := line_strain (f := fun s => c s y) (a := B * T δ ^ n) (b := B * (ε / K)) hq1 hy
    (by positivity) (abs_le.1 hxX).2 (fun s hs => hd s y hy (hin s hs)) fun s hs => by
      have hρ : √(s ^ 2 + y ^ 2) ∈ Ioc 0 R :=
        ⟨by positivity, (sqrt_le_sqrt (hin s hs)).trans (sqrt_sq hR.le).le⟩
      calc ‖c' s y‖ ≤ B * T (√(s ^ 2 + y ^ 2)) ^ n := hle s y hy (hin s hs)
        _ ≤ B * (T δ ^ n + ε / K * √(s ^ 2 + y ^ 2) ^ (-q)) := by
          gcongr
          exact hrate _ hρ
        _ = B * T δ ^ n + B * (ε / K) * √(s ^ 2 + y ^ 2) ^ (-q) := by ring
  have entry : ‖c X y‖ ≤ |c₀| :=
    (hc₀ y hy (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x]) hR.le)).trans (le_abs_self c₀)
  have far : B * T δ ^ n * (X - x) ≤ B * T δ ^ n * (2 * R) := by
    gcongr
    linarith [(abs_le.1 hxX).1]
  have near : B * (ε / K) * (2 ^ (q + 1) / (q - 1)) * |y| ^ (1 - q) ≤ ε * |y| ^ (1 - q) := by
    gcongr
    calc B * (ε / K) * (2 ^ (q + 1) / (q - 1)) = ε * ((K - 1) / K) := by
          rw [hK]
          ring
      _ ≤ ε * 1 := by
          gcongr
          rw [div_le_one hK0]
          linarith
      _ = ε := mul_one ε
  linarith

/-- The creep strain near the tip is bounded but for a small multiple of `|y|^(-(n-1)/(n+1))`. -/
theorem creep_bound (h : IsEnvelope n R τ T) (hc : IsSteadyCreep A v n R τ c) (hA : 0 ≤ A)
    (hv : 0 < v) (hn : 1 < n) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, 0 ≤ M ∧ ∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ R →
      ‖c z‖ ≤ M + ε * |z.im| ^ (1 - 2 * n / (n + 1)) := by
  obtain ⟨M, hM, H⟩ := line_bound h (c := fun x y => c ⟨x, y⟩) (div_nonneg hA hv.le) hc.flow
    (fun x y hy hxy => by
      have hw := h.bound ⟨x, y⟩ hy <| by
        rw [norm_line]
        exact (sqrt_le_sqrt hxy).trans (sqrt_sq hR.le).le
      rw [← norm_line]
      set w := τ ⟨x, y⟩
      have e : ‖w‖ ^ (n - 1) * ‖w‖ = ‖w‖ ^ n := by
        rw [← rpow_add_one' (norm_nonneg w) (by linarith), sub_add_cancel]
      rw [norm_neg, norm_smul, norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, e]
      gcongr) hc.entry hn hR hε
  refine ⟨M, hM, fun z hz hzR => H z.re z.im hz ?_⟩
  have := pow_le_pow_left₀ (norm_nonneg _) hzR 2
  rw [Complex.sq_norm, Complex.normSq_apply] at this
  nlinarith

end GrowingCrack
