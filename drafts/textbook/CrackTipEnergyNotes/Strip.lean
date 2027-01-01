module

public import CrackTipEnergy.Divergence
public import CrackTipEnergy.Ring
public import CrackTipEnergyNotes.PowerField

/-!
# Finite dissipation of the field alone is not enough

`stripField` has a strip of high stress ahead of the tip. It meets the first two conditions of T1
and its own dissipation is finite, but no envelope exists, and the flux grows without bound
(`finite_dissipation_not_enough`). Such a field exists for every `n > 1` (`exists_strip`). It is not
in equilibrium (`strip_gradient`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

variable {n : ℝ}

/-- The profile of the strip along `x`: a triangle on `1/4 < x < 3/4` with the height 1, and 0
elsewhere. -/
noncomputable def tent (x : ℝ) : ℝ := max (1 - |4 * x - 2|) 0

/-- The stress behind the tip, `r^(-a)·max(-cos θ, 0)`. It is 0 ahead of the tip and at the tip. -/
noncomputable def behind (a : ℝ) (z : ℂ) : ℝ := ‖z‖ ^ (-a) * max (-z.re / ‖z‖) 0

/-- The stress in the strip, `β(x)·|y|^(-b)`, with the profile `β` of `tent`. -/
noncomputable def strip (b : ℝ) (z : ℂ) : ℝ := tent z.re * |z.im| ^ (-b)

/-- **The field**: `τ_xz = r^(-a)·max(-cos θ, 0) + β(x)·|y|^(-b)`, `τ_yz = 0`. -/
noncomputable def stripField (a b : ℝ) (z : ℂ) : ℂ := ((behind a z + strip b z : ℝ) : ℂ)

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _
theorem tent_le_one (x : ℝ) : tent x ≤ 1 :=
  max_le (by linarith [abs_nonneg (4 * x - 2)]) zero_le_one
theorem tent_continuous : Continuous tent := by
  unfold tent
  fun_prop
theorem tent_zero {x : ℝ} (h : x ≤ 1 / 4 ∨ 3 / 4 ≤ x) : tent x = 0 := by
  refine max_eq_right ?_
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

theorem behind_nonneg (a : ℝ) (z : ℂ) : 0 ≤ behind a z :=
  mul_nonneg (by positivity) (le_max_right _ _)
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
  rw [stripField, Complex.norm_real, norm_eq_abs,
    abs_of_nonneg (add_nonneg (behind_nonneg a z) (strip_nonneg b z))]

/-- The two stresses do not overlap. -/
theorem add_rpow_split (a b : ℝ) {m : ℝ} (hm : 0 < m) (z : ℂ) :
    (behind a z + strip b z) ^ m = behind a z ^ m + strip b z ^ m := by
  rcases le_total 0 z.re with h | h
  · rw [behind_zero a h, zero_add, zero_rpow hm.ne', zero_add]
  · have : strip b z = 0 := by rw [strip, tent_zero (Or.inl (by linarith)), zero_mul]
    rw [this, add_zero, zero_rpow hm.ne', add_zero]

theorem rate_strip (a b : ℝ) (hn : 0 < n) (z : ℂ) :
    (‖stripField a b z‖ ^ (n - 1) : ℝ) • stripField a b z =
      ((behind a z ^ n + strip b z ^ n : ℝ) : ℂ) := by
  have h0 := add_nonneg (behind_nonneg a z) (strip_nonneg b z)
  rw [norm_stripField, stripField, Complex.real_smul, ← Complex.ofReal_mul,
    ← add_rpow_split a b hn z]
  congr 1
  rcases h0.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_rpow hn.ne']
  · rw [← rpow_add_one h.ne', sub_add_cancel]

theorem behind_continuous (a : ℝ) {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ => behind a ⟨x, y⟩ := by
  have hc := (line_continuous y).norm
  have h0 : ∀ x : ℝ, ‖(⟨x, y⟩ : ℂ)‖ ≠ 0 := fun x => norm_ne_zero_iff.2 (line_ne_zero hy x)
  exact (hc.rpow_const fun x => Or.inl (h0 x)).mul ((continuous_neg.div hc h0).max continuous_const)

theorem behind_measurable (a : ℝ) : Measurable (behind a) := by
  unfold behind
  fun_prop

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
        rw [norm_eq_abs, abs_of_nonneg (rpow_nonneg (behind_nonneg a _) _)]
        exact hb x)
  refine ⟨hi, (integral_mono hi hL hb).trans_eq ?_⟩
  rw [integral_const_mul, h2]
  ring

/-- The integral of the `n`-th power of the triangle. -/
theorem tent_integral (hn : 0 < n) :
    Integrable (fun x => tent x ^ n) ∧ ∫ x, tent x ^ n = 1 / (2 * (n + 1)) := by
  have hc : Continuous fun x => tent x ^ n := tent_continuous.rpow_const fun _ => Or.inr hn.le
  have hs : ∀ x, x ∉ Ioc (1 / 4 : ℝ) (3 / 4) → tent x ^ n = 0 := fun x hx => by
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rw [tent_zero (hx.imp id le_of_lt), zero_rpow hn.ne']
  have hi : Integrable fun x => tent x ^ n :=
    (integrableOn_iff_integrable_of_support_subset fun x hx => by_contra fun h => hx (hs x h)).1
      ((hc.intervalIntegrable (1 / 4) (3 / 4)).1)
  refine ⟨hi, ?_⟩
  have e0 : ∫ x, tent x ^ n = ∫ x in (1 / 4 : ℝ)..(3 / 4), tent x ^ n := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  have e1 : ∫ x in (1 / 4 : ℝ)..(1 / 2), tent x ^ n =
      ∫ x in (1 / 4 : ℝ)..(1 / 2), (4 * x - 1) ^ n :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [tent, abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
      ring_nf
  have e2 : ∫ x in (1 / 2 : ℝ)..(3 / 4), tent x ^ n =
      ∫ x in (1 / 2 : ℝ)..(3 / 4), (3 - 4 * x) ^ n :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by norm_num)] at hx
      rw [tent, abs_of_nonneg (by linarith [hx.1]), max_eq_left (by linarith [hx.2])]
      ring_nf
  have h01 : ∫ u in (0 : ℝ)..1, u ^ n = 1 / (n + 1) := by
    rw [integral_rpow (Or.inl (by linarith)), one_rpow, zero_rpow (by linarith), sub_zero]
  rw [e0, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (1 / 2))
    (hc.intervalIntegrable _ _), e1, e2,
    intervalIntegral.integral_comp_mul_sub (fun u : ℝ => u ^ n) four_ne_zero,
    intervalIntegral.integral_comp_sub_mul (fun u : ℝ => u ^ n) four_ne_zero]
  norm_num [h01]
  field_simp
  ring

theorem strip_integrable (b : ℝ) (hn : 0 < n) (y : ℝ) :
    Integrable (fun x : ℝ => strip b ⟨x, y⟩ ^ n) ∧
    ∫ x : ℝ, strip b ⟨x, y⟩ ^ n = 1 / (2 * (n + 1)) * |y| ^ (-(n * b)) := by
  obtain ⟨h1, h2⟩ := tent_integral hn
  have e : (fun x : ℝ => strip b ⟨x, y⟩ ^ n) = fun x => tent x ^ n * |y| ^ (-(n * b)) := by
    funext x
    rw [strip, mul_rpow (tent_nonneg _) (by positivity), ← rpow_mul (abs_nonneg _),
      show -b * n = -(n * b) by ring]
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

/-- Behind the strip the material has crept in the whole strip. -/
theorem strip_passed (b : ℝ) (hn : 0 < n) {x y : ℝ} (hx : x ≤ 1 / 4) :
    ∫ u in Ioi x, strip b ⟨u, y⟩ ^ n = 1 / (2 * (n + 1)) * |y| ^ (-(n * b)) := by
  rw [← (strip_integrable b hn y).2]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
  have h : u ≤ x := not_lt.1 hu
  rw [strip, tent_zero (Or.inl (h.trans hx)), zero_mul, zero_rpow hn.ne']

/-- On a circle of radius `r < 1/4` the flux per unit angle is `(s²·m/2 + s·m·c)·r`, with
`m = max(-cos θ, 0)`, the stress `s = r^(-a)·m` and the creep strain `c`. All terms are positive. -/
theorem strip_density {a b : ℝ} (hn : 0 < n) (ha : 1 < n * a) {r θ : ℝ} (hr : 0 < r)
    (hr4 : r < 1 / 4) (hs : sin θ ≠ 0) :
    fluxDensity 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) r θ =
      (r ^ (-a)) ^ 2 * max (-cos θ) 0 ^ 3 / 2 * r
        + r ^ (-a) * max (-cos θ) 0 ^ 2 * ((∫ u in Ioi (r * cos θ), behind a ⟨u, r * sin θ⟩ ^ n)
          + 1 / (2 * (n + 1)) * |r * sin θ| ^ (-(n * b))) * r := by
  have hx : r * cos θ ≤ 1 / 4 := by nlinarith [cos_le_one θ]
  have hy : r * sin θ ≠ 0 := mul_ne_zero hr.ne' hs
  have h1 : behind a (point r θ) = r ^ (-a) * max (-cos θ) 0 := by
    rw [behind, norm_point hr.le, show (point r θ).re = r * cos θ from rfl, ← mul_neg,
      mul_div_cancel_left₀ _ hr.ne']
  have h2 : strip b (point r θ) = 0 := by
    rw [strip, show (point r θ).re = r * cos θ from rfl, tent_zero (Or.inl hx), zero_mul]
  have h3 : stripField a b (point r θ) = ((r ^ (-a) * max (-cos θ) 0 : ℝ) : ℂ) := by
    rw [stripField, h1, h2, add_zero]
  have h4 := strip_creep (b := b) hn ha (r * cos θ) hy
  rw [strip_passed b hn hx] at h4
  rw [fluxDensity, h3, show point r θ = ⟨r * cos θ, r * sin θ⟩ from rfl, h4, Complex.norm_real,
    norm_eq_abs, sq_abs]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  have h5 : max (-cos θ) 0 * cos θ = -max (-cos θ) 0 ^ 2 := by
    rcases le_total 0 (cos θ) with h | h
    · rw [max_eq_right (by linarith)]
      simp
    · rw [max_eq_left (by linarith)]
      ring
  have h6 : max (-cos θ) 0 ^ 2 * cos θ = -max (-cos θ) 0 ^ 3 := by
    rw [pow_two, mul_assoc, h5]
    ring
  set m := max (-cos θ) 0
  set N := ∫ u in Ioi (r * cos θ), behind a ⟨u, r * sin θ⟩ ^ n
  set S := 1 / (2 * (n + 1)) * |r * sin θ| ^ (-(n * b))
  linear_combination (-(r ^ (-a)) ^ 2 * r / 2) * h6 - (r ^ (-a) * r * (N + S)) * h5

theorem cos_part : ∫ θ in (-π)..π, max (-cos θ) 0 ^ 2 = π / 2 := by
  have hc : Continuous fun θ : ℝ => max (-cos θ) 0 ^ 2 := by fun_prop
  have hp := pi_pos
  have z : ∀ θ ∈ Icc (-(π / 2)) (π / 2), max (-cos θ) 0 ^ 2 = 0 := fun θ hθ => by
    rw [max_eq_right (by linarith [cos_nonneg_of_mem_Icc hθ])]
    norm_num
  have w1 : ∀ θ ∈ Icc (-π) (-(π / 2)), max (-cos θ) 0 ^ 2 = cos θ ^ 2 := fun θ hθ => by
    have : cos θ ≤ 0 := by
      rw [← cos_neg]
      exact cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.2]) (by linarith [hθ.1])
    rw [max_eq_left (by linarith)]
    ring
  have w2 : ∀ θ ∈ Icc (π / 2) π, max (-cos θ) 0 ^ 2 = cos θ ^ 2 := fun θ hθ => by
    have : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
    rw [max_eq_left (by linarith)]
    ring
  have i1 : ∫ θ in (-π)..(-(π / 2)), max (-cos θ) 0 ^ 2 = ∫ θ in (-π)..(-(π / 2)), cos θ ^ 2 :=
    intervalIntegral.integral_congr fun θ hθ => w1 θ (by rwa [uIcc_of_le (by linarith)] at hθ)
  have i2 : ∫ θ in (-(π / 2))..(π / 2), max (-cos θ) 0 ^ 2 = ∫ θ in (-(π / 2))..(π / 2), 0 :=
    intervalIntegral.integral_congr fun θ hθ => z θ (by rwa [uIcc_of_le (by linarith)] at hθ)
  have i3 : ∫ θ in (π / 2)..π, max (-cos θ) 0 ^ 2 = ∫ θ in (π / 2)..π, cos θ ^ 2 :=
    intervalIntegral.integral_congr fun θ hθ => w2 θ (by rwa [uIcc_of_le (by linarith)] at hθ)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) (-(π / 2)))
      (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-(π / 2)) (π / 2))
      (hc.intervalIntegrable _ _), i1, i2, i3, integral_cos_sq, integral_cos_sq]
  simp
  ring

/-- **Lower bound of the flux**: `Φ(r) ≥ π/(4(n+1))·r^(1-a-nb)` for `r < 1/4`, and the integral
`Φ(r)` exists. -/
theorem strip_flux_ge {a b : ℝ} (hn : 1 < n) (ha : 1 < n * a) (ha2 : n * a < 2) (hb : 0 < b)
    (hb1 : n * b < 1) {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) :
    IntervalIntegrable (fluxDensity 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) r)
      volume (-π) π ∧
    π / (4 * (n + 1)) * r ^ (1 - a - n * b) ≤
      energyFlux 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) r := by
  have hn0 : 0 < n := by linarith
  have hπ : -π ≤ π := by linarith [pi_pos]
  set B := 1 / (2 * (n + 1)) with hB
  have hB0 : 0 < B := by positivity
  set m : ℝ → ℝ := fun θ => max (-cos θ) 0 with hm
  have hm0 : ∀ θ, 0 ≤ m θ := fun θ => le_max_right _ _
  have hm1 : ∀ θ, m θ ≤ 1 := fun θ => max_le (by linarith [neg_one_le_cos θ]) zero_le_one
  set N : ℝ → ℝ := fun θ => ∫ u in Ioi (r * cos θ), behind a ⟨u, r * sin θ⟩ ^ n with hN
  have hN0 : ∀ θ, 0 ≤ N θ := fun θ => integral_nonneg fun u => rpow_nonneg (behind_nonneg a _) _
  have hNle : ∀ θ, sin θ ≠ 0 →
      N θ ≤ 2 ^ (n * a) * (2 / (n * a - 1)) * |r * sin θ| ^ (1 - n * a) := by
    intro θ hs
    have := behind_integrable hn0 ha (mul_ne_zero hr.ne' hs)
    exact (setIntegral_le_integral this.1
      (Eventually.of_forall fun u => rpow_nonneg (behind_nonneg a _) _)).trans this.2
  have hNm : Measurable N := by
    have hg : Measurable fun w : ℝ × ℝ => behind a ⟨w.2, r * sin w.1⟩ ^ n := by
      exact ((behind_measurable a).comp (Complex.equivRealProdCLM.symm.continuous.measurable.comp
        (by fun_prop : Measurable fun w : ℝ × ℝ => (w.2, r * sin w.1)))).pow_const n
    have hS : MeasurableSet {w : ℝ × ℝ | r * cos w.1 < w.2} :=
      measurableSet_lt (by fun_prop) measurable_snd
    have := (hg.indicator hS).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
    convert this.measurable using 1
    funext θ
    rw [hN]
    dsimp only
    rw [← integral_indicator measurableSet_Ioi]
    rfl
  set g : ℝ → ℝ := fun θ => (r ^ (-a)) ^ 2 * m θ ^ 3 / 2 * r
    + r ^ (-a) * m θ ^ 2 * (N θ + B * |r * sin θ| ^ (-(n * b))) * r with hg
  have hgm : Measurable g := by
    have : Measurable m := by
      rw [hm]
      fun_prop
    fun_prop
  have e : ∀ᵐ θ : ℝ,
      fluxDensity 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) r θ = g θ := by
    filter_upwards [ae_sin_ne_zero] with θ hs using strip_density hn0 ha hr hr4 hs
  have j1 := (sine_integral_le (p := 2 - n * a) (by linarith) (by linarith)).1
  have j2 := (sine_integral_le (p := 1 - n * b) (by linarith) (by nlinarith)).1
  have hgi : IntervalIntegrable g volume (-π) π := by
    set K := 2 ^ (n * a) * (2 / (n * a - 1)) * r ^ (1 - n * a) with hK
    refine ((intervalIntegrable_const (c := (r ^ (-a)) ^ 2 / 2 * r)).add
      ((j1.const_mul (r ^ (-a) * r * K)).add
        (j2.const_mul (r ^ (-a) * r * (B * r ^ (-(n * b))))))).mono_fun'
      hgm.aestronglyMeasurable ?_
    rw [uIoc_of_le hπ]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [ae_sin_ne_zero] with θ hs _
    have h1 := hNle θ hs
    rw [abs_mul, abs_of_pos hr, mul_rpow hr.le (abs_nonneg _)] at h1
    have h0 : 0 ≤ g θ := by
      have := hm0 θ
      have := hN0 θ
      rw [hg]
      positivity
    rw [norm_eq_abs, abs_of_nonneg h0, hg]
    dsimp only
    rw [abs_mul, abs_of_pos hr, mul_rpow hr.le (abs_nonneg _),
      show 2 - n * a - 1 = 1 - n * a by ring, show 1 - n * b - 1 = -(n * b) by ring]
    have h2 : m θ ^ 3 ≤ 1 := pow_le_one₀ (hm0 θ) (hm1 θ)
    have h3 : m θ ^ 2 ≤ 1 := pow_le_one₀ (hm0 θ) (hm1 θ)
    have h4 := hN0 θ
    have s1 : (r ^ (-a)) ^ 2 * m θ ^ 3 / 2 * r ≤ (r ^ (-a)) ^ 2 * 1 / 2 * r := by gcongr
    have s2 : r ^ (-a) * m θ ^ 2 * (N θ + B * (r ^ (-(n * b)) * |sin θ| ^ (-(n * b)))) * r
        ≤ r ^ (-a) * 1 *
          (2 ^ (n * a) * (2 / (n * a - 1)) * (r ^ (1 - n * a) * |sin θ| ^ (1 - n * a))
            + B * (r ^ (-(n * b)) * |sin θ| ^ (-(n * b)))) * r := by gcongr
    refine (add_le_add s1 s2).trans_eq ?_
    rw [hK]
    ring
  refine ⟨hgi.congr_ae (ae_restrict_of_ae (e.mono fun θ h => h.symm)), ?_⟩
  rw [energyFlux, intervalIntegral.integral_congr_ae (e.mono fun θ h _ => h)]
  have h1 : π / (4 * (n + 1)) * r ^ (1 - a - n * b) =
      ∫ θ in (-π)..π, B * r ^ (1 - a - n * b) * m θ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, cos_part, hB]
    field_simp
    ring
  have hc : Continuous fun θ => B * r ^ (1 - a - n * b) * m θ ^ 2 := by
    rw [hm]
    fun_prop
  rw [h1]
  refine intervalIntegral.integral_mono_ae hπ (hc.intervalIntegrable _ _) hgi ?_
  filter_upwards [ae_sin_ne_zero] with θ hs
  have h2 : r ^ (1 - a - n * b) = r ^ (-a) * r ^ (-(n * b)) * r := by
    rw [← rpow_add hr, ← rpow_add_one hr.ne']
    congr 1
    ring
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
        have : y ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [← sq_abs y]
          gcongr
        linarith
      rw [setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
        rw [strip, tent_zero (Or.inr (h2.trans (le_of_lt hu))), zero_mul, zero_rpow hn0.ne']]
      positivity
    · refine (setIntegral_le_integral (strip_integrable b hn0 y).1
        (Eventually.of_forall fun u => rpow_nonneg (strip_nonneg b _) _)).trans ?_
      rw [(strip_integrable b hn0 y).2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact rpow_le_rpow_of_nonpos (by norm_num) h (by nlinarith)

theorem integrable_abs_line {e : ℝ} (he : e < 1) :
    IntegrableOn (fun x : ℝ => |x| ^ (-e)) (Icc (-1) 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact intervalIntegrable_abs_rpow (by linarith) (-1) 1

/-- **The dissipation of the field is finite**: `|τ|^(n+1)` is integrable over the disc of radius
1. -/
theorem strip_dissipation {a b : ℝ} (hn : 0 < n) (ha0 : 0 < a) (ha : (n + 1) * a < 2)
    (hb : (n + 1) * b < 1) :
    IntegrableOn (fun p : ℝ × ℝ => ‖stripField a b ⟨p.1, p.2⟩‖ ^ (n + 1))
      {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
  have hsub : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := fun p hp => by
    have h : p.1 ^ 2 + p.2 ^ 2 ≤ 1 := hp
    exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2])),
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1]))⟩
  refine IntegrableOn.mono_set ?_ hsub
  set e := (n + 1) * a / 2 with he
  have i1 : IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (-e) * |p.2| ^ (-e))
      (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have := integrable_abs_line (show e < 1 by rw [he]; linarith)
    exact this.mul_prod this
  have i2 : IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) * |p.2| ^ (-((n + 1) * b)))
      (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrable_const (μ := volume.restrict (Icc (-1 : ℝ) 1)) (1 : ℝ)).mul_prod
      (integrable_abs_line hb)
  have hm : Measurable fun p : ℝ × ℝ => ‖stripField a b ⟨p.1, p.2⟩‖ ^ (n + 1) := by
    have h2 : Measurable (strip b) := by
      have := tent_continuous.measurable
      unfold strip
      fun_prop
    simp only [norm_stripField]
    exact (((behind_measurable a).add h2).comp
      Complex.equivRealProdCLM.symm.continuous.measurable).pow_const _
  refine (i1.add i2).mono' hm.aestronglyMeasurable ?_
  have l1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : ℝ))
  filter_upwards [ae_restrict_of_ae l1, ae_restrict_of_ae ae_line] with p hp1 hp2
  have hn1 : 0 < n + 1 := by linarith
  have q1 := abs_pos.2 hp1
  have q2 := abs_pos.2 hp2
  rw [norm_stripField, add_rpow_split a b hn1, norm_eq_abs,
    abs_of_nonneg
      (add_nonneg (rpow_nonneg (behind_nonneg a _) _) (rpow_nonneg (strip_nonneg b _) _))]
  refine add_le_add ?_ ?_
  · have h1 := rpow_le_rpow (behind_nonneg a ⟨p.1, p.2⟩) (behind_le a ⟨p.1, p.2⟩) hn1.le
    have h2 : (|p.1| * |p.2|) ^ (1 / 2 : ℝ) ≤ ‖(⟨p.1, p.2⟩ : ℂ)‖ := by
      rw [norm_line, ← sqrt_eq_rpow]
      refine sqrt_le_sqrt ?_
      nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg (|p.1| - |p.2|), mul_pos q1 q2]
    refine h1.trans ?_
    rw [← rpow_mul (norm_nonneg _)]
    refine (rpow_le_rpow_of_nonpos (by positivity) h2 (by nlinarith)).trans_eq ?_
    rw [← rpow_mul (by positivity), mul_rpow q1.le q2.le, he]
    ring_nf
  · have h1 := rpow_le_rpow (strip_nonneg b ⟨p.1, p.2⟩) (strip_le b ⟨p.1, p.2⟩) hn1.le
    refine h1.trans_eq ?_
    dsimp only
    rw [← rpow_mul (abs_nonneg _), one_mul]
    ring_nf

/-- **No envelope**: no function of the distance that does not increase lies above the stress. -/
theorem strip_no_envelope {a b : ℝ} (hb : 0 < b) (T : ℝ → ℝ) (hT : AntitoneOn T (Ioc 0 1)) :
    ¬∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ 1 → ‖stripField a b z‖ ≤ T ‖z‖ := by
  intro H
  have h0 : Tendsto (fun y : ℝ => y ^ (-b)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  obtain ⟨y, hy, hy2⟩ :=
    ((h0.eventually_gt_atTop (T (1 / 2))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have h1 : ‖(⟨1 / 2, y⟩ : ℂ)‖ ≤ 1 := by
    rw [norm_line]
    exact sqrt_le_one.2 (by nlinarith [hy2.1, hy2.2])
  have h2 : (1 / 2 : ℝ) ≤ ‖(⟨1 / 2, y⟩ : ℂ)‖ := by
    rw [norm_line]
    exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
  have h3 := H ⟨1 / 2, y⟩ hy2.1.ne' h1
  have h4 := hT ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ h2
  rw [norm_stripField, behind_zero a (by norm_num), zero_add, strip] at h3
  norm_num [tent, abs_of_pos hy2.1] at h3 h4 hy
  linarith

/-- **Finite dissipation of the field does not replace condition 3.** Let `n > 1` and
`1/n < a < 2/(n+1)`, `b < 1/(n+1)`, `a + n·b > 1`. Then the field satisfies conditions 1 and 2 of T1
in the disc of radius 1 and has a finite dissipation there, no envelope exists, and the flux grows
without bound. -/
theorem finite_dissipation_not_enough {a b : ℝ} (hn : 1 < n) (ha : 1 < n * a)
    (ha2 : (n + 1) * a < 2) (hb1 : (n + 1) * b < 1) (hab : 1 < a + n * b) :
    IsSteadyCreep 1 1 n 1 (stripField a b) (frontCreep 1 1 n (stripField a b)) ∧
    IntegrableOn (fun p : ℝ × ℝ => ‖stripField a b ⟨p.1, p.2⟩‖ ^ (n + 1))
      {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
    (∀ T : ℝ → ℝ, AntitoneOn T (Ioc 0 1) →
      ¬∀ z : ℂ, z.im ≠ 0 → ‖z‖ ≤ 1 → ‖stripField a b z‖ ≤ T ‖z‖) ∧
    Tendsto (energyFlux 1 (stripField a b) (frontCreep 1 1 n (stripField a b)))
      (𝓝[>] 0) atTop := by
  have ha0 : 0 < a := by
    by_contra h
    nlinarith
  have ha1 : a < 1 := by nlinarith
  have hb : 0 < b := by
    by_contra h
    nlinarith
  refine ⟨strip_steady hn.le ha hb, strip_dissipation (by linarith) ha0 ha2 hb1,
    fun T hT => strip_no_envelope hb T hT, ?_⟩
  have h0 : Tendsto (fun r : ℝ => π / (4 * (n + 1)) * r ^ (1 - a - n * b)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop (by have := pi_pos; positivity)
  refine tendsto_atTop_mono' _ ?_ h0
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
  exact (strip_flux_ge hn ha (by linarith) hb (by linarith) hr.1 hr.2).2

/-- **For every `n > 1` such a field exists**, also for `n ≥ 3`. -/
theorem exists_strip (hn : 1 < n) :
    ∃ a b : ℝ, 1 < n * a ∧ (n + 1) * a < 2 ∧ (n + 1) * b < 1 ∧ 1 < a + n * b := by
  have h1 : 0 < n + 1 := by linarith
  obtain ⟨t, ht, ht1⟩ : ∃ t : ℝ, max ((n + 1) / (2 * n)) ((n + 1) / (n + 2)) < t ∧ t < 1 :=
    exists_between (max_lt ((div_lt_one (by linarith)).2 (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith)))
  have t1 := (div_lt_iff₀ (by linarith)).1 ((le_max_left _ _).trans_lt ht)
  have t2 := (div_lt_iff₀ (by linarith)).1 ((le_max_right _ _).trans_lt ht)
  refine ⟨2 * t / (n + 1), t / (n + 1), ?_, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, lt_div_iff₀ h1]
    linarith
  · rw [mul_div_cancel₀ _ h1.ne']
    linarith
  · rw [mul_div_cancel₀ _ h1.ne']
    exact ht1
  · rw [← mul_div_assoc, ← add_div, lt_div_iff₀ h1]
    linarith

/-- The field is not in equilibrium: with `τ_yz = 0` the stress `τ_xz` would have to be constant
along `x`, and at `x = 3/8` it has the slope `4·|y|^(-b)`. -/
theorem strip_gradient (a b : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun x : ℝ => (stripField a b ⟨x, y⟩).re) (4 * |y| ^ (-b)) (3 / 8) ∧
    0 < 4 * |y| ^ (-b) := by
  have hy0 := abs_pos.2 hy
  refine ⟨?_, by positivity⟩
  have h : HasDerivAt (fun x : ℝ => (4 * x - 1) * |y| ^ (-b)) (4 * |y| ^ (-b)) (3 / 8) := by
    have := (((hasDerivAt_id' (3 / 8 : ℝ)).const_mul 4).sub_const 1).mul_const (|y| ^ (-b))
    simpa using this
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (1 / 4 : ℝ) < 3 / 8 by norm_num)
    (show (3 / 8 : ℝ) < 1 / 2 by norm_num)] with x hx
  have h1 : behind a ⟨x, y⟩ = 0 := behind_zero a (le_of_lt (by linarith [hx.1] : (0 : ℝ) < x))
  have h2 : tent x = 4 * x - 1 := by
    unfold tent
    rw [abs_of_nonpos (by linarith [hx.2]), max_eq_left (by linarith [hx.1])]
    ring
  simp only [stripField, h1, strip, h2, zero_add, Complex.ofReal_re]

end CrackTipNotes
