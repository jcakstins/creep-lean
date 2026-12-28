module

public import Part1.Damage

/-!
# Topic 1, Part F — sensitivity of damage per dwell to the creep rate

Question: across the scatter band of creep rates, is the fastest creep law the worst case for
creep damage per dwell?

Proved here:

* `F0` the "creep clock". For Norton creep the relaxed stress depends on the creep coefficient
  `A` and time `t` only through `A·t`, and
  `d_c = (1/(C·A^n₁)) · ∫₀^{A·T} S(u)^p du` with `p = n(1−n₁) + m₁`.
* `F1` the sensitivity formula `∂d_c/∂A = (T·ḋ_end − n₁·d_c)/A`.
* `F2`, `F6`–`F8` if ductility does not depend on strain rate (for example on a lower shelf),
  faster creep never gives less damage. `F6` is the general statement: for any creep law
  `k·φ(σ)`, with or without primary load, anything that accumulates in proportion to creep can
  only increase with `k`.
* `F3` for long dwells and rate-dependent ductility, the derivative in `F1` is negative.
* `F4` damage per dwell rises with `A` to a single maximum and then falls.
* `F5` the maximum is where the stress has relaxed to a fixed fraction `x*` of `σ₀`, and `x*`
  depends only on the exponents `n`, `n₁`, `m₁`.
* `F9` the master curve: `d_c = dwellRefDamage · masterCurve(σ(T)/σ₀)`. The reference damage
  holds no creep law, and the creep coefficient enters only through the relaxation ratio.
* `F10` a bound that needs no creep coefficient: `d_c ≤ dwellRefDamage · masterCurve(x*)`,
  with equality exactly at the worst case of `F5`. `x*` is the single root in `(0, 1)` of an
  explicit equation in the exponents.
* `F11`, `F12` the ductility with the R5-form lower branch, or with constant shelves, gives at
  most the damage without shelves (plus, for an upper shelf, the creep strain over that
  shelf), and at most the lower-shelf estimate.

`F3`–`F5` are proved on a dimensionless clock `y = 1 + k·A·T` with `k = (n−1)·(E/Z)·σ₀^(n−1)`.
The derivative in `F1` is a positive multiple of `sensFun b n₁ y`, a function of one variable
with `b = (n(1−n₁) + m₁)/(n−1)`. Its sign pattern is elementary: negative for large `y`
(`sensFun_eventually_neg`), and for `0 < n₁ < 1` positive up to a single root and negative
beyond it (`sensFun_single_root`). `F9` and `F10` use the same clock read as a relaxation
ratio, `y = (σ(T)/σ₀)^(1−n)` (`relaxRatio_rpow`, `sensFun_ratio_eq`).

`modelling-review.md` gives the size of the effect with published 316H constants. It is small in
typical AGR conditions.
-/

@[expose] public section

open Set Filter Topology

namespace Part1

/-! ### The creep clock -/

/-- **F0a.** The Norton relaxation depends on `A` and `t` only through `A·t`. -/
theorem nortonRelax_eq_clock (E A n Z σ₀ t : ℝ) :
    nortonRelax E A n Z σ₀ t = relaxClock E n Z σ₀ (A * t) := by
  unfold nortonRelax relaxClock
  congr 2
  ring

section clock
variable {E n Z σ₀ : ℝ}

theorem clock_base_pos (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) {u : ℝ}
    (hu : 0 ≤ u) : 0 < σ₀ ^ (1 - n) + (n - 1) * (E / Z) * u := by
  have h1 : 0 < σ₀ ^ (1 - n) := Real.rpow_pos_of_pos hσ₀ _
  have h2 : 0 ≤ (n - 1) * (E / Z) * u :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hn.le) (by positivity)) hu
  linarith

theorem relaxClock_pos (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) {u : ℝ}
    (hu : 0 ≤ u) : 0 < relaxClock E n Z σ₀ u :=
  Real.rpow_pos_of_pos (clock_base_pos hE hn hZ hσ₀ hu) _

/-- The integrand `S(u)^p` is continuous on the open set where the base is positive. -/
theorem clock_integrand_continuousOn (p : ℝ) :
    ContinuousOn (fun u => relaxClock E n Z σ₀ u ^ p)
      {u | 0 < σ₀ ^ (1 - n) + (n - 1) * (E / Z) * u} := by
  unfold relaxClock
  refine ContinuousOn.rpow_const ?_ (fun u hu => Or.inl (Real.rpow_pos_of_pos hu _).ne')
  exact ContinuousOn.rpow_const (by fun_prop) (fun u hu => Or.inl (ne_of_gt hu))

theorem clock_open : IsOpen {u : ℝ | 0 < σ₀ ^ (1 - n) + (n - 1) * (E / Z) * u} :=
  isOpen_lt continuous_const (by fun_prop)

theorem clock_integrable (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (p : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun u => relaxClock E n Z σ₀ u ^ p) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine (clock_integrand_continuousOn p).mono ?_
  intro u hu
  have : 0 ≤ u := (le_min ha hb).trans hu.1
  exact clock_base_pos hE hn hZ hσ₀ this

end clock

/-- **F0 (clock form of the damage).** `d_c = (1/(C·A^n₁)) · ∫₀^{A·T} S(u)^p du`, where
`S = relaxClock` and `p = n(1−n₁) + m₁`. The creep coefficient enters in two places only: the
upper limit `A·T` (more creep in the same time) and the factor `A^(−n₁)` (higher ductility at
the higher strain rate). -/
theorem nortonSmdeDamage_clock {E A n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) :
    nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ =
      1 / (C * A ^ n₁) *
        ∫ u in (0 : ℝ)..(A * T), relaxClock E n Z σ₀ u ^ (n * (1 - n₁) + m₁) := by
  set p := n * (1 - n₁) + m₁ with hp
  unfold nortonSmdeDamage dwellDamage
  have hcongr : ∫ t in (0 : ℝ)..T,
      damageRate (smde C n₁ m₁) (norton A n) (nortonRelax E A n Z σ₀ t)
      = ∫ t in (0 : ℝ)..T, A / (C * A ^ n₁) * (fun u => relaxClock E n Z σ₀ u ^ p) (A * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    have hpos : 0 < nortonRelax E A n Z σ₀ t := nortonRelax_pos hE hA hn hZ hσ₀ ht.1
    simp only
    rw [damageRate_smde_norton hA hC hpos, nortonRelax_eq_clock]
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => relaxClock E n Z σ₀ u ^ p) hA.ne',
    mul_zero, smul_eq_mul]
  have h1 : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  field_simp

/-! ### Sensitivity to the creep coefficient -/

/-- **F1 (sensitivity to the creep coefficient `A`).**

    ∂d_c/∂A = (T · ḋ_end − n₁ · d_c) / A,

where `ḋ_end` is the damage rate at the end of the dwell. -/
theorem nortonSmdeDamage_hasDerivAt_A {E A n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) :
    HasDerivAt (fun A' => nortonSmdeDamage E A' n Z σ₀ T C n₁ m₁)
      ((T * damageRate (smde C n₁ m₁) (norton A n) (nortonRelax E A n Z σ₀ T)
          - n₁ * nortonSmdeDamage E A n Z σ₀ T C n₁ m₁) / A) A := by
  set p := n * (1 - n₁) + m₁ with hp
  set g : ℝ → ℝ := fun u => relaxClock E n Z σ₀ u ^ p with hg
  set J : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, g u with hJ
  have hAT : 0 ≤ A * T := mul_nonneg hA.le hT
  have hbase : A * T ∈ {u : ℝ | 0 < σ₀ ^ (1 - n) + (n - 1) * (E / Z) * u} :=
    clock_base_pos hE hn hZ hσ₀ hAT
  -- derivative of J at A·T (fundamental theorem of calculus)
  have hJ' : HasDerivAt J (g (A * T)) (A * T) := by
    refine intervalIntegral.integral_hasDerivAt_right
      (clock_integrable hE hn hZ hσ₀ p le_rfl hAT) ?_ ?_
    · exact (clock_integrand_continuousOn p).stronglyMeasurableAtFilter clock_open _ hbase
    · exact (clock_integrand_continuousOn p).continuousAt (clock_open.mem_nhds hbase)
  have hJc : HasDerivAt (fun A' : ℝ => J (A' * T)) (g (A * T) * T) A := by
    have hin : HasDerivAt (fun A' : ℝ => A' * T) T A := by
      simpa using (hasDerivAt_id A).mul_const T
    exact hJ'.comp A hin
  have hpow : HasDerivAt (fun A' : ℝ => A' ^ (-n₁)) (-n₁ * A ^ (-n₁ - 1)) A :=
    Real.hasDerivAt_rpow_const (Or.inl hA.ne')
  have hprod := (hpow.mul hJc).const_mul (1 / C)
  have hclock : ∀ A' : ℝ, 0 < A' → nortonSmdeDamage E A' n Z σ₀ T C n₁ m₁
      = 1 / (C * A' ^ n₁) * J (A' * T) := fun A' hA' =>
    nortonSmdeDamage_clock hE hA' hn hZ hσ₀ hT hC
  -- the damage agrees with the clock form near A
  have hev : (fun A' => nortonSmdeDamage E A' n Z σ₀ T C n₁ m₁)
      =ᶠ[𝓝 A] fun A' => 1 / C * (A' ^ (-n₁) * J (A' * T)) := by
    filter_upwards [Ioi_mem_nhds hA] with A' hA'
    have hA'pos : 0 < A' := hA'
    rw [hclock A' hA'pos, Real.rpow_neg hA'pos.le]
    have h1 : 0 < A' ^ n₁ := Real.rpow_pos_of_pos hA'pos _
    field_simp
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  -- algebra: match the derivative with the stated formula
  have hposT : 0 < nortonRelax E A n Z σ₀ T := nortonRelax_pos hE hA hn hZ hσ₀ hT
  have hend : damageRate (smde C n₁ m₁) (norton A n) (nortonRelax E A n Z σ₀ T)
      = A / (C * A ^ n₁) * g (A * T) := by
    rw [damageRate_smde_norton hA hC hposT, nortonRelax_eq_clock]
  rw [hend, hclock A hA]
  have h1 : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  have h2 : A ^ (-n₁) = (A ^ n₁)⁻¹ := Real.rpow_neg hA.le _
  have h3 : A ^ (-n₁ - 1) = (A ^ n₁)⁻¹ / A := by
    rw [Real.rpow_sub hA, Real.rpow_one, h2]
  rw [h2, h3]
  field_simp
  ring

/-- **F2 (ductility that does not rise with strain rate: upper-bound creep is conservative).**
If `n₁ ≤ 0`, damage per dwell is non-decreasing in `A`. `n₁ = 0` is a ductility that depends
on stress only. -/
theorem nortonSmdeDamage_mono_A {E n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T) (hC : 0 < C)
    (hn₁ : n₁ ≤ 0) :
    MonotoneOn (fun A => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁) (Ioi 0) := by
  set p := n * (1 - n₁) + m₁ with hp
  intro A₁ hA₁ A₂ hA₂ hA
  have hA₁' : 0 < A₁ := hA₁
  have hA₂' : 0 < A₂ := hA₂
  simp only
  rw [nortonSmdeDamage_clock hE hA₁' hn hZ hσ₀ hT hC,
    nortonSmdeDamage_clock hE hA₂' hn hZ hσ₀ hT hC]
  have h1 : 0 < A₁ ^ n₁ := Real.rpow_pos_of_pos hA₁' _
  have h2 : 0 < A₂ ^ n₁ := Real.rpow_pos_of_pos hA₂' _
  have hpow : A₂ ^ n₁ ≤ A₁ ^ n₁ := Real.rpow_le_rpow_of_nonpos hA₁' hA hn₁
  have hcoef : 1 / (C * A₁ ^ n₁) ≤ 1 / (C * A₂ ^ n₁) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hpow hC.le)
  have h0T₁ : 0 ≤ A₁ * T := mul_nonneg hA₁'.le hT
  have h0T₂ : 0 ≤ A₂ * T := mul_nonneg hA₂'.le hT
  have hle : A₁ * T ≤ A₂ * T := mul_le_mul_of_nonneg_right hA hT
  have hnn : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      0 ≤ ∫ u in a..b, relaxClock E n Z σ₀ u ^ p := by
    intro a b ha hab
    refine intervalIntegral.integral_nonneg hab (fun u hu => ?_)
    exact (Real.rpow_pos_of_pos (relaxClock_pos hE hn hZ hσ₀ (ha.trans hu.1)) _).le
  have hJ : (∫ u in (0 : ℝ)..(A₁ * T), relaxClock E n Z σ₀ u ^ p)
      ≤ ∫ u in (0 : ℝ)..(A₂ * T), relaxClock E n Z σ₀ u ^ p := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (clock_integrable hE hn hZ hσ₀ p le_rfl h0T₁) (clock_integrable hE hn hZ hσ₀ p h0T₁ h0T₂)
    have := hnn (A₁ * T) (A₂ * T) h0T₁ hle
    linarith
  exact mul_le_mul hcoef hJ (hnn 0 (A₁ * T) le_rfl h0T₁) (by positivity)

/-! ### The worst-case creep coefficient -/

/-- A proof device for `F3`–`F5`; no numbered statement mentions it. With `y = 1 + k·A·T` the
dimensionless creep clock, `∂d_c/∂A` is a positive multiple of
`sensFun b n₁ y = (y − 1)·y^(−b) − n₁·∫₁^y s^(−b) ds`, where `b = (n(1−n₁) + m₁)/(n − 1)`. -/
noncomputable def sensFun (b n₁ y : ℝ) : ℝ :=
  (y - 1) * y ^ (-b) - n₁ * ∫ s in (1 : ℝ)..y, s ^ (-b)

/-- A proof device for `F3`–`F5`: the rate `k = (n−1)·(E/Z)·σ₀^(n−1)` of the dimensionless
creep clock `y = 1 + k·u`. -/
noncomputable def clockRate (E n Z σ₀ : ℝ) : ℝ :=
  (n - 1) * (E / Z) * σ₀ ^ (n - 1)

theorem rpow_neg_intervalIntegrable (b : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun s : ℝ => s ^ (-b)) MeasureTheory.volume u v :=
  intervalIntegral.intervalIntegrable_rpow (Or.inr (Set.notMem_uIcc_of_lt hu hv))

/-- `(1 − b)·∫₁^y s^(−b) ds = y^(1−b) − 1`, for every `b` (both sides vanish at `b = 1`). -/
theorem one_sub_mul_integral_rpow_neg (b : ℝ) {y : ℝ} (hy : 0 < y) :
    (1 - b) * ∫ s in (1 : ℝ)..y, s ^ (-b) = y ^ (1 - b) - 1 := by
  by_cases hb : b = 1
  · subst hb
    simp
  · have h0 : (0 : ℝ) ∉ uIcc 1 y := Set.notMem_uIcc_of_lt one_pos hy
    have h2 : (1 - b) ≠ 0 := fun h => hb (by linarith)
    rw [integral_rpow (Or.inr ⟨fun h => hb (by linarith), h0⟩),
      show -b + 1 = 1 - b by ring, Real.one_rpow]
    field_simp

/-- The sensitivity function in the form `1 − y^(−b) − c·∫₁^y s^(−b) ds`, `c = b − 1 + n₁`. -/
theorem sensFun_eq (b n₁ : ℝ) {y : ℝ} (hy : 0 < y) :
    sensFun b n₁ y = 1 - y ^ (-b) - (b - 1 + n₁) * ∫ s in (1 : ℝ)..y, s ^ (-b) := by
  have hid := one_sub_mul_integral_rpow_neg b hy
  have hpow : y ^ (1 - b) = y * y ^ (-b) := by
    rw [show (1 : ℝ) - b = 1 + -b by ring, Real.rpow_add hy, Real.rpow_one]
  rw [hpow] at hid
  unfold sensFun
  linarith

/-- For a long enough clock the sensitivity function is negative. -/
theorem sensFun_eventually_neg {b n₁ : ℝ} (hn₁ : 0 < n₁) (hc : 0 < b - 1 + n₁) :
    ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ y, y₀ ≤ y → sensFun b n₁ y < 0 := by
  rcases le_or_gt b 1 with hb | hb
  · -- `b ≤ 1`: the integral grows at least like `log y`
    have hexp1 : 1 < Real.exp (1 / (b - 1 + n₁)) := Real.one_lt_exp_iff.mpr (by positivity)
    refine ⟨Real.exp (1 / (b - 1 + n₁)), hexp1, ?_⟩
    intro y hy
    have hy1 : 1 < y := lt_of_lt_of_le hexp1 hy
    have hy0 : 0 < y := by linarith
    have hlog : 1 / (b - 1 + n₁) ≤ Real.log y := by
      have := Real.log_le_log (Real.exp_pos _) hy
      rwa [Real.log_exp] at this
    have hJ : Real.log y ≤ ∫ s in (1 : ℝ)..y, s ^ (-b) := by
      have hinv : ∫ s in (1 : ℝ)..y, s ^ (-1 : ℝ) = Real.log y := by
        simp_rw [Real.rpow_neg_one]
        rw [integral_inv_of_pos one_pos hy0, div_one]
      rw [← hinv]
      apply intervalIntegral.integral_mono_on hy1.le
        (rpow_neg_intervalIntegrable 1 one_pos hy0) (rpow_neg_intervalIntegrable b one_pos hy0)
      intro s hs
      exact Real.rpow_le_rpow_of_exponent_le hs.1 (by linarith)
    rw [sensFun_eq b n₁ hy0]
    have hpos : 0 < y ^ (-b) := Real.rpow_pos_of_pos hy0 _
    have h1 : 1 ≤ (b - 1 + n₁) * Real.log y := by
      have := mul_le_mul_of_nonneg_left hlog hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    have h2 : (b - 1 + n₁) * Real.log y ≤ (b - 1 + n₁) * ∫ s in (1 : ℝ)..y, s ^ (-b) :=
      mul_le_mul_of_nonneg_left hJ hc.le
    linarith
  · -- `b > 1`: the first term dies away and the integral stays above its value at `y = 2`
    have hJ2 : 0 < ∫ s in (1 : ℝ)..2, s ^ (-b) :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (rpow_neg_intervalIntegrable b one_pos two_pos)
        (fun s hs => Real.rpow_pos_of_pos (by linarith [hs.1]) _) one_lt_two
    have hε : 0 < n₁ * ∫ s in (1 : ℝ)..2, s ^ (-b) := mul_pos hn₁ hJ2
    have hlim := tendsto_rpow_neg_atTop (show 0 < b - 1 by linarith)
    obtain ⟨a, ha⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max a 2, lt_of_lt_of_le one_lt_two (le_max_right _ _), ?_⟩
    intro y hy
    have hya : a ≤ y := (le_max_left _ _).trans hy
    have hy2 : 2 ≤ y := (le_max_right _ _).trans hy
    have hy0 : 0 < y := by linarith
    have hsmall := ha y hya
    have hJ : ∫ s in (1 : ℝ)..2, s ^ (-b) ≤ ∫ s in (1 : ℝ)..y, s ^ (-b) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (rpow_neg_intervalIntegrable b one_pos two_pos)
        (rpow_neg_intervalIntegrable b two_pos hy0)
      have hnn : 0 ≤ ∫ s in (2 : ℝ)..y, s ^ (-b) :=
        intervalIntegral.integral_nonneg hy2
          (fun s hs => (Real.rpow_pos_of_pos (by linarith [hs.1]) _).le)
      linarith
    have hfirst : (y - 1) * y ^ (-b) ≤ y ^ (-(b - 1)) := by
      have hpos : 0 < y ^ (-b) := Real.rpow_pos_of_pos hy0 _
      have hsplit : y ^ (-(b - 1)) = y * y ^ (-b) := by
        rw [show -(b - 1) = 1 + -b by ring, Real.rpow_add hy0, Real.rpow_one]
      rw [hsplit]
      nlinarith
    unfold sensFun
    have := mul_le_mul_of_nonneg_left hJ hn₁.le
    linarith

/-- The derivative of the sensitivity function. With `c = b − 1 + n₁ > 0` and `n₁ < 1` it is
positive up to `y = 1 + (1 − n₁)/c` and negative beyond. -/
theorem sensFun_hasDerivAt (b n₁ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (sensFun b n₁) (y ^ (-b - 1) * ((1 - n₁) - (b - 1 + n₁) * (y - 1))) y := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ (-b)) (-b * y ^ (-b - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy.ne')
  have hlin : HasDerivAt (fun s : ℝ => s - 1) 1 y := (hasDerivAt_id y).sub_const 1
  have hprod := hlin.mul hpow
  have hcont : ContinuousOn (fun s : ℝ => s ^ (-b)) (Ioi 0) := fun s hs =>
    (Real.continuousAt_rpow_const s (-b) (Or.inl (ne_of_gt hs))).continuousWithinAt
  have hJ : HasDerivAt (fun u => ∫ s in (1 : ℝ)..u, s ^ (-b)) (y ^ (-b)) y :=
    intervalIntegral.integral_hasDerivAt_right (rpow_neg_intervalIntegrable b one_pos hy)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi y hy)
      (Real.continuousAt_rpow_const y (-b) (Or.inl hy.ne'))
  have hall : HasDerivAt (sensFun b n₁)
      (1 * y ^ (-b) + (y - 1) * (-b * y ^ (-b - 1)) - n₁ * y ^ (-b)) y :=
    hprod.sub (hJ.const_mul n₁)
  refine hall.congr_deriv ?_
  have hsplit : y ^ (-b) = y ^ (-b - 1) * y := by
    rw [Real.rpow_sub hy, Real.rpow_one]
    field_simp
  rw [hsplit]
  ring

/-- For `0 < n₁ < 1` and `c = b − 1 + n₁ > 0` the sensitivity function has exactly one root
`y* > 1`: it is positive before the root and negative after it. -/
theorem sensFun_single_root {b n₁ : ℝ} (hn₁ : 0 < n₁) (hn₁1 : n₁ < 1) (hc : 0 < b - 1 + n₁) :
    ∃ ystar : ℝ, 1 < ystar ∧ (∀ y ∈ Ioo 1 ystar, 0 < sensFun b n₁ y) ∧
      sensFun b n₁ ystar = 0 ∧ ∀ y, ystar < y → sensFun b n₁ y < 0 := by
  have hθ : 0 < 1 - n₁ := by linarith
  have hgap : 0 < (1 - n₁) / (b - 1 + n₁) := div_pos hθ hc
  have hcg : (b - 1 + n₁) * ((1 - n₁) / (b - 1 + n₁)) = 1 - n₁ := by field_simp
  -- the turning point
  have hyg1 : (1 : ℝ) < 1 + (1 - n₁) / (b - 1 + n₁) := by linarith
  have hyg0 : (0 : ℝ) < 1 + (1 - n₁) / (b - 1 + n₁) := by linarith
  have hderiv : ∀ y, 0 < y →
      deriv (sensFun b n₁) y = y ^ (-b - 1) * ((1 - n₁) - (b - 1 + n₁) * (y - 1)) :=
    fun y hy => (sensFun_hasDerivAt b n₁ hy).deriv
  have hcontOn : ContinuousOn (sensFun b n₁) (Ioi 0) := fun y hy =>
    (sensFun_hasDerivAt b n₁ hy).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (sensFun b n₁) (Icc 1 (1 + (1 - n₁) / (b - 1 + n₁))) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hcontOn.mono (fun y hy => lt_of_lt_of_le one_pos hy.1))
    intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [hderiv y hy0]
    apply mul_pos (Real.rpow_pos_of_pos hy0 _)
    have : (b - 1 + n₁) * (y - 1) < (b - 1 + n₁) * ((1 - n₁) / (b - 1 + n₁)) :=
      mul_lt_mul_of_pos_left (by linarith [hy.2]) hc
    linarith
  have hanti : StrictAntiOn (sensFun b n₁) (Ici (1 + (1 - n₁) / (b - 1 + n₁))) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (hcontOn.mono (fun y hy => lt_of_lt_of_le hyg0 hy))
    intro y hy
    rw [interior_Ici] at hy
    have hy' : 1 + (1 - n₁) / (b - 1 + n₁) < y := hy
    have hy0 : 0 < y := by linarith
    rw [hderiv y hy0]
    apply mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hy0 _)
    have : (b - 1 + n₁) * ((1 - n₁) / (b - 1 + n₁)) < (b - 1 + n₁) * (y - 1) :=
      mul_lt_mul_of_pos_left (by linarith) hc
    linarith
  have h1 : sensFun b n₁ 1 = 0 := by simp [sensFun]
  have hgpos : 0 < sensFun b n₁ (1 + (1 - n₁) / (b - 1 + n₁)) := by
    have := hmono (left_mem_Icc.mpr hyg1.le) (right_mem_Icc.mpr hyg1.le) hyg1
    rwa [h1] at this
  obtain ⟨y₀, -, hneg⟩ := sensFun_eventually_neg hn₁ hc
  have hy₁neg : sensFun b n₁ (max y₀ (1 + (1 - n₁) / (b - 1 + n₁))) < 0 :=
    hneg _ (le_max_left _ _)
  have hivt := intermediate_value_Icc' (le_max_right y₀ (1 + (1 - n₁) / (b - 1 + n₁)))
    (hcontOn.mono (fun y hy => lt_of_lt_of_le hyg0 hy.1))
  obtain ⟨ystar, hmem, hroot⟩ := hivt ⟨hy₁neg.le, hgpos.le⟩
  refine ⟨ystar, by linarith [hmem.1], ?_, hroot, ?_⟩
  · intro y hy
    rcases le_or_gt y (1 + (1 - n₁) / (b - 1 + n₁)) with hle | hgt
    · have := hmono (left_mem_Icc.mpr hyg1.le) ⟨hy.1.le, hle⟩ hy.1
      rwa [h1] at this
    · have := hanti (show y ∈ Ici _ from hgt.le) (show ystar ∈ Ici _ from hmem.1) hy.2
      rwa [hroot] at this
  · intro y hy
    have := hanti (show ystar ∈ Ici _ from hmem.1) (show y ∈ Ici _ from hmem.1.trans hy.le) hy
    rwa [hroot] at this

section worstCase
variable {E n Z σ₀ : ℝ}

theorem clockRate_pos (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) :
    0 < clockRate E n Z σ₀ := by
  unfold clockRate
  have h1 : 0 < σ₀ ^ (n - 1) := Real.rpow_pos_of_pos hσ₀ _
  have h2 : 0 < n - 1 := by linarith
  positivity

/-- The relaxed stress on the dimensionless clock: `S(u) = σ₀·(1 + k·u)^(1/(1−n))`. -/
theorem relaxClock_eq_mul (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) {u : ℝ}
    (hu : 0 ≤ u) :
    relaxClock E n Z σ₀ u = σ₀ * (1 + clockRate E n Z σ₀ * u) ^ (1 / (1 - n)) := by
  have hk := clockRate_pos hE hn hZ hσ₀
  have hw : 0 < 1 + clockRate E n Z σ₀ * u := by
    have := mul_nonneg hk.le hu
    linarith
  have h1 : σ₀ ^ (1 - n) * σ₀ ^ (n - 1) = 1 := by
    rw [← Real.rpow_add hσ₀, show 1 - n + (n - 1) = 0 by ring, Real.rpow_zero]
  have hbase : σ₀ ^ (1 - n) + (n - 1) * (E / Z) * u
      = σ₀ ^ (1 - n) * (1 + clockRate E n Z σ₀ * u) := by
    unfold clockRate
    calc σ₀ ^ (1 - n) + (n - 1) * (E / Z) * u
        = σ₀ ^ (1 - n) + (n - 1) * (E / Z) * u * (σ₀ ^ (1 - n) * σ₀ ^ (n - 1)) := by
          rw [h1, mul_one]
      _ = σ₀ ^ (1 - n) * (1 + (n - 1) * (E / Z) * σ₀ ^ (n - 1) * u) := by ring
  have h2 : (1 - n) * (1 / (1 - n)) = 1 := by
    have : (1 - n) ≠ 0 := by
      intro h
      linarith
    field_simp
  unfold relaxClock
  rw [hbase, Real.mul_rpow (Real.rpow_pos_of_pos hσ₀ _).le hw.le, ← Real.rpow_mul hσ₀.le, h2,
    Real.rpow_one]

/-- The clock integrand as a power of the dimensionless clock:
`S(u)^p = σ₀^p·(1 + k·u)^(−p/(n−1))`. -/
theorem relaxClock_rpow_eq (p : ℝ) (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀)
    {u : ℝ} (hu : 0 ≤ u) :
    relaxClock E n Z σ₀ u ^ p
      = σ₀ ^ p * (1 + clockRate E n Z σ₀ * u) ^ (-(p / (n - 1))) := by
  have hk := clockRate_pos hE hn hZ hσ₀
  have hw : 0 < 1 + clockRate E n Z σ₀ * u := by
    have := mul_nonneg hk.le hu
    linarith
  have hexp : 1 / (1 - n) * p = -(p / (n - 1)) := by
    have h1 : (1 - n) ≠ 0 := by
      intro h
      linarith
    have h2 : (n - 1) ≠ 0 := by
      intro h
      linarith
    field_simp
    ring
  rw [relaxClock_eq_mul hE hn hZ hσ₀ hu, Real.mul_rpow hσ₀.le (Real.rpow_pos_of_pos hw _).le,
    ← Real.rpow_mul hw.le, hexp]

/-- The clock integral in the dimensionless variable `s = 1 + k·u`. -/
theorem clock_integral_eq (p : ℝ) (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ u in (0 : ℝ)..x, relaxClock E n Z σ₀ u ^ p
      = σ₀ ^ p / clockRate E n Z σ₀ *
        ∫ s in (1 : ℝ)..(1 + clockRate E n Z σ₀ * x), s ^ (-(p / (n - 1))) := by
  have hk := clockRate_pos hE hn hZ hσ₀
  have hcongr : ∫ u in (0 : ℝ)..x, relaxClock E n Z σ₀ u ^ p
      = ∫ u in (0 : ℝ)..x,
          σ₀ ^ p * (fun s : ℝ => s ^ (-(p / (n - 1)))) (1 + clockRate E n Z σ₀ * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hx] at hu
    exact relaxClock_rpow_eq p hE hn hZ hσ₀ hu.1
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul (fun s : ℝ => s ^ (-(p / (n - 1)))) hk.ne' 1,
    mul_zero, add_zero, smul_eq_mul]
  field_simp

end worstCase

/-- `F1` in the dimensionless clock: `∂d_c/∂A` is a positive multiple of the sensitivity
function at `y = 1 + k·A·T`. -/
theorem nortonSmdeDamage_hasDerivAt_A_sens {E A n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) :
    HasDerivAt (fun A' => nortonSmdeDamage E A' n Z σ₀ T C n₁ m₁)
      (σ₀ ^ (n * (1 - n₁) + m₁) / (C * clockRate E n Z σ₀ * A ^ n₁ * A) *
        sensFun ((n * (1 - n₁) + m₁) / (n - 1)) n₁ (1 + clockRate E n Z σ₀ * (A * T))) A := by
  have hk : 0 < clockRate E n Z σ₀ := clockRate_pos hE hn hZ hσ₀
  have hAT : 0 ≤ A * T := mul_nonneg hA.le hT
  refine (nortonSmdeDamage_hasDerivAt_A (n₁ := n₁) (m₁ := m₁) hE hA hn hZ hσ₀ hT hC).congr_deriv ?_
  have hposT : 0 < nortonRelax E A n Z σ₀ T := nortonRelax_pos hE hA hn hZ hσ₀ hT
  rw [damageRate_smde_norton hA hC hposT, nortonRelax_eq_clock,
    nortonSmdeDamage_clock hE hA hn hZ hσ₀ hT hC,
    relaxClock_rpow_eq (n * (1 - n₁) + m₁) hE hn hZ hσ₀ hAT,
    clock_integral_eq (n * (1 - n₁) + m₁) hE hn hZ hσ₀ hAT]
  unfold sensFun
  have h1 : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  rw [show 1 + clockRate E n Z σ₀ * (A * T) - 1 = clockRate E n Z σ₀ * (A * T) by ring]
  field_simp

/-- The coefficient in front of the sensitivity function is positive. -/
theorem sens_coeff_pos {E A n Z σ₀ C n₁ : ℝ} (p : ℝ)
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hC : 0 < C) :
    0 < σ₀ ^ p / (C * clockRate E n Z σ₀ * A ^ n₁ * A) := by
  have hk : 0 < clockRate E n Z σ₀ := clockRate_pos hE hn hZ hσ₀
  have h1 : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  have h2 : 0 < σ₀ ^ p := Real.rpow_pos_of_pos hσ₀ _
  positivity

/-- If the sensitivity function is positive before `y*` and negative after it, the damage per
dwell rises with `A` up to `A* = (y* − 1)/(k·T)` and falls beyond it. -/
theorem nortonSmdeDamage_unimodal_of_root {E n Z σ₀ T C n₁ m₁ ystar : ℝ}
    (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C)
    (h1 : 1 < ystar)
    (hpos : ∀ y ∈ Ioo 1 ystar, 0 < sensFun ((n * (1 - n₁) + m₁) / (n - 1)) n₁ y)
    (hneg : ∀ y, ystar < y → sensFun ((n * (1 - n₁) + m₁) / (n - 1)) n₁ y < 0) :
    StrictMonoOn (fun A => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁)
        (Ioc 0 ((ystar - 1) / (clockRate E n Z σ₀ * T))) ∧
      StrictAntiOn (fun A => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁)
        (Ici ((ystar - 1) / (clockRate E n Z σ₀ * T))) := by
  have hk : 0 < clockRate E n Z σ₀ := clockRate_pos hE hn hZ hσ₀
  have hkT : 0 < clockRate E n Z σ₀ * T := mul_pos hk hT
  have hAstar0 : 0 < (ystar - 1) / (clockRate E n Z σ₀ * T) := div_pos (by linarith) hkT
  have hval : clockRate E n Z σ₀ * T * ((ystar - 1) / (clockRate E n Z σ₀ * T)) = ystar - 1 := by
    field_simp
  have hD := fun (A : ℝ) (hA : 0 < A) =>
    nortonSmdeDamage_hasDerivAt_A_sens (n₁ := n₁) (m₁ := m₁) hE hA hn hZ hσ₀ hT.le hC
  have hcont : ContinuousOn (fun A => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁) (Ioi 0) :=
    fun A hA => (hD A hA).continuousAt.continuousWithinAt
  have hy : ∀ A : ℝ, 1 + clockRate E n Z σ₀ * (A * T) = 1 + clockRate E n Z σ₀ * T * A :=
    fun A => by ring
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (hcont.mono (fun A hA => hA.1))
    intro A hA
    rw [interior_Ioc] at hA
    rw [(hD A hA.1).deriv]
    apply mul_pos (sens_coeff_pos _ hE hA.1 hn hZ hσ₀ hC)
    apply hpos
    have hlt : clockRate E n Z σ₀ * T * A
        < clockRate E n Z σ₀ * T * ((ystar - 1) / (clockRate E n Z σ₀ * T)) :=
      mul_lt_mul_of_pos_left hA.2 hkT
    have hgt : 0 < clockRate E n Z σ₀ * T * A := mul_pos hkT hA.1
    rw [hy]
    exact ⟨by linarith, by linarith⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (hcont.mono (fun A hA => lt_of_lt_of_le hAstar0 hA))
    intro A hA
    rw [interior_Ici] at hA
    have hA' : (ystar - 1) / (clockRate E n Z σ₀ * T) < A := hA
    have hA0 : 0 < A := hAstar0.trans hA'
    rw [(hD A hA0).deriv]
    apply mul_neg_of_pos_of_neg (sens_coeff_pos _ hE hA0 hn hZ hσ₀ hC)
    apply hneg
    have hlt : clockRate E n Z σ₀ * T * ((ystar - 1) / (clockRate E n Z σ₀ * T))
        < clockRate E n Z σ₀ * T * A :=
      mul_lt_mul_of_pos_left hA' hkT
    rw [hy]
    linarith

/-- The exponent combination `c = b − 1 + n₁` equals `(1 + m₁ − n₁)/(n − 1)`. -/
theorem sens_exponent_eq {n n₁ m₁ : ℝ} (hn : 1 < n) :
    (n * (1 - n₁) + m₁) / (n - 1) - 1 + n₁ = (1 + m₁ - n₁) / (n - 1) := by
  have h : (n - 1) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- The stress has relaxed to `y*^(1/(1−n))·σ₀` by the end of the dwell exactly when the creep
coefficient is `(y* − 1)/(k·T)`, the value at which the dimensionless clock reads `y*`. -/
theorem nortonRelax_eq_iff_worst {E A n Z σ₀ T ystar : ℝ} (hE : 0 < E) (hA : 0 < A)
    (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (h1 : 1 < ystar) :
    nortonRelax E A n Z σ₀ T = ystar ^ (1 / (1 - n)) * σ₀
      ↔ A = (ystar - 1) / (clockRate E n Z σ₀ * T) := by
  have hk : 0 < clockRate E n Z σ₀ := clockRate_pos hE hn hZ hσ₀
  have hkT : 0 < clockRate E n Z σ₀ * T := mul_pos hk hT
  have hexp : 1 / (1 - n) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  have hval : clockRate E n Z σ₀ * T * ((ystar - 1) / (clockRate E n Z σ₀ * T)) = ystar - 1 := by
    field_simp
  have hy0 : 0 < 1 + clockRate E n Z σ₀ * (A * T) := by
    have := mul_pos hk (mul_pos hA hT)
    linarith
  rw [nortonRelax_eq_clock, relaxClock_eq_mul hE hn hZ hσ₀ (mul_nonneg hA.le hT.le),
    mul_comm σ₀, mul_left_inj' hσ₀.ne', Real.rpow_left_inj hy0.le (by linarith) hexp.ne]
  constructor
  · intro h
    have h' : clockRate E n Z σ₀ * T * A
        = clockRate E n Z σ₀ * T * ((ystar - 1) / (clockRate E n Z σ₀ * T)) := by
      rw [hval]
      linarith
    exact mul_left_cancel₀ hkT.ne' h'
  · intro h
    rw [h, show clockRate E n Z σ₀ * ((ystar - 1) / (clockRate E n Z σ₀ * T) * T)
      = clockRate E n Z σ₀ * T * ((ystar - 1) / (clockRate E n Z σ₀ * T)) by ring, hval]
    ring

/-- **F3 (long dwells: at a given creep coefficient, faster creep gives less damage).**
If ductility rises with strain rate (`0 < n₁ < 1 + m₁`), then for each creep coefficient `A`
there is a dwell length beyond which the derivative of damage per dwell with respect to `A`
is negative. The threshold `T₀` depends on `A` and the other parameters. -/
theorem nortonSmdeDamage_deriv_A_neg_of_long_dwell {E A n Z σ₀ C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hC : 0 < C)
    (hn₁ : 0 < n₁) (hn₁m : n₁ < 1 + m₁) :
    ∃ T₀, ∀ T ≥ T₀, deriv (fun A' => nortonSmdeDamage E A' n Z σ₀ T C n₁ m₁) A < 0 := by
  have hk : 0 < clockRate E n Z σ₀ := clockRate_pos hE hn hZ hσ₀
  have hc : 0 < (n * (1 - n₁) + m₁) / (n - 1) - 1 + n₁ := by
    rw [sens_exponent_eq hn]
    exact div_pos (by linarith) (by linarith)
  obtain ⟨y₀, hy₀1, hneg⟩ := sensFun_eventually_neg hn₁ hc
  have hkA : 0 < clockRate E n Z σ₀ * A := mul_pos hk hA
  have hval : clockRate E n Z σ₀ * A * ((y₀ - 1) / (clockRate E n Z σ₀ * A)) = y₀ - 1 := by
    field_simp
  refine ⟨(y₀ - 1) / (clockRate E n Z σ₀ * A), fun T hT => ?_⟩
  have hT0 : 0 ≤ T := le_trans (div_pos (by linarith) hkA).le hT
  rw [(nortonSmdeDamage_hasDerivAt_A_sens (n₁ := n₁) (m₁ := m₁) hE hA hn hZ hσ₀ hT0 hC).deriv]
  apply mul_neg_of_pos_of_neg (sens_coeff_pos _ hE hA hn hZ hσ₀ hC)
  apply hneg
  have hle : clockRate E n Z σ₀ * A * ((y₀ - 1) / (clockRate E n Z σ₀ * A))
      ≤ clockRate E n Z σ₀ * A * T := mul_le_mul_of_nonneg_left hT hkA.le
  rw [show 1 + clockRate E n Z σ₀ * (A * T) = 1 + clockRate E n Z σ₀ * A * T by ring]
  linarith

/-- **F4 (unimodality).** For `0 < n₁ < 1` and `m₁ ≥ 0`, damage per dwell rises with `A` up to
a single worst-case value `A*` and falls beyond it. Over a creep-rate scatter band
`[A_lo, A_hi]` the worst case is therefore `A*` whenever `A*` lies inside the band. -/
theorem nortonSmdeDamage_unimodal_A {E n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C)
    (hn₁ : 0 < n₁) (hn₁1 : n₁ < 1) (hm₁ : 0 ≤ m₁) :
    ∃ Astar > 0,
      StrictMonoOn (fun A => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁) (Ioc 0 Astar) ∧
        StrictAntiOn (fun A => nortonSmdeDamage E A n Z σ₀ T C n₁ m₁) (Ici Astar) := by
  have hc : 0 < (n * (1 - n₁) + m₁) / (n - 1) - 1 + n₁ := by
    rw [sens_exponent_eq hn]
    exact div_pos (by linarith) (by linarith)
  obtain ⟨ystar, h1, hpos, -, hneg⟩ := sensFun_single_root hn₁ hn₁1 hc
  have hk : 0 < clockRate E n Z σ₀ := clockRate_pos hE hn hZ hσ₀
  exact ⟨(ystar - 1) / (clockRate E n Z σ₀ * T), div_pos (by linarith) (mul_pos hk hT),
    nortonSmdeDamage_unimodal_of_root hE hn hZ hσ₀ hT hC h1 hpos hneg⟩

/-- **F5 (the worst case is a fixed relaxation ratio).** There is a number `x* ∈ (0, 1)`
depending only on the exponents `n, n₁, m₁` (not on `E, Z, σ₀, T, C`) such that a creep
coefficient `A` maximises damage per dwell exactly when it relaxes the stress to `x*·σ₀` by
the end of the dwell. -/
theorem worst_case_relaxation_ratio {n n₁ m₁ : ℝ}
    (hn : 1 < n) (hn₁ : 0 < n₁) (hn₁1 : n₁ < 1) (hm₁ : 0 ≤ m₁) :
    ∃ xstar ∈ Ioo (0 : ℝ) 1, ∀ E Z σ₀ T C A : ℝ,
      0 < E → 0 < Z → 0 < σ₀ → 0 < T → 0 < C → 0 < A →
      (IsMaxOn (fun A' => nortonSmdeDamage E A' n Z σ₀ T C n₁ m₁) (Ioi 0) A ↔
        nortonRelax E A n Z σ₀ T = xstar * σ₀) := by
  have hc : 0 < (n * (1 - n₁) + m₁) / (n - 1) - 1 + n₁ := by
    rw [sens_exponent_eq hn]
    exact div_pos (by linarith) (by linarith)
  obtain ⟨ystar, h1, hpos, -, hneg⟩ := sensFun_single_root hn₁ hn₁1 hc
  have hexp : 1 / (1 - n) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  refine ⟨ystar ^ (1 / (1 - n)),
    ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg h1 hexp⟩, ?_⟩
  intro E Z σ₀ T C A hE hZ hσ₀ hT hC hA
  have hk : 0 < clockRate E n Z σ₀ := clockRate_pos hE hn hZ hσ₀
  have hkT : 0 < clockRate E n Z σ₀ * T := mul_pos hk hT
  have hAstar0 : 0 < (ystar - 1) / (clockRate E n Z σ₀ * T) := div_pos (by linarith) hkT
  obtain ⟨hmono, hanti⟩ :=
    nortonSmdeDamage_unimodal_of_root (C := C) hE hn hZ hσ₀ hT hC h1 hpos hneg
  -- the stress has relaxed to `xstar·σ₀` exactly when `A` is the turning point
  rw [nortonRelax_eq_iff_worst hE hA hn hZ hσ₀ hT h1, isMaxOn_iff]
  constructor
  · intro hmax
    by_contra hne
    have h' := hmax _ hAstar0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (hmono ⟨hA, hlt.le⟩ ⟨hAstar0, le_rfl⟩ hlt) (not_lt.mpr h')
    · exact absurd (hanti (mem_Ici.mpr le_rfl) (show A ∈ Ici _ from hgt.le) hgt)
        (not_lt.mpr h')
  · intro hEq A' hA'
    rw [hEq]
    rcases le_total A' ((ystar - 1) / (clockRate E n Z σ₀ * T)) with hle | hge
    · exact hmono.monotoneOn ⟨hA', hle⟩ ⟨hAstar0, le_rfl⟩ hle
    · exact hanti.antitoneOn (mem_Ici.mpr le_rfl) (show A' ∈ Ici _ from hge) hge

/-! ### The master curve, and bounds that need no creep coefficient -/

/-- The Norton relaxation never rises above the start-of-dwell stress. -/
theorem nortonRelax_le_start {E A n Z σ₀ T : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T) : nortonRelax E A n Z σ₀ T ≤ σ₀ := by
  have hprop := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hdw := nortonRelax_isDwell (T := T) hE hA hn hZ hσ₀
  exact ((dwell_bounds hE (fun _ _ => hZ) hprop.1 hprop.2.2 hσ₀.le hdw).1 T ⟨hT, le_rfl⟩).2

/-- Norton creep with SMDE ductility: the damage per dwell as an integral over the stresses
passed through, for every value of the exponents. `E2` and `E3` evaluate this integral. -/
theorem nortonSmdeDamage_stress_integral {E A n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) :
    nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ =
      Z / (E * C * A ^ n₁) * ∫ s in (nortonRelax E A n Z σ₀ T)..σ₀, s ^ (m₁ - n * n₁) := by
  have hprop := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hdw := nortonRelax_isDwell (T := T) hE hA hn hZ hσ₀
  have hσT : 0 < nortonRelax E A n Z σ₀ T := nortonRelax_pos hE hA hn hZ hσ₀ hT
  have hle : nortonRelax E A n Z σ₀ T ≤ σ₀ := nortonRelax_le_start hE hA hn hZ hσ₀ hT
  have heq : EqOn (fun s => 1 / smde C n₁ m₁ (norton A n s) s)
      (fun s => 1 / (C * A ^ n₁) * s ^ (m₁ - n * n₁)) (Icc (nortonRelax E A n Z σ₀ T) σ₀) :=
    fun s hs => inv_smde_norton hA hC (hσT.trans_le hs.1)
  have hcont : ContinuousOn (fun s => 1 / smde C n₁ m₁ (norton A n s) s)
      (Icc (nortonRelax E A n Z σ₀ T) σ₀) := by
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.mul ?_
    intro s hs
    exact (Real.continuousAt_rpow_const s _ (Or.inl (hσT.trans_le hs.1).ne')).continuousWithinAt
  unfold nortonSmdeDamage
  rw [dwellDamage_eq_stress_integral hE hZ hprop.1 hprop.2.2 hprop.2.1 hσ₀.le hT hdw hcont]
  rw [intervalIntegral.integral_congr (g := fun s => 1 / (C * A ^ n₁) * s ^ (m₁ - n * n₁))
    (by rw [uIcc_of_le hle]; exact heq)]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Scaling a power-law integral to the unit interval:
`∫ₐᶜ s^r ds = c^(r+1) · ∫_{a/c}^1 t^r dt` for `0 < a ≤ c`. -/
theorem integral_rpow_scale (r : ℝ) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ∫ s in a..c, s ^ r = c ^ (r + 1) * ∫ t in (a / c)..1, t ^ r := by
  have hc : 0 < c := ha.trans_le hac
  have hx : 0 < a / c := div_pos ha hc
  have hx1 : a / c ≤ 1 := (div_le_one hc).mpr hac
  have hcongr : ∫ t in (a / c)..1, (fun s : ℝ => s ^ r) (c * t)
      = ∫ t in (a / c)..1, c ^ r * t ^ r := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx1] at ht
    exact Real.mul_rpow hc.le (hx.le.trans ht.1)
  have hsub := intervalIntegral.integral_comp_mul_left (a := a / c) (b := 1)
    (fun s : ℝ => s ^ r) hc.ne'
  have hca : c * (a / c) = a := by field_simp
  rw [hcongr, intervalIntegral.integral_const_mul, mul_one, hca, smul_eq_mul] at hsub
  rw [Real.rpow_add_one hc.ne']
  have hback : ∫ s in a..c, s ^ r = c * (c⁻¹ * ∫ s in a..c, s ^ r) := by field_simp
  rw [hback, ← hsub]
  ring

/-- The relaxation ratio in terms of the dimensionless clock: `(σ(T)/σ₀)^(1−n) = 1 + k·A·T`. -/
theorem relaxRatio_rpow {E A n Z σ₀ T : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T) :
    (nortonRelax E A n Z σ₀ T / σ₀) ^ (1 - n) = 1 + clockRate E n Z σ₀ * (A * T) := by
  have hk := clockRate_pos hE hn hZ hσ₀
  have hAT : 0 ≤ A * T := mul_nonneg hA.le hT
  have hw : 0 < 1 + clockRate E n Z σ₀ * (A * T) := by
    have := mul_nonneg hk.le hAT
    linarith
  have hexp : 1 / (1 - n) * (1 - n) = 1 := by
    have : (1 - n) ≠ 0 := by
      intro h
      linarith
    field_simp
  rw [nortonRelax_eq_clock, relaxClock_eq_mul hE hn hZ hσ₀ hAT, mul_div_cancel_left₀ _ hσ₀.ne',
    ← Real.rpow_mul hw.le, hexp, Real.rpow_one]

/-- **F9 (master curve).** For Norton creep and SMDE ductility without shelves, the damage of a
dwell is the reference damage `dwellRefDamage` (elastic follow-up strain `Z·σ₀/E` over the
ductility at the reference strain rate `Z·σ₀/(E·T)`) times a function `masterCurve` of the
relaxation ratio `σ(T)/σ₀` alone. The creep coefficient, the follow-up factor, the start
stress and the dwell time enter only through that ratio and through the reference damage.
For rate-independent ductility the function is `1 − x`, the lower-shelf estimate
`Z·(σ₀ − σ(T))/(E·ε_L)`. -/
theorem nortonSmdeDamage_eq_masterCurve {E A n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hC : 0 < C) :
    nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ =
      dwellRefDamage E Z σ₀ T C n₁ m₁ *
        masterCurve n n₁ m₁ (nortonRelax E A n Z σ₀ T / σ₀) := by
  have hσT : 0 < nortonRelax E A n Z σ₀ T := nortonRelax_pos hE hA hn hZ hσ₀ hT.le
  have hle : nortonRelax E A n Z σ₀ T ≤ σ₀ := nortonRelax_le_start hE hA hn hZ hσ₀ hT.le
  have hn1 : n - 1 ≠ 0 := by
    intro h
    linarith
  -- the creep coefficient in terms of the relaxation ratio
  have hB : ((nortonRelax E A n Z σ₀ T / σ₀) ^ (1 - n) - 1) / (n - 1)
      = E / Z * σ₀ ^ (n - 1) * A * T := by
    rw [relaxRatio_rpow hE hA hn hZ hσ₀ hT.le]
    unfold clockRate
    field_simp
    ring
  have hBpos : 0 < E / Z * σ₀ ^ (n - 1) * A * T := by
    have := Real.rpow_pos_of_pos hσ₀ (n - 1)
    positivity
  have hRpos : 0 < Z * σ₀ / (E * T) := by positivity
  -- reference rate × clock factor = the creep rate at the start of the dwell
  have hRB : (Z * σ₀ / (E * T)) ^ n₁ * (E / Z * σ₀ ^ (n - 1) * A * T) ^ n₁
      = A ^ n₁ * σ₀ ^ (n * n₁) := by
    rw [← Real.mul_rpow hRpos.le hBpos.le]
    have hprod : Z * σ₀ / (E * T) * (E / Z * σ₀ ^ (n - 1) * A * T) = A * σ₀ ^ n := by
      have hsplit : σ₀ ^ n = σ₀ ^ (n - 1) * σ₀ := by
        rw [← Real.rpow_add_one hσ₀.ne' (n - 1)]
        congr 1
        ring
      rw [hsplit]
      field_simp
    rw [hprod, Real.mul_rpow hA.le (Real.rpow_nonneg hσ₀.le n), ← Real.rpow_mul hσ₀.le]
  have hneg : (E / Z * σ₀ ^ (n - 1) * A * T) ^ (-n₁)
      = ((E / Z * σ₀ ^ (n - 1) * A * T) ^ n₁)⁻¹ := Real.rpow_neg hBpos.le _
  have hm : σ₀ ^ (-m₁) = (σ₀ ^ m₁)⁻¹ := Real.rpow_neg hσ₀.le _
  have hpow : σ₀ ^ (m₁ - n * n₁ + 1) = σ₀ ^ m₁ / σ₀ ^ (n * n₁) * σ₀ := by
    rw [Real.rpow_add_one hσ₀.ne', Real.rpow_sub hσ₀]
  have h1 : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  have h2 : 0 < σ₀ ^ (n * n₁) := Real.rpow_pos_of_pos hσ₀ _
  have h3 : 0 < σ₀ ^ m₁ := Real.rpow_pos_of_pos hσ₀ _
  have h4 : 0 < (Z * σ₀ / (E * T)) ^ n₁ := Real.rpow_pos_of_pos hRpos _
  have h5 : 0 < (E / Z * σ₀ ^ (n - 1) * A * T) ^ n₁ := Real.rpow_pos_of_pos hBpos _
  have hA' : A ^ n₁ = (Z * σ₀ / (E * T)) ^ n₁ * (E / Z * σ₀ ^ (n - 1) * A * T) ^ n₁
      / σ₀ ^ (n * n₁) := by
    rw [hRB]
    field_simp
  rw [nortonSmdeDamage_stress_integral hE hA hn hZ hσ₀ hT.le hC,
    integral_rpow_scale (m₁ - n * n₁) hσT hle]
  unfold dwellRefDamage masterCurve smde
  rw [hB, hneg, hm, hpow, hA']
  field_simp

/-- The integral of the dimensionless clock, written in the relaxation ratio `x`:
`∫₁^{x^(1−n)} s^(−b) ds = (n−1)·∫ₓ¹ s^(m₁ − n·n₁) ds` with `b = (n(1−n₁) + m₁)/(n−1)`. -/
theorem integral_clock_eq_ratio {n n₁ m₁ x : ℝ} (hn : 1 < n) (hx : 0 < x) :
    ∫ s in (1 : ℝ)..x ^ (1 - n), s ^ (-((n * (1 - n₁) + m₁) / (n - 1)))
      = (n - 1) * ∫ s in x..1, s ^ (m₁ - n * n₁) := by
  have hn1 : n - 1 ≠ 0 := by
    intro h
    linarith
  have hy : 0 < x ^ (1 - n) := Real.rpow_pos_of_pos hx _
  by_cases hq : 1 + m₁ - n * n₁ = 0
  · -- borderline case: both sides are logarithms
    have hb : (n * (1 - n₁) + m₁) / (n - 1) = 1 := by
      rw [div_eq_one_iff_eq hn1]
      linarith
    have hr : m₁ - n * n₁ = -1 := by linarith
    rw [hb, hr]
    simp_rw [Real.rpow_neg_one]
    rw [integral_inv_of_pos one_pos hy, integral_inv_of_pos hx one_pos, div_one, Real.log_rpow hx,
      one_div, Real.log_inv]
    ring
  · have hb : -((n * (1 - n₁) + m₁) / (n - 1)) + 1 = -(1 + m₁ - n * n₁) / (n - 1) := by
      field_simp
      ring
    have hbne : -((n * (1 - n₁) + m₁) / (n - 1)) ≠ -1 := by
      intro h
      apply hq
      have h' : (n * (1 - n₁) + m₁) / (n - 1) = 1 := by linarith
      rw [div_eq_one_iff_eq hn1] at h'
      linarith
    have hrne : m₁ - n * n₁ ≠ -1 := by
      intro h
      apply hq
      linarith
    have hq' : m₁ - n * n₁ + 1 ≠ 0 := by
      intro h
      apply hq
      linarith
    have h0y : (0 : ℝ) ∉ uIcc 1 (x ^ (1 - n)) := Set.notMem_uIcc_of_lt one_pos hy
    have h0x : (0 : ℝ) ∉ uIcc x 1 := Set.notMem_uIcc_of_lt hx one_pos
    have hexp : (1 - n) * (-(1 + m₁ - n * n₁) / (n - 1)) = m₁ - n * n₁ + 1 := by
      field_simp
      ring
    rw [integral_rpow (Or.inr ⟨hbne, h0y⟩), integral_rpow (Or.inr ⟨hrne, h0x⟩), hb,
      Real.one_rpow, Real.one_rpow, ← Real.rpow_mul hx.le, hexp]
    field_simp
    ring

/-- The sensitivity function of `F3`–`F5`, written in the relaxation ratio `x = y^(1/(1−n))`. -/
theorem sensFun_ratio_eq {n n₁ m₁ x : ℝ} (hn : 1 < n) (hx : 0 < x) :
    sensFun ((n * (1 - n₁) + m₁) / (n - 1)) n₁ (x ^ (1 - n))
      = x ^ (1 + m₁ - n * n₁) * (1 - x ^ (n - 1))
        - n₁ * (n - 1) * ∫ s in x..1, s ^ (m₁ - n * n₁) := by
  have hn1 : n - 1 ≠ 0 := by
    intro h
    linarith
  have hexp : (1 - n) * -((n * (1 - n₁) + m₁) / (n - 1)) = n * (1 - n₁) + m₁ := by
    field_simp
    ring
  have h1 : x ^ (1 - n) * x ^ (n * (1 - n₁) + m₁) = x ^ (1 + m₁ - n * n₁) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have h2 : x ^ (1 + m₁ - n * n₁) * x ^ (n - 1) = x ^ (n * (1 - n₁) + m₁) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have h3 : (x ^ (1 - n) - 1) * x ^ (n * (1 - n₁) + m₁)
      = x ^ (1 + m₁ - n * n₁) * (1 - x ^ (n - 1)) := by
    rw [sub_mul, h1, one_mul, ← h2]
    ring
  unfold sensFun
  rw [integral_clock_eq_ratio hn hx, ← Real.rpow_mul hx.le, hexp, h3]
  ring

/-- **F10 (a bound on the damage per dwell that needs no creep coefficient).** For `0 < n₁ < 1`
and `m₁ ≥ 0` there is exactly one relaxation ratio `x* ∈ (0, 1)` that solves

    x^q · (1 − x^(n−1)) = n₁ · (n−1) · ∫ₓ¹ s^(q−1) ds,   q = 1 + m₁ − n·n₁,

and it depends only on the exponents `n`, `n₁`, `m₁`. Whatever the creep coefficient `A`, the
damage per dwell is at most the reference damage times the master curve at `x*`, and it
reaches that value exactly when the stress has relaxed to `x*·σ₀` by the end of the dwell.
This `x*` is the worst-case relaxation ratio of `F5`. -/
theorem nortonSmdeDamage_le_worst {n n₁ m₁ : ℝ}
    (hn : 1 < n) (hn₁ : 0 < n₁) (hn₁1 : n₁ < 1) (hm₁ : 0 ≤ m₁) :
    ∃ xstar ∈ Ioo (0 : ℝ) 1,
      xstar ^ (1 + m₁ - n * n₁) * (1 - xstar ^ (n - 1))
          = n₁ * (n - 1) * ∫ s in xstar..1, s ^ (m₁ - n * n₁) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
          x ^ (1 + m₁ - n * n₁) * (1 - x ^ (n - 1))
            = n₁ * (n - 1) * ∫ s in x..1, s ^ (m₁ - n * n₁) → x = xstar) ∧
      ∀ E Z σ₀ T C A : ℝ, 0 < E → 0 < Z → 0 < σ₀ → 0 < T → 0 < C → 0 < A →
        nortonSmdeDamage E A n Z σ₀ T C n₁ m₁
            ≤ dwellRefDamage E Z σ₀ T C n₁ m₁ * masterCurve n n₁ m₁ xstar ∧
          (nortonSmdeDamage E A n Z σ₀ T C n₁ m₁
              = dwellRefDamage E Z σ₀ T C n₁ m₁ * masterCurve n n₁ m₁ xstar ↔
            nortonRelax E A n Z σ₀ T = xstar * σ₀) := by
  have hc : 0 < (n * (1 - n₁) + m₁) / (n - 1) - 1 + n₁ := by
    rw [sens_exponent_eq hn]
    exact div_pos (by linarith) (by linarith)
  obtain ⟨ystar, h1, hpos, hroot, hneg⟩ := sensFun_single_root hn₁ hn₁1 hc
  have hexp : 1 / (1 - n) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  have hy0 : 0 < ystar := by linarith
  have hx0 : 0 < ystar ^ (1 / (1 - n)) := Real.rpow_pos_of_pos hy0 _
  have hx1 : ystar ^ (1 / (1 - n)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h1 hexp
  have hinv : 1 / (1 - n) * (1 - n) = 1 := by
    have : (1 - n) ≠ 0 := by
      intro h
      linarith
    field_simp
  have hback : (ystar ^ (1 / (1 - n))) ^ (1 - n) = ystar := by
    rw [← Real.rpow_mul hy0.le, hinv, Real.rpow_one]
  refine ⟨ystar ^ (1 / (1 - n)), ⟨hx0, hx1⟩, ?_, ?_, ?_⟩
  · -- the equation says that the sensitivity function vanishes
    have h := sensFun_ratio_eq (n₁ := n₁) (m₁ := m₁) hn hx0
    rw [hback, hroot] at h
    linarith
  · -- and the sensitivity function has a single root
    intro x hx heq
    have hsens : sensFun ((n * (1 - n₁) + m₁) / (n - 1)) n₁ (x ^ (1 - n)) = 0 := by
      rw [sensFun_ratio_eq hn hx.1]
      linarith
    have hy1 : 1 < x ^ (1 - n) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx.1 hx.2 (by linarith)
    have hyeq : x ^ (1 - n) = ystar := by
      rcases lt_trichotomy (x ^ (1 - n)) ystar with hlt | heq' | hgt
      · exact absurd hsens (ne_of_gt (hpos _ ⟨hy1, hlt⟩))
      · exact heq'
      · exact absurd hsens (ne_of_lt (hneg _ hgt))
    have hx' : x = (x ^ (1 - n)) ^ (1 / (1 - n)) := by
      rw [← Real.rpow_mul hx.1.le, mul_comm, hinv, Real.rpow_one]
    rw [hx', hyeq]
  · intro E Z σ₀ T C A hE hZ hσ₀ hT hC hA
    have hk : 0 < clockRate E n Z σ₀ := clockRate_pos hE hn hZ hσ₀
    have hkT : 0 < clockRate E n Z σ₀ * T := mul_pos hk hT
    have hAstar0 : 0 < (ystar - 1) / (clockRate E n Z σ₀ * T) := div_pos (by linarith) hkT
    obtain ⟨hmono, hanti⟩ :=
      nortonSmdeDamage_unimodal_of_root (C := C) hE hn hZ hσ₀ hT hC h1 hpos hneg
    -- the damage at the worst-case creep coefficient, from the master curve
    have hstar : nortonSmdeDamage E ((ystar - 1) / (clockRate E n Z σ₀ * T)) n Z σ₀ T C n₁ m₁
        = dwellRefDamage E Z σ₀ T C n₁ m₁ * masterCurve n n₁ m₁ (ystar ^ (1 / (1 - n))) := by
      rw [nortonSmdeDamage_eq_masterCurve hE hAstar0 hn hZ hσ₀ hT hC,
        (nortonRelax_eq_iff_worst hE hAstar0 hn hZ hσ₀ hT h1).mpr rfl, mul_div_assoc,
        div_self hσ₀.ne', mul_one]
    rw [← hstar, nortonRelax_eq_iff_worst hE hA hn hZ hσ₀ hT h1]
    refine ⟨?_, ?_, ?_⟩
    · rcases le_total A ((ystar - 1) / (clockRate E n Z σ₀ * T)) with hle | hge
      · exact hmono.monotoneOn ⟨hA, hle⟩ ⟨hAstar0, le_rfl⟩ hle
      · exact hanti.antitoneOn (mem_Ici.mpr le_rfl) (show A ∈ Ici _ from hge) hge
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd heq (ne_of_lt (hmono ⟨hA, hlt.le⟩ ⟨hAstar0, le_rfl⟩ hlt))
      · exact absurd heq
          (ne_of_lt (hanti (mem_Ici.mpr le_rfl) (show A ∈ Ici _ from hgt.le) hgt))
    · intro hEq
      rw [hEq]

/-- The SMDE ductility without shelves, taken along a Norton creep law, is continuous in stress
for positive stress. -/
theorem smde_norton_continuousOn {A n C n₁ m₁ : ℝ} (hA : 0 < A) (hn : 0 < n) :
    ContinuousOn (fun s => smde C n₁ m₁ (norton A n s) s) (Ioi 0) := by
  have hprop := norton_properties (A := A) (n := n) hA.le hn
  unfold smde
  refine (continuousOn_const.mul (hprop.2.1.continuousOn.rpow_const ?_)).mul ?_
  · intro s hs
    have hs' : 0 < s := hs
    left
    rw [norton_of_nonneg hs'.le]
    exact (mul_pos hA (Real.rpow_pos_of_pos hs' n)).ne'
  · intro s hs
    have hs' : 0 < s := hs
    exact (Real.continuousAt_rpow_const s _ (Or.inl hs'.ne')).continuousWithinAt

/-- Along the Norton relaxation the damage rate is integrable over the dwell, for any ductility
law that is continuous and positive along the creep law at positive stress. -/
theorem damageRate_norton_intervalIntegrable {E A n Z σ₀ T : ℝ} {εf : ℝ → ℝ → ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (he : ContinuousOn (fun s => εf (norton A n s) s) (Ioi 0))
    (hpos : ∀ s ∈ Ioi (0 : ℝ), 0 < εf (norton A n s) s) :
    IntervalIntegrable (fun t => damageRate εf (norton A n) (nortonRelax E A n Z σ₀ t))
      MeasureTheory.volume 0 T := by
  have hprop := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hdw := nortonRelax_isDwell (T := T) hE hA hn hZ hσ₀
  have hmaps : MapsTo (nortonRelax E A n Z σ₀) (Icc 0 T) (Ioi 0) := fun t ht =>
    nortonRelax_pos hE hA hn hZ hσ₀ ht.1
  have hD : ContinuousOn (fun s => norton A n s / εf (norton A n s) s) (Ioi 0) :=
    hprop.2.1.continuousOn.div he (fun s hs => (hpos s hs).ne')
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hT]
  exact hD.comp hdw.cont hmaps

/-- **F11 (the R5-form lower branch only lowers the damage).** With the ductility
`max{C·ε̇^n₁·σ^(−m₁), min[εL, C₂·σ^(−m₂)]}` the damage per dwell is at most the damage with the
transition term `C·ε̇^n₁·σ^(−m₁)` alone. So the master curve of `F9` and the bound of `F10`
are upper bounds for the R5-form ductility. -/
theorem nortonSmdeR5Damage_le {E A n Z σ₀ T C n₁ m₁ εL C₂ m₂ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) :
    dwellDamage (smdeR5 C n₁ m₁ εL C₂ m₂) (norton A n) (nortonRelax E A n Z σ₀) T
      ≤ nortonSmdeDamage E A n Z σ₀ T C n₁ m₁ := by
  have hP : ContinuousOn (fun s => smde C n₁ m₁ (norton A n s) s) (Ioi 0) :=
    smde_norton_continuousOn hA (by linarith)
  have hPpos : ∀ s ∈ Ioi (0 : ℝ), 0 < smde C n₁ m₁ (norton A n s) s := fun s hs =>
    smde_pos hA hC hs
  have hR5 : ContinuousOn (fun s => smdeR5 C n₁ m₁ εL C₂ m₂ (norton A n s) s) (Ioi 0) := by
    unfold smdeR5
    refine hP.sup (continuousOn_const.inf (continuousOn_const.mul ?_))
    intro s hs
    have hs' : 0 < s := hs
    exact (Real.continuousAt_rpow_const s _ (Or.inl hs'.ne')).continuousWithinAt
  have hR5pos : ∀ s ∈ Ioi (0 : ℝ), 0 < smdeR5 C n₁ m₁ εL C₂ m₂ (norton A n s) s := fun s hs =>
    lt_of_lt_of_le (hPpos s hs) (le_max_left _ _)
  unfold nortonSmdeDamage dwellDamage
  apply intervalIntegral.integral_mono_on hT
    (damageRate_norton_intervalIntegrable hE hA hn hZ hσ₀ hT hR5 hR5pos)
    (damageRate_norton_intervalIntegrable hE hA hn hZ hσ₀ hT hP hPpos)
  intro t ht
  have hs : 0 < nortonRelax E A n Z σ₀ t := nortonRelax_pos hE hA hn hZ hσ₀ ht.1
  exact div_le_div_of_nonneg_left (norton_nonneg hA.le hs) (hPpos _ hs) (le_max_left _ _)

/-- A rate divided by a shelved ductility `max εL (min εU P)` is at most the rate over the
unshelved ductility `P` plus the rate over the upper shelf. -/
theorem div_shelved_le {a P εL εU : ℝ} (ha : 0 ≤ a) (hP : 0 < P) (hεU : 0 < εU) :
    a / max εL (min εU P) ≤ a / P + a / εU := by
  have hmin : 0 < min εU P := lt_min hεU hP
  have h1 : a / max εL (min εU P) ≤ a / min εU P :=
    div_le_div_of_nonneg_left ha hmin (le_max_right _ _)
  rcases le_total εU P with h | h
  · have h2 : a / min εU P = a / εU := by rw [min_eq_left h]
    have h3 : 0 ≤ a / P := div_nonneg ha hP.le
    linarith
  · have h2 : a / min εU P = a / P := by rw [min_eq_right h]
    have h3 : 0 ≤ a / εU := div_nonneg ha hεU.le
    linarith

/-- **F12 (constant shelves: two bounds).** With the ductility clamped to `[εL, εU]`, the
damage per dwell is at most (i) the damage without shelves plus the creep strain of the dwell
`Z·(σ₀ − σ(T))/E` over the upper shelf, and (ii) that creep strain over the lower shelf, which
is the lower-shelf estimate. Together with `F10`, (i) gives a bound that needs no creep
coefficient. -/
theorem nortonSmdeShelvedDamage_le {E A n Z σ₀ T C n₁ m₁ εL εU : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) (hεL : 0 < εL) (hεU : 0 < εU) :
    dwellDamage (smdeShelved C n₁ m₁ εL εU) (norton A n) (nortonRelax E A n Z σ₀) T
        ≤ nortonSmdeDamage E A n Z σ₀ T C n₁ m₁
          + Z / E * (σ₀ - nortonRelax E A n Z σ₀ T) / εU ∧
      dwellDamage (smdeShelved C n₁ m₁ εL εU) (norton A n) (nortonRelax E A n Z σ₀) T
        ≤ Z / E * (σ₀ - nortonRelax E A n Z σ₀ T) / εL := by
  have hprop := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hdw := nortonRelax_isDwell (T := T) hE hA hn hZ hσ₀
  have hP : ContinuousOn (fun s => smde C n₁ m₁ (norton A n s) s) (Ioi 0) :=
    smde_norton_continuousOn hA (by linarith)
  have hPpos : ∀ s ∈ Ioi (0 : ℝ), 0 < smde C n₁ m₁ (norton A n s) s := fun s hs =>
    smde_pos hA hC hs
  have hSh : ContinuousOn (fun s => smdeShelved C n₁ m₁ εL εU (norton A n s) s) (Ioi 0) := by
    unfold smdeShelved
    exact continuousOn_const.sup (continuousOn_const.inf hP)
  have hShpos : ∀ s ∈ Ioi (0 : ℝ), 0 < smdeShelved C n₁ m₁ εL εU (norton A n s) s :=
    fun s _ => lt_of_lt_of_le hεL (le_max_left _ _)
  -- the creep strain of the dwell (statement A3)
  have hstrain : ∫ t in (0 : ℝ)..T, norton A n (nortonRelax E A n Z σ₀ t)
      = Z / E * (σ₀ - nortonRelax E A n Z σ₀ T) :=
    creepStrain_eq hE hZ hprop.2.1 hdw T ⟨hT, le_rfl⟩
  have hfint : IntervalIntegrable (fun t => norton A n (nortonRelax E A n Z σ₀ t))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hprop.2.1.comp_continuousOn hdw.cont
  have hISh := damageRate_norton_intervalIntegrable hE hA hn hZ hσ₀ hT hSh hShpos
  have hIP := damageRate_norton_intervalIntegrable hE hA hn hZ hσ₀ hT hP hPpos
  constructor
  · have hsum : ∫ t in (0 : ℝ)..T,
          (damageRate (smde C n₁ m₁) (norton A n) (nortonRelax E A n Z σ₀ t)
            + norton A n (nortonRelax E A n Z σ₀ t) / εU)
        = nortonSmdeDamage E A n Z σ₀ T C n₁ m₁
          + Z / E * (σ₀ - nortonRelax E A n Z σ₀ T) / εU := by
      rw [intervalIntegral.integral_add hIP (hfint.div_const εU), intervalIntegral.integral_div,
        hstrain]
      rfl
    rw [← hsum]
    unfold dwellDamage
    apply intervalIntegral.integral_mono_on hT hISh (hIP.add (hfint.div_const εU))
    intro t ht
    have hs : 0 < nortonRelax E A n Z σ₀ t := nortonRelax_pos hE hA hn hZ hσ₀ ht.1
    exact div_shelved_le (norton_nonneg hA.le hs) (hPpos _ hs) hεU
  · have hlow : ∫ t in (0 : ℝ)..T, norton A n (nortonRelax E A n Z σ₀ t) / εL
        = Z / E * (σ₀ - nortonRelax E A n Z σ₀ T) / εL := by
      rw [intervalIntegral.integral_div, hstrain]
    rw [← hlow]
    unfold dwellDamage
    apply intervalIntegral.integral_mono_on hT hISh (hfint.div_const εL)
    intro t ht
    have hs : 0 < nortonRelax E A n Z σ₀ t := nortonRelax_pos hE hA hn hZ hσ₀ ht.1
    exact div_le_div_of_nonneg_left (norton_nonneg hA.le hs) hεL (le_max_left _ _)

/-! ### Rate-independent ductility: faster creep never gives less damage -/

/-- **F6 (the creep clock, general form).** Take any creep law `k·φ(σ)` with `φ` monotone and
`φ(σeq) = 0` (`φ = f` with `σeq = 0` for no primary load; `φ = f − f(σss)` with `σeq = σss`
for primary load). Multiplying the creep rate by `k` makes the same stress history run `k`
times faster. So for any non-negative `g` whose integral over the faster dwell exists, the quantity
`k·∫₀ᵀ g(σ) dt` accumulated over the dwell can only increase with `k`. -/
theorem scaled_law_integral_mono {E Z σeq σ₀ T k₁ k₂ : ℝ} {φ g σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hφ : Monotone φ) (hφeq : φ σeq = 0) (hσ₀ : σeq ≤ σ₀)
    (hT : 0 ≤ T) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (hg0 : ∀ s ∈ Icc σeq σ₀, 0 ≤ g s)
    (h₁ : IsDwell E (fun _ => Z) (fun s => k₁ * φ s) σ₀ T σ₁)
    (h₂ : IsDwell E (fun _ => Z) (fun s => k₂ * φ s) σ₀ T σ₂)
    (hg : IntervalIntegrable (fun t => g (σ₂ t)) MeasureTheory.volume 0 T) :
    k₁ * ∫ t in (0 : ℝ)..T, g (σ₁ t) ≤ k₂ * ∫ t in (0 : ℝ)..T, g (σ₂ t) := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  set c := k₁ / k₂ with hc
  have hc0 : 0 < c := div_pos hk₁ hk₂
  have hc1 : c ≤ 1 := (div_le_one hk₂).mpr hk
  have hck : c * k₂ = k₁ := by rw [hc]; field_simp
  have hφ₁ : Monotone fun s => k₁ * φ s := fun _ _ hab =>
    mul_le_mul_of_nonneg_left (hφ hab) hk₁.le
  have hφ₂ : Monotone fun s => k₂ * φ s := fun _ _ hab =>
    mul_le_mul_of_nonneg_left (hφ hab) hk₂.le
  have hb₂ := (dwell_bounds_of_eq (f := fun s => k₂ * φ s) (σeq := σeq) hE
    (fun _ _ => hZ) hφ₂ (by simp [hφeq]) hσ₀ h₂).1
  have hmaps : ∀ t ∈ Icc 0 T, c * t ∈ Icc 0 T := fun t ht =>
    ⟨mul_nonneg hc0.le ht.1, (mul_le_of_le_one_left ht.1 hc1).trans ht.2⟩
  -- the history of dwell 2, read on a clock slowed by c = k₁/k₂, solves the equation of dwell 1
  have hτ : IsDwell E (fun _ => Z) (fun s => k₁ * φ s) σ₀ T (fun t => σ₂ (c * t)) := by
    refine ⟨by simp [h₂.init], ?_, ?_⟩
    · exact h₂.cont.comp (f := fun t : ℝ => c * t)
        (continuous_const.mul continuous_id).continuousOn hmaps
    · intro t ht
      have hct : c * t ∈ Ico 0 T :=
        ⟨mul_nonneg hc0.le ht.1, lt_of_le_of_lt (mul_le_of_le_one_left ht.1 hc1) ht.2⟩
      have hd := h₂.deriv (c * t) hct
      have hin : HasDerivWithinAt (fun t : ℝ => c * t) c (Ici t) t := by
        simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
      have hmap : MapsTo (fun t : ℝ => c * t) (Ici t) (Ici (c * t)) := fun s hs =>
        mul_le_mul_of_nonneg_left hs hc0.le
      have hcomp := hd.comp t hin hmap
      have hval : -(E / Z) * (k₂ * φ (σ₂ (c * t))) * c = -(E / Z) * (k₁ * φ (σ₂ (c * t))) := by
        rw [← hck]; ring
      exact hcomp.congr_deriv hval
  -- by uniqueness it is the history of dwell 1
  have heq : EqOn σ₁ (fun t => σ₂ (c * t)) (Icc 0 T) :=
    dwell_unique hE (fun _ _ => hZ) hφ₁ h₁ hτ
  have hint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      IntervalIntegrable (fun t => g (σ₂ t)) MeasureTheory.volume a b :=
    fun a b ha hab hb => hg.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hT]
      exact Icc_subset_Icc ha hb)
  have h1 : ∫ t in (0 : ℝ)..T, g (σ₁ t) = ∫ t in (0 : ℝ)..T, g (σ₂ (c * t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    change g (σ₁ t) = g (σ₂ (c * t))
    rw [heq ht]
  have h2 : ∫ t in (0 : ℝ)..T, g (σ₂ (c * t)) = c⁻¹ * ∫ u in (0 : ℝ)..(c * T), g (σ₂ u) := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := T) (fun u => g (σ₂ u)) hc0.ne'
    simpa using this
  have hcT0 : 0 ≤ c * T := mul_nonneg hc0.le hT
  have hcT : c * T ≤ T := mul_le_of_le_one_left hT hc1
  -- dwell 1 has only got as far as clock time c·T ≤ T
  have h3 : ∫ u in (0 : ℝ)..(c * T), g (σ₂ u) ≤ ∫ u in (0 : ℝ)..T, g (σ₂ u) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 (c * T) le_rfl hcT0 hcT) (hint (c * T) T hcT0 hcT le_rfl)
    have hnn : 0 ≤ ∫ u in (c * T)..T, g (σ₂ u) :=
      intervalIntegral.integral_nonneg hcT
        (fun u hu => hg0 _ (hb₂ u ⟨hcT0.trans hu.1, hu.2⟩))
    linarith
  have hkc : k₁ * c⁻¹ = k₂ := by rw [hc]; field_simp
  rw [h1, h2]
  calc k₁ * (c⁻¹ * ∫ u in (0 : ℝ)..(c * T), g (σ₂ u))
      = k₂ * ∫ u in (0 : ℝ)..(c * T), g (σ₂ u) := by rw [← mul_assoc, hkc]
    _ ≤ k₂ * ∫ u in (0 : ℝ)..T, g (σ₂ u) := mul_le_mul_of_nonneg_left h3 hk₂.le

/-- Damage per dwell for a stress-only ductility `e(σ)` and a creep law `k·f(σ)`. -/
theorem dwellDamage_stressOnly_scaled (k T : ℝ) (f e σ : ℝ → ℝ) :
    dwellDamage (fun _ s => e s) (fun s => k * f s) σ T
      = k * ∫ t in (0 : ℝ)..T, f (σ t) / e (σ t) := by
  unfold dwellDamage damageRate
  simp only [mul_div_assoc]
  exact intervalIntegral.integral_const_mul k _

/-- Along a dwell that stays between `σeq` and `σ₀`, the damage rate for a stress-only ductility
that is positive and continuous can be integrated. -/
theorem stressOnly_rate_intervalIntegrable {σeq σ₀ T : ℝ} {f e σ : ℝ → ℝ} (hT : 0 ≤ T)
    (hf : Monotone f) (he : ContinuousOn e (Icc σeq σ₀)) (hepos : ∀ s ∈ Icc σeq σ₀, 0 < e s)
    (hcont : ContinuousOn σ (Icc 0 T)) (hanti : AntitoneOn σ (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, σ t ∈ Icc σeq σ₀) :
    IntervalIntegrable (fun t => f (σ t) / e (σ t)) MeasureTheory.volume 0 T := by
  have hrate : IntervalIntegrable (fun t => f (σ t)) MeasureTheory.volume 0 T :=
    intervalIntegrable_comp_of_antitoneOn (hf.monotoneOn _) hanti hb le_rfl hT le_rfl
  have hinv : ContinuousOn (fun t => (e (σ t))⁻¹) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact (he.comp hcont hb).inv₀ fun t ht => (hepos _ (hb t ht)).ne'
  simpa [div_eq_mul_inv] using hrate.mul_continuousOn hinv

/-- **F7 (rate-independent ductility, no primary load: faster creep never gives less
damage).** If the ductility is a positive, continuous function of stress only (a constant shelf,
for example), then scaling the creep law up cannot reduce the damage per dwell. The ductility may
rise or fall with stress. -/
theorem dwellDamage_mono_creepRate_of_stressOnly {E Z σ₀ T k₁ k₂ : ℝ} {f e σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hf : Monotone f) (hf0 : f 0 = 0) (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T)
    (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (he : ContinuousOn e (Icc 0 σ₀)) (hepos : ∀ s ∈ Icc 0 σ₀, 0 < e s)
    (h₁ : IsDwell E (fun _ => Z) (fun s => k₁ * f s) σ₀ T σ₁)
    (h₂ : IsDwell E (fun _ => Z) (fun s => k₂ * f s) σ₀ T σ₂) :
    dwellDamage (fun _ s => e s) (fun s => k₁ * f s) σ₁ T
      ≤ dwellDamage (fun _ s => e s) (fun s => k₂ * f s) σ₂ T := by
  have hfnn : ∀ s ∈ Icc 0 σ₀, 0 ≤ f s := fun s hs => hf0 ▸ hf hs.1
  obtain ⟨hb, ha⟩ := dwell_bounds_of_eq (f := fun s => k₂ * f s) (σeq := 0) hE (fun _ _ => hZ)
    (fun _ _ hab => mul_le_mul_of_nonneg_left (hf hab) (hk₁.trans_le hk).le) (by simp [hf0]) hσ₀ h₂
  rw [dwellDamage_stressOnly_scaled, dwellDamage_stressOnly_scaled]
  exact scaled_law_integral_mono (φ := f) (g := fun s => f s / e s) hE hZ hf hf0 hσ₀ hT hk₁ hk
    (fun s hs => div_nonneg (hfnn s hs) (hepos s hs).le) h₁ h₂
    (stressOnly_rate_intervalIntegrable hT hf he hepos h₂.cont ha hb)

/-- **F8 (rate-independent ductility, with primary load).** As `F7` for the relaxation
equation with primary load. The damage rate uses the full creep rate `k·f(σ)`. -/
theorem floor_dwellDamage_mono_creepRate_of_stressOnly {E Z σss σ₀ T k₁ k₂ : ℝ}
    {f e σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hf : Monotone f) (hfss : 0 ≤ f σss) (hσ : σss ≤ σ₀) (hT : 0 ≤ T)
    (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (he : ContinuousOn e (Icc σss σ₀)) (hepos : ∀ s ∈ Icc σss σ₀, 0 < e s)
    (h₁ : IsFloorDwell E Z (fun s => k₁ * f s) σss σ₀ T σ₁)
    (h₂ : IsFloorDwell E Z (fun s => k₂ * f s) σss σ₀ T σ₂) :
    dwellDamage (fun _ s => e s) (fun s => k₁ * f s) σ₁ T
      ≤ dwellDamage (fun _ s => e s) (fun s => k₂ * f s) σ₂ T := by
  have hfnn : ∀ s ∈ Icc σss σ₀, 0 ≤ f s := fun s hs => hfss.trans (hf hs.1)
  -- the relaxation law `k·f(σ) − k·f(σss)` is `k·(f(σ) − f(σss))`
  have conv : ∀ {k : ℝ} {σ : ℝ → ℝ}, IsFloorDwell E Z (fun s => k * f s) σss σ₀ T σ →
      IsDwell E (fun _ => Z) (fun s => k * (f s - f σss)) σ₀ T σ := by
    intro k σ h
    refine ⟨h.init, h.cont, fun t ht => ?_⟩
    have hval : -(E / Z) * (k * f (σ t) - k * f σss) = -(E / Z) * (k * (f (σ t) - f σss)) := by
      ring
    exact (h.deriv t ht).congr_deriv hval
  obtain ⟨hb, ha⟩ := dwell_bounds_of_eq (f := fun s => k₂ * (f s - f σss)) (σeq := σss) hE
    (fun _ _ => hZ)
    (fun _ _ hab => mul_le_mul_of_nonneg_left (excess_monotone hf σss hab) (hk₁.trans_le hk).le)
    (by simp) hσ (conv h₂)
  rw [dwellDamage_stressOnly_scaled, dwellDamage_stressOnly_scaled]
  exact scaled_law_integral_mono (φ := fun s => f s - f σss) (g := fun s => f s / e s) hE hZ
    (excess_monotone hf σss) (sub_self _) hσ hT hk₁ hk
    (fun s hs => div_nonneg (hfnn s hs) (hepos s hs).le) (conv h₁) (conv h₂)
    (stressOnly_rate_intervalIntegrable hT hf he hepos h₂.cont ha hb)

end Part1
