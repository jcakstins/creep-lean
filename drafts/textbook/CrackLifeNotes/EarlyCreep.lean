module

public import CrackLife.Transient
public import CrackLifeNotes.Steps

/-!
# Growth of cracks in early creep

* `tip_limit`, `tip_one`, `covered`: the factor `C(t)/C*` early, late and for the exponent 1.
* `redistribution`: a bound of the redistribution time from the reference stress.
* `least_self`, `primary_loss`, `double_rate`: what early and primary creep cost of the least time.
* `least_anti`, `shorter_time`, `shorter_fails`: the least time as a function of the redistribution
  time, and why the shorter time of primary creep must not be used in `Transient.life`.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

/-! ## The factor on the steady value -/

/-- For small creep strain the factor exceeds every limit. For large creep strain it tends to 1. -/
theorem tip_limit {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (tip m) (nhdsWithin 0 (Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (tip m) Filter.atTop (nhds 1) := by
  have e : ∀ r : ℝ, 0 < r → 1 + ((1 + r) ^ m - 1)⁻¹ = tip m r := by
    intro r hr
    have : 0 < (1 + r) ^ m - 1 := by
      linarith [Real.one_lt_rpow (by linarith : 1 < 1 + r) hm]
    unfold tip
    field_simp
    ring
  constructor
  · have c : Filter.Tendsto (fun r : ℝ => (1 + r) ^ m - 1) (nhdsWithin 0 (Ioi 0))
        (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun r : ℝ => (1 + r) ^ m - 1) 0 :=
          ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).sub
            continuousAt_const
        have h := this.tendsto
        simp only [add_zero, Real.one_rpow, sub_self] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hr : 0 < r := hr
        exact sub_pos.2 (Real.one_lt_rpow (by linarith) hm)
    refine (Filter.tendsto_atTop_add_const_left _ 1 (tendsto_inv_nhdsGT_zero.comp c)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using e r hr
  · have c : Filter.Tendsto (fun r : ℝ => (1 + r) ^ m - 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _
        ((tendsto_rpow_atTop hm).comp (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id))
    have h := (tendsto_inv_atTop_zero.comp c).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with r hr using e r hr

/-- The factor for `m = 1`. -/
theorem tip_one {r : ℝ} (hr : 0 < r) : tip 1 r = 1 + 1 / r := by
  unfold tip
  rw [Real.rpow_one, add_sub_cancel_left, add_div, div_self hr.ne', add_comm]

/-- The exponent `n + 1` is allowed in `Transient.life` exactly if `q ≤ n/(n+1)`. -/
theorem covered {q n : ℝ} (hn : 0 < n) (q1 : q < 1) : 1 / (1 - q) ≤ n + 1 ↔ q ≤ n / (n + 1) := by
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-! ## The redistribution time -/

/-- **Rule for the redistribution time.** The reference stress `σ` at a front stays between `σ₀` and
`σm`. `h` is the factor of primary creep. Then the creep strain over the elastic strain is at least
`H/τ` with `τ = (σm/E) / (A σ₀^n)`. -/
theorem redistribution {A E n σ₀ σm T : ℝ} {σ h : ℝ → ℝ} (hA : 0 < A) (hE : 0 < E) (hn : 0 < n)
    (h0 : 0 < σ₀) (low : ∀ t ∈ Icc 0 T, σ₀ ≤ σ t) (up : ∀ t ∈ Icc 0 T, σ t ≤ σm)
    (hpos : ∀ t ∈ Icc 0 T, 0 ≤ h t) (hi : IntervalIntegrable h volume 0 T)
    (ci : IntervalIntegrable (fun s => h s * (A * σ s ^ n)) volume 0 T) :
    ∀ t ∈ Ioc 0 T, (∫ s in (0 : ℝ)..t, h s) / (σm / E / (A * σ₀ ^ n))
      ≤ (∫ s in (0 : ℝ)..t, h s * (A * σ s ^ n)) / (σ t / E) := by
  intro t ht
  have sub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1.le, uIcc_of_le (ht.1.le.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  have tm : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have st : 0 < σ t := h0.trans_le (low t tm)
  have sm : 0 < σm := st.trans_le (up t tm)
  have H0 : 0 ≤ ∫ s in (0 : ℝ)..t, h s :=
    intervalIntegral.integral_nonneg ht.1.le fun s hs => hpos s ⟨hs.1, hs.2.trans ht.2⟩
  have k := intervalIntegral.integral_mono_on ht.1.le ((hi.mono_set sub).mul_const (A * σ₀ ^ n))
    (ci.mono_set sub) fun s hs => by
      have hs : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have := hpos s hs
      have := low s hs
      gcongr
  rw [intervalIntegral.integral_mul_const] at k
  rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have u := up t tm
  calc _ ≤ (∫ s in (0 : ℝ)..t, h s * (A * σ s ^ n)) * (σ t / E) := by gcongr
    _ ≤ _ := by
      have : 0 ≤ ∫ s in (0 : ℝ)..t, h s * (A * σ s ^ n) := le_trans (by positivity) k
      gcongr

/-! ## The cost of early and primary creep -/

/-- If the least time in steady creep is equal to the redistribution time, the first bound of
`Transient.life` is the share `2^(1-q) - 1` of it. It is a bound of the time only without primary
creep. -/
theorem least_self {q τ : ℝ} (q1 : q < 1) (hτ : 0 < τ) :
    least (1 / (1 - q)) τ τ = (2 ^ (1 - q) - 1) * τ := by
  have h : 0 < 1 - q := by linarith
  unfold least
  rw [← two_mul, one_div_one_div, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_mul hτ.le, one_div_mul_cancel h.ne', Real.rpow_one]
  ring

/-- **Primary creep can cost more than one redistribution time.** One front at a constant `C*` grows
by the formula of R5 with the constant factor `h` of primary creep. The left side is the time that
the same growth takes in steady creep. It is known in closed form, and it is at least `h^q` times
the time `T`. -/
theorem primary_loss {q τ h T : ℝ} (hq : 0 < q) (q1 : q < 1) (hτ : 0 < τ) (hh : 0 < h)
    (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (h * tip (1 / (1 - q)) (h * t / τ)) ^ q
        = h ^ (q - 1) * longer (1 / (1 - q)) τ (h * T) ∧
      h ^ q * T ≤ ∫ t in (0 : ℝ)..T, (h * tip (1 / (1 - q)) (h * t / τ)) ^ q := by
  have hm := Transient.big hq q1
  have e : EqOn (fun t => (h * tip (1 / (1 - q)) (h * t / τ)) ^ q)
      (fun t => h ^ q * (fun x => tip (1 / (1 - q)) (x / τ) ^ q) (h * t)) (Ioc 0 T) := by
    intro t ht
    have := ht.1
    exact Real.mul_rpow hh.le (zero_le_one.trans (one_le_tip hm (by positivity)))
  have main : ∫ t in (0 : ℝ)..T, (h * tip (1 / (1 - q)) (h * t / τ)) ^ q
      = h ^ (q - 1) * longer (1 / (1 - q)) τ (h * T) := by
    rw [intervalIntegral.integral_of_le hT, setIntegral_congr_fun measurableSet_Ioc e,
      ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => tip (1 / (1 - q)) (x / τ) ^ q) hh.ne',
      mul_zero, (Transient.tip_int hq q1 (mul_nonneg hh.le hT) hτ).2, smul_eq_mul,
      Real.rpow_sub_one hh.ne']
    field_simp
  refine ⟨main, ?_⟩
  rw [main]
  have m0 : 0 < 1 / (1 - q) := by linarith
  have x0 : 0 ≤ h * T := by positivity
  have sup : τ ^ (1 / (1 - q)) + (h * T) ^ (1 / (1 - q)) ≤ (τ + h * T) ^ (1 / (1 - q)) :=
    Real.add_rpow_le_rpow_add hτ.le x0 hm.le
  have l : h * T ≤ longer (1 / (1 - q)) τ (h * T) := by
    have := Real.rpow_le_rpow (by positivity) (by linarith :
      (h * T) ^ (1 / (1 - q)) ≤ (τ + h * T) ^ (1 / (1 - q)) - τ ^ (1 / (1 - q)))
      (by positivity : 0 ≤ 1 / (1 / (1 - q)))
    rwa [← Real.rpow_mul x0, mul_one_div_cancel m0.ne', Real.rpow_one] at this
  calc h ^ q * T = h ^ (q - 1) * (h * T) := by
        rw [Real.rpow_sub_one hh.ne']
        field_simp
    _ ≤ _ := by gcongr

/-- **Double speed of growth until the redistribution time.** `Ts` is the least time in steady
creep. -/
theorem double_rate {τ T Ts : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    (h : Ts ≤ ∫ t in (0 : ℝ)..T, if t ≤ τ then (2 : ℝ) else 1) :
    (2 * τ ≤ Ts → Ts - τ ≤ T) ∧ (Ts < 2 * τ → Ts / 2 ≤ T) := by
  have e : ∫ t in (0 : ℝ)..T, (if t ≤ τ then (2 : ℝ) else 1) = T + min T τ := by
    have two : ∀ b, 0 ≤ b → b ≤ τ →
        ∫ t in (0 : ℝ)..b, (if t ≤ τ then (2 : ℝ) else 1) = 2 * b := by
      intro b hb hbτ
      have : ∫ t in (0 : ℝ)..b, (if t ≤ τ then (2 : ℝ) else 1) = ∫ _ in (0 : ℝ)..b, (2 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hb] at ht
        simp [ht.2.trans hbτ]
      rw [this]
      simp
      ring
    rcases le_total T τ with h1 | h1
    · rw [two T hT h1, min_eq_left h1]
      ring
    · have i1 : IntervalIntegrable (fun t : ℝ => if t ≤ τ then (2 : ℝ) else 1) volume 0 τ :=
        (intervalIntegrable_const (c := (2 : ℝ))).congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [uIoc_of_le hτ.le] at ht
          simp [ht.2])
      have i2 : IntervalIntegrable (fun t : ℝ => if t ≤ τ then (2 : ℝ) else 1) volume τ T :=
        (intervalIntegrable_const (c := (1 : ℝ))).congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [uIoc_of_le h1] at ht
          simp [not_le.2 ht.1])
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, two τ hτ.le le_rfl,
        min_eq_right h1]
      have : ∫ t in τ..T, (if t ≤ τ then (2 : ℝ) else 1) = ∫ _ in τ..T, (1 : ℝ) := by
        rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [not_le.2 ht.1]
      rw [this]
      simp
      ring
  rw [e] at h
  constructor
  · intro _
    linarith [min_le_right T τ]
  · intro _
    linarith [min_le_left T τ]

/-! ## Another redistribution time -/

/-- **A shorter redistribution time gives a longer bound.** -/
theorem least_anti {m τ τ' s : ℝ} (hm : 1 ≤ m) (hτ : 0 ≤ τ) (h : τ ≤ τ') (hs : 0 ≤ s) :
    least m τ' s ≤ least m τ s := by
  have m0 : m ≠ 0 := by linarith
  have k := Real.Lp_add_le_of_nonneg (f := ![τ, s]) (g := ![τ' - τ, 0]) Finset.univ hm
    (fun i _ => by fin_cases i <;> simp <;> linarith) (fun i _ => by fin_cases i <;> simp [h])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
    Real.zero_rpow m0, add_sub_cancel] at k
  rw [← Real.rpow_mul (by linarith : 0 ≤ τ' - τ), mul_one_div_cancel m0, Real.rpow_one] at k
  unfold least
  linarith

/-- **Primary creep makes the redistribution time shorter.** The reference stress is constant, and
the factor `h ≥ 1` of primary creep can be integrated. The accumulated creep strain reaches the
elastic strain at a time `t`, at which the integral of `h` is `τ`. This is not later than `τ`, the
time without primary creep. With `t` in place of `τ` the bound of `Transient.life` is at least as
long. -/
theorem shorter_time {m τ s : ℝ} {h : ℝ → ℝ} (hm : 1 ≤ m) (hτ : 0 < τ) (hs : 0 ≤ s)
    (h1 : ∀ t ∈ Icc 0 τ, 1 ≤ h t) (hi : IntervalIntegrable h volume 0 τ) :
    ∃ t ∈ Ioc 0 τ, ∫ x in (0 : ℝ)..t, h x = τ ∧ least m τ s ≤ least m t s := by
  have c : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, h x) (Icc 0 τ) := by
    have := (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).1 hi
    rw [← uIcc_of_le hτ.le] at this ⊢
    exact intervalIntegral.continuousOn_primitive_interval this
  have e : τ ≤ ∫ x in (0 : ℝ)..τ, h x := by
    have := intervalIntegral.integral_mono_on hτ.le (intervalIntegrable_const (c := (1 : ℝ))) hi h1
    simpa using this
  obtain ⟨t, ht, k⟩ := intermediate_value_Icc hτ.le c ⟨by simpa using hτ.le, e⟩
  have t0 : t ≠ 0 := by
    rintro rfl
    simp [hτ.ne] at k
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm t0), ht.2⟩, k, least_anti hm ht.1 ht.2 hs⟩

/-- **The shorter time must not be used in `Transient.life`.** One front at a constant `C*` grows by
the formula of R5 with `q = 3/4` and the constant factor `h = 2` of primary creep. The
redistribution time `τ` of secondary creep and the time of the same growth in steady creep are 1.
The time with primary creep is then `1/2`. The bound of `Transient.life` with `1/2` in place of `τ`
is longer than the integral of `h`, `2 T`. -/
theorem shorter_fails : ∃ T : ℝ, 0 < T ∧
    ∫ t in (0 : ℝ)..T, (2 * tip (1 / (1 - 3 / 4)) (2 * t / 1)) ^ (3 / 4 : ℝ) = 1 ∧
      2 * T < least (1 / (1 - 3 / 4)) (1 / 2) 1 := by
  have m : (1 / (1 - 3 / 4) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have i : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ) = 3 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have up := root_le (x := 3) (r := 1.32) (by norm_num) (by norm_num) 1 4 (by norm_num)
    (by norm_num)
  have lo := le_root (x := 3) (r := 1.3) (by norm_num) (by norm_num) 1 4 (by norm_num)
    (by norm_num)
  have b := le_root (x := 17 / 16) (r := 1.01) (by norm_num) (by norm_num) 1 4 (by norm_num)
    (by norm_num)
  have e : (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  rw [e] at up lo b
  refine ⟨((3 : ℝ) ^ (1 / 4 : ℝ) - 1) / 2, by linarith, ?_, ?_⟩
  · rw [(primary_loss (q := 3 / 4) (τ := 1) (h := 2) (by norm_num) (by norm_num) one_pos two_pos
        (by linarith)).1, longer, m,
      show (1 : ℝ) + 2 * (((3 : ℝ) ^ (1 / 4 : ℝ) - 1) / 2) = 3 ^ (1 / 4 : ℝ) by ring, i,
      Real.one_rpow, show (3 : ℝ) - 1 = 2 by norm_num, ← Real.rpow_add two_pos]
    norm_num
  · rw [least, m, Real.one_rpow, Real.rpow_natCast,
      show ((1 : ℝ) / 2) ^ 4 + 1 = 17 / 16 by norm_num,
      show 1 / ((4 : ℕ) : ℝ) = 1 / 4 by norm_num]
    linarith

end CrackLifeNotes
