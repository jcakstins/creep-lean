module

public import CrackLife.EarlyCreep

/-!
# Early creep by the law of R5

The procedure R5 gives the factor on the growth law in early creep. It follows from the creep strain
over the elastic strain, and its integral has a closed form.

* `tip`, `longer`, `least`: the factor `C(t)/C*`, its effect on the time, and the least time.
* `r5`, `Transient`: the factor on the growth law, and cracks that grow by this law.
* `Transient.life`: the least time with early and primary creep.
* `Transient.flat`, `Transient.sharp`: a front at constant `C*`, for which the bound is reached.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLife

/-! ## The factor and its integral -/

/-- `C(t)/C*` when the creep strain is `r` times the elastic strain, at the reference stress. The
exponent `m` is `1/(1-q)` in R5, and one more than the creep exponent in other sources. At `r = 0`,
where the ratio has no bound, the value is 0. -/
def tip (m r : ℝ) : ℝ := (1 + r) ^ m / ((1 + r) ^ m - 1)

/-- The time in which steady creep would give as much growth as early creep gives in
the time `t`. -/
def longer (m τ t : ℝ) : ℝ := ((τ + t) ^ m - τ ^ m) ^ (1 / m)

/-- The least time with early creep, when the least time in steady creep is `s`. -/
def least (m τ s : ℝ) : ℝ := (τ ^ m + s ^ m) ^ (1 / m) - τ

section Tip
variable {m τ : ℝ} (hm : 1 < m)
include hm

/-- The denominator of `tip` is positive. -/
theorem gap_pos {r : ℝ} (hr : 0 < r) : 0 < (1 + r) ^ m - 1 := by
  linarith [Real.one_lt_rpow (by linarith : 1 < 1 + r) (by linarith : 0 < m)]

/-- In early creep `C(t)` is never below `C*`. -/
theorem one_le_tip {r : ℝ} (hr : 0 < r) : 1 ≤ tip m r := by
  rw [tip, one_le_div (gap_pos hm hr)]
  linarith

/-- More creep strain and a larger exponent both lower `C(t)`. -/
theorem tip_anti {k r s : ℝ} (hk : m ≤ k) (hr : 0 < r) (h : r ≤ s) : tip k s ≤ tip m r := by
  have h1 := gap_pos hm hr
  have h2 := gap_pos (hm.trans_le hk) (hr.trans_le h)
  have h3 : (1 + r) ^ m ≤ (1 + s) ^ k :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hk).trans
      (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
  rw [tip, tip, div_le_div_iff₀ h2 h1]
  nlinarith

variable (hτ : 0 < τ)
include hτ

/-- The base in `longer` is positive. -/
theorem late_pos {t : ℝ} (ht : 0 < t) : 0 < (τ + t) ^ m - τ ^ m := by
  linarith [Real.rpow_lt_rpow hτ.le (by linarith : τ < τ + t) (by linarith : 0 < m)]

omit hm in
/-- The factor at the time `t`, if the creep strain reaches the elastic strain at the time `τ`. -/
theorem tip_eq {t : ℝ} (ht : 0 < t) :
    tip m (t / τ) = (τ + t) ^ m / ((τ + t) ^ m - τ ^ m) := by
  have e : 1 + t / τ = (τ + t) / τ := by field_simp
  have h := Real.rpow_pos_of_pos hτ m
  rw [tip, e, Real.div_rpow (by linarith) hτ.le, div_sub_one h.ne', div_div_div_cancel_right₀ h.ne']

/-- The slope of `longer` is the factor on the growth law without primary creep. -/
theorem longer_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (longer m τ) (tip m (t / τ) ^ (1 - 1 / m)) t := by
  have h := late_pos hm hτ ht
  have hs : 0 < τ + t := by linarith
  have hm0 : m ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => (τ + t) ^ m - τ ^ m) (m * (τ + t) ^ (m - 1)) t := by
    have := (((hasDerivAt_id' t).const_add τ).rpow_const (p := m) (Or.inl hs.ne')).sub_const
      (τ ^ m)
    convert this using 1
    ring
  refine (h1.rpow_const (p := 1 / m) (Or.inl h.ne')).congr_deriv ?_
  rw [tip_eq hτ ht, Real.div_rpow (by positivity) h.le, ← Real.rpow_mul hs.le,
    show m * (1 - 1 / m) = m - 1 by field_simp,
    show 1 / m - 1 = -(1 - 1 / m) by ring, Real.rpow_neg h.le]
  field_simp

theorem longer_cont : ContinuousOn (longer m τ) (Ici 0) := by
  refine ContinuousOn.rpow_const (ContinuousOn.sub (ContinuousOn.rpow_const (by fun_prop)
    fun t ht => Or.inl ?_) continuousOn_const) fun t ht => Or.inr (by positivity)
  have : (0 : ℝ) ≤ t := ht
  linarith

omit hτ in
theorem longer_zero : longer m τ 0 = 0 := by
  rw [longer, add_zero, sub_self, Real.zero_rpow (by positivity)]

/-- `longer` rises with the time. -/
theorem longer_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : longer m τ s ≤ longer m τ t := by
  have h1 := Real.rpow_le_rpow hτ.le (by linarith : τ ≤ τ + s) (by linarith : 0 ≤ m)
  have h2 : (τ + s) ^ m ≤ (τ + t) ^ m :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)

/-- `least` undoes `longer`. -/
theorem least_longer {t : ℝ} (ht : 0 < t) : least m τ (longer m τ t) = t := by
  have hm0 : m ≠ 0 := by linarith
  rw [least, longer, ← Real.rpow_mul (late_pos hm hτ ht).le, one_div_mul_cancel hm0,
    Real.rpow_one, add_sub_cancel, ← Real.rpow_mul (by linarith), mul_one_div_cancel hm0,
    Real.rpow_one, add_sub_cancel_left]

/-- If early creep gives the growth of the time `s` in the time `t`, then `t` is at least
`least m τ s`. -/
theorem least_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s ≤ longer m τ t) : least m τ s ≤ t := by
  have hm0 : 0 < m := by linarith
  have h0 : 0 ≤ (τ + t) ^ m - τ ^ m := by
    linarith [Real.rpow_le_rpow hτ.le (by linarith : τ ≤ τ + t) hm0.le]
  have h1 : s ^ m ≤ (τ + t) ^ m - τ ^ m := by
    have := Real.rpow_le_rpow hs h hm0.le
    rwa [longer, ← Real.rpow_mul h0, one_div_mul_cancel hm0.ne', Real.rpow_one] at this
  have h2 : (τ ^ m + s ^ m) ^ (1 / m) ≤ ((τ + t) ^ m) ^ (1 / m) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hm0.ne', Real.rpow_one] at h2
  rw [least]
  linarith

/-- Without primary creep, early creep costs at most the redistribution time: the first bound of
`Transient.life` is at least `s - τ`. -/
theorem sub_le_least {s : ℝ} (hs : 0 ≤ s) : s - τ ≤ least m τ s := by
  have hm0 : 0 < m := by linarith
  have h : (s ^ m) ^ (1 / m) ≤ (τ ^ m + s ^ m) ^ (1 / m) :=
    Real.rpow_le_rpow (by positivity) (by linarith [Real.rpow_pos_of_pos hτ m]) (by positivity)
  rw [← Real.rpow_mul hs, mul_one_div_cancel hm0.ne', Real.rpow_one] at h
  rw [least]
  linarith

end Tip

/-! ## Early creep by the law of R5 -/

/-- The factor on the growth law. `h` is the creep rate over the rate of secondary creep, at the
same stress, and `H` its integral from time `0`. `h` need not be continuous. -/
def r5 (q τ : ℝ) (h H : ℝ → ℝ) (t : ℝ) : ℝ := h t * tip (1 / (1 - q)) (H t / τ) ^ q

/-- Cracks that grow by the law of R5 from the time of loading. -/
structure Transient (X : Type*) [MeasurableSpace X] (D q S T m τ : ℝ) (h H : ℝ → ℝ) extends
    Cracks X S T where
  /-- creep strain over elastic strain, both at the reference stress for the point of the front -/
  r : ℝ × X → ℝ
  /-- `τ` is at least the redistribution time everywhere on the fronts -/
  ratio : ∀ z, z.1 ∈ Ioc 0 T → H z.1 / τ ≤ r z
  /-- the growth law, with `C(t) = h C* (1+r)^m / ((1+r)^m - 1)`, or any slower growth -/
  law : ∀ z, z.1 ∈ Ioc 0 T → v z ≤ D * (h z.1 * tip m (r z) * C z) ^ q

namespace Transient
variable {X : Type*} [MeasurableSpace X] {D q S T m τ : ℝ} {h H : ℝ → ℝ}

/-- The exponent of R5 is above 1. -/
theorem big (hq : 0 < q) (q1 : q < 1) : 1 < 1 / (1 - q) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- The factor of R5 on the growth law is positive. -/
theorem r5_pos (hq : 0 < q) (q1 : q < 1) (hτ : 0 < τ) (h1 : ∀ t ∈ Ioc 0 T, 1 ≤ h t)
    (H0 : ∀ t ∈ Ioc 0 T, 0 < H t) : ∀ t ∈ Ioc 0 T, 0 < r5 q τ h H t := fun t ht =>
  mul_pos (zero_lt_one.trans_le (h1 t ht)) (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le (one_le_tip (big hq q1) (div_pos (H0 t ht) hτ))) _)

/-- The law of R5 is one with a factor that depends only on the time. -/
def early (e : Transient X D q S T m τ h H) (hD : 0 ≤ D) (hq : 0 < q) (q1 : q < 1)
    (qm : 1 / (1 - q) ≤ m) (hτ : 0 < τ) (h1 : ∀ t ∈ Ioc 0 T, 1 ≤ h t)
    (H0 : ∀ t ∈ Ioc 0 T, 0 < H t) : Early X D q S T (r5 q τ h H) where
  toCracks := e.toCracks
  law := fun z hz => by
    have a := h1 _ hz
    have b := div_pos (H0 _ hz) hτ
    have d := one_le_tip ((big hq q1).trans_le qm) (b.trans_le (e.ratio z hz))
    refine (e.law z hz).trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [Real.mul_rpow (by positivity) (e.C_nonneg z), Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (e.C_nonneg z) q)
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact (Real.rpow_le_rpow_of_exponent_le a q1.le).trans_eq (Real.rpow_one _)
    · exact Real.rpow_le_rpow (by positivity) (tip_anti (big hq q1) qm b (e.ratio z hz)) hq.le

/-- The integral of the factor without primary creep. -/
theorem tip_int (hq : 0 < q) (q1 : q < 1) (hT : 0 ≤ T) (hτ : 0 < τ) :
    IntegrableOn (fun t => tip (1 / (1 - q)) (t / τ) ^ q) (Ioc 0 T) ∧
      ∫ t in (0 : ℝ)..T, tip (1 / (1 - q)) (t / τ) ^ q = longer (1 / (1 - q)) τ T := by
  have hm := big hq q1
  have hc : ContinuousOn (longer (1 / (1 - q)) τ) (Icc 0 T) :=
    (longer_cont hm hτ).mono Icc_subset_Ici_self
  have hd : ∀ t ∈ Ioo 0 T,
      HasDerivAt (longer (1 / (1 - q)) τ) (tip (1 / (1 - q)) (t / τ) ^ q) t := fun t ht => by
    simpa only [one_div_one_div, sub_sub_cancel] using longer_deriv hm hτ ht.1
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun t ht =>
    Real.rpow_nonneg (zero_le_one.trans (one_le_tip hm (div_pos ht.1 hτ))) _
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hi), longer_zero hm, sub_zero]

/-- The integral of the factor with primary creep. Only the creep strain at the end counts. -/
theorem r5_int (hq : 0 < q) (q1 : q < 1) (hτ : 0 < τ) (hT : 0 ≤ T) (hm : Measurable h)
    (hi : IntegrableOn h (Ioc 0 T)) (h1 : ∀ t ∈ Ioc 0 T, 1 ≤ h t)
    (HI : ∀ t ∈ Icc 0 T, H t = ∫ s in (0 : ℝ)..t, h s) :
    IntegrableOn (r5 q τ h H) (Ioc 0 T) ∧
      ∫ t in (0 : ℝ)..T, r5 q τ h H t = longer (1 / (1 - q)) τ (H T) := by
  have hp : ∀ t ∈ Ioc 0 T, 0 < h t := fun t ht => zero_lt_one.trans_le (h1 t ht)
  have e : ∀ t ∈ Icc 0 T, H t = clock T h t := fun t ht => by
    rw [HI t ht, clock, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      (factor_eq ⟨hs.1, hs.2.trans ht.2⟩).symm
  have same : EqOn (fun t => h t * tip (1 / (1 - q)) (clock T h t / τ) ^ q) (r5 q τ h H)
      (Ioc 0 T) := fun t ht => by
    simp only [r5]
    rw [e t (Ioc_subset_Icc_self ht)]
  have f := tip_int hq q1 (clock_nonneg hp hT) hτ
  have k := clock_int hi hm hp hT f.1
  refine ⟨k.1.congr_fun same measurableSet_Ioc, ?_⟩
  rw [e T ⟨hT, le_rfl⟩, ← f.2, ← k.2, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  exact (setIntegral_congr_fun measurableSet_Ioc same).symm

/-- **Early creep by the law of R5.** `s` is the least time of `Growth.life`, for steady
creep from the start. With early creep the cracks need a time `T` with `H T ≥ least (1/(1-q)) τ s`,
and so with `H T ≥ s - τ`. Without primary creep, `H T = T`. -/
theorem life (e : Transient X D q S T m τ h H) (hD : 0 < D) (hq : 0 < q) (q1 : q < 1)
    (qm : 1 / (1 - q) ≤ m) (hS : 0 < S) (hT : 0 ≤ T) (hτ : 0 < τ) (hm : Measurable h)
    (hi : IntegrableOn h (Ioc 0 T)) (h1 : ∀ t ∈ Ioc 0 T, 1 ≤ h t) (Hm : Measurable H)
    (HI : ∀ t ∈ Icc 0 T, H t = ∫ s in (0 : ℝ)..t, h s)
    (k : ℕ) (α U p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ e.area T)
    (U0 : U 0 ≤ e.Ω 0) (hU : ∀ i < k, ∀ t ∈ Icc 0 T, e.area t = α (i + 1) → e.Ω t ≤ U (i + 1))
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (slope : ∀ i < k, p i * (α (i + 1) - α i) = U (i + 1) - U i) :
    let s := (∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q)) / (D * S)
    least (1 / (1 - q)) τ s ≤ H T ∧ s - τ ≤ least (1 / (1 - q)) τ s := by
  intro s
  have low : ∀ t ∈ Icc 0 T, t ≤ H t := fun t ht => by
    have i : IntervalIntegrable h volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2
        (hi.mono_set (Ioc_subset_Ioc_right ht.2))
    have := intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      (intervalIntegrable_const (c := (1 : ℝ))) i fun s hs => h1 s ⟨hs.1, hs.2.le.trans ht.2⟩
    rw [HI t ht]
    simpa using this
  have H0 : ∀ t ∈ Ioc 0 T, 0 < H t := fun t ht => ht.1.trans_le (low t (Ioc_subset_Icc_self ht))
  have HT : 0 ≤ H T := hT.trans (low T ⟨hT, le_rfl⟩)
  obtain ⟨gi, ge⟩ := r5_int hq q1 hτ hT hm hi h1 HI
  have gm : Measurable (r5 q τ h H) := by
    unfold r5 tip
    fun_prop
  have b := (e.early hD.le hq q1 qm hτ h1 H0).life hD hq hS.le hT gm gi (r5_pos hq q1 hτ h1 H0)
    k α U p α0 αm reached U0 hU hp pm slope
  rw [ge] at b
  have s0 : 0 ≤ s := by
    refine div_nonneg (Finset.sum_nonneg fun i hi => ?_) (by positivity)
    have := hp i (Finset.mem_range.1 hi)
    exact mul_nonneg (by linarith [αm (Nat.lt_succ_self i)]) (by positivity)
  have hs : s ≤ longer (1 / (1 - q)) τ (H T) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨least_le (big hq q1) hτ s0 HT hs, sub_le_least (big hq q1) hτ s0⟩

/-! ## The bound of `Transient.life` is reached -/

/-- `tip_int` for the factor `r5` with `h = 1`. -/
theorem flat_int (hq : 0 < q) (q1 : q < 1) (hT : 0 ≤ T) (hτ : 0 < τ) :
    IntegrableOn (r5 q τ (fun _ => 1) id) (Ioc 0 T) ∧
      ∫ t in (0 : ℝ)..T, r5 q τ (fun _ => 1) id t = longer (1 / (1 - q)) τ T := by
  have h : r5 q τ (fun _ => 1) id = fun t => tip (1 / (1 - q)) (t / τ) ^ q :=
    funext fun t => one_mul _
  rw [h]
  exact tip_int hq q1 hT hτ

/-- time × length of one front of the constant length `S` -/
abbrev line (S : ℝ) : Measure (ℝ × Unit) := (ENNReal.ofReal S • volume).prod (Measure.dirac ())

/-- An integral over this front is the length times the integral over the time. -/
theorem line_int {S : ℝ} (hS : 0 ≤ S) (f : ℝ → ℝ) (a b : ℝ) :
    ∫ z in Ioc a b ×ˢ univ, f z.1 ∂(line S) = S * ∫ t in Ioc a b, f t := by
  rw [← Measure.prod_restrict,
    integral_fun_fst (μ := (ENNReal.ofReal S • volume).restrict (Ioc a b))
      (ν := (Measure.dirac ()).restrict univ) f,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hS]
  simp

/-- A function of the time can be integrated over this front if it can be over the time. -/
theorem line_integrable {S : ℝ} {f : ℝ → ℝ} {T : ℝ} (hf : IntegrableOn f (Ioc 0 T)) :
    IntegrableOn (fun z : ℝ × Unit => f z.1) (Ioc 0 T ×ˢ univ) (line S) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine Integrable.comp_fst (f := f) ?_ _
  rw [Measure.restrict_smul]
  exact Integrable.smul_measure hf ENNReal.ofReal_ne_top

/-- One front of the length `S` at one `C*`, which is `c`, that grows by the law of R5. -/
def flat (D S T q τ c : ℝ) (hD : 0 ≤ D) (hS : 0 ≤ S) (hT : 0 ≤ T) (hq : 0 < q) (q1 : q < 1)
    (hτ : 0 < τ) (hc : 0 < c) : Transient Unit D q S T (1 / (1 - q)) τ (fun _ => 1) id where
  ν := line S
  C := fun _ => c
  v := fun z => (Ioc 0 T).indicator (fun t => D * c ^ q * r5 q τ (fun _ => 1) id t) z.1
  Ω := fun t => S * (c * (D * c ^ q * longer (1 / (1 - q)) τ t))
  C_nonneg := fun _ => hc.le
  v_nonneg := fun z => indicator_nonneg (fun t ht => mul_nonneg (by positivity)
    (r5_pos hq q1 hτ (fun _ _ => le_rfl) (fun _ h => h.1) t ht).le) _
  length_le := fun s _ _ => by
    rw [Measure.prod_prod]
    simp
  v_int := line_integrable (((flat_int hq q1 hT hτ).1.const_mul _).indicator measurableSet_Ioc)
  power_int := line_integrable
    ((((flat_int hq q1 hT hτ).1.const_mul _).indicator measurableSet_Ioc).const_mul c)
  balance := fun a b ha hab hb => by
    have i := (flat_int hq q1 hT hτ).1
    rw [line_int hS (fun t => c * (Ioc 0 T).indicator
        (fun t => D * c ^ q * r5 q τ (fun _ => 1) id t) t), integral_const_mul,
      setIntegral_indicator measurableSet_Ioc, inter_eq_left.2 (Ioc_subset_Ioc ha hb),
      integral_const_mul, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_interval_sub_left (a := 0)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).2
          (i.mono_set (Ioc_subset_Ioc_right hb)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2
          (i.mono_set (Ioc_subset_Ioc_right (hab.trans hb)))),
      (flat_int hq q1 (ha.trans hab) hτ).2, (flat_int hq q1 ha hτ).2]
    exact le_of_eq (by ring)
  r := fun z => z.1 / τ
  ratio := fun _ _ => le_rfl
  law := fun z hz => by
    rw [indicator_of_mem hz, Real.mul_rpow _ hc.le, r5, one_mul, one_mul, id]
    · exact le_of_eq (by ring)
    · rw [one_mul]
      exact zero_le_one.trans (one_le_tip (big hq q1) (div_pos hz.1 hτ))

/-- The area by which this front grows in the time `T`. -/
theorem flat_area {D S c : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) (hT : 0 ≤ T) (hq : 0 < q) (q1 : q < 1)
    (hτ : 0 < τ) (hc : 0 < c) : (flat D S T q τ c hD hS hT hq q1 hτ hc).area T
      = S * (D * c ^ q * longer (1 / (1 - q)) τ T) := by
  have h := line_int hS ((Ioc 0 T).indicator
    fun t => D * c ^ q * r5 q τ (fun _ => 1) id t) 0 T
  rw [setIntegral_indicator measurableSet_Ioc, inter_self, integral_const_mul,
    ← intervalIntegral.integral_of_le hT, (flat_int hq q1 hT hτ).2] at h
  exact h

/-- **`Transient.life` cannot be improved**: it is applied here in one step to a front at a constant
`C*` that grows by the law of R5, and gives exactly the time `T` that the front has needed. -/
theorem sharp {D S c : ℝ} (hD : 0 < D) (hS : 0 < S) (hT : 0 < T) (hq : 0 < q) (q1 : q < 1)
    (hτ : 0 < τ) (hc : 0 < c) :
    let e := flat D S T q τ c hD.le hS.le hT.le hq q1 hτ hc
    let s := e.area T * c ^ (-q) / (D * S)
    least (1 / (1 - q)) τ s ≤ T ∧ least (1 / (1 - q)) τ s = T := by
  intro e s
  have hm := big hq q1
  have hL : 0 < longer (1 / (1 - q)) τ T := Real.rpow_pos_of_pos (late_pos hm hτ hT) _
  have hA : 0 < e.area T := by
    rw [flat_area]
    positivity
  constructor
  · have h := (e.life hD hq q1 le_rfl hS hT.le hτ measurable_const (integrableOn_const (by simp))
      (fun _ _ => le_rfl) measurable_id (fun t _ => by simp) 1
      (fun i => i * e.area T) (fun i => c * (i * e.area T)) (fun _ => c) (by simp)
      (fun a b h => mul_lt_mul_of_pos_right (by exact_mod_cast h) hA) (by simp) ?_ ?_
      (fun _ _ => hc) (fun _ _ => le_rfl) (fun i _ => by ring)).1
    · simpa [s] using h
    · change _ ≤ S * (c * (D * c ^ q * longer (1 / (1 - q)) τ 0))
      rw [longer_zero hm]
      simp
    · intro i hi t ht ha
      obtain rfl : i = 0 := by omega
      have := longer_mono hm hτ ht.1 ht.2
      change S * (c * (D * c ^ q * longer (1 / (1 - q)) τ t)) ≤ c * ((0 + 1 : ℕ) * e.area T)
      rw [flat_area]
      have h2 : 0 ≤ S * c * D * c ^ q := by positivity
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left this h2]
  · have hs : s = longer (1 / (1 - q)) τ T := by
      simp only [s, e]
      rw [flat_area, Real.rpow_neg hc.le]
      have := (Real.rpow_pos_of_pos hc q).ne'
      field_simp
    rw [hs, least_longer hm hτ hT]

end Transient

end CrackLife
