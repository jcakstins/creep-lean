import Mathlib

/-!
# Supplement to chapter 3 of the textbook

`drafts/crack-life-bound/CrackLife.lean` proves Theorems 1 to 6. This file proves the other mathematical
statements of the chapter: cases of equality, cases without a condition, relations between quantities,
and the exercises. The file stands alone. The definitions of a growing crack, of a body in equilibrium
and of Norton creep are repeated from `CrackLife.lean` without a change.

* Section 3.1: `core_eq_iff`, `best_p`, `least_time`, `exact_time`, `mean_le`, `one_front`,
  `least_scaling`, `two_fronts`.
* Section 3.2: `abel`, `falling_slopes`, `partition_error`, `sum_le_integral`.
* Section 3.3: `flow_tension`, `inner_flow`, `norton_tangent`, `real_least`, `two_bars`, `plane_strain`,
  `slopes_rise`, `first_slope_example`, `slope_closed`, `bar_limit`, `bar_sums`.
* Section 3.4: `tip_limit`, `tip_one`, `covered`, `redistribution`, `least_self`, `primary_loss`,
  `double_rate`.
* Section 3.5: `power_le`, `velocity_bound`, `balance_ratio`.
-/
open MeasureTheory Set
noncomputable section
namespace CrackLifeNotes

/-! ## Section 3.1: one step -/

/-- The basic inequality is strict except at `x = 1`. -/
theorem core_lt {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (h1 : x ≠ 1) :
    (1 + q) * x ^ q - q * x ^ (1 + q) < 1 := by
  have hs : x ^ q - 1 ≠ 0 := by
    intro h
    have h2 : (x ^ q) ^ (1 / q) = (1 : ℝ) ^ (1 / q) := by rw [sub_eq_zero.1 h]
    rw [← Real.rpow_mul hx, mul_one_div_cancel hq.ne', Real.rpow_one, Real.one_rpow] at h2
    exact h1 h2
  have h := one_add_mul_self_lt_rpow_one_add (s := x ^ q - 1)
    (by linarith [Real.rpow_nonneg hx q]) hs (p := (1 + q) / q) (by rw [lt_div_iff₀ hq]; linarith)
  rw [add_sub_cancel, ← Real.rpow_mul hx, show q * ((1 + q) / q) = 1 + q by field_simp] at h
  have h2 := mul_lt_mul_of_pos_left h hq
  have e : q * (1 + (1 + q) / q * (x ^ q - 1)) = (1 + q) * x ^ q - 1 := by field_simp; ring
  linarith

/-- The basic inequality, with the case of equality. -/
theorem core_eq_iff {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    (1 + q) * x ^ q - q * x ^ (1 + q) ≤ 1 ∧ ((1 + q) * x ^ q - q * x ^ (1 + q) = 1 ↔ x = 1) := by
  have e : x = 1 → (1 + q) * x ^ q - q * x ^ (1 + q) = 1 := by
    rintro rfl; simp
  by_cases h : x = 1
  · exact ⟨(e h).le, fun _ => h, e⟩
  · exact ⟨(core_lt hq hx h).le, fun h2 => absurd h2 (core_lt hq hx h).ne, e⟩

/-- The same inequality as a tangent: `y ^ (-q)` lies above its tangent at `y = 1`. -/
theorem tangent {q y : ℝ} (hq : 0 < q) (hy : 0 < y) : 1 + q - q * y ≤ y ^ (-q) := by
  have h := (core_eq_iff hq hy.le).1
  have hp : 0 < y ^ q := by positivity
  rw [Real.rpow_add hy, Real.rpow_one] at h
  rw [Real.rpow_neg hy.le, ← one_div, le_div_iff₀ hp]; linarith

theorem tangent_lt {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (h1 : y ≠ 1) : 1 + q - q * y < y ^ (-q) := by
  have h := core_lt hq hy.le h1
  have hp : 0 < y ^ q := by positivity
  rw [Real.rpow_add hy, Real.rpow_one] at h
  rw [Real.rpow_neg hy.le, ← one_div, lt_div_iff₀ hp]; linarith

/-- Mean value of `α ^ (1+q) / E ^ q`, written with the mean slope `E / α`. -/
theorem mean_form {q α E : ℝ} (hα : 0 < α) (hE : 0 < E) :
    α * (E / α) ^ (-q) = α ^ (1 + q) / E ^ q := by
  rw [Real.rpow_neg (by positivity), Real.div_rpow hE.le hα.le, Real.rpow_add hα, Real.rpow_one]
  field_simp

/-- The left side of the inequality for an interval, as a function of `p`, is greatest at
`p = E / α`. The greatest value is `α ^ (1+q) / E ^ q`. -/
theorem best_p {q α E p : ℝ} (hq : 0 < q) (hα : 0 < α) (hE : 0 < E) (hp : 0 < p) :
    (1 + q) * p ^ (-q) * α - q * p ^ (-(1 + q)) * E ≤ α ^ (1 + q) / E ^ q ∧
      (1 + q) * (E / α) ^ (-q) * α - q * (E / α) ^ (-(1 + q)) * E = α ^ (1 + q) / E ^ q := by
  have key : ∀ p : ℝ, 0 < p → (1 + q) * p ^ (-q) * α - q * p ^ (-(1 + q)) * E
      = α * (E / α) ^ (-q) * ((1 + q) * (E / α / p) ^ q - q * (E / α / p) ^ (1 + q)) := by
    intro p hp
    have hm : 0 < E / α := by positivity
    have e1 : p ^ (-(1 + q)) = p ^ (-q) * p⁻¹ := by
      rw [show -(1 + q) = -q + -1 by ring, Real.rpow_add hp, Real.rpow_neg_one]
    have e2 : (E / α / p) ^ q = (E / α) ^ q * p ^ (-q) := by
      rw [Real.div_rpow hm.le hp.le, Real.rpow_neg hp.le]; rfl
    have e3 : (E / α / p) ^ (1 + q) = E / α / p * ((E / α) ^ q * p ^ (-q)) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, e2]
    have e4 : (E / α) ^ (-q) * (E / α) ^ q = 1 := by
      rw [← Real.rpow_add hm]; simp
    rw [e1, e2, e3]
    have : α * (E / α) ^ (-q) * ((1 + q) * ((E / α) ^ q * p ^ (-q))
        - q * (E / α / p * ((E / α) ^ q * p ^ (-q))))
        = ((E / α) ^ (-q) * (E / α) ^ q) * (α * ((1 + q) * p ^ (-q) - q * (E / α / p * p ^ (-q)))) := by
      ring
    rw [this, e4]; field_simp
  have hm : 0 < E / α := by positivity
  rw [key p hp, key _ hm, mean_form hα hE, div_self hm.ne']
  have h0 : 0 ≤ α ^ (1 + q) / E ^ q := by positivity
  constructor
  · exact mul_le_of_le_one_right h0 (core_eq_iff hq (by positivity)).1
  · simp

/-- **Time of one front.** The grown area `a t` of a front of the length `S` rises at the rate
`S D C(a)^q`, where `C` is the crack tip parameter as a function of the grown area. Then the time is
the integral of `1 / (D S C^q)` over the grown area. -/
theorem exact_time {D S q T A : ℝ} {a C : ℝ → ℝ} (hT : 0 ≤ T) (hC : ContinuousOn C (Icc 0 A))
    (pos : ∀ x ∈ Icc 0 A, 0 < C x) (a0 : a 0 = 0) (aT : a T = A)
    (inside : ∀ t ∈ Icc 0 T, a t ∈ Icc 0 A)
    (law : ∀ t ∈ Icc 0 T, HasDerivWithinAt a (S * (D * C (a t) ^ q)) (Icc 0 T) t) :
    ∫ x in (0 : ℝ)..A, C x ^ (-q) = D * S * T := by
  have ca : ContinuousOn a (Icc 0 T) := fun t ht => (law t ht).continuousWithinAt
  have cf : ContinuousOn (fun x => C x ^ (-q)) (Icc 0 A) :=
    hC.rpow_const fun x hx => Or.inl (pos x hx).ne'
  have cd : ContinuousOn (fun t => S * (D * C (a t) ^ q)) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.mul
      ((hC.comp ca inside).rpow_const fun t ht => Or.inl (pos _ (inside t ht)).ne'))
  have h := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := T) (f := a)
    (f' := fun t => S * (D * C (a t) ^ q)) (g := fun x => C x ^ (-q))
    (by rwa [uIcc_of_le hT]) (fun t ht => by
      rw [min_eq_left hT, max_eq_right hT] at ht
      exact ((law t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (by rwa [uIcc_of_le hT]) (by
      rw [uIcc_of_le hT]; exact cf.mono (image_subset_iff.2 inside))
  rw [a0, aT] at h
  rw [← h]
  have e : EqOn (fun t => ((fun x => C x ^ (-q)) ∘ a) t * (S * (D * C (a t) ^ q)))
      (fun _ => D * S) (uIcc 0 T) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have := pos _ (inside t ht)
    simp only [Function.comp]
    rw [Real.rpow_neg this.le]; field_simp
  rw [intervalIntegral.integral_congr e]; simp; ring

/-- **Mean of a convex function.** `C` is continuous and positive between `a` and `b`. The integral of
`C^(-q)` is at least that for the constant mean value of `C`. -/
theorem mean_le {q a b : ℝ} {C : ℝ → ℝ} (hq : 0 < q) (hab : a < b) (hC : ContinuousOn C (Icc a b))
    (pos : ∀ x ∈ Icc a b, 0 < C x) :
    (b - a) * ((∫ x in a..b, C x) / (b - a)) ^ (-q) ≤ ∫ x in a..b, C x ^ (-q) := by
  have A0 : 0 < b - a := by linarith
  set E := ∫ x in a..b, C x with hE
  have iC : IntervalIntegrable C volume a b :=
    (by rwa [uIcc_of_le hab.le] : ContinuousOn C (uIcc a b)).intervalIntegrable
  have iq : IntervalIntegrable (fun x => C x ^ (-q)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact hC.rpow_const fun x hx => Or.inl (pos x hx).ne'
  have E0 : 0 < E := intervalIntegral.intervalIntegral_pos_of_pos_on iC
    (fun x hx => pos x (Ioo_subset_Icc_self hx)) hab
  set M := E / (b - a) with hM
  have M0 : 0 < M := by positivity
  have each : ∀ x ∈ Icc a b, M ^ (-q) * (1 + q) - M ^ (-q) * q / M * C x ≤ C x ^ (-q) := by
    intro x hx
    have c0 := pos x hx
    have h := tangent hq (y := C x / M) (by positivity)
    rw [Real.div_rpow c0.le M0.le, le_div_iff₀ (by positivity)] at h
    calc _ = (1 + q - q * (C x / M)) * M ^ (-q) := by field_simp
      _ ≤ _ := h
  have h := intervalIntegral.integral_mono_on hab.le
    ((intervalIntegrable_const (c := M ^ (-q) * (1 + q))).sub (iC.const_mul (M ^ (-q) * q / M))) iq each
  rw [intervalIntegral.integral_sub intervalIntegrable_const (iC.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, ← hE] at h
  refine le_trans (le_of_eq ?_) h
  have : E = M * (b - a) := by rw [hM]; field_simp
  rw [this, smul_eq_mul]; field_simp; ring

/-- **One front.** For a crack tip parameter `C` that depends on the grown area, the integral of
`C^(-q)`, which is `D S` times the time, is at least the value of Theorem 1. -/
theorem one_front {q A : ℝ} {C : ℝ → ℝ} (hq : 0 < q) (hA : 0 < A) (hC : ContinuousOn C (Icc 0 A))
    (pos : ∀ x ∈ Icc 0 A, 0 < C x) :
    A ^ (1 + q) / (∫ x in (0 : ℝ)..A, C x) ^ q ≤ ∫ x in (0 : ℝ)..A, C x ^ (-q) := by
  have iC : IntervalIntegrable C volume 0 A :=
    (by rwa [uIcc_of_le hA.le] : ContinuousOn C (uIcc 0 A)).intervalIntegrable
  have E0 := intervalIntegral.intervalIntegral_pos_of_pos_on iC
    (fun x hx => pos x (Ioo_subset_Icc_self hx)) hA
  have h := mean_le hq hA hC pos
  rwa [sub_zero, mean_form hA E0] at h

/-- Theorems 1 and 2 as least times: both are inequalities for `D S T`. -/
theorem least_time {α E D S T M q : ℝ} (hD : 0 < D) (hS : 0 < S) (hE : 0 < E) :
    (α ^ (1 + q) ≤ D * S * T * E ^ q → α ^ (1 + q) / (D * S * E ^ q) ≤ T) ∧
      (M ≤ D * S * T → 1 / (D * S) * M ≤ T) := by
  have h := mul_pos hD hS
  constructor <;> intro k
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [one_div_mul_eq_div, div_le_iff₀ h]; linarith

/-- The least time of Theorem 1 for a rise of the creep power or a front length that is `r` times
as large. -/
theorem least_scaling {q α E D S r : ℝ} (hr : 0 < r) (hE : 0 < E) :
    α ^ (1 + q) / (D * S * (r * E) ^ q) = r ^ (-q) * (α ^ (1 + q) / (D * S * E ^ q)) ∧
      α ^ (1 + q) / (D * (r * S) * E ^ q) = r⁻¹ * (α ^ (1 + q) / (D * S * E ^ q)) := by
  constructor
  · rw [Real.mul_rpow hr.le hE.le, Real.rpow_neg hr.le, ← one_div, div_mul_div_comm, one_mul]
    congr 1; ring
  · rw [← one_div, div_mul_div_comm, one_mul]; congr 1; ring

/-- **Two fronts with different constant values of `C*`** that obey the growth law exactly: the
inequality of Theorem 1 is strict. `D T (S₁ c₁^q + S₂ c₂^q)` is the grown area, and
`D T (S₁ c₁^(1+q) + S₂ c₂^(1+q))` the rise of the creep power. -/
theorem two_fronts {q D T S₁ S₂ c₁ c₂ : ℝ} (hq : 0 < q) (hD : 0 < D) (hT : 0 < T) (h₁ : 0 < S₁)
    (h₂ : 0 < S₂) (k₁ : 0 < c₁) (k₂ : 0 < c₂) (ne : c₁ ≠ c₂) :
    (D * T * (S₁ * c₁ ^ q + S₂ * c₂ ^ q)) ^ (1 + q)
      < D * (S₁ + S₂) * T * (D * T * (S₁ * c₁ ^ (1 + q) + S₂ * c₂ ^ (1 + q))) ^ q := by
  set α := D * T * (S₁ * c₁ ^ q + S₂ * c₂ ^ q) with hα
  set E := D * T * (S₁ * c₁ ^ (1 + q) + S₂ * c₂ ^ (1 + q)) with hE
  have α0 : 0 < α := by positivity
  have E0 : 0 < E := by positivity
  set p := E / α with hp
  have p0 : 0 < p := by positivity
  have point : ∀ c : ℝ, 0 < c → (1 + q) * p ^ (-q) * c ^ q - q * p ^ (-(1 + q)) * c ^ (1 + q)
      = (1 + q) * (c / p) ^ q - q * (c / p) ^ (1 + q) := by
    intro c hc
    rw [Real.div_rpow hc.le p0.le, Real.div_rpow hc.le p0.le, Real.rpow_neg p0.le,
      Real.rpow_neg p0.le]; ring
  have le : ∀ c : ℝ, 0 < c → (1 + q) * p ^ (-q) * c ^ q - q * p ^ (-(1 + q)) * c ^ (1 + q) ≤ 1 :=
    fun c hc => (point c hc).trans_le (core_eq_iff hq (by positivity)).1
  have lt : ∀ c : ℝ, 0 < c → c ≠ p →
      (1 + q) * p ^ (-q) * c ^ q - q * p ^ (-(1 + q)) * c ^ (1 + q) < 1 := fun c hc h =>
    (point c hc).trans_lt (core_lt hq (by positivity) fun h2 => h (by rwa [div_eq_one_iff_eq p0.ne'] at h2))
  have sum : S₁ * ((1 + q) * p ^ (-q) * c₁ ^ q - q * p ^ (-(1 + q)) * c₁ ^ (1 + q))
      + S₂ * ((1 + q) * p ^ (-q) * c₂ ^ q - q * p ^ (-(1 + q)) * c₂ ^ (1 + q)) < S₁ + S₂ := by
    by_cases h : c₁ = p
    · have a := mul_le_mul_of_nonneg_left (le c₁ k₁) h₁.le
      have b := mul_lt_mul_of_pos_left (lt c₂ k₂ fun h2 => ne (h.trans h2.symm)) h₂
      linarith
    · have a := mul_lt_mul_of_pos_left (lt c₁ k₁ h) h₁
      have b := mul_le_mul_of_nonneg_left (le c₂ k₂) h₂.le
      linarith
  have best := (best_p hq α0 E0 p0).2
  rw [← hp] at best
  have s2 := mul_lt_mul_of_pos_left sum (by positivity : 0 < D * T)
  have e : D * T * (S₁ * ((1 + q) * p ^ (-q) * c₁ ^ q - q * p ^ (-(1 + q)) * c₁ ^ (1 + q))
      + S₂ * ((1 + q) * p ^ (-q) * c₂ ^ q - q * p ^ (-(1 + q)) * c₂ ^ (1 + q)))
      = (1 + q) * p ^ (-q) * α - q * p ^ (-(1 + q)) * E := by rw [hα, hE]; ring
  rw [e, best, div_lt_iff₀ (by positivity)] at s2
  linarith

/-- With numbers: a front of the length 1 with `C* = 2`, `q = 1` and `D = 3` sweeps the area 12 in the
time 2. The integral of `1/C*` is 6, which is `D S T`. -/
example : ∫ x in (0 : ℝ)..12, (fun _ => (2 : ℝ)) x ^ (-(1 : ℝ)) = 3 * 1 * 2 :=
  exact_time (a := fun t => 6 * t) (by norm_num) continuousOn_const (fun _ _ => by norm_num) (by simp)
    (by norm_num) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t _ => by
      have := ((hasDerivAt_id t).const_mul (6 : ℝ)).hasDerivWithinAt (s := Icc 0 2)
      refine this.congr_deriv ?_; norm_num

/-- With numbers: twice the front length halves the least time. -/
example : (4 : ℝ) ^ (1 + (1 : ℝ)) / (1 * (2 * 1) * 1 ^ (1 : ℝ)) = 2⁻¹ * (4 ^ (1 + (1 : ℝ)) / (1 * 1 * 1 ^ (1 : ℝ))) :=
  (least_scaling (q := 1) (α := 4) (E := 1) (D := 1) (S := 1) (r := 2) (by norm_num) one_pos).2

/-! ## Section 3.2: many steps -/

/-- Cracks that grow from time `0` to time `T`. `X` labels the points of all crack fronts, and
`ν` measures time × front length, so that fronts may lengthen, join, vanish and appear. -/
structure Growth (X : Type*) [MeasurableSpace X] (D q S T : ℝ) where
  /-- time × length of front -/
  ν : Measure (ℝ × X)
  /-- `C*` at a time and a point of a front -/
  C : ℝ × X → ℝ
  /-- speed of the front there -/
  v : ℝ × X → ℝ
  /-- complementary creep power of the whole body -/
  Ω : ℝ → ℝ
  C_nonneg : ∀ z, 0 ≤ C z
  v_nonneg : ∀ z, 0 ≤ v z
  /-- the growth law, or any slower growth -/
  law : ∀ z, v z ≤ D * C z ^ q
  /-- all fronts together are never longer than `S` -/
  length_le : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ν (Ioc a b ×ˢ univ) ≤ ENNReal.ofReal (S * (b - a))
  v_int : IntegrableOn v (Ioc 0 T ×ˢ univ) ν
  power_int : IntegrableOn (fun z => C z * v z) (Ioc 0 T ×ˢ univ) ν
  /-- the creep power rises at least by what the fronts release: `C*` times new area -/
  balance : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∫ z in Ioc a b ×ˢ univ, C z * v z ∂ν ≤ Ω b - Ω a

variable {X : Type*} [MeasurableSpace X] {D q S T : ℝ}

/-- Area by which the cracks have grown at time `t`. -/
def Growth.area (g : Growth X D q S T) (t : ℝ) : ℝ := ∫ z in Ioc 0 t ×ˢ univ, g.v z ∂g.ν

/-- Growth at one constant `C*`, which is `c`, on a front of constant length `S`. -/
def steady (D q S T c : ℝ) (hD : 0 ≤ D) (hS : 0 ≤ S) (hc : 0 < c) : Growth Unit D q S T where
  ν := (ENNReal.ofReal S • volume).prod (Measure.dirac ())
  C := fun _ => c
  v := fun _ => D * c ^ q
  Ω := fun t => S * (c * (D * c ^ q)) * t
  C_nonneg := fun _ => hc.le
  v_nonneg := fun _ => by positivity
  law := fun _ => le_rfl
  length_le := fun a b _ _ _ => by
    rw [Measure.prod_prod, smul_apply, Real.volume_Ioc, smul_eq_mul,
      ← ENNReal.ofReal_mul hS]; simp
  v_int := integrableOn_const (by
    rw [Measure.prod_prod, smul_apply, Real.volume_Ioc]
    simpa using ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  power_int := integrableOn_const (by
    rw [Measure.prod_prod, smul_apply, Real.volume_Ioc]
    simpa using ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  balance := fun a b _ hab _ => by
    rw [setIntegral_const, Measure.real, Measure.prod_prod, smul_apply, Real.volume_Ioc]
    simp only [measure_univ, mul_one, smul_eq_mul, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal (by linarith)]
    exact le_of_eq (by ring)


theorem steady_area {D q S T c : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    (steady D q S T c hD hS hc).area t = S * (D * c ^ q) * t := by
  change ∫ z in Ioc 0 t ×ˢ univ, D * c ^ q ∂((ENNReal.ofReal S • volume).prod (Measure.dirac ())) = _
  rw [setIntegral_const, Measure.real, Measure.prod_prod, smul_apply, Real.volume_Ioc]
  simp only [measure_univ, mul_one, smul_eq_mul, ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal (by linarith), sub_zero]; ring

/-- **Summation by parts.** `w` are the factors and `η` the errors. -/
theorem abel (w η : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), w i * (η (i + 1) - η i)
      = w m * η (m + 1) - w 0 * η 0 + ∑ i ∈ Finset.range m, (w i - w (i + 1)) * η (i + 1) := by
  induction m with
  | zero => simp; ring
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

/-- The mean of `(1+2e)^(-q)` and `(1-2e)^(-q)` is above 1. -/
theorem uneven {q e : ℝ} (hq : 0 < q) (e0 : 0 < e) (e1 : e < 1 / 2) :
    1 < ((1 + 2 * e) ^ (-q) + (1 - 2 * e) ^ (-q)) / 2 := by
  have a := tangent_lt hq (y := 1 + 2 * e) (by linarith) (by linarith)
  have b := tangent_lt hq (y := 1 - 2 * e) (by linarith) (by linarith)
  linarith

/-- The estimates of the next theorem: exact at the start and at the end, too high in the middle. -/
def high (a c e Ω₀ : ℝ) (i : ℕ) : ℝ :=
  Ω₀ + c * a * if i = 0 then 0 else if i = 1 then 1 / 2 + e else 1

/-- **Theorem 2 is false without the condition that the slopes do not fall.** A front at the constant
`C* = c` grows by the area `a`. The estimate in the middle is too high by `e c a`. All other conditions
of Theorem 2 hold. The sum over the two steps is longer than the true time `T`. -/
theorem falling_slopes {D q S T c e : ℝ} (hD : 0 < D) (hq : 0 < q) (hS : 0 < S) (hT : 0 < T)
    (hc : 0 < c) (e0 : 0 < e) (e1 : e < 1 / 2) :
    let g := steady D q S T c hD.le hS.le hc
    let a := g.area T
    let α : ℕ → ℝ := fun i => i * (a / 2)
    let U := high a c e (g.Ω 0)
    let p : ℕ → ℝ := fun i => if i = 0 then c * (1 + 2 * e) else c * (1 - 2 * e)
    α 0 = 0 ∧ StrictMono α ∧ α 2 ≤ g.area T ∧ U 0 ≤ g.Ω 0 ∧
      (∀ i < 2, ∀ t ∈ Icc 0 T, g.area t = α (i + 1) → g.Ω t ≤ U (i + 1)) ∧
      (∀ i < 2, 0 < p i) ∧ (∀ i < 2, p i * (α (i + 1) - α i) = U (i + 1) - U i) ∧
      D * S * T < ∑ i ∈ Finset.range 2, (α (i + 1) - α i) * p i ^ (-q) := by
  intro g a α U p
  have ha : a = S * (D * c ^ q) * T := steady_area hD.le hS.le hc hT.le
  have a0 : 0 < a := by rw [ha]; positivity
  have hΩ : ∀ t ∈ Icc 0 T, g.Ω t = g.Ω 0 + c * g.area t := by
    intro t ht
    rw [show g.area t = S * (D * c ^ q) * t from steady_area hD.le hS.le hc ht.1]
    change S * (c * (D * c ^ q)) * t = S * (c * (D * c ^ q)) * 0 + _; ring
  refine ⟨by simp [α], fun i j h => ?_, by simp only [α]; push_cast; linarith, by simp [U, high], ?_, ?_, ?_, ?_⟩
  · have : (i : ℝ) < j := by exact_mod_cast h
    exact mul_lt_mul_of_pos_right this (by positivity)
  · intro i hi t ht h
    rw [hΩ t ht, h]
    have k := mul_pos hc a0
    interval_cases i <;> simp [α, U, high] <;> nlinarith
  · intro i hi
    interval_cases i <;> simp only [p] <;> norm_num <;> nlinarith
  · intro i hi
    interval_cases i <;> simp [α, U, p, high] <;> ring
  · have u := uneven hq e0 e1
    have cq : 0 < c ^ q := by positivity
    have e2 : ∑ i ∈ Finset.range 2, (α (i + 1) - α i) * p i ^ (-q)
        = D * S * T * (((1 + 2 * e) ^ (-q) + (1 - 2 * e) ^ (-q)) / 2) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, α, p]
      norm_num
      rw [Real.mul_rpow hc.le (by linarith), Real.mul_rpow hc.le (by linarith), ha,
        Real.rpow_neg hc.le]
      field_simp; ring
    rw [e2]
    have : 0 < D * S * T := by positivity
    nlinarith

/-- **Error of the sum over steps.** `C` is the crack tip parameter of a front as a function of the
grown area. It is continuous and does not fall. `p i` is its mean value in step `i`, and no step is
longer than `δ`. Then the sum of Theorem 2 differs from the integral, which is `D S` times the true
time, by at most `δ (C(0)^(-q) - C(A)^(-q))`. -/
theorem partition_error {q A δ : ℝ} {C : ℝ → ℝ} (hq : 0 < q) (hC : ContinuousOn C (Icc 0 A))
    (mono : MonotoneOn C (Icc 0 A)) (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α)
    (αk : α k = A) (pos : 0 < C 0) (step : ∀ i < k, α (i + 1) - α i ≤ δ)
    (mean : ∀ i < k, p i * (α (i + 1) - α i) = ∫ x in α i..α (i + 1), C x) :
    |∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) - ∫ x in (0 : ℝ)..A, C x ^ (-q)|
      ≤ δ * (C 0 ^ (-q) - C A ^ (-q)) := by
  have A0 : 0 ≤ A := by rw [← αk, ← α0]; exact αm.monotone (Nat.zero_le k)
  have mem : ∀ i ≤ k, α i ∈ Icc 0 A := fun i hi =>
    ⟨by rw [← α0]; exact αm.monotone (Nat.zero_le i), by rw [← αk]; exact αm.monotone hi⟩
  have cpos : ∀ x ∈ Icc 0 A, 0 < C x := fun x hx => pos.trans_le (mono ⟨le_rfl, A0⟩ hx hx.1)
  have cf : ContinuousOn (fun x => C x ^ (-q)) (Icc 0 A) :=
    hC.rpow_const fun x hx => Or.inl (cpos x hx).ne'
  have anti : ∀ x ∈ Icc 0 A, ∀ y ∈ Icc 0 A, x ≤ y → C y ^ (-q) ≤ C x ^ (-q) := fun x hx y hy h =>
    Real.rpow_le_rpow_of_nonpos (cpos x hx) (mono hx hy h) (by linarith)
  have sub : ∀ i < k, Icc (α i) (α (i + 1)) ⊆ Icc 0 A := fun i hi =>
    Icc_subset_Icc (mem i hi.le).1 (mem (i + 1) hi).2
  have iv : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc 0 A) → ∀ i < k,
      IntervalIntegrable f volume (α i) (α (i + 1)) := fun f hf i hi =>
    (by rw [uIcc_of_le (αm (Nat.lt_succ_self i)).le]; exact hf.mono (sub i hi) :
      ContinuousOn f (uIcc (α i) (α (i + 1)))).intervalIntegrable
  have bound : ∀ (f : ℝ → ℝ) (l u : ℝ), ContinuousOn f (Icc 0 A) → ∀ i < k,
      (∀ x ∈ Icc (α i) (α (i + 1)), l ≤ f x ∧ f x ≤ u) →
      l * (α (i + 1) - α i) ≤ ∫ x in α i..α (i + 1), f x ∧
        ∫ x in α i..α (i + 1), f x ≤ u * (α (i + 1) - α i) := by
    intro f l u hf i hi h
    have le := (αm (Nat.lt_succ_self i)).le
    have h1 := intervalIntegral.integral_mono_on le (intervalIntegrable_const (c := l)) (iv f hf i hi)
      fun x hx => (h x hx).1
    have h2 := intervalIntegral.integral_mono_on le (iv f hf i hi) (intervalIntegrable_const (c := u))
      fun x hx => (h x hx).2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1 h2
    exact ⟨h1, h2⟩
  have total : ∑ i ∈ Finset.range k, ∫ x in α i..α (i + 1), C x ^ (-q) = ∫ x in (0 : ℝ)..A, C x ^ (-q) := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i hi => iv _ cf i hi, α0, αk]
  rw [← total, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have tele : ∑ i ∈ Finset.range k, δ * (C (α i) ^ (-q) - C (α (i + 1)) ^ (-q))
      = δ * (C 0 ^ (-q) - C A ^ (-q)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i => C (α i) ^ (-q)), α0, αk]
  rw [← tele]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h0 : 0 < α (i + 1) - α i := by linarith [αm (Nat.lt_succ_self i)]
  have m0 := mem i hi.le
  have m1 := mem (i + 1) hi
  have c0 := cpos _ m0
  have bC := bound C (C (α i)) (C (α (i + 1))) hC i hi fun x hx =>
    ⟨mono m0 (sub i hi hx) hx.1, mono (sub i hi hx) m1 hx.2⟩
  rw [← mean i hi] at bC
  have pl : C (α i) ≤ p i := le_of_mul_le_mul_right bC.1 h0
  have pu : p i ≤ C (α (i + 1)) := le_of_mul_le_mul_right bC.2 h0
  have fu : p i ^ (-q) ≤ C (α i) ^ (-q) := Real.rpow_le_rpow_of_nonpos c0 pl (by linarith)
  have fl : C (α (i + 1)) ^ (-q) ≤ p i ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos (c0.trans_le pl) pu (by linarith)
  have bf := bound _ (C (α (i + 1)) ^ (-q)) (C (α i) ^ (-q)) cf i hi fun x hx =>
    ⟨anti x (sub i hi hx) _ m1 hx.2, anti _ m0 x (sub i hi hx) hx.1⟩
  have d0 : 0 ≤ C (α i) ^ (-q) - C (α (i + 1)) ^ (-q) := by linarith
  have st := step i hi
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right st d0, mul_le_mul_of_nonneg_left fu h0.le,
    mul_le_mul_of_nonneg_left fl h0.le, bf.1, bf.2]

/-- **The sum of Theorem 2 is at most the integral.** `p i` is the mean value of `C` in step `i`. -/
theorem sum_le_integral {q A : ℝ} {C : ℝ → ℝ} (hq : 0 < q) (hC : ContinuousOn C (Icc 0 A))
    (pos : ∀ x ∈ Icc 0 A, 0 < C x) (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α)
    (αk : α k = A) (mean : ∀ i < k, p i * (α (i + 1) - α i) = ∫ x in α i..α (i + 1), C x) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ ∫ x in (0 : ℝ)..A, C x ^ (-q) := by
  have sub : ∀ i < k, Icc (α i) (α (i + 1)) ⊆ Icc 0 A := fun i hi =>
    Icc_subset_Icc (by rw [← α0]; exact αm.monotone (Nat.zero_le i))
      (by rw [← αk]; exact αm.monotone hi)
  have cf : ContinuousOn (fun x => C x ^ (-q)) (Icc 0 A) :=
    hC.rpow_const fun x hx => Or.inl (pos x hx).ne'
  rw [← αk, ← α0, ← intervalIntegral.sum_integral_adjacent_intervals fun i hi => ?_]
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have lt := αm (Nat.lt_succ_self i)
    have h := mean_le hq lt (hC.mono (sub i hi)) fun x hx => pos x (sub i hi hx)
    have e : (∫ x in α i..α (i + 1), C x) / (α (i + 1) - α i) = p i := by
      rw [← mean i hi]; exact mul_div_cancel_right₀ _ (sub_pos.2 lt).ne'
    rwa [Nat.succ_eq_add_one, e] at h
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (αm (Nat.lt_succ_self i)).le]; exact cf.mono (sub i hi)

/-- With numbers: an estimate that is too high by a quarter of the rise makes the sum longer than 1. -/
example : (1 : ℝ) < ((1 + 2 * (1 / 4)) ^ (-(1 : ℝ)) + (1 - 2 * (1 / 4)) ^ (-(1 : ℝ))) / 2 :=
  uneven one_pos (by norm_num) (by norm_num)

/-! ## Section 3.3: creep power -/

/-- A virtual motion of a body: its strain-rate field, and the power that the loads do in it. -/
structure Motion (B E : Type*) where
  rate : B → E
  load : ℝ

section Body
variable {B E : Type*} [MeasurableSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A stress field is in equilibrium with the loads if its power is that of the loads in every
motion that the cracked body can make. -/
def Balances (vol : Measure B) (K : Set (Motion B E)) (σ : B → E) : Prop :=
  ∀ m ∈ K, Integrable (fun x => inner ℝ (σ x) (m.rate x)) vol ∧
    ∫ x, inner ℝ (σ x) (m.rate x) ∂vol = m.load

/-- The values of `∫ w(σ)` over all stress fields in equilibrium. -/
def powers (vol : Measure B) (w : E → ℝ) (K : Set (Motion B E)) : Set ℝ :=
  {e | ∃ σ, Balances vol K σ ∧ Integrable (fun x => w (σ x)) vol ∧ e = ∫ x, w (σ x) ∂vol}

/-- The complementary creep power in steady creep: the least of these values. -/
def creepPower (vol : Measure B) (w : E → ℝ) (K : Set (Motion B E)) : ℝ := sInf (powers vol w K)

variable {vol : Measure B} {w : E → ℝ} {K K' : Set (Motion B E)}

theorem powers_bddBelow (hw : ∀ s, 0 ≤ w s) : BddBelow (powers vol w K) :=
  ⟨0, by rintro e ⟨σ, _, _, rfl⟩; exact integral_nonneg fun x => hw _⟩

/-- Every stress field in equilibrium gives an upper bound. -/
theorem creepPower_le (hw : ∀ s, 0 ≤ w s) {σ : B → E} (h : Balances vol K σ)
    (hi : Integrable (fun x => w (σ x)) vol) : creepPower vol w K ≤ ∫ x, w (σ x) ∂vol :=
  csInf_le (powers_bddBelow hw) ⟨σ, h, hi, rfl⟩

/-- Every motion gives a lower bound. `d` is a dissipation function that goes with `w`. -/
theorem le_creepPower {d : E → ℝ} {m : Motion B E} (hm : m ∈ K)
    (hd : ∀ x s, inner ℝ s (m.rate x) ≤ w s + d (m.rate x))
    (hdi : Integrable (fun x => d (m.rate x)) vol) (hne : (powers vol w K).Nonempty) :
    m.load - ∫ x, d (m.rate x) ∂vol ≤ creepPower vol w K := by
  refine le_csInf hne ?_
  rintro e ⟨σ, hb, hi, rfl⟩
  obtain ⟨h1, h2⟩ := hb m hm
  rw [← h2, sub_le_iff_le_add, ← integral_add hi hdi]
  exact integral_mono h1 (hi.add hdi) fun x => hd x (σ x)

end Body

/-- Stresses and strain rates in three dimensions. -/
abbrev Tensor := EuclideanSpace ℝ (Fin 3 × Fin 3)

def trace (s : Tensor) : ℝ := s (0, 0) + s (1, 1) + s (2, 2)

/-- The deviator. -/
def dev (s : Tensor) : Tensor := WithLp.toLp 2 fun i => s i - if i.1 = i.2 then trace s / 3 else 0

/-- The equivalent stress of von Mises. -/
def mises (s : Tensor) : ℝ := √(3 / 2) * ‖dev s‖

/-- Complementary creep power per volume in Norton creep, `rate = A (stress)^n`. -/
def norton (A n : ℝ) (s : Tensor) : ℝ := A * mises s ^ (n + 1) / (n + 1)

theorem mises_nonneg (s : Tensor) : 0 ≤ mises s := by unfold mises; positivity

theorem norton_nonneg {A n : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n) (s : Tensor) : 0 ≤ norton A n s := by
  have := mises_nonneg s; unfold norton; positivity


/-- The creep rate of the multiaxial Norton law, `3/2 A mises^(n-1)` times the deviator. -/
def flow (A n : ℝ) (s : Tensor) : Tensor := (3 / 2 * (A * mises s ^ (n - 1))) • dev s

/-- Uniaxial tension along the third axis. -/
def tension (s : ℝ) : Tensor := WithLp.toLp 2 fun i => if i = (2, 2) then s else 0

theorem mises_sq (s : Tensor) : mises s * mises s = 3 / 2 * ‖dev s‖ ^ 2 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  unfold mises
  linear_combination ‖dev s‖ ^ 2 * this

/-- Only the deviator of a stress does work in a motion that keeps the volume. -/
theorem inner_dev (s e : Tensor) (h : trace e = 0) : inner ℝ s e = inner ℝ (dev s) e := by
  have : e (0, 0) + e (1, 1) + e (2, 2) = 0 := h
  simp [PiLp.inner_apply, dev, trace, Fintype.sum_prod_type, Fin.sum_univ_three]
  linear_combination (s (0, 0) + s (1, 1) + s (2, 2)) / 3 * this

theorem trace_dev (s : Tensor) : trace (dev s) = 0 := by simp [trace, dev]; ring

/-- In uniaxial tension the multiaxial law gives the Norton law `A s^n` along the axis and `-A s^n / 2`
across it. -/
theorem flow_tension {A n s : ℝ} (hn : 0 < n) (hs : 0 ≤ s) :
    flow A n (tension s) (2, 2) = A * s ^ n ∧ flow A n (tension s) (0, 0) = -(A * s ^ n) / 2 ∧
      flow A n (tension s) (1, 1) = -(A * s ^ n) / 2 := by
  have hm : mises (tension s) = s := by
    have h : ‖dev (tension s)‖ = √(2 / 3 * s ^ 2) := by
      rw [EuclideanSpace.norm_eq]; congr 1
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, dev, tension, trace]; ring
    rw [mises, h, ← Real.sqrt_mul (by norm_num), show 3 / 2 * (2 / 3 * s ^ 2) = s ^ 2 by ring,
      Real.sqrt_sq hs]
  have e : s ^ (n - 1) * s = s ^ n := by
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow hn.ne']
    · rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  rw [flow, hm, ← e]
  refine ⟨?_, ?_, ?_⟩ <;> simp [dev, tension, trace] <;> ring

theorem pow_split {x n : ℝ} (hx : 0 ≤ x) (hn : 0 < n) : x ^ (n - 1) * (x * x) = x ^ (n + 1) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, mul_zero, mul_zero, Real.zero_rpow (by linarith)]
  · rw [show n + 1 = (n - 1) + 1 + 1 by ring, Real.rpow_add_one h.ne', Real.rpow_add_one h.ne']; ring

/-- The stress does the power `(n+1) w` at its own creep rate. -/
theorem inner_flow {A n : ℝ} (hn : 0 < n) (s : Tensor) :
    inner ℝ s (flow A n s) = (n + 1) * norton A n s := by
  have h : inner ℝ s (dev s) = ‖dev s‖ ^ 2 := by
    rw [inner_dev s _ (trace_dev s), real_inner_self_eq_norm_sq]
  have h1 := mises_sq s
  have h2 := pow_split (mises_nonneg s) hn
  rw [flow, inner_smul_right, h, norton]
  rw [show (n + 1) * (A * mises s ^ (n + 1) / (n + 1)) = A * mises s ^ (n + 1) by field_simp, ← h2, h1]
  ring

/-- Young's inequality for two numbers that are not negative. -/
theorem young_two {n x y : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ^ n ≤ x ^ (n + 1) / (n + 1) + n / (n + 1) * y ^ (n + 1) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (n + 1)) (w₂ := n / (n + 1))
    (p₁ := x ^ (n + 1)) (p₂ := y ^ (n + 1)) (by positivity) (by positivity)
    (by positivity) (by positivity) (by field_simp; ring)
  rw [← Real.rpow_mul hx, ← Real.rpow_mul hy, show (n + 1) * (1 / (n + 1)) = 1 by field_simp,
    show (n + 1) * (n / (n + 1)) = n by field_simp, Real.rpow_one] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- Another stress `r` does at most the power `A mises(r) mises(s)^n` at the creep rate of `s`. -/
theorem inner_flow_le {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) (r s : Tensor) :
    inner ℝ r (flow A n s) ≤ A * (mises r * mises s ^ n) := by
  have hm := mises_nonneg s
  rw [flow, inner_smul_right, inner_dev r _ (trace_dev s)]
  have h := real_inner_le_norm (dev r) (dev s)
  have k : 3 / 2 * (‖dev r‖ * ‖dev s‖) = mises r * mises s := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    unfold mises; linear_combination (-(‖dev r‖ * ‖dev s‖)) * this
  have e : mises s ^ (n - 1) * mises s = mises s ^ n := by
    rcases hm.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow hn.ne']
    · rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  calc _ ≤ 3 / 2 * (A * mises s ^ (n - 1)) * (‖dev r‖ * ‖dev s‖) := by gcongr
    _ = A * mises s ^ (n - 1) * (mises r * mises s) := by rw [← k]; ring
    _ = _ := by rw [← e]; ring

/-- **The creep power per volume lies above its tangent.** `s` is the real stress and `r` any other. -/
theorem norton_tangent {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) (r s : Tensor) :
    norton A n s + inner ℝ (r - s) (flow A n s) ≤ norton A n r := by
  have h := inner_flow_le hA hn r s
  have y := mul_le_mul_of_nonneg_left (young_two hn (mises_nonneg r) (mises_nonneg s)) hA
  have f := inner_flow (A := A) hn s
  have e : A * (mises r ^ (n + 1) / (n + 1) + n / (n + 1) * mises s ^ (n + 1))
      = norton A n r + n * norton A n s := by unfold norton; field_simp
  rw [e] at y
  rw [inner_sub_left, f]; linarith

/-- **Minimum principle.** `σ` is in equilibrium with the loads, and its creep rate is the strain rate
of a motion `m` that the body can make. So `σ` is the real stress of steady creep. Then no stress field
in equilibrium has a lower creep power, the creep power of the body is that of `σ`, and the power of
the loads is `n + 1` times as large. -/
theorem real_least {B : Type*} [MeasurableSpace B] {vol : Measure B} {K : Set (Motion B Tensor)}
    {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) {σ : B → Tensor} (hσ : Balances vol K σ)
    {m : Motion B Tensor} (hm : m ∈ K) (real : ∀ x, m.rate x = flow A n (σ x)) :
    (∀ r, Balances vol K r → Integrable (fun x => norton A n (r x)) vol →
      ∫ x, norton A n (σ x) ∂vol ≤ ∫ x, norton A n (r x) ∂vol) ∧
    creepPower vol (norton A n) K = ∫ x, norton A n (σ x) ∂vol ∧
    m.load = (n + 1) * creepPower vol (norton A n) K := by
  obtain ⟨i1, h1⟩ := hσ m hm
  have e : (fun x => inner ℝ (σ x) (m.rate x)) = fun x => (n + 1) * norton A n (σ x) := by
    funext x; rw [real, inner_flow hn]
  rw [e] at i1 h1
  have i0 : Integrable (fun x => norton A n (σ x)) vol := by
    have := i1.const_mul (n + 1)⁻¹
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    field_simp
  have least : ∀ r, Balances vol K r → Integrable (fun x => norton A n (r x)) vol →
      ∫ x, norton A n (σ x) ∂vol ≤ ∫ x, norton A n (r x) ∂vol := by
    intro r hr ir
    obtain ⟨i2, h2⟩ := hr m hm
    have t : ∫ x, (inner ℝ (r x) (m.rate x) - n * norton A n (σ x)) ∂vol ≤ ∫ x, norton A n (r x) ∂vol := by
      refine integral_mono (i2.sub (i0.const_mul n)) ir fun x => ?_
      have := norton_tangent hA hn (r x) (σ x)
      rw [inner_sub_left, inner_flow hn] at this
      simp only [real]; linarith
    rw [integral_sub i2 (i0.const_mul n), h2, integral_const_mul, ← h1, integral_const_mul] at t
    linarith
  have c : creepPower vol (norton A n) K = ∫ x, norton A n (σ x) ∂vol := by
    refine le_antisymm (creepPower_le (norton_nonneg hA hn.le) hσ i0) ?_
    refine le_csInf ⟨_, σ, hσ, i0, rfl⟩ ?_
    rintro _ ⟨r, hr, ir, rfl⟩
    exact least r hr ir
  exact ⟨least, c, by rw [c, ← h1, integral_const_mul]⟩

/-- With numbers: a body of the volume 1 under uniform tension 2, with `A = 1` and `n = 3`, that can only
make its own creep motion. Its creep power is a quarter of the power of the load. -/
example {s : Tensor} :
    inner ℝ s (flow 1 3 s) = (3 + 1) * creepPower (Measure.dirac ()) (norton 1 3)
      {(⟨fun _ => flow 1 3 s, inner ℝ s (flow 1 3 s)⟩ : Motion Unit Tensor)} :=
  (real_least (A := 1) (n := 3) (vol := Measure.dirac ()) (σ := fun _ => s)
    (m := ⟨fun _ => flow 1 3 s, inner ℝ s (flow 1 3 s)⟩) zero_le_one (by norm_num)
    (by intro m hm; rw [mem_singleton_iff] at hm; subst hm; simp) (mem_singleton _) fun _ => rfl).2.2

/-- **Two parallel bars.** Bar 1 has the share `f` of the section and carries the share `b` of the load.
The creep power, relative to the intact pair with equal stresses, is at least 1. It is 1 for `b = f`,
and `(1/f)^n` for `b = 1`, if bar 2 is cut. -/
theorem two_bars {n f b : ℝ} (hn : 0 < n) (f0 : 0 < f) (f1 : f < 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    1 ≤ f * (b / f) ^ (n + 1) + (1 - f) * ((1 - b) / (1 - f)) ^ (n + 1) ∧
      f * (f / f) ^ (n + 1) + (1 - f) * ((1 - f) / (1 - f)) ^ (n + 1) = 1 ∧
      f * (1 / f) ^ (n + 1) + (1 - f) * ((1 - 1) / (1 - f)) ^ (n + 1) = (1 / f) ^ n := by
  have g0 : 0 < 1 - f := by linarith
  have t : ∀ y : ℝ, 0 ≤ y → 1 + (n + 1) * (y - 1) ≤ y ^ (n + 1) := fun y hy => by
    have := one_add_mul_self_le_rpow_one_add (s := y - 1) (by linarith) (p := n + 1) (by linarith)
    simpa using this
  refine ⟨?_, by rw [div_self f0.ne', div_self g0.ne']; simp, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (t (b / f) (by positivity)) f0.le
    have h2 := mul_le_mul_of_nonneg_left (t ((1 - b) / (1 - f)) (div_nonneg (by linarith) g0.le)) g0.le
    have e1 : f * (1 + (n + 1) * (b / f - 1)) = f + (n + 1) * (b - f) := by field_simp
    have e2 : (1 - f) * (1 + (n + 1) * ((1 - b) / (1 - f) - 1)) = (1 - f) + (n + 1) * (f - b) := by
      field_simp; ring
    rw [e1] at h1; rw [e2] at h2; linarith
  · rw [sub_self, zero_div, Real.zero_rpow (by linarith), mul_zero, add_zero,
      Real.rpow_add (by positivity), Real.rpow_one]
    field_simp

/-! ### A bar in plane strain -/

section Bar
variable {Y : Type*} [MeasurableSpace Y] (F : Measure Y) [IsFiniteMeasure F] (H P : ℝ)

/-- A bar of any cross-section `Y`, with the area measure `F`, from `-H` to `H`. -/
abbrev bar : Measure (Y × ℝ) := F.prod (volume.restrict (Ioc (-H) H))

/-- A motion of the bar with the cracks `Z` in its mid section, under the load `P` at ends that stay
plane and parallel: `u` is the axial velocity, smooth along each line that does not meet a crack, and
the ends part at the rate `δ`. -/
def IsAxial (Z : Set Y) (m : Motion (Y × ℝ) Tensor) : Prop :=
  ∃ (u : Y × ℝ → ℝ) (δ : ℝ), m.load = P * δ ∧
    Integrable (fun x => m.rate x (2, 2)) (bar F H) ∧
    ∀ y ∉ Z, u (y, H) - u (y, -H) = δ ∧
      (∀ z ∈ Icc (-H) H, HasDerivWithinAt (fun z => u (y, z)) (m.rate (y, z) (2, 2)) (Icc (-H) H) z) ∧
      IntervalIntegrable (fun z => m.rate (y, z) (2, 2)) volume (-H) H

/-- The bound of Theorem 3a as a function of the uncracked area `a`. -/
def barPower (H P A n a : ℝ) : ℝ := 2 * H * a * (A * (P / a) ^ (n + 1) / (n + 1))


/-- The stress in a bar whose strain along the second axis is prevented: `s` along the bar and `s/2`
along the second axis. -/
def walled (s : ℝ) : Tensor :=
  WithLp.toLp 2 fun i => if i = (2, 2) then s else if i = (1, 1) then s / 2 else 0

theorem mises_walled {s : ℝ} (hs : 0 ≤ s) : mises (walled s) = √3 / 2 * s := by
  have h : ‖dev (walled s)‖ = √(1 / 2 * s ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, dev, walled, trace]; ring
  rw [mises, h, ← Real.sqrt_mul (by norm_num), show 3 / 2 * (1 / 2 * s ^ 2) = 3 * (s / 2) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring

/-- Uniform stretching at the rate `e` without strain along the second axis. -/
def squeeze (e : ℝ) : Tensor :=
  WithLp.toLp 2 fun i => if i = (2, 2) then e else if i = (0, 0) then -e else 0

/-- **Plane strain.** A bar without cracks, whose walls prevent all strain along the second axis. The
uniform stretching without this strain is a motion that the supports allow. Then the creep power is
`(√3/2)^(n+1)` times that of the bar with free contraction. -/
theorem plane_strain {A n : ℝ} (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 < P)
    (hF : 0 < F.real univ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hK : ∀ m ∈ K, IsAxial F H P ∅ m ∧ ∀ x, m.rate x (1, 1) = 0)
    (free : ∀ e : ℝ, (⟨fun _ => squeeze e, P * (2 * H * e)⟩ : Motion (Y × ℝ) Tensor) ∈ K) :
    creepPower (bar F H) (norton A n) K = (√3 / 2) ^ (n + 1) * barPower H P A n (F.real univ) := by
  set s := P / F.real univ with hs
  have s0 : 0 < s := by positivity
  have bal : Balances (bar F H) K fun _ => walled s := by
    intro m hmK
    obtain ⟨⟨u, δ, hl, hi, hu⟩, h1⟩ := hK m hmK
    have e : (fun x => inner ℝ (walled s) (m.rate x)) = fun x => s * m.rate x (2, 2) := by
      funext x
      have := h1 x
      simp [PiLp.inner_apply, walled, Fintype.sum_prod_type, Fin.sum_univ_three, this]; ring
    rw [e]
    refine ⟨hi.const_mul s, ?_⟩
    rw [integral_const_mul, integral_prod _ hi, hl]
    have inn : ∀ y, ∫ z in Ioc (-H) H, m.rate (y, z) (2, 2) = δ := by
      intro y
      obtain ⟨h1, h2, h3⟩ := hu y (notMem_empty y)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -H ≤ H)
        (f := fun z => u (y, z)) (f' := fun z => m.rate (y, z) (2, 2))
        (fun z hz => (h2 z hz).continuousWithinAt)
        (fun z hz => (h2 z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)) h3
      rwa [intervalIntegral.integral_of_le (by linarith), h1] at this
    simp_rw [inn]
    rw [integral_const, smul_eq_mul, hs]; field_simp
  set e := 3 / 4 * (A * mises (walled s) ^ (n - 1) * s) with he
  have fl : flow A n (walled s) = squeeze e := by
    ext i
    rw [flow, he]
    obtain ⟨a, b⟩ := i
    fin_cases a <;> fin_cases b <;> simp [dev, walled, squeeze, trace] <;> first | (right; ring) | ring
  have hm := free e
  have r := (real_least hA.le hn bal hm fun _ => fl.symm).2.1
  rw [r, integral_const, smul_eq_mul]
  have hv : (bar F H).real univ = 2 * H * F.real univ := by
    rw [Measure.real, bar, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith), Measure.real]; ring
  rw [hv, norton, mises_walled s0.le, Real.mul_rpow (by positivity) s0.le, barPower, ← hs]; ring

/-- The conditions of `plane_strain` are met by the set of all axial motions without strain along the
second axis. -/
theorem plane_strain_all {A n : ℝ} (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 < P)
    (hF : 0 < F.real univ) :
    creepPower (bar F H) (norton A n) {m | IsAxial F H P ∅ m ∧ ∀ x, m.rate x (1, 1) = 0}
      = (√3 / 2) ^ (n + 1) * barPower H P A n (F.real univ) := by
  refine plane_strain F H P hA hn hH hP hF (fun m hm => hm) fun e => ?_
  refine ⟨⟨fun x => e * x.2, 2 * H * e, rfl, integrable_const _, fun y _ => ⟨by ring, fun z _ => ?_, ?_⟩⟩,
    fun x => by simp [squeeze]⟩
  · simpa [squeeze] using ((hasDerivAt_id z).const_mul e).hasDerivWithinAt
  · exact intervalIntegrable_const

/-- The factor of plane strain is below 1. -/
theorem plane_strain_lower {n : ℝ} (hn : 0 < n) : (√3 / 2) ^ (n + 1) < 1 := by
  refine Real.rpow_lt_one (by positivity) ?_ (by linarith)
  have : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end Bar

/-! ### The slopes of Theorem 4 -/

section Slopes
variable {H P A n : ℝ}

theorem barPower_eq (hP : 0 < P) {a : ℝ} (ha : 0 < a) :
    barPower H P A n a = 2 * H * A * P ^ (n + 1) / (n + 1) * a ^ (-n) := by
  unfold barPower
  rw [Real.div_rpow hP.le ha.le, Real.rpow_add ha, Real.rpow_one, Real.rpow_neg ha.le]
  field_simp

/-- The crack tip parameter that belongs to the bound: the derivative of `barPower` with respect to
the grown area, for the area `B - x`. -/
def slope (H P A n B x : ℝ) : ℝ := n / (n + 1) * (2 * H * A * P ^ (n + 1)) * (B - x) ^ (-(n + 1))

/-- `slope` is the derivative of the bound with respect to the grown area `x < B`. -/
theorem slope_deriv (hn : 0 < n) (hP : 0 < P) {B x : ℝ} (hx : x < B) :
    HasDerivAt (fun x => barPower H P A n (B - x)) (slope H P A n B x) x := by
  have hb : 0 < B - x := by linarith
  have h1 : HasDerivAt (fun x => B - x) (-1) x := (hasDerivAt_id' x).const_sub B
  have h2 := (h1.rpow_const (p := -n) (Or.inl hb.ne')).const_mul (2 * H * A * P ^ (n + 1) / (n + 1))
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [gt_mem_nhds hx] with y hy
    rw [barPower_eq hP (by linarith)]
  · rw [slope, show -(n + 1) = -n - 1 by ring]; field_simp

theorem slope_mono (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A) {B x y : ℝ} (hxy : x ≤ y)
    (hy : y < B) : slope H P A n B x ≤ slope H P A n B y := by
  unfold slope
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

theorem slope_cont {B b : ℝ} (hb : b < B) : ContinuousOn (slope H P A n B) (Icc 0 b) := by
  unfold slope
  refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun x hx => Or.inl ?_)
  have := hx.2; exact (by linarith : 0 < B - x).ne'

theorem slope_integral (hn : 0 < n) (hP : 0 < P) {B x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y < B) :
    ∫ z in x..y, slope H P A n B z = barPower H P A n (B - y) - barPower H P A n (B - x) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => barPower H P A n (B - x)) ?_ ?_
  · intro z hz; rw [uIcc_of_le hxy] at hz; exact slope_deriv hn hP (by linarith [hz.2])
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hxy]
    exact (slope_cont hy).mono (Icc_subset_Icc_left h0)

/-- **The slopes of the bound rise by themselves.** For three grown areas `x < y < z` the slope
between `y` and `z` is not lower than that between `x` and `y`. `B` is the area `F - F_c`. -/
theorem slopes_rise (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A) {B x y z : ℝ} (h0 : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) (hz : z < B) :
    0 < (barPower H P A n (B - y) - barPower H P A n (B - x)) / (y - x) ∧
    (barPower H P A n (B - y) - barPower H P A n (B - x)) / (y - x)
      ≤ (barPower H P A n (B - z) - barPower H P A n (B - y)) / (z - y) := by
  have iv : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < B → IntervalIntegrable (slope H P A n B) volume a b :=
    fun a b ha hab hb => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]; exact (slope_cont hb).mono (Icc_subset_Icc_left ha)
  have hy0 : 0 ≤ y := by linarith
  have pos : ∀ a < B, 0 < slope H P A n B a := fun a ha => by
    have : 0 < B - a := by linarith
    unfold slope; positivity
  rw [← slope_integral hn hP h0 hxy.le (hyz.trans hz), ← slope_integral hn hP hy0 hyz.le hz]
  have up := intervalIntegral.integral_mono_on hxy.le (iv x y h0 hxy.le (hyz.trans hz))
    (intervalIntegrable_const (c := slope H P A n B y))
    fun t ht => slope_mono hn hP hH hA ht.2 (hyz.trans hz)
  have lo := intervalIntegral.integral_mono_on hyz.le (intervalIntegrable_const (c := slope H P A n B y))
    (iv y z hy0 hyz.le hz) fun t ht => slope_mono hn hP hH hA ht.1 (ht.2.trans_lt hz)
  rw [intervalIntegral.integral_const, smul_eq_mul] at up lo
  have d1 : 0 < y - x := by linarith
  have d2 : 0 < z - y := by linarith
  have a := (div_le_iff₀ d1).2 (up.trans_eq (mul_comm _ _))
  have b := (le_div_iff₀ d2).2 ((mul_comm _ _).trans_le lo)
  refine ⟨div_pos ?_ d1, a.trans b⟩
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (iv x y h0 hxy.le (hyz.trans hz))
    (fun t ht => pos t (by linarith [ht.2])) hxy

/-- **The first slope can be too high.** With `F = 1`, `F_c = 0.1`, `n = 3` and steps of 0.01 the first
slope, which starts from the bar without cracks, is higher than the second one. -/
theorem first_slope_example :
    (barPower (1 / 2) 1 1 3 (1 - 1 / 10 - 2 / 100) - barPower (1 / 2) 1 1 3 (1 - 1 / 10 - 1 / 100)) / (1 / 100)
      < (barPower (1 / 2) 1 1 3 (1 - 1 / 10 - 1 / 100) - barPower (1 / 2) 1 1 3 1) / (1 / 100) := by
  have e : ∀ a : ℝ, 0 < a → barPower (1 / 2) 1 1 3 a = 1 / (4 * a ^ 3) := by
    intro a ha
    unfold barPower
    rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; field_simp
  rw [e _ (by norm_num), e _ (by norm_num), e _ (by norm_num)]; norm_num

/-- **Closed form of the integral** of `slope^(-q)` over the grown area `a < B`. -/
theorem slope_closed {q a B : ℝ} (hq : 0 < q) (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A)
    (a0 : 0 < a) (hB : a < B) :
    ∫ x in (0 : ℝ)..a, slope H P A n B x ^ (-q) = (n / (n + 1) * (2 * H * A * P ^ (n + 1))) ^ (-q)
      * ((B ^ ((n + 1) * q + 1) - (B - a) ^ ((n + 1) * q + 1)) / ((n + 1) * q + 1)) := by
  set κ := n / (n + 1) * (2 * H * A * P ^ (n + 1)) with hκ
  have κ0 : 0 < κ := by positivity
  set m := (n + 1) * q + 1 with hm
  have m1 : 0 < m := by positivity
  have pos : ∀ x ∈ Icc 0 a, 0 < slope H P A n B x := fun x hx => by
    have : 0 < B - x := by linarith [hx.2]
    unfold slope; positivity
  have d : ∀ x ∈ uIcc 0 a, HasDerivAt (fun x => κ ^ (-q) * (-(B - x) ^ m / m))
      (slope H P A n B x ^ (-q)) x := by
    intro x hx
    rw [uIcc_of_le a0.le] at hx
    have hb : 0 < B - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun x => B - x) (-1) x := (hasDerivAt_id' x).const_sub B
    have h2 := (((h1.rpow_const (p := m) (Or.inl hb.ne')).neg).div_const m).const_mul (κ ^ (-q))
    refine h2.congr_deriv ?_
    rw [slope, ← hκ, Real.mul_rpow κ0.le (by positivity), ← Real.rpow_mul hb.le,
      show -(n + 1) * -q = m - 1 by rw [hm]; ring]
    field_simp
  have cont : ContinuousOn (fun x => slope H P A n B x ^ (-q)) (uIcc 0 a) := by
    rw [uIcc_of_le a0.le]
    exact (slope_cont hB).rpow_const fun x hx => Or.inl (pos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d cont.intervalIntegrable, sub_zero]; ring

/-- **Limit of many steps.** `M` is `D S T`. If the sum of Theorem 4 with `F_c = 0` is at most `M` for
every number of equal steps up to the grown area `a < B`, then the integral over the grown area is at
most `M` too, and it is equal to the closed form on the left. -/
theorem bar_limit {q a B M : ℝ} (hq : 0 < q) (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A)
    (a0 : 0 < a) (hB : a < B)
    (sums : ∀ k : ℕ, 0 < k → ∑ i ∈ Finset.range k, a / k *
      ((barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k))) / (a / k)) ^ (-q) ≤ M) :
    (n / (n + 1) * (2 * H * A * P ^ (n + 1))) ^ (-q)
      * ((B ^ ((n + 1) * q + 1) - (B - a) ^ ((n + 1) * q + 1)) / ((n + 1) * q + 1)) ≤ M := by
  have mono : MonotoneOn (slope H P A n B) (Icc 0 a) := fun x _ y hy h =>
    slope_mono hn hP hH hA h (hy.2.trans_lt hB)
  have pos0 : 0 < slope H P A n B 0 := by
    have : 0 < B - 0 := by linarith
    unfold slope; positivity
  rw [← slope_closed hq hn hP hH hA a0 hB]
  -- the sum differs from the integral by less than any number
  set R := slope H P A n B 0 ^ (-q) - slope H P A n B a ^ (-q) with hR
  have err : ∀ k : ℕ, 0 < k → ∫ x in (0 : ℝ)..a, slope H P A n B x ^ (-q) ≤ M + a * R / k := by
    intro k hk
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    have w0 : 0 < a / k := by positivity
    have in1 : ∀ i < k, ((i + 1 : ℕ) : ℝ) * (a / k) ≤ a := fun i hi => by
      have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi
      calc _ ≤ (k : ℝ) * (a / k) := by gcongr
        _ = a := by field_simp
    have h := partition_error hq (slope_cont (H := H) (P := P) (A := A) (n := n) hB) mono k (fun i => i * (a / k))
      (fun i => (barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k))) / (a / k))
      (by simp) (fun i j h => mul_lt_mul_of_pos_right (by exact_mod_cast h) w0) (by field_simp) pos0
      (δ := a / k) (fun i _ => by push_cast; linarith) (fun i hi => by
        rw [slope_integral hn hP (by positivity) (by push_cast; nlinarith) ((in1 i hi).trans_lt hB)]
        push_cast; field_simp; ring)
    have h2 := (abs_le.1 h).1
    have e : ∑ i ∈ Finset.range k, (((i + 1 : ℕ) : ℝ) * (a / k) - i * (a / k)) *
        ((barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k))) / (a / k)) ^ (-q)
        = ∑ i ∈ Finset.range k, a / k *
        ((barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k))) / (a / k)) ^ (-q) :=
      Finset.sum_congr rfl fun i _ => by congr 1; push_cast; ring
    rw [e, ← hR] at h2
    have := sums k hk
    have e2 : a / k * R = a * R / k := by ring
    linarith
  have lim : Filter.Tendsto (fun k : ℕ => M + a * R / k) Filter.atTop (nhds (M + 0)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).const_add M
  rw [add_zero] at lim
  exact ge_of_tendsto lim (Filter.eventually_atTop.2 ⟨1, fun k hk => err k hk⟩)

/-- No number of steps gives more than the closed form. So the conditions of `bar_limit` can be met, and
the closed form is the least upper bound of the sums. -/
theorem bar_sums {q a B : ℝ} (hq : 0 < q) (hn : 0 < n) (hP : 0 < P) (hH : 0 < H) (hA : 0 < A)
    (a0 : 0 < a) (hB : a < B) (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ Finset.range k, a / k *
      ((barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k))) / (a / k)) ^ (-q)
    ≤ (n / (n + 1) * (2 * H * A * P ^ (n + 1))) ^ (-q)
      * ((B ^ ((n + 1) * q + 1) - (B - a) ^ ((n + 1) * q + 1)) / ((n + 1) * q + 1)) := by
  rw [← slope_closed hq hn hP hH hA a0 hB]
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have w0 : 0 < a / k := by positivity
  have in1 : ∀ i < k, ((i + 1 : ℕ) : ℝ) * (a / k) ≤ a := fun i hi => by
    have : ((i + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi
    calc _ ≤ (k : ℝ) * (a / k) := by gcongr
      _ = a := by field_simp
  have h := sum_le_integral hq (slope_cont (H := H) (P := P) (A := A) (n := n) hB) (fun x hx => by
      have : 0 < B - x := by linarith [hx.2]
      unfold slope; positivity) k (fun i => i * (a / k))
    (fun i => (barPower H P A n (B - (i + 1 : ℕ) * (a / k)) - barPower H P A n (B - i * (a / k))) / (a / k))
    (by simp) (fun i j h => mul_lt_mul_of_pos_right (by exact_mod_cast h) w0) (by field_simp) (fun i hi => by
      rw [slope_integral hn hP (by positivity) (by push_cast; nlinarith) ((in1 i hi).trans_lt hB)]
      push_cast; field_simp; ring)
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun i _ => by congr 1; push_cast; ring

end Slopes

/-! ## Section 3.4: early creep -/

/-- `C(t)/C*` when the creep strain is `r` times the elastic strain, at the reference stress. The
exponent `m` is `1/(1-q)` in R5, and one more than the creep exponent in other sources. -/
def tip (m r : ℝ) : ℝ := (1 + r) ^ m / ((1 + r) ^ m - 1)

/-- The time in which steady creep would give as much growth as early creep gives in the time `t`. -/
def longer (m τ t : ℝ) : ℝ := ((τ + t) ^ m - τ ^ m) ^ (1 / m)

/-- The least time with early creep, when the least time in steady creep is `s`. -/
def least (m τ s : ℝ) : ℝ := (τ ^ m + s ^ m) ^ (1 / m) - τ

section Tip
variable {m τ : ℝ} (hm : 1 < m)
include hm

theorem gap_pos {r : ℝ} (hr : 0 < r) : 0 < (1 + r) ^ m - 1 := by
  linarith [Real.one_lt_rpow (by linarith : 1 < 1 + r) (by linarith : 0 < m)]

theorem one_le_tip {r : ℝ} (hr : 0 < r) : 1 ≤ tip m r := by
  rw [tip, one_le_div (gap_pos hm hr)]; linarith

variable (hτ : 0 < τ)
include hτ

theorem late_pos {t : ℝ} (ht : 0 < t) : 0 < (τ + t) ^ m - τ ^ m := by
  linarith [Real.rpow_lt_rpow hτ.le (by linarith : τ < τ + t) (by linarith : 0 < m)]

omit hm in
theorem tip_eq {t : ℝ} (ht : 0 < t) :
    tip m (t / τ) = (τ + t) ^ m / ((τ + t) ^ m - τ ^ m) := by
  have e : 1 + t / τ = (τ + t) / τ := by field_simp
  have h := Real.rpow_pos_of_pos hτ m
  rw [tip, e, Real.div_rpow (by linarith) hτ.le, div_sub_one h.ne', div_div_div_cancel_right₀ h.ne']

theorem longer_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (longer m τ) (tip m (t / τ) ^ (1 - 1 / m)) t := by
  have h := late_pos hm hτ ht
  have hs : 0 < τ + t := by linarith
  have hm0 : m ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => (τ + t) ^ m - τ ^ m) (m * (τ + t) ^ (m - 1)) t := by
    have := (((hasDerivAt_id' t).const_add τ).rpow_const (p := m) (Or.inl hs.ne')).sub_const
      (τ ^ m)
    convert this using 1; ring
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

end Tip

theorem big (hq : 0 < q) (q1 : q < 1) : 1 < 1 / (1 - q) := by
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- Without primary creep. -/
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

/-- For small creep strain the factor exceeds every limit. For large creep strain it tends to 1. -/
theorem tip_limit {m : ℝ} (hm : 0 < m) :
    Filter.Tendsto (tip m) (nhdsWithin 0 (Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (tip m) Filter.atTop (nhds 1) := by
  have e : ∀ r : ℝ, 0 < r → 1 + ((1 + r) ^ m - 1)⁻¹ = tip m r := by
    intro r hr
    have : 0 < (1 + r) ^ m - 1 := by
      linarith [Real.one_lt_rpow (by linarith : 1 < 1 + r) hm]
    unfold tip; field_simp; ring
  constructor
  · have c : Filter.Tendsto (fun r : ℝ => (1 + r) ^ m - 1) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun r : ℝ => (1 + r) ^ m - 1) 0 :=
          ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (show (1 : ℝ) + (0 : ℝ) ≠ 0 by norm_num))).sub continuousAt_const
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
  unfold tip; rw [Real.rpow_one, add_sub_cancel_left, add_div, div_self hr.ne', add_comm]

/-- The exponent `n + 1` is allowed in Theorem 6 exactly if `q ≤ n/(n+1)`. -/
theorem covered {q n : ℝ} (hn : 0 < n) (q1 : q < 1) : 1 / (1 - q) ≤ n + 1 ↔ q ≤ n / (n + 1) := by
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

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
    rw [uIcc_of_le ht.1.le, uIcc_of_le (ht.1.le.trans ht.2)]; exact Icc_subset_Icc_right ht.2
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

/-- If the least time in steady creep is equal to the redistribution time, the share `2^(1-q) - 1`
of it is left. -/
theorem least_self {q τ : ℝ} (q1 : q < 1) (hτ : 0 < τ) :
    least (1 / (1 - q)) τ τ = (2 ^ (1 - q) - 1) * τ := by
  have h : 0 < 1 - q := by linarith
  unfold least
  rw [← two_mul, one_div_one_div, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hτ.le,
    one_div_mul_cancel h.ne', Real.rpow_one]; ring

/-- **Primary creep can cost more than one redistribution time.** One front at a constant `C*` grows by
the formula of R5 with the constant factor `h` of primary creep. The left side is the time that the same
growth takes in steady creep. It is known in closed form, and it is at least `h^q` times the time `T`. -/
theorem primary_loss {q τ h T : ℝ} (hq : 0 < q) (q1 : q < 1) (hτ : 0 < τ) (hh : 0 < h) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (h * tip (1 / (1 - q)) (h * t / τ)) ^ q
        = h ^ (q - 1) * longer (1 / (1 - q)) τ (h * T) ∧
      h ^ q * T ≤ ∫ t in (0 : ℝ)..T, (h * tip (1 / (1 - q)) (h * t / τ)) ^ q := by
  have hm := big hq q1
  have one : ∀ x : ℝ, 0 < x → 1 ≤ tip (1 / (1 - q)) x := fun x hx => one_le_tip hm hx
  have e : EqOn (fun t => (h * tip (1 / (1 - q)) (h * t / τ)) ^ q)
      (fun t => h ^ q * (fun x => tip (1 / (1 - q)) (x / τ) ^ q) (h * t)) (Ioc 0 T) := by
    intro t ht
    have : 0 < h * t / τ := by have := ht.1; positivity
    exact Real.mul_rpow hh.le (zero_le_one.trans (one _ this))
  have main : ∫ t in (0 : ℝ)..T, (h * tip (1 / (1 - q)) (h * t / τ)) ^ q
      = h ^ (q - 1) * longer (1 / (1 - q)) τ (h * T) := by
    rw [intervalIntegral.integral_of_le hT, setIntegral_congr_fun measurableSet_Ioc e,
      ← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => tip (1 / (1 - q)) (x / τ) ^ q) hh.ne', mul_zero,
      (tip_int hq q1 (mul_nonneg hh.le hT) hτ).2, smul_eq_mul, Real.rpow_sub_one hh.ne']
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
  calc h ^ q * T = h ^ (q - 1) * (h * T) := by rw [Real.rpow_sub_one hh.ne']; field_simp
    _ ≤ _ := by gcongr

/-- **Double speed of growth until the redistribution time.** `Ts` is the least time in steady creep. -/
theorem double_rate {τ T Ts : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T)
    (h : Ts ≤ ∫ t in (0 : ℝ)..T, if t ≤ τ then (2 : ℝ) else 1) :
    (2 * τ ≤ Ts → Ts - τ ≤ T) ∧ (Ts < 2 * τ → Ts / 2 ≤ T) := by
  have e : ∫ t in (0 : ℝ)..T, (if t ≤ τ then (2 : ℝ) else 1) = T + min T τ := by
    have low : ∀ b, 0 ≤ b → b ≤ τ → ∫ t in (0 : ℝ)..b, (if t ≤ τ then (2 : ℝ) else 1) = 2 * b := by
      intro b hb hbτ
      have : ∫ t in (0 : ℝ)..b, (if t ≤ τ then (2 : ℝ) else 1) = ∫ _ in (0 : ℝ)..b, (2 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hb] at ht; simp [ht.2.trans hbτ]
      rw [this]; simp; ring
    rcases le_total T τ with h1 | h1
    · rw [low T hT h1, min_eq_left h1]; ring
    · have i1 : IntervalIntegrable (fun t : ℝ => if t ≤ τ then (2 : ℝ) else 1) volume 0 τ :=
        (intervalIntegrable_const (c := (2 : ℝ))).congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [uIoc_of_le hτ.le] at ht; simp [ht.2])
      have i2 : IntervalIntegrable (fun t : ℝ => if t ≤ τ then (2 : ℝ) else 1) volume τ T :=
        (intervalIntegrable_const (c := (1 : ℝ))).congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [uIoc_of_le h1] at ht; simp [not_le.2 ht.1])
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, low τ hτ.le le_rfl, min_eq_right h1]
      have : ∫ t in τ..T, (if t ≤ τ then (2 : ℝ) else 1) = ∫ _ in τ..T, (1 : ℝ) := by
        rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1]
        exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [not_le.2 ht.1]
      rw [this]; simp; ring
  rw [e] at h
  constructor
  · intro _; linarith [min_le_right T τ]
  · intro _; linarith [min_le_left T τ]

/-- With numbers: `q = 1/2` leaves `√2 - 1` of a least time that is equal to the redistribution time. -/
example : least (1 / (1 - 1 / 2)) 3 3 = (2 ^ (1 - 1 / 2 : ℝ) - 1) * 3 :=
  least_self (by norm_num) (by norm_num)

/-! ## Section 3.5: bounds of the creep power and a test of the energy balance -/

/-- Creep power per volume as a function of the strain rate. -/
def dissipation (A n : ℝ) (e : Tensor) : ℝ :=
  n / (n + 1) * A ^ (-(1 / n)) * (√(2 / 3) * ‖e‖) ^ ((n + 1) / n)

/-- At one point, for every stress and every strain rate that keeps the volume. -/
theorem power_le {A n : ℝ} (hA : 0 < A) (hn : 0 < n) (s e : Tensor) (h : trace e = 0) :
    inner ℝ s e ≤ norton A n s + dissipation A n e := by
  set y := √(2 / 3) * ‖e‖ with hy
  have y0 : 0 ≤ y := by positivity
  have h1 : inner ℝ s e ≤ mises s * y := by
    rw [inner_dev s e h]
    have k : √(3 / 2) * √(2 / 3) = (1 : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    calc _ ≤ ‖dev s‖ * ‖e‖ := real_inner_le_norm _ _
      _ = (√(3 / 2) * √(2 / 3)) * (‖dev s‖ * ‖e‖) := by rw [k, one_mul]
      _ = _ := by rw [mises, hy]; ring
  have d0 : 0 ≤ y / A := by positivity
  have yo := mul_le_mul_of_nonneg_left
    (young_two hn (mises_nonneg s) (Real.rpow_nonneg d0 (1 / n))) hA.le
  rw [← Real.rpow_mul d0, ← Real.rpow_mul d0, one_div_mul_cancel hn.ne', Real.rpow_one,
    show 1 / n * (n + 1) = (n + 1) / n by ring, Real.div_rpow y0 hA.le] at yo
  have pa : A * (A ^ ((n + 1) / n))⁻¹ = A ^ (-(1 / n)) := by
    rw [← Real.rpow_neg hA.le]
    nth_rewrite 1 [← Real.rpow_one A]
    rw [← Real.rpow_add hA]; congr 1; field_simp; ring
  refine h1.trans ?_
  have l : A * (mises s * (y / A)) = mises s * y := by field_simp
  rw [l] at yo
  refine yo.trans (le_of_eq ?_)
  rw [norton, dissipation, ← pa, ← hy]; ring

/-- **Lower bound of the creep power.** Every motion `m` that the body can make and that keeps the
volume at every point gives a lower bound. -/
theorem velocity_bound {B : Type*} [MeasurableSpace B] {vol : Measure B} {K : Set (Motion B Tensor)}
    {A n : ℝ} (hA : 0 < A) (hn : 0 < n) {m : Motion B Tensor} (hm : m ∈ K)
    (keep : ∀ x, trace (m.rate x) = 0) (hi : Integrable (fun x => dissipation A n (m.rate x)) vol)
    (hne : (powers vol (norton A n) K).Nonempty) :
    m.load - ∫ x, dissipation A n (m.rate x) ∂vol ≤ creepPower vol (norton A n) K :=
  le_creepPower hm (fun x s => power_le hA hn s (m.rate x) (keep x)) hi hne

/-- The conditions of `velocity_bound` can be met: a body of the volume 1 with the single motion `e`. -/
example {s e : Tensor} (h : trace e = 0) :
    inner ℝ s e - ∫ _, dissipation 1 3 e ∂(Measure.dirac ()) ≤ creepPower (Measure.dirac ()) (norton 1 3)
      {(⟨fun _ => e, inner ℝ s e⟩ : Motion Unit Tensor)} :=
  velocity_bound (m := ⟨fun _ => e, inner ℝ s e⟩) one_pos (by norm_num) (mem_singleton _) (fun _ => h)
    (integrable_const (dissipation 1 3 e)) ⟨_, fun _ => s,
      by intro m hm; rw [mem_singleton_iff] at hm; subst hm; simp, integrable_const (norton 1 3 s), rfl⟩

/-- **Test of the energy balance.** `α` is the grown area, `R` the released part of the creep power and
`E` the rise that a calculation reports. The guaranteed time of Theorem 1 with `E` is at most `(R/E)^q`
times the true time `T`. If it is `r` times as long, then `R/E` is at least `r^(1/q)`. -/
theorem balance_ratio {α D S T R E q r : ℝ} (hD : 0 < D) (hS : 0 < S) (hT : 0 < T) (hR : 0 < R)
    (hE : 0 < E) (hq : 0 < q) (h : α ^ (1 + q) ≤ D * S * T * R ^ q) :
    α ^ (1 + q) / (D * S * E ^ q) ≤ T * (R / E) ^ q ∧
      (0 ≤ r → r * T ≤ α ^ (1 + q) / (D * S * E ^ q) → r ^ (1 / q) ≤ R / E) := by
  have a : α ^ (1 + q) / (D * S * E ^ q) ≤ T * (R / E) ^ q := by
    rw [Real.div_rpow hR.le hE.le, div_le_iff₀ (by positivity)]
    refine h.trans (le_of_eq ?_); field_simp
  refine ⟨a, fun r0 hr => ?_⟩
  have b : r ≤ (R / E) ^ q := by
    have := hr.trans a; rw [mul_comm] at this; exact le_of_mul_le_mul_left this hT
  have c := Real.rpow_le_rpow r0 b (by positivity : 0 ≤ 1 / q)
  rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one] at c

end CrackLifeNotes
