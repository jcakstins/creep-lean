module

public import Mathlib

/-!
# Guaranteed life of a body with cracks: supplement to Theorems 1 to 6

`drafts/crack-life-bound/CrackLife.lean` proves Theorems 1 to 6. This file proves the other mathematical
statements of the textbook on this subject: cases of equality, cases without a condition, relations between quantities,
and the exercises. The file stands alone. The definitions of a growing crack, of a body in equilibrium
and of Norton creep are repeated from `CrackLife.lean` without a change.

* One step: `core_eq_iff`, `best_p`, `least_time`, `exact_time`, `mean_le`, `one_front`,
  `least_scaling`, `two_fronts`.
* Many steps: `abel`, `falling_slopes`, `partition_error`, `sum_le_integral`.
* Creep power: `flow_tension`, `inner_flow`, `norton_tangent`, `real_least`, `two_bars`,
  `two_bars_power`, `plane_strain`, `slopes_rise`, `first_slope_example`, `slope_closed`, `bar_limit`,
  `bar_sums`.
* Early creep: `tip_limit`, `tip_one`, `covered`, `redistribution`, `least_self`, `primary_loss`,
  `double_rate`, `least_anti`, `shorter_time`, `shorter_fails`.
* Bounds of the creep power and test of the energy balance: `power_le`, `velocity_bound`, `balance_ratio`; for the program `Mesh.balances`,
  `corner_rule`, `ring_rule`, `quadratic_rates`, `best_multiple`, `best_multiple_greatest`, `Mesh.two_sides_plane`, `Mesh.two_sides_ring`, and the
  cases `square_power` and `hoop_power`.
* Exercises: `step_error` (many steps), `margin` and `flat_bar` (creep power), `early_exercise` (early creep).
-/
open MeasureTheory Set
@[expose] public noncomputable section
namespace CrackLifeNotes

/-! ## One step -/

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
theorem Example.exact_time_applied : ∫ x in (0 : ℝ)..12, (fun _ => (2 : ℝ)) x ^ (-(1 : ℝ)) = 3 * 1 * 2 :=
  exact_time (a := fun t => 6 * t) (by norm_num) continuousOn_const (fun _ _ => by norm_num) (by simp)
    (by norm_num) (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t _ => by
      have := ((hasDerivAt_id t).const_mul (6 : ℝ)).hasDerivWithinAt (s := Icc 0 2)
      refine this.congr_deriv ?_; norm_num

/-- With numbers: `C*` rises from 1 to 4 while the front sweeps the area 3, and `q = 1`. The integral of `1/C*` is `ln 4 = 1.39`.
Theorem 1, which knows only the mean value 2.5 of `C*`, gives 1.2. -/
theorem Example.one_front_applied : (3 : ℝ) ^ (1 + (1 : ℝ)) / (∫ x in (0 : ℝ)..3, (1 + x)) ^ (1 : ℝ)
      ≤ ∫ x in (0 : ℝ)..3, (1 + x) ^ (-(1 : ℝ)) ∧
    (3 : ℝ) ^ (1 + (1 : ℝ)) / (∫ x in (0 : ℝ)..3, (1 + x)) ^ (1 : ℝ) = 1.2 ∧
    ∫ x in (0 : ℝ)..3, (1 + x) ^ (-(1 : ℝ)) = Real.log 4 := by
  refine ⟨one_front (C := fun x => 1 + x) one_pos three_pos (by fun_prop) fun x hx => by linarith [hx.1], ?_, ?_⟩
  · rw [intervalIntegral.integral_add (by simp) (by simp)]
    norm_num
  · rw [intervalIntegral.integral_comp_add_left (fun x => x ^ (-(1 : ℝ))) 1]
    simp_rw [Real.rpow_neg_one]
    rw [integral_inv_of_pos (by norm_num) (by norm_num)]; norm_num

/-- With numbers: twice the front length halves the least time. -/
theorem Example.least_scaling_applied : (4 : ℝ) ^ (1 + (1 : ℝ)) / (1 * (2 * 1) * 1 ^ (1 : ℝ)) = 2⁻¹ * (4 ^ (1 + (1 : ℝ)) / (1 * 1 * 1 ^ (1 : ℝ))) :=
  (least_scaling (q := 1) (α := 4) (E := 1) (D := 1) (S := 1) (r := 2) (by norm_num) one_pos).2

/-! ## Many steps -/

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
theorem Example.uneven_applied : (1 : ℝ) < ((1 + 2 * (1 / 4)) ^ (-(1 : ℝ)) + (1 - 2 * (1 / 4)) ^ (-(1 : ℝ))) / 2 :=
  uneven one_pos (by norm_num) (by norm_num)

/-! ## Creep power -/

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
theorem Example.norton_applied {s : Tensor} :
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

/-! ### Two bars as a body -/

theorem mises_tension {s : ℝ} (hs : 0 ≤ s) : mises (tension s) = s := by
  have h : ‖dev (tension s)‖ = √(2 / 3 * s ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, dev, tension, trace]; ring
  rw [mises, h, ← Real.sqrt_mul (by norm_num), show 3 / 2 * (2 / 3 * s ^ 2) = s ^ 2 by ring,
    Real.sqrt_sq hs]

theorem inner_tension (s : ℝ) (e : Tensor) : inner ℝ (tension s) e = s * e (2, 2) := by
  simp [PiLp.inner_apply, tension]; ring

/-- The volume of two bars of the length `L` with the sections `F₁` and `F₂`. -/
def bars (L F₁ F₂ : ℝ) : Measure (Fin 2) :=
  ENNReal.ofReal (L * F₁) • Measure.dirac 0 + ENNReal.ofReal (L * F₂) • Measure.dirac 1

/-- Motions of the two bars: the ends part at the rate `δ`. If bar 2 is cut, it may stretch at any rate. -/
def joint (L P : ℝ) (cut : Prop) : Set (Motion (Fin 2) Tensor) :=
  {m | ∃ δ, m.load = P * δ ∧ m.rate 0 (2, 2) = δ / L ∧ (cut ∨ m.rate 1 (2, 2) = δ / L)}

/-- Uniaxial stresses, if bar 1 carries the share `b` of the load. -/
def barStress (P F₁ F₂ b : ℝ) (i : Fin 2) : Tensor := tension (if i = 0 then b * P / F₁ else (1 - b) * P / F₂)

theorem integral_bars {L F₁ F₂ : ℝ} (hL : 0 < L) (h1 : 0 < F₁) (h2 : 0 < F₂) (f : Fin 2 → ℝ) :
    Integrable f (bars L F₁ F₂) ∧ ∫ i, f i ∂bars L F₁ F₂ = L * F₁ * f 0 + L * F₂ * f 1 := by
  have i : ∀ (c : ℝ) (k : Fin 2), Integrable f (ENNReal.ofReal c • Measure.dirac k) := fun c k =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(i _ _).add_measure (i _ _), ?_⟩
  rw [bars, integral_add_measure (i _ _) (i _ _), integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    smul_eq_mul]

/-- **Creep power of two bars.** Every share `b` of the load is in equilibrium if the ends move together,
and only `b = 1` if bar 2 is cut. The creep power is that of the intact pair under equal stresses times
the function of `two_bars`. -/
theorem two_bars_power {A n L P F₁ F₂ b : ℝ} (hn : 0 < n) (hL : 0 < L) (hP : 0 < P) (h1 : 0 < F₁)
    (h2 : 0 < F₂) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    Balances (bars L F₁ F₂) (joint L P False) (barStress P F₁ F₂ b) ∧
      (Balances (bars L F₁ F₂) (joint L P True) (barStress P F₁ F₂ b) ↔ b = 1) ∧
      ∫ i, norton A n (barStress P F₁ F₂ b i) ∂bars L F₁ F₂
        = L * (F₁ + F₂) * norton A n (tension (P / (F₁ + F₂)))
          * (F₁ / (F₁ + F₂) * (b / (F₁ / (F₁ + F₂))) ^ (n + 1)
            + (1 - F₁ / (F₁ + F₂)) * ((1 - b) / (1 - F₁ / (F₁ + F₂))) ^ (n + 1)) := by
  have F0 : 0 < F₁ + F₂ := by positivity
  have work : ∀ m : Motion (Fin 2) Tensor, ∫ i, inner ℝ (barStress P F₁ F₂ b i) (m.rate i) ∂bars L F₁ F₂
      = L * P * (b * m.rate 0 (2, 2) + (1 - b) * m.rate 1 (2, 2)) := fun m => by
    rw [(integral_bars hL h1 h2 _).2]
    simp only [barStress, inner_tension, ite_eq_left, one_ne_zero, ite_false]
    field_simp
  refine ⟨?_, ⟨fun h => ?_, ?_⟩, ?_⟩
  · rintro m ⟨δ, hl, e0, e1⟩
    refine ⟨(integral_bars hL h1 h2 _).1, ?_⟩
    rw [work, hl, e0, e1.resolve_left id]; field_simp; ring
  · have := (h ⟨fun i => if i = 0 then 0 else tension 1, 0⟩ ⟨0, by simp, by simp, Or.inl trivial⟩).2
    rw [work] at this
    have e : L * P * (1 - b) = 0 := by simpa [tension] using this
    have : 1 - b = 0 := by
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h (by positivity)
      · exact h
    linarith
  · rintro rfl m ⟨δ, hl, e0, -⟩
    refine ⟨(integral_bars hL h1 h2 _).1, ?_⟩
    rw [work, hl, e0]; field_simp; ring
  · have f2 : 1 - F₁ / (F₁ + F₂) = F₂ / (F₁ + F₂) := by field_simp; ring
    have s0 : 0 ≤ P / (F₁ + F₂) := by positivity
    have p1 : b * P / F₁ = P / (F₁ + F₂) * (b / (F₁ / (F₁ + F₂))) := by field_simp
    have p2 : (1 - b) * P / F₂ = P / (F₁ + F₂) * ((1 - b) / (F₂ / (F₁ + F₂))) := by field_simp
    have q1 : 0 ≤ b / (F₁ / (F₁ + F₂)) := by positivity
    have q2 : 0 ≤ (1 - b) / (F₂ / (F₁ + F₂)) := div_nonneg (by linarith) (by positivity)
    rw [(integral_bars hL h1 h2 _).2, f2]
    simp only [barStress, norton, ite_eq_left, one_ne_zero, ite_false]
    rw [p1, p2, mises_tension (mul_nonneg s0 q1), mises_tension (mul_nonneg s0 q2), mises_tension s0,
      Real.mul_rpow s0 q1, Real.mul_rpow s0 q2]
    have g1 : F₁ = (F₁ + F₂) * (F₁ / (F₁ + F₂)) := by field_simp
    have g2 : F₂ = (F₁ + F₂) * (F₂ / (F₁ + F₂)) := by field_simp
    generalize (b / (F₁ / (F₁ + F₂))) ^ (n + 1) = X
    generalize ((1 - b) / (F₂ / (F₁ + F₂))) ^ (n + 1) = Y
    generalize (P / (F₁ + F₂)) ^ (n + 1) = Z
    field_simp

/-- With numbers: two equal bars under the load 2, of which bar 1 carries three quarters. -/
theorem Example.norton_applied_2 : ∫ i, norton 1 1 (barStress 2 1 1 (3 / 4) i) ∂bars 1 1 1 = 5 / 4 := by
  rw [(two_bars_power (A := 1) (n := 1) one_pos one_pos two_pos one_pos one_pos (by norm_num) (by norm_num)).2.2,
    norton, mises_tension (by norm_num)]
  norm_num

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
    fin_cases a <;> fin_cases b <;> simp [dev, walled, squeeze, trace] <;> grind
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

/-- A bar of the section 1 and the length 1 under the load 1, with `A = 1` and `n = 3`. Its walls prevent all strain along the
second axis, and it can only stretch uniformly. The creep power is 9/64. This is 9/16 of the value 1/4 for free contraction. -/
theorem Example.plane_strain_applied :
    creepPower (bar (volume.restrict (Ioc (0 : ℝ) 1)) (1 / 2)) (norton 1 3)
      {m | ∃ e : ℝ, m = ⟨fun _ => squeeze e, 1 * (2 * (1 / 2) * e)⟩} = 9 / 64 := by
  have F1 : (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 := by simp [Measure.real]
  refine (plane_strain _ (1 / 2) 1 one_pos three_pos (by norm_num) one_pos (by rw [F1]; exact one_pos) ?_ ?_).trans ?_
  · rintro m ⟨e, rfl⟩
    refine ⟨⟨fun x => e * x.2, 2 * (1 / 2) * e, rfl, integrable_const _, fun y _ => ⟨by ring, fun z _ => ?_, ?_⟩⟩,
      fun x => by simp [squeeze]⟩
    · simpa [squeeze] using ((hasDerivAt_id z).const_mul e).hasDerivWithinAt
    · exact intervalIntegrable_const
  · exact fun e => ⟨e, rfl⟩
  · rw [F1, barPower, show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, div_pow,
      show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_three]
    norm_num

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

/-! ### Exercises with numbers -/

/-- A root between two numbers, from whole powers. -/
theorem root_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (a b : ℕ) (hb : b ≠ 0) (h : x ^ a ≤ r ^ b) :
    x ^ ((a : ℝ) / b) ≤ r := by
  have hb' : (0 : ℝ) < b := by positivity
  have := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1 / (b : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hr,
    mul_one_div_cancel hb'.ne', Real.rpow_one, mul_one_div] at this

theorem le_root {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (a b : ℕ) (hb : b ≠ 0) (h : r ^ b ≤ x ^ a) :
    r ≤ x ^ ((a : ℝ) / b) := by
  have hb' : (0 : ℝ) < b := by positivity
  have := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1 / (b : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hr,
    mul_one_div_cancel hb'.ne', Real.rpow_one, mul_one_div] at this

/-- **Exercise on many steps.** `C` rises from `c` to `10 c`, and the growth `A` is divided into `k` equal
steps. With `q = 0.85` the sum is below the time by at most `0.86 T₀ / k`, where `T₀ = A / (D S c^q)`. -/
theorem step_error {A D S c : ℝ} {C : ℝ → ℝ} (hA : 0 < A) (hD : 0 < D) (hS : 0 < S) (hc : 0 < c)
    (hC : ContinuousOn C (Icc 0 A)) (mono : MonotoneOn C (Icc 0 A)) (c0 : C 0 = c) (c1 : C A = 10 * c) (k : ℕ)
    (hk : 0 < k) (p : ℕ → ℝ)
    (mean : ∀ i < k, p i * (A / k) = ∫ x in i * (A / k)..(i + 1 : ℕ) * (A / k), C x) :
    (∫ x in (0 : ℝ)..A, C x ^ (-(0.85 : ℝ))) / (D * S)
        - (∑ i ∈ Finset.range k, A / k * p i ^ (-(0.85 : ℝ))) / (D * S)
      ≤ 0.86 * (A / (D * S * c ^ (0.85 : ℝ))) / k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have w : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) * (A / k) - i * (A / k) = A / k := fun i => by push_cast; ring
  have h := partition_error (q := 0.85) (δ := A / k) (by norm_num) hC mono k (fun i => i * (A / k)) p (by simp)
    (fun i j h => mul_lt_mul_of_pos_right (by exact_mod_cast h) (by positivity)) (by field_simp) (by rw [c0]; exact hc)
    (fun i _ => (w i).le) fun i hi => by rw [w]; exact mean i hi
  simp only [w] at h
  have n : (0.14 : ℝ) ≤ 10 ^ (-(0.85 : ℝ)) := by
    have := root_le (x := 10) (r := 50 / 7) (by norm_num) (by norm_num) 17 20 (by norm_num) (by norm_num)
    rw [Real.rpow_neg (by norm_num), show (0.14 : ℝ) = (50 / 7 : ℝ)⁻¹ by norm_num]
    refine inv_anti₀ (by positivity) (le_trans (le_of_eq ?_) this)
    norm_num
  have e : C 0 ^ (-(0.85 : ℝ)) - C A ^ (-(0.85 : ℝ)) = (1 - 10 ^ (-(0.85 : ℝ))) * (c ^ (0.85 : ℝ))⁻¹ := by
    rw [c0, c1, Real.mul_rpow (by norm_num) hc.le, ← Real.rpow_neg hc.le]; ring
  rw [e] at h
  have g := (abs_le.1 h).1
  have cq : 0 < c ^ (0.85 : ℝ) := by positivity
  rw [← sub_div, div_le_iff₀ (by positivity)]
  calc _ ≤ A / k * ((1 - 10 ^ (-(0.85 : ℝ))) * (c ^ (0.85 : ℝ))⁻¹) := by linarith
    _ ≤ A / k * (0.86 * (c ^ (0.85 : ℝ))⁻¹) := by gcongr; linarith
    _ = _ := by field_simp

/-- With numbers: `C` rises from 1 to 10 along a straight line, one step. -/
theorem Example.step_error_applied : (∫ x in (0 : ℝ)..1, (1 + 9 * x) ^ (-(0.85 : ℝ))) / (1 * 1)
      - (∑ i ∈ Finset.range 1, 1 / ((1 : ℕ) : ℝ) * (fun _ => 11 / 2 : ℕ → ℝ) i ^ (-(0.85 : ℝ))) / (1 * 1)
    ≤ 0.86 * (1 / (1 * 1 * 1 ^ (0.85 : ℝ))) / ((1 : ℕ) : ℝ) :=
  step_error (C := fun x => 1 + 9 * x) one_pos one_pos one_pos one_pos (by fun_prop)
    (fun a _ b _ h => by change 1 + 9 * a ≤ 1 + 9 * b; linarith) (by norm_num) (by norm_num) 1 one_pos _ (by
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, integral_id]
      simp; norm_num)

/-- A lower bound of `p^(-0.85)`. -/
theorem slope_root {p u s : ℝ} (hp : 0 < p) (hu : p ≤ u) (hs : 0 < s) (h : s ^ 20 * u ^ 17 ≤ 1) :
    s ≤ p ^ (-(0.85 : ℝ)) := by
  have a := root_le (x := p) (r := s⁻¹) hp.le (by positivity) 17 20 (by norm_num) (by
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 17) (by positivity)).trans h)
  rw [Real.rpow_neg hp.le]
  refine (le_inv_comm₀ hs (by positivity)).2 (le_trans (le_of_eq ?_) a)
  norm_num

/-- **A factor `r` on the constant `A`** of the creep law is a factor on the bounds of the creep power and
so on all slopes, and a factor `r^(-q)` on the guaranteed time. -/
theorem margin {r q P H A n c : ℝ} (hr : 0 < r) (k : ℕ) (δ p : ℕ → ℝ) (hp : ∀ i < k, 0 ≤ p i) :
    barPower H P (r * A) n c = r * barPower H P A n c ∧
      ∑ i ∈ Finset.range k, δ i * (r * p i) ^ (-q) = r ^ (-q) * ∑ i ∈ Finset.range k, δ i * p i ^ (-q) := by
  refine ⟨by unfold barPower; ring, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Real.mul_rpow hr.le (hp i (Finset.mem_range.1 hi))]; ring

/-- With numbers: twice the constant `A` and `q = 0.85` make the time shorter by a factor of at least 1.8. -/
theorem Example.le_root_applied : (1.8 : ℝ) ≤ 2 ^ (0.85 : ℝ) := by
  have h := le_root (x := 2) (r := 1.8) (by norm_num) (by norm_num) 17 20 (by norm_num) (by norm_num)
  refine h.trans (le_of_eq ?_); norm_num

/-- **Exercise on the bar with cracks** in N, mm and hours: the sum of Theorem 4 for the two steps, divided by
`D S` with `S = 80`, is at least 612 000 hours. -/
theorem flat_bar :
    let U := barPower 80 360000 (6.391 / 10 ^ 31) 10.18
    612000 ≤ 1 / (0.3252 * 80) * (400 * ((U 3200 - U 4000) / 400) ^ (-(0.85 : ℝ))
      + 400 * ((U 2800 - U 3200) / 400) ^ (-(0.85 : ℝ))) := by
  intro U
  have split : ∀ x : ℝ, 0 < x → x ^ (10.18 : ℝ) = x ^ 10 * x ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; norm_num
  have v : ∀ a : ℝ, 0 < a → U a = 640000 * (6.391 / 10 ^ 31) * 90 / 11.18 * (90 : ℝ) ^ (10.18 : ℝ) * (4000 / a) ^ (10.18 : ℝ) := by
    intro a ha
    have e : (360000 : ℝ) / a = 90 * (4000 / a) := by field_simp; norm_num
    simp only [U, barPower]
    rw [e, show (10.18 : ℝ) + 1 = 1 + 10.18 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      Real.mul_rpow (by norm_num) (by positivity)]
    field_simp; norm_num
  have a1 := root_le (x := 90) (r := 2.247831) (by norm_num) (by norm_num) 9 50 (by norm_num) (by norm_num)
  have a0 : (0 : ℝ) < 90 ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) := by positivity
  have b1 := root_le (x := 5 / 4) (r := 1.0409834) (by norm_num) (by norm_num) 9 50 (by norm_num) (by norm_num)
  have b0 := le_root (x := 5 / 4) (r := 1.0409833) (by norm_num) (by norm_num) 9 50 (by norm_num) (by norm_num)
  have c1 := root_le (x := 10 / 7) (r := 1.0663073) (by norm_num) (by norm_num) 9 50 (by norm_num) (by norm_num)
  have c0 := le_root (x := 10 / 7) (r := 1.0663072) (by norm_num) (by norm_num) 9 50 (by norm_num) (by norm_num)
  have u1 := v 3200 (by norm_num)
  have u0 := v 4000 (by norm_num)
  have u2 := v 2800 (by norm_num)
  rw [show (4000 : ℝ) / 3200 = 5 / 4 by norm_num, split 90 (by norm_num), split (5 / 4) (by norm_num)] at u1
  rw [show (4000 : ℝ) / 4000 = 1 by norm_num, split 90 (by norm_num), Real.one_rpow, mul_one] at u0
  rw [show (4000 : ℝ) / 2800 = 10 / 7 by norm_num, split 90 (by norm_num), split (10 / 7) (by norm_num)] at u2
  set X := (90 : ℝ) ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ))
  set Y := (5 / 4 : ℝ) ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ))
  set Z := (10 / 7 : ℝ) ^ (((9 : ℕ) : ℝ) / ((50 : ℕ) : ℝ))
  have y : 0 < (5 / 4 : ℝ) ^ 10 * Y - 1 := by nlinarith
  have z : 0 < (10 / 7 : ℝ) ^ 10 * Z - (5 / 4) ^ 10 * Y := by nlinarith
  have e1 : (U 3200 - U 4000) / 400 = 640000 * (6.391 / 10 ^ 31) * 90 / 11.18 * 90 ^ 10 / 400 * (X * ((5 / 4 : ℝ) ^ 10 * Y - 1)) := by
    rw [u1, u0]; ring
  have e2 : (U 2800 - U 3200) / 400 = 640000 * (6.391 / 10 ^ 31) * 90 / 11.18 * 90 ^ 10 / 400
      * (X * ((10 / 7 : ℝ) ^ 10 * Z - (5 / 4) ^ 10 * Y)) := by
    rw [u2, u1]; ring
  have p0 := slope_root (p := (U 3200 - U 4000) / 400) (u := 5.609751 / 10 ^ 6) (s := 29066.84) (by rw [e1]; positivity) (by
    have : X * ((5 / 4 : ℝ) ^ 10 * Y - 1) ≤ 2.247831 * ((5 / 4 : ℝ) ^ 10 * 1.0409834 - 1) := by
      refine mul_le_mul a1 (by linarith) y.le (by norm_num)
    rw [e1]
    refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have p1 := slope_root (p := (U 2800 - U 3200) / 400) (u := 18.09965 / 10 ^ 6) (s := 10739.4) (by rw [e2]; positivity) (by
    have : X * ((10 / 7 : ℝ) ^ 10 * Z - (5 / 4) ^ 10 * Y) ≤ 2.247831 * ((10 / 7 : ℝ) ^ 10 * 1.0663073 - (5 / 4 : ℝ) ^ 10 * 1.0409833) := by
      refine mul_le_mul a1 (by linarith) z.le (by norm_num)
    rw [e2]
    refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)
  have := add_le_add (mul_le_mul_of_nonneg_left p0 (by norm_num : (0 : ℝ) ≤ 400))
    (mul_le_mul_of_nonneg_left p1 (by norm_num : (0 : ℝ) ≤ 400))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by norm_num))
  norm_num

/-! ## Early creep -/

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
theorem tip_int {τ : ℝ} (hq : 0 < q) (q1 : q < 1) (hT : 0 ≤ T) (hτ : 0 < τ) :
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

/-- A front whose reference stress rises from 100 to 120 MPa within 1000 h, with `E = 150,000` MPa, the creep rate `1e-14 σ⁵` per
hour and a creep rate at the start that is twice the rate of secondary creep. The redistribution time of the rule is 8 h. -/
theorem Example.redistribution_applied : ∀ t ∈ Ioc (0 : ℝ) 1000, (∫ s in (0 : ℝ)..t, (1 + Real.exp (-s))) / 8
    ≤ (∫ s in (0 : ℝ)..t, (1 + Real.exp (-s)) * (1e-14 * (100 + s / 50) ^ (5 : ℝ))) / ((100 + t / 50) / 150000) := by
  have h := redistribution (A := 1e-14) (E := 150000) (n := 5) (σ₀ := 100) (σm := 120) (T := 1000) (σ := fun t => 100 + t / 50)
    (h := fun s => 1 + Real.exp (-s)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => by linarith [ht.1]) (fun t ht => by linarith [ht.2]) (fun t _ => by positivity)
    ((by fun_prop : Continuous fun s : ℝ => 1 + Real.exp (-s)).intervalIntegrable _ _)
    ((((by fun_prop : Continuous fun s : ℝ => 1 + Real.exp (-s)).mul (continuous_const.mul
      ((by fun_prop : Continuous fun s : ℝ => 100 + s / 50).rpow_const fun _ => Or.inr (by norm_num))))).intervalIntegrable _ _)
  rwa [show (120 : ℝ) / 150000 / (1e-14 * 100 ^ (5 : ℝ)) = 8 by
    rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; norm_num] at h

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

/-- **A shorter redistribution time gives a longer bound.** -/
theorem least_anti {m τ τ' s : ℝ} (hm : 1 ≤ m) (hτ : 0 ≤ τ) (h : τ ≤ τ') (hs : 0 ≤ s) :
    least m τ' s ≤ least m τ s := by
  have m0 : m ≠ 0 := by linarith
  have k := Real.Lp_add_le_of_nonneg (f := ![τ, s]) (g := ![τ' - τ, 0]) Finset.univ hm
    (by intro i _; fin_cases i <;> simp <;> linarith) (by intro i _; fin_cases i <;> simp [h])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, Real.zero_rpow m0,
    add_sub_cancel] at k
  rw [← Real.rpow_mul (by linarith : 0 ≤ τ' - τ), mul_one_div_cancel m0, Real.rpow_one] at k
  unfold least; linarith

/-- **Primary creep makes the redistribution time shorter.** The reference stress is constant, and
the factor `h ≥ 1` of primary creep can be integrated. The accumulated creep strain reaches the elastic
strain at a time `t`, at which the integral of `h` is `τ`. This is not later than `τ`, the time without
primary creep. With `t` in place of `τ` the bound of Theorem 6 is at least as long. -/
theorem shorter_time {m τ s : ℝ} {h : ℝ → ℝ} (hm : 1 ≤ m) (hτ : 0 < τ) (hs : 0 ≤ s)
    (h1 : ∀ t ∈ Icc 0 τ, 1 ≤ h t) (hi : IntervalIntegrable h volume 0 τ) :
    ∃ t ∈ Ioc 0 τ, ∫ x in (0 : ℝ)..t, h x = τ ∧ least m τ s ≤ least m t s := by
  have c : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, h x) (Icc 0 τ) := by
    have := intervalIntegral.continuousOn_primitive_interval (f := h) (μ := volume) (a := 0) (b := τ)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).1 hi |>.mono_set (by rw [uIcc_of_le hτ.le]))
    rwa [uIcc_of_le hτ.le] at this
  have e : τ ≤ ∫ x in (0 : ℝ)..τ, h x := by
    have := intervalIntegral.integral_mono_on hτ.le (intervalIntegrable_const (c := (1 : ℝ))) hi h1
    simpa using this
  obtain ⟨t, ht, k⟩ := intermediate_value_Icc hτ.le c ⟨by simpa using hτ.le, e⟩
  have t0 : t ≠ 0 := by rintro rfl; simp [hτ.ne] at k
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm t0), ht.2⟩, k, least_anti hm ht.1 ht.2 hs⟩

/-- With numbers: `h = 2` and `τ = 1`. The time is then 1/2. -/
theorem Example.shorter_time_applied : ∃ t ∈ Ioc (0 : ℝ) 1, t = 1 / 2 ∧ least 2 1 3 ≤ least 2 t 3 := by
  obtain ⟨t, ht, h1, h2⟩ := shorter_time (m := 2) (τ := 1) (s := 3) (h := fun _ => 2) one_le_two one_pos (by norm_num)
    (fun _ _ => one_le_two) intervalIntegrable_const
  refine ⟨t, ht, ?_, h2⟩
  simp at h1; linarith

/-- **The shorter time must not be used in Theorem 6.** One front at a constant `C*` grows by the formula
of R5 with `q = 3/4` and the constant factor `h = 2` of primary creep. The redistribution time `τ` of
secondary creep and the time of the same growth in steady creep are 1. The time with primary creep is
then `1/2`. The bound of Theorem 6 with `1/2` in place of `τ` is longer than the integral of `h`, `2 T`. -/
theorem shorter_fails : ∃ T : ℝ, 0 < T ∧
    ∫ t in (0 : ℝ)..T, (2 * tip (1 / (1 - 3 / 4)) (2 * t / 1)) ^ (3 / 4 : ℝ) = 1 ∧
      2 * T < least (1 / (1 - 3 / 4)) (1 / 2) 1 := by
  have m : (1 / (1 - 3 / 4) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have i : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ) = 3 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have up := root_le (x := 3) (r := 1.32) (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
  have lo := le_root (x := 3) (r := 1.3) (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
  have b := le_root (x := 17 / 16) (r := 1.01) (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
  have e : (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = 1 / 4 := by norm_num
  rw [e] at up lo b
  refine ⟨((3 : ℝ) ^ (1 / 4 : ℝ) - 1) / 2, by linarith, ?_, ?_⟩
  · rw [(primary_loss (q := 3 / 4) (τ := 1) (h := 2) (by norm_num) (by norm_num) one_pos two_pos (by linarith)).1,
      longer, m, show (1 : ℝ) + 2 * (((3 : ℝ) ^ (1 / 4 : ℝ) - 1) / 2) = 3 ^ (1 / 4 : ℝ) by ring, i, Real.one_rpow,
      show (3 : ℝ) - 1 = 2 by norm_num, ← Real.rpow_add two_pos]
    norm_num
  · rw [least, m, Real.one_rpow, Real.rpow_natCast, show ((1 : ℝ) / 2) ^ 4 + 1 = 17 / 16 by norm_num,
      show 1 / ((4 : ℕ) : ℝ) = 1 / 4 by norm_num]
    linarith

/-- **Exercise on early creep**, in hours: `q = 0.7`, the redistribution time 20 000 and the least time
50 000 in steady creep. -/
theorem early_exercise : 30695 ≤ least (1 / (1 - 0.7)) 20000 50000 := by
  have b := le_root (x := 2 / 5) (r := 0.047155) (by norm_num) (by norm_num) 10 3 (by norm_num) (by norm_num)
  have a := le_root (x := 1.047155) (r := 1.0139) (by norm_num) (by norm_num) 3 10 (by norm_num) (by norm_num)
  have e : (1 / (1 - 0.7) : ℝ) = ((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by norm_num
  have e' : 1 / (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) := by norm_num
  have f : (20000 : ℝ) ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) + 50000 ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
      = 50000 ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) * ((2 / 5) ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) + 1) := by
    rw [show (20000 : ℝ) = 50000 * (2 / 5) by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]; ring
  have g : ((50000 : ℝ) ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) ^ (((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) = 50000 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  rw [least, e, e', f, Real.mul_rpow (by positivity) (by positivity), g]
  have := Real.rpow_le_rpow (by norm_num) (by linarith : (1.047155 : ℝ) ≤ (2 / 5) ^ (((10 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) + 1)
    (by positivity : 0 ≤ ((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))
  have := a.trans this
  linarith

/-- With numbers: `q = 1/2` leaves `√2 - 1` of a least time that is equal to the redistribution time. -/
theorem Example.least_self_applied : least (1 / (1 - 1 / 2)) 3 3 = (2 ^ (1 - 1 / 2 : ℝ) - 1) * 3 :=
  least_self (by norm_num) (by norm_num)

/-! ## Bounds of the creep power and a test of the energy balance -/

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
theorem Example.norton_applied_3 {s e : Tensor} (h : trace e = 0) :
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

/-! ### The program for the two values of the creep power

The program divides the body into triangles and computes a stress field and a velocity field. Here it is
proved that its two sums lie on the two sides of the creep power, for every mesh and for every pair of
fields that meets the conditions. Rounding and the code of the program are not part of the proof. -/


/-- The triangle with the corners `(0,0)`, `(1,0)`, `(0,1)`. Every triangle of a mesh is its image
under a linear map. -/
def simplex : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- Its inner points. -/
def inside : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1}

theorem simplex_closed : IsClosed simplex := by
  have : simplex = {x : ℝ × ℝ | 0 ≤ x.1} ∩ {x | 0 ≤ x.2} ∩ {x | x.1 + x.2 ≤ 1} := by
    ext; simp [simplex, and_assoc]
  rw [this]
  exact ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)

theorem simplex_compact : IsCompact simplex := by
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset
    simplex_closed fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := hx
  exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩

/-- Integration along the first axis. -/
theorem green_fst {f fu : ℝ × ℝ → ℝ} (cf : ContinuousOn f simplex)
    (hf : ∀ x ∈ inside, HasDerivAt (fun u => f (u, x.2)) (fu x) x.1) (hi : IntegrableOn fu simplex) :
    ∫ x in simplex, fu x = ∫ t in (0 : ℝ)..1, (f (1 - t, t) - f (0, t)) := by
  have hi' : Integrable (simplex.indicator fu) (volume.prod volume) :=
    (integrable_indicator_iff simplex_closed.measurableSet).2 hi
  rw [← integral_indicator simplex_closed.measurableSet, Measure.volume_eq_prod, integral_prod_symm _ hi',
    intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hi'.prod_left_ae, Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume (1 : ℝ)] with v iv v0 v1
  by_cases hv : v ∈ Ioc (0 : ℝ) 1
  · have v2 : v < 1 := lt_of_le_of_ne hv.2 v1
    have e : (fun u => simplex.indicator fu (u, v)) = (Icc 0 (1 - v)).indicator fun u => fu (u, v) := by
      funext u
      have : (u, v) ∈ simplex ↔ u ∈ Icc 0 (1 - v) :=
        ⟨fun h => ⟨h.1, by have := h.2.2; simp only at this; linarith⟩,
          fun h => ⟨h.1, hv.1.le, by have := h.2; simp only; linarith⟩⟩
      by_cases h : (u, v) ∈ simplex
      · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt this.2 h)]
    rw [e] at iv
    rw [e, integral_indicator measurableSet_Icc, indicator_of_mem hv, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) (f := fun u => f (u, v)) ?_ ?_ ?_
    · exact cf.comp (by fun_prop) fun u hu => ⟨hu.1, hv.1.le, by have := hu.2; simp only; linarith⟩
    · exact fun u hu => hf (u, v) ⟨hu.1, hv.1, by have := hu.2; simp only; linarith⟩
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
      exact (integrable_indicator_iff measurableSet_Icc).1 iv
  · rw [indicator_of_notMem hv]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u => indicator_of_notMem (fun h => hv ?_) _)
    have h1 := h.2.1; have h2 := h.2.2; have h3 := h.1
    simp only at h1 h2 h3
    exact ⟨lt_of_le_of_ne h1 (Ne.symm v0), by linarith⟩

theorem swap_simplex : Prod.swap ⁻¹' simplex = simplex := by
  ext x; simp only [mem_preimage, simplex, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨b, a, by linarith⟩

theorem swap_measure : MeasurePreserving Prod.swap (volume.restrict simplex) (volume.restrict simplex) := by
  have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).restrict_preimage
    simplex_closed.measurableSet
  rwa [swap_simplex] at this

/-- Integration along the second axis. -/
theorem green_snd {f fv : ℝ × ℝ → ℝ} (cf : ContinuousOn f simplex)
    (hf : ∀ x ∈ inside, HasDerivAt (fun v => f (x.1, v)) (fv x) x.2) (hi : IntegrableOn fv simplex) :
    ∫ x in simplex, fv x = ∫ t in (0 : ℝ)..1, (f (1 - t, t) - f (t, 0)) := by
  have h := green_fst (f := f ∘ Prod.swap) (fu := fv ∘ Prod.swap)
    (cf.comp continuous_swap.continuousOn fun x hx => by
      have : x ∈ Prod.swap ⁻¹' simplex := by rwa [swap_simplex]
      exact this)
    (fun x hx => hf x.swap ⟨hx.2.1, hx.1, by have := hx.2.2; simp only [Prod.fst_swap, Prod.snd_swap]; linarith⟩)
    (swap_measure.integrable_comp_of_integrable hi)
  have e : ∫ x in simplex, (fv ∘ Prod.swap) x = ∫ x in simplex, fv x :=
    swap_measure.integral_comp' (f := MeasurableEquiv.prodComm) fv
  rw [← e, h]
  have c1 : ContinuousOn (fun t : ℝ => f (1 - t, t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact cf.comp (by fun_prop) fun t ht => ⟨by have := ht.2; simp only; linarith, ht.1, by simp⟩
  have c2 : ContinuousOn (fun t : ℝ => f (t, 0)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact cf.comp (by fun_prop) fun t ht => ⟨ht.1, le_rfl, by have := ht.2; simp only; linarith⟩
  have c3 : ContinuousOn (fun t : ℝ => f (t, 1 - t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact cf.comp (by fun_prop) fun t ht => ⟨ht.1, by have := ht.2; simp only; linarith, by simp⟩
  simp only [Function.comp, Prod.swap_prod_mk]
  rw [intervalIntegral.integral_sub c3.intervalIntegrable c2.intervalIntegrable,
    intervalIntegral.integral_sub c1.intervalIntegrable c2.intervalIntegrable]
  congr 1
  have := intervalIntegral.integral_comp_sub_left (fun t : ℝ => f (t, 1 - t)) (a := 0) (b := 1) 1
  simp only [sub_sub_cancel, sub_self, sub_zero] at this
  exact this.symm

/-- The linear function with the values `c` at the three corners. -/
def aff (c : Fin 3 → ℝ) (x : ℝ × ℝ) : ℝ := (1 - x.1 - x.2) * c 0 + x.1 * c 1 + x.2 * c 2

theorem aff_cont (c : Fin 3 → ℝ) : Continuous (aff c) := by unfold aff; fun_prop

/-- **Work in one triangle.** `W` is a velocity, `Wu` and `Wv` its derivatives, which may be unbounded
at a corner. `aff q` and `aff r` are a linear field. The integral over the triangle is the sum of the
integrals over its three sides. -/
theorem triangle_work {W Wu Wv : ℝ × ℝ → ℝ} (cW : ContinuousOn W simplex)
    (hu : ∀ x ∈ inside, HasDerivAt (fun u => W (u, x.2)) (Wu x) x.1)
    (hv : ∀ x ∈ inside, HasDerivAt (fun v => W (x.1, v)) (Wv x) x.2)
    (iu : IntegrableOn Wu simplex) (iv : IntegrableOn Wv simplex) (q r : Fin 3 → ℝ) :
    IntegrableOn (fun x => aff q x * Wu x + aff r x * Wv x + ((q 1 - q 0) + (r 2 - r 0)) * W x) simplex ∧
    ∫ x in simplex, (aff q x * Wu x + aff r x * Wv x + ((q 1 - q 0) + (r 2 - r 0)) * W x)
      = (∫ t in (0 : ℝ)..1, (aff q (1 - t, t) + aff r (1 - t, t)) * W (1 - t, t))
        + (∫ t in (0 : ℝ)..1, -aff q (0, 1 - t) * W (0, 1 - t)) + ∫ t in (0 : ℝ)..1, -aff r (t, 0) * W (t, 0) := by
  have mul : ∀ (c : Fin 3 → ℝ) (g : ℝ × ℝ → ℝ), IntegrableOn g simplex →
      IntegrableOn (fun x => aff c x * g x) simplex := fun c g hg =>
    hg.continuousOn_mul (aff_cont c).continuousOn simplex_compact
  have iW : IntegrableOn W simplex := cW.integrableOn_compact simplex_compact
  have i1 : IntegrableOn (fun x => (q 1 - q 0) * W x + aff q x * Wu x) simplex := (iW.const_mul _).add (mul q _ iu)
  have i2 : IntegrableOn (fun x => (r 2 - r 0) * W x + aff r x * Wv x) simplex := (iW.const_mul _).add (mul r _ iv)
  have h1 := green_fst (f := fun x => aff q x * W x) ((aff_cont q).continuousOn.mul cW) (fun x hx => by
    have a : HasDerivAt (fun u => aff q (u, x.2)) (q 1 - q 0) x.1 := by
      have := ((((hasDerivAt_id' x.1).const_sub 1).sub_const x.2).mul_const (q 0)).add
        ((hasDerivAt_id' x.1).mul_const (q 1)) |>.add_const (x.2 * q 2)
      exact this.congr_deriv (by ring)
    exact a.mul (hu x hx)) i1
  have h2 := green_snd (f := fun x => aff r x * W x) ((aff_cont r).continuousOn.mul cW) (fun x hx => by
    have a : HasDerivAt (fun v => aff r (x.1, v)) (r 2 - r 0) x.2 := by
      have := (((hasDerivAt_id' x.2).const_sub (1 - x.1)).mul_const (r 0)).add_const (x.1 * r 1) |>.add
        ((hasDerivAt_id' x.2).mul_const (r 2))
      exact this.congr_deriv (by ring)
    exact a.mul (hv x hx)) i2
  have e : (fun x => aff q x * Wu x + aff r x * Wv x + ((q 1 - q 0) + (r 2 - r 0)) * W x)
      = fun x => ((q 1 - q 0) * W x + aff q x * Wu x) + ((r 2 - r 0) * W x + aff r x * Wv x) := by
    funext x; ring
  rw [e]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, h1, h2]
  have cont : ∀ (c : Fin 3 → ℝ) (s : ℝ → ℝ × ℝ), Continuous s → (∀ t ∈ Icc (0 : ℝ) 1, s t ∈ simplex) →
      IntervalIntegrable (fun t => aff c (s t) * W (s t)) volume 0 1 := fun c s hs h => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact ((aff_cont c).comp hs).continuousOn.mul (cW.comp hs.continuousOn h)
  have s0 : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t, t) : ℝ × ℝ) ∈ simplex := fun t ht =>
    ⟨by have := ht.2; simp only; linarith, ht.1, by simp⟩
  have s1 : ∀ t ∈ Icc (0 : ℝ) 1, ((0, t) : ℝ × ℝ) ∈ simplex := fun t ht =>
    ⟨le_rfl, ht.1, by have := ht.2; simp only; linarith⟩
  have s2 : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ simplex := fun t ht =>
    ⟨ht.1, le_rfl, by have := ht.2; simp only; linarith⟩
  have q0 := cont q (fun t => (1 - t, t)) (by fun_prop) s0
  have r0 := cont r (fun t => (1 - t, t)) (by fun_prop) s0
  have q1 := cont q (fun t => (0, t)) (by fun_prop) s1
  have r2 := cont r (fun t => (t, 0)) (by fun_prop) s2
  rw [intervalIntegral.integral_sub q0 q1, intervalIntegral.integral_sub r0 r2]
  have f := intervalIntegral.integral_comp_sub_left (fun t : ℝ => -aff q (0, t) * W (0, t)) (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at f
  rw [f]
  simp only [neg_mul, intervalIntegral.integral_neg, add_mul]
  rw [intervalIntegral.integral_add q0 r0]
  ring


/-! ### A mesh of triangles -/

/-- The points on the three sides of a triangle, counterclockwise. Side `k` is opposite to corner `k`. -/
def pt : Fin 3 → ℝ → ℝ × ℝ
  | 0, t => (1 - t, t)
  | 1, t => (0, 1 - t)
  | 2, t => (t, 0)

theorem pt_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : pt k t ∈ simplex := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases k <;> refine ⟨?_, ?_, ?_⟩ <;> simp [pt] <;> linarith

theorem pt_cont (k : Fin 3) : Continuous (pt k) := by
  fin_cases k
  · exact (continuous_const.sub continuous_id).prodMk continuous_id
  · exact continuous_const.prodMk (continuous_const.sub continuous_id)
  · exact continuous_id.prodMk continuous_const

/-- What acts on a side of the outer boundary in one of the two directions: a given traction, a support,
or a grip that moves as one. -/
inductive Side (G : Type*)
  | free
  | held
  | tied (g : G)
deriving DecidableEq

/-- Plane strain, plane stress, or a body of revolution, whose first coordinate is the radius. -/
inductive Kind
  | strain
  | stress
  | round

/-- A mesh: triangles `i`, and how their sides are joined, held and loaded. A side is a pair of a
triangle and the number of the opposite corner. -/
structure Mesh (I G : Type*) where
  /-- coordinates of the corners: triangle, corner, direction -/
  p : I → Fin 3 → Fin 2 → ℝ
  kind : Kind
  /-- the sides that two triangles share, and the other triangle's name for the same side -/
  shared : Finset (I × Fin 3)
  mate : I × Fin 3 → I × Fin 3
  mate_shared : ∀ h ∈ shared, mate h ∈ shared
  mate_mate : ∀ h ∈ shared, mate (mate h) = h
  mate_ne : ∀ h ∈ shared, mate h ≠ h
  /-- what acts on the outer sides in each direction -/
  state : I × Fin 3 → Fin 2 → Side G
  /-- a given traction times the length of the side, and times the circumference in a body of revolution -/
  given : I × Fin 3 → Fin 2 → ℝ → ℝ
  /-- the force on each grip -/
  force : G → ℝ

namespace Mesh
variable {I G : Type*} (M : Mesh I G)

/-- The outward normal of side `k` of triangle `i`, as long as the side. -/
def normal (i : I) (k : Fin 3) : Fin 2 → ℝ :=
  ![M.p i (k + 2) 1 - M.p i (k + 1) 1, -(M.p i (k + 2) 0 - M.p i (k + 1) 0)]

/-- Twice the area of triangle `i`, positive if its corners are counterclockwise. -/
def det (i : I) : ℝ := (M.p i 1 0 - M.p i 0 0) * (M.p i 2 1 - M.p i 0 1)
  - (M.p i 1 1 - M.p i 0 1) * (M.p i 2 0 - M.p i 0 0)

/-- The radius at a corner, and 1 in a plane body. -/
def rad (i : I) (k : Fin 3) : ℝ := match M.kind with | .round => M.p i k 0 | _ => 1

/-- The radius as a function of the place, and 1 in a plane body. -/
def radius (i : I) (x : ℝ × ℝ) : ℝ := aff (M.rad i) x

/-- The circumference for the radius 1, or the thickness 1 of a plane body. -/
def turn : ℝ := match M.kind with | .round => 2 * Real.pi | _ => 1

/-- The volume of the body. A point is a triangle and a place in it. -/
def vol [Fintype I] [MeasurableSpace I] : Measure (I × (ℝ × ℝ)) :=
  ∑ i, ((volume.restrict simplex).withDensity
    fun x => ((M.det i * (M.turn * M.radius i x)).toNNReal : ENNReal)).map (Prod.mk i)

/-- A stress or a strain rate with the parts `m` in the plane and the part `z` in the third direction. -/
def flat (m : Fin 2 → Fin 2 → ℝ) (z : ℝ) : Tensor := WithLp.toLp 2 fun i =>
  ![![m 0 0, m 0 1, 0], ![m 1 0, m 1 1, 0], ![0, 0, z]] i.1 i.2

/-- Velocities of the body. They are continuous and, inside each triangle, differentiable. Their
derivatives `u` and `v` along two sides of the triangle may be unbounded at a corner, as at a crack tip,
if they can be integrated. -/
structure Moves where
  V : I → Fin 2 → ℝ × ℝ → ℝ
  u : I → Fin 2 → ℝ × ℝ → ℝ
  v : I → Fin 2 → ℝ × ℝ → ℝ
  speed : G → ℝ
  cont : ∀ i d, ContinuousOn (V i d) simplex
  du : ∀ i d, ∀ x ∈ inside, HasDerivAt (fun s => V i d (s, x.2)) (u i d x) x.1
  dv : ∀ i d, ∀ x ∈ inside, HasDerivAt (fun s => V i d (x.1, s)) (v i d x) x.2
  iu : ∀ i d, IntegrableOn (u i d) simplex
  iv : ∀ i d, IntegrableOn (v i d) simplex
  /-- two triangles move alike on a side that they share -/
  joined : ∀ h ∈ M.shared, ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
    V (M.mate h).1 d (pt (M.mate h).2 (1 - t)) = V h.1 d (pt h.2 t)
  held : ∀ h ∉ M.shared, ∀ d, M.state h d = .held → ∀ t ∈ Icc (0 : ℝ) 1, V h.1 d (pt h.2 t) = 0
  tied : ∀ h ∉ M.shared, ∀ d g, M.state h d = .tied g → ∀ t ∈ Icc (0 : ℝ) 1, V h.1 d (pt h.2 t) = speed g

variable {M}

/-- The derivative of the velocity `d` along the direction `e` of space. -/
def Moves.grad (W : M.Moves) (i : I) (x : ℝ × ℝ) (d e : Fin 2) : ℝ :=
  -(W.u i d x * M.normal i 1 e + W.v i d x * M.normal i 2 e) / M.det i

/-- The strain rate in the third direction: none in plane strain, any in plane stress, and that of
the circumference in a body of revolution. -/
def Moves.third (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ) (x : I × (ℝ × ℝ)) : ℝ :=
  match M.kind with
  | .strain => 0
  | .stress => free x
  | .round => W.V x.1 0 x.2 / M.radius x.1 x.2

/-- The power of the loads. -/
def Moves.load [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] (W : M.Moves) : ℝ :=
  (∑ d, ∑ h ∈ M.sharedᶜ, if M.state h d = .free then
    ∫ t in (0 : ℝ)..1, M.given h d t * W.V h.1 d (pt h.2 t) else 0) + ∑ g, M.force g * W.speed g

/-- Strain rates and power of the loads of a velocity field. -/
def Moves.motion [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ) : Motion (I × (ℝ × ℝ)) Tensor where
  rate x := flat (fun d e => (W.grad x.1 x.2 d e + W.grad x.1 x.2 e d) / 2) (W.third free x)
  load := W.load

variable (M) in
/-- All motions that the supports and the cracks allow. -/
def motions [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] : Set (Motion (I × (ℝ × ℝ)) Tensor) :=
  {m | ∃ (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ), m = W.motion free}

/-- A stress that is linear in each triangle, by its values `P i d e k` at the corners `k`. In a body of
revolution `P` is the stress times the radius. -/
abbrev Field (I : Type*) := I → Fin 2 → Fin 2 → Fin 3 → ℝ

/-- Traction times length of the side. -/
def traction (M : Mesh I G) (P : Field I) (h : I × Fin 3) (d : Fin 2) (t : ℝ) : ℝ :=
  ∑ e, aff (P h.1 d e) (pt h.2 t) * M.normal h.1 h.2 e

/-- The divergence of `P`, times twice the area. -/
def source (M : Mesh I G) (P : Field I) (i : I) (d : Fin 2) : ℝ :=
  -∑ e, (M.normal i 1 e * (P i d e 1 - P i d e 0) + M.normal i 2 e * (P i d e 2 - P i d e 0))

/-- **Equilibrium as the program checks it.** No force is missing inside a triangle, tractions are
opposite on the two sides of a shared side, and the loads are met on the outer sides. In a body of
revolution the first equation inside a triangle gives the hoop stress instead. -/
structure Balanced [Fintype I] [DecidableEq I] [DecidableEq G] (M : Mesh I G) (P : Field I) : Prop where
  symm : ∀ i k, P i 0 1 k = P i 1 0 k
  first : M.kind ≠ .round → ∀ i, M.source P i 0 = 0
  second : ∀ i, M.source P i 1 = 0
  across : ∀ h ∈ M.shared, ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, M.traction P (M.mate h) d (1 - t) = -M.traction P h d t
  given : ∀ h ∉ M.shared, ∀ d, M.state h d = .free → ∀ t ∈ Icc (0 : ℝ) 1, M.turn * M.traction P h d t = M.given h d t
  force : ∀ g, ∑ d, ∑ h ∈ M.sharedᶜ with M.state h d = .tied g, ∫ t in (0 : ℝ)..1, M.turn * M.traction P h d t
    = M.force g

/-- The stress of the field `P`. In plane strain the third part is the mean of the other two, which gives
the lowest creep power. In a body of revolution it is the hoop stress. -/
def stressAt (M : Mesh I G) (P : Field I) (x : I × (ℝ × ℝ)) : Tensor :=
  flat (fun d e => aff (P x.1 d e) x.2 / M.radius x.1 x.2)
    (match M.kind with
      | .strain => (aff (P x.1 0 0) x.2 + aff (P x.1 1 1) x.2) / 2 / M.radius x.1 x.2
      | .stress => 0
      | .round => M.source P x.1 0 / M.det x.1)

theorem inner_flat (s e : Fin 2 → Fin 2 → ℝ) (a b : ℝ) :
    inner ℝ (flat s a) (flat e b) = s 0 0 * e 0 0 + s 0 1 * e 0 1 + s 1 0 * e 1 0 + s 1 1 * e 1 1 + a * b := by
  simp [PiLp.inner_apply, flat, Fintype.sum_prod_type, Fin.sum_univ_three]; ring

theorem normal_sum (i : I) (e : Fin 2) : M.normal i 0 e = -(M.normal i 1 e) + -(M.normal i 2 e) := by
  fin_cases e <;> simp [normal]

theorem aff_pos {c : Fin 3 → ℝ} (hc : ∀ k, 0 < c k) {x : ℝ × ℝ} (hx : x ∈ simplex) : 0 < aff c x := by
  obtain ⟨h1, h2, h3⟩ := hx
  have h0 : 0 ≤ 1 - x.1 - x.2 := by linarith
  have := hc 0; have := hc 1; have := hc 2
  unfold aff
  rcases h1.eq_or_lt with a | a
  · rcases h2.eq_or_lt with b | b
    · rw [← a, ← b]; simpa using hc 0
    · rw [← a] at h0 ⊢; have : 0 < x.2 * c 2 := by positivity
      have : 0 ≤ (1 - 0 - x.2) * c 0 := by positivity
      linarith
  · have : 0 < x.1 * c 1 := by positivity
    have : 0 ≤ (1 - x.1 - x.2) * c 0 := by positivity
    have : 0 ≤ x.2 * c 2 := by positivity
    linarith

theorem radius_pos (hr : ∀ i k, 0 < M.rad i k) (i : I) {x : ℝ × ℝ} (hx : x ∈ simplex) :
    0 < M.radius i x := aff_pos (hr i) hx

theorem radius_cont (i : I) : Continuous (M.radius i) := aff_cont _

theorem turn_pos : 0 < M.turn := by unfold turn; split <;> positivity

/-- At each point inside a triangle the power of the stress is a sum over the two directions. -/
theorem power_point [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] {P : Field I} (hP : M.Balanced P) (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ)
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k) (i : I) {x : ℝ × ℝ} (hx : x ∈ simplex) :
    M.det i * (M.turn * M.radius i x) * inner ℝ (M.stressAt P (i, x)) ((W.motion free).rate (i, x))
      = ∑ d, M.turn * (aff (fun k => -∑ e, P i d e k * M.normal i 1 e) x * W.u i d x
          + aff (fun k => -∑ e, P i d e k * M.normal i 2 e) x * W.v i d x + M.source P i d * W.V i d x) := by
  have R := radius_pos hr i hx
  have D := hd i
  have s : aff (P i 0 1) x = aff (P i 1 0) x := by simp only [aff, hP.symm]
  have h2 := hP.second i
  rw [stressAt, Moves.motion, inner_flat]
  simp only [Fin.sum_univ_two, Moves.grad, h2]
  have a : ∀ d, aff (fun k => -∑ e, P i d e k * M.normal i 1 e) x
      = -(aff (P i d 0) x * M.normal i 1 0 + aff (P i d 1) x * M.normal i 1 1) := fun d => by
    simp only [aff, Fin.sum_univ_two]; ring
  have b : ∀ d, aff (fun k => -∑ e, P i d e k * M.normal i 2 e) x
      = -(aff (P i d 0) x * M.normal i 2 0 + aff (P i d 1) x * M.normal i 2 1) := fun d => by
    simp only [aff, Fin.sum_univ_two]; ring
  simp only [Fin.sum_univ_two] at a b
  rw [a, a, b, b, s]
  have third : M.det i * M.radius i x * ((match M.kind with
      | .strain => (aff (P i 0 0) x + aff (P i 1 1) x) / 2 / M.radius i x
      | .stress => 0
      | .round => M.source P i 0 / M.det i) * W.third free (i, x)) = M.source P i 0 * W.V i 0 x := by
    rcases hk : M.kind
    · simp [Moves.third, hk, hP.first (by simp [hk]) i]
    · simp [hP.first (by simp [hk]) i]
    · simp only [Moves.third, hk]; field_simp
  have e : ∀ A B C D' E z y : ℝ, M.det i * (M.turn * M.radius i x) * (A + B + C + D' + z * y)
      = M.turn * (M.det i * M.radius i x * (A + B + C + D') + M.det i * M.radius i x * (z * y)) := by
    intros; ring
  rw [e _ _ _ _ 0, third]
  field_simp
  ring


theorem density_cont (i : I) : Continuous fun x => M.det i * (M.turn * M.radius i x) :=
  continuous_const.mul (continuous_const.mul (radius_cont i))

/-- An integral over the body is the sum of those over the triangles. -/
theorem integral_vol [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k) {f : I × (ℝ × ℝ) → ℝ}
    (hf : ∀ i, IntegrableOn (fun x => M.det i * (M.turn * M.radius i x) * f (i, x)) simplex) :
    Integrable f M.vol ∧ ∫ x, f x ∂M.vol = ∑ i, ∫ x in simplex, M.det i * (M.turn * M.radius i x) * f (i, x) := by
  have m : ∀ i, Measurable fun x => (M.det i * (M.turn * M.radius i x)).toNNReal := fun i =>
    (density_cont i).measurable.real_toNNReal
  have e : ∀ i, EqOn (fun x => (M.det i * (M.turn * M.radius i x)).toNNReal • f (i, x))
      (fun x => M.det i * (M.turn * M.radius i x) * f (i, x)) simplex := fun i x hx => by
    have := radius_pos hr i hx
    have := hd i
    have := turn_pos (M := M)
    simp only [NNReal.smul_def, smul_eq_mul]
    rw [Real.coe_toNNReal _ (by positivity)]
  have each : ∀ i, Integrable f (((volume.restrict simplex).withDensity
      fun x => ((M.det i * (M.turn * M.radius i x)).toNNReal : ENNReal)).map (Prod.mk i)) := fun i => by
    rw [(measurableEmbedding_prodMk_left i).integrable_map_iff, integrable_withDensity_iff_integrable_smul (m i)]
    exact (hf i).congr_fun (e i).symm simplex_closed.measurableSet
  constructor
  · rw [vol, integrable_finsetSum_measure]; exact fun i _ => each i
  · rw [vol, integral_finsetSum_measure fun i _ => each i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(measurableEmbedding_prodMk_left i).integral_map, integral_withDensity_eq_integral_smul (m i)]
    exact setIntegral_congr_fun simplex_closed.measurableSet (e i)

theorem traction_cont (P : Field I) (h : I × Fin 3) (d : Fin 2) : Continuous (M.traction P h d) := by
  unfold traction
  exact continuous_finsetSum _ fun e _ => ((aff_cont _).comp (pt_cont _)).mul continuous_const

theorem side_cont (W : M.Moves) (h : I × Fin 3) (d : Fin 2) :
    ContinuousOn (fun t => W.V h.1 d (pt h.2 t)) (Icc 0 1) :=
  (W.cont h.1 d).comp (pt_cont _).continuousOn fun _ ht => pt_mem _ ht

/-- The power of the stress in one triangle is that of the tractions on its three sides. -/
theorem power_triangle [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] {P : Field I} (hP : M.Balanced P) (W : M.Moves) (free : I × (ℝ × ℝ) → ℝ)
    (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k) (i : I) :
    IntegrableOn (fun x => M.det i * (M.turn * M.radius i x)
        * inner ℝ (M.stressAt P (i, x)) ((W.motion free).rate (i, x))) simplex ∧
      ∫ x in simplex, M.det i * (M.turn * M.radius i x) * inner ℝ (M.stressAt P (i, x)) ((W.motion free).rate (i, x))
        = ∑ d, ∑ k, ∫ t in (0 : ℝ)..1, M.turn * M.traction P (i, k) d t * W.V i d (pt k t) := by
  have pw : EqOn (fun x => M.det i * (M.turn * M.radius i x)
      * inner ℝ (M.stressAt P (i, x)) ((W.motion free).rate (i, x))) _ simplex :=
    fun x hx => power_point hP W free hd hr i hx
  have tri := fun d => triangle_work (W.cont i d) (W.du i d) (W.dv i d) (W.iu i d) (W.iv i d)
    (fun k => -∑ e, P i d e k * M.normal i 1 e) (fun k => -∑ e, P i d e k * M.normal i 2 e)
  have src : ∀ d, (-∑ e, P i d e 1 * M.normal i 1 e - -∑ e, P i d e 0 * M.normal i 1 e)
      + (-∑ e, P i d e 2 * M.normal i 2 e - -∑ e, P i d e 0 * M.normal i 2 e) = M.source P i d := fun d => by
    simp only [source, Fin.sum_univ_two]; ring
  simp only [src] at tri
  have int : ∀ d ∈ (Finset.univ : Finset (Fin 2)), IntegrableOn (fun x =>
      M.turn * (aff (fun k => -∑ e, P i d e k * M.normal i 1 e) x * W.u i d x
          + aff (fun k => -∑ e, P i d e k * M.normal i 2 e) x * W.v i d x + M.source P i d * W.V i d x)) simplex :=
    fun d _ => (tri d).1.const_mul _
  have tot : IntegrableOn _ simplex := integrable_finsetSum _ int
  refine ⟨tot.congr_fun (fun x hx => (pw hx).symm) simplex_closed.measurableSet, ?_⟩
  rw [setIntegral_congr_fun simplex_closed.measurableSet pw, integral_finsetSum _ int]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul, (tri d).2, Fin.sum_univ_three]
  have a : ∀ (k : Fin 3) (g : ℝ → ℝ), (∀ t, g t = M.traction P (i, k) d t * W.V i d (pt k t)) →
      M.turn * ∫ t in (0 : ℝ)..1, g t = ∫ t in (0 : ℝ)..1, M.turn * M.traction P (i, k) d t * W.V i d (pt k t) := by
    intro k g hg
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by simp only [hg]; ring
  rw [mul_add, mul_add]
  congr 1
  · congr 1
    · refine a 0 _ fun t => ?_
      simp only [traction, pt, aff, Fin.sum_univ_two, normal_sum]; ring
    · refine a 1 _ fun t => ?_
      simp only [traction, pt, aff, Fin.sum_univ_two]; ring
  · refine a 2 _ fun t => ?_
    simp only [traction, pt, aff, Fin.sum_univ_two]; ring

/-- **The field that the program computes is in equilibrium** in the sense of Theorem 3: in every motion
of the body its power is that of the loads. Nothing is asked of the size or the shape of the triangles. -/
theorem balances [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] [MeasurableSpace I] [MeasurableSingletonClass I] {P : Field I}
    (hP : M.Balanced P) (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k) :
    Balances M.vol M.motions (M.stressAt P) := by
  rintro m ⟨W, free, rfl⟩
  have tri := power_triangle hP W free hd hr
  have all := integral_vol hd hr (f := fun x => inner ℝ (M.stressAt P x) ((W.motion free).rate x)) fun i => (tri i).1
  refine ⟨all.1, all.2.trans ?_⟩
  rw [Finset.sum_congr rfl fun i _ => (tri i).2, Finset.sum_comm]
  set F : Fin 2 → I × Fin 3 → ℝ := fun d h =>
    ∫ t in (0 : ℝ)..1, M.turn * M.traction P h d t * W.V h.1 d (pt h.2 t) with hF
  have e : ∀ d, ∑ i, ∑ k, ∫ t in (0 : ℝ)..1, M.turn * M.traction P (i, k) d t * W.V i d (pt k t)
      = ∑ h ∈ M.sharedᶜ, F d h := fun d => by
    rw [← Fintype.sum_prod_type (f := fun h : I × Fin 3 => F d h), ← Finset.sum_add_sum_compl M.shared]
    have : ∑ h ∈ M.shared, F d h = 0 := by
      refine Finset.sum_involution (fun h _ => M.mate h) (fun h hh => ?_) (fun h hh _ => M.mate_ne h hh)
        (fun h hh => M.mate_shared h hh) fun h hh => M.mate_mate h hh
      have s := intervalIntegral.integral_comp_sub_left
        (fun t => M.turn * M.traction P (M.mate h) d t * W.V (M.mate h).1 d (pt (M.mate h).2 t)) (a := 0) (b := 1) 1
      simp only [sub_self, sub_zero] at s
      simp only [hF]
      rw [← s, add_comm, ← eq_neg_iff_add_eq_zero, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [W.joined h hh d t ht, hP.across h hh d t ht]; ring
    rw [this, zero_add]
  rw [Finset.sum_congr rfl fun d _ => e d]
  -- on an outer side the tractions are given, or the velocity is known
  have side : ∀ d, ∀ h ∈ M.sharedᶜ, F d h = (if M.state h d = .free then
      ∫ t in (0 : ℝ)..1, M.given h d t * W.V h.1 d (pt h.2 t) else 0)
      + ∑ g, if M.state h d = .tied g then W.speed g * ∫ t in (0 : ℝ)..1, M.turn * M.traction P h d t else 0 := by
    intro d h hh
    have hh := Finset.mem_compl.1 hh
    rcases hs : M.state h d with _ | _ | g
    · have z : ∀ g : G, (Side.free : Side G) ≠ .tied g := fun g => by simp
      simp only [hF, ite_true, z, ite_false, Finset.sum_const_zero, add_zero]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [hP.given h hh d hs t ht]
    · simp only [hF, reduceCtorEq, ite_false, Finset.sum_const_zero, add_zero]
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_]
      · simp
      · rw [uIcc_of_le zero_le_one] at ht
        simp only [W.held h hh d hs t ht, mul_zero]
    · simp only [hF, reduceCtorEq, ite_false, zero_add, Side.tied.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [W.tied h hh d g hs t ht]; ring
  rw [Finset.sum_congr rfl fun d _ => (Finset.sum_congr rfl (side d)).trans Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  change _ = W.load
  unfold Moves.load
  congr 1
  have f : ∀ g, M.force g * W.speed g = ∑ d, ∑ h ∈ M.sharedᶜ, if M.state h d = .tied g then
      W.speed g * ∫ t in (0 : ℝ)..1, M.turn * M.traction P h d t else 0 := fun g => by
    rw [← hP.force g, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    split <;> ring
  rw [Finset.sum_congr rfl fun g _ => f g]
  exact (Finset.sum_congr rfl fun (d : Fin 2) _ => Finset.sum_comm).trans Finset.sum_comm


end Mesh

/-! ### The rule for the integrals -/


theorem dev_comb (a b : ℝ) (s t : Tensor) : dev (a • s + b • t) = a • dev s + b • dev t := by
  ext i
  simp only [dev, trace, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split <;> ring

theorem dev_cont : Continuous dev := by
  have : Continuous fun s : Tensor => (fun i => s i - if i.1 = i.2 then trace s / 3 else 0 : Fin 3 × Fin 3 → ℝ) := by
    refine continuous_pi fun i => ?_
    have c : ∀ j, Continuous fun s : Tensor => s j := fun j => by fun_prop
    by_cases h : i.1 = i.2
    · simp only [h, ite_eq_left, trace]; exact (c _).sub ((((c _).add (c _)).add (c _)).div_const 3)
    · simp only [h, ite_eq_right, not_false_eq_true]; exact (c _).sub continuous_const
  exact (PiLp.continuous_toLp 2 _).comp this

theorem mises_comb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s t : Tensor) :
    mises (a • s + b • t) ≤ a * mises s + b * mises t := by
  unfold mises
  rw [dev_comb]
  have := norm_add_le (a • dev s) (b • dev t)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
  calc _ ≤ √(3 / 2) * (a * ‖dev s‖ + b * ‖dev t‖) := by gcongr
    _ = _ := by ring

/-- A power above 1 of a function that is convex and not negative is convex. -/
theorem power_comb {p c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) {g : Tensor → ℝ} (g0 : ∀ s, 0 ≤ g s)
    (h : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ s t, g (a • s + b • t) ≤ a * g s + b * g t) :
    ConvexOn ℝ univ fun s => c * g s ^ p := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
  have j := (convexOn_rpow hp).2 (mem_Ici.2 (g0 s)) (mem_Ici.2 (g0 t)) ha hb hab
  simp only [smul_eq_mul] at j ⊢
  calc c * g (a • s + b • t) ^ p ≤ c * (a * g s + b * g t) ^ p := by
        have := g0 (a • s + b • t); have := h a b ha hb s t; gcongr
    _ ≤ c * (a * g s ^ p + b * g t ^ p) := by gcongr
    _ = _ := by ring

theorem norton_convex {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) : ConvexOn ℝ univ (norton A n) := by
  have := power_comb (p := n + 1) (c := A / (n + 1)) (by linarith) (by positivity) mises_nonneg
    fun a b ha hb s t => mises_comb ha hb s t
  refine this.congr fun s _ => ?_
  simp only [norton]; ring

theorem dissipation_eq {A n : ℝ} (e : Tensor) : dissipation A n e
    = n / (n + 1) * A ^ (-(1 / n)) * (√(2 / 3) * ‖e‖) ^ ((n + 1) / n) := rfl

theorem dissipation_convex {A n : ℝ} (hA : 0 < A) (hn : 0 < n) : ConvexOn ℝ univ (dissipation A n) := by
  refine power_comb (by rw [le_div_iff₀ hn]; linarith) (by positivity) (fun s => by positivity) fun a b ha hb s t => ?_
  have := norm_add_le (a • s) (b • t)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
  calc _ ≤ √(2 / 3) * (a * ‖s‖ + b * ‖t‖) := by gcongr
    _ = _ := by ring

theorem norton_cont {A n : ℝ} (hn : 0 < n) : Continuous (norton A n) := by
  unfold norton mises
  exact ((continuous_const.mul ((continuous_const.mul dev_cont.norm).rpow_const
    fun _ => Or.inr (by linarith))).div_const _)

theorem dissipation_cont {A n : ℝ} (hn : 0 < n) : Continuous (dissipation A n) := by
  unfold dissipation
  exact continuous_const.mul ((continuous_const.mul continuous_norm).rpow_const fun _ => Or.inr (by positivity))

/-- The dissipation grows with the power `(n+1)/n` of the strain rate. -/
theorem dissipation_smul {A n a : ℝ} (ha : 0 ≤ a) (e : Tensor) :
    dissipation A n (a • e) = a ^ ((n + 1) / n) * dissipation A n e := by
  unfold dissipation
  rw [norm_smul, Real.norm_of_nonneg ha, show √(2 / 3) * (a * ‖e‖) = a * (√(2 / 3) * ‖e‖) by ring,
    Real.mul_rpow ha (by positivity)]
  ring

/-- The three linear functions that are 1 at one corner and 0 at the others. -/
def share (k : Fin 3) (x : ℝ × ℝ) : ℝ := ![1 - x.1 - x.2, x.1, x.2] k

/-- The corners. -/
def corner (k : Fin 3) : ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)] k

theorem share_nonneg (k : Fin 3) {x : ℝ × ℝ} (hx : x ∈ simplex) : 0 ≤ share k x := by
  obtain ⟨h1, h2, h3⟩ := hx
  fin_cases k <;> simp [share] <;> linarith

theorem share_sum (x : ℝ × ℝ) : ∑ k, share k x = 1 := by
  simp [share, Fin.sum_univ_three]; ring

theorem share_cont (k : Fin 3) : Continuous (share k) := by
  fin_cases k
  · exact (continuous_const.sub continuous_fst).sub continuous_snd
  · exact continuous_fst
  · exact continuous_snd

theorem aff_share (c : Fin 3 → ℝ) (x : ℝ × ℝ) : aff c x = ∑ k, share k x * c k := by
  simp [share, aff, Fin.sum_univ_three]

theorem corner_mem (k : Fin 3) : corner k ∈ simplex := by
  fin_cases k <;> simp [corner, simplex]

theorem aff_corner (c : Fin 3 → ℝ) (k : Fin 3) : aff c (corner k) = c k := by
  fin_cases k <;> simp [aff, corner]


theorem integral_poly (a b c d e : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) = a + b / 2 + c / 3 + d / 4 + e / 5 := by
  have h : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => a * t + b / 2 * t ^ 2 + c / 3 * t ^ 3 + d / 4 * t ^ 4 + e / 5 * t ^ 5)
      (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) t := fun t _ => by
    have := ((((((hasDerivAt_id' t).const_mul a).add ((hasDerivAt_pow 2 t).const_mul (b / 2))).add
      ((hasDerivAt_pow 3 t).const_mul (c / 3))).add ((hasDerivAt_pow 4 t).const_mul (d / 4))).add
      ((hasDerivAt_pow 5 t).const_mul (e / 5)))
    refine this.congr_deriv ?_
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The integral over the triangle of a polynomial of the third degree. -/
theorem integral_cubic (c0 cu cv cuu cuv cvv cuuu cuuv cuvv cvvv : ℝ) :
    ∫ x in simplex, (c0 + cu * x.1 + cv * x.2 + cuu * x.1 ^ 2 + cuv * x.1 * x.2 + cvv * x.2 ^ 2
      + cuuu * x.1 ^ 3 + cuuv * x.1 ^ 2 * x.2 + cuvv * x.1 * x.2 ^ 2 + cvvv * x.2 ^ 3)
      = c0 / 2 + (cu + cv) / 6 + (cuu + cvv) / 12 + cuv / 24 + (cuuu + cvvv) / 20 + (cuuv + cuvv) / 60 := by
  have h := green_fst (f := fun x => c0 * x.1 + cu / 2 * x.1 ^ 2 + cv * x.1 * x.2 + cuu / 3 * x.1 ^ 3
      + cuv / 2 * x.1 ^ 2 * x.2 + cvv * x.1 * x.2 ^ 2 + cuuu / 4 * x.1 ^ 4 + cuuv / 3 * x.1 ^ 3 * x.2
      + cuvv / 2 * x.1 ^ 2 * x.2 ^ 2 + cvvv * x.1 * x.2 ^ 3)
    (fu := fun x => c0 + cu * x.1 + cv * x.2 + cuu * x.1 ^ 2 + cuv * x.1 * x.2 + cvv * x.2 ^ 2
      + cuuu * x.1 ^ 3 + cuuv * x.1 ^ 2 * x.2 + cuvv * x.1 * x.2 ^ 2 + cvvv * x.2 ^ 3)
    (Continuous.continuousOn (by fun_prop)) (fun x _ => by
      have p := fun m => hasDerivAt_pow m x.1
      have one := hasDerivAt_id' x.1
      have := (((((((((one.const_mul c0).add ((p 2).const_mul (cu / 2))).add ((one.const_mul cv).mul_const x.2)).add
        ((p 3).const_mul (cuu / 3))).add (((p 2).const_mul (cuv / 2)).mul_const x.2)).add
        ((one.const_mul cvv).mul_const (x.2 ^ 2))).add ((p 4).const_mul (cuuu / 4))).add
        (((p 3).const_mul (cuuv / 3)).mul_const x.2)).add (((p 2).const_mul (cuvv / 2)).mul_const (x.2 ^ 2))).add
        ((one.const_mul cvvv).mul_const (x.2 ^ 3))
      refine this.congr_deriv ?_
      norm_num; ring)
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact simplex_compact)
  rw [h, intervalIntegral.integral_congr (g := fun t => (c0 + cu / 2 + cuu / 3 + cuuu / 4)
      + (-c0 - cu + cv - cuu + cuv / 2 - cuuu + cuuv / 3) * t
      + (cu / 2 - cv + cuu - cuv + cvv + 3 / 2 * cuuu - cuuv + cuvv / 2) * t ^ 2
      + (-cuu / 3 + cuv / 2 - cvv - cuuu + cuuv - cuvv + cvvv) * t ^ 3
      + (cuuu / 4 - cuuv / 3 + cuvv / 2 - cvvv) * t ^ 4) fun t _ => by simp only; ring, integral_poly]
  ring

theorem integral_share (k : Fin 3) : ∫ x in simplex, share k x = 1 / 6 := by
  have e : share k = fun x => ![1, 0, 0] k + ![-1, 1, 0] k * x.1 + ![-1, 0, 1] k * x.2 := by
    funext x; fin_cases k <;> simp [share]; ring
  have h := integral_cubic (![1, 0, 0] k) (![-1, 1, 0] k) (![-1, 0, 1] k) 0 0 0 0 0 0 0
  simp only [zero_mul, add_zero] at h
  rw [e, h]
  fin_cases k <;> norm_num

/-- The integral of the product of three of these functions. -/
theorem integral_shares (a b c : Fin 3) : ∫ x in simplex, share a x * share b x * share c x
    = ![![![6, 2, 2], ![2, 2, 1], ![2, 1, 2]], ![![2, 2, 1], ![2, 6, 2], ![1, 2, 2]],
        ![![2, 1, 2], ![1, 2, 2], ![2, 2, 6]]] a b c / 120 := by
  set α : Fin 3 → ℝ := ![1, 0, 0] with hα
  set β : Fin 3 → ℝ := ![-1, 1, 0] with hβ
  set γ : Fin 3 → ℝ := ![-1, 0, 1] with hγ
  have e : ∀ k, share k = fun x => α k + β k * x.1 + γ k * x.2 := fun k => by
    funext x; fin_cases k <;> simp [share, α, β, γ]; ring
  have h := integral_cubic (α a * α b * α c) (β a * α b * α c + α a * β b * α c + α a * α b * β c)
    (γ a * α b * α c + α a * γ b * α c + α a * α b * γ c)
    (β a * β b * α c + β a * α b * β c + α a * β b * β c)
    (β a * γ b * α c + β a * α b * γ c + α a * β b * γ c + γ a * β b * α c + γ a * α b * β c + α a * γ b * β c)
    (γ a * γ b * α c + γ a * α b * γ c + α a * γ b * γ c)
    (β a * β b * β c) (β a * β b * γ c + β a * γ b * β c + γ a * β b * β c)
    (β a * γ b * γ c + γ a * β b * γ c + γ a * γ b * β c) (γ a * γ b * γ c)
  rw [e, e, e, show (fun x : ℝ × ℝ => _) = _ from funext fun x => ?_, h]
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [α, β, γ]
  · ring


/-- **Rule for a convex function.** `F` is a field on the triangle that is linear after multiplication by
the linear function `aff r > 0` (the radius, or 1). Then the integral of `aff r` times a convex function of
`F` is at most a sixth of the sum over the corners. -/
theorem corner_rule {f : Tensor → ℝ} (hf : ConvexOn ℝ univ f) (cf : Continuous f) {r : Fin 3 → ℝ}
    (hr : ∀ k, 0 < r k) {s : Fin 3 → Tensor} {F : ℝ × ℝ → Tensor}
    (lin : ∀ x ∈ simplex, F x = ∑ k, (share k x * r k / aff r x) • s k) :
    IntegrableOn (fun x => aff r x * f (F x)) simplex ∧
      ∫ x in simplex, aff r x * f (F x) ≤ ∑ k, r k * f (s k) / 6 := by
  have cF : ContinuousOn F simplex := by
    have g : ∀ k, ContinuousOn (fun x => share k x * r k / aff r x) simplex := fun k =>
      ((share_cont k).mul continuous_const).continuousOn.div (aff_cont r).continuousOn
        fun x hx => (Mesh.aff_pos hr hx).ne'
    have h : ContinuousOn (fun x => ∑ k, (share k x * r k / aff r x) • s k) simplex :=
      continuousOn_finsetSum _ fun k _ => (g k).smul continuousOn_const
    exact h.congr lin
  have i1 : IntegrableOn (fun x => aff r x * f (F x)) simplex :=
    ((aff_cont r).continuousOn.mul (cf.comp_continuousOn cF)).integrableOn_compact simplex_compact
  have i2 : ∀ k ∈ (Finset.univ : Finset (Fin 3)), IntegrableOn (fun x => share k x * (r k * f (s k))) simplex :=
    fun k _ => ((share_cont k).continuousOn.integrableOn_compact simplex_compact).mul_const _
  refine ⟨i1, ?_⟩
  calc _ ≤ ∫ x in simplex, ∑ k, share k x * (r k * f (s k)) := by
        refine setIntegral_mono_on i1 (integrable_finsetSum _ i2) simplex_closed.measurableSet fun x hx => ?_
        have R := Mesh.aff_pos hr hx
        have j := hf.map_sum_le (t := Finset.univ) (w := fun k => share k x * r k / aff r x) (p := s)
          (fun k _ => by have := share_nonneg k hx; have := (hr k).le; positivity)
          (by rw [← Finset.sum_div, ← aff_share]; exact div_self R.ne') fun _ _ => mem_univ _
        rw [lin x hx]
        refine (mul_le_mul_of_nonneg_left j R.le).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_eq_mul]; field_simp
    _ = _ := by
        rw [integral_finsetSum _ i2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_mul_const, integral_share]; ring

/-- A falling power of a linear function is at most linear between the corners. -/
theorem falling_power {q : ℝ} (hq : 0 < q) {r : Fin 3 → ℝ} (hr : ∀ k, 0 < r k) {x : ℝ × ℝ} (hx : x ∈ simplex) :
    aff r x ^ (-q) ≤ ∑ k, share k x * r k ^ (-q) := by
  have R := Mesh.aff_pos hr hx
  have t : ∀ k, aff r x ^ (-q) * (1 + q - q * (r k / aff r x)) ≤ r k ^ (-q) := fun k => by
    have h := tangent hq (div_pos (hr k) R)
    rw [Real.div_rpow (hr k).le R.le, le_div_iff₀ (by positivity)] at h
    linarith
  calc aff r x ^ (-q) = ∑ k, share k x * (aff r x ^ (-q) * (1 + q - q * (r k / aff r x))) := by
        have a := aff_share r x
        have b := share_sum x
        rw [Fin.sum_univ_three] at a b ⊢
        have e : share 0 x * (aff r x ^ (-q) * (1 + q - q * (r 0 / aff r x)))
            + share 1 x * (aff r x ^ (-q) * (1 + q - q * (r 1 / aff r x)))
            + share 2 x * (aff r x ^ (-q) * (1 + q - q * (r 2 / aff r x)))
            = aff r x ^ (-q) * ((1 + q) * (share 0 x + share 1 x + share 2 x)
              - q * ((share 0 x * r 0 + share 1 x * r 1 + share 2 x * r 2) / aff r x)) := by ring
        rw [e, ← a, b, div_self R.ne']; ring
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (t k) (share_nonneg k hx)

/-- **Rule for the dissipation in a body of revolution.** The strain rates times the square of the radius
are quadratic in the triangle, with the control values `c a b`. The numbers 6, 2 and 1 in
`integral_shares`, over 120, are the integrals of the products. -/
theorem ring_rule {A n : ℝ} (hA : 0 < A) (hn : 0 < n) {r : Fin 3 → ℝ} (hr : ∀ k, 0 < r k)
    {c : Fin 3 → Fin 3 → Tensor} {F : ℝ × ℝ → Tensor}
    (quad : ∀ x ∈ simplex, F x = (1 / aff r x ^ 2) • ∑ a, ∑ b, (share a x * share b x) • c a b) :
    IntegrableOn (fun x => aff r x * dissipation A n (F x)) simplex ∧
      ∫ x in simplex, aff r x * dissipation A n (F x)
        ≤ ∑ a, ∑ b, ∑ k, dissipation A n (c a b) * r k ^ (-((n + 2) / n))
          * ∫ x in simplex, share a x * share b x * share k x := by
  have cQ : Continuous fun x => ∑ a, ∑ b, (share a x * share b x) • c a b :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((share_cont a).mul (share_cont b)).smul continuous_const
  have cF : ContinuousOn F simplex := by
    have g : ContinuousOn (fun x => 1 / aff r x ^ 2) simplex :=
      continuousOn_const.div ((aff_cont r).pow 2).continuousOn fun x hx => (pow_pos (Mesh.aff_pos hr hx) 2).ne'
    exact (g.smul cQ.continuousOn).congr quad
  have i1 : IntegrableOn (fun x => aff r x * dissipation A n (F x)) simplex :=
    ((aff_cont r).continuousOn.mul ((dissipation_cont hn).comp_continuousOn cF)).integrableOn_compact simplex_compact
  have i3 : ∀ a b k, IntegrableOn (fun x => dissipation A n (c a b) * r k ^ (-((n + 2) / n))
      * (share a x * share b x * share k x)) simplex := fun a b k =>
    (((((share_cont a).mul (share_cont b)).mul (share_cont k)).continuousOn.integrableOn_compact
      simplex_compact).const_mul _)
  have i2 : ∀ a b, IntegrableOn (fun x => ∑ k, dissipation A n (c a b) * r k ^ (-((n + 2) / n))
      * (share a x * share b x * share k x)) simplex := fun a b => integrable_finsetSum _ fun k _ => i3 a b k
  have i4 : ∀ a, IntegrableOn (fun x => ∑ b, ∑ k, dissipation A n (c a b) * r k ^ (-((n + 2) / n))
      * (share a x * share b x * share k x)) simplex := fun a => integrable_finsetSum _ fun b _ => i2 a b
  refine ⟨i1, ?_⟩
  calc _ ≤ ∫ x in simplex, ∑ a, ∑ b, ∑ k, dissipation A n (c a b) * r k ^ (-((n + 2) / n))
          * (share a x * share b x * share k x) := by
        refine setIntegral_mono_on i1 (integrable_finsetSum _ fun a _ => i4 a) simplex_closed.measurableSet
          fun x hx => ?_
        have R := Mesh.aff_pos hr hx
        have s0 := fun k => share_nonneg k hx
        have j := (dissipation_convex hA hn).map_sum_le (t := Finset.univ ×ˢ Finset.univ)
          (w := fun i : Fin 3 × Fin 3 => share i.1 x * share i.2 x) (p := fun i => c i.1 i.2)
          (fun i _ => mul_nonneg (s0 _) (s0 _))
          (by rw [Finset.sum_product]; simp only [← Finset.mul_sum, share_sum, mul_one]) fun _ _ => mem_univ _
        rw [Finset.sum_product, Finset.sum_product] at j
        have p : aff r x * (1 / aff r x ^ 2) ^ ((n + 1) / n) = aff r x ^ (-((n + 2) / n)) := by
          rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul R.le,
            ← Real.rpow_neg R.le]
          nth_rewrite 1 [← Real.rpow_one (aff r x)]
          rw [← Real.rpow_add R]; congr 1; push_cast; field_simp; ring
        have f := falling_power (q := (n + 2) / n) (by positivity) hr hx
        have d0 : ∀ e : Tensor, 0 ≤ dissipation A n e := fun e => by unfold dissipation; positivity
        rw [quad x hx, dissipation_smul (by positivity), ← mul_assoc, p]
        calc _ ≤ (∑ k, share k x * r k ^ (-((n + 2) / n)))
              * ∑ a, ∑ b, share a x * share b x * dissipation A n (c a b) := by
              refine mul_le_mul f j (d0 _) ?_
              exact Finset.sum_nonneg fun k _ => mul_nonneg (s0 k) (Real.rpow_nonneg (hr k).le _)
          _ = _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
    _ = _ := by
        rw [integral_finsetSum _ fun a _ => i4 a]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_finsetSum _ fun b _ => i2 a b]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_finsetSum _ fun k _ => i3 a b k]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

/-- **Strain rates of a quadratic velocity.** `q` is quadratic in the triangle and `r` linear. The
derivatives of `q` along the two sides of the triangle are linear, and those of `q / r`, multiplied by
`r ^ 2`, are quadratic. `d` is the derivative of the three functions `share`. -/
theorem quadratic_rates (Q : Fin 3 → Fin 3 → ℝ) {r : Fin 3 → ℝ} (hr : ∀ k, 0 < r k) {x : ℝ × ℝ} (hx : x ∈ simplex) :
    let q := fun y => ∑ a, ∑ b, share a y * share b y * Q a b
    let rate := fun (d : Fin 3 → ℝ) b => ∑ a, d a * (Q a b + Q b a)
    let control := fun (d : Fin 3 → ℝ) a b => r a * rate d b - Q a b * ∑ k, d k * r k
    HasDerivAt (fun s => q (s, x.2)) (∑ b, share b x * rate ![-1, 1, 0] b) x.1 ∧
      HasDerivAt (fun s => q (x.1, s)) (∑ b, share b x * rate ![-1, 0, 1] b) x.2 ∧
      HasDerivAt (fun s => q (s, x.2) / aff r (s, x.2))
        ((1 / aff r x ^ 2) * ∑ a, ∑ b, share a x * share b x * control ![-1, 1, 0] a b) x.1 ∧
      HasDerivAt (fun s => q (x.1, s) / aff r (x.1, s))
        ((1 / aff r x ^ 2) * ∑ a, ∑ b, share a x * share b x * control ![-1, 0, 1] a b) x.2 := by
  intro q rate control
  have R := Mesh.aff_pos hr hx
  have s1 : ∀ k, HasDerivAt (fun s => share k (s, x.2)) (![-1, 1, 0] k) x.1 := fun k => by
    fin_cases k
    · exact (((hasDerivAt_id' x.1).const_sub 1).sub_const x.2)
    · exact hasDerivAt_id' x.1
    · exact hasDerivAt_const x.1 x.2
  have s2 : ∀ k, HasDerivAt (fun s => share k (x.1, s)) (![-1, 0, 1] k) x.2 := fun k => by
    fin_cases k
    · exact (hasDerivAt_id' x.2).const_sub (1 - x.1)
    · exact hasDerivAt_const x.2 x.1
    · exact hasDerivAt_id' x.2
  have q1 : HasDerivAt (fun s => q (s, x.2)) (∑ b, share b x * rate ![-1, 1, 0] b) x.1 := by
    have := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
      ((s1 a).mul (s1 b)).mul_const (Q a b)
    refine this.congr_deriv ?_
    simp only [rate, Fin.sum_univ_three]; ring
  have q2 : HasDerivAt (fun s => q (x.1, s)) (∑ b, share b x * rate ![-1, 0, 1] b) x.2 := by
    have := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
      ((s2 a).mul (s2 b)).mul_const (Q a b)
    refine this.congr_deriv ?_
    simp only [rate, Fin.sum_univ_three]; ring
  have r1 : HasDerivAt (fun s => aff r (s, x.2)) (∑ k, ![-1, 1, 0] k * r k) x.1 := by
    simp only [aff_share]
    exact HasDerivAt.fun_sum fun k _ => (s1 k).mul_const (r k)
  have r2 : HasDerivAt (fun s => aff r (x.1, s)) (∑ k, ![-1, 0, 1] k * r k) x.2 := by
    simp only [aff_share]
    exact HasDerivAt.fun_sum fun k _ => (s2 k).mul_const (r k)
  refine ⟨q1, q2, (q1.div r1 R.ne').congr_deriv ?_, (q2.div r2 R.ne').congr_deriv ?_⟩
  all_goals
    change _ / aff r x ^ 2 = _
    rw [div_eq_mul_one_div, mul_comm]
    congr 1
    change _ * aff r x - (∑ a, ∑ b, share a x * share b x * Q a b) * _ = _
    simp only [control, aff_share, Fin.sum_univ_three]; ring

/-- A lower bound from a motion, where the volume is kept at almost every point. -/
theorem velocity_bound_ae {B : Type*} [MeasurableSpace B] {vol : Measure B} {K : Set (Motion B Tensor)}
    {A n : ℝ} (hA : 0 < A) (hn : 0 < n) {m : Motion B Tensor} (hm : m ∈ K)
    (keep : ∀ᵐ x ∂vol, trace (m.rate x) = 0) (hi : Integrable (fun x => dissipation A n (m.rate x)) vol)
    (hne : (powers vol (norton A n) K).Nonempty) :
    m.load - ∫ x, dissipation A n (m.rate x) ∂vol ≤ creepPower vol (norton A n) K := by
  refine le_csInf hne ?_
  rintro e ⟨σ, hb, h, rfl⟩
  obtain ⟨h1, h2⟩ := hb m hm
  rw [← h2, sub_le_iff_le_add, ← integral_add h hi]
  refine integral_mono_ae h1 (h.add hi) ?_
  filter_upwards [keep] with x hx using power_le hA hn (σ x) _ hx

/-- **The best multiple of a motion.** `L` is the power of the loads and `D` the dissipation. The multiple
`c` has the dissipation `c^((n+1)/n) D`. At the value of `c` below, the lower bound is that on the right. -/
theorem best_multiple {n L D : ℝ} (hn : 0 < n) (hL : 0 ≤ L) (hD : 0 < D) :
    let c := (n * L / ((n + 1) * D)) ^ n
    c * L - c ^ ((n + 1) / n) * D = c * L / (n + 1) := by
  intro c
  have x0 : 0 ≤ n * L / ((n + 1) * D) := by positivity
  have e : c ^ ((n + 1) / n) = c * (n * L / ((n + 1) * D)) := by
    simp only [c]
    rw [← Real.rpow_mul x0, show n * ((n + 1) / n) = n + 1 by field_simp]
    rcases x0.eq_or_lt with h | h
    · rw [← h, mul_zero, Real.zero_rpow (by linarith)]
    · rw [Real.rpow_add h, Real.rpow_one]
  rw [e]; field_simp; ring

/-- With numbers: `n = 1`, `L = 2` and `D = 1`. The motion is the best multiple of itself, and the lower bound is 1. -/
theorem Example.best_multiple_applied : ((1 : ℝ) * 2 / ((1 + 1) * 1)) ^ (1 : ℝ) * 2
    - (((1 : ℝ) * 2 / ((1 + 1) * 1)) ^ (1 : ℝ)) ^ (((1 : ℝ) + 1) / 1) * 1 = 1 := by
  rw [best_multiple (n := 1) (L := 2) (D := 1) one_pos zero_le_two one_pos]; norm_num

/-- No multiple `k ≥ 0` gives a larger value than that of `best_multiple`. -/
theorem best_multiple_greatest {n L D k : ℝ} (hn : 0 < n) (hL : 0 ≤ L) (hD : 0 < D) (hk : 0 ≤ k) :
    k * L - k ^ ((n + 1) / n) * D ≤ (n * L / ((n + 1) * D)) ^ n * L / (n + 1) := by
  have n1 : 0 < n + 1 := by linarith
  set p := (n + 1) / n with hp
  have p0 : 0 < p := by positivity
  have conj : p.HolderConjugate (n + 1) := Real.holderConjugate_iff.2
    ⟨by rw [hp, lt_div_iff₀ hn]; linarith, by rw [hp]; field_simp⟩
  have s0 : 0 < p * D := by positivity
  have r0 : 0 < (p * D) ^ (1 / p) := Real.rpow_pos_of_pos s0 _
  have y := Real.young_inequality_of_nonneg (mul_nonneg hk r0.le) (div_nonneg hL r0.le) conj
  have e0 : k * (p * D) ^ (1 / p) * (L / (p * D) ^ (1 / p)) = k * L := by field_simp
  have e1 : (k * (p * D) ^ (1 / p)) ^ p / p = k ^ p * D := by
    rw [Real.mul_rpow hk r0.le, ← Real.rpow_mul s0.le, one_div_mul_cancel p0.ne', Real.rpow_one]; field_simp
  have e2 : (L / (p * D) ^ (1 / p)) ^ (n + 1) = (n * L / ((n + 1) * D)) ^ n * L := by
    have a : 1 / p * (n + 1) = n := by rw [hp]; field_simp
    have b : n * L / ((n + 1) * D) = L / (p * D) := by rw [hp]; field_simp
    rw [Real.div_rpow hL r0.le, ← Real.rpow_mul s0.le, a, b, Real.div_rpow hL s0.le, Real.rpow_add_one' hL n1.ne']; ring
  rw [e0, e1, e2] at y
  linarith


/-! ### The two values of the creep power -/

namespace Mesh
variable {I G : Type*} {M : Mesh I G}

theorem ae_vol [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] {p : I × (ℝ × ℝ) → Prop}
    (h : ∀ i, ∀ x ∈ simplex, p (i, x)) : ∀ᵐ z ∂M.vol, p z := by
  rw [vol, ae_finsetSum_measure_iff]
  intro i _
  rw [(measurableEmbedding_prodMk_left i).ae_map_iff]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_forall_mem simplex_closed.measurableSet (h i))

theorem flat_sum (w : Fin 3 → ℝ) (m : Fin 3 → Fin 2 → Fin 2 → ℝ) (z : Fin 3 → ℝ) :
    flat (fun d e => ∑ k, w k * m k d e) (∑ k, w k * z k) = ∑ k, w k • flat (m k) (z k) := by
  ext ⟨a, b⟩
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, flat]
  fin_cases a <;> fin_cases b <;> simp

/-- **The upper value.** The corner rule for the stress of the program is not below the creep power, for
every mesh and wherever the search for the stress stops. `det i / 6` is a third of the area. -/
theorem upper_value [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] [MeasurableSpace I] [MeasurableSingletonClass I] {A n : ℝ}
    (hA : 0 ≤ A) (hn : 0 < n) {P : Field I} (hP : M.Balanced P) (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k)
    {K : Set (Motion (I × (ℝ × ℝ)) Tensor)} (hK : K ⊆ M.motions) :
    Integrable (fun x => norton A n (M.stressAt P x)) M.vol ∧ creepPower M.vol (norton A n) K
      ≤ ∑ i, M.det i * M.turn * ∑ k, M.rad i k * norton A n (M.stressAt P (i, corner k)) / 6 := by
  have lin : ∀ i, ∀ x ∈ simplex, M.stressAt P (i, x)
      = ∑ k, (share k x * M.rad i k / aff (M.rad i) x) • M.stressAt P (i, corner k) := by
    intro i x hx
    have R := aff_pos (hr i) hx
    have rc : ∀ k, M.radius i (corner k) = M.rad i k := fun k => aff_corner _ k
    have a : ∀ c : Fin 3 → ℝ, aff c x / aff (M.rad i) x
        = ∑ k, share k x * M.rad i k / aff (M.rad i) x * (c k / M.rad i k) := fun c => by
      rw [aff_share c, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := hr i k; field_simp
    simp only [stressAt, rc, aff_corner]
    rw [← flat_sum]
    congr 1
    · funext d e; exact a _
    · rcases M.kind
      · have := a fun k => (P i 0 0 k + P i 1 1 k) / 2
        rw [← this]; simp only [radius, aff]; ring
      · simp
      · simp only
        rw [← Finset.sum_mul, ← Finset.sum_div, ← aff_share, div_self R.ne', one_mul]
  have rule := fun i => corner_rule (norton_convex hA hn) (norton_cont (A := A) hn) (hr i) (lin i)
  have e : ∀ i x, M.det i * (M.turn * M.radius i x) * norton A n (M.stressAt P (i, x))
      = M.det i * M.turn * (aff (M.rad i) x * norton A n (M.stressAt P (i, x))) := fun i x => by
    simp only [radius]; ring
  have all := integral_vol hd hr (f := fun x => norton A n (M.stressAt P x)) fun i => by
    simp only [e]; exact (rule i).1.const_mul _
  have b : Balances M.vol K (M.stressAt P) := fun m hm => balances hP hd hr m (hK hm)
  refine ⟨all.1, (creepPower_le (norton_nonneg hA hn.le) b all.1).trans ?_⟩
  rw [all.2]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [e]
  rw [integral_const_mul]
  have := (hd i).le; have := (turn_pos (M := M)).le
  exact mul_le_mul_of_nonneg_left (rule i).2 (by positivity)

/-- A lower value from any motion, if `D i` is not below the dissipation in triangle `i`. -/
theorem lower_value [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] [MeasurableSpace I] [MeasurableSingletonClass I] {A n : ℝ}
    (hA : 0 < A) (hn : 0 < n) {P : Field I} (hP : M.Balanced P) (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k)
    {K : Set (Motion (I × (ℝ × ℝ)) Tensor)} (hK : K ⊆ M.motions) {m : Motion (I × (ℝ × ℝ)) Tensor} (hm : m ∈ K)
    (keep : ∀ i, ∀ x ∈ simplex, trace (m.rate (i, x)) = 0) {D : I → ℝ}
    (rule : ∀ i, IntegrableOn (fun x => aff (M.rad i) x * dissipation A n (m.rate (i, x))) simplex ∧
      ∫ x in simplex, aff (M.rad i) x * dissipation A n (m.rate (i, x)) ≤ D i) :
    m.load - ∑ i, M.det i * M.turn * D i ≤ creepPower M.vol (norton A n) K := by
  have e : ∀ i x, M.det i * (M.turn * M.radius i x) * dissipation A n (m.rate (i, x))
      = M.det i * M.turn * (aff (M.rad i) x * dissipation A n (m.rate (i, x))) := fun i x => by
    simp only [radius]; ring
  have all := integral_vol hd hr (f := fun x => dissipation A n (m.rate x)) fun i => by
    simp only [e]; exact (rule i).1.const_mul _
  have b : Balances M.vol K (M.stressAt P) := fun m hm => balances hP hd hr m (hK hm)
  have v := velocity_bound_ae hA hn hm (ae_vol keep) all.1 ⟨_, _, b, (upper_value hA.le hn hP hd hr hK).1, rfl⟩
  refine le_trans (sub_le_sub_left ?_ _) v
  rw [all.2]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [e]
  rw [integral_const_mul]
  have := (hd i).le; have := (turn_pos (M := M)).le
  exact mul_le_mul_of_nonneg_left (rule i).2 (by positivity)

/-- **The two values for a plane body.** The stress is the field `P` of the program. The velocity is
quadratic in each triangle, so that the strain rates are linear, with the values `e i k` at the corners.
Both values hold for every mesh and for every field that meets the conditions, not only for the best one. -/
theorem two_sides_plane [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] [MeasurableSpace I] [MeasurableSingletonClass I] {A n : ℝ}
    (hA : 0 < A) (hn : 0 < n) (plane : M.kind ≠ .round) {P : Field I} (hP : M.Balanced P) (hd : ∀ i, 0 < M.det i)
    {K : Set (Motion (I × (ℝ × ℝ)) Tensor)} (hK : K ⊆ M.motions) {m : Motion (I × (ℝ × ℝ)) Tensor} (hm : m ∈ K)
    {e : I → Fin 3 → Tensor} (lin : ∀ i, ∀ x ∈ simplex, m.rate (i, x) = ∑ k, share k x • e i k)
    (keep : ∀ i k, trace (e i k) = 0) :
    m.load - ∑ i, M.det i * ∑ k, dissipation A n (e i k) / 6 ≤ creepPower M.vol (norton A n) K ∧
      creepPower M.vol (norton A n) K ≤ ∑ i, M.det i * ∑ k, norton A n (M.stressAt P (i, corner k)) / 6 := by
  have r1 : ∀ i k, M.rad i k = 1 := fun i k => by
    unfold rad; rcases h : M.kind <;> first | rfl | exact absurd h plane
  have t1 : M.turn = 1 := by unfold turn; rcases h : M.kind <;> first | rfl | exact absurd h plane
  have hr : ∀ i k, 0 < M.rad i k := fun i k => by rw [r1]; exact one_pos
  have a1 : ∀ i x, aff (M.rad i) x = 1 := fun i x => by simp only [aff, r1]; ring
  constructor
  · have v := lower_value (D := fun i => ∑ k, dissipation A n (e i k) / 6) hA hn hP hd hr hK hm
      (fun i x hx => by
        have := keep i 0; have := keep i 1; have := keep i 2
        rw [lin i x hx, Fin.sum_univ_three]
        simp only [trace, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
        linear_combination share 0 x * ‹e i 0 (0, 0) + e i 0 (1, 1) + e i 0 (2, 2) = 0›
          + share 1 x * ‹e i 1 (0, 0) + e i 1 (1, 1) + e i 1 (2, 2) = 0›
          + share 2 x * ‹e i 2 (0, 0) + e i 2 (1, 1) + e i 2 (2, 2) = 0›)
      fun i => by
        have := corner_rule (dissipation_convex hA hn) (dissipation_cont (A := A) hn) (hr i) (s := e i)
          (F := fun x => m.rate (i, x)) fun x hx => by
            simp only [a1, r1, mul_one, div_one]; exact lin i x hx
        simpa only [r1, one_mul] using this
    simpa only [t1, mul_one] using v
  · have := (upper_value hA.le hn hP hd hr hK).2
    simpa only [t1, r1, mul_one, one_mul] using this

/-- **The two values for a body of revolution** with a hole, so that the radius is above zero. The velocity
is a quadratic function divided by the radius, so that the strain rates times the square of the radius are
quadratic, with the control values `c i a b`. -/
theorem two_sides_ring [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] [MeasurableSpace I] [MeasurableSingletonClass I] {A n : ℝ}
    (hA : 0 < A) (hn : 0 < n) {P : Field I} (hP : M.Balanced P) (hd : ∀ i, 0 < M.det i) (hr : ∀ i k, 0 < M.rad i k)
    {K : Set (Motion (I × (ℝ × ℝ)) Tensor)} (hK : K ⊆ M.motions) {m : Motion (I × (ℝ × ℝ)) Tensor} (hm : m ∈ K)
    {c : I → Fin 3 → Fin 3 → Tensor} (quad : ∀ i, ∀ x ∈ simplex,
      m.rate (i, x) = (1 / aff (M.rad i) x ^ 2) • ∑ a, ∑ b, (share a x * share b x) • c i a b)
    (keep : ∀ i, ∀ x ∈ simplex, trace (m.rate (i, x)) = 0) :
    m.load - ∑ i, M.det i * M.turn * (∑ a, ∑ b, ∑ k, dissipation A n (c i a b)
        * M.rad i k ^ (-((n + 2) / n)) * ∫ x in simplex, share a x * share b x * share k x)
      ≤ creepPower M.vol (norton A n) K ∧
      creepPower M.vol (norton A n) K
        ≤ ∑ i, M.det i * M.turn * ∑ k, M.rad i k * norton A n (M.stressAt P (i, corner k)) / 6 :=
  ⟨lower_value hA hn hP hd hr hK hm keep fun i => ring_rule hA hn (hr i) (quad i),
    (upper_value hA.le hn hP hd hr hK).2⟩

end Mesh


/-! #### With numbers: a square under uniform tension -/

/-- The unit square in plane stress, cut into two triangles. The lower side is held in the direction 1,
and the traction 1 pulls on the upper side. -/
def square : Mesh (Fin 2) Empty where
  p := ![![![0, 0], ![1, 0], ![1, 1]], ![![0, 0], ![1, 1], ![0, 1]]]
  kind := .stress
  shared := {(0, 1), (1, 2)}
  mate h := if h = (0, 1) then (1, 2) else (0, 1)
  mate_shared := by decide
  mate_mate := by decide
  mate_ne := by decide
  state h d := if h = (0, 2) ∧ d = 1 then .held else .free
  given h d _ := if h = (1, 0) ∧ d = 1 then 1 else 0
  force := Empty.elim

/-- Uniform tension 1. -/
def pull : Mesh.Field (Fin 2) := fun _ d e _ => if d = 1 ∧ e = 1 then 1 else 0

/-- Uniform stretching at the rate 1, with the contraction that keeps the volume. -/
def pulling : square.Moves where
  V i d x := ![-1 / 2, 1] d * aff (fun k => square.p i k d) x
  u i d _ := ![-1 / 2, 1] d * (square.p i 1 d - square.p i 0 d)
  v i d _ := ![-1 / 2, 1] d * (square.p i 2 d - square.p i 0 d)
  speed := Empty.elim
  cont i d := (continuous_const.mul (aff_cont _)).continuousOn
  du i d x _ := by
    have := (((((hasDerivAt_id' x.1).const_sub 1).sub_const x.2).mul_const (square.p i 0 d)).add
      ((hasDerivAt_id' x.1).mul_const (square.p i 1 d)) |>.add_const (x.2 * square.p i 2 d)).const_mul (![-1 / 2, 1] d)
    exact this.congr_deriv (by ring)
  dv i d x _ := by
    have := ((((hasDerivAt_id' x.2).const_sub (1 - x.1)).mul_const (square.p i 0 d)).add_const
      (x.1 * square.p i 1 d) |>.add ((hasDerivAt_id' x.2).mul_const (square.p i 2 d))).const_mul (![-1 / 2, 1] d)
    exact this.congr_deriv (by ring)
  iu i d := (continuousOn_const).integrableOn_compact simplex_compact
  iv i d := (continuousOn_const).integrableOn_compact simplex_compact
  joined h hh d t _ := by
    simp only [square, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;> simp [square, pt, aff]
  held h hh d hs t _ := by
    by_cases c : h = (0, 2) ∧ d = 1
    · obtain ⟨rfl, rfl⟩ := c; simp [square, pt, aff]
    · simp [square, c] at hs
  tied _ _ _ g := g.elim

theorem pull_balanced : square.Balanced pull where
  symm _ _ := by simp [pull]
  first _ i := by simp [Mesh.source, pull]
  second i := by simp [Mesh.source, pull]
  across h hh d t _ := by
    simp only [square, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;>
      simp [Mesh.traction, Mesh.normal, square, pull, pt, aff, Fin.sum_univ_two]
  given h hh d hs t _ := by
    obtain ⟨i, k⟩ := h
    fin_cases i <;> fin_cases k <;> fin_cases d <;>
      simp [Mesh.traction, Mesh.normal, Mesh.turn, square, pull, pt, aff, Fin.sum_univ_two] at hh hs ⊢
  force g := g.elim

/-- For `A = 1` and `n = 3` both values of the square are `1/4`, which is the exact creep power. -/
theorem square_power : creepPower square.vol (norton 1 3) square.motions = 1 / 4 := by
  have det : ∀ i, square.det i = 1 := fun i => by fin_cases i <;> simp [Mesh.det, square]
  have h := Mesh.two_sides_plane (M := square) (A := 1) (n := 3) one_pos (by norm_num) (by simp [square])
    pull_balanced (fun i => by rw [det]; exact one_pos) (subset_refl _)
    (m := pulling.motion fun _ => -1 / 2) ⟨pulling, _, rfl⟩
    (e := fun _ _ => Mesh.flat (fun d e => if d = e then ![-1 / 2, 1] d else 0) (-1 / 2))
    (fun i x _ => by
      rw [← Finset.sum_smul, share_sum, one_smul]
      simp only [Mesh.Moves.motion, Mesh.Moves.grad, det]
      congr 1
      · funext d e
        fin_cases i <;> fin_cases d <;> fin_cases e <;>
          simp [pulling, square, Mesh.normal])
    (fun _ _ => by simp [trace, Mesh.flat]; norm_num)
  have load : (pulling.motion fun _ => -1 / 2).load = 1 := by
    change pulling.load = 1
    unfold Mesh.Moves.load
    rw [show square.sharedᶜ = {(0, 0), (0, 2), (1, 0), (1, 1)} by decide]
    simp [Fin.sum_univ_two, square, pulling, pt, aff]
  have d : dissipation 1 3 (Mesh.flat (fun d e => if d = e then ![-1 / 2, 1] d else 0) (-1 / 2)) = 3 / 4 := by
    have n : ‖Mesh.flat (fun d e => if d = e then ![-1 / 2, 1] d else 0) (-1 / 2)‖ = √(3 / 2) := by
      rw [EuclideanSpace.norm_eq]; congr 1
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Mesh.flat]; norm_num
    rw [dissipation, n, ← Real.sqrt_mul (by norm_num), show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num]
    norm_num
  have s : ∀ i k, norton 1 3 (square.stressAt pull (i, corner k)) = 1 / 4 := fun i k => by
    have e : square.stressAt pull (i, corner k) = Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) 0 := by
      simp only [Mesh.stressAt, Mesh.radius, aff_corner]
      congr 1
      funext d e
      simp [pull, Mesh.rad, square]
    have n : ‖dev (Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) 0)‖ = √(2 / 3) := by
      rw [EuclideanSpace.norm_eq]; congr 1
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Mesh.flat, dev, trace]; norm_num
    rw [e, norton, mises, n, ← Real.sqrt_mul (by norm_num), show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num]
    norm_num
  simp only [load, d, s, det] at h
  norm_num at h
  exact le_antisymm h.2 h.1

/-- The square of `square_power` in plane strain: the strain in the third direction is prevented. -/
def Example.plate : Mesh (Fin 2) Empty := { square with kind := .strain }

/-- Uniform stretching of this square at the rate `e`. The contraction that keeps the volume is all in the first direction. -/
def Example.stretching (e : ℝ) : Example.plate.Moves where
  V i d x := ![-e, e] d * aff (fun k => square.p i k d) x
  u i d _ := ![-e, e] d * (square.p i 1 d - square.p i 0 d)
  v i d _ := ![-e, e] d * (square.p i 2 d - square.p i 0 d)
  speed := Empty.elim
  cont i d := (continuous_const.mul (aff_cont _)).continuousOn
  du i d x _ := by
    have := (((((hasDerivAt_id' x.1).const_sub 1).sub_const x.2).mul_const (square.p i 0 d)).add
      ((hasDerivAt_id' x.1).mul_const (square.p i 1 d)) |>.add_const (x.2 * square.p i 2 d)).const_mul (![-e, e] d)
    exact this.congr_deriv (by ring)
  dv i d x _ := by
    have := ((((hasDerivAt_id' x.2).const_sub (1 - x.1)).mul_const (square.p i 0 d)).add_const
      (x.1 * square.p i 1 d) |>.add ((hasDerivAt_id' x.2).mul_const (square.p i 2 d))).const_mul (![-e, e] d)
    exact this.congr_deriv (by ring)
  iu i d := (continuousOn_const).integrableOn_compact simplex_compact
  iv i d := (continuousOn_const).integrableOn_compact simplex_compact
  joined h hh d t _ := by
    simp only [Example.plate, square, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;> simp [Example.plate, square, pt, aff]
  held h hh d hs t _ := by
    by_cases c : h = (0, 2) ∧ d = 1
    · obtain ⟨rfl, rfl⟩ := c; simp [square, pt, aff]
    · simp [Example.plate, square, c] at hs
  tied _ _ _ g := g.elim

theorem Example.plate_balanced : Example.plate.Balanced pull where
  symm _ _ := by simp [pull]
  first _ i := by simp [Mesh.source, pull]
  second i := by simp [Mesh.source, pull]
  across := pull_balanced.across
  given h hh d hs t ht := (congrArg (· * _) (rfl : Example.plate.turn = square.turn)).trans (pull_balanced.given h hh d hs t ht)
  force g := g.elim

/-- The unit square under the tension 1 in plane strain, with `A = 1` and `n = 3`. The stress across the plane is 1/2. Both
values are 9/64, which is the exact creep power and 9/16 of that in plane stress. -/
theorem Example.two_sides_plane_applied :
    creepPower Example.plate.vol (norton 1 3) Example.plate.motions = 9 / 64 := by
  have det : ∀ i, Example.plate.det i = 1 := fun i => by fin_cases i <;> simp [Mesh.det, Example.plate, square]
  have h := Mesh.two_sides_plane (M := Example.plate) (A := 1) (n := 3) one_pos (by norm_num) (by simp [Example.plate])
    Example.plate_balanced (fun i => by rw [det]; exact one_pos) (subset_refl _)
    (m := (Example.stretching (9 / 16)).motion fun _ => 0) ⟨_, _, rfl⟩
    (e := fun _ _ => Mesh.flat (fun d e => if d = e then ![-(9 / 16), 9 / 16] d else 0) 0)
    (fun i x _ => by
      rw [← Finset.sum_smul, share_sum, one_smul]
      simp only [Mesh.Moves.motion, Mesh.Moves.grad, det]
      congr 1
      funext d e
      fin_cases i <;> fin_cases d <;> fin_cases e <;> simp [Example.stretching, Example.plate, square, Mesh.normal])
    (fun _ _ => by simp [trace, Mesh.flat])
  have load : ((Example.stretching (9 / 16)).motion fun _ => 0).load = 9 / 16 := by
    change (Example.stretching (9 / 16)).load = 9 / 16
    unfold Mesh.Moves.load
    rw [show Example.plate.sharedᶜ = {(0, 0), (0, 2), (1, 0), (1, 1)} by decide]
    simp [Fin.sum_univ_two, Example.plate, square, Example.stretching, pt, aff]
  have r : √3 / 2 * (√3 / 2) ^ 2 = 2 / 3 * √3 * (9 / 16) := by rw [div_pow, Real.sq_sqrt zero_le_three]; ring
  have d : dissipation 1 3 (Mesh.flat (fun d e => if d = e then ![-(9 / 16), 9 / 16] d else 0) 0) = 27 / 64 := by
    have n : ‖Mesh.flat (fun d e => if d = e then ![-(9 / 16), 9 / 16] d else 0) 0‖ = √2 * (9 / 16) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 16), ← Real.sqrt_mul zero_le_two, EuclideanSpace.norm_eq]; congr 1
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Mesh.flat]; norm_num
    have q : √(2 / 3) * (√2 * (9 / 16)) = (√3 / 2) ^ 3 := by
      rw [← mul_assoc, ← Real.sqrt_mul (by norm_num), show (2 : ℝ) / 3 * 2 = (2 / 3) ^ 2 * 3 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), pow_succ', r]
    rw [dissipation, n, q, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * ((3 + 1) / 3) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
      show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt zero_le_three]
    norm_num
  have s : ∀ i k, norton 1 3 (Example.plate.stressAt pull (i, corner k)) = 9 / 64 := fun i k => by
    have e : Example.plate.stressAt pull (i, corner k) = Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) (1 / 2) := by
      simp only [Mesh.stressAt, Mesh.radius, aff_corner]
      congr 1
      · funext d e
        simp [pull, Mesh.rad, Example.plate]
      · simp [pull, Mesh.rad, Example.plate]
    have n : ‖dev (Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) (1 / 2))‖ = √(1 / 2) := by
      rw [EuclideanSpace.norm_eq]; congr 1
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Mesh.flat, dev, trace]; norm_num
    rw [e, norton, mises, n, ← Real.sqrt_mul (by norm_num), show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast,
      show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 from fun x => by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [load, d, s, det] at h
  norm_num at h
  exact le_antisymm h.2 h.1

/-! #### With numbers: a ring under uniform tension -/

/-- A ring with the inner radius 3, the outer radius 4 and the height 1, whose section is cut into two triangles. The
lower face is held in the direction of the axis, and the traction 1 pulls on the upper face. -/
def hoop : Mesh (Fin 2) Empty where
  p := ![![![3, 0], ![4, 0], ![4, 1]], ![![3, 0], ![4, 1], ![3, 1]]]
  kind := .round
  shared := {(0, 1), (1, 2)}
  mate h := if h = (0, 1) then (1, 2) else (0, 1)
  mate_shared := by decide
  mate_mate := by decide
  mate_ne := by decide
  state h d := if h = (0, 2) ∧ d = 1 then .held else .free
  given h d t := if h = (1, 0) ∧ d = 1 then 2 * Real.pi * (4 - t) else 0
  force := Empty.elim

/-- Uniform tension 1 along the axis, times the radius. -/
def draw : Mesh.Field (Fin 2) := fun i d e k => if d = 1 ∧ e = 1 then hoop.p i k 0 else 0

/-- Uniform stretching along the axis at the rate 1, with the contraction that keeps the volume. -/
def drawing : hoop.Moves where
  V i d x := ![-1 / 2, 1] d * aff (fun k => hoop.p i k d) x
  u i d _ := ![-1 / 2, 1] d * (hoop.p i 1 d - hoop.p i 0 d)
  v i d _ := ![-1 / 2, 1] d * (hoop.p i 2 d - hoop.p i 0 d)
  speed := Empty.elim
  cont i d := (continuous_const.mul (aff_cont _)).continuousOn
  du i d x _ := by
    have := (((((hasDerivAt_id' x.1).const_sub 1).sub_const x.2).mul_const (hoop.p i 0 d)).add
      ((hasDerivAt_id' x.1).mul_const (hoop.p i 1 d)) |>.add_const (x.2 * hoop.p i 2 d)).const_mul (![-1 / 2, 1] d)
    exact this.congr_deriv (by ring)
  dv i d x _ := by
    have := ((((hasDerivAt_id' x.2).const_sub (1 - x.1)).mul_const (hoop.p i 0 d)).add_const
      (x.1 * hoop.p i 1 d) |>.add ((hasDerivAt_id' x.2).mul_const (hoop.p i 2 d))).const_mul (![-1 / 2, 1] d)
    exact this.congr_deriv (by ring)
  iu i d := (continuousOn_const).integrableOn_compact simplex_compact
  iv i d := (continuousOn_const).integrableOn_compact simplex_compact
  joined h hh d t _ := by
    simp only [hoop, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;> simp [hoop, pt, aff]
  held h hh d hs t _ := by
    by_cases c : h = (0, 2) ∧ d = 1
    · obtain ⟨rfl, rfl⟩ := c; simp [hoop, pt, aff]
    · simp [hoop, c] at hs
  tied _ _ _ g := g.elim

theorem draw_balanced : hoop.Balanced draw where
  symm _ _ := by simp [draw]
  first h := (h rfl).elim
  second i := by
    fin_cases i
    · simp [Mesh.source, Mesh.normal, draw, hoop, Fin.sum_univ_two]; norm_num
    · simp [Mesh.source, Mesh.normal, draw, hoop, Fin.sum_univ_two]
  across h hh d t _ := by
    simp only [hoop, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> fin_cases d <;>
      simp [Mesh.traction, Mesh.normal, hoop, draw, pt, aff, Fin.sum_univ_two] <;> ring
  given h hh d hs t _ := by
    obtain ⟨i, k⟩ := h
    fin_cases i <;> fin_cases k <;> fin_cases d <;>
      simp [Mesh.traction, Mesh.normal, Mesh.turn, hoop, draw, pt, aff, Fin.sum_univ_two] at hh hs ⊢
    ring
  force g := g.elim

/-- For `A = 1` and `n = 1` the upper value of the ring is `7π/2`, and the lower one is above `3π`. -/
theorem hoop_power : 3 * Real.pi ≤ creepPower hoop.vol (norton 1 1) hoop.motions ∧
    creepPower hoop.vol (norton 1 1) hoop.motions ≤ 7 / 2 * Real.pi := by
  have det : ∀ i, hoop.det i = 1 := fun i => by fin_cases i <;> simp [Mesh.det, hoop] <;> norm_num
  have rad : ∀ i k, hoop.rad i k = hoop.p i k 0 := fun i k => rfl
  have pos : ∀ i k, 0 < hoop.rad i k := fun i k => by
    rw [rad]; fin_cases i <;> fin_cases k <;> simp [hoop]
  set e := Mesh.flat (fun d e => if d = e then ![-1 / 2, 1] d else 0) (-1 / 2) with he
  have rate : ∀ i, ∀ x ∈ simplex, (drawing.motion fun _ => 0).rate (i, x) = e := fun i x hx => by
    have R := Mesh.radius_pos pos i hx
    simp only [Mesh.Moves.motion, Mesh.Moves.grad, det]
    rw [he]; congr 1
    · funext d e
      fin_cases i <;> fin_cases d <;> fin_cases e <;> simp [drawing, hoop, Mesh.normal] <;> norm_num
    · change -1 / 2 * aff (hoop.rad i) x / hoop.radius i x = -1 / 2
      rw [← Mesh.radius]; field_simp
  have h := Mesh.two_sides_ring (M := hoop) (A := 1) (n := 1) one_pos one_pos draw_balanced
    (fun i => by rw [det]; exact one_pos) pos (subset_refl _) (m := drawing.motion fun _ => 0) ⟨drawing, _, rfl⟩
    (c := fun i a b => (hoop.rad i a * hoop.rad i b) • e)
    (fun i x hx => by
      have R : 0 < aff (hoop.rad i) x := Mesh.radius_pos pos i hx
      rw [rate i x hx]
      have : ∑ a, ∑ b, (share a x * share b x) • (hoop.rad i a * hoop.rad i b) • e = aff (hoop.rad i) x ^ 2 • e := by
        simp only [smul_smul, ← Finset.sum_smul]
        congr 1
        simp only [aff, share, Fin.sum_univ_three]; simp; ring
      rw [this, smul_smul, one_div, inv_mul_cancel₀ (by positivity), one_smul])
    (fun i x hx => by rw [rate i x hx]; simp [he, trace, Mesh.flat]; norm_num)
  have load : (drawing.motion fun _ => 0).load = 7 * Real.pi := by
    change drawing.load = _
    unfold Mesh.Moves.load
    rw [show hoop.sharedᶜ = {(0, 0), (0, 2), (1, 0), (1, 1)} by decide]
    have pull : ∫ t in (0 : ℝ)..1, (4 - t) = 7 / 2 := by
      rw [intervalIntegral.integral_sub (by simp) (by simp)]
      simp; ring
    simp [Fin.sum_univ_two, hoop, drawing, pt, aff, pull]; ring
  have d : ∀ s : ℝ, 0 ≤ s → dissipation 1 1 (s • e) = s ^ 2 / 2 := fun s hs => by
    have n : ‖e‖ = √(3 / 2) := by
      rw [he, EuclideanSpace.norm_eq]; congr 1
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Mesh.flat]; norm_num
    rw [dissipation, norm_smul, n, Real.norm_of_nonneg hs, mul_left_comm, ← Real.sqrt_mul (by norm_num),
      show (2 : ℝ) / 3 * (3 / 2) = 1 by norm_num, Real.sqrt_one, mul_one,
      show ((1 : ℝ) + 1) / 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num; ring
  have s : ∀ i k, norton 1 1 (hoop.stressAt draw (i, corner k)) = 1 / 2 := fun i k => by
    have p := pos i k
    have e : hoop.stressAt draw (i, corner k) = Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) 0 := by
      simp only [Mesh.stressAt, Mesh.radius, aff_corner]
      congr 1
      · funext d e
        by_cases c : d = 1 ∧ e = 1
        · simp only [draw, c, and_self, ite_true]; rw [← rad]; field_simp
        · simp [draw, c]
      · simp [hoop, Mesh.source, draw]
    have n : ‖dev (Mesh.flat (fun d e => if d = 1 ∧ e = 1 then 1 else 0) 0)‖ = √(2 / 3) := by
      rw [EuclideanSpace.norm_eq]; congr 1
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, Mesh.flat, dev, trace]; norm_num
    rw [e, norton, mises, n, ← Real.sqrt_mul (by norm_num), show (3 : ℝ) / 2 * (2 / 3) = 1 by norm_num]
    norm_num
  have w : ∀ i k, hoop.rad i k ^ (-(((1 : ℝ) + 2) / 1)) = (hoop.p i k 0 ^ 3)⁻¹ := fun i k => by
    rw [Real.rpow_neg (pos i k).le, show ((1 : ℝ) + 2) / 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, rad]
  have tu : hoop.turn = 2 * Real.pi := rfl
  have di : ∀ i a b, dissipation 1 1 ((hoop.rad i a * hoop.rad i b) • e) = (hoop.p i a 0 * hoop.p i b 0) ^ 2 / 2 :=
    fun i a b => by rw [d _ (mul_pos (pos i a) (pos i b)).le, rad, rad]
  simp only [load, s, det, di, w, integral_shares, tu] at h
  simp only [rad] at h
  have pi := Real.pi_pos
  constructor
  · refine le_trans ?_ h.1
    simp [Fin.sum_univ_three, Fin.sum_univ_two, hoop]
    nlinarith
  · refine h.2.trans (le_of_eq ?_)
    simp [Fin.sum_univ_three, Fin.sum_univ_two, hoop]; ring

/-- The ring of `hoop_power` under the tension 1 with `A = 1` and `n = 1`: the two values enclose the creep power. It is
`13π/4` up to `π/4`, which is 8 %. -/
theorem Example.two_sides_ring_applied : |creepPower hoop.vol (norton 1 1) hoop.motions - 13 / 4 * Real.pi| ≤ Real.pi / 4 := by
  obtain ⟨a, b⟩ := hoop_power
  rw [abs_le]
  constructor <;> linarith

end CrackLifeNotes
