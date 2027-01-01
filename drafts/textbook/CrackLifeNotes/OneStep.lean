module

public import CrackLife.Growth

/-!
# Growth of cracks in one step

`Growth.one_step` follows from one inequality for powers. This file shows when the inequality is an
equality, and how far the least time of `Growth.one_step` lies below the time that a front needs.

* `core_lt`, `core_eq_iff`, `tangent`: the inequality and its case of equality.
* `best_p`: the best choice of the free number in the inequality for an interval.
* `exact_time`, `mean_le`, `one_front`: the time of one front whose `C*` depends on the grown area.
* `least_time`, `least_scaling`: `Growth.one_step` and `Growth.life` as least times.
* `two_fronts`: two fronts with different `C*`, for which `Growth.one_step` is strict.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLifeNotes

open CrackLife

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
  have e : q * (1 + (1 + q) / q * (x ^ q - 1)) = (1 + q) * x ^ q - 1 := by
    field_simp
    ring
  linarith

/-- The basic inequality, with the case of equality. -/
theorem core_eq_iff {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    (1 + q) * x ^ q - q * x ^ (1 + q) ≤ 1 ∧ ((1 + q) * x ^ q - q * x ^ (1 + q) = 1 ↔ x = 1) := by
  refine ⟨by linarith [young_core hq hx], fun h => ?_, ?_⟩
  · by_contra h1
    exact (core_lt hq hx h1).ne h
  · rintro rfl
    simp

/-- The same inequality as a tangent: `y ^ (-q)` lies above its tangent at `y = 1`. -/
theorem tangent {q y : ℝ} (hq : 0 < q) (hy : 0 < y) : 1 + q - q * y ≤ y ^ (-q) := by
  have h := (core_eq_iff hq hy.le).1
  have hp : 0 < y ^ q := by positivity
  rw [Real.rpow_add hy, Real.rpow_one] at h
  rw [Real.rpow_neg hy.le, ← one_div, le_div_iff₀ hp]
  linarith

/-- The tangent touches the curve only at `y = 1`. -/
theorem tangent_lt {q y : ℝ} (hq : 0 < q) (hy : 0 < y) (h1 : y ≠ 1) : 1 + q - q * y < y ^ (-q) := by
  have h := core_lt hq hy.le h1
  have hp : 0 < y ^ q := by positivity
  rw [Real.rpow_add hy, Real.rpow_one] at h
  rw [Real.rpow_neg hy.le, ← one_div, lt_div_iff₀ hp]
  linarith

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
  have e : ∀ x : ℝ, 0 < x → (1 + q) * x ^ (-q) * α - q * x ^ (-(1 + q)) * E
      = α * x ^ (-q) * (1 + q - q * (E / α / x)) := by
    intro x hx
    rw [show -(1 + q) = -q - 1 by ring, Real.rpow_sub_one hx.ne']
    field_simp
  have hm : 0 < E / α := by positivity
  rw [e p hp, e _ hm, ← mean_form hα hE]
  constructor
  · have h := tangent hq (y := E / α / p) (by positivity)
    have hp' : p ^ (-q) ≠ 0 := by positivity
    calc α * p ^ (-q) * (1 + q - q * (E / α / p))
        ≤ α * p ^ (-q) * (E / α / p) ^ (-q) := by gcongr
      _ = α * (E / α) ^ (-q) := by
          rw [Real.div_rpow hm.le hp.le]
          field_simp
  · rw [div_self hm.ne']
    ring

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
      rw [uIcc_of_le hT]
      exact cf.mono (image_subset_iff.2 inside))
  rw [a0, aT] at h
  rw [← h]
  have e : EqOn (fun t => ((fun x => C x ^ (-q)) ∘ a) t * (S * (D * C (a t) ^ q)))
      (fun _ => D * S) (uIcc 0 T) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    have := pos _ (inside t ht)
    simp only [Function.comp]
    rw [Real.rpow_neg this.le]
    field_simp
  rw [intervalIntegral.integral_congr e]
  simp
  ring

/-- **Mean of a convex function.** `C` is continuous and positive between `a` and `b`. The integral
of `C^(-q)` is at least that for the constant mean value of `C`. -/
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
    ((intervalIntegrable_const (c := M ^ (-q) * (1 + q))).sub (iC.const_mul (M ^ (-q) * q / M)))
    iq each
  rw [intervalIntegral.integral_sub intervalIntegrable_const (iC.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, ← hE] at h
  refine le_trans (le_of_eq ?_) h
  have : E = M * (b - a) := by
    rw [hM]
    field_simp
  rw [this, smul_eq_mul]
  field_simp
  ring

/-- **One front.** For a crack tip parameter `C` that depends on the grown area, the integral of
`C^(-q)`, which is `D S` times the time, is at least the value of `Growth.one_step`. -/
theorem one_front {q A : ℝ} {C : ℝ → ℝ} (hq : 0 < q) (hA : 0 < A) (hC : ContinuousOn C (Icc 0 A))
    (pos : ∀ x ∈ Icc 0 A, 0 < C x) :
    A ^ (1 + q) / (∫ x in (0 : ℝ)..A, C x) ^ q ≤ ∫ x in (0 : ℝ)..A, C x ^ (-q) := by
  have iC : IntervalIntegrable C volume 0 A :=
    (by rwa [uIcc_of_le hA.le] : ContinuousOn C (uIcc 0 A)).intervalIntegrable
  have E0 := intervalIntegral.intervalIntegral_pos_of_pos_on iC
    (fun x hx => pos x (Ioo_subset_Icc_self hx)) hA
  have h := mean_le hq hA hC pos
  rwa [sub_zero, mean_form hA E0] at h

/-- `Growth.one_step` and `Growth.life` as least times: both are inequalities for `D S T`. -/
theorem least_time {α E D S T M q : ℝ} (hD : 0 < D) (hS : 0 < S) (hE : 0 < E) :
    (α ^ (1 + q) ≤ D * S * T * E ^ q → α ^ (1 + q) / (D * S * E ^ q) ≤ T) ∧
      (M ≤ D * S * T → 1 / (D * S) * M ≤ T) := by
  have h := mul_pos hD hS
  constructor <;> intro k
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [one_div_mul_eq_div, div_le_iff₀ h]
    linarith

/-- The least time of `Growth.one_step` for a rise of the creep power or a front length that is `r`
times as large. -/
theorem least_scaling {q α E D S r : ℝ} (hr : 0 < r) (hE : 0 < E) :
    α ^ (1 + q) / (D * S * (r * E) ^ q) = r ^ (-q) * (α ^ (1 + q) / (D * S * E ^ q)) ∧
      α ^ (1 + q) / (D * (r * S) * E ^ q) = r⁻¹ * (α ^ (1 + q) / (D * S * E ^ q)) := by
  constructor
  · rw [Real.mul_rpow hr.le hE.le, Real.rpow_neg hr.le, ← one_div, div_mul_div_comm, one_mul]
    congr 1
    ring
  · rw [← one_div, div_mul_div_comm, one_mul]
    congr 1
    ring

/-- **Two fronts with different constant values of `C*`** that obey the growth law exactly: the
inequality of `Growth.one_step` is strict. `D T (S₁ c₁^q + S₂ c₂^q)` is the grown area, and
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
      Real.rpow_neg p0.le]
    ring
  have le : ∀ c : ℝ, 0 < c → (1 + q) * p ^ (-q) * c ^ q - q * p ^ (-(1 + q)) * c ^ (1 + q) ≤ 1 :=
    fun c hc => (point c hc).trans_le (core_eq_iff hq (by positivity)).1
  have lt : ∀ c : ℝ, 0 < c → c ≠ p →
      (1 + q) * p ^ (-q) * c ^ q - q * p ^ (-(1 + q)) * c ^ (1 + q) < 1 := fun c hc h =>
    (point c hc).trans_lt (core_lt hq (by positivity) fun h2 => h ((div_eq_one_iff_eq p0.ne').1 h2))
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
      = (1 + q) * p ^ (-q) * α - q * p ^ (-(1 + q)) * E := by
        rw [hα, hE]
        ring
  rw [e, best, div_lt_iff₀ (by positivity)] at s2
  linarith

end CrackLifeNotes
