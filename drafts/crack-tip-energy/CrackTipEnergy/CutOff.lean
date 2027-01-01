module

public import Mathlib

/-!
# The cut-off function of the weighted mean

T3 takes a weighted mean of the flux over the circles between `r/2` and `r`. The weight `κ`
(`IsWeight`) makes it an integral over the ring, with the gradient `w₁`, `w₂` of a cut-off function.
This file has the derivatives of the cut-off (`cutoff_deriv`), where they vanish (`cutoff_zero`) and
how large they are (`cutoff_bound`).
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace GrowingCrack

/-- A weight `κ` with its first two derivatives `κ₁` and `κ₂`. It is zero outside `(1/4, 1)`. Its
argument is the square of the distance from the tip, divided by `r²`. -/
structure IsWeight (κ κ₁ κ₂ : ℝ → ℝ) (H : ℝ) : Prop where
  /-- `κ₁` is the derivative of `κ`. -/
  d₁ : ∀ s, HasDerivAt κ (κ₁ s) s
  /-- `κ₂` is the derivative of `κ₁`. -/
  d₂ : ∀ s, HasDerivAt κ₁ (κ₂ s) s
  /-- Outside `(1/4, 1)` the weight and its derivative are zero. -/
  zero : ∀ s, s ∉ Ioo (1 / 4 : ℝ) 1 → κ s = 0 ∧ κ₁ s = 0
  /-- `H` bounds the weight and its derivative. -/
  bound : ∀ s, |κ s| ≤ H ∧ |κ₁ s| ≤ H

/-- The squared distance from the tip, divided by `r²`. -/
noncomputable def sq (r : ℝ) (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2) / r ^ 2

/-- The gradient in `x` of the function of the plane that the proof uses as a cut-off. It is a
primitive of `κ`, taken at the squared distance `sq r p`. -/
noncomputable def w₁ (κ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ := 2 * p.1 / r ^ 2 * κ (sq r p)

/-- The gradient of the cut-off in `y`. -/
noncomputable def w₂ (κ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ := 2 * p.2 / r ^ 2 * κ (sq r p)

/-- The second derivative of the cut-off, twice in `x`. -/
noncomputable def w₁₁ (κ κ₁ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 / r ^ 2 * κ (sq r p) + 4 * p.1 ^ 2 / r ^ 4 * κ₁ (sq r p)

/-- The mixed second derivative of the cut-off. -/
noncomputable def w₁₂ (κ₁ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ := 4 * p.1 * p.2 / r ^ 4 * κ₁ (sq r p)

/-- The second derivative of the cut-off, twice in `y`. -/
noncomputable def w₂₂ (κ κ₁ : ℝ → ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 / r ^ 2 * κ (sq r p) + 4 * p.2 ^ 2 / r ^ 4 * κ₁ (sq r p)

theorem fderiv_fst_eq {f : ℝ × ℝ → ℝ} {x y d : ℝ} (hf : DifferentiableAt ℝ f (x, y))
    (h : HasDerivAt (fun t => f (t, y)) d x) : fderiv ℝ f (x, y) (1, 0) = d :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t => (t, y)) x hf.hasFDerivAt
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).unique h

theorem fderiv_snd_eq {f : ℝ × ℝ → ℝ} {x y d : ℝ} (hf : DifferentiableAt ℝ f (x, y))
    (h : HasDerivAt (fun t => f (x, t)) d y) : fderiv ℝ f (x, y) (0, 1) = d :=
  (HasFDerivAt.comp_hasDerivAt (f := fun t => (x, t)) y hf.hasFDerivAt
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).unique h

variable {κ κ₁ κ₂ : ℝ → ℝ} {H r : ℝ}

theorem IsWeight.continuous (hκ : IsWeight κ κ₁ κ₂ H) : Continuous κ :=
  continuous_iff_continuousAt.2 fun s => (hκ.d₁ s).continuousAt

theorem IsWeight.continuous_deriv (hκ : IsWeight κ κ₁ κ₂ H) : Continuous κ₁ :=
  continuous_iff_continuousAt.2 fun s => (hκ.d₂ s).continuousAt

/-- The weight is zero at the distances up to `r/2`. -/
theorem weight_zero (hκ : IsWeight κ κ₁ κ₂ H) {r : ℝ} (hr : 0 < r) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (r / 2)) : κ (ρ ^ 2 / r ^ 2) = 0 := by
  refine (hκ.zero _ fun hm => hm.1.not_ge ?_).1
  rw [div_le_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ hρ.1 hρ.2 2]

/-- If `κ` has the total 1, so has the factor with which the flux at the distance `ρ` enters the
mean. -/
theorem weight_total (hκ : IsWeight κ κ₁ κ₂ H) (h1 : ∫ s in (0 : ℝ)..1, κ s = 1) (hr : 0 < r) :
    ∫ ρ in (0 : ℝ)..r, 2 * ρ / r ^ 2 * κ (ρ ^ 2 / r ^ 2) = 1 := by
  have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := r)
    (f := fun ρ : ℝ => ρ ^ 2 / r ^ 2) (f' := fun ρ => 2 * ρ / r ^ 2) (g := κ)
    (fun ρ _ => by simpa using ((hasDerivAt_id' ρ).pow 2).div_const (r ^ 2)) (by fun_prop)
    hκ.continuous
  simp only [Function.comp, zero_pow two_ne_zero, zero_div, div_self (pow_pos hr 2).ne', h1]
    at this
  simpa only [mul_comm] using this

theorem sq_deriv (r x y : ℝ) : HasDerivAt (fun t => sq r (t, y)) (2 * x / r ^ 2) x ∧
    HasDerivAt (fun t => sq r (x, t)) (2 * y / r ^ 2) y := by
  constructor
  · have := (((hasDerivAt_id x).pow 2).add_const (y ^ 2)).div_const (r ^ 2)
    simpa [sq] using this
  · have := (((hasDerivAt_id y).pow 2).const_add (x ^ 2)).div_const (r ^ 2)
    simpa [sq] using this

/-- The partial derivatives of a product of a function of the point and a function of its distance
from the tip. -/
theorem radial_deriv {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) {g : ℝ × ℝ → ℝ}
    {x y gx gy : ℝ} (hg : DifferentiableAt ℝ g (x, y)) (hx : HasDerivAt (fun t => g (t, y)) gx x)
    (hy : HasDerivAt (fun t => g (x, t)) gy y) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (fun p => g p * f (sq r p)) L (x, y) ∧
      L (1, 0) = gx * f (sq r (x, y)) + g (x, y) * (f' (sq r (x, y)) * (2 * x / r ^ 2)) ∧
      L (0, 1) = gy * f (sq r (x, y)) + g (x, y) * (f' (sq r (x, y)) * (2 * y / r ^ 2)) := by
  have ds : DifferentiableAt ℝ (sq r) (x, y) := by
    unfold sq
    fun_prop
  have d : DifferentiableAt ℝ (fun p => g p * f (sq r p)) (x, y) :=
    hg.mul (DifferentiableAt.comp (g := f) (x, y) (hf _).differentiableAt ds)
  refine ⟨_, d.hasFDerivAt, ?_, ?_⟩
  · exact fderiv_fst_eq d (hx.mul (HasDerivAt.comp (h₂ := f) x (hf _) (sq_deriv r x y).1))
  · exact fderiv_snd_eq d (hy.mul (HasDerivAt.comp (h₂ := f) y (hf _) (sq_deriv r x y).2))

theorem cutoff_deriv (hκ : IsWeight κ κ₁ κ₂ H) (hr : 0 < r) (p : ℝ × ℝ) :
    ∃ a' b' c' u' v' : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (w₁₁ κ κ₁ r) a' p ∧ HasFDerivAt (w₁₂ κ₁ r) b' p ∧
      HasFDerivAt (w₂₂ κ κ₁ r) c' p ∧ HasFDerivAt (w₁ κ r) u' p ∧ HasFDerivAt (w₂ κ r) v' p ∧
      a' (0, 1) = b' (1, 0) ∧ b' (0, 1) = c' (1, 0) ∧ u' (1, 0) = w₁₁ κ κ₁ r p ∧
      u' (0, 1) = w₁₂ κ₁ r p ∧ v' (1, 0) = w₁₂ κ₁ r p ∧ v' (0, 1) = w₂₂ κ κ₁ r p := by
  obtain ⟨x, y⟩ := p
  have hr0 := hr.ne'
  have idx := hasDerivAt_id' x
  have idy := hasDerivAt_id' y
  have const : ∀ c z : ℝ, HasDerivAt (fun _ : ℝ => c) 0 z := fun c z => hasDerivAt_const z c
  obtain ⟨A₁, hA₁, A₁x, A₁y⟩ :=
    radial_deriv (r := r) hκ.d₁ (g := fun _ => 2 / r ^ 2) (x := x) (y := y)
      (by fun_prop) (const _ _) (const _ _)
  obtain ⟨A₂, hA₂, A₂x, A₂y⟩ :=
    radial_deriv (r := r) hκ.d₂ (g := fun p => 4 * p.1 ^ 2 / r ^ 4) (x := x) (y := y)
      (by fun_prop) (((idx.pow 2).const_mul 4).div_const (r ^ 4)) (const (4 * x ^ 2 / r ^ 4) _)
  obtain ⟨C₂, hC₂, C₂x, C₂y⟩ :=
    radial_deriv (r := r) hκ.d₂ (g := fun p => 4 * p.2 ^ 2 / r ^ 4) (x := x) (y := y)
      (by fun_prop) (const (4 * y ^ 2 / r ^ 4) _) (((idy.pow 2).const_mul 4).div_const (r ^ 4))
  obtain ⟨B, hB, Bx, By⟩ :=
    radial_deriv (r := r) hκ.d₂ (g := fun p => 4 * p.1 * p.2 / r ^ 4) (x := x) (y := y)
      (by fun_prop) (((idx.const_mul 4).mul_const y).div_const (r ^ 4))
      ((idy.const_mul (4 * x)).div_const (r ^ 4))
  obtain ⟨U, hU, Ux, Uy⟩ :=
    radial_deriv (r := r) hκ.d₁ (g := fun p => 2 * p.1 / r ^ 2) (x := x) (y := y)
      (by fun_prop) ((idx.const_mul 2).div_const (r ^ 2)) (const (2 * x / r ^ 2) _)
  obtain ⟨V, hV, Vx, Vy⟩ :=
    radial_deriv (r := r) hκ.d₁ (g := fun p => 2 * p.2 / r ^ 2) (x := x) (y := y)
      (by fun_prop) (const (2 * y / r ^ 2) _) ((idy.const_mul 2).div_const (r ^ 2))
  refine ⟨A₁ + A₂, B, A₁ + C₂, U, V, hA₁.add hA₂, hB, hA₁.add hC₂, hU, hV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_apply, A₁y, A₂y, Bx]
    field_simp
    ring
  · rw [add_apply, A₁x, C₂x, By]
    field_simp
    ring
  · rw [Ux, w₁₁]
    field_simp
    ring
  · rw [Uy, w₁₂]
    field_simp
    ring
  · rw [Vx, w₁₂]
    field_simp
    ring
  · rw [Vy, w₂₂]
    field_simp
    ring

theorem cutoff_zero (hκ : IsWeight κ κ₁ κ₂ H) (hr : 0 < r) {p : ℝ × ℝ}
    (hp : ¬(r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2)) :
    w₁ κ r p = 0 ∧ w₂ κ r p = 0 ∧ w₁₁ κ κ₁ r p = 0 ∧ w₁₂ κ₁ r p = 0 ∧ w₂₂ κ κ₁ r p = 0 := by
  have hs : sq r p ∉ Ioo (1 / 4 : ℝ) 1 := by
    rintro ⟨h1, h2⟩
    refine hp ⟨?_, ?_⟩
    · rw [sq, lt_div_iff₀ (by positivity)] at h1
      linarith
    · rw [sq, div_lt_one (by positivity)] at h2
      exact h2
  obtain ⟨h1, h2⟩ := hκ.zero _ hs
  simp [w₁, w₂, w₁₁, w₁₂, w₂₂, h1, h2]

theorem cutoff_bound (hκ : IsWeight κ κ₁ κ₂ H) (hr : 0 < r) (p : ℝ × ℝ) :
    |w₁ κ r p| ≤ 2 * H / r ∧ |w₂ κ r p| ≤ 2 * H / r ∧ |w₁₁ κ κ₁ r p| ≤ 6 * H / r ^ 2 ∧
      |w₁₂ κ₁ r p| ≤ 6 * H / r ^ 2 ∧ |w₂₂ κ κ₁ r p| ≤ 6 * H / r ^ 2 ∧
      |w₂ κ r p| ≤ 2 * H / r ^ 2 * |p.2| ∧ |w₁₂ κ₁ r p| ≤ 4 * H / r ^ 3 * |p.2| := by
  obtain ⟨b0, b1⟩ := hκ.bound (sq r p)
  have hH : 0 ≤ H := (abs_nonneg _).trans b0
  by_cases hp : r ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < r ^ 2
  · have hx : |p.1| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) hr.le
    have hy : |p.2| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) hr.le
    have hx2 : p.1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg p.2]
    have hy2 : p.2 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg p.1]
    have e2 : |w₂ κ r p| ≤ 2 * H / r ^ 2 * |p.2| := by
      rw [w₂, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < r ^ 2), abs_two]
      calc _ ≤ 2 * |p.2| / r ^ 2 * H := by gcongr
        _ = _ := by ring
    have e12 : |w₁₂ κ₁ r p| ≤ 4 * H / r ^ 3 * |p.2| := by
      rw [w₁₂, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < r ^ 4),
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      calc _ ≤ 4 * r * |p.2| / r ^ 4 * H := by gcongr
        _ = _ := by field_simp
    have diag : ∀ z : ℝ, z ^ 2 ≤ r ^ 2 →
        |2 / r ^ 2 * κ (sq r p) + 4 * z ^ 2 / r ^ 4 * κ₁ (sq r p)| ≤ 6 * H / r ^ 2 := by
      intro z hz
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / r ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ 4 * z ^ 2 / r ^ 4)]
      calc _ ≤ 2 / r ^ 2 * H + 4 * r ^ 2 / r ^ 4 * H := by gcongr
        _ = _ := by
            field_simp
            ring
    refine ⟨?_, ?_, diag _ hx2, ?_, diag _ hy2, e2, e12⟩
    · rw [w₁, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < r ^ 2), abs_two]
      calc _ ≤ 2 * r / r ^ 2 * H := by gcongr
        _ = _ := by field_simp
    · calc _ ≤ 2 * H / r ^ 2 * |p.2| := e2
        _ ≤ 2 * H / r ^ 2 * r := by gcongr
        _ = _ := by field_simp
    · calc _ ≤ 4 * H / r ^ 3 * |p.2| := e12
        _ ≤ 4 * H / r ^ 3 * r := by gcongr
        _ = 4 * H / r ^ 2 := by field_simp
        _ ≤ _ := by
            gcongr
            norm_num
  · obtain ⟨h1, h2, h3, h4, h5⟩ := cutoff_zero hκ hr hp
    simp only [h1, h2, h3, h4, h5, abs_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

end GrowingCrack
