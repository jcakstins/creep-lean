module

public import Mathlib

/-!
# The square root in the plane

The field of a crack tip contains `√r·cos(θ/2)` and `√r·sin(θ/2)`. These are the real and the
imaginary part of the square root of `x + i·y`, so that both can be differentiated off the line
`y = 0` (`root_deriv`) and their limits on the line are known (`root_sides`).
-/

@[expose] public section

open Real Set Filter Topology

namespace CrackTipNotes

/-- The square root of a point of the plane, taken as a complex number. At the distance `r` and the
angle `θ` between `-π` and `π` it is `√r·(cos(θ/2) + i·sin(θ/2))`, see `root_pol`. -/
noncomputable def root (p : ℝ × ℝ) : ℂ := (⟨p.1, p.2⟩ : ℂ) ^ ((2 : ℕ) : ℂ)⁻¹

/-- The real part of the square root, `a = √r·cos(θ/2)`. -/
noncomputable def ra (p : ℝ × ℝ) : ℝ := (root p).re

/-- The imaginary part of the square root, `b = √r·sin(θ/2)`. -/
noncomputable def rb (p : ℝ × ℝ) : ℝ := (root p).im

theorem root_sq (p : ℝ × ℝ) : ra p ^ 2 - rb p ^ 2 = p.1 ∧ 2 * (ra p * rb p) = p.2 := by
  have h : root p ^ 2 = ⟨p.1, p.2⟩ := Complex.cpow_nat_inv_pow _ two_ne_zero
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im] at h1 h2
  unfold ra rb
  exact ⟨by linarith, by linarith⟩

/-- The square of the size of the root is the distance, `a² + b² = r`. -/
theorem root_norm (p : ℝ × ℝ) : ra p ^ 2 + rb p ^ 2 = √(p.1 ^ 2 + p.2 ^ 2) := by
  obtain ⟨h1, h2⟩ := root_sq p
  symm
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← h1, ← h2]
  ring

theorem root_pos {p : ℝ × ℝ} (hp : p.2 ≠ 0) : 0 < ra p ^ 2 + rb p ^ 2 := by
  rw [root_norm]
  exact sqrt_pos.2 (by positivity)

theorem root_measurable : Measurable ra ∧ Measurable rb := by
  have h1 : Measurable fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.measurable
  have h : Measurable root := h1.pow_const _
  exact ⟨Complex.measurable_re.comp h, Complex.measurable_im.comp h⟩

/-- The derivative of the square root off the line `y = 0`. -/
theorem root_deriv {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    HasFDerivAt ra ((ra p / (2 * (ra p ^ 2 + rb p ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (rb p / (2 * (ra p ^ 2 + rb p ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
    HasFDerivAt rb ((-rb p / (2 * (ra p ^ 2 + rb p ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ
      + (ra p / (2 * (ra p ^ 2 + rb p ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hq := root_pos hp
  have hz : (⟨p.1, p.2⟩ : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hp)
  have hr : root p ^ 2 = ⟨p.1, p.2⟩ := Complex.cpow_nat_inv_pow _ two_ne_zero
  have h0 : root p ≠ 0 := fun h => by
    unfold ra rb at hq
    rw [h] at hq
    simp at hq
  have hz0 : (⟨p.1, p.2⟩ : ℂ) ≠ 0 := hr ▸ pow_ne_zero 2 h0
  have d1 := (Complex.hasStrictDerivAt_cpow_const (c := ((2 : ℕ) : ℂ)⁻¹) hz).hasDerivAt
  have e1 : ((2 : ℕ) : ℂ)⁻¹ * (⟨p.1, p.2⟩ : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹ - 1) = (2 * root p)⁻¹ := by
    rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one, show (⟨p.1, p.2⟩ : ℂ) ^ ((2 : ℕ) : ℂ)⁻¹ =
      root p from rfl, ← hr]
    push_cast
    field_simp
  rw [e1] at d1
  have d2 : HasFDerivAt (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ))
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) p :=
    Complex.equivRealProdCLM.symm.hasFDerivAt
  have d3 : HasFDerivAt root _ p :=
    HasFDerivAt.comp (g := fun z : ℂ => z ^ ((2 : ℕ) : ℂ)⁻¹) p d1.complexToReal_fderiv d2
  have ei : ∀ q : ℝ × ℝ, (2 * root p)⁻¹ * (⟨q.1, q.2⟩ : ℂ) =
      ⟨(ra p * q.1 + rb p * q.2) / (2 * (ra p ^ 2 + rb p ^ 2)),
        (ra p * q.2 - rb p * q.1) / (2 * (ra p ^ 2 + rb p ^ 2))⟩ := by
    intro q
    have h2 : (2 * root p) ≠ 0 := mul_ne_zero two_ne_zero h0
    rw [inv_mul_eq_iff_eq_mul₀ h2]
    have er : root p = ⟨ra p, rb p⟩ := rfl
    rw [er]
    apply Complex.ext <;>
    · simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
      field_simp
      ring
  constructor
  · refine (HasFDerivAt.comp p Complex.reCLM.hasFDerivAt d3).congr_fderiv
      (ContinuousLinearMap.ext fun q => (congrArg Complex.re (ei q)).trans ?_)
    simp only [smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    ring
  · refine (HasFDerivAt.comp p Complex.imCLM.hasFDerivAt d3).congr_fderiv
      (ContinuousLinearMap.ext fun q => (congrArg Complex.im (ei q)).trans ?_)
    simp only [smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    ring

/-- The derivatives of `a` and `b` along `x` and `y`. -/
theorem root_lines {p : ℝ × ℝ} (hp : p.2 ≠ 0) :
    HasDerivAt (fun s => ra (s, p.2)) (ra p / (2 * (ra p ^ 2 + rb p ^ 2))) p.1 ∧
    HasDerivAt (fun s => rb (s, p.2)) (-rb p / (2 * (ra p ^ 2 + rb p ^ 2))) p.1 ∧
    HasDerivAt (fun s => ra (p.1, s)) (rb p / (2 * (ra p ^ 2 + rb p ^ 2))) p.2 ∧
    HasDerivAt (fun s => rb (p.1, s)) (ra p / (2 * (ra p ^ 2 + rb p ^ 2))) p.2 := by
  obtain ⟨h1, h2⟩ := root_deriv hp
  have lx : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have ly : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 h1 lx).congr_deriv (by simp)
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 h2 lx).congr_deriv (by simp)
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2 h1 ly).congr_deriv (by simp)
  · exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2 h2 ly).congr_deriv (by simp)

/-- The square root on both sides of the line `y = 0`. -/
theorem root_conj {x y : ℝ} (hy : y ≠ 0) : ra (x, -y) = ra (x, y) ∧ rb (x, -y) = -rb (x, y) := by
  have h : root (x, -y) = (starRingEnd ℂ) (root (x, y)) := by
    have hz : (⟨x, y⟩ : ℂ).arg ≠ π := fun h => by
      rw [Complex.arg_eq_pi_iff] at h
      exact hy h.2
    have hc : (starRingEnd ℂ) (((2 : ℕ) : ℂ)⁻¹) = ((2 : ℕ) : ℂ)⁻¹ := by rw [map_inv₀, map_natCast]
    unfold root
    simp only
    rw [show (⟨x, -y⟩ : ℂ) = (starRingEnd ℂ) ⟨x, y⟩ from rfl, Complex.conj_cpow _ _ hz, hc]
  unfold ra rb
  rw [h]
  exact ⟨Complex.conj_re _, Complex.conj_im _⟩

/-- Towards the crack `a = √r·cos(θ/2)` goes to zero, towards the line ahead of the tip
`b = √r·sin(θ/2)` does. -/
theorem root_sides (x y : ℝ) :
    (x < 0 → |ra (x, y)| ≤ |y| / √(-x)) ∧ (0 < x → |rb (x, y)| ≤ |y| / √x) := by
  obtain ⟨h1, h2⟩ := root_sq (x, y)
  simp only at h1 h2
  have h3 : 2 * (|ra (x, y)| * |rb (x, y)|) = |y| := by
    have := congrArg abs h2
    rwa [abs_mul, abs_two, abs_mul] at this
  constructor
  · intro hx
    have hb : √(-x) ≤ |rb (x, y)| := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by nlinarith [sq_nonneg (ra (x, y))])
    have s0 := sqrt_pos.2 (neg_pos.2 hx)
    rw [le_div_iff₀ s0]
    have := mul_le_mul_of_nonneg_left hb (abs_nonneg (ra (x, y)))
    nlinarith [mul_nonneg (abs_nonneg (ra (x, y))) (abs_nonneg (rb (x, y)))]
  · intro hx
    have hb : √x ≤ |ra (x, y)| := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by nlinarith [sq_nonneg (rb (x, y))])
    have s0 := sqrt_pos.2 hx
    rw [le_div_iff₀ s0]
    have := mul_le_mul_of_nonneg_left hb (abs_nonneg (rb (x, y)))
    nlinarith [mul_nonneg (abs_nonneg (ra (x, y))) (abs_nonneg (rb (x, y)))]

/-- The shares of two squares in their sum lie between 0 and 1. -/
theorem ratio_le {a b : ℝ} (hq : 0 < a ^ 2 + b ^ 2) :
    0 ≤ b ^ 2 / (a ^ 2 + b ^ 2) ∧ b ^ 2 / (a ^ 2 + b ^ 2) ≤ 1 ∧ 0 ≤ a ^ 2 / (a ^ 2 + b ^ 2) ∧
    a ^ 2 / (a ^ 2 + b ^ 2) ≤ 1 := by
  refine ⟨by positivity, ?_, by positivity, ?_⟩ <;>
  · rw [div_le_one hq]
    nlinarith [sq_nonneg a, sq_nonneg b]

/-- The square root in polar coordinates. -/
theorem root_pol {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) :
    ra (r * cos θ, r * sin θ) = √r * cos (θ / 2) ∧
    rb (r * cos θ, r * sin θ) = √r * sin (θ / 2) := by
  have e : ∀ t : ℝ, Complex.exp (t * Complex.I) = ⟨cos t, sin t⟩ := fun t =>
    Complex.ext (Complex.exp_ofReal_mul_I_re t) (Complex.exp_ofReal_mul_I_im t)
  have hz : ((√r : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I)) ^ 2 = ⟨r * cos θ, r * sin θ⟩ := by
    rw [mul_pow, ← Complex.exp_natCast_mul, ← Complex.ofReal_pow, sq_sqrt hr.le]
    have : ((2 : ℕ) : ℂ) * (((θ / 2 : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, e]
    apply Complex.ext <;> simp
  have h : root (r * cos θ, r * sin θ) = (√r : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I) := by
    have harg : ((√r : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I)).arg = θ / 2 := by
      rw [Complex.arg_ofReal_mul (sqrt_pos.2 hr), Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith [hθ.1, hθ.2, pi_pos]
    unfold root
    simp only
    rw [← hz]
    refine Complex.pow_cpow_nat_inv (n := 2) ?_ ?_ <;>
    · rw [harg]
      push_cast
      linarith [hθ.1, hθ.2]
  rw [e] at h
  unfold ra rb
  rw [h]
  constructor <;> simp

end CrackTipNotes
