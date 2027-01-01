module

public import Mathlib

/-!
# Stress exponent of a creep law

The definition of the stress exponent, and its value for the Norton law, the exponential law and the
hyperbolic-sine law with its limits at low and at high stress.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Definition.** Stress exponent of the creep law `f` at the stress `σ`: the derivative of
the logarithm of the creep rate with respect to the logarithm of the stress. It has its meaning for
`σ > 0`. For `σ < 0` it is the value at `|σ|`, and for `σ = 0` the value at 1, because the logarithm
of Mathlib is that of `|σ|` and is 0 at 0. -/
def exponent (f : ℝ → ℝ) (σ : ℝ) : ℝ := deriv (fun x => log (f (exp x))) (log σ)

/-- **Exponent from the derivative.** At a positive stress at which the creep rate is not zero
and has the derivative `d`, the stress exponent is the stress times `d`, divided by the creep
rate. -/
theorem exponent_eq {f : ℝ → ℝ} {d σ : ℝ} (hσ : 0 < σ) (hf : HasDerivAt f d σ) (rate : f σ ≠ 0) :
    exponent f σ = σ * d / f σ := by
  have h : HasDerivAt f d (exp (log σ)) := by rwa [exp_log hσ]
  have := (h.comp (log σ) (hasDerivAt_exp (log σ))).log (by simpa [exp_log hσ] using rate)
  rw [exponent, show (fun x => log (f (exp x))) = fun x => log ((f ∘ exp) x) from rfl, this.deriv]
  simp only [Function.comp, exp_log hσ]; ring

/-- Two creep laws that agree at every positive stress have the same stress exponent there. -/
theorem exponent_congr {f g : ℝ → ℝ} (h : ∀ σ > 0, f σ = g σ) (σ : ℝ) :
    exponent f σ = exponent g σ := by
  unfold exponent; congr 1; funext x; rw [h _ (exp_pos x)]

/-- **Norton law.** The stress exponent of `A σ ^ n` is `n` at every positive stress. -/
theorem norton {A n σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) : exponent (fun s => A * s ^ n) σ = n := by
  have h := (hasDerivAt_rpow_const (p := n) (Or.inl hσ.ne')).const_mul A
  rw [exponent_eq hσ h (by positivity), rpow_sub_one hσ.ne']
  field_simp

/-- **Exponential law.** The stress exponent of `A exp (β σ)` is `β σ`. -/
theorem exponential {A β σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    exponent (fun s => A * exp (β * s)) σ = β * σ := by
  have h := (((hasDerivAt_id' σ).const_mul β).exp).const_mul A
  rw [exponent_eq hσ h (by positivity)]
  field_simp

/-- **Hyperbolic-sine law.** The stress exponent of `A (sinh (α σ)) ^ k` is `k α σ coth (α σ)`. -/
theorem hyperbolicSine {A α k σ : ℝ} (hA : 0 < A) (hα : 0 < α) (hσ : 0 < σ) :
    exponent (fun s => A * sinh (α * s) ^ k) σ = k * (α * σ) * (cosh (α * σ) / sinh (α * σ)) := by
  have hs : 0 < sinh (α * σ) := sinh_pos_iff.2 (by positivity)
  have h := ((((hasDerivAt_id' σ).const_mul α).sinh).rpow_const (p := k)
    (Or.inl hs.ne')).const_mul A
  rw [exponent_eq hσ h (by positivity), rpow_sub_one hs.ne']; field_simp

/-- **Hyperbolic-sine law at low stress.** The exponent `k x coth x` tends to `k` if the product
`x` of `α` and the stress tends to zero. -/
theorem lowStress (k : ℝ) :
    Tendsto (fun x => k * x * (cosh x / sinh x)) (𝓝[>] 0) (𝓝 k) := by
  have h : Tendsto (fun x : ℝ => x⁻¹ * (sinh x - 0)) (𝓝[≠] 0) (𝓝 1) := by
    have := (hasDerivAt_sinh 0).tendsto_slope_zero
    simpa using this
  have h1 : Tendsto (fun x : ℝ => x⁻¹ * sinh x) (𝓝[>] 0) (𝓝 1) := by
    simpa using h.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := {0}ᶜ) fun x hx => (mem_Ioi.1 hx).ne')
  have h2 : Tendsto cosh (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds
  have := (h2.div h1 one_ne_zero).const_mul k
  simp only [div_one, mul_one] at this
  refine this.congr' (eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) => ?_)
  have := (sinh_pos_iff.2 hx).ne'
  simp only [Pi.div_apply]; field_simp

/-- **Hyperbolic-sine law at high stress, exponent.** The difference between the exponent
`k x coth x` and the exponent `k x` of an exponential law tends to zero. -/
theorem highStress (k : ℝ) :
    Tendsto (fun x => k * x * (cosh x / sinh x) - k * x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x * exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hs : ∀ x : ℝ, 1 ≤ x → 1 ≤ sinh x := fun x hx =>
    hx.trans (self_le_sinh_iff.2 (by linarith))
  have h2 : Tendsto (fun x : ℝ => x * (cosh x - sinh x) / sinh x) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_atTop.2 ⟨1, fun x hx => ?_⟩)
      (eventually_atTop.2 ⟨1, fun x hx => ?_⟩) h
    · have := hs x hx
      rw [cosh_sub_sinh]; positivity
    · rw [cosh_sub_sinh]
      exact div_le_self (by positivity) (hs x hx)
  have := h2.const_mul k
  rw [mul_zero] at this
  refine this.congr' (eventually_atTop.2 ⟨1, fun x hx => ?_⟩)
  have := (zero_lt_one.trans_le (hs x hx)).ne'
  field_simp

/-- **Hyperbolic-sine law at high stress, creep rate.** The ratio of `(sinh x) ^ k` to the
exponential law `2 ^ (-k) exp (k x)` tends to one. -/
theorem highStressRate (k : ℝ) :
    Tendsto (fun x => sinh x ^ k / (2 ^ (-k) * exp (k * x))) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 - exp (-(2 * x))) atTop (𝓝 1) := by
    have : Tendsto (fun x : ℝ => exp (-(2 * x))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    simpa using this.const_sub 1
  have h2 := h.rpow_const (p := k) (Or.inl one_ne_zero)
  rw [one_rpow] at h2
  refine h2.congr' (eventually_atTop.2 ⟨1, fun x hx => ?_⟩)
  have h3 : sinh x = 2⁻¹ * exp x * (1 - exp (-(2 * x))) := by
    rw [sinh_eq, show -(2 * x) = -x + -x by ring, exp_add]
    have : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    linear_combination (exp (-x) / 2) * this
  have h4 : 0 ≤ 1 - exp (-(2 * x)) := by
    have := exp_le_one_iff.2 (show -(2 * x) ≤ 0 by linarith)
    linarith
  simp only []
  rw [h3, mul_rpow (by positivity) h4, mul_rpow (by positivity) (exp_pos _).le, ← exp_mul,
    inv_rpow two_pos.le, rpow_neg two_pos.le, mul_comm x k]
  field_simp

/-- Bounds of `coth x` from a power of the number `e`. -/
lemma coth_bounds {x a b : ℝ} (hx : 0 < x) (ha1 : 1 < a) (low : a ^ 5 < exp (10 * x))
    (high : exp (10 * x) < b ^ 5) (hb : 0 < b) :
    (b + 1) / (b - 1) < cosh x / sinh x ∧ cosh x / sinh x < (a + 1) / (a - 1) := by
  have h5 : exp (10 * x) = exp (2 * x) ^ 5 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [h5] at low high
  have l := lt_of_pow_lt_pow_left₀ 5 (exp_pos _).le low
  have u := lt_of_pow_lt_pow_left₀ 5 hb.le high
  have hs : 0 < sinh x := sinh_pos_iff.2 hx
  have h2 : exp (2 * x) = exp x * exp x := by rw [← exp_add]; congr 1; ring
  have e : cosh x / sinh x = (exp (2 * x) + 1) / (exp (2 * x) - 1) := by
    rw [div_eq_div_iff hs.ne' (by linarith), h2, cosh_eq, sinh_eq, exp_neg]
    field_simp
  rw [e]
  constructor <;> rw [div_lt_div_iff₀ (by linarith) (by linarith)] <;> nlinarith

/-- **Limits of the simpler laws.** At `α σ = 0.8` the exponent of the hyperbolic-sine law is
1.19 to 1.21 times `k`, the exponent of the power law. At `α σ = 1.2` it is 1.19 to 1.21 times
`k α σ`, the exponent of the exponential law. -/
theorem simplerLaws {A α k σ : ℝ} (hA : 0 < A) (hα : 0 < α) (hk : 0 < k) (hσ : 0 < σ) :
    (α * σ = 0.8 → 1.19 * k < exponent (fun s => A * sinh (α * s) ^ k) σ ∧
      exponent (fun s => A * sinh (α * s) ^ k) σ < 1.21 * k) ∧
    (α * σ = 1.2 → 1.19 * (k * α * σ) < exponent (fun s => A * sinh (α * s) ^ k) σ ∧
      exponent (fun s => A * sinh (α * s) ^ k) σ < 1.21 * (k * α * σ)) := by
  have l := exp_one_gt_d9
  have u := exp_one_lt_d9
  constructor <;> intro h
  · have e8 : exp (10 * 0.8) = exp 1 ^ 8 := by rw [← exp_natCast_mul]; congr 1; norm_num
    obtain ⟨h1, h2⟩ := coth_bounds (x := 0.8) (a := 4.91) (b := 5.1) (by norm_num) (by norm_num)
      (by rw [e8]; exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) l.le 8))
      (by rw [e8]; exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le u.le 8) (by norm_num))
      (by norm_num)
    rw [hyperbolicSine hA hα hσ, h]
    norm_num at h1 h2 ⊢
    constructor <;> nlinarith
  · have e12 : exp (10 * 1.2) = exp 1 ^ 12 := by rw [← exp_natCast_mul]; congr 1; norm_num
    obtain ⟨h1, h2⟩ := coth_bounds (x := 1.2) (a := 10.6) (b := 11.5) (by norm_num) (by norm_num)
      (by rw [e12]; exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) l.le 12))
      (by rw [e12]; exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le u.le 12) (by norm_num))
      (by norm_num)
    rw [hyperbolicSine hA hα hσ, show k * α * σ = k * (α * σ) by ring, h]
    norm_num at h1 h2 ⊢
    constructor <;> nlinarith

end Foundations
