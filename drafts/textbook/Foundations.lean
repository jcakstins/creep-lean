import Mathlib

/-!
# Foundations

Statements of chapter 1 of the textbook: evaluation of creep tests, dislocation creep, and the fields at
a crack tip. Laws of the material are conditions of the theorems. Their sources stand in the text.
Powers with a real exponent are those of Mathlib. A derivative that does not exist has the value 0, and
so has a division by zero. The conditions exclude these cases where the text speaks of a derivative or
of a quotient.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

namespace Foundations

/-! ## Stress exponent of a creep law -/

/-- **Definition.** Stress exponent of the creep law `f` at the stress `σ`: the derivative of
the logarithm of the creep rate with respect to the logarithm of the stress. -/
noncomputable def exponent (f : ℝ → ℝ) (σ : ℝ) : ℝ := deriv (fun x => log (f (exp x))) (log σ)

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

/-- **Hyperbolic-sine law.** The stress exponent of `A (sinh (α σ)) ^ k` is `k α σ coth (α σ)`.
-/
theorem hyperbolicSine {A α k σ : ℝ} (hA : 0 < A) (hα : 0 < α) (hσ : 0 < σ) :
    exponent (fun s => A * sinh (α * s) ^ k) σ = k * (α * σ) * (cosh (α * σ) / sinh (α * σ))
    := by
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

/-- **Hyperbolic-sine law at high stress, exponent.** The difference between the exponent `k x
coth x` and the exponent `k x` of an exponential law tends to zero. -/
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

/-- **Threshold stress.** The stress exponent of `A (σ - σ₀) ^ n` above the threshold `σ₀` is `n
σ / (σ - σ₀)`. -/
theorem threshold {A n σ₀ σ : ℝ} (hA : 0 < A) (h₀ : 0 ≤ σ₀) (hσ : σ₀ < σ) :
    exponent (fun s => A * (s - σ₀) ^ n) σ = n * σ / (σ - σ₀) := by
  have hd : 0 < σ - σ₀ := sub_pos.2 hσ
  have h := (((hasDerivAt_id' σ).sub_const σ₀).rpow_const (p := n)
    (Or.inl hd.ne')).const_mul A
  rw [exponent_eq (h₀.trans_lt hσ) h (by positivity), rpow_sub_one hd.ne']; field_simp

/-- **Stronger heat.** Heat B has at every stress the creep rate that heat A has at the stress
divided by `S`. Its stress exponent at `σ` is that of heat A at `σ / S`. -/
theorem strongerExponent (f : ℝ → ℝ) {S σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) :
    exponent (fun s => f (s / S)) σ = exponent f (σ / S) := by
  have h : (fun x => log (f (exp x / S))) = fun x => (fun y => log (f (exp y))) (x - log S) := by
    funext x; simp only [exp_sub, exp_log hS]
  have d := deriv_comp_sub_const (f := fun y => log (f (exp y))) (log S) (log σ)
  rw [exponent, h, d, exponent, log_div hσ.ne' hS.ne']

/-- **Threshold stress, heat with the strength ratio `S`.** Heat B has at the stress `σ` the
exponent of heat A at `σ / S`. If heat A has a threshold stress and `S > 1`, the stronger heat B
has the larger exponent at every stress above its own threshold. -/
theorem thresholdReversed {n σ₀ σ S : ℝ} (hn : 0 < n) (h₀ : 0 < σ₀) (hS : 1 < S)
    (hσ : S * σ₀ < σ) : n * σ / (σ - σ₀) < n * (σ / S) / (σ / S - σ₀) := by
  have hS0 : 0 < S := by linarith
  have h1 : σ₀ < σ := lt_of_le_of_lt (by nlinarith) hσ
  have hσ0 : 0 < σ := h₀.trans h1
  have h2 : 0 < σ / S - σ₀ := by rw [sub_pos, lt_div_iff₀ hS0]; linarith
  rw [div_lt_div_iff₀ (by linarith) h2]
  have h3 : σ / S < σ := div_lt_self hσ0 hS
  nlinarith [mul_pos (mul_pos hn h₀) (sub_pos.2 h3)]

/-! ## Evaluation of creep tests -/

/-- **Exponent from two tests.** -/
theorem twoTests {A n s₁ s₂ r₁ r₂ : ℝ} (hA : 0 < A) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hs : s₂ ≠ s₁)
    (e₁ : r₁ = A * s₁ ^ n) (e₂ : r₂ = A * s₂ ^ n) : n = log (r₂ / r₁) / log (s₂ / s₁) := by
  have hl : log (s₂ / s₁) ≠ 0 := by
    rw [log_div h₂.ne' h₁.ne', sub_ne_zero]
    exact fun h => hs (log_injOn_pos h₂ h₁ h)
  rw [eq_div_iff hl, e₁, e₂, mul_div_mul_left _ _ hA.ne', ← div_rpow h₂.le h₁.le,
    log_rpow (by positivity)]

/-- **Mean exponent.** If the exponent of the creep law `f` varies continuously with stress, the
formula for two tests gives its mean value over the logarithm of the stress between them. -/
theorem meanExponent {f : ℝ → ℝ} {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (r₁ : 0 < f s₁)
    (r₂ : 0 < f s₂)
    (diff : ∀ x ∈ uIcc (log s₁) (log s₂), DifferentiableAt ℝ (fun x => log (f (exp x))) x)
    (cont : ContinuousOn (fun x => exponent f (exp x)) (uIcc (log s₁) (log s₂))) :
    (∫ x in log s₁..log s₂, exponent f (exp x)) / (log s₂ - log s₁) =
      log (f s₂ / f s₁) / log (s₂ / s₁) := by
  have h : ∀ x ∈ uIcc (log s₁) (log s₂),
      HasDerivAt (fun x => log (f (exp x))) (exponent f (exp x)) x := fun x hx => by
    simpa [exponent] using (diff x hx).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h cont.intervalIntegrable, exp_log h₁,
    exp_log h₂, log_div r₂.ne' r₁.ne', log_div h₂.ne' h₁.ne']

/-- **Error of the exponent from two tests.** `X` and `Y` are the logarithms of the two measured
creep rates. They are independent and have the standard deviation `s`. The exponent, which is
their difference divided by `L = ln (σ₂ / σ₁)`, has the standard deviation `√2 s / |L|`. -/
theorem errorOfExponent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {s L : ℝ} (hs : 0 ≤ s) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (ind : IndepFun X Y μ) (vX : Var[X; μ] = s ^ 2) (vY : Var[Y; μ] = s ^ 2) :
    √(Var[fun ω => (Y ω - X ω) / L; μ]) = √2 * s / |L| := by
  have h : Var[fun ω => (Y ω - X ω) / L; μ] = 2 * s ^ 2 / L ^ 2 := by
    have e : (fun ω => (Y ω - X ω) / L) = fun ω => L⁻¹ * (Y + -X) ω := by
      funext ω; simp only [Pi.add_apply, Pi.neg_apply]; ring
    have i : IndepFun Y (-X) μ :=
      (ind.symm).comp measurable_id measurable_neg
    rw [e, variance_const_mul, i.variance_add hY hX.neg, variance_neg, vX, vY]
    ring
  rw [h, sqrt_div' _ (sq_nonneg L), sqrt_sq_eq_abs, sqrt_mul zero_le_two, sqrt_sq hs]

/-! ## Line through many tests -/

section Line

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Definition.** Mean of the numbers `v`. -/
noncomputable def mean (v : ι → ℝ) : ℝ := (∑ i, v i) / Fintype.card ι

/-- **Definition.** Sum of the squares of the distances of the numbers `x` from their mean. -/
noncomputable def squares (x : ι → ℝ) : ℝ := ∑ i, (x i - mean x) ^ 2

/-- **Definition.** Slope of the line of least squares through the points `(x i, y i)`. -/
noncomputable def slope (x y : ι → ℝ) : ℝ := (∑ i, (x i - mean x) * y i) / squares x

/-- **Definition.** Distance of the point `i` from the line of least squares. -/
noncomputable def residual (x y : ι → ℝ) (i : ι) : ℝ :=
  y i - (mean y + slope x y * (x i - mean x))

lemma sum_sub_mean [Nonempty ι] (v : ι → ℝ) : ∑ i, (v i - mean v) = 0 := by
  have hk : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mean]
  field_simp; ring

/-- Sum of the squares of the distances from the line with the slope `b` and the value `c` at the
mean of `x`. -/
lemma sum_line [Nonempty ι] (x y : ι → ℝ) (hx : squares x ≠ 0) (b c : ℝ) :
    ∑ i, (y i - (c + b * (x i - mean x))) ^ 2 =
      ∑ i, (y i - mean y) ^ 2 + Fintype.card ι * (mean y - c) ^ 2 +
        squares x * (b - slope x y) ^ 2 - squares x * slope x y ^ 2 := by
  have h1 := sum_sub_mean x
  have h2 := sum_sub_mean y
  have h3 : ∑ i, (x i - mean x) * y i = squares x * slope x y := by rw [slope]; field_simp
  have h4 : ∑ i, (x i - mean x) * (y i - mean y) = squares x * slope x y := by
    simp only [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, h3]; ring
  have e : ∀ i, (y i - (c + b * (x i - mean x))) ^ 2 = (y i - mean y) ^ 2 + (mean y - c) ^ 2 +
      b ^ 2 * (x i - mean x) ^ 2 + 2 * (mean y - c) * (y i - mean y) -
      2 * b * (mean y - c) * (x i - mean x) - 2 * b * ((x i - mean x) * (y i - mean y)) :=
    fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h4,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show ∑ i, (x i - mean x) ^ 2 = squares x from rfl]; ring

/-- **Least squares.** No line has a smaller sum of the squares of the distances than the line with
the slope `slope x y` through the point of the means. -/
theorem leastSquares [Nonempty ι] (x y : ι → ℝ) (hx : squares x ≠ 0) (a b : ℝ) :
    ∑ i, residual x y i ^ 2 ≤ ∑ i, (y i - (a + b * x i)) ^ 2 := by
  have h0 : 0 ≤ squares x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have e : ∀ i, y i - (a + b * x i) = y i - ((a + b * mean x) + b * (x i - mean x)) :=
    fun i => by ring
  simp only [residual, e]
  rw [sum_line x y hx, sum_line x y hx]
  have k0 : (0 : ℝ) ≤ Fintype.card ι := by positivity
  nlinarith [mul_nonneg h0 (sq_nonneg (b - slope x y)),
    mul_nonneg k0 (sq_nonneg (mean y - (a + b * mean x)))]

/-- Independent errors with the mean 0 and the standard deviation `s`: the sum with the factors `c`
has the mean 0, and its square has the mean `s²` times the sum of the squares of the factors. -/
lemma sum_errors [IsProbabilityMeasure μ] {e : ι → Ω → ℝ} {s : ℝ} (sq : ∀ i, MemLp (e i) 2 μ)
    (zero : ∀ i, ∫ ω, e i ω ∂μ = 0) (var : ∀ i, Var[e i; μ] = s ^ 2)
    (ind : ∀ i j, i ≠ j → IndepFun (e i) (e j) μ) (c : ι → ℝ) :
    MemLp (fun ω => ∑ i, c i * e i ω) 2 μ ∧ ∫ ω, ∑ i, c i * e i ω ∂μ = 0 ∧
      ∫ ω, (∑ i, c i * e i ω) ^ 2 ∂μ = s ^ 2 * ∑ i, c i ^ 2 := by
  have m : ∀ i, MemLp (fun ω => c i * e i ω) 2 μ := fun i => (sq i).const_mul (c i)
  have ms : MemLp (fun ω => ∑ i, c i * e i ω) 2 μ := memLp_finsetSum _ fun i _ => m i
  have z : ∫ ω, ∑ i, c i * e i ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ => (m i).integrable one_le_two]
    simp [integral_const_mul, zero]
  refine ⟨ms, z, ?_⟩
  have v := IndepFun.variance_sum (μ := μ) (s := Finset.univ) (X := fun i ω => c i * e i ω)
    (fun i _ => m i) (fun i _ j _ h => (ind i j h).comp (measurable_const_mul (c i))
      (measurable_const_mul (c j)))
  have v2 : Var[∑ i, fun ω => c i * e i ω; μ] = ∫ ω, (∑ i, c i * e i ω) ^ 2 ∂μ := by
    have h : (∑ i, fun ω => c i * e i ω) = fun ω => ∑ i, c i * e i ω := by funext ω; simp
    rw [h, variance_of_integral_eq_zero ms.aestronglyMeasurable.aemeasurable z]
  rw [← v2, v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [variance_const_mul, var i]; ring

lemma slope_error [Nonempty ι] (x e : ι → ℝ) (hx : squares x ≠ 0) (a b : ℝ) :
    slope x (fun i => a + b * x i + e i) = b + ∑ i, (x i - mean x) / squares x * e i := by
  have h1 := sum_sub_mean x
  have h2 : ∑ i, (x i - mean x) * x i = squares x := by
    have : ∀ i, (x i - mean x) ^ 2 = (x i - mean x) * x i - (x i - mean x) * mean x :=
      fun i => by ring
    rw [squares]; simp only [this]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1]; ring
  have h3 : ∀ i, (x i - mean x) * (a + b * x i + e i) =
      (x i - mean x) * a + b * ((x i - mean x) * x i) + (x i - mean x) * e i := fun i => by ring
  rw [slope]; simp only [h3]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1, h2,
    zero_mul, zero_add, add_div, mul_div_cancel_right₀ _ hx, Finset.sum_div]
  congr 1; exact Finset.sum_congr rfl fun i _ => by ring

/-- **Error of the slope.** The values `y i = a + b x i + e i` contain independent errors `e i` with
the mean 0 and the standard deviation `s`. The numbers `x i` are fixed and not all equal. Then the
slope of the line of least squares has the mean `b` and the standard deviation
`s / √(Σ (x i - mean x)²)`. -/
theorem slopeError [Nonempty ι] [IsProbabilityMeasure μ] {x : ι → ℝ} {e : ι → Ω → ℝ} {a b s : ℝ}
    (hs : 0 ≤ s) (hx : squares x ≠ 0) (sq : ∀ i, MemLp (e i) 2 μ)
    (zero : ∀ i, ∫ ω, e i ω ∂μ = 0) (var : ∀ i, Var[e i; μ] = s ^ 2)
    (ind : ∀ i j, i ≠ j → IndepFun (e i) (e j) μ) :
    ∫ ω, slope x (fun i => a + b * x i + e i ω) ∂μ = b ∧
      √(Var[fun ω => slope x (fun i => a + b * x i + e i ω); μ]) = s / √(squares x) := by
  have h0 : 0 < squares x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hx)
  obtain ⟨m, z, q⟩ := sum_errors sq zero var ind fun i => (x i - mean x) / squares x
  simp only [slope_error x _ hx]
  constructor
  · rw [integral_add (integrable_const b) (m.integrable one_le_two), z]; simp
  · rw [variance_const_add m.aestronglyMeasurable,
      variance_of_integral_eq_zero m.aestronglyMeasurable.aemeasurable z, q]
    simp only [div_pow]
    rw [← Finset.sum_div, show ∑ i, (x i - mean x) ^ 2 = squares x from rfl,
      show s ^ 2 * (squares x / squares x ^ 2) = s ^ 2 / squares x by field_simp,
      sqrt_div (sq_nonneg s), sqrt_sq hs]

/-- **Standard deviation from the residuals.** Under the conditions of `slopeError`, with `k ≠ 2`
points, the sum of the squares of the residuals divided by `k - 2` has the mean `s²`. -/
theorem residualVariance [Nonempty ι] [IsProbabilityMeasure μ] {x : ι → ℝ} {e : ι → Ω → ℝ}
    {a b s : ℝ} (hk : (Fintype.card ι : ℝ) ≠ 2) (hx : squares x ≠ 0)
    (sq : ∀ i, MemLp (e i) 2 μ) (zero : ∀ i, ∫ ω, e i ω ∂μ = 0) (var : ∀ i, Var[e i; μ] = s ^ 2)
    (ind : ∀ i j, i ≠ j → IndepFun (e i) (e j) μ) :
    ∫ ω, (∑ i, residual x (fun i => a + b * x i + e i ω) i ^ 2) / (Fintype.card ι - 2) ∂μ =
      s ^ 2 := by
  have k0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have key : ∀ ω, ∑ i, residual x (fun i => a + b * x i + e i ω) i ^ 2 =
      ∑ i, e i ω ^ 2 - Fintype.card ι * (∑ i, 1 / (Fintype.card ι : ℝ) * e i ω) ^ 2 -
        squares x * (∑ i, (x i - mean x) / squares x * e i ω) ^ 2 := by
    intro ω
    have h1 := sum_line x (fun i => a + b * x i + e i ω) hx
      (slope x fun i => a + b * x i + e i ω) (mean fun i => a + b * x i + e i ω)
    have h2 := sum_line x (fun i => a + b * x i + e i ω) hx b (a + b * mean x)
    have h3 : ∀ i, a + b * x i + e i ω - (a + b * mean x + b * (x i - mean x)) = e i ω :=
      fun i => by ring
    have h4 : mean (fun i => a + b * x i + e i ω) - (a + b * mean x) =
        ∑ i, 1 / (Fintype.card ι : ℝ) * e i ω := by
      rw [← Finset.mul_sum]; simp only [mean]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp; ring
    have h5 := slope_error x (fun i => e i ω) hx a b
    simp only [h3] at h2
    rw [h4] at h2
    have h6 : b - slope x (fun i => a + b * x i + e i ω) =
        -∑ i, (x i - mean x) / squares x * e i ω := by rw [h5]; ring
    rw [h6] at h2
    simp only [residual]; rw [h1]; linarith [h2]
  obtain ⟨m₁, _, q₁⟩ := sum_errors sq zero var ind fun _ => 1 / (Fintype.card ι : ℝ)
  obtain ⟨m₂, _, q₂⟩ := sum_errors sq zero var ind fun i => (x i - mean x) / squares x
  have q₀ : ∫ ω, ∑ i, e i ω ^ 2 ∂μ = Fintype.card ι * s ^ 2 := by
    rw [integral_finsetSum _ fun i _ => (sq i).integrable_sq]
    have : ∀ i, ∫ ω, e i ω ^ 2 ∂μ = s ^ 2 := fun i => by
      rw [← var i, variance_of_integral_eq_zero (sq i).aestronglyMeasurable.aemeasurable (zero i)]
    simp [this]
  have i₀ : Integrable (fun ω => ∑ i, e i ω ^ 2) μ :=
    integrable_finsetSum _ fun i _ => (sq i).integrable_sq
  have i₁ := m₁.integrable_sq.const_mul (Fintype.card ι : ℝ)
  have i₂ := m₂.integrable_sq.const_mul (squares x)
  rw [integral_div]; simp only [key]
  have i₃ : Integrable (fun ω => ∑ i, e i ω ^ 2 -
      Fintype.card ι * (∑ i, 1 / (Fintype.card ι : ℝ) * e i ω) ^ 2) μ := i₀.sub i₁
  rw [integral_sub i₃ i₂, integral_sub i₀ i₁, integral_const_mul, integral_const_mul, q₀,
    q₁, q₂]
  have h7 : ∑ i, ((x i - mean x) / squares x) ^ 2 = 1 / squares x := by
    simp only [div_pow]
    rw [← Finset.sum_div, show ∑ i, (x i - mean x) ^ 2 = squares x from rfl]; field_simp
  have h8 : ∑ _i : ι, (1 / (Fintype.card ι : ℝ)) ^ 2 = 1 / (Fintype.card ι : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  rw [h7, h8, div_eq_iff (sub_ne_zero.2 hk)]; field_simp; ring

end Line

/-! ## Temperature -/

/-- **Definition.** Apparent activation energy of the creep rate `f`, a function of the absolute
temperature at constant stress: minus `R` times the derivative of its logarithm with respect to
the reciprocal temperature. `R` is the gas constant. -/
noncomputable def energy (R : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  -R * deriv (fun u => log (f u⁻¹)) T⁻¹

/-- **Two forms of the activation energy.** -/
theorem energy_eq {R T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (diff : DifferentiableAt ℝ (fun t => log (f t)) T) :
    energy R f T = R * T ^ 2 * deriv (fun t => log (f t)) T := by
  have h : HasDerivAt (fun t => log (f t)) (deriv (fun t => log (f t)) T) (T⁻¹)⁻¹ := by
    rw [inv_inv]; exact diff.hasDerivAt
  have := h.comp T⁻¹ (hasDerivAt_inv (inv_ne_zero hT.ne'))
  rw [energy, show (fun u => log (f u⁻¹)) = (fun t => log (f t)) ∘ fun u => u⁻¹ from rfl,
    this.deriv]
  field_simp

/-- **Arrhenius law.** The apparent activation energy of `B exp (-Q / (R T))` is `Q`. -/
theorem arrhenius {B Q R T : ℝ} (hB : 0 < B) (hR : 0 < R) :
    energy R (fun T => B * exp (-(Q / (R * T)))) T = Q := by
  have h : (fun u : ℝ => log (B * exp (-(Q / (R * u⁻¹))))) = fun u => log B + -(Q / R) * u := by
    funext u
    rw [log_mul hB.ne' (exp_pos _).ne', log_exp, ← div_div, div_inv_eq_mul]; ring
  rw [energy, h, deriv_const_add, deriv_const_mul_field, deriv_id'']
  field_simp

/-- **Activation energy from two temperatures.** -/
theorem twoTemperatures {B Q R T₁ T₂ r₁ r₂ : ℝ} (hB : 0 < B) (hR : 0 < R) (h₁ : 0 < T₁)
    (h₂ : 0 < T₂) (hT : T₂ ≠ T₁) (e₁ : r₁ = B * exp (-(Q / (R * T₁))))
    (e₂ : r₂ = B * exp (-(Q / (R * T₂)))) : Q = R * log (r₂ / r₁) / (1 / T₁ - 1 / T₂) := by
  have hd : 1 / T₁ - 1 / T₂ ≠ 0 := by
    rw [sub_ne_zero]; intro h; exact hT (by field_simp at h; exact h)
  rw [eq_div_iff hd, e₁, e₂, mul_div_mul_left _ _ hB.ne', ← exp_sub, log_exp]
  field_simp; ring

/-- **Increase of the temperature for a given factor.** If the creep rate at `T₂` is `F` times
that at `T₁`, the increase of the temperature is `T₁ x / (1 - x)` with `x = R T₁ ln F / Q`. -/
theorem temperatureForFactor {B Q R T₁ T₂ F : ℝ} (hB : 0 < B) (hQ : 0 < Q) (hR : 0 < R)
    (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    (h : B * exp (-(Q / (R * T₂))) = F * (B * exp (-(Q / (R * T₁))))) :
    T₂ - T₁ = T₁ * (R * T₁ * log F / Q) / (1 - R * T₁ * log F / Q) := by
  have hF : F = exp (Q / (R * T₁) - Q / (R * T₂)) := by
    have e := (exp_pos (-(Q / (R * T₁)))).ne'
    have : F = exp (-(Q / (R * T₂))) / exp (-(Q / (R * T₁))) := by
      rw [eq_div_iff e]; apply mul_left_cancel₀ hB.ne'; linarith
    rw [this, ← exp_sub]; congr 1; ring
  have hx : R * T₁ * log F / Q = 1 - T₁ / T₂ := by rw [hF, log_exp]; field_simp
  have h12 : T₁ / T₂ ≠ 0 := (div_pos h₁ h₂).ne'
  rw [hx, sub_sub_cancel, eq_div_iff h12]; field_simp

/-! ## Time to rupture -/

/-- **Product of creep rate and life.** -/
theorem strainProduct {C m r t : ℝ} (hr : 0 < r) (mg : t = C * r ^ (-m)) :
    r * t = C * r ^ (1 - m) := by
  rw [mg, sub_eq_add_neg, rpow_add hr, rpow_one]; ring

/-- For `m < 1` the product of creep rate and life increases with the creep rate. -/
theorem strainProductIncreases {C m r₁ r₂ : ℝ} (hC : 0 < C) (hm : m < 1) (h₁ : 0 < r₁)
    (h : r₁ < r₂) : C * r₁ ^ (1 - m) < C * r₂ ^ (1 - m) :=
  mul_lt_mul_of_pos_left (rpow_lt_rpow h₁.le h (by linarith)) hC

/-- **Exponent of the life.** -/
theorem life {A C m n σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    C * (A * σ ^ n) ^ (-m) = C * A ^ (-m) * σ ^ (-(n * m)) := by
  rw [mul_rpow hA.le (by positivity), ← rpow_mul hσ.le]; ring_nf

/-- **Error of the life.** If the true stress is `1 + δ` times the assumed stress, the life is
`(1 + δ) ^ (-n m)` times the life for the assumed stress. -/
theorem lifeRatio {A C m n σ δ : ℝ} (hA : 0 < A) (hC : 0 < C) (hσ : 0 < σ) (hδ : -1 < δ) :
    C * (A * (σ * (1 + δ)) ^ n) ^ (-m) / (C * (A * σ ^ n) ^ (-m)) = (1 + δ) ^ (-(n * m)) := by
  have h : 0 < 1 + δ := by linarith
  rw [life hA (by positivity), life hA hσ, mul_rpow hσ.le h.le]
  field_simp

/-- **Small error.** The derivative of `(1 + δ) ^ (-N)` at `δ = 0` is `-N`. -/
theorem lifeSlope (N : ℝ) : HasDerivAt (fun δ : ℝ => (1 + δ) ^ (-N)) (-N) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := -N) (Or.inl (by simp))
  simpa using h

/-- **Linear rule.** For `N ≥ 0` the life is not shorter than the linear rule `1 - N δ` states.
-/
theorem lifeBound {N δ : ℝ} (hN : 0 ≤ N) (hδ : -1 < δ) : 1 - N * δ ≤ (1 + δ) ^ (-N) := by
  have h : 0 < 1 + δ := by linarith
  have h1 : log (1 + δ) ≤ δ := by linarith [log_le_sub_one_of_pos h]
  rw [rpow_def_of_pos h]
  have := add_one_le_exp (log (1 + δ) * -N)
  nlinarith [mul_le_mul_of_nonneg_left h1 hN]

/-! ## Dislocation creep -/

/-- **Creep by moving dislocations.** Creep rate `r`, density `ρ` and velocity `v` are functions
of the stress. With the relation of Orowan, the density from the elastic interaction and a
velocity proportional to the power `m` of the stress, the creep rate is proportional to the
power `m + 2`. -/
theorem dislocations {b G M m α : ℝ} {r ρ v : ℝ → ℝ} (hb : 0 < b) (hG : 0 < G) (hα : 0 < α)
    (density₀ : ∀ σ > 0, 0 ≤ ρ σ) (orowan : ∀ σ > 0, r σ = ρ σ * b * v σ)
    (density : ∀ σ > 0, σ = α * G * b * √(ρ σ)) (velocity : ∀ σ > 0, v σ = M * b * σ ^ m) :
    ∀ σ > 0, r σ = M / (α ^ 2 * G ^ 2) * σ ^ (m + 2) := by
  intro σ hσ
  have h1 : ρ σ = σ ^ 2 / (α ^ 2 * G ^ 2 * b ^ 2) := by
    rw [eq_div_iff (by positivity)]
    have h := congrArg (· ^ 2) (density σ hσ)
    simp only [mul_pow, sq_sqrt (density₀ σ hσ)] at h
    rw [h]; ring
  rw [orowan σ hσ, h1, velocity σ hσ, rpow_add hσ, rpow_two]
  field_simp

/-- The exponent of the creep rate of `dislocations` is `m + 2`. -/
theorem dislocationExponent {b G M m α : ℝ} {r ρ v : ℝ → ℝ} (hb : 0 < b) (hG : 0 < G)
    (hα : 0 < α)
    (hM : 0 < M) (density₀ : ∀ σ > 0, 0 ≤ ρ σ) (orowan : ∀ σ > 0, r σ = ρ σ * b * v σ)
    (density : ∀ σ > 0, σ = α * G * b * √(ρ σ)) (velocity : ∀ σ > 0, v σ = M * b * σ ^ m) :
    ∀ σ > 0, exponent r σ = m + 2 := by
  intro σ hσ
  rw [exponent_congr (dislocations hb hG hα density₀ orowan density velocity) σ]
  exact norton (by positivity) hσ

/-- **Natural creep law.** For a velocity proportional to the stress the creep rate is `M / (α²
G²) σ³`, and the stress exponent is 3. -/
theorem cubic {b G M α : ℝ} {r ρ v : ℝ → ℝ} (hb : 0 < b) (hG : 0 < G) (hα : 0 < α) (hM : 0 < M)
    (density₀ : ∀ σ > 0, 0 ≤ ρ σ) (orowan : ∀ σ > 0, r σ = ρ σ * b * v σ)
    (density : ∀ σ > 0, σ = α * G * b * √(ρ σ)) (velocity : ∀ σ > 0, v σ = M * b * σ) :
    ∀ σ > 0, r σ = M / (α ^ 2 * G ^ 2) * σ ^ 3 ∧ exponent r σ = 3 := by
  intro σ hσ
  have vel : ∀ σ > 0, v σ = M * b * σ ^ (1 : ℝ) := by simpa using velocity
  constructor
  · rw [dislocations hb hG hα density₀ orowan density vel σ hσ, show (1 : ℝ) + 2 = (3 : ℕ) by norm_num,
      rpow_natCast]
  · rw [dislocationExponent hb hG hα hM density₀ orowan density vel σ hσ]; norm_num

/-- For a velocity proportional to the square of the stress the stress exponent is 4. -/
theorem quartic {b G M α : ℝ} {r ρ v : ℝ → ℝ} (hb : 0 < b) (hG : 0 < G) (hα : 0 < α)
    (hM : 0 < M)
    (density₀ : ∀ σ > 0, 0 ≤ ρ σ) (orowan : ∀ σ > 0, r σ = ρ σ * b * v σ)
    (density : ∀ σ > 0, σ = α * G * b * √(ρ σ)) (velocity : ∀ σ > 0, v σ = M * b * σ ^ 2) :
    ∀ σ > 0, exponent r σ = 4 := by
  intro σ hσ
  have vel : ∀ σ > 0, v σ = M * b * σ ^ (2 : ℝ) := by simpa using velocity
  rw [dislocationExponent hb hG hα hM density₀ orowan density vel σ hσ]; norm_num

/-! ## Pipe under internal pressure -/

/-- **Hoop stress.** The pressure `p` acts on the inner surface of the upper half of a pipe with
the inner diameter `d`. Its upward part, summed over the half circle, is balanced by the mean
hoop stress `σ` in two cut surfaces of the width `w`. -/
theorem hoopStress {d p w σ : ℝ} (hw : 0 < w)
    (balance : 2 * w * σ = ∫ θ in (0 : ℝ)..π, p * sin θ * (d / 2)) : σ = p * d / (2 * w) := by
  rw [show (fun θ => p * sin θ * (d / 2)) = fun θ => (p * d / 2) * sin θ by funext θ; ring,
    intervalIntegral.integral_const_mul, integral_sin] at balance
  simp only [cos_zero, cos_pi] at balance
  rw [eq_div_iff (by positivity)]; linarith

/-- **Thinner wall.** With the creep rate `A σ ^ n`, a wall of the thickness `w'` in the place
of `w` changes the creep rate by the factor `(w / w') ^ n`. -/
theorem thinnerWall {A d n p w w' : ℝ} (hA : 0 < A) (hd : 0 < d) (hp : 0 < p) (hw : 0 < w)
    (hw' : 0 < w') :
    A * (p * d / (2 * w')) ^ n / (A * (p * d / (2 * w)) ^ n) = (w / w') ^ n := by
  rw [mul_div_mul_left _ _ hA.ne', ← div_rpow (by positivity) (by positivity)]
  congr 1; field_simp

/-! ## Crack tip parameter of steady creep -/

/-- **Load and displacement rate.** A body is described by linear equations of equilibrium
(`eq`, the load is the number `P` times the pattern `f`), linear relations between velocities
and strain rates (`kin`), a creep law `g` that multiplies the strain rate by `c ^ n` if the
stress is multiplied by `c > 0`, and the displacement rate `out` of the points of loading. If
there is a solution for the load 1, and if all solutions for a load `P` have the same
displacement rate `w P`, then `w P = w 1 * P ^ n`. -/
theorem displacementRate {S V D F : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup V]
    [Module ℝ V]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup F] [Module ℝ F] (eq : S →ₗ[ℝ] F) (f : F)
    (kin : V →ₗ[ℝ] D) (g : S → D) (out : V →ₗ[ℝ] ℝ) {n : ℝ} {w : ℝ → ℝ}
    (law : ∀ c : ℝ, 0 < c → ∀ s, g (c • s) = c ^ n • g s)
    (exists_one : ∃ s v, eq s = f ∧ kin v = g s)
    (unique : ∀ P > 0, ∀ s v, eq s = P • f → kin v = g s → out v = w P) :
    ∀ P > 0, w P = w 1 * P ^ n := by
  intro P hP
  obtain ⟨s, v, hs, hv⟩ := exists_one
  have h1 : out v = w 1 := unique 1 one_pos s v (by rw [hs, one_smul]) hv
  have h2 : out (P ^ n • v) = w P :=
    unique P hP (P • s) (P ^ n • v) (by rw [map_smul, hs]) (by rw [map_smul, hv, law P hP])
  rw [← h2, map_smul, h1, smul_eq_mul, mul_comm]

/-- **Creep power.** If the displacement rate is `c P ^ n`, the area between the load axis and
its curve is the load times the displacement rate, divided by `n + 1`. -/
theorem creepPower {c n P : ℝ} (hn : -1 < n) (hP : 0 < P) :
    ∫ x in (0 : ℝ)..P, c * x ^ n = P * (c * P ^ n) / (n + 1) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hn),
    zero_rpow (by linarith), rpow_add_one hP.ne']
  ring

/-- **C\* from the displacement rate.** The displacement rate is `c a * P ^ n`, where the
compliance `c` depends on the crack length `a`. The derivative of the creep power with respect
to the crack length at constant load, divided by the thickness `B`, is `P / ((n + 1) B)` times
the derivative `u'` of the displacement rate. -/
theorem cStar {c : ℝ → ℝ} {a B n P u' : ℝ} (hn : -1 < n) (hP : 0 < P)
    (rate : HasDerivAt (fun a => c a * P ^ n) u' a) :
    HasDerivAt (fun a => (∫ x in (0 : ℝ)..P, c a * x ^ n) / B) (P / ((n + 1) * B) * u') a := by
  have h : (fun a => (∫ x in (0 : ℝ)..P, c a * x ^ n) / B) =
      fun a => P / ((n + 1) * B) * (c a * P ^ n) := by
    funext a; rw [creepPower hn hP, div_div]; ring
  rw [h]; exact rate.const_mul _

/-- **C\* and the load.** With the compliance derivative `c'`, a reference stress `κ P` and the
creep law `A σ ^ n`, `C*` is the reference stress times its creep rate times a length that does
not depend on the load. -/
theorem referenceLength {A B c' κ n P : ℝ} (hA : 0 < A) (hκ : 0 < κ) (hP : 0 < P) :
    P / ((n + 1) * B) * (c' * P ^ n) =
      (κ * P) * (A * (κ * P) ^ n) * (c' / ((n + 1) * B * A * κ ^ (n + 1))) := by
  rw [mul_rpow hκ.le hP.le, rpow_add_one hκ.ne']
  field_simp

/-- A load that is higher by the factor `q` multiplies `C*` by `q ^ (n + 1)`. -/
theorem higherLoad {B c' n P q : ℝ} (hq : 0 < q) (hP : 0 < P) :
    (q * P) / ((n + 1) * B) * (c' * (q * P) ^ n) =
      q ^ (n + 1) * (P / ((n + 1) * B) * (c' * P ^ n)) := by
  rw [mul_rpow hq.le hP.le, rpow_add_one hq.ne']; ring

/-! ## Creep law for a general state of stress -/

/-- **Definition.** Deviatoric stress: the stress without its mean normal part. -/
noncomputable def deviator (s : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  s - (s.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- **Definition.** Equivalent stress of von Mises. -/
noncomputable def mises (s : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  √(3 / 2 * ∑ i, ∑ j, deviator s i j ^ 2)

/-- **Definition.** Creep rate for a general state of stress. -/
noncomputable def creepRate (A n : ℝ) (s : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ
    :=
  (3 / 2 * A * mises s ^ (n - 1)) • deviator s

lemma deviator_smul (c : ℝ) (s : Matrix (Fin 3) (Fin 3) ℝ) :
    deviator (c • s) = c • deviator s := by
  simp only [deviator, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul]
  congr 2; ring

lemma mises_smul {c : ℝ} (hc : 0 ≤ c) (s : Matrix (Fin 3) (Fin 3) ℝ) :
    mises (c • s) = c * mises s := by
  have h : 3 / 2 * ∑ i, ∑ j, deviator (c • s) i j ^ 2 =
      c ^ 2 * (3 / 2 * ∑ i, ∑ j, deviator s i j ^ 2) := by
    rw [deviator_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [mises, h, sqrt_mul (sq_nonneg c), sqrt_sq hc, mises]

/-- **Power of the creep law.** If every component of the stress is multiplied by `c > 0`, every
component of the creep rate is multiplied by `c ^ n`. -/
theorem creepRate_smul (A n : ℝ) {c : ℝ} (hc : 0 < c) (s : Matrix (Fin 3) (Fin 3) ℝ) :
    creepRate A n (c • s) = c ^ n • creepRate A n s := by
  rw [creepRate, creepRate, mises_smul hc.le, deviator_smul, smul_smul, smul_smul,
    mul_rpow hc.le (by exact sqrt_nonneg _)]
  congr 1
  rw [rpow_sub_one hc.ne']; field_simp

/-- **Tensile test.** In tension with the stress `σ > 0` the law gives the Norton law `A σ ^ n`.
-/
theorem creepRate_tension (A n : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    creepRate A n !![σ, 0, 0; 0, 0, 0; 0, 0, 0] 0 0 = A * σ ^ n := by
  have hm : mises !![σ, 0, 0; 0, 0, 0; 0, 0, 0] = σ := by
    rw [mises, sqrt_eq_iff_mul_self_eq_of_pos hσ]
    simp [deviator, Fin.sum_univ_three, Matrix.trace_fin_three]; ring
  rw [creepRate, hm]
  simp [deviator, Matrix.trace_fin_three]
  rw [rpow_sub_one hσ.ne']; field_simp; ring

/-- **Density of the creep power.** For `0 < τ`, the stress `τ ^ (1 / n) s` belongs to the
strain rate `τ` times that of `s`. The work of the stress on the strain rate, added up while the
strain rate grows in proportion from zero to that of `s`, is `n / (n + 1)` times the product of
stress and creep rate. -/
theorem powerDensity (A : ℝ) {n : ℝ} (hn : 0 < n) (s : Matrix (Fin 3) (Fin 3) ℝ) :
    (∀ τ : ℝ, 0 < τ → creepRate A n (τ ^ (1 / n) • s) = τ • creepRate A n s) ∧
    ∫ τ in (0 : ℝ)..1, ∑ i, ∑ j, (τ ^ (1 / n) • s) i j * creepRate A n s i j =
      n / (n + 1) * ∑ i, ∑ j, s i j * creepRate A n s i j := by
  constructor
  · intro τ hτ
    rw [creepRate_smul A n (by positivity), ← rpow_mul hτ.le, one_div_mul_cancel hn.ne', rpow_one]
  · have h : ∀ τ : ℝ, ∑ i, ∑ j, (τ ^ (1 / n) • s) i j * creepRate A n s i j =
        τ ^ (1 / n) * ∑ i, ∑ j, s i j * creepRate A n s i j := fun τ => by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    simp_rw [h]
    have h1 : (0 : ℝ) < 1 / n := by positivity
    rw [intervalIntegral.integral_mul_const, integral_rpow (Or.inl (by linarith)),
      zero_rpow (by linarith), one_rpow]
    field_simp; ring

/-! ## Integral along a path -/

/-- **Definition.** Derivative of the function `f` of the coordinates with respect to `x`. -/
noncomputable def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- **Definition.** Derivative of the function `f` of the coordinates with respect to `y`. -/
noncomputable def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

lemma contDiffOn_dir {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (e : ℝ × ℝ) : ContDiffOn ℝ 1 (fun p => fderiv ℝ f p e) U :=
  (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

lemma mixed {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {p : ℝ × ℝ} (hp : p ∈ U) : dy (dx f) p = dx (dy f) p := by
  have h := hf.contDiffAt (hU.mem_nhds hp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : ∀ a b : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ f p a) p b = fderiv ℝ (fderiv ℝ f) p b a := by
    intro a b
    rw [fderiv_clm_apply hd (differentiableAt_const a)]
    simp
  unfold dx dy
  rw [e, e]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

/-- **Density and stress.** The density is the same function `w` of the strain rates `e₁`, `e₂` in
the directions `x`, `y` and of the shear rate `e₃` at every position. At the strain rates of the
point `p` its derivatives are the stresses `s₁`, `s₂` and twice the shear stress `s₃`. Then the
derivative of the density with respect to `x` is the stress times the derivative of the strain
rate. -/
theorem densityAndStress {w : ℝ × ℝ × ℝ → ℝ} {e₁ e₂ e₃ : ℝ × ℝ → ℝ} {s₁ s₂ s₃ : ℝ} {p : ℝ × ℝ}
    (stress : HasFDerivAt w (s₁ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      s₂ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (2 * s₃) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (e₁ p, e₂ p, e₃ p))
    (h₁ : DifferentiableAt ℝ e₁ p) (h₂ : DifferentiableAt ℝ e₂ p)
    (h₃ : DifferentiableAt ℝ e₃ p) :
    dx (fun q => w (e₁ q, e₂ q, e₃ q)) p = s₁ * dx e₁ p + s₂ * dx e₂ p + 2 * (s₃ * dx e₃ p) := by
  have h := HasFDerivAt.comp p stress
    (h₁.hasFDerivAt.prodMk (h₂.hasFDerivAt.prodMk h₃.hasFDerivAt))
  rw [dx, show (fun q => w (e₁ q, e₂ q, e₃ q)) = w ∘ fun q => (e₁ q, e₂ q, e₃ q) from rfl, h.fderiv]
  simp [dx]; ring

/-- **Integral around a rectangle.** In an open region `U` the stress components `s`, the
velocities `u₁` in the direction `x` and `u₂` in the direction `y` and the density `W` are
smooth. The stress is in equilibrium without forces in the volume. The derivative of `W` with
respect to `x` is the stress times the derivative of the strain rate. Then the integral of `C*`
around every rectangle in `U` is zero: the contributions of the right and the upper side cancel
those of the left and the lower side. -/
theorem rectangle {U : Set (ℝ × ℝ)} (hU : IsOpen U) {s₁₁ s₁₂ s₂₂ u₁ u₂ W : ℝ × ℝ → ℝ}
    (h₁₁ : ContDiffOn ℝ 1 s₁₁ U) (h₁₂ : ContDiffOn ℝ 1 s₁₂ U) (h₂₂ : ContDiffOn ℝ 1 s₂₂ U)
    (h₁ : ContDiffOn ℝ 2 u₁ U) (h₂ : ContDiffOn ℝ 2 u₂ U) (hW : ContDiffOn ℝ 1 W U)
    (equilibrium : ∀ p ∈ U, dx s₁₁ p + dy s₁₂ p = 0 ∧ dx s₁₂ p + dy s₂₂ p = 0)
    (law : ∀ p ∈ U, dx W p = s₁₁ p * dx (dx u₁) p + s₂₂ p * dx (dy u₂) p +
      2 * (s₁₂ p * dx (fun p => (dy u₁ p + dx u₂ p) / 2) p))
    {a₁ b₁ a₂ b₂ : ℝ} (inside : uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U) :
    (∫ y in a₂..b₂, (W (b₁, y) - (s₁₁ (b₁, y) * dx u₁ (b₁, y) + s₁₂ (b₁, y) * dx u₂ (b₁, y)))) -
      (∫ x in a₁..b₁, (s₁₂ (x, b₂) * dx u₁ (x, b₂) + s₂₂ (x, b₂) * dx u₂ (x, b₂))) -
      (∫ y in a₂..b₂, (W (a₁, y) - (s₁₁ (a₁, y) * dx u₁ (a₁, y) + s₁₂ (a₁, y) * dx u₂ (a₁, y))))
      +
      (∫ x in a₁..b₁, (s₁₂ (x, a₂) * dx u₁ (x, a₂) + s₂₂ (x, a₂) * dx u₂ (x, a₂))) = 0 := by
  have v₁ : ContDiffOn ℝ 1 (dx u₁) U := contDiffOn_dir hU h₁ _
  have v₂ : ContDiffOn ℝ 1 (dx u₂) U := contDiffOn_dir hU h₂ _
  have w₁ : ContDiffOn ℝ 1 (dy u₁) U := contDiffOn_dir hU h₁ _
  have at' : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f U → ∀ p ∈ U, DifferentiableAt ℝ f p :=
    fun hf p hp => (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  let f : ℝ × ℝ → ℝ := fun p => W p - (s₁₁ p * dx u₁ p + s₁₂ p * dx u₂ p)
  let g : ℝ × ℝ → ℝ := fun p => -(s₁₂ p * dx u₁ p + s₂₂ p * dx u₂ p)
  have hf : ContDiffOn ℝ 1 f U := hW.sub ((h₁₁.mul v₁).add (h₁₂.mul v₂))
  have hg : ContDiffOn ℝ 1 g U := ((h₁₂.mul v₁).add (h₂₂.mul v₂)).neg
  have zero : ∀ p ∈ U, fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = 0 := by
    intro p hp
    have d : ∀ e, fderiv ℝ f p e = fderiv ℝ W p e -
        (s₁₁ p * fderiv ℝ (dx u₁) p e + dx u₁ p * fderiv ℝ s₁₁ p e +
          (s₁₂ p * fderiv ℝ (dx u₂) p e + dx u₂ p * fderiv ℝ s₁₂ p e)) := by
      intro e
      have := (((at' hW p hp).hasFDerivAt).sub
        (((at' h₁₁ p hp).hasFDerivAt.mul (at' v₁ p hp).hasFDerivAt).add
          ((at' h₁₂ p hp).hasFDerivAt.mul (at' v₂ p hp).hasFDerivAt))).fderiv
      rw [show f = W - (s₁₁ * dx u₁ + s₁₂ * dx u₂) from rfl, this]
      simp
    have d' : ∀ e, fderiv ℝ g p e =
        -(s₁₂ p * fderiv ℝ (dx u₁) p e + dx u₁ p * fderiv ℝ s₁₂ p e +
          (s₂₂ p * fderiv ℝ (dx u₂) p e + dx u₂ p * fderiv ℝ s₂₂ p e)) := by
      intro e
      have := ((((at' h₁₂ p hp).hasFDerivAt.mul (at' v₁ p hp).hasFDerivAt).add
          ((at' h₂₂ p hp).hasFDerivAt.mul (at' v₂ p hp).hasFDerivAt)).neg).fderiv
      rw [show g = -(s₁₂ * dx u₁ + s₂₂ * dx u₂) from rfl, this]
      simp
    have sym₁ := mixed hU h₁ hp
    have sym₂ := mixed hU h₂ hp
    have half : dx (fun p => (dy u₁ p + dx u₂ p) / 2) p = (dx (dy u₁) p + dx (dx u₂) p) / 2 := by
      have := (((at' w₁ p hp).hasFDerivAt.add (at' v₂ p hp).hasFDerivAt).mul_const (2⁻¹ : ℝ)).fderiv
      have e : (fun p => (dy u₁ p + dx u₂ p) / 2) = fun y => (dy u₁ + dx u₂) y * 2⁻¹ := by
        funext q; simp [div_eq_mul_inv]
      rw [e, show ∀ h q, dx h q = fderiv ℝ h q (1, 0) from fun _ _ => rfl, this]
      simp [dx]; ring
    have l := law p hp
    obtain ⟨e₁, e₂⟩ := equilibrium p hp
    rw [half] at l
    rw [d, d']
    unfold dx dy at *
    linear_combination l - (fderiv ℝ u₁ p (1, 0)) * e₁ - (fderiv ℝ u₂ p (1, 0)) * e₂ -
      s₁₂ p * sym₁ - s₂₂ p * sym₂
  have sub : Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Ioo (min a₂ b₂) (max a₂ b₂) ⊆ U :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans inside
  have key := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) a₁ a₂ b₁ b₂
    (hf.continuousOn.mono inside) (hg.continuousOn.mono inside)
    (fun p hp => (at' hf p (sub hp)).hasFDerivAt) (fun p hp => (at' hg p (sub hp)).hasFDerivAt)
    (integrableOn_zero.congr_fun (fun p hp => (zero p (inside hp)).symm)
      (measurableSet_uIcc.prod measurableSet_uIcc))
  have left : ∫ x in a₁..b₁, ∫ y in a₂..b₂,
      fderiv ℝ f (x, y) (1, 0) + fderiv ℝ g (x, y) (0, 1) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro x hx
    simp only
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro y hy
    exact zero (x, y) (inside ⟨hx, hy⟩)
  rw [left] at key
  simp only [f, g, intervalIntegral.integral_neg] at key
  linarith

/-! ## Stationary crack -/

/-- **Exponent of the field at a stationary tip.** `F r` is the integral over the angle of the
integrand of `C*` on the circle of the radius `r`. If `r F r` has the same value `C` on all
small circles, and if `r ^ ((n + 1) p) F r` tends to a number `I` that is not zero, then `p = 1
/ (n + 1)`. -/
theorem stationaryExponent {C I n p : ℝ} {F : ℝ → ℝ} (hn : 0 < n) (hC : C ≠ 0) (hI : I ≠ 0)
    (path : ∀ᶠ r in 𝓝[>] (0 : ℝ), C = r * F r)
    (order : Tendsto (fun r => r ^ ((n + 1) * p) * F r) (𝓝[>] 0) (𝓝 I)) : p = 1 / (n + 1) := by
  have key : Tendsto (fun r => C * r ^ ((n + 1) * p - 1)) (𝓝[>] 0) (𝓝 I) := by
    refine order.congr' ?_
    filter_upwards [path, self_mem_nhdsWithin] with r h (hr : 0 < r)
    rw [h, rpow_sub_one hr.ne']; field_simp
  rw [eq_div_iff (by linarith), mul_comm]
  rcases lt_trichotomy ((n + 1) * p - 1) 0 with h | h | h
  · exfalso
    have h1 : Tendsto (fun r => C⁻¹ * (C * r ^ ((n + 1) * p - 1))) (𝓝[>] 0) (𝓝 (C⁻¹ * I)) :=
      key.const_mul _
    have h2 : Tendsto (fun r : ℝ => r ^ ((n + 1) * p - 1)) (𝓝[>] 0) (𝓝 (C⁻¹ * I)) := by
      refine h1.congr fun r => ?_
      field_simp
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_neg_nhdsGT_zero h) _ h2
  · linarith
  · exfalso
    have h1 : Tendsto (fun r : ℝ => r ^ ((n + 1) * p - 1)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuousAt_rpow_const 0 ((n + 1) * p - 1) (Or.inr h.le)).tendsto
      rw [zero_rpow h.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := h1.const_mul C
    rw [mul_zero] at h2
    exact hI (tendsto_nhds_unique key h2)

/-- **Product of stress and creep rate.** If the stress is `h r ^ (-p)`, the creep rate `g r ^
(-n p)` and `p = 1 / (n + 1)`, their product is `h g / r`. -/
theorem productOfPowers {g h n p r : ℝ} (hn : 0 < n) (hr : 0 < r) (hp : p = 1 / (n + 1)) :
    h * r ^ (-p) * (g * r ^ (-(n * p))) = h * g / r := by
  have e : -p + -(n * p) = -1 := by rw [hp]; field_simp; ring
  rw [show h * r ^ (-p) * (g * r ^ (-(n * p))) = h * g * (r ^ (-p) * r ^ (-(n * p))) by ring,
    ← rpow_add hr, e, rpow_neg_one]; rfl

/-- **Stress from the product.** If stress `s` and creep rate `A s ^ n` have the product `c /
r`, the stress is `(c / (A r)) ^ (1 / (n + 1))`. -/
theorem stationaryStress {A c n r s : ℝ} (hA : 0 < A) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (product : s * (A * s ^ n) = c / r) : s = (c / (A * r)) ^ (1 / (n + 1)) := by
  have h : s ^ (n + 1) = c / (A * r) := by
    rw [rpow_add_one hs.ne', eq_div_iff (by positivity)]
    rw [eq_div_iff hr.ne'] at product; linarith
  rw [← h, ← rpow_mul hs.le, mul_one_div_cancel (by linarith), rpow_one]

/-- **Distance and stress.** If the stress is `h r ^ (-p)` and the distance is divided by `q`,
the stress is multiplied by `q ^ p`. -/
theorem nearer {h p q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    h * (r / q) ^ (-p) = q ^ p * (h * r ^ (-p)) := by
  rw [div_rpow hr.le hq.le, rpow_neg hq.le]; field_simp

/-- **Creep power inside a circle.** The function `r ^ (1 - (n + 1) p)` is integrable between 0
and `R` if and only if `(n + 1) p < 2`. -/
theorem finitePower {n p R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => r ^ (1 - (n + 1) * p)) (Ioo 0 R) ↔ (n + 1) * p < 2 := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR]; constructor <;> intro h <;> linarith

/-- For `p = 1 / (n + 1)` the creep power is finite for every `n > 0`, for `p = 1 / (n - 1)` and
`n > 1` if and only if `n > 3`. -/
theorem finitePowerCases {n R : ℝ} (hR : 0 < R) (hn : 1 < n) :
    IntegrableOn (fun r : ℝ => r ^ (1 - (n + 1) * (1 / (n + 1)))) (Ioo 0 R) ∧
    (IntegrableOn (fun r : ℝ => r ^ (1 - (n + 1) * (1 / (n - 1)))) (Ioo 0 R) ↔ 3 < n) := by
  have h1 : 0 < n - 1 := by linarith
  constructor
  · rw [finitePower hR, mul_one_div_cancel (by linarith)]; norm_num
  · rw [finitePower hR, mul_one_div, div_lt_iff₀ h1]; constructor <;> intro h <;> linarith

/-! ## Creep zone after loading -/

/-- **Size of the creep zone.** At the distance `r` ahead of the tip the elastic field has the
stress `K / √(2 π r)`. If the creep strain `A s ^ n t` at this stress equals the elastic strain
`s / E`, then `r = K² / (2 π) (E A t) ^ (2 / (n - 1))`. -/
theorem creepZone {A E K n r s t : ℝ} (hA : 0 < A) (hE : 0 < E) (hK : 0 < K) (hn : 1 < n)
    (hr : 0 < r) (ht : 0 < t) (elastic : s = K / √(2 * π * r)) (equal : A * s ^ n * t = s / E) :
    s = (E * A * t) ^ (-(1 / (n - 1))) ∧ r = K ^ 2 / (2 * π) * (E * A * t) ^ (2 / (n - 1)) := by
  have hpi := pi_pos
  have hs : 0 < s := by rw [elastic]; positivity
  have h1 : 0 < n - 1 := by linarith
  have hx : 0 < E * A * t := by positivity
  have h : s ^ (n - 1) = (E * A * t)⁻¹ := by
    rw [rpow_sub_one hs.ne']; field_simp; rw [eq_div_iff hE.ne'] at equal; linarith
  have e : s = (E * A * t) ^ (-(1 / (n - 1))) := by
    rw [rpow_neg hx.le, ← inv_rpow hx.le, ← h, ← rpow_mul hs.le, mul_one_div_cancel h1.ne', rpow_one]
  refine ⟨e, ?_⟩
  have h2 : (E * A * t) ^ (2 / (n - 1)) = (s ^ 2)⁻¹ := by
    rw [e, ← rpow_natCast, ← rpow_mul hx.le, ← rpow_neg hx.le]; congr 1; push_cast; ring
  have h3 : s ^ 2 * (2 * π * r) = K ^ 2 := by
    rw [elastic, div_pow, sq_sqrt (by positivity)]; field_simp
  rw [h2, ← h3]; field_simp

/-- **Transition time.** The amplitude `K² / ((n + 1) E' t)` equals `C*` at the time `K² / ((n +
1) E' C*)` and at no other. -/
theorem transitionTime {C E K n t : ℝ} (hC : 0 < C) (hE : 0 < E) (hn : 0 < n) (ht : 0 < t) :
    K ^ 2 / ((n + 1) * E * t) = C ↔ t = K ^ 2 / ((n + 1) * E * C) := by
  rw [div_eq_iff (by positivity), eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-! ## Growing crack -/

/-- **Rate of change at a fixed point.** The field moves with the tip at the speed `v`. At a
point with the fixed position `X` the stress `σ (X - v t)` changes at the rate `-v` times the
slope of the field. -/
theorem fixedPoint {σ : ℝ → ℝ} {d t v X : ℝ} (field : HasDerivAt σ d (X - v * t)) :
    HasDerivAt (fun t => σ (X - v * t)) (-v * d) t := by
  have h := field.comp t (((hasDerivAt_id' t).const_mul v).const_sub X)
  rwa [show d * -(v * 1) = -v * d by ring] at h

/-- **Slope of a power of the distance.** If a stress component `σ (x, y)` is multiplied by `c ^
(-p)` when both coordinates are multiplied by `c > 0`, its derivative with respect to `x` is
multiplied by `c ^ (-p - 1)`. -/
theorem slopeOfField {σ : ℝ → ℝ → ℝ} {c p : ℝ} (hc : 0 < c)
    (field : ∀ x y, σ (c * x) (c * y) = c ^ (-p) * σ x y) (x y : ℝ) :
    deriv (fun x => σ x (c * y)) (c * x) = c ^ (-p - 1) * deriv (fun x => σ x y) x := by
  have h1 : deriv (fun x => σ (c * x) (c * y)) x = c * deriv (fun x => σ x (c * y)) (c * x) := by
    simpa using deriv_comp_mul_left c (fun x => σ x (c * y)) x
  have h2 : deriv (fun x => σ (c * x) (c * y)) x = c ^ (-p) * deriv (fun x => σ x y) x := by
    simp_rw [field]; exact deriv_const_mul_field _
  rw [rpow_sub_one hc.ne']
  field_simp; linarith

/-- **Exponent of the field at a growing tip.** Near the tip the elastic strain rate is `e r ^
(-p - 1)`, the creep rate `c r ^ (-n p)` and the elastic energy `w (r ^ (-p))² r`, with positive
numbers `e`, `c`, `w`. If the elastic energy stays bounded, if `p = 1 / 2` where the creep rate
becomes negligible at the tip, and if `p = 1 / (n + 1)` where the elastic strain rate becomes
negligible, then `p = 1 / (n - 1)` for `n > 3` and `p = 1 / 2` for `n < 3`. -/
theorem growingExponent {c e n p w : ℝ} (hc : 0 < c) (he : 0 < e) (hw : 0 < w) (hn : 1 < n)
    (elastic : Tendsto (fun r => c * r ^ (-(n * p)) / (e * r ^ (-p - 1))) (𝓝[>] 0) (𝓝 0) →
      p = 1 / 2)
    (creep : Tendsto (fun r => c * r ^ (-(n * p)) / (e * r ^ (-p - 1))) (𝓝[>] 0) atTop →
      p = 1 / (n + 1))
    (energy : ∃ M, ∀ᶠ r in 𝓝[>] (0 : ℝ), w * (r ^ (-p)) ^ 2 * r ≤ M) :
    (3 < n → p = 1 / (n - 1)) ∧ (n < 3 → p = 1 / 2) := by
  have zero : ∀ {a : ℝ}, 0 < a → Tendsto (fun r : ℝ => r ^ a) (𝓝[>] 0) (𝓝 0) := fun {a} ha => by
    have := (continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [zero_rpow ha.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ratio : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c / e * r ^ (p + 1 - n * p) = c * r ^ (-(n * p)) / (e * r ^ (-p - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [mul_div_mul_comm, ← rpow_sub hr]; congr 2; ring
  have upper : p ≤ 1 / 2 := by
    by_contra hp
    push Not at hp
    obtain ⟨M, hM⟩ := energy
    have h1 : Tendsto (fun r : ℝ => w * r ^ (1 - 2 * p)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop hw
    obtain ⟨r, h2, h3, hr⟩ :=
      ((h1.eventually_gt_atTop M).and (hM.and self_mem_nhdsWithin)).exists
    have hr : 0 < r := hr
    have h4 : (r ^ (-p)) ^ 2 * r = r ^ (1 - 2 * p) := by
      rw [← rpow_natCast, ← rpow_mul hr.le, ← rpow_add_one hr.ne']; congr 1; push_cast; ring
    rw [mul_assoc, h4] at h3; linarith
  have pos : 0 < n - 1 := by linarith
  rcases lt_trichotomy (n * p) (p + 1) with h | h | h
  · have h1 : p = 1 / 2 := elastic <| by
      refine Tendsto.congr' ratio ?_
      simpa using (zero (show 0 < p + 1 - n * p by linarith)).const_mul (c / e)
    refine ⟨fun h3 => ?_, fun _ => h1⟩
    rw [h1] at h; linarith
  · have h1 : p = 1 / (n - 1) := by rw [eq_div_iff pos.ne']; linarith
    refine ⟨fun _ => h1, fun h3 => ?_⟩
    rw [h1, div_le_div_iff₀ pos two_pos] at upper; linarith
  · exfalso
    have h1 : p = 1 / (n + 1) := creep <| by
      refine Tendsto.congr' ratio ?_
      exact (tendsto_rpow_neg_nhdsGT_zero (by linarith)).const_mul_atTop (by positivity)
    have h2 : p * (n + 1) = 1 := by rw [h1]; field_simp
    have h3 : 0 < p := by rw [h1]; positivity
    linarith

/-- **Stress near the growing tip.** If the elastic strain rate `v s / (E r)` and the creep rate
`A s ^ n` are equal, the stress is `(v / (E A r)) ^ (1 / (n - 1))`. -/
theorem growingStress {A E n r s v : ℝ} (hA : 0 < A) (hE : 0 < E) (hn : 1 < n) (hr : 0 < r)
    (hs : 0 < s) (balance : v / E * (s / r) = A * s ^ n) : s = (v / (E * A * r)) ^ (1 / (n - 1))
    := by
  have h1 : 0 < n - 1 := by linarith
  have h : s ^ (n - 1) = v / (E * A * r) := by
    rw [rpow_sub_one hs.ne', div_eq_div_iff hs.ne' (by positivity)]
    field_simp at balance; linarith
  rw [← h, ← rpow_mul hs.le, mul_one_div_cancel h1.ne', rpow_one]

/-- **Energy near the growing tip.** For `n > 3` and the stress `h r ^ (-1 / (n - 1))` the
product of the square of the stress and the distance is `h² r ^ ((n - 3) / (n - 1))` and tends
to zero. -/
theorem growingEnergy {h n : ℝ} (hn : 3 < n) :
    (∀ r > 0, (h * r ^ (-(1 / (n - 1)))) ^ 2 * r = h ^ 2 * r ^ ((n - 3) / (n - 1))) ∧
    Tendsto (fun r => (h * r ^ (-(1 / (n - 1)))) ^ 2 * r) (𝓝[>] 0) (𝓝 0) := by
  have h1 : 0 < n - 1 := by linarith
  have e : ∀ r > 0, (h * r ^ (-(1 / (n - 1)))) ^ 2 * r = h ^ 2 * r ^ ((n - 3) / (n - 1)) := by
    intro r hr
    rw [mul_pow, mul_assoc, ← rpow_natCast (r ^ _), ← rpow_mul hr.le, ← rpow_add_one hr.ne']
    congr 2; push_cast; field_simp; ring
  refine ⟨e, ?_⟩
  have h2 : 0 < (n - 3) / (n - 1) := div_pos (by linarith) h1
  have := (continuousAt_rpow_const 0 _ (Or.inr h2.le)).tendsto
  rw [zero_rpow h2.ne'] at this
  have h3 : Tendsto (fun r : ℝ => r ^ ((n - 3) / (n - 1))) (𝓝[>] 0) (𝓝 0) :=
    this.mono_left nhdsWithin_le_nhds
  have h4 := h3.const_mul (h ^ 2)
  rw [mul_zero] at h4
  exact h4.congr' (eventually_of_mem self_mem_nhdsWithin fun r hr => (e r hr).symm)

/-- **Distance at which two fields have equal stress.** The first stress is `(C / (A r)) ^ (1 /
(n + 1))`, the second `k (v / (E A r)) ^ (1 / (n - 1))` with a numerical factor `k`. They are
equal at `r = k ^ ((n² - 1) / 2) (1 / A) (v / E) ^ ((n + 1) / 2) C ^ (-(n - 1) / 2)`. -/
theorem equalStress {A C E k n r v : ℝ} (hA : 0 < A) (hC : 0 < C) (hE : 0 < E) (hk : 0 < k)
    (hn : 1 < n) (hr : 0 < r) (hv : 0 < v)
    (equal : (C / (A * r)) ^ (1 / (n + 1)) = k * (v / (E * A * r)) ^ (1 / (n - 1))) :
    r = k ^ ((n ^ 2 - 1) / 2) * (1 / A * (v / E) ^ ((n + 1) / 2) * C ^ (-((n - 1) / 2))) := by
  have h1 : 0 < n - 1 := by linarith
  have h2 : 0 < n + 1 := by linarith
  have l := congrArg log equal
  rw [log_mul hk.ne' (by positivity), log_rpow (by positivity), log_rpow (by positivity),
    log_div hC.ne' (by positivity), log_div hv.ne' (by positivity), log_mul hA.ne' hr.ne',
    log_mul (by positivity) hr.ne', log_mul hE.ne' hA.ne'] at l
  refine log_injOn_pos (mem_Ioi.2 hr) (mem_Ioi.2 (by positivity)) ?_
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hk, log_rpow (by positivity), log_rpow hC,
    log_div one_ne_zero hA.ne', log_div hv.ne' hE.ne', log_one]
  field_simp at l
  linarith

/-! ## Stronger heat with an exponent that decreases with stress -/

/-- **Stronger heat, decreasing exponent.** The curve `g` is the curve `f` with a factor on
strength, whose logarithm is `m ≥ 0`. If the exponent of `f` does not increase with stress
between `a - m` and `b`, the exponent of `g` at equal stress is not smaller. -/
theorem strongerNotSmaller {f g : ℝ → ℝ} {a b m x : ℝ} (hm : 0 ≤ m)
    (shift : ∀ y ∈ Ioo a b, g y = f (y - m)) (anti : AntitoneOn (deriv f) (Ioo (a - m) b))
    (hx : x ∈ Ioo a b) : deriv f x ≤ deriv g x := by
  have near : g =ᶠ[nhds x] fun y => f (y - m) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) shift
  rw [near.deriv_eq, deriv_comp_sub_const]
  exact anti ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hx.1], hx.2⟩ (by linarith)

/-- **Conditions that contradict each other.** From `1 < x` and `x < 0` every statement follows.
-/
theorem contradiction {x : ℝ} (h₁ : 1 < x) (h₂ : x < 0) (statement : Prop) : statement := by
  linarith

/-! ## Examples with numbers: the conditions of the theorems can be met together -/

/-- Rates 1 and 8 at the stresses 1 and 2 give the exponent 3. -/
example : (3 : ℝ) = log (8 / 1) / log (2 / 1) :=
  twoTests (A := 1) one_pos one_pos two_pos (by norm_num) (by norm_num)
    (by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]; norm_num)

/-- A Norton law with the exponent 5 between the stresses 1 and 2: the mean exponent is 5. -/
example : (∫ x in log 1..log 2, exponent (fun s => 3 * s ^ (5 : ℝ)) (exp x)) / (log 2 - log 1) =
    log (3 * 2 ^ (5 : ℝ) / (3 * 1 ^ (5 : ℝ))) / log (2 / 1) := by
  have e : (fun x => log (3 * exp x ^ (5 : ℝ))) = fun x => log 3 + 5 * x := by
    funext x
    rw [log_mul three_ne_zero (by positivity), log_rpow (exp_pos x), log_exp]
  refine meanExponent (f := fun s => 3 * s ^ (5 : ℝ)) one_pos two_pos (by positivity) (by positivity)
    (fun x _ => ?_) ?_
  · simp only [e]; fun_prop
  · simp only [norton three_pos (exp_pos _)]; exact continuousOn_const

/-- Two independent rates whose logarithms are normally distributed with the standard deviation
1, and stresses that differ by the factor `e`: the standard deviation of the exponent is `√2`.
-/
example : √(Var[fun ω : ℝ × ℝ => (ω.2 - ω.1) / 1;
    (gaussianReal 0 1).prod (gaussianReal 0 1)]) = √2 * 1 / |1| := by
  have v : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
  have m : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have p₁ : MeasurePreserving Prod.fst ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (gaussianReal 0 1) := measurePreserving_fst
  have p₂ : MeasurePreserving Prod.snd ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (gaussianReal 0 1) := measurePreserving_snd
  refine errorOfExponent (X := Prod.fst) (Y := Prod.snd) zero_le_one (m.comp_measurePreserving p₁)
    (m.comp_measurePreserving p₂) ?_ ?_ ?_
  · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  · rw [← p₁.variance_fun_comp (f := id) aemeasurable_id] at v; simpa using v
  · rw [← p₂.variance_fun_comp (f := id) aemeasurable_id] at v; simpa using v

/-- Three tests at 0, 1 and 2with independent, normally distributed errors of the standard deviation
1 meet the conditions of `slopeError`. The slope has the mean 5 and the standard deviation `1 / √2`. -/
example : √(Var[fun ω : Fin 3 → ℝ => slope ![0, 1, 2] (fun i => 3 + 5 * ![0, 1, 2] i + ω i);
    Measure.pi fun _ => gaussianReal 0 1]) = 1 / √2 := by
  have h : squares (![0, 1, 2] : Fin 3 → ℝ) = 2 := by
    simp [squares, mean, Fin.sum_univ_three]; norm_num
  have p : ∀ i : Fin 3, MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin 3 => gaussianReal 0 1) (gaussianReal 0 1) :=
    fun i => measurePreserving_eval _ i
  have m : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have r := (slopeError (μ := Measure.pi fun _ : Fin 3 => gaussianReal 0 1)
    (x := ![0, 1, 2]) (e := fun i ω => ω i) (a := 3) (b := 5) (s := 1) zero_le_one
    (by rw [h]; norm_num) (fun i => m.comp_measurePreserving (p i)) (fun i => ?_) (fun i => ?_)
    (fun i j hij => ?_)).2
  · rw [r, h]
  · have z := integral_map (p i).aemeasurable (f := id) (by fun_prop)
    rw [(p i).map_eq, show ∫ y, id y ∂gaussianReal 0 1 = 0 from integral_id_gaussianReal] at z
    simpa using z.symm
  · have v : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
    rw [← (p i).variance_fun_comp (f := id) aemeasurable_id] at v; simpa using v
  · exact (iIndepFun_pi (X := fun _ : Fin 3 => id) fun _ => aemeasurable_id).indepFun hij

/-- Dislocations with the density `σ²` and the velocity `σ`, all constants 1. -/
example : ∀ σ > 0, σ ^ 2 * 1 * σ = 1 / (1 ^ 2 * 1 ^ 2) * σ ^ 3 ∧
    exponent (fun σ => σ ^ 2 * 1 * σ) σ = 3 :=
  cubic (ρ := fun σ => σ ^ 2) (v := fun σ => σ) one_pos one_pos one_pos one_pos
    (fun σ _ => sq_nonneg σ) (fun _ _ => rfl) (fun σ h => by rw [sqrt_sq h.le]; ring)
    (fun σ _ => by ring)

/-- A bar: the stress is the load, the strain rate the fifth power of the stress. -/
example : ∀ P : ℝ, P > 0 → |P| ^ (5 : ℝ) = |1| ^ (5 : ℝ) * P ^ (5 : ℝ) :=
  displacementRate (w := fun P => |P| ^ (5 : ℝ)) LinearMap.id (1 : ℝ) LinearMap.id
    (fun s : ℝ => |s| ^ (5 : ℝ)) LinearMap.id
    (fun c hc s => by
      rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos hc, mul_rpow hc.le (abs_nonneg s)])
    ⟨1, |1| ^ (5 : ℝ), rfl, rfl⟩
    (fun P _ s v hs hv => by simp only [LinearMap.id_apply, smul_eq_mul, mul_one] at *; rw [hv, hs])

/-- Uniform tension with the stress 1 in the direction `y`, the velocities `-x` and `y`, and a
uniform density of the creep power meet the conditions of `rectangle`. -/
example :
    (∫ y in (0 : ℝ)..1, ((1 : ℝ) - (0 * dx (fun p => -p.1) (1, y) + 0 * dx (fun p
    => p.2) (1, y)))) -
      (∫ x in (0 : ℝ)..1, (0 * dx (fun p => -p.1) (x, 1) + 1 * dx (fun p => p.2) (x, 1))) -
      (∫ y in (0 : ℝ)..1, ((1 : ℝ) - (0 * dx (fun p => -p.1) (0, y) + 0 * dx (fun p
      => p.2) (0, y)))) +
      (∫ x in (0 : ℝ)..1, (0 * dx (fun p => -p.1) (x, 0) + 1 * dx (fun p => p.2) (x, 0))) = 0
      := by
  have h₁ : ∀ p : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => -p.1) p = -ContinuousLinearMap.fst ℝ ℝ ℝ :=
    fun p => (hasFDerivAt_fst.neg).fderiv
  have h₂ : ∀ p : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => p.2) p = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    fun p => hasFDerivAt_snd.fderiv
  refine rectangle (U := univ) (s₁₁ := fun _ => 0) (s₁₂ := fun _ => 0) (s₂₂ := fun _ => 1)
    (u₁ := fun p => -p.1) (u₂ := fun p => p.2) (W := fun _ => 1) isOpen_univ contDiffOn_const
    contDiffOn_const contDiffOn_const (by fun_prop) (by fun_prop) contDiffOn_const
    (fun p _ => by simp [dx, dy]) (fun p _ => by
      have h₃ : dy (fun p : ℝ × ℝ => p.2) = fun _ => 1 := by funext q; simp [dy, h₂]
      rw [h₃]; simp [dx]) (subset_univ _)

/-- Exponent 5 of the creep law, `C* = 2`: on every circle the integral over the angle is `2 /
r`. The exponent of the stress is 1/6. -/
example : (1 / 6 : ℝ) = 1 / (5 + 1) := by
  refine stationaryExponent (C := 2) (I := 2) (F := fun r => 2 / r) (by norm_num) two_ne_zero
    two_ne_zero ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    norm_num; field_simp

/-- Exponent 5 of the creep law at a growing tip: the exponent 1/4 of the stress meets all
conditions. -/
example : (1 / 4 : ℝ) = 1 / (5 - 1) := by
  refine (growingExponent (c := 1) (e := 1) (w := 1) (n := 5) (p := 1 / 4) one_pos one_pos one_pos
    (by norm_num) (fun h => ?_) (fun h => ?_) ⟨1, ?_⟩).1 (by norm_num)
  · have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [show -(5 * (1 / 4) : ℝ) = -(1 / 4) - 1 by norm_num]
      exact div_self (by positivity)
    exact absurd (tendsto_nhds_unique h1 tendsto_const_nhds) (by norm_num)
  · have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) atTop := by
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [show -(5 * (1 / 4) : ℝ) = -(1 / 4) - 1 by norm_num]
      exact div_self (by positivity)
    exact absurd h1 (not_tendsto_const_atTop 1 _)
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with r (hr : 0 < r) h
    rw [one_mul, ← rpow_natCast, ← rpow_mul hr.le, ← rpow_add_one hr.ne']
    exact rpow_le_one hr.le h.2.le (by norm_num)

/-- A heat with a threshold stress 2 and the power 3, and a heat that is stronger by the factor
1.25, at the stress 7: the exponents are 4.2 and 4.67. -/
example : (3 : ℝ) * 7 / (7 - 2) < 3 * (7 / 1.25) / (7 / 1.25 - 2) :=
  thresholdReversed three_pos two_pos (by norm_num) (by norm_num)

/-- The exponent `-x` decreases with the logarithm of the stress `x`. -/
example : deriv (fun x : ℝ => -(x ^ 2 / 2)) 2 ≤ deriv (fun x : ℝ => -((x - 1) ^ 2 / 2)) 2 := by
  have h : deriv (fun x : ℝ => -(x ^ 2 / 2)) = fun x => -x := by
    funext x
    simp
  refine strongerNotSmaller (f := fun x => -(x ^ 2 / 2)) (a := 1) (b := 3) zero_le_one
    (fun _ _ => rfl) ?_ ⟨by norm_num, by norm_num⟩
  rw [h]; exact fun _ _ _ _ h => neg_le_neg h

end Foundations
