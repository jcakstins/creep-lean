module

public import Foundations.CreepLaw

/-!
# Evaluation of creep tests

The stress exponent from two tests, its error, and the line of least squares through many tests with
the error of its slope.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Exponent from two tests.** -/
theorem twoTests {A n s₁ s₂ r₁ r₂ : ℝ} (hA : 0 < A) (h₁ : 0 < s₁) (h₂ : 0 < s₂) (hs : s₂ ≠ s₁)
    (e₁ : r₁ = A * s₁ ^ n) (e₂ : r₂ = A * s₂ ^ n) : n = log (r₂ / r₁) / log (s₂ / s₁) := by
  have hl : log (s₂ / s₁) ≠ 0 := by
    rw [log_div h₂.ne' h₁.ne', sub_ne_zero]
    exact fun h => hs (log_injOn_pos h₂ h₁ h)
  rw [eq_div_iff hl, e₁, e₂, mul_div_mul_left _ _ hA.ne', ← div_rpow h₂.le h₁.le,
    log_rpow (by positivity)]

/-- **Mean exponent.** If the exponent of the creep law `f` varies continuously with stress,
the formula for tests at two different stresses gives its mean value over the logarithm of the
stress between them. -/
theorem meanExponent {f : ℝ → ℝ} {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (differ : s₁ ≠ s₂)
    (r₁ : 0 < f s₁) (r₂ : 0 < f s₂)
    (diff : ∀ x ∈ uIcc (log s₁) (log s₂), DifferentiableAt ℝ (fun x => log (f (exp x))) x)
    (cont : ContinuousOn (fun x => exponent f (exp x)) (uIcc (log s₁) (log s₂))) :
    log (s₂ / s₁) ≠ 0 ∧ (∫ x in log s₁..log s₂, exponent f (exp x)) / (log s₂ - log s₁) =
      log (f s₂ / f s₁) / log (s₂ / s₁) := by
  have h : ∀ x ∈ uIcc (log s₁) (log s₂),
      HasDerivAt (fun x => log (f (exp x))) (exponent f (exp x)) x := fun x hx => by
    simpa [exponent] using (diff x hx).hasDerivAt
  refine ⟨?_, ?_⟩
  · rw [log_div h₂.ne' h₁.ne', sub_ne_zero]
    exact fun e => differ (log_injOn_pos (mem_Ioi.2 h₂) (mem_Ioi.2 h₁) e).symm
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h cont.intervalIntegrable, exp_log h₁,
      exp_log h₂, log_div r₂.ne' r₁.ne', log_div h₂.ne' h₁.ne']

/-- **Error of the exponent from two tests.** `X` and `Y` are the logarithms of the two measured
creep rates. They are independent and have the standard deviation `s`. The exponent, which is
their difference divided by `L = ln (σ₂ / σ₁)`, has the standard deviation `√2 s / |L|`. -/
theorem errorOfExponent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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
def mean (v : ι → ℝ) : ℝ := (∑ i, v i) / Fintype.card ι

/-- **Definition.** Sum of the squares of the distances of the numbers `x` from their mean. -/
def squares (x : ι → ℝ) : ℝ := ∑ i, (x i - mean x) ^ 2

/-- **Definition.** Slope of the line of least squares through the points `(x i, y i)`. -/
def slope (x y : ι → ℝ) : ℝ := (∑ i, (x i - mean x) * y i) / squares x

/-- **Definition.** Distance of the point `i` from the line of least squares. -/
def residual (x y : ι → ℝ) (i : ι) : ℝ :=
  y i - (mean y + slope x y * (x i - mean x))

/-- The distances of the numbers from their mean have the sum 0. -/
lemma sum_sub_mean [Nonempty ι] (v : ι → ℝ) : ∑ i, (v i - mean v) = 0 := by
  have hk : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mean]
  field_simp; ring

/-- Sum of the squares of the distances from the line with the slope `b` and the value `c` at
the mean of `x`. -/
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

/-- **Least squares.** No line has a smaller sum of the squares of the distances than the line
with the slope `slope x y` through the point of the means. -/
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

/-- Independent errors with the mean 0 and the standard deviation `s`: the sum with the
factors `c` has the mean 0, and its square has the mean `s²` times the sum of the squares of
the factors. -/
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

/-- The slope of the line through points with errors is the slope of the line without errors plus a
weighted sum of the errors. -/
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

end Foundations
