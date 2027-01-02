module

public import StatisticalInference.Permutations

/-!
# Prediction and comparison of models

What the predicted fraction of a composition that was left out says, what the slope on one of
several correlated parameters contains, and what the share of variance and the difference of AICc
say.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace StatisticalInference

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

section Prediction
variable {ι : Type*} [Fintype ι]

/-- Predicted fraction as in `left_out`: one minus the weighted sum of the squared errors divided by
that of the squared departures from a reference. -/
noncomputable def share (w v guess reference : ι → ℝ) : ℝ :=
  1 - (∑ h, w h * (v h - guess h) ^ 2) / ∑ h, w h * (v h - reference h) ^ 2

/-- **Predicted fraction.** It is positive if and only if the prediction has a smaller mean squared
error than the reference. The root of the mean squared error is smaller by at least the fraction `g`
if and only if the quantity `smaller error` of the program is at least `g`. -/
theorem shareIff {w v guess reference : ι → ℝ} {g : ℝ}
    (positive : 0 < ∑ h, w h * (v h - reference h) ^ 2) :
    (0 < share w v guess reference ↔
      ∑ h, w h * (v h - guess h) ^ 2 < ∑ h, w h * (v h - reference h) ^ 2) ∧
    (g ≤ 1 - √(1 - share w v guess reference) ↔
      √(∑ h, w h * (v h - guess h) ^ 2) ≤ (1 - g) * √(∑ h, w h * (v h - reference h) ^ 2)) := by
  unfold share
  constructor
  · rw [sub_pos, div_lt_one positive]
  · rw [sub_sub_cancel, Real.sqrt_div' _ positive.le, ← div_le_iff₀ (Real.sqrt_pos.2 positive)]
    exact le_sub_comm

/-- Weighted mean of the other compositions: the reference of the program. -/
noncomputable def others [DecidableEq ι] (w v : ι → ℝ) (i : ι) : ℝ :=
  (∑ h ∈ Finset.univ.erase i, w h * v h) / ∑ h ∈ Finset.univ.erase i, w h

/-- The departure from the mean of the others is larger than that from the mean of all. -/
lemma meanOfOthers [DecidableEq ι] {w v : ι → ℝ} {i : ι} (all : ∑ h, w h ≠ 0)
    (rest : ∑ h, w h - w i ≠ 0) :
    v i - others w v i = (∑ h, w h) / (∑ h, w h - w i) * (v i - mean w v) := by
  have h1 := Finset.sum_erase_eq_sub (f := w) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_eq_sub (f := fun h => w h * v h) (Finset.mem_univ i)
  rw [others, h1, h2, mean]
  field_simp
  ring

/-- **Fraction of the variance.** For equal weights and `n` compositions, the part that is not
predicted is larger by the factor `(n / (n - 1))²` if it is referred to the variance between all
compositions and not to the mean of the others. -/
theorem shareOfVariance [DecidableEq ι] {w v guess : ι → ℝ} {c : ℝ} (hc : c ≠ 0)
    (equal : ∀ h, w h = c) (two : 1 < Fintype.card ι) :
    1 - share w v guess (fun _ => mean w v) =
      ((Fintype.card ι : ℝ) / (Fintype.card ι - 1)) ^ 2 * (1 - share w v guess (others w v)) := by
  have n1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast two
  have sum : ∑ h, w h = Fintype.card ι * c := by simp [equal]
  have all : ∑ h, w h ≠ 0 := by rw [sum]; exact mul_ne_zero (by linarith) hc
  have rest : ∀ i, ∑ h, w h - w i = (Fintype.card ι - 1) * c := fun i => by
    rw [sum, equal]; ring
  have n2 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have step : ∀ i, v i - others w v i =
      (Fintype.card ι : ℝ) / (Fintype.card ι - 1) * (v i - mean w v) := fun i => by
    rw [meanOfOthers all (by rw [rest]; exact mul_ne_zero n2 hc), rest, sum,
      mul_div_mul_right _ _ hc]
  have bottom : ∑ h, w h * (v h - others w v h) ^ 2 =
      ((Fintype.card ι : ℝ) / (Fintype.card ι - 1)) ^ 2 * ∑ h, w h * (v h - mean w v) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [step]; ring
  have n3 : ((Fintype.card ι : ℝ) / (Fintype.card ι - 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (by linarith) n2)
  unfold share
  rw [bottom, sub_sub_cancel, sub_sub_cancel, mul_div_assoc', mul_div_mul_left _ _ n3]

omit [IsProbabilityMeasure P] in
/-- **New composition.** `Z` are the values, errors and parameters of the compositions, and `loss z
i` is the error of the prediction for the composition `i` from the others. Conditions: the order of
the compositions does not change their joint distribution, and the loss does not depend on the order
in which they are listed. Then the mean loss of the left-out predictions has the same expected value
as the loss for a new composition that is predicted from `n - 1` others, if it belongs to the same
population. A composition of a grade that is not represented does not. For such a composition the
units are the grades. -/
theorem newComposition {𝒵 : Type*} [MeasurableSpace 𝒵] {Z : Ω → ι → 𝒵} {loss : (ι → 𝒵) → ι → ℝ}
    (hZ : Measurable Z) (hl : ∀ i, Measurable fun z => loss z i)
    (exchangeable : ∀ σ : Equiv.Perm ι, P.map (fun ω i => Z ω (σ i)) = P.map Z)
    (noOrder : ∀ (σ : Equiv.Perm ι) z i, loss (fun j => z (σ j)) i = loss z (σ i))
    (finite : ∀ i, Integrable (fun ω => loss (Z ω) i) P) (new : ι) :
    ∫ ω, (∑ i, loss (Z ω) i) / Fintype.card ι ∂P = ∫ ω, loss (Z ω) new ∂P := by
  classical
  have same : ∀ i, ∫ ω, loss (Z ω) i ∂P = ∫ ω, loss (Z ω) new ∂P := fun i => by
    have h1 := exchangeable (Equiv.swap new i)
    have h2 := integral_map (μ := P) hZ.aemeasurable (hl new).aestronglyMeasurable
    have h3 := integral_map (μ := P) (φ := fun ω j => Z ω (Equiv.swap new i j)) (by fun_prop)
      (hl new).aestronglyMeasurable
    rw [h1, h2] at h3
    simp only [noOrder, Equiv.swap_apply_left] at h3
    exact h3.symm
  have pos : (Fintype.card ι : ℝ) ≠ 0 := by
    have : Nonempty ι := ⟨new⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [integral_div, integral_finsetSum _ fun i _ => finite i,
      Finset.sum_congr rfl fun i _ => same i,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ pos]

omit [IsProbabilityMeasure P] in
/-- **Largest possible fraction.** The error of an estimate is not correlated with the error of the
prediction. Then no prediction has a smaller expected squared error than the estimate itself. The
bound holds for the expected value and not for each set of data. -/
theorem largestPossible {truth error guess : Ω → ℝ} (h1 : MemLp (fun ω => truth ω - guess ω) 2 P)
    (h2 : MemLp error 2 P) (uncorrelated : ∫ ω, (truth ω - guess ω) * error ω ∂P = 0) :
    ∫ ω, (truth ω + error ω - guess ω) ^ 2 ∂P =
      ∫ ω, (truth ω - guess ω) ^ 2 ∂P + ∫ ω, error ω ^ 2 ∂P := by
  have e : ∀ ω, (truth ω + error ω - guess ω) ^ 2 =
      (truth ω - guess ω) ^ 2 + error ω ^ 2 + 2 * ((truth ω - guess ω) * error ω) :=
    fun ω => by ring
  have i3 : Integrable (fun ω => (truth ω - guess ω) * error ω) P := h1.integrable_mul h2
  simp only [e]
  have i1 : Integrable (fun ω => (truth ω - guess ω) ^ 2 + error ω ^ 2) P :=
    h1.integrable_sq.add h2.integrable_sq
  rw [integral_add i1 (i3.const_mul 2), integral_add h1.integrable_sq h2.integrable_sq,
    integral_const_mul, uncorrelated, mul_zero, add_zero]

end Prediction

/-! ## Correlated parameters and shares of variance -/

section Shares
variable {ι : Type*} [Fintype ι]

/-- **One parameter at a time.** The values depend on two parameters with the effects `b₁` and `b₂`.
The slope of the regression on the first parameter alone is its own effect, plus the other effect
times the slope of the second parameter on the first, plus a part from the scatter `e`. -/
theorem singleParameter {w c₁ c₂ v e : ι → ℝ} {a b₁ b₂ : ℝ} (all : ∑ h, w h ≠ 0)
    (varies : cov w c₁ c₁ ≠ 0) (model : ∀ h, v h = a + b₁ * c₁ h + b₂ * c₂ h + e h) :
    slope w c₁ v = b₁ + b₂ * (cov w c₁ c₂ / cov w c₁ c₁) + cov w c₁ e / cov w c₁ c₁ := by
  have m : mean w v = a + b₁ * mean w c₁ + b₂ * mean w c₂ + mean w e := by
    unfold mean
    field_simp
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by rw [model]; ring
  have k : cov w c₁ v = b₁ * cov w c₁ c₁ + b₂ * cov w c₁ c₂ + cov w c₁ e := by
    unfold cov
    rw [m, mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun h _ => by rw [model]; ring
  rw [slope, k]
  field_simp

omit [Fintype ι] in
/-- If one parameter is a linear function of the other, different effects give the same values, and
no data can separate them. -/
lemma sameValues {c₁ c₂ : ι → ℝ} {a₀ l : ℝ} (collinear : ∀ h, c₂ h = a₀ + l * c₁ h)
    (a b₁ b₂ t : ℝ) (h : ι) :
    a + b₁ * c₁ h + b₂ * c₂ h = (a + a₀ * t) + (b₁ + l * t) * c₁ h + (b₂ - t) * c₂ h := by
  rw [collinear]; ring

/-- **Share of variance.** `S` are the functions that the regression can represent, and they contain
the constants. `p` is the one with the smallest sum of squares. Then the sum of squares of `y` is
that of `p` plus that of the remainder, the mean of the remainder is zero, and the share lies
between 0 and 1. -/
theorem sharesOfVariance {S : Submodule ℝ (ι → ℝ)} {y p : ι → ℝ} (constant : (fun _ => 1) ∈ S)
    (hp : p ∈ S) (least : ∀ q ∈ S, ∑ h, (y h - p h) ^ 2 ≤ ∑ h, (y h - q h) ^ 2)
    (varies : 0 < ∑ h, (y h - mean 1 y) ^ 2) :
    ∑ h, (y h - mean 1 y) ^ 2 = ∑ h, (p h - mean 1 y) ^ 2 + ∑ h, (y h - p h) ^ 2 ∧
      ∑ h, (y h - p h) = 0 ∧
      share 1 y p (fun _ => mean 1 y) ∈ Icc (0 : ℝ) 1 := by
  have orthogonal : ∀ q ∈ S, ∑ h, (y h - p h) * q h = 0 := fun q hq => by
    set A := ∑ h, (y h - p h) * q h
    set Q := ∑ h, q h ^ 2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun h _ => sq_nonneg _
    have h1 : ∀ t : ℝ, 0 ≤ t ^ 2 * Q - 2 * t * A := fun t => by
      have h2 := least (p + t • q) (S.add_mem hp (S.smul_mem t hq))
      have h3 : ∑ h, (y h - (p + t • q) h) ^ 2 =
          ∑ h, (y h - p h) ^ 2 + (t ^ 2 * Q - 2 * t * A) := by
        simp only [A, Q, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun h _ => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      linarith
    have h4 := h1 (A / (Q + 1))
    have h5 : (A / (Q + 1)) ^ 2 * Q - 2 * (A / (Q + 1)) * A = -(A ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by
      field_simp; ring
    rw [h5, le_div_iff₀ (by positivity)] at h4
    have h6 : A ^ 2 = 0 := by nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) hQ]
    exact pow_eq_zero_iff two_ne_zero |>.1 h6
  have sum0 : ∑ h, (y h - p h) = 0 := by simpa using orthogonal _ constant
  have total : ∑ h, (y h - mean 1 y) ^ 2 =
      ∑ h, (p h - mean 1 y) ^ 2 + ∑ h, (y h - p h) ^ 2 := by
    have h1 := orthogonal p hp
    have h2 : ∑ h, (y h - mean 1 y) ^ 2 = ∑ h, (p h - mean 1 y) ^ 2 + ∑ h, (y h - p h) ^ 2 +
        2 * (∑ h, (y h - p h) * p h - mean 1 y * ∑ h, (y h - p h)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h _ => by ring
    rw [h2, h1, sum0]; ring
  refine ⟨total, sum0, ?_⟩
  have h1 : 0 ≤ ∑ h, (y h - p h) ^ 2 := Finset.sum_nonneg fun h _ => sq_nonneg _
  have h2 : 0 ≤ ∑ h, (p h - mean 1 y) ^ 2 := Finset.sum_nonneg fun h _ => sq_nonneg _
  unfold share
  simp only [Pi.one_apply, one_mul]
  exact ⟨sub_nonneg.2 ((div_le_one varies).2 (by linarith)), sub_le_self _ (by positivity)⟩

end Shares

/-! ## Comparison of models -/

/-- Penalty of AICc for `k` constants and `n` tests. -/
noncomputable def penalty (n k : ℝ) : ℝ := 2 * k + 2 * k * (k + 1) / (n - k - 1)

/-- AICc. `deviance` is minus twice the logarithm of the largest likelihood. -/
noncomputable def aicc (deviance n k : ℝ) : ℝ := deviance + penalty n k

/-- **Larger model.** `f` and `g` are minus twice the logarithm of the likelihood of two models. The
second contains the first. At the constants of its largest likelihood it has no smaller likelihood
than the first at any constants. A program that reports the opposite has not found the largest
likelihood. -/
theorem largerModel {Small Large : Type*} {f : Small → ℝ} {g : Large → ℝ} {embed : Small → Large}
    {best : Large} (contains : ∀ θ, g (embed θ) = f θ) (least : ∀ θ, g best ≤ g θ) (θ : Small) :
    g best ≤ f θ := contains θ ▸ least (embed θ)

/-- **AICc.** The model with the lower AICc is the one whose gain exceeds the difference of the
penalties. For models with the same number of constants, such as one factor on strength and one
factor on time, the difference is that of the likelihoods alone. No probability belongs to it. -/
theorem aiccDifference (A B n j k : ℝ) :
    (aicc A n j < aicc B n k ↔ penalty n j - penalty n k < B - A) ∧
      (j = k → aicc A n j - aicc B n k = A - B) := by
  unfold aicc
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ?_⟩
  rintro rfl; ring

end StatisticalInference
