module

public import Foundations.StressState

/-!
# Integral along a path

The density of the creep power along a change of the stress, and the integral of `C*` around a
rectangle, which is zero.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- **Definition.** Derivative of the function `f` of the coordinates with respect to `x`. -/
def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0)

/-- **Definition.** Derivative of the function `f` of the coordinates with respect to `y`. -/
def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

/-- The derivative of a smooth function in one direction has one continuous derivative less. -/
lemma contDiffOn_dir {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (e : ℝ × ℝ) : ContDiffOn ℝ 1 (fun p => fderiv ℝ f p e) U :=
  (hf.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const

/-- The order of the derivatives with respect to `x` and `y` does not matter. -/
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

section Way
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of the density in any direction. -/
lemma density_deriv (A : ℝ) {n : ℝ} (hn : 0 < n) {S : E → Matrix (Fin 3) (Fin 3) ℝ} {p : E}
    (smooth : ∀ i j, DifferentiableAt ℝ (fun q => S q i j) p) (hm : mises (S p) ≠ 0) :
    DifferentiableAt ℝ (fun q => density A n (S q)) p ∧
    (∀ i j, DifferentiableAt ℝ (fun q => creepRate A n (S q) i j) p) ∧
    ∀ e : E, fderiv ℝ (fun q => density A n (S q)) p e =
      ∑ i, ∑ j, S p i j * fderiv ℝ (fun q => creepRate A n (S q) i j) p e := by
  have pos : 0 < mises (S p) := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hm)
  have hD : ∀ i j, DifferentiableAt ℝ (fun q => deviator (S q) i j) p := by
    intro i j
    simp only [deviator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_three]
    have := smooth i j; have := smooth 0 0; have := smooth 1 1; have := smooth 2 2
    fun_prop
  have hM : DifferentiableAt ℝ (fun q => mises (S q)) p := by
    unfold mises
    refine DifferentiableAt.sqrt ?_ ?_
    · refine DifferentiableAt.const_mul ?_ _
      exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => (hD i j).pow 2
    · intro h; apply hm; rw [mises, h, sqrt_zero]
  have hP : ∀ a : ℝ, HasFDerivAt (fun q => mises (S q) ^ a)
      ((a * mises (S p) ^ (a - 1)) • fderiv ℝ (fun q => mises (S q)) p) p :=
    fun a => hM.hasFDerivAt.rpow_const (Or.inl hm)
  have hW : (fun q => density A n (S q)) = fun q => n / (n + 1) * A * mises (S q) ^ (n + 1) := by
    funext q; exact density_eq A n (sqrt_nonneg _) hn
  have hE : ∀ i j, HasFDerivAt (fun q => creepRate A n (S q) i j)
      ((3 / 2 * A * mises (S p) ^ (n - 1)) • fderiv ℝ (fun q => deviator (S q) i j) p +
        deviator (S p) i j • ((3 / 2 * A) • (((n - 1) * mises (S p) ^ (n - 1 - 1)) •
          fderiv ℝ (fun q => mises (S q)) p))) p := by
    intro i j
    have := ((hP (n - 1)).const_mul (3 / 2 * A)).mul (hD i j).hasFDerivAt
    exact this
  have hW' := (hP (n + 1)).const_mul (n / (n + 1) * A)
  refine ⟨by rw [hW]; exact hW'.differentiableAt, fun i j => (hE i j).differentiableAt, fun e => ?_⟩
  have sq' : ∑ i, ∑ j, deviator (S p) i j * fderiv ℝ (fun q => deviator (S q) i j) p e =
      2 / 3 * mises (S p) * fderiv ℝ (fun q => mises (S q)) p e := by
    have h1 : HasFDerivAt (fun q => ∑ i, ∑ j, deviator (S q) i j ^ 2)
        (∑ i, ∑ j, (2 * deviator (S p) i j ^ 1) • fderiv ℝ (fun q => deviator (S q) i j) p) p := by
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      simpa using (hD i j).hasFDerivAt.pow 2
    have h2 : HasFDerivAt (fun q => 2 / 3 * mises (S q) ^ 2)
        ((2 / 3 : ℝ) • ((2 * mises (S p) ^ 1) • fderiv ℝ (fun q => mises (S q)) p)) p := by
      simpa using (hM.hasFDerivAt.pow 2).const_mul (2 / 3)
    rw [show (fun q => ∑ i, ∑ j, deviator (S q) i j ^ 2) = fun q => 2 / 3 * mises (S q) ^ 2 from
      funext fun q => mises_sq (S q)] at h1
    have h3 := congrArg (fun L => L e) (h1.unique h2)
    simp [Fin.sum_univ_three] at h3 ⊢
    linarith
  have tr : ∑ i, fderiv ℝ (fun q => deviator (S q) i i) p e = 0 := by
    have h1 : HasFDerivAt (fun q => ∑ i, deviator (S q) i i)
        (∑ i, fderiv ℝ (fun q => deviator (S q) i i) p) p :=
      HasFDerivAt.fun_sum fun i _ => (hD i i).hasFDerivAt
    rw [show (fun q => ∑ i, deviator (S q) i i) = fun _ => 0 from
      funext fun q => by rw [Fin.sum_univ_three]; exact deviator_trace (S q)] at h1
    have h3 := congrArg (fun L => L e) (h1.unique (hasFDerivAt_const 0 p))
    simpa using h3
  have w1 := work_deviator (S p) (Matrix.of fun i j => fderiv ℝ (fun q => deviator (S q) i j) p e)
    (by simpa [Fin.sum_univ_three] using tr)
  have w2 := work_deviator (S p) (deviator (S p)) (deviator_trace (S p))
  have w3 := mises_sq (S p)
  simp only [Matrix.of_apply] at w1
  rw [sq'] at w1
  have left : fderiv ℝ (fun q => density A n (S q)) p e =
      n * A * mises (S p) ^ n * fderiv ℝ (fun q => mises (S q)) p e := by
    rw [hW, hW'.fderiv]
    simp
    field_simp
  have right : ∑ i, ∑ j, S p i j * fderiv ℝ (fun q => creepRate A n (S q) i j) p e =
      3 / 2 * A * mises (S p) ^ (n - 1) *
        ∑ i, ∑ j, S p i j * fderiv ℝ (fun q => deviator (S q) i j) p e +
      3 / 2 * A * ((n - 1) * mises (S p) ^ (n - 1 - 1)) * fderiv ℝ (fun q => mises (S q)) p e *
        ∑ i, ∑ j, S p i j * deviator (S p) i j := by
    simp only [fun i j => (hE i j).fderiv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp; ring
  rw [left, right, w1, w2, show ∑ i, ∑ j, deviator (S p) i j * deviator (S p) i j =
    2 / 3 * mises (S p) ^ 2 by rw [← w3]; simp only [sq]]
  rw [rpow_sub_one hm (n - 1), rpow_sub_one hm n]
  field_simp; ring

end Way

/-- **The density does not depend on the intermediate states.** The stress `S` changes
continuously from zero to `s` between the times `a` and `b`. Between them it has a derivative
and its equivalent stress is not zero. Then the work of the stress on the changes of the creep
rate is `n / (n + 1)` times the product of the final stress and its creep rate, if the
integral exists. -/
theorem densityOfWay (A : ℝ) {n a b : ℝ} (hn : 0 < n) (hab : a ≤ b)
    {S : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {s : Matrix (Fin 3) (Fin 3) ℝ} (start : S a = 0)
    (final : S b = s) (cont : ∀ i j, ContinuousOn (fun τ => S τ i j) (Icc a b))
    (smooth : ∀ τ ∈ Ioo a b, ∀ i j, DifferentiableAt ℝ (fun τ => S τ i j) τ)
    (stress : ∀ τ ∈ Ioo a b, mises (S τ) ≠ 0)
    (exists' : IntervalIntegrable (fun τ => ∑ i, ∑ j, S τ i j *
      deriv (fun τ => creepRate A n (S τ) i j) τ) volume a b) :
    ∫ τ in a..b, ∑ i, ∑ j, S τ i j * deriv (fun τ => creepRate A n (S τ) i j) τ =
      n / (n + 1) * ∑ i, ∑ j, s i j * creepRate A n s i j := by
  have hD : ∀ i j, ContinuousOn (fun τ => deviator (S τ) i j) (Icc a b) := by
    intro i j
    simp only [deviator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_three]
    have := cont i j; have := cont 0 0; have := cont 1 1; have := cont 2 2
    fun_prop
  have hW : ContinuousOn (fun τ => density A n (S τ)) (Icc a b) := by
    have e : (fun τ => density A n (S τ)) =
        fun τ => n / (n + 1) * A * mises (S τ) ^ (n + 1) := by
      funext τ; exact density_eq A n (sqrt_nonneg _) hn
    rw [e]
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ fun _ _ => Or.inr (by linarith))
    exact (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => (hD i j).pow 2)).sqrt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hW (fun τ hτ => by
    have h1 := density_deriv A hn (smooth τ hτ) (stress τ hτ)
    have h2 := h1.1.hasDerivAt
    rwa [show deriv (fun q => density A n (S q)) τ = ∑ i, ∑ j, S τ i j *
      deriv (fun τ => creepRate A n (S τ) i j) τ from h1.2.2 1] at h2) exists'
  rw [h, start, final, density_eq A n (sqrt_nonneg _) hn (s := 0)]
  simp [density, mises, deviator, zero_rpow (show n + 1 ≠ 0 by linarith)]

/-- **Density and stress for the creep law.** At a point at which the stress components have
derivatives and the equivalent stress is not zero, the derivative of the density with respect
to `x` is the stress times the derivative of the creep rate, added over all components. -/
theorem densityOfLaw (A : ℝ) {n : ℝ} (hn : 0 < n) {S : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {p : ℝ × ℝ} (smooth : ∀ i j, DifferentiableAt ℝ (fun q => S q i j) p)
    (stress : mises (S p) ≠ 0) :
    dx (fun q => density A n (S q)) p =
      ∑ i, ∑ j, S p i j * dx (fun q => creepRate A n (S q) i j) p :=
  (density_deriv A hn smooth stress).2.2 (1, 0)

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

/-- **Integral around a rectangle for the creep law.** The stress has the components `s₁₁`,
`s₁₂`, `s₂₂` in the plane and `s₃₃` across it. Its creep rate is the strain rate of the
velocities `u₁` and `u₂`. Across the plane either the creep rate is zero (plane strain) or the
stress is zero (plane stress). The stress is smooth and in equilibrium, and its equivalent
stress is not zero. Then the integral of `C*` with the density of the creep law around every
rectangle in `U` is zero. -/
theorem rectangleOfLaw (A : ℝ) {n : ℝ} (hn : 0 < n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {s₁₁ s₁₂ s₂₂ s₃₃ u₁ u₂ : ℝ × ℝ → ℝ} {S : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hS : ∀ p, S p = !![s₁₁ p, s₁₂ p, 0; s₁₂ p, s₂₂ p, 0; 0, 0, s₃₃ p])
    (h₁₁ : ContDiffOn ℝ 1 s₁₁ U) (h₁₂ : ContDiffOn ℝ 1 s₁₂ U) (h₂₂ : ContDiffOn ℝ 1 s₂₂ U)
    (h₃₃ : ContDiffOn ℝ 1 s₃₃ U) (h₁ : ContDiffOn ℝ 2 u₁ U) (h₂ : ContDiffOn ℝ 2 u₂ U)
    (stress : ∀ p ∈ U, mises (S p) ≠ 0)
    (equilibrium : ∀ p ∈ U, dx s₁₁ p + dy s₁₂ p = 0 ∧ dx s₁₂ p + dy s₂₂ p = 0)
    (rate : ∀ p ∈ U, creepRate A n (S p) 0 0 = dx u₁ p ∧ creepRate A n (S p) 1 1 = dy u₂ p ∧
      creepRate A n (S p) 0 1 = (dy u₁ p + dx u₂ p) / 2)
    (plane : (∀ p ∈ U, creepRate A n (S p) 2 2 = 0) ∨ ∀ p ∈ U, s₃₃ p = 0)
    {a₁ b₁ a₂ b₂ : ℝ} (inside : uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U) :
    (∫ y in a₂..b₂, (density A n (S (b₁, y)) -
        (s₁₁ (b₁, y) * dx u₁ (b₁, y) + s₁₂ (b₁, y) * dx u₂ (b₁, y)))) -
      (∫ x in a₁..b₁, (s₁₂ (x, b₂) * dx u₁ (x, b₂) + s₂₂ (x, b₂) * dx u₂ (x, b₂))) -
      (∫ y in a₂..b₂, (density A n (S (a₁, y)) -
        (s₁₁ (a₁, y) * dx u₁ (a₁, y) + s₁₂ (a₁, y) * dx u₂ (a₁, y)))) +
      (∫ x in a₁..b₁, (s₁₂ (x, a₂) * dx u₁ (x, a₂) + s₂₂ (x, a₂) * dx u₂ (x, a₂))) = 0 := by
  have hC : ∀ i j, ContDiffOn ℝ 1 (fun q => S q i j) U := by
    intro i j
    simp only [hS]
    fin_cases i <;> fin_cases j <;> simp [contDiffOn_const, *]
  have hD : ∀ i j, ContDiffOn ℝ 1 (fun q => deviator (S q) i j) U := by
    intro i j
    simp only [deviator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_three]
    exact (hC i j).sub ((((hC 0 0).add (hC 1 1)).add (hC 2 2)).div_const 3 |>.mul contDiffOn_const)
  have hW : ContDiffOn ℝ 1 (fun q => density A n (S q)) U := by
    have e : (fun q => density A n (S q)) =
        fun q => n / (n + 1) * A * mises (S q) ^ (n + 1) := by
      funext q; exact density_eq A n (sqrt_nonneg _) hn
    rw [e]
    refine contDiffOn_const.mul (ContDiffOn.rpow_const_of_ne ?_ stress)
    unfold mises
    refine ContDiffOn.sqrt
      (contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hD i j).pow 2)) fun q hq h => stress q hq ?_
    rw [mises, h, sqrt_zero]
  refine rectangle hU h₁₁ h₁₂ h₂₂ h₁ h₂ hW equilibrium (fun p hp => ?_) inside
  have near : ∀ {f g : ℝ × ℝ → ℝ}, (∀ q ∈ U, f q = g q) → dx f p = dx g p := fun {f g} h => by
    have e : f =ᶠ[𝓝 p] g := Filter.eventually_of_mem (hU.mem_nhds hp) h
    rw [dx, dx, e.fderiv_eq]
  have smooth : ∀ i j, DifferentiableAt ℝ (fun q => S q i j) p := fun i j =>
    ((hC i j).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  rw [densityOfLaw A hn smooth (stress p hp), ← near fun q hq => (rate q hq).1,
    ← near fun q hq => (rate q hq).2.1, ← near fun q hq => (rate q hq).2.2]
  have sym : ∀ q, creepRate A n (S q) 1 0 = creepRate A n (S q) 0 1 := fun q => by
    simp [creepRate, deviator, hS q]
  have across : S p 2 2 * dx (fun q => creepRate A n (S q) 2 2) p = 0 := by
    rcases plane with h | h
    · rw [near h]; simp [dx]
    · simp [hS p, h p hp]
  simp only [Fin.sum_univ_three, sym, across]
  simp [hS p]; ring

end Foundations
