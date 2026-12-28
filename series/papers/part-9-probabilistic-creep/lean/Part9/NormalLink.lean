module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# When a correlation helps

The usual assumption: the logarithms of the creep rate and of the ductility are normal, and joined
by a normal link with the correlation `ρ`.

| Part | Content |
|---|---|
| F | whether a higher correlation lowers the failure probability depends on the median damage |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Part9

/-- The share of a standard normal quantity up to `x`. -/
noncomputable def normalShare (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

theorem normalShare_strictMono : StrictMono normalShare := fun a b hab => by
  have h1 : (0 : ℝ) < (gaussianReal 0 1).real (Ioc a b) := by
    refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
    have h2 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    simp only [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h2
    linarith
  have h2 := measureReal_union (μ := gaussianReal 0 1) (Iic_disjoint_Ioc (le_refl a))
    (measurableSet_Ioc (b := b))
  rw [Iic_union_Ioc_eq_Iic hab.le] at h2
  simp only [normalShare, h2]
  linarith

theorem normalShare_zero : normalShare 0 = 1 / 2 := by
  have h1 : (gaussianReal 0 1).real (Ioi 0) = (gaussianReal 0 1).real (Iio 0) := by
    have h2 := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h2
    conv_lhs => rw [← h2, map_measureReal_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp
  have h2 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h3 : (gaussianReal 0 1).real (Iio 0) = (gaussianReal 0 1).real (Iic 0) :=
    measureReal_congr Iio_ae_eq_Iic
  have h4 := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := (0 : ℝ)))
  rw [compl_Iic, h1, h3] at h4
  rw [normalShare]
  linarith

/-- The scatter of the logarithm of the damage: `α` and `β` are the standard deviations of the
logarithms of creep strain and ductility, `ρ` is their correlation. -/
noncomputable def damageScatter (α β ρ : ℝ) : ℝ := √(α ^ 2 + β ^ 2 - 2 * ρ * α * β)

theorem damageScatter_pos {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : ρ < 1) :
    0 < damageScatter α β ρ := by
  refine Real.sqrt_pos.2 ?_
  nlinarith [sq_nonneg (α - β), mul_pos hα hβ, mul_pos (mul_pos hα hβ) (sub_pos.2 hρ)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {z w : Ω → ℝ}

/-- **F1 (a normal link).** `z` and `w` are independent standard normal quantities. The creep strain
is `x₀ exp (α z)` and the ductility `y₀ exp (β (ρ z + √(1 - ρ²) w))`: both are lognormal, with the
medians `x₀` and `y₀`, and the correlation of their logarithms is `ρ`, between -1 and 1. The
failure probability is the normal share of the logarithm of the median damage `x₀ / y₀` over its
scatter. -/
theorem normal_link [IsProbabilityMeasure μ] (hz : HasLaw z (gaussianReal 0 1) μ)
    (hw : HasLaw w (gaussianReal 0 1) μ) (hzw : IndepFun z w μ) {x₀ y₀ α β ρ : ℝ} (hx : 0 < x₀)
    (hy : 0 < y₀) (hα : 0 < α) (hβ : 0 < β) (hρ : -1 < ρ) (hρ' : ρ < 1) :
    μ.real {ω | y₀ * Real.exp (β * (ρ * z ω + √(1 - ρ ^ 2) * w ω)) ≤ x₀ * Real.exp (α * z ω)} =
      normalShare (Real.log (x₀ / y₀) / damageScatter α β ρ) := by
  set S := damageScatter α β ρ with hS
  have hS0 : 0 < S := damageScatter_pos hα hβ hρ'
  have hS2 : S ^ 2 = α ^ 2 + β ^ 2 - 2 * ρ * α * β :=
    Real.sq_sqrt (Real.sqrt_pos.1 hS0).le
  have hq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have h1 := gaussianReal_const_mul hz ((β * ρ - α) / S)
  have h2 := gaussianReal_const_mul hw (β * √(1 - ρ ^ 2) / S)
  have h3 := gaussianReal_add_gaussianReal_of_indepFun
    (hzw.comp (measurable_const_mul ((β * ρ - α) / S))
      (measurable_const_mul (β * √(1 - ρ ^ 2) / S))) h1 h2
  have h4 : (.mk (((β * ρ - α) / S) ^ 2) (sq_nonneg _) * 1 +
      .mk ((β * √(1 - ρ ^ 2) / S) ^ 2) (sq_nonneg _) * 1 : ℝ≥0) = 1 := by
    ext
    push_cast
    rw [div_pow, div_pow, mul_one, mul_one, ← add_div,
      div_eq_one_iff_eq (by positivity), mul_pow, hq, hS2]
    ring
  rw [h4, mul_zero, mul_zero, add_zero] at h3
  have h5 : AEMeasurable ((fun ω => (β * ρ - α) / S * z ω) +
      fun ω => β * √(1 - ρ ^ 2) / S * w ω) μ := h1.aemeasurable.add h2.aemeasurable
  rw [normalShare, ← h3]
  refine Eq.trans ?_ (map_measureReal_apply_of_aemeasurable h5 measurableSet_Iic).symm
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, mem_Iic, Pi.add_apply]
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hy.ne' (Real.exp_ne_zero _), Real.log_mul hx.ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp, Real.log_div hx.ne' hy.ne', div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hS0]
  constructor <;> intro h <;> linarith

/-- **F2 (when a correlation helps).** For the lognormal creep strain and ductility of `F1`, a
higher correlation lowers the failure probability if the median damage is below one, raises it if
the median damage is above one, and leaves it at one half if the median damage is one. -/
theorem correlation_helps_iff {x₀ y₀ α β ρ ρ' : ℝ} (hx : 0 < x₀) (hy : 0 < y₀) (hα : 0 < α)
    (hβ : 0 < β) (h : ρ < ρ') (hρ' : ρ' < 1) :
    (x₀ / y₀ < 1 → normalShare (Real.log (x₀ / y₀) / damageScatter α β ρ') <
        normalShare (Real.log (x₀ / y₀) / damageScatter α β ρ)) ∧
      (1 < x₀ / y₀ → normalShare (Real.log (x₀ / y₀) / damageScatter α β ρ) <
        normalShare (Real.log (x₀ / y₀) / damageScatter α β ρ')) ∧
      (x₀ / y₀ = 1 → normalShare (Real.log (x₀ / y₀) / damageScatter α β ρ) = 1 / 2) := by
  have h1 := damageScatter_pos hα hβ hρ'
  have h2 : damageScatter α β ρ' < damageScatter α β ρ := by
    refine Real.sqrt_lt_sqrt (Real.sqrt_pos.1 h1).le ?_
    nlinarith [mul_pos hα hβ, mul_pos (mul_pos hα hβ) (sub_pos.2 h)]
  have h3 : 0 < x₀ / y₀ := div_pos hx hy
  refine ⟨fun h4 => normalShare_strictMono ?_, fun h4 => normalShare_strictMono ?_, fun h4 => ?_⟩
  · have h5 := Real.log_neg h3 h4
    rw [div_lt_div_iff₀ h1 (h1.trans h2)]
    nlinarith
  · have h5 := Real.log_pos h4
    exact div_lt_div_of_pos_left h5 h1 h2
  · rw [h4, Real.log_one, zero_div, normalShare_zero]

end Part9
