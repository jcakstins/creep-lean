module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Part9.Casts
public import Part9.Factor

/-!
# How a component passes on the scatter of the casts

A creep test at a constant stress compares a cast with a reference metal in two numbers: the
**life ratio** `k`, its rupture life over the life of the reference metal, and the **ductility
ratio** `y`, the same for the creep strain at rupture. The cast then creeps `y / k` times as fast.
Here the damage of a component made of the cast is derived from these two numbers and one analysis
of the reference metal.

| Part | Content |
|---|---|
| G | the damage, its limits, the weights of life and ductility, its variance, and its failure |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory

namespace Part9

/-! ## The damage of a component made of a cast -/

/-- The damage at the time `T` at a point of a component that is made of a cast with the life ratio
`k` and the ductility ratio `y`. `D` is the damage there as a function of time, if the component is
made of the reference metal. -/
noncomputable def castDamage (D : ℝ → ℝ) (T k y : ℝ) : ℝ := D (y / k * T) / y

section Analysis

variable {ι U V : Type*} [Fintype ι] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {B : Part7.Solid ι U V}

/-- **G1 (one analysis gives the damage for every cast).** The loads and the thermal strains are
steady, and the component has been analysed for the reference metal, for as long as needed. In the
same state of stress the cast creeps `e` times as fast as the reference metal and its ductility is
`y` times as high. `f t` is the ductility of the reference metal in the state that the point has at
the time `t` of the analysis.

* In a test at a constant stress, with the creep rate `v` and the ductility `w` of the reference
  metal, the life of the cast is `y / e` times the life `w / v` of the reference metal.
* The history of the component made of the cast is the one analysis, read at the time `e t`.
* Its damage at the time `T` is the damage of the analysis at the time `e T`, over `y`. This is
  `castDamage` with the life ratio `y / e`. -/
theorem damage_of_cast {Q : U →ₗ[ℝ] ℝ} {m : ι → V} {u : ℝ → U} {σ c r : ι → ℝ → V} {s e y T : ℝ}
    (he : 0 < e) (hy : 0 < y) (h : ∀ T', B.IsRun (fun _ => Q) (fun i _ => m i) T' u σ c r) (i : ι)
    (f : ℝ → ℝ) :
    (∀ v w : ℝ, y * w / (e * v) = y / e * (w / v)) ∧
    B.IsRun (fun _ => Q) (fun i _ => m i) T (fun t => u (e * t)) (fun i t => σ i (e * t))
      (fun i t => c i (e * t)) (fun i t => e • r i (e * t)) ∧
    ∫ t in 0..T, s * ‖e • r i (e * t)‖ / (y * f (e * t)) =
      castDamage (fun T' => ∫ t in 0..T', s * ‖r i t‖ / f t) T (y / e) y := by
  refine ⟨fun v w => mul_div_mul_comm y w e v, (h (e * T)).faster he, ?_⟩
  rw [castDamage, div_div_cancel₀ hy.ne', ← Part7.damage_faster _ he.ne',
    ← intervalIntegral.integral_div]
  congr 1
  ext t
  rw [norm_smul, Real.norm_of_nonneg he.le]
  field_simp

end Analysis

/-! ## Between the two ratios -/

/-- The damage `D` as a function of time never falls, and its mean rate up to a time never rises
with that time. -/
structure Slowing (D : ℝ → ℝ) : Prop where
  mono : MonotoneOn D (Ioi 0)
  mean : AntitoneOn (fun t => D t / t) (Ioi 0)

/-- **G2 (a damage rate that does not rise).** If the damage rate is never negative and does not
rise with time, the mean damage rate does not rise either. -/
theorem slowing_of_rate {δ : ℝ → ℝ} (h0 : ∀ t, 0 < t → 0 ≤ δ t) (h : AntitoneOn δ (Ioi 0))
    (hint : ∀ T, IntervalIntegrable δ volume 0 T) : Slowing fun T => ∫ t in 0..T, δ t := by
  refine ⟨fun a ha b _ hab => ?_, fun a ha b hb hab => ?_⟩
  · have h1 := intervalIntegral.integral_add_adjacent_intervals (hint a)
      ((hint a).symm.trans (hint b))
    have h2 : 0 ≤ ∫ t in a..b, δ t :=
      intervalIntegral.integral_nonneg hab fun t ht => h0 t (lt_of_lt_of_le ha ht.1)
    linarith
  · have ha' : (0 : ℝ) < a := ha
    have hb' : (0 : ℝ) < b := hb
    have hc : 1 ≤ b / a := (one_le_div ha').2 hab
    have hc0 : 0 < b / a := one_pos.trans_le hc
    have h1 : ∫ t in 0..b, δ t = b / a * ∫ t in 0..a, δ (b / a * t) := by
      rw [intervalIntegral.integral_comp_mul_left _ hc0.ne', smul_eq_mul, mul_zero,
        div_mul_cancel₀ _ ha'.ne', mul_inv_cancel_left₀ hc0.ne']
    have h2 : ∫ t in 0..a, δ (b / a * t) ≤ ∫ t in 0..a, δ t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo ha'.le ?_ (hint a) fun t ht => ?_
      · have h3 := (hint b).comp_mul_left (c := b / a)
        rwa [zero_div, div_div_cancel₀ hb'.ne'] at h3
      · exact h ht.1 (mul_pos hc0 ht.1) (le_mul_of_one_le_left ht.1.le hc)
    simp only
    rw [div_le_div_iff₀ hb' ha', h1]
    calc b / a * (∫ t in 0..a, δ (b / a * t)) * a = b * ∫ t in 0..a, δ (b / a * t) := by
          field_simp
      _ ≤ b * ∫ t in 0..a, δ t := mul_le_mul_of_nonneg_left h2 hb'.le
      _ = _ := mul_comm _ _

theorem Slowing.nonneg {D : ℝ → ℝ} (h : Slowing D) {x : ℝ} (hx : 0 < x) : 0 ≤ D x := by
  have h1 := h.mono hx (show (0 : ℝ) < 2 * x by linarith) (by linarith)
  have h2 := h.mean hx (show (0 : ℝ) < 2 * x by linarith) (by linarith)
  simp only at h2
  rw [div_le_div_iff₀ (by linarith) hx] at h2
  nlinarith

/-- Read at another time, the damage grows by no more than the time does. -/
theorem Slowing.le {D : ℝ → ℝ} (h : Slowing D) {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') :
    D x' ≤ max 1 (x' / x) * D x := by
  have h0 := h.nonneg hx
  rcases le_total x' x with h1 | h1
  · exact (h.mono hx' hx h1).trans (le_mul_of_one_le_left h0 (le_max_left _ _))
  · have h2 := h.mean hx hx' h1
    simp only at h2
    rw [div_le_iff₀ hx'] at h2
    calc D x' ≤ D x / x * x' := h2
      _ = x' / x * D x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) h0

theorem castDamage_le {D : ℝ → ℝ} (h : Slowing D) {T k y k' y' : ℝ} (hT : 0 < T) (hk : 0 < k)
    (hy : 0 < y) (hk' : 0 < k') (hy' : 0 < y') :
    castDamage D T k' y' ≤ max (k / k') (y / y') * castDamage D T k y := by
  have h1 := h.le (x := y / k * T) (x' := y' / k' * T) (by positivity) (by positivity)
  have h2 : max 1 (y' / k' * T / (y / k * T)) = y' / y * max (k / k') (y / y') := by
    rw [mul_max_of_nonneg _ _ (by positivity), max_comm]
    congr 1 <;> field_simp
  rw [castDamage, castDamage, div_le_iff₀ hy']
  refine h1.trans (le_of_eq ?_)
  rw [h2]
  field_simp

/-- **G3 (between the life ratio and the ductility ratio).** Two components differ only in their
casts, with the life ratios `k` and `k'` and the ductility ratios `y` and `y'`. The mean damage rate
at the point never rises with time in the reference metal. Then the damage changes from the first
cast to the second by a factor that lies between the inverse ratio of their lives in the test,
`k / k'`, and the inverse ratio of their ductilities, `y / y'`. Both limits are reached: the first
if the damage rate is constant, as in the test itself, and the second if the damage has stopped, as
after a full relaxation. -/
theorem between :
    (∀ {D : ℝ → ℝ}, Slowing D → ∀ {T k y k' y' : ℝ}, 0 < T → 0 < k → 0 < y → 0 < k' → 0 < y' →
      min (k / k') (y / y') * castDamage D T k y ≤ castDamage D T k' y' ∧
      castDamage D T k' y' ≤ max (k / k') (y / y') * castDamage D T k y) ∧
    (∀ d T k y k' y' : ℝ, 0 < k → 0 < y → 0 < k' → 0 < y' →
      castDamage (fun t => d * t) T k' y' = k / k' * castDamage (fun t => d * t) T k y ∧
      castDamage (fun _ => d) T k' y' = y / y' * castDamage (fun _ => d) T k y) := by
  refine ⟨fun h T k y k' y' hT hk hy hk' hy' => ⟨?_, castDamage_le h hT hk hy hk' hy'⟩,
    fun d T k y k' y' hk hy hk' hy' => ⟨?_, ?_⟩⟩
  · have h1 := castDamage_le h hT hk' hy' hk hy
    have h2 : max (k' / k) (y' / y) = (min (k / k') (y / y'))⁻¹ := by
      rcases le_total (k / k') (y / y') with h3 | h3
      · rw [min_eq_left h3, inv_div, max_eq_left]
        rw [← inv_div k k', ← inv_div y y']
        exact inv_anti₀ (by positivity) h3
      · rw [min_eq_right h3, inv_div, max_eq_right]
        rw [← inv_div k k', ← inv_div y y']
        exact inv_anti₀ (by positivity) h3
    rwa [h2, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm] at h1
  · simp only [castDamage]
    field_simp
  · simp only [castDamage]
    field_simp

/-! ## The weights of life and ductility -/

/-- The damage rate at the time `x` over the mean damage rate up to `x`. -/
noncomputable def rateRatio (D : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv D x / D x

/-- **G4 (the weights of life and ductility).** `κ` is the damage rate at the point over the mean
damage rate, in the reference metal at the time `y T / k`. To first order, the logarithm of the
damage falls by `κ` times the change of the logarithm of the life ratio, plus `1 - κ` times the
change of the logarithm of the ductility ratio. If the mean damage rate never rises, `κ` lies
between 0 and 1. -/
theorem weights {D : ℝ → ℝ} {T k y : ℝ} (hT : 0 < T) (hk : 0 < k) (hy : 0 < y)
    (hD : DifferentiableAt ℝ D (y / k * T)) (h0 : 0 < D (y / k * T)) :
    HasFDerivAt (fun p : ℝ × ℝ => Real.log (castDamage D T (Real.exp p.1) (Real.exp p.2)))
      (-(rateRatio D (y / k * T) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - rateRatio D (y / k * T)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (Real.log k, Real.log y) ∧
    (Slowing D → rateRatio D (y / k * T) ∈ Icc 0 1) := by
  set x := y / k * T with hx
  have hx0 : 0 < x := by positivity
  constructor
  · have h1 : Real.exp (Real.log y - Real.log k) * T = x := by
      rw [Real.exp_sub, Real.exp_log hy, Real.exp_log hk]
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 - p.1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)
        (Real.log k, Real.log y) := hasFDerivAt_snd.sub hasFDerivAt_fst
    have h3 := (h2.exp).mul_const T
    have h4 : HasDerivAt D (deriv D x)
        (Real.exp ((Real.log k, Real.log y).2 - (Real.log k, Real.log y).1) * T) := by
      simp only [h1]
      exact hD.hasDerivAt
    have h5 := h4.comp_hasFDerivAt (Real.log k, Real.log y) h3
    have h6 : (D ∘ fun p : ℝ × ℝ => Real.exp (p.2 - p.1) * T) (Real.log k, Real.log y) = D x := by
      simp only [Function.comp_apply, h1]
    have h7 := (h5.log (by rw [h6]; exact h0.ne')).sub hasFDerivAt_snd
    have h8 : (fun p : ℝ × ℝ => Real.log (castDamage D T (Real.exp p.1) (Real.exp p.2))) =ᶠ[
        nhds (Real.log k, Real.log y)] fun p =>
          Real.log ((D ∘ fun p : ℝ × ℝ => Real.exp (p.2 - p.1) * T) p) - p.2 := by
      filter_upwards [h5.continuousAt.eventually_ne (by rw [h6]; exact h0.ne')] with p hp
      rw [castDamage, ← Real.exp_sub, Real.log_div (by simpa using hp) (Real.exp_ne_zero _),
        Real.log_exp]
      rfl
    refine (h7.congr_of_eventuallyEq h8).congr_fderiv ?_
    rw [h6]
    have h9 : deriv D x * T * Real.exp (Real.log y - Real.log k) = deriv D x * x := by
      rw [← h1]
      ring
    ext <;> simp [rateRatio] <;> field_simp <;> linarith
  · intro h
    have h1 : 0 ≤ deriv D x := by
      rw [← derivWithin_of_isOpen isOpen_Ioi hx0]
      exact h.mono.derivWithin_nonneg
    have h2 : (deriv D x * x - D x * 1) / x ^ 2 ≤ 0 := by
      have h3 := (hD.hasDerivAt.div (hasDerivAt_id' x) hx0.ne').deriv
      have h4 := h.mean.derivWithin_nonpos (x := x)
      rwa [derivWithin_of_isOpen isOpen_Ioi hx0, show (fun t => D t / t) = D / fun t => t from rfl,
        h3] at h4
    have h3 : deriv D x * x - D x * 1 ≤ 0 := by
      by_contra h4
      exact absurd h2 (not_le.2 (div_pos (not_le.1 h4) (by positivity)))
    refine ⟨div_nonneg (mul_nonneg hx0.le h1) h0.le, (div_le_one h0).2 ?_⟩
    linarith

/-- The weight of life is at most 1 exactly where the mean damage rate does not rise. -/
theorem rateRatio_le_one_iff {D : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hD : DifferentiableAt ℝ D x)
    (h0 : 0 < D x) : rateRatio D x ≤ 1 ↔ deriv (fun t => D t / t) x ≤ 0 := by
  have h1 := (hD.hasDerivAt.div (hasDerivAt_id' x) hx.ne').deriv
  rw [show (fun t => D t / t) = D / fun t => t from rfl, h1, rateRatio, div_le_one h0,
    div_le_iff₀ (by positivity : (0 : ℝ) < x ^ 2)]
  constructor <;> intro h <;> linarith

/-- **The weights for the creep rate and the ductility.** The logarithm of the damage changes by `κ`
times the change of the logarithm of the creep rate ratio, less the change of the logarithm of the
ductility ratio. The cast has the ductility ratio `y`, creeps `e` times as fast, and so has the
life ratio `y / e`. -/
theorem weights_of_rate {D : ℝ → ℝ} {T e y : ℝ} (hT : 0 < T) (he : 0 < e) (hy : 0 < y)
    (hD : DifferentiableAt ℝ D (e * T)) (h0 : 0 < D (e * T)) :
    HasFDerivAt (fun p : ℝ × ℝ => Real.log
        (castDamage D T (Real.exp p.2 / Real.exp p.1) (Real.exp p.2)))
      (rateRatio D (e * T) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Real.log e, Real.log y) := by
  have h1 : y / (y / e) = e := by field_simp
  have h2 := (weights hT (div_pos hy he) hy (by rwa [h1]) (by rwa [h1])).1
  rw [h1] at h2
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => (p.2 - p.1, p.2))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) (Real.log e, Real.log y) :=
    (hasFDerivAt_snd.sub hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h4 : (Real.log (y / e), Real.log y) =
      (fun p : ℝ × ℝ => (p.2 - p.1, p.2)) (Real.log e, Real.log y) := by
    simp [Real.log_div hy.ne' he.ne']
  rw [h4] at h2
  have h5 := h2.comp (Real.log e, Real.log y) h3
  simp only [Function.comp_def, Real.exp_sub] at h5
  refine h5.congr_fderiv ?_
  ext
  · simp
  · simp
    ring

/-! ## The variance -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The mean squared difference of two independent draws is twice the variance. -/
theorem integral_sub_sq [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Integrable (fun z : Ω × Ω => (X z.1 - X z.2) ^ 2) (μ.prod μ) ∧
      ∫ z, (X z.1 - X z.2) ^ 2 ∂μ.prod μ = 2 * Var[X; μ] := by
  have h1 := hX.integrable_sq
  have h2 := hX.integrable (by norm_num)
  have h3 : (fun z : Ω × Ω => (X z.1 - X z.2) ^ 2) =
      fun z => X z.1 ^ 2 + X z.2 ^ 2 - 2 * (X z.1 * X z.2) := by
    ext z
    ring
  have h4 : Integrable (fun z : Ω × Ω => X z.1 ^ 2) (μ.prod μ) := h1.comp_fst μ
  have h5 : Integrable (fun z : Ω × Ω => X z.2 ^ 2) (μ.prod μ) := h1.comp_snd μ
  have h6 : Integrable (fun z : Ω × Ω => 2 * (X z.1 * X z.2)) (μ.prod μ) :=
    (h2.mul_prod h2).const_mul 2
  have h7 : Integrable (fun z : Ω × Ω => X z.1 ^ 2 + X z.2 ^ 2) (μ.prod μ) := h4.add h5
  refine ⟨h3 ▸ h7.sub h6, ?_⟩
  rw [h3, integral_sub h7 h6, integral_add h4 h5, integral_const_mul,
    integral_prod_mul X X, integral_fun_fst fun ω => X ω ^ 2, integral_fun_snd fun ω => X ω ^ 2,
    variance_eq_sub hX]
  simp only [probReal_univ, one_smul, Pi.pow_apply]
  ring

/-- If a quantity differs between any two outcomes by no more than two others do together, in the
sense of the squares, its variance is at most the sum of theirs. -/
theorem variance_le_of_pairs [IsProbabilityMeasure μ] {L X Y : Ω → ℝ}
    (hL : AEStronglyMeasurable L μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (h : ∀ ω ω', (L ω - L ω') ^ 2 ≤ (X ω - X ω') ^ 2 + (Y ω - Y ω') ^ 2) :
    Var[L; μ] ≤ Var[X; μ] + Var[Y; μ] := by
  obtain ⟨o⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have h1 : MemLp (fun ω => |X ω - X o| + |Y ω - Y o| + |L o|) 2 μ :=
    ((hX.sub (memLp_const _)).abs.add (hY.sub (memLp_const _)).abs).add (memLp_const _)
  have h2 : MemLp L 2 μ := h1.mono' hL (ae_of_all _ fun ω => by
    have h3 : |L ω - L o| ≤ |X ω - X o| + |Y ω - Y o| := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [add_sq, sq_abs, sq_abs]
      have := h ω o
      nlinarith [mul_nonneg (abs_nonneg (X ω - X o)) (abs_nonneg (Y ω - Y o))]
    have h4 := abs_sub_abs_le_abs_sub (L ω) (L o)
    rw [Real.norm_eq_abs]
    linarith)
  have h3 := integral_mono (integral_sub_sq h2).1
    ((integral_sub_sq hX).1.add (integral_sub_sq hY).1) fun z => h z.1 z.2
  simp only [Pi.add_apply] at h3
  rw [integral_add (integral_sub_sq hX).1 (integral_sub_sq hY).1, (integral_sub_sq h2).2,
    (integral_sub_sq hX).2, (integral_sub_sq hY).2] at h3
  linarith

/-- The square of the change of the logarithm of the damage is at most the larger of the squares of
the changes of the logarithms of the life ratio and of the ductility ratio. -/
theorem log_castDamage_sq_le {D : ℝ → ℝ} (h : Slowing D) {T k y k' y' : ℝ} (hT : 0 < T)
    (hk : 0 < k) (hy : 0 < y) (hk' : 0 < k') (hy' : 0 < y') (h0 : ∀ x, 0 < x → 0 < D x) :
    (Real.log (castDamage D T k y) - Real.log (castDamage D T k' y')) ^ 2 ≤
      max ((Real.log k - Real.log k') ^ 2) ((Real.log y - Real.log y') ^ 2) := by
  have hp : ∀ {k y : ℝ}, 0 < k → 0 < y → 0 < castDamage D T k y := fun hk hy =>
    div_pos (h0 _ (by positivity)) hy
  have key : ∀ {k y k' y' : ℝ}, 0 < k → 0 < y → 0 < k' → 0 < y' →
      Real.log (castDamage D T k' y') - Real.log (castDamage D T k y) ≤
        max (Real.log k - Real.log k') (Real.log y - Real.log y') := by
    intro k y k' y' hk hy hk' hy'
    have h1 := Real.log_le_log (hp hk' hy') (castDamage_le h hT hk hy hk' hy')
    rw [Real.log_mul (by positivity) (hp hk hy).ne'] at h1
    have h2 : Real.log (max (k / k') (y / y')) =
        max (Real.log k - Real.log k') (Real.log y - Real.log y') := by
      rw [← Real.log_div hk.ne' hk'.ne', ← Real.log_div hy.ne' hy'.ne']
      rcases le_total (k / k') (y / y') with h3 | h3
      · rw [max_eq_right h3, max_eq_right (Real.log_le_log (by positivity) h3)]
      · rw [max_eq_left h3, max_eq_left (Real.log_le_log (by positivity) h3)]
    linarith
  have h1 := key hk hy hk' hy'
  have h2 := key hk' hy' hk hy
  rw [le_max_iff] at h1 h2 ⊢
  rcases le_total (Real.log (castDamage D T k y)) (Real.log (castDamage D T k' y')) with h3 | h3
  · exact h1.imp (fun h => by nlinarith) fun h => by nlinarith
  · exact h2.imp (fun h => by nlinarith) fun h => by nlinarith

/-- **G5 (the variance of the logarithm of the damage).** The cast is random, with any joint
distribution of life ratio and ductility ratio whose logarithms have finite variances. The mean
damage rate at the point never rises with time in the reference metal. Then the variance of the
logarithm of the damage is at most the sum of the variances of the logarithms of the two ratios. -/
theorem damage_variance [IsProbabilityMeasure μ] {D : ℝ → ℝ} (h : Slowing D) (hm : Measurable D)
    (h0 : ∀ x, 0 < x → 0 < D x) {T : ℝ} (hT : 0 < T) {k y : Ω → ℝ} (hk : ∀ ω, 0 < k ω)
    (hy : ∀ ω, 0 < y ω) (hkm : Measurable k) (hym : Measurable y)
    (hk2 : MemLp (fun ω => Real.log (k ω)) 2 μ) (hy2 : MemLp (fun ω => Real.log (y ω)) 2 μ) :
    Var[fun ω => Real.log (castDamage D T (k ω) (y ω)); μ] ≤
      Var[fun ω => Real.log (k ω); μ] + Var[fun ω => Real.log (y ω); μ] := by
  refine variance_le_of_pairs ?_ hk2 hy2 fun ω ω' => ?_
  · exact (Real.measurable_log.comp
      ((hm.comp ((hym.div hkm).mul_const T)).div hym)).aestronglyMeasurable
  · refine (log_castDamage_sq_le h hT (hk ω) (hy ω) (hk ω') (hy ω') h0).trans ?_
    exact max_le (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))

/-! ## An untested cast -/

/-- The **scatter factor** of a cast: the larger of the inverse life ratio and the inverse ductility
ratio. -/
noncomputable def scatterFactor (k y : ℝ) : ℝ := max (1 / k) (1 / y)

theorem castDamage_le_scatterFactor {D : ℝ → ℝ} (h : Slowing D) {T k y : ℝ} (hT : 0 < T)
    (hk : 0 < k) (hy : 0 < y) : castDamage D T k y ≤ scatterFactor k y * D T := by
  have h1 := castDamage_le h hT one_pos one_pos hk hy
  rwa [show castDamage D T 1 1 = D T by simp [castDamage]] at h1

/-- **G6 (components made of an untested cast).** Of `m + 1` casts with exchangeable scatter factors
the first `m` are tested. Components of any number and shape are made of the last one. The mean
damage rate at the point of each never rises with time in the reference metal. The chance that one
of them has more damage than the highest scatter factor of the tested casts, times its damage in the
reference metal, is at most `1 / (m + 1)`; for the second highest factor it is at most
`2 / (m + 1)`, and so on. The place `j` is counted from zero. -/
theorem untested_cast [IsProbabilityMeasure μ] {m : ℕ} {k y : Fin (m + 1) → Ω → ℝ}
    (hk : ∀ i ω, 0 < k i ω) (hy : ∀ i ω, 0 < y i ω) (hkm : ∀ i, Measurable (k i))
    (hym : ∀ i, Measurable (y i))
    (h : Exchangeable μ fun i ω => scatterFactor (k i ω) (y i ω)) {C : Type*} {D : C → ℝ → ℝ}
    (hD : ∀ c, Slowing (D c)) {T : C → ℝ} (hT : ∀ c, 0 < T c) (j : Fin m) :
    μ.real {ω | ∃ c, highest (fun i : Fin m => scatterFactor (k i.castSucc ω) (y i.castSucc ω)) j *
      D c (T c) < castDamage (D c) (T c) (k (Fin.last m) ω) (y (Fin.last m) ω)} ≤
        ((j : ℝ) + 1) / (m + 1) := by
  refine le_trans (measureReal_mono fun ω hω => ?_) (next_cast h (fun i =>
    (measurable_const.div (hkm i)).max (measurable_const.div (hym i))) j)
  obtain ⟨c, hc⟩ := hω
  have h1 := hc.trans_le (castDamage_le_scatterFactor (hD c) (hT c) (hk _ ω) (hy _ ω))
  exact lt_of_mul_lt_mul_right h1 ((hD c).nonneg (hT c))

/-! ## Damage that follows a power of time -/

theorem log_castDamage_power {c κ T k y : ℝ} (hc : 0 < c) (hT : 0 < T) (hk : 0 < k) (hy : 0 < y) :
    Real.log (castDamage (fun t => c * t ^ κ) T k y) =
      (Real.log c + κ * Real.log T) + (-κ * Real.log k + -(1 - κ) * Real.log y) := by
  have h1 : 0 < y / k * T := by positivity
  rw [castDamage, Real.log_div (mul_pos hc (Real.rpow_pos_of_pos h1 _)).ne' hy.ne',
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos h1 _).ne', Real.log_rpow h1,
    Real.log_mul (div_pos hy hk).ne' hT.ne', Real.log_div hy.ne' hk.ne']
  ring

/-- **G7 (the scatter of the damage).** If the damage at the point grows as the power `κ` of time in
the reference metal, the variance of the logarithm of the damage follows exactly from the variances
of the logarithms of the two ratios and their covariance. The life ratio counts with `κ` and the
ductility ratio with `1 - κ`. This holds for any joint distribution of the two with finite
variances of the logarithms, and for any power. -/
theorem power_variance [IsProbabilityMeasure μ] {c κ T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {k y : Ω → ℝ} (hk : ∀ ω, 0 < k ω) (hy : ∀ ω, 0 < y ω)
    (hk2 : MemLp (fun ω => Real.log (k ω)) 2 μ) (hy2 : MemLp (fun ω => Real.log (y ω)) 2 μ) :
    Var[fun ω => Real.log (castDamage (fun t => c * t ^ κ) T (k ω) (y ω)); μ] =
      κ ^ 2 * Var[fun ω => Real.log (k ω); μ] + (1 - κ) ^ 2 * Var[fun ω => Real.log (y ω); μ] +
        2 * κ * (1 - κ) * cov[fun ω => Real.log (k ω), fun ω => Real.log (y ω); μ] := by
  have h1 := hk2.const_mul (-κ)
  have h2 := hy2.const_mul (-(1 - κ))
  simp_rw [fun ω => log_castDamage_power (κ := κ) hc hT (hk ω) (hy ω)]
  have h3 : AEStronglyMeasurable
      (fun ω => -κ * Real.log (k ω) + -(1 - κ) * Real.log (y ω)) μ :=
    (h1.add h2).aestronglyMeasurable
  rw [variance_const_add h3, variance_fun_add h1 h2,
    variance_const_mul, variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- **The least scatter.** `V` and `W` are the variances of the logarithms of the life ratio and the
ductility ratio, and `C` is their covariance. The variance of `power_variance` is lowest at the
weight `(W - C) / (V + W - 2 C)`. If the two logarithms are negatively correlated, this weight lies
between 0 and 1, and the variance there is lower than each of the two. -/
theorem least_scatter {V W C : ℝ} (h : 0 < V + W - 2 * C) :
    (∀ κ, κ ^ 2 * V + (1 - κ) ^ 2 * W + 2 * κ * (1 - κ) * C = (V * W - C ^ 2) / (V + W - 2 * C) +
      (V + W - 2 * C) * (κ - (W - C) / (V + W - 2 * C)) ^ 2) ∧
    (0 < V → 0 < W → C < 0 → (W - C) / (V + W - 2 * C) ∈ Ioo 0 1 ∧
      (V * W - C ^ 2) / (V + W - 2 * C) < min V W) := by
  refine ⟨fun κ => ?_, fun hV hW hC => ⟨⟨div_pos (by linarith) h, ?_⟩, lt_min ?_ ?_⟩⟩
  · field_simp
    ring
  · rw [div_lt_one h]
    linarith
  · rw [div_lt_iff₀ h]
    nlinarith [sq_pos_of_pos (by linarith : 0 < V - C)]
  · rw [div_lt_iff₀ h]
    nlinarith [sq_pos_of_pos (by linarith : 0 < W - C)]

end Part9
