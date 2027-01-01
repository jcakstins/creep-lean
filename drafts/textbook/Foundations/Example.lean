module

public import Foundations.CrackTipParameter
public import Foundations.DislocationCreep
public import Foundations.Evaluation
public import Foundations.GrowingCrack
public import Foundations.Life
public import Foundations.StationaryCrack
public import Foundations.StrongerHeat
public import Foundations.Temperature

/-!
# Cases with numbers

The conditions of the theorems can be met together.
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

namespace Foundations

/-- Rates 1 and 8 at the stresses 1 and 2 give the exponent 3. -/
theorem Example.twoTests_applied : (3 : ℝ) = log (8 / 1) / log (2 / 1) :=
  twoTests (A := 1) one_pos one_pos two_pos (by norm_num) (by norm_num)
    (by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]; norm_num)

/-- A Norton law with the exponent 5 between the stresses 1 and 2: the mean exponent is 5. -/
theorem Example.exponent_applied :
    (∫ x in log 1..log 2, exponent (fun s => 3 * s ^ (5 : ℝ)) (exp x)) / (log 2 - log 1)
      = log (3 * 2 ^ (5 : ℝ) / (3 * 1 ^ (5 : ℝ))) / log (2 / 1) := by
  have e : (fun x => log (3 * exp x ^ (5 : ℝ))) = fun x => log 3 + 5 * x := by
    funext x
    rw [log_mul three_ne_zero (by positivity), log_rpow (exp_pos x), log_exp]
  refine (meanExponent (f := fun s => 3 * s ^ (5 : ℝ)) one_pos two_pos (by norm_num) (by positivity)
    (by positivity) (fun x _ => ?_) ?_).2
  · simp only [e]; fun_prop
  · simp only [norton three_pos (exp_pos _)]; exact continuousOn_const

/-- Two independent rates whose logarithms are normally distributed with the standard deviation 1,
and stresses that differ by the factor `e`: the standard deviation of the exponent is `√2`. -/
theorem Example.errorOfExponent_applied : √(Var[fun ω : ℝ × ℝ => (ω.2 - ω.1) / 1;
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

/-- Independent, normally distributed errors of three tests, with the standard deviation 1. -/
abbrev Example.errors : Measure (Fin 3 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- These errors meet the conditions of `slopeError` and of `residualVariance`. -/
theorem Example.errors_meet :
    (∀ i, MemLp (fun ω : Fin 3 → ℝ => ω i) 2 Example.errors) ∧
      (∀ i, ∫ ω, ω i ∂Example.errors = 0) ∧
      (∀ i, Var[fun ω : Fin 3 → ℝ => ω i; Example.errors] = 1 ^ 2) ∧
      ∀ i j, i ≠ j → IndepFun (fun ω : Fin 3 → ℝ => ω i) (fun ω => ω j) Example.errors := by
  have p : ∀ i : Fin 3, MeasurePreserving (Function.eval i) Example.errors (gaussianReal 0 1) :=
    fun i => measurePreserving_eval _ i
  have m : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  refine ⟨fun i => m.comp_measurePreserving (p i), fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have z := integral_map (p i).aemeasurable (f := id) (by fun_prop)
    rw [(p i).map_eq, show ∫ y, id y ∂gaussianReal 0 1 = 0 from integral_id_gaussianReal] at z
    simpa using z.symm
  · have v : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
    rw [← (p i).variance_fun_comp (f := id) aemeasurable_id] at v; simpa using v
  · exact (iIndepFun_pi (X := fun _ : Fin 3 => id) fun _ => aemeasurable_id).indepFun hij

/-- Sum of the squares of the distances of 0, 1 and 2 from their mean. -/
theorem Example.three_squares : squares (![0, 1, 2] : Fin 3 → ℝ) = 2 := by
  simp [squares, mean, Fin.sum_univ_three]; norm_num

/-- Three tests at 0, 1 and 2 with these errors. The slope has the mean 5 and the standard deviation
`1 / √2`. -/
theorem Example.slopeError_applied :
    √(Var[fun ω : Fin 3 → ℝ => slope ![0, 1, 2] (fun i => 3 + 5 * ![0, 1, 2] i + ω i);
      Example.errors]) = 1 / √2 := by
  obtain ⟨m, z, v, ind⟩ := Example.errors_meet
  have r := (slopeError (x := ![0, 1, 2]) (a := 3) (b := 5) zero_le_one
    (by rw [Example.three_squares]; norm_num) m z v ind).2
  rw [r, Example.three_squares]

/-- The residuals of the same tests: the sum of their squares, divided by `3 - 2`, has the mean 1. -/
theorem Example.residualVariance_applied :
    ∫ ω, (∑ i, residual ![0, 1, 2] (fun i => 3 + 5 * ![0, 1, 2] i + ω i) i ^ 2) /
      (Fintype.card (Fin 3) - 2) ∂Example.errors = 1 := by
  obtain ⟨m, z, v, ind⟩ := Example.errors_meet
  have r := residualVariance (x := ![0, 1, 2]) (a := 3) (b := 5) (by norm_num)
    (by rw [Example.three_squares]; norm_num) m z v ind
  rw [r, one_pow]

/-- The points (0, 0), (1, 1) and (2, 3). The line of least squares has the slope 3/2, and the sum of
the squares of the distances is 1/6. No other line has a smaller one. -/
theorem Example.leastSquares_applied (a b : ℝ) :
    1 / 6 ≤ (0 - a) ^ 2 + (1 - (a + b)) ^ 2 + (3 - (a + b * 2)) ^ 2 := by
  have h := leastSquares (![0, 1, 2] : Fin 3 → ℝ) ![0, 1, 3]
    (by rw [Example.three_squares]; norm_num) a b
  have r : ∑ i, residual (![0, 1, 2] : Fin 3 → ℝ) ![0, 1, 3] i ^ 2 = 1 / 6 := by
    simp [residual, slope, Example.three_squares, mean, Fin.sum_univ_three]; norm_num
  rw [r] at h
  simpa [Fin.sum_univ_three] using h

/-- Dislocations with the density `σ²` and the velocity `σ`, all constants 1. -/
theorem Example.exponent_applied_2 : ∀ σ > 0, σ ^ 2 * 1 * σ = 1 / (1 ^ 2 * 1 ^ 2) * σ ^ 3 ∧
    exponent (fun σ => σ ^ 2 * 1 * σ) σ = 3 :=
  cubic (ρ := fun σ => σ ^ 2) (v := fun σ => σ) one_pos one_pos one_pos one_pos
    (fun σ _ => sq_nonneg σ) (fun _ _ => rfl) (fun σ h => by rw [sqrt_sq h.le]; ring)
    (fun σ _ => by ring)

/-- A bar: the stress is the load, the strain rate the fifth power of the stress. -/
theorem Example.displacementRate_applied :
    ∀ P : ℝ, P > 0 → |P| ^ (5 : ℝ) = |1| ^ (5 : ℝ) * P ^ (5 : ℝ) :=
  displacementRate (w := fun P => |P| ^ (5 : ℝ)) LinearMap.id (1 : ℝ) LinearMap.id
    (fun s : ℝ => |s| ^ (5 : ℝ)) LinearMap.id
    (fun c hc s => by
      rw [smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos hc, mul_rpow hc.le (abs_nonneg s)])
    ⟨1, |1| ^ (5 : ℝ), rfl, rfl⟩
    (fun P _ s v hs hv => by simp only [LinearMap.id_apply, smul_eq_mul, mul_one] at *; rw [hv, hs])

/-- Uniform tension with the stress 1 in the direction `y`, the velocities `-x` and `y`, and a
uniform density of the creep power meet the conditions of `rectangle`. -/
theorem Example.rectangle_applied :
    (∫ y in (0 : ℝ)..1, ((1 : ℝ) -
        (0 * dx (fun p => -p.1) (1, y) + 0 * dx (fun p => p.2) (1, y)))) -
      (∫ x in (0 : ℝ)..1, (0 * dx (fun p => -p.1) (x, 1) + 1 * dx (fun p => p.2) (x, 1))) -
      (∫ y in (0 : ℝ)..1, ((1 : ℝ) -
        (0 * dx (fun p => -p.1) (0, y) + 0 * dx (fun p => p.2) (0, y)))) +
      (∫ x in (0 : ℝ)..1, (0 * dx (fun p => -p.1) (x, 0) + 1 * dx (fun p => p.2) (x, 0))) =
      0 := by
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

/-- Tension that grows from zero to 1, with the exponent `n = 3` and `A = 1`: the work of the
stress on the creep rate is 3/4. -/
theorem Example.densityOfWay_applied :
    ∫ τ in (0 : ℝ)..1, ∑ i, ∑ j, (τ • !![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0]) i j * deriv
      (fun τ : ℝ => creepRate 1 3 (τ • !![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0]) i j) τ = 3 / 4 := by
  let s : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  have unit : creepRate 1 3 s 0 0 = 1 := by simpa using creepRate_tension 1 3 one_pos
  have hm : mises s ≠ 0 := by
    intro h
    have : creepRate 1 3 s 0 0 = 0 := by
      rw [creepRate, h, zero_rpow (by norm_num)]; simp
    linarith
  have h := densityOfWay 1 (n := 3) three_pos zero_le_one (S := fun τ : ℝ => τ • s) (s := s)
    (zero_smul ℝ s) (one_smul ℝ s)
    (fun i j => by simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop)
    (fun τ _ i j => by simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop)
    (fun τ hτ => by rw [mises_smul hτ.1.le]; exact mul_ne_zero hτ.1.ne' hm) ?_
  · rw [show (3 / 4 : ℝ) = 3 / (3 + 1) * ∑ i, ∑ j, s i j * creepRate 1 3 s i j by
      simp only [Fin.sum_univ_three, unit]; simp [s]; norm_num]
    exact h
  · have c : Continuous fun τ : ℝ => ∑ i, ∑ j, τ * s i j * (3 * τ ^ 2 * creepRate 1 3 s i j) := by
      fun_prop
    refine (c.intervalIntegrable 0 1).congr fun τ hτ => ?_
    rw [uIoc_of_le zero_le_one] at hτ
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : (fun τ : ℝ => creepRate 1 3 (τ • s) i j) =ᶠ[𝓝 τ] fun τ =>
      τ ^ 3 * creepRate 1 3 s i j := by
      filter_upwards [lt_mem_nhds hτ.1] with q hq
      rw [creepRate_smul 1 3 hq, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]; rfl
    have d := ((hasDerivAt_pow 3 τ).mul_const (creepRate 1 3 s i j)).deriv
    rw [e.deriv_eq, d]; simp

/-- Uniform tension 1 in the direction `y` in plane strain, with the exponent `n = 3` and `A = 1`:
the stress across the plane is 1/2, the velocities are `-9/16 x` and `9/16 y`. All conditions of
`rectangleOfLaw` are met. -/
theorem Example.rectangleOfLaw_applied (density' : ℝ)
    (h : density' = density 1 3 !![0, 0, 0; 0, 1, 0; 0, 0, 1 / 2]) :
    (∫ y in (0 : ℝ)..1, (density' -
        ((0 : ℝ) * dx (fun p => -(9 / 16) * p.1) (1, y) + 0 * dx (fun p => 9 / 16 * p.2) (1, y)))) -
      (∫ x in (0 : ℝ)..1,
        ((0 : ℝ) * dx (fun p => -(9 / 16) * p.1) (x, 1) + 1 * dx (fun p => 9 / 16 * p.2) (x, 1))) -
      (∫ y in (0 : ℝ)..1, (density' -
        ((0 : ℝ) * dx (fun p => -(9 / 16) * p.1) (0, y) + 0 * dx (fun p => 9 / 16 * p.2) (0, y)))) +
      (∫ x in (0 : ℝ)..1,
        ((0 : ℝ) * dx (fun p => -(9 / 16) * p.1) (x, 0) + 1 * dx (fun p => 9 / 16 * p.2) (x, 0))) =
      0 := by
  subst h
  have m : mises !![(0 : ℝ), 0, 0; 0, 1, 0; 0, 0, 1 / 2] ^ (2 : ℝ) = 3 / 4 := by
    rw [rpow_two, mises, sq_sqrt (by positivity)]
    simp [deviator, Fin.sum_univ_three, Matrix.trace_fin_three]; norm_num
  have e₁ : ∀ p a : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => -(9 / 16 : ℝ) * p.1) p a
    = -(9 / 16) * a.1 := by
    intro p a
    have h : HasFDerivAt (fun p : ℝ × ℝ => -(9 / 16 : ℝ) * p.1)
      ((-(9 / 16) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_mul _
    rw [h.fderiv]; simp
  have e₂ : ∀ p a : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => (9 / 16 : ℝ) * p.2) p a = 9 / 16 * a.2 := by
    intro p a
    have h : HasFDerivAt (fun p : ℝ × ℝ => (9 / 16 : ℝ) * p.2)
      ((9 / 16 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd.const_mul _
    rw [h.fderiv]; simp
  have rate : creepRate 1 3 !![(0 : ℝ), 0, 0; 0, 1, 0; 0, 0, 1 / 2] =
      !![-(9 / 16), 0, 0; 0, 9 / 16, 0; 0, 0, 0] := by
    rw [creepRate, show (3 : ℝ) - 1 = 2 by norm_num, m]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [deviator, Matrix.trace_fin_three] <;> norm_num
  exact rectangleOfLaw 1 three_pos isOpen_univ (s₁₁ := fun _ => 0) (s₁₂ := fun _ => 0)
    (s₂₂ := fun _ => 1) (s₃₃ := fun _ => 1 / 2) (u₁ := fun p => -(9 / 16) * p.1)
    (u₂ := fun p => 9 / 16 * p.2) (S := fun _ => !![0, 0, 0; 0, 1, 0; 0, 0, 1 / 2]) (fun _ => rfl)
    contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const (by fun_prop) (by fun_prop)
    (fun p _ h => by rw [h, zero_rpow two_ne_zero] at m; norm_num at m)
    (fun p _ => by simp [dx, dy])
    (fun p _ => by rw [rate]; simp only [dx, dy, e₁, e₂]; norm_num [Matrix.of_apply])
    (Or.inl fun p _ => by rw [rate]; simp) (subset_univ _)

/-- Stress in a cantilever between `y = -1` and `y = 1` in plane stress, loaded by a transverse
force at its end `x = 0`. -/
def Example.beam (p : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p.1 * p.2, (1 - p.2 ^ 2) / 2, 0; (1 - p.2 ^ 2) / 2, 0, 0; 0, 0, 0]

/-- Velocity along the cantilever for the creep law with `A = 1` and `n = 1`. -/
def Example.along (p : ℝ × ℝ) : ℝ := p.1 ^ 2 * p.2 / 2 + 3 / 2 * p.2 - 5 / 12 * p.2 ^ 3

/-- Velocity across the cantilever. -/
def Example.across (p : ℝ × ℝ) : ℝ := -(p.1 * p.2 ^ 2 / 4) - p.1 ^ 3 / 6

/-- A cantilever with shear and bending, for `n = 1` and `A = 1`. The rectangle is from `x = 1` to 2
and from `y = 0` to 1/2. The stress differs from point to point. The upper side contributes 9/32,
and the other three sides together cancel it. -/
theorem Example.rectangleOfLaw_applied_2 :
    (∫ y in (0 : ℝ)..(1 / 2),
      (density 1 1 (Example.beam (2, y))
      - (2 * y * dx Example.along (2, y) + (1 - y ^ 2) / 2 * dx Example.across (2, y))))
      - (∫ x in (1 : ℝ)..2,
      ((1 - (1 / 2) ^ 2) / 2 * dx Example.along (x, 1 / 2) + 0 * dx Example.across (x, 1 / 2)))
      - (∫ y in (0 : ℝ)..(1 / 2),
      (density 1 1 (Example.beam (1, y))
      - (1 * y * dx Example.along (1, y) + (1 - y ^ 2) / 2 * dx Example.across (1, y))))
      + (∫ x in (1 : ℝ)..2,
      ((1 - 0 ^ 2) / 2 * dx Example.along (x, 0) + 0 * dx Example.across (x, 0))) = 0 ∧
    ∫ x in (1 : ℝ)..2,
      ((1 - (1 / 2) ^ 2) / 2 * dx Example.along (x, 1 / 2) + 0 * dx Example.across (x, 1 / 2))
      = 9 / 32 := by
  have X : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    fun _ => hasFDerivAt_fst
  have Y : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun _ => hasFDerivAt_snd
  have d₁ : ∀ p a : ℝ × ℝ, fderiv ℝ Example.along p a
    = p.1 * p.2 * a.1 + (p.1 ^ 2 / 2 + 3 / 2 - 5 / 4 * p.2 ^ 2) * a.2 := by
    intro p a
    have h := ((((((X p).pow 2).mul (Y p)).mul_const (1 / 2)).add ((Y p).const_mul (3 / 2))).sub
      (((Y p).pow 3).const_mul (5 / 12))).congr_of_eventuallyEq (f₁ := Example.along)
        (Eventually.of_forall fun q => by simp [Example.along]; ring)
    rw [h.fderiv]; simp; ring
  have d₂ : ∀ p a : ℝ × ℝ, fderiv ℝ Example.across p a = (-(p.2 ^ 2 / 4) - p.1 ^ 2 / 2) * a.1
    - p.1 * p.2 / 2 * a.2 := by
    intro p a
    have h := ((((X p).mul ((Y p).pow 2)).const_mul (-1 / 4)).sub
      (((X p).pow 3).const_mul (1 / 6))).congr_of_eventuallyEq
      (f₁ := Example.across) (Eventually.of_forall fun q => by simp [Example.across]; ring)
    rw [h.fderiv]; simp; ring
  have s₁ : ∀ p a : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => p.1 * p.2) p a = p.1 * a.2 + p.2 * a.1 := by
    intro p a
    have h : HasFDerivAt (fun p : ℝ × ℝ => p.1 * p.2) _ p := (X p).mul (Y p)
    rw [h.fderiv]; simp
  have s₂ : ∀ p a : ℝ × ℝ, fderiv ℝ (fun p : ℝ × ℝ => (1 - p.2 ^ 2) / 2) p a = -(p.2 * a.2) := by
    intro p a
    have h := ((((Y p).pow 2).const_sub 1).mul_const (1 / 2)).congr_of_eventuallyEq
      (f₁ := fun p : ℝ × ℝ => (1 - p.2 ^ 2) / 2) (Eventually.of_forall fun q => by ring)
    rw [h.fderiv]; simp; ring
  have rate : ∀ p, creepRate 1 1 (Example.beam p) =
      !![p.1 * p.2, 3 / 4 * (1 - p.2 ^ 2), 0; 3 / 4 * (1 - p.2 ^ 2), -(p.1 * p.2 / 2), 0;
        0, 0, -(p.1 * p.2 / 2)] := by
    intro p
    rw [creepRate, sub_self, rpow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Example.beam, deviator, Matrix.trace_fin_three] <;> ring
  constructor
  · refine rectangleOfLaw 1 one_pos (U := {p | 0 < p.1}) (isOpen_lt continuous_const continuous_fst)
      (s₁₁ := fun p => p.1 * p.2) (s₁₂ := fun p => (1 - p.2 ^ 2) / 2) (s₂₂ := fun _ => 0)
      (s₃₃ := fun _ => 0) (S := Example.beam) (fun _ => rfl) (by fun_prop) (by fun_prop)
      contDiffOn_const contDiffOn_const (by unfold Example.along; fun_prop)
      (by unfold Example.across; fun_prop) (fun p hp h => ?_) (fun p _ => ?_) (fun p _ => ?_)
      (Or.inr fun _ _ => rfl) ?_
    · have r : 2 / 3 * (p.1 * p.2) ^ 2 + (1 - p.2 ^ 2) ^ 2 / 2 = 0 := by
        refine Eq.trans ?_ ((mises_sq (Example.beam p)).trans (by rw [h]; ring))
        simp [Example.beam, deviator, Fin.sum_univ_three, Matrix.trace_fin_three]; ring
      have hp : 0 < p.1 := hp
      have y0 : p.1 * p.2 = 0 := by nlinarith [sq_nonneg (p.1 * p.2), sq_nonneg (1 - p.2 ^ 2)]
      have y1 : (1 - p.2 ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (p.1 * p.2), sq_nonneg (1 - p.2 ^ 2)]
      rcases mul_eq_zero.1 y0 with h | h
      · exact hp.ne' h
      · rw [h] at y1; norm_num at y1
    · simp only [dx, dy, s₁, s₂]; simp
    · simp only [rate, dx, dy, d₁, d₂]
      refine ⟨by simp, by simp, ?_⟩
      simp; ring
    · rintro p ⟨h, -⟩
      rw [uIcc_of_le one_le_two] at h
      exact zero_lt_one.trans_le h.1
  · simp only [dx, d₁]
    have : ∫ x in (1 : ℝ)..2,
      ((1 - (1 / 2) ^ 2) / 2 * (x * (1 / 2) * 1 + (x ^ 2 / 2 + 3 / 2 - 5 / 4 * (1 / 2) ^ 2) * 0) +
        0 * fderiv ℝ Example.across (x, 1 / 2) (1, 0)) = ∫ x in (1 : ℝ)..2, 3 / 16 * x := by
      congr 1; funext x; ring
    rw [this, intervalIntegral.integral_const_mul, integral_id]; norm_num

/-- A stress in the direction `x` that depends on the angle, with the exponent `n = 1` and `A = 1`:
`C* = π / 2` on every circle, and the exponent of the stress is 1/2. -/
theorem Example.fieldExponent_applied : (1 / 2 : ℝ) = 1 / (1 + 1) := by
  let S : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun q =>
    (√(2 * √(q.1 ^ 2 + q.2 ^ 2) + q.1) / √(q.1 ^ 2 + q.2 ^ 2)) • !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  have unit : density 1 1 !![1, 0, 0; 0, 0, 0; 0, 0, 0] = 1 / 2 := by
    simp [density, creepRate, deviator, Fin.sum_univ_three, Matrix.trace_fin_three]; norm_num
  refine fieldExponent (A := 1) (C := π / 2) (S := S) (u := fun _ _ => 0) one_pos (by positivity)
    (fun c hc q => ?_) (fun i c hc q => by simp) ?_
  · have h1 : √((c * q.1) ^ 2 + (c * q.2) ^ 2) = c * √(q.1 ^ 2 + q.2 ^ 2) := by
      rw [show (c * q.1) ^ 2 + (c * q.2) ^ 2 = c ^ 2 * (q.1 ^ 2 + q.2 ^ 2) by ring,
        sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
    have h2 : c ^ (-(1 / 2) : ℝ) = √c / c := by
      rw [rpow_neg hc.le, ← sqrt_eq_rpow, eq_div_iff hc.ne']
      nth_rw 2 [← mul_self_sqrt hc.le]
      field_simp
    simp only [S, h1, smul_smul]
    rw [show 2 * (c * √(q.1 ^ 2 + q.2 ^ 2)) + c * q.1 = c * (2 * √(q.1 ^ 2 + q.2 ^ 2) + q.1) by
        ring,
      sqrt_mul hc.le, h2, mul_div_mul_comm]
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have e : ∀ θ, integrand 1 1 S (fun _ _ => 0) r θ = 1 / (2 * r) * (2 * cos θ + cos θ ^ 2) := by
      intro θ
      have h1 : √((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r := by
        rw [show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 by
          linear_combination r ^ 2 * sin_sq_add_cos_sq θ, sqrt_sq hr.le]
      have h2 : 0 < √(2 * r + r * cos θ) / r := by
        have : 0 < 2 * r + r * cos θ := by nlinarith [neg_one_le_cos θ]
        positivity
      have h3 : (√(2 * r + r * cos θ) / r) ^ 2 = (2 + cos θ) / r := by
        rw [div_pow, sq_sqrt (by nlinarith [neg_one_le_cos θ])]; field_simp
      have h4 : ∀ (c : ℝ) (s : Matrix (Fin 3) (Fin 3) ℝ), 0 < c →
          density 1 1 (c • s) = c ^ 2 * density 1 1 s := by
        intro c s hc
        rw [density, density, creepRate_smul 1 1 hc, rpow_one]
        simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h5 : ∀ q : ℝ × ℝ, dx (fun _ => (0 : ℝ)) q = 0 := fun q => by simp [dx]
      simp only [integrand, S, h1, h5, mul_zero, Finset.sum_const_zero, sub_zero]
      rw [h4 _ _ h2, unit, h3]; field_simp
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ : ℝ => 2 * cos θ).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => cos θ ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
    simp; field_simp

/-- Exponent 5 of the creep law, `C* = 2`: on every circle the integral over the angle is `2 / r`.
The exponent of the stress is 1/6. -/
theorem Example.stationaryExponent_applied : (1 / 6 : ℝ) = 1 / (5 + 1) := by
  refine stationaryExponent (C := 2) (I := 2) (F := fun r => 2 / r) (by norm_num) two_ne_zero
    two_ne_zero ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    field_simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    norm_num; field_simp

/-- Exponent 5 of the creep law at a growing tip: the exponent 1/4 of the stress meets all
conditions. -/
theorem Example.growingExponent_applied : (1 / 4 : ℝ) = 1 / (5 - 1) := by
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
theorem Example.thresholdReversed_applied :
    (3 : ℝ) * 7 / (7 - 2) < 3 * (7 / 1.25) / (7 / 1.25 - 2) :=
  thresholdReversed three_pos two_pos (by norm_num) (by norm_num)

/-- The exponent `-x` decreases with the logarithm of the stress `x`. -/
theorem Example.strongerNotSmaller_applied :
    deriv (fun x : ℝ => -(x ^ 2 / 2)) 2 ≤ deriv (fun x : ℝ => -((x - 1) ^ 2 / 2)) 2 := by
  have h : deriv (fun x : ℝ => -(x ^ 2 / 2)) = fun x => -x := by
    funext x
    simp
  refine strongerNotSmaller (f := fun x => -(x ^ 2 / 2)) (a := 1) (b := 3) zero_le_one
    (fun _ _ => rfl) ?_ ⟨by norm_num, by norm_num⟩
  rw [h]; exact fun _ _ _ _ h => neg_le_neg h

/-- The creep rate `2 |σ| ^ 3`, which is the same in tension and in compression. At positive
stresses it meets the condition with `m = 1`, and its exponent is 3. -/
theorem Example.scalingExponent_applied : ∀ σ, exponent (fun σ => 2 * |σ| ^ 3) σ = 1 + 2 :=
  scalingExponent (m := 1)
    (fun σ h => by rw [abs_of_pos h, show (1 : ℝ) + 2 = (3 : ℕ) by norm_num, rpow_natCast]; simp)
    (by simp)

/-- Dislocations with the density `(σ / 3) ^ 2`, which belongs to `b = 2`, `G = 3` and `α = 1 / 2`,
and the velocity `10 σ ^ 2`: the creep rate has the exponent 4. -/
theorem Example.quartic_applied :
    ∀ σ > 0, exponent (fun σ => (σ / 3) ^ 2 * 2 * (5 * 2 * σ ^ 2)) σ = 4 :=
  quartic (b := 2) (G := 3) (M := 5) (α := 1 / 2) (ρ := fun σ => (σ / 3) ^ 2)
    (v := fun σ => 5 * 2 * σ ^ 2) two_pos (by norm_num) (fun _ _ => rfl)
    (fun σ h => by rw [sqrt_sq (by positivity)]; ring) (fun _ _ => rfl)

/-- A plate of the thickness 2 with a crack of the length 1. The displacement rate is the square of
the crack length times the third power of the load. Under the load 2 its derivative with respect to
the crack length is 16, and `C*` is 4. -/
theorem Example.cStar_applied :
    HasDerivAt (fun a : ℝ => (∫ x in (0 : ℝ)..2, a ^ 2 * x ^ (3 : ℝ)) / 2) 4 1 := by
  have rate : HasDerivAt (fun a : ℝ => a ^ 2 * (2 : ℝ) ^ (3 : ℝ)) 16 1 := by
    refine ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _).congr_deriv ?_
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]; norm_num
  exact (cStar (B := 2) (by norm_num) two_pos rate).congr_deriv (by norm_num)

/-- Tension in the direction `x` that is equal to the coordinate `x`, with the exponent `n = 3` and
`A = 1`. At `x = 2` the density of the creep power rises by 24 per length. This is the stress 2
times the rise of the creep rate, which is 12 per length. -/
theorem Example.densityOfLaw_applied :
    dx (fun q => density 1 3 (q.1 • !![1, 0, 0; 0, 0, 0; 0, 0, 0])) (2, 0) = ∑ i, ∑ j,
      ((2 : ℝ) • !![1, 0, 0; 0, 0, 0; 0, 0, 0]) i j *
        dx (fun q => creepRate 1 3 (q.1 • !![1, 0, 0; 0, 0, 0; 0, 0, 0]) i j) (2, 0) ∧
    dx (fun q => density 1 3 (q.1 • !![1, 0, 0; 0, 0, 0; 0, 0, 0])) (2, 0) = 24 := by
  let s : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  have hm : mises s = 1 := by
    rw [mises, sqrt_eq_one]
    simp [s, deviator, Fin.sum_univ_three, Matrix.trace_fin_three]
    norm_num
  refine ⟨densityOfLaw 1 (n := 3) three_pos (S := fun q => q.1 • s) (p := (2, 0))
    (fun i j => by simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop)
    (by rw [mises_smul zero_le_two, hm]; norm_num), ?_⟩
  have e : (fun q : ℝ × ℝ => density 1 3 (q.1 • s)) =ᶠ[𝓝 (2, 0)] fun q => 3 / 4 * q.1 ^ 4 := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds (zero_lt_two' ℝ))] with q hq
    rw [density_eq 1 3 (sqrt_nonneg _) three_pos, mises_smul hq.le, hm, mul_one, show (3 : ℝ) + 1
      = (4 : ℕ) by norm_num,
      rpow_natCast]; norm_num
  have d : HasFDerivAt (fun q : ℝ × ℝ => 3 / 4 * q.1 ^ 4) _ (2, 0) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((2 : ℝ), (0 : ℝ)))).pow 4).const_mul (3 / 4)
  rw [dx, e.fderiv_eq, d.fderiv]; norm_num

/-- The stress is `12 / √ξ` at the distance `ξ` ahead of a tip that moves with the speed 2. At the
time 3 the tip is 4 away from the point `X = 10`. There the field falls by 3/4 per length, and the
stress at this point rises by 3/2 per time. -/
theorem Example.fixedPoint_applied : HasDerivAt (fun t : ℝ => 12 / √(10 - 2 * t)) (3 / 2) 3 := by
  have h : √(10 - 2 * 3 : ℝ) = 2 := by
    rw [show (10 - 2 * 3 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  have field : HasDerivAt (fun ξ : ℝ => 12 / √ξ) (-(3 / 4)) (10 - 2 * 3) := by
    refine ((hasDerivAt_const _ (12 : ℝ)).div (hasDerivAt_sqrt (by norm_num))
      (by rw [h]; norm_num)).congr_deriv ?_
    rw [h]; norm_num
  exact (fixedPoint (σ := fun ξ => 12 / √ξ) (v := 2) (X := 10) (t := 3) field).congr_deriv
    (by norm_num)

/-- The stress `x / (x² + y²)` falls with the first power of the distance. At the point (1, 2) its
slope is 3/25, and at (2, 4) a quarter of this. -/
theorem Example.slopeOfField_applied :
    deriv (fun x : ℝ => x / (x ^ 2 + 4 ^ 2)) 2 = 3 / 100 := by
  have h := slopeOfField (σ := fun x y : ℝ => x / (x ^ 2 + y ^ 2)) (p := 1) two_pos
    (fun x y => by rw [rpow_neg_one, show (2 * x) ^ 2 + (2 * y) ^ 2 = 4 * (x ^ 2 + y ^ 2) by ring,
      mul_div_mul_comm]; norm_num) 1 2
  have d : HasDerivAt (fun x : ℝ => x / (x ^ 2 + 2 ^ 2)) (3 / 25) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).div ((hasDerivAt_pow 2 (1 : ℝ)).add_const _)
      (by norm_num)).congr_deriv (by norm_num)
  rw [d.deriv, show (-1 - 1 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, rpow_intCast] at h
  norm_num at h ⊢

/-- The tension `x / (x² + y²)` along `x` falls with the first power of the distance. From the point
(1, 2) to (2, 4) the rate of the elastic strain along `x` for `E = 1` and `v = 1` falls to a
quarter, and the creep rate for `A = 1` and `n = 3` to an eighth. -/
theorem Example.growingPowers_applied :
    -1 * deriv (fun x : ℝ => x / (x ^ 2 + 4 ^ 2)) 2 =
      1 / 4 * (-1 * deriv (fun x : ℝ => x / (x ^ 2 + 2 ^ 2)) 1) ∧
    creepRate 1 3 !![2 / (2 ^ 2 + 4 ^ 2), 0, 0; 0, 0, 0; 0, 0, 0] 0 0 =
      1 / 8 * creepRate 1 3 !![1 / (1 ^ 2 + 2 ^ 2), 0, 0; 0, 0, 0; 0, 0, 0] 0 0 := by
  obtain ⟨h, c, -⟩ := growingPowers
    (σ := fun x y => !![x / (x ^ 2 + y ^ 2), 0, 0; 0, 0, 0; 0, 0, 0]) (r := 2) (p := 1) two_pos
    (fun x y => by
      rw [rpow_neg_one, show (2 * x) ^ 2 + (2 * y) ^ 2 = 4 * (x ^ 2 + y ^ 2) by ring,
        mul_div_mul_comm]
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num)
    !![1, 0, 0; 0, 0, 0; 0, 0, 0] 1 1 3 1 1 2
  constructor
  · rw [show (-1 - 1 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, rpow_intCast] at h
    norm_num [Fin.sum_univ_three] at h ⊢
  · have c := congrFun (congrFun c 0) 0
    rw [Matrix.smul_apply, smul_eq_mul] at c
    norm_num at c ⊢
    exact c

/-- A creep rate proportional to the square of the temperature, at 1000 K: the apparent activation
energy is `2 R T`, here 16.628 kJ/mol. -/
theorem Example.energy_eq_applied : energy 8.314 (fun T => T ^ 2) 1000 = 16628 := by
  have d : HasDerivAt (fun T : ℝ => log (T ^ 2)) (2 / 1000) 1000 :=
    ((hasDerivAt_pow 2 (1000 : ℝ)).log (by norm_num)).congr_deriv (by norm_num)
  rw [energy_eq (by norm_num) d.differentiableAt, d.deriv]
  norm_num

end Foundations
