module

public import StrengthNotes.RapidChange
public import StrengthNotes.Relaxation
public import StrengthNotes.Temperature
public import StrengthEvolution.EqualState

/-!
# Cases with numbers

The conditions of the theorems can be met together, and the numbers of the exercises.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthNotes

/-- One curve: `QD = 375`, `θ = 47`, `k = 3` and seven powers of the ratio. The activation energy at
constant ratio is 234. -/
theorem Example.oneCurve_applied : ∃ Φ : ℝ → ℝ, ∀ T ∈ Icc (850 : ℝ) 950, ∀ x : ℝ,
    -375 / (0.008314 * T) + 3 * x + (fun u => 7 * u) (x - 47 / (0.008314 * T))
      = -(375 - 3 * 47) / (0.008314 * T) + Φ (x - 47 / (0.008314 * T)) :=
  have p {T : ℝ} (h : T ∈ Icc (850 : ℝ) 950) : T ≠ 0 := by linarith [h.1] |> fun h : 0 < T => h.ne'
  oneCurve (d := fun T => -375 / (0.008314 * T)) (s := fun T => 47 / (0.008314 * T))
    (F := fun u => 7 * u) (by norm_num) (by norm_num)
    (fun T h => StressExponent.inverse 375 (by norm_num) (p h))
    (fun T h => by simpa using StressExponent.inverse (-47) (c := 0.008314) (by norm_num) (p h))

/-- Two parallel power laws with the exponents 1 and 6 and the activation energies 140 and 540:
`θ = 80`. -/
theorem Example.twoPowerLaws_applied : ∃ (c : ℝ) (Φ : ℝ → ℝ), ∀ T x : ℝ,
    log (exp (0 - 140 / (0.008314 * T) + 1 * x) + exp (0 - 540 / (0.008314 * T) + 6 * x))
      = -(140 - 1 * 80) / (0.008314 * T) + Φ (x - (c + 80 / (0.008314 * T))) := by
  obtain ⟨c, Φ, h⟩ := twoPowerLaws (A₁ := 0) (A₂ := 0) (Q₁ := 140) (Q₂ := 540) (m₁ := 1) (m₂ := 6)
    (Rg := 0.008314) (by norm_num)
  refine ⟨c, Φ, fun T x => ?_⟩
  have := (h T).1 x
  norm_num at this ⊢
  exact this

/-- Constant density and strength: `ln F = 7 u` gives the exponent 8. -/
theorem Example.velocityOnly_applied :
    HasDerivAt (fun y : ℝ => 0 + 2 * 1 + y + (fun u => 7 * u) (y - 0)) (1 + 7) 1 :=
  velocityOnly (F := fun u => 7 * u) (by simpa using (hasDerivAt_id' ((1 : ℝ) - 0)).const_mul 7)

/-- Modulus of ferrite (Frost and Ashby) at 873 K: `θ` lies between 5.8 and 5.9 kJ/mol. -/
theorem Example.activation_value :
    (5.8 : ℝ) < 0.008314 * 873 ^ 2 * (1.09 / 1810) / (1 - 1.09 * (873 - 300) / 1810) ∧
    (0.008314 : ℝ) * 873 ^ 2 * (1.09 / 1810) / (1 - 1.09 * (873 - 300) / 1810) < 5.9 := by
  constructor <;> norm_num

/-- Exercise on the evaluation of creep rates: `θ = 5` and `QD = 405`. -/
theorem Example.twoEquations_value {θ QD : ℝ} (h₁ : 450 - 420 = θ * (12 - 6))
    (h₂ : 420 - QD = θ * (6 - 3)) : θ = 5 ∧ QD = 405 := by
  constructor <;> linarith

/-- Exercise on rapid changes of stress: the exponents 6 and 12 give `β η = 1` in one law, and
`β = 9`, `γ = 2/3` in the other. -/
theorem Example.threeEquations_value {β η b γ : ℝ} (h₁ : (1 + β * η) * 6 = 12)
    (h₂ : 6 = 3 + b * (1 - γ)) (h₃ : 12 = 3 + b) : β * η = 1 ∧ b = 9 ∧ γ = 2 / 3 := by
  have : b = 9 := by linarith
  subst this
  refine ⟨by linarith, rfl, by linarith⟩

/-- Internal stress: the creep rate `σ²` at the stress 3 has the exponent 2 and the internal stress
3/2. -/
theorem Example.internalStress_applied : (2 : ℝ) = 1 / (1 - (3 - 3 ^ 2 / 6) / 3) :=
  (internalStress (v := fun s => s ^ 2) (σ := 3) (v' := 6) (n := 2) (by norm_num) (by norm_num)
    (by norm_num) ((hasDerivAt_pow 2 3).congr_deriv (by norm_num)) (by
      have h := ((hasDerivAt_id' (log 3)).const_mul (2 : ℝ))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv (by norm_num)
      simp [log_pow])).2

/-- Same microstructure: the logarithm of the creep rate is `3 y - z`, and the microstructure
`z = max 1 (y - 2)` changes only above `y = 3`. At `y = 2` the minimum creep rate has one exponent,
and it is the 3 of the constant microstructure. -/
theorem Example.sameMicrostructure_applied :
    ∃! m : ℝ, HasDerivAt (fun y : ℝ => 3 * y - max 1 (y - 2)) m 2 := by
  have near : ∀ᶠ y : ℝ in 𝓝 2, max 1 (y - 2) = 1 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)] with y hy
    exact max_eq_left (by linarith [mem_Iio.1 hy])
  have d : HasDerivAt (fun y : ℝ => 3 * y - 1) 3 2 :=
    ((hasDerivAt_id' _).const_mul 3).sub_const 1 |>.congr_deriv (by norm_num)
  refine ⟨3, d.congr_of_eventuallyEq (near.mono fun y h => by simp only [h]),
    fun m hm => Eq.symm ?_⟩
  exact sameMicrostructure (M := fun y z => 3 * y - z) (z := fun y => max 1 (y - 2))
    (Eventually.of_forall fun _ => rfl) (near.mono fun y h => by rw [h]; norm_num) hm
    (by norm_num [d])

/-- Stress rate: `σ = 150 - 1600 t` and `ε = 0.01 t` with `E = 160000`. -/
theorem Example.stressRate_applied : HasDerivAt (fun t : ℝ => 150 - 1600 * t) (-160000 * 0.01) 0 :=
  (stressRate (ε := fun t => 0.01 * t) (c := 150 / 160000) (by norm_num) (by norm_num)
    (Eventually.of_forall fun u => by ring)
    (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 0.01)).1

/-- Follow-up: `σ = 150 - 800 t` and `ε = 0.01 t` with `E = 160000` and `Z = 2`. -/
theorem Example.followUp_applied :
    HasDerivAt (fun t : ℝ => 150 - 800 * t) (-(160000 / 2) * 0.01) 0 :=
  (followUp (ε := fun t => 0.01 * t) (c := 300 / 160000) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun u => by ring)
    (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 0.01)).1

/-- Theorem 2 of `strength-evolution` with numbers: the examples and exercises on the equation of
state and on relaxation. -/
theorem Example.exponents_value :
    (10.69 : ℝ) < 10 - 80 / 68700 * (-600) ∧ (10 : ℝ) - 80 / 68700 * (-600) < 10.7 ∧
    (10 : ℝ) - 160 / 160000 * 2000 = 8 ∧ (10.18 : ℝ) < 10.9 + 80 / 68700 * (-615) ∧
    (10.9 : ℝ) + 80 / 68700 * (-615) < 10.19 ∧ (12 : ℝ) + 150 / 150000 * (-2000) = 10 := by
  norm_num

/-- Common point of the curves `2 x` and `x` between -1 and 1. -/
theorem Example.commonPoint_applied : ∃ x ∈ Icc (-1 : ℝ) 1, 2 * x = x :=
  commonPoint (by norm_num) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)

/-- Unequal creep rates: `k = 3`, `ln F = 7 u`, and strengths with the logarithms 1 and 0. -/
theorem Example.unequalRates_applied : ((10 : ℝ) - 1 * 2) - (10 - 1 * 2) ≤ 1 * (2 - 2) := by
  have h (y : ℝ) : HasDerivAt (fun x : ℝ => 0 + 3 * x + (fun u => 7 * u) (x - y)) 10 5 :=
    ((((hasDerivAt_id' (5 : ℝ)).const_mul 3).const_add 0).add
      (((hasDerivAt_id' (5 : ℝ)).sub_const y).const_mul 7)).congr_deriv (by norm_num)
  exact unequalRates (φ := fun _ => 7) (F := fun u => 7 * u) (y₁ := 1) (y₂ := 0)
    (fun a b h => by simpa using h) (fun u => by simpa using (hasDerivAt_id' u).const_mul 7)
    monotone_const (by norm_num) (h 1) (h 0)

/-- Mean activation energy: a constant activation energy of 500 between 773 and 823 K. -/
theorem Example.meanEnergy_applied :
    0.008314 * (-500 / (0.008314 * 823) - -500 / (0.008314 * 773)) / (1 / 773 - 1 / 823)
      = (∫ _v in (1 / 823 : ℝ)..(1 / 773), (500 : ℝ)) / (1 / 773 - 1 / 823) :=
  meanEnergy (f := fun T => -500 / (0.008314 * T)) (q := fun _ => 500) (by norm_num) (by norm_num)
    (by norm_num)
    (fun T h => StressExponent.inverse 500 (by norm_num) (by linarith [h.1] : (0 : ℝ) < T).ne')
    continuousOn_const

/-- Different strength: 0.05 in the logarithm, the exponent 10, 773.15 and 823.15 K: between 52 and
54 kJ/mol. -/
theorem Example.energyPerShift_value : (52 : ℝ) < 0.008314 * 10 * 0.05 / (1 / 773.15 - 1 / 823.15) ∧
    (0.008314 : ℝ) * 10 * 0.05 / (1 / 773.15 - 1 / 823.15) < 54 := by
  constructor <;> norm_num

/-- Stationary creep with `ln ε' = 10 ln σ + ln ρ`. In the relaxation test `ln σ = -u`, and the state
`ln ρ = u ^ 2` has the rate zero at `u = 0`. The creep rate along this path has an exponent at
`u = 0`, and it is the exponent 10 at constant state. -/
theorem Example.stationary_applied (r : ℝ) :
    HasDerivAt (fun u : ℝ => 10 * -u + u ^ 2) (r * -1) 0 ↔ 10 = r := by
  refine ⟨fun path => ?_, fun h => h ▸ (((hasDerivAt_neg (0 : ℝ)).const_mul 10).add
    (hasDerivAt_pow 2 (0 : ℝ))).congr_deriv (by norm_num)⟩
  have hX : HasDerivAt (fun u : ℝ => u ^ 2) 0 0 := (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by simp)
  refine StrengthEvolution.stationary (f := fun p => 10 * p.1 + p.2.2) (g := fun p => -p.2.2)
    (x := fun u => -u) (X := fun u => u ^ 2) (Y := fun u => u ^ 2) (T := 900) (E := 1) (t := 0)
    (s := 0) (q := 0) one_ne_zero (fun a b h => by simpa using h) rfl (by fun_prop)
    ((hasDerivAt_neg 0).congr_deriv (by norm_num)) (hX.congr_deriv (by norm_num))
    (hX.congr_deriv (by norm_num)) ?_ ?_ ?_ (path.congr_deriv (by norm_num))
  · simpa using hX.const_add (10 * -(0 : ℝ))
  · simpa using ((hasDerivAt_id' (-0 : ℝ)).const_mul 10).add_const ((0 : ℝ) ^ 2)
  · simpa using hasDerivAt_const (900 : ℝ) (0 : ℝ)

end StrengthNotes
