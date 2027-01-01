module

public import StrengthEvolution.OneVariable

/-!
# Relaxation tests

The rate of the stress with and without elastic follow-up, a case in which Theorem 3 of
`strength-evolution` needs its condition, two relaxation tests at one stress, and the activation
energy from two temperatures.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthNotes

/-- **Stress rate with elastic follow-up.** The creep strain `ε` is `Z` times the decrease of the
elastic strain `σ/E`. With the creep rate `r` the stress changes at the rate `-(E/Z) r`. -/
theorem followUp {σ ε : ℝ → ℝ} {E Z r c t : ℝ} (hE : E ≠ 0) (hZ : Z ≠ 0) (hs : 0 < σ t)
    (sum : ∀ᶠ u in 𝓝 t, Z * (σ u / E) + ε u = c) (hε : HasDerivAt ε r t) :
    HasDerivAt σ (-(E / Z) * r) t ∧ HasDerivAt (fun u => log (σ u)) (-(E / Z) * r / σ t) t := by
  have a : HasDerivAt σ (-(E / Z) * r) t := by
    refine (((hε.const_sub c).const_mul (E / Z)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [sum] with u h
    rw [← h]
    field_simp
    ring
  exact ⟨a, a.log hs.ne'⟩

/-- **Stress rate at constant total strain.** The sum of the elastic strain `σ/E` and the creep
strain `ε` is constant. -/
theorem stressRate {σ ε : ℝ → ℝ} {E r c t : ℝ} (hE : E ≠ 0) (hs : 0 < σ t)
    (sum : ∀ᶠ u in 𝓝 t, σ u / E + ε u = c) (hε : HasDerivAt ε r t) :
    HasDerivAt σ (-E * r) t ∧ HasDerivAt (fun u => log (σ u)) (-E * r / σ t) t := by
  simpa using followUp hE one_ne_zero hs (by simpa using sum) hε

/-- Without a derivative of `ln σ` Theorem 3 of `strength-evolution` makes no statement. The law is
`ln R = x ^ 3 - X` with `x = ln σ`, and the state `X = t` increases at the rate 1. There is a
continuous stress history with the constant creep rate 1. At `t = 0` the exponent at constant state
is 0 and the slope of the creep curve is `-1`. No slope `a` of `ln σ` satisfies `n a = -b`, and
`ln σ` has no derivative. -/
theorem slopeNeeded : ∃ x : ℝ → ℝ, Continuous x ∧ (∀ t, exp (x t ^ 3 - t) = 1) ∧
    HasDerivAt (fun y : ℝ => y ^ 3 - 0) 0 (x 0) ∧ HasDerivAt (fun u : ℝ => x 0 ^ 3 - u) (-1) 0 ∧
    (∀ a : ℝ, 0 * a ≠ -(-1)) ∧ ¬DifferentiableAt ℝ x 0 := by
  have low : Tendsto (fun y : ℝ => y ^ 3) atBot atBot :=
    (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (α := ℝ) three_ne_zero).comp tendsto_neg_atBot_atTop)).congr
      fun y => show -(-y) ^ 3 = y ^ 3 by ring
  have onto : Function.Surjective fun y : ℝ => y ^ 3 :=
    (by fun_prop : Continuous fun y : ℝ => y ^ 3).surjective (tendsto_pow_atTop three_ne_zero) low
  let e := StrictMono.orderIsoOfSurjective (fun y : ℝ => y ^ 3)
    (Odd.strictMono_pow (by decide)) onto
  have cube : ∀ t, e.symm t ^ 3 = t := fun t => e.apply_symm_apply t
  have zero : e.symm 0 = 0 := by simpa using cube 0
  refine ⟨e.symm, e.symm.continuous, fun t => by simp [cube], ?_, ?_, fun a => by norm_num,
    fun h => ?_⟩
  · rw [zero]; simpa using (hasDerivAt_pow 3 (0 : ℝ)).sub_const 0
  · simpa using (hasDerivAt_id (0 : ℝ)).const_sub (e.symm 0 ^ 3)
  · have one := h.hasDerivAt.pow 3
    have two : HasDerivAt (fun t : ℝ => e.symm t ^ 3) 1 0 := by
      simpa only [cube] using hasDerivAt_id' (0 : ℝ)
    have := one.unique two
    simp [zero] at this

/-- The state `1 - cos t` rises and falls. No law `X' = h(X)` describes it. -/
theorem clock :
    ¬∃ h : ℝ → ℝ, ∀ t ∈ Icc 0 (2 * π), HasDerivAt (fun t => 1 - cos t) (h (1 - cos t)) t := by
  rintro ⟨h, H⟩
  have d (t : ℝ) : HasDerivAt (fun t => 1 - cos t) (sin t) t := by
    simpa using (hasDerivAt_cos t).const_sub 1
  have p := pi_pos
  have a := (H (π / 2) ⟨by linarith, by linarith⟩).unique (d _)
  have b := (H (π / 2 + π) ⟨by linarith, by linarith⟩).unique (d _)
  rw [sin_pi_div_two] at a
  rw [sin_add_pi, sin_pi_div_two] at b
  exact StrengthEvolution.notUpDown (a := π / 2) (b := π / 2 + π) (by linarith)
    (fun t ht => H t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by rw [a]; norm_num)
    (by rw [b]; norm_num)

/-! ## Two relaxation tests -/

/-- **Common point.** Two measured curves `L₁` and `L₂` of the logarithm of the creep rate against
the logarithm of the stress are continuous from `a` to `b`. If one is not above the other at `a` and
not below it at `b`, they have a common point. -/
theorem commonPoint {L₁ L₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h₁ : ContinuousOn L₁ (Icc a b))
    (h₂ : ContinuousOn L₂ (Icc a b)) (ha : L₁ a ≤ L₂ a) (hb : L₂ b ≤ L₁ b) :
    ∃ x ∈ Icc a b, L₁ x = L₂ x := by
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc hab (h₁.sub h₂)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using ha, by simpa using hb⟩)
  exact ⟨x, hx, sub_eq_zero.1 (by simpa using e)⟩

/-- **Unequal creep rates.** One state variable, the strength with the logarithm `y`, and the creep
rate `D σ^k F(σ/s)`, where `F` increases with the ratio and the exponent does not decrease with the
stress at constant strength (`φ` is the derivative of `ln F`). Two relaxation tests at the same
stress and temperature have the exponents `n₁`, `n₂` at constant state, the slopes `n - c b` with
`c = σ/E`, and `b` from creep in the same state. If the first is not faster, its slope exceeds the
second at most by `c (b₂ - b₁)`. -/
theorem unequalRates {F φ : ℝ → ℝ} {d k x y₁ y₂ n₁ n₂ b₁ b₂ c : ℝ} (hF : StrictMono F)
    (hd : ∀ u, HasDerivAt F (φ u) u) (hφ : Monotone φ)
    (rates : d + k * x + F (x - y₁) ≤ d + k * x + F (x - y₂))
    (h₁ : HasDerivAt (fun x => d + k * x + F (x - y₁)) n₁ x)
    (h₂ : HasDerivAt (fun x => d + k * x + F (x - y₂)) n₂ x) :
    (n₁ - c * b₁) - (n₂ - c * b₂) ≤ c * (b₂ - b₁) := by
  have e {y n : ℝ} (h : HasDerivAt (fun x => d + k * x + F (x - y)) n x) : n = k + φ (x - y) := by
    have a := (((hasDerivAt_id' x).const_mul k).const_add d).add
      (HasDerivAt.comp (h := fun x => x - y) x (hd (x - y)) ((hasDerivAt_id' x).sub_const y))
    exact (h.unique a).trans (by ring)
  have o := hφ (hF.le_iff_le.1 (by linarith) : x - y₁ ≤ x - y₂)
  rw [e h₁, e h₂]
  linarith

/-- **Mean activation energy.** `f` is the logarithm of the creep rate at one stress and one state
as a function of the temperature, and `q` its activation energy, continuous from `T₁` to `T₂`. The
activation energy calculated from the two creep rates is the mean value of `q` over `v = 1/T`. -/
theorem meanEnergy {f q : ℝ → ℝ} {Rg T₁ T₂ : ℝ} (hR : Rg ≠ 0) (h₁ : 0 < T₁) (h : T₁ < T₂)
    (hf : ∀ T ∈ Icc T₁ T₂, HasDerivAt f (q T / (Rg * T ^ 2)) T) (hq : ContinuousOn q (Icc T₁ T₂)) :
    Rg * (f T₂ - f T₁) / (1 / T₁ - 1 / T₂)
      = (∫ v in (1 / T₂)..(1 / T₁), q (1 / v)) / (1 / T₁ - 1 / T₂) := by
  have h₂ : 0 < T₂ := h₁.trans h
  have le : 1 / T₂ ≤ 1 / T₁ := one_div_le_one_div_of_le h₁ h.le
  have inside : ∀ v ∈ Icc (1 / T₂) (1 / T₁), 0 < v ∧ 1 / v ∈ Icc T₁ T₂ := fun v hv => by
    have p : 0 < v := (one_div_pos.2 h₂).trans_le hv.1
    exact ⟨p, by simpa using one_div_le_one_div_of_le p hv.2,
      by simpa using one_div_le_one_div_of_le (one_div_pos.2 h₂) hv.1⟩
  have d : ∀ v ∈ uIcc (1 / T₂) (1 / T₁),
      HasDerivAt (fun v => -Rg * f (1 / v)) (q (1 / v)) v := fun v hv => by
    rw [uIcc_of_le le] at hv
    obtain ⟨p, m⟩ := inside v hv
    have a : HasDerivAt (fun v : ℝ => 1 / v) (-(v ^ 2)⁻¹) v := by simpa using hasDerivAt_inv p.ne'
    refine ((HasDerivAt.comp v (hf _ m) a).const_mul (-Rg)).congr_deriv ?_
    have := p.ne'
    field_simp
  have c : ContinuousOn (fun v => q (1 / v)) (uIcc (1 / T₂) (1 / T₁)) := by
    rw [uIcc_of_le le]
    exact hq.comp (continuousOn_const.div continuousOn_id fun v hv => (inside v hv).1.ne')
      fun v hv => (inside v hv).2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  simp only [one_div_one_div]
  ring

/-- **Different strength of two specimens.** The logarithm of the creep rate is `c(T) + n (x - y)`
with the exponent `n` and the logarithm `y` of the strength. If the specimens at `T₁` and `T₂` have
the strengths `y₁` and `y₂`, the activation energy from the two creep rates differs from that at
equal strength `y` by `Rg n (y₁ - y₂)/(1/T₁ - 1/T₂)`. -/
theorem strengthError {c : ℝ → ℝ} {Rg n x y y₁ y₂ T₁ T₂ : ℝ} :
    Rg * ((c T₂ + n * (x - y₂)) - (c T₁ + n * (x - y₁))) / (1 / T₁ - 1 / T₂)
      - Rg * ((c T₂ + n * (x - y)) - (c T₁ + n * (x - y))) / (1 / T₁ - 1 / T₂)
      = Rg * n * (y₁ - y₂) / (1 / T₁ - 1 / T₂) := by
  ring

end StrengthNotes
