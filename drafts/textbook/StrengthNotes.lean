module

public import Mathlib

/-!
# Relations for the evaluation of creep and relaxation tests

These are steps that the textbook derives. They are not in the drafts `stress-exponent` and `strength-evolution`. `x` is the logarithm of the stress,
`T` the temperature, `Rg` the gas constant, `E` Young's modulus. `θ` is the temperature dependence of a strength:
its logarithm has the derivative `-θ/(Rg T²)`.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace StrengthNotes

/-! ## Creep rates at several temperatures on one curve -/

private theorem arrhenius (Q : ℝ) {Rg T : ℝ} (hR : Rg ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T => Q / (Rg * T)) (-Q / (Rg * T ^ 2)) T := by
  have h := (hasDerivAt_inv hT).const_mul (Q / Rg)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_ <;> field_simp

/-- A strength with a constant `θ` between `T₁` and `T₂` has the logarithm `constant + θ/(Rg T)` there. -/
theorem strengthIntegral {s : ℝ → ℝ} {Rg θ T₁ T₂ : ℝ} (hR : Rg ≠ 0) (h₁ : 0 < T₁)
    (hs : ∀ T ∈ Icc T₁ T₂, HasDerivAt s (-θ / (Rg * T ^ 2)) T) :
    ∀ T ∈ Icc T₁ T₂, s T = s T₁ - θ / (Rg * T₁) + θ / (Rg * T) := by
  have p : ∀ T ∈ Icc T₁ T₂, T ≠ 0 := fun T h => (h₁.trans_le h.1).ne'
  have d : ∀ T ∈ Icc T₁ T₂, HasDerivAt (fun T => s T - θ / (Rg * T)) 0 T := fun T h =>
    ((hs T h).sub (arrhenius θ hR (p T h))).congr_deriv (sub_self _)
  intro T h
  have := constant_of_has_deriv_right_zero (fun T h => (d T h).continuousAt.continuousWithinAt)
    (fun T h => (d T (Ico_subset_Icc_self h)).hasDerivWithinAt) T h
  linarith

/-- **One curve for all temperatures.** The creep rate is `D(T) σ^k F(σ/s(T))`, `d`, `s` and `F` are the logarithms. The rate
factor has the constant activation energy `QD` and the strength the constant `θ` between `T₁` and `T₂`. Then the logarithm of
the creep rate is `-(QD - k θ)/(Rg T)` plus one function `Φ` of the ratio of stress and strength. -/
theorem oneCurve {d s F : ℝ → ℝ} {k Rg QD θ T₁ T₂ : ℝ} (hR : Rg ≠ 0) (h₁ : 0 < T₁)
    (hd : ∀ T ∈ Icc T₁ T₂, HasDerivAt d (QD / (Rg * T ^ 2)) T)
    (hs : ∀ T ∈ Icc T₁ T₂, HasDerivAt s (-θ / (Rg * T ^ 2)) T) :
    ∃ Φ : ℝ → ℝ, ∀ T ∈ Icc T₁ T₂, ∀ x,
      d T + k * x + F (x - s T) = -(QD - k * θ) / (Rg * T) + Φ (x - s T) := by
  refine ⟨fun u => k * u + F u + (d T₁ + QD / (Rg * T₁)) + k * (s T₁ - θ / (Rg * T₁)), fun T h x => ?_⟩
  have a := strengthIntegral hR h₁ hs T h
  have b := strengthIntegral (s := d) (θ := -QD) hR h₁ (fun T h => by simpa using hd T h) T h
  have e : -(QD - k * θ) / (Rg * T) = -(QD / (Rg * T)) + k * (θ / (Rg * T)) := by ring
  rw [e]
  simp only [neg_div] at b
  linear_combination b + k * a

/-- **Two parallel power laws on one curve.** Two power laws with the exponents `m₁ ≠ m₂` and the activation energies `Q₁` and
`Q₂` act in parallel. Their sum has the same form, with `θ = (Q₂ - Q₁)/(m₂ - m₁)`. The strength is the stress at which both
rates are equal. -/
theorem twoPowerLaws {A₁ A₂ Q₁ Q₂ m₁ m₂ Rg : ℝ} (hm : m₁ ≠ m₂) :
    ∃ (c : ℝ) (Φ : ℝ → ℝ), ∀ T,
      (∀ x, log (exp (A₁ - Q₁ / (Rg * T) + m₁ * x) + exp (A₂ - Q₂ / (Rg * T) + m₂ * x))
        = -(Q₁ - m₁ * ((Q₂ - Q₁) / (m₂ - m₁))) / (Rg * T) + Φ (x - (c + (Q₂ - Q₁) / (m₂ - m₁) / (Rg * T)))) ∧
      A₁ - Q₁ / (Rg * T) + m₁ * (c + (Q₂ - Q₁) / (m₂ - m₁) / (Rg * T))
        = A₂ - Q₂ / (Rg * T) + m₂ * (c + (Q₂ - Q₁) / (m₂ - m₁) / (Rg * T)) := by
  have p : m₂ - m₁ ≠ 0 := sub_ne_zero.2 hm.symm
  refine ⟨(A₁ - A₂) / (m₂ - m₁), fun u => A₁ + m₁ * ((A₁ - A₂) / (m₂ - m₁)) + log (exp (m₁ * u) + exp (m₂ * u)), fun T => ?_⟩
  set θ := (Q₂ - Q₁) / (m₂ - m₁) with hθ
  set c := (A₁ - A₂) / (m₂ - m₁) with hc
  have e₁ : θ * (m₂ - m₁) = Q₂ - Q₁ := div_mul_cancel₀ _ p
  have e₂ : c * (m₂ - m₁) = A₁ - A₂ := div_mul_cancel₀ _ p
  have same : A₁ - Q₁ / (Rg * T) + m₁ * (c + θ / (Rg * T)) = A₂ - Q₂ / (Rg * T) + m₂ * (c + θ / (Rg * T)) := by
    linear_combination -e₂ - e₁ / (Rg * T)
  refine ⟨fun x => ?_, same⟩
  have a : A₁ - Q₁ / (Rg * T) + m₁ * x
      = (A₁ - Q₁ / (Rg * T) + m₁ * (c + θ / (Rg * T))) + m₁ * (x - (c + θ / (Rg * T))) := by ring
  have b : A₂ - Q₂ / (Rg * T) + m₂ * x
      = (A₁ - Q₁ / (Rg * T) + m₁ * (c + θ / (Rg * T))) + m₂ * (x - (c + θ / (Rg * T))) := by rw [same]; ring
  rw [a, b, exp_add _ (m₁ * (x - _)), exp_add _ (m₂ * (x - _)), ← mul_add, log_mul (exp_pos _).ne' (by positivity), log_exp]
  ring

/-- **Temperature dependence of a modulus** that decreases linearly, `G = G₀ (1 - c (T - 300)/Tm)`. Its `θ` is
`Rg T² (c/Tm)/(1 - c (T - 300)/Tm)`. -/
theorem modulus {G₀ c Tm Rg T : ℝ} (hG : 0 < G₀) (hR : Rg ≠ 0) (hT : T ≠ 0) (hb : 0 < 1 - c * (T - 300) / Tm) :
    HasDerivAt (fun T => log (G₀ * (1 - c * (T - 300) / Tm)))
      (-(Rg * T ^ 2 * (c / Tm) / (1 - c * (T - 300) / Tm)) / (Rg * T ^ 2)) T := by
  have h := ((((((hasDerivAt_id' T).sub_const 300).const_mul c).div_const Tm).const_sub 1).const_mul G₀).log
    (mul_pos hG hb).ne'
  refine h.congr_deriv ?_
  have : 1 - c * (T - 300) / Tm ≠ 0 := hb.ne'
  generalize 1 - c * (T - 300) / Tm = w at *
  field_simp

/-! ## Exponent after a rapid change of stress -/

/-- **Exponent from the internal stress.** `v` is the creep rate as a function of the stress after an increment, and `v'` its
derivative. The internal stress is defined by the tangent, `σ - v/v'`. With the exponent `n`, `1 - σ_int/σ = 1/n`. -/
theorem internalStress {v : ℝ → ℝ} {σ v' n : ℝ} (hσ : 0 < σ) (hv : 0 < v σ) (h' : v' ≠ 0) (h : HasDerivAt v v' σ)
    (hn : HasDerivAt (fun x => log (v (exp x))) n (log σ)) :
    1 - (σ - v σ / v') / σ = 1 / n ∧ n = 1 / (1 - (σ - v σ / v') / σ) := by
  have a : HasDerivAt v v' (exp (log σ)) := by rwa [exp_log hσ]
  have b := (HasDerivAt.comp (log σ) a (hasDerivAt_exp (log σ))).log (by simpa [exp_log hσ] using hv.ne')
  have e : n = v' * σ / v σ := by
    have := hn.unique b
    simpa [exp_log hσ] using this
  have p := hσ.ne'
  have q := hv.ne'
  rw [e]
  have a : 1 - (σ - v σ / v') / σ = 1 / (v' * σ / v σ) := by field_simp; ring
  exact ⟨a, by rw [a, one_div_one_div]⟩

/-- **Same microstructure at all stresses.** `M y z` is the logarithm of the creep rate at the stress `exp y` in the
microstructure `z`, a quantity of any kind. If the microstructure at the minimum creep rate is the same at all stresses near
`x`, the exponent `m` of the minimum creep rate is the exponent `n` at constant microstructure. -/
theorem sameMicrostructure {V : Type*} {M : ℝ → V → ℝ} {L : ℝ → ℝ} {z : ℝ → V} {x n m : ℝ}
    (hL : ∀ᶠ y in 𝓝 x, L y = M y (z y)) (hz : ∀ᶠ y in 𝓝 x, z y = z x) (hm : HasDerivAt L m x)
    (hn : HasDerivAt (fun y => M y (z x)) n x) : n = m := by
  refine hn.unique (hm.congr_of_eventuallyEq ?_)
  filter_upwards [hL, hz] with y a b
  rw [a, b]

/-- The exponent `n` after a rapid change exceeds the exponent `m` of the minimum creep rate: for a strength that decreases with
the duration if `β η > 0` and `m > 0`, and for a strength that follows the stress if `β γ > 0`. -/
theorem largerAfterChange {k β η γ n m : ℝ} :
    ((1 + β * η) * m = n → 0 < β * η → 0 < m → m < n) ∧
      (m = k + β * (1 - γ) → n = k + β → 0 < β * γ → m < n) :=
  ⟨fun h a b => by nlinarith [mul_pos a b], fun h g a => by rw [h, g]; linarith⟩

/-- **Constant dislocation density.** The creep rate is the product of a density proportional to `σ²` and a velocity proportional
to `σ F(σ/s)`. If density and strength keep their values during a change of the stress, the exponent is `1 + β`. -/
theorem velocityOnly {F : ℝ → ℝ} {d x s β : ℝ} (hF : HasDerivAt F β (x - s)) :
    HasDerivAt (fun y => d + 2 * x + y + F (y - s)) (1 + β) x := by
  have a := HasDerivAt.comp (h := fun y => y - s) x hF ((hasDerivAt_id' x).sub_const s)
  exact (((hasDerivAt_id' x).const_add (d + 2 * x)).add a).congr_deriv (by ring)

/-! ## Relaxation -/

/-- **Stress rate with elastic follow-up.** The creep strain `ε` is `Z` times the decrease of the elastic strain `σ/E`. With the
creep rate `r` the stress changes at the rate `-(E/Z) r`. -/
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

/-- **Stress rate at constant total strain.** The sum of the elastic strain `σ/E` and the creep strain `ε` is constant. -/
theorem stressRate {σ ε : ℝ → ℝ} {E r c t : ℝ} (hE : E ≠ 0) (hs : 0 < σ t)
    (sum : ∀ᶠ u in 𝓝 t, σ u / E + ε u = c) (hε : HasDerivAt ε r t) :
    HasDerivAt σ (-E * r) t ∧ HasDerivAt (fun u => log (σ u)) (-E * r / σ t) t := by
  simpa using followUp hE one_ne_zero hs (by simpa using sum) hε

/-- Without a derivative of `ln σ` Theorem 3 makes no statement. The law is `ln R = x ^ 3 - X` with `x = ln σ`, and the state
`X = t` increases at the rate 1. There is a continuous stress history with the constant creep rate 1. At `t = 0` the exponent at
constant state is 0 and the slope of the creep curve is `-1`. No slope `a` of `ln σ` satisfies `n a = -b`, and `ln σ` has no
derivative. -/
theorem slopeNeeded : ∃ x : ℝ → ℝ, Continuous x ∧ (∀ t, exp (x t ^ 3 - t) = 1) ∧
    HasDerivAt (fun y : ℝ => y ^ 3 - 0) 0 (x 0) ∧ HasDerivAt (fun u : ℝ => x 0 ^ 3 - u) (-1) 0 ∧
    (∀ a : ℝ, 0 * a ≠ -(-1)) ∧ ¬DifferentiableAt ℝ x 0 := by
  have onto : Function.Surjective fun y : ℝ => y ^ 3 :=
    (by fun_prop : Continuous fun y : ℝ => y ^ 3).surjective (tendsto_pow_atTop (by norm_num))
      ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (α := ℝ) three_ne_zero).comp tendsto_neg_atBot_atTop)).congr
        fun y => show -(-y) ^ 3 = y ^ 3 by ring)
  let e := StrictMono.orderIsoOfSurjective (fun y : ℝ => y ^ 3) (Odd.strictMono_pow (by decide)) onto
  have cube : ∀ t, e.symm t ^ 3 = t := fun t => e.apply_symm_apply t
  have zero : e.symm 0 = 0 := by simpa using cube 0
  refine ⟨e.symm, e.symm.continuous, fun t => by simp [cube], ?_, ?_, fun a => by norm_num, fun h => ?_⟩
  · rw [zero]; simpa using (hasDerivAt_pow 3 (0 : ℝ)).sub_const 0
  · simpa using (hasDerivAt_id (0 : ℝ)).const_sub (e.symm 0 ^ 3)
  · have one := h.hasDerivAt.pow 3
    have two : HasDerivAt (fun t : ℝ => e.symm t ^ 3) 1 0 := by simpa only [cube] using hasDerivAt_id' (0 : ℝ)
    have := one.unique two
    simp [zero] at this

/-- The state `1 - cos t` rises and falls. No law `X' = h(X)` describes it. -/
theorem clock : ¬∃ h : ℝ → ℝ, ∀ t ∈ Icc 0 (2 * π), HasDerivAt (fun t => 1 - cos t) (h (1 - cos t)) t := by
  rintro ⟨h, H⟩
  have d (t : ℝ) : HasDerivAt (fun t => 1 - cos t) (sin t) t := by simpa using (hasDerivAt_cos t).const_sub 1
  have p := pi_pos
  have a := (H (π / 2) ⟨by linarith, by linarith⟩).unique (d _)
  have b := (H (π / 2 + π) ⟨by linarith, by linarith⟩).unique (d _)
  rw [cos_pi_div_two, sin_pi_div_two] at a
  rw [cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two, neg_zero, a] at b
  norm_num at b

/-! ## Two relaxation tests -/

/-- **Common point.** Two measured curves `L₁` and `L₂` of the logarithm of the creep rate against the logarithm of the stress
are continuous from `a` to `b`. If one is not above the other at `a` and not below it at `b`, they have a common point. -/
theorem commonPoint {L₁ L₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h₁ : ContinuousOn L₁ (Icc a b))
    (h₂ : ContinuousOn L₂ (Icc a b)) (ha : L₁ a ≤ L₂ a) (hb : L₂ b ≤ L₁ b) : ∃ x ∈ Icc a b, L₁ x = L₂ x := by
  obtain ⟨x, hx, e⟩ := intermediate_value_Icc hab (h₁.sub h₂) (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using ha, by simpa using hb⟩)
  exact ⟨x, hx, sub_eq_zero.1 (by simpa using e)⟩

/-- **Unequal creep rates.** One state variable, the strength with the logarithm `y`, and the creep rate `D σ^k F(σ/s)`, where `F`
increases with the ratio and the exponent does not decrease with the stress at constant strength (`φ` is the derivative of
`ln F`). Two relaxation tests at the same stress and temperature have the exponents `n₁`, `n₂` at constant state, the slopes
`n - c b` with `c = σ/E`, and `b` from creep in the same state. If the first is not faster, its slope exceeds the second at most
by `c (b₂ - b₁)`. -/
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

/-- **Mean activation energy.** `f` is the logarithm of the creep rate at one stress and one state as a function of the
temperature, and `q` its activation energy, continuous from `T₁` to `T₂`. The activation energy calculated from the two creep
rates is the mean value of `q` over `v = 1/T`. -/
theorem meanEnergy {f q : ℝ → ℝ} {Rg T₁ T₂ : ℝ} (hR : Rg ≠ 0) (h₁ : 0 < T₁) (h : T₁ < T₂)
    (hf : ∀ T ∈ Icc T₁ T₂, HasDerivAt f (q T / (Rg * T ^ 2)) T) (hq : ContinuousOn q (Icc T₁ T₂)) :
    Rg * (f T₂ - f T₁) / (1 / T₁ - 1 / T₂) = (∫ v in (1 / T₂)..(1 / T₁), q (1 / v)) / (1 / T₁ - 1 / T₂) := by
  have h₂ : 0 < T₂ := h₁.trans h
  have le : 1 / T₂ ≤ 1 / T₁ := one_div_le_one_div_of_le h₁ h.le
  have inside : ∀ v ∈ Icc (1 / T₂) (1 / T₁), 0 < v ∧ 1 / v ∈ Icc T₁ T₂ := fun v hv => by
    have p : 0 < v := (one_div_pos.2 h₂).trans_le hv.1
    exact ⟨p, by simpa using one_div_le_one_div_of_le p hv.2, by simpa using one_div_le_one_div_of_le (one_div_pos.2 h₂) hv.1⟩
  have d : ∀ v ∈ uIcc (1 / T₂) (1 / T₁), HasDerivAt (fun v => -Rg * f (1 / v)) (q (1 / v)) v := fun v hv => by
    rw [uIcc_of_le le] at hv
    obtain ⟨p, m⟩ := inside v hv
    have a : HasDerivAt (fun v : ℝ => 1 / v) (-(v ^ 2)⁻¹) v := by simpa using hasDerivAt_inv p.ne'
    refine ((HasDerivAt.comp v (hf _ m) a).const_mul (-Rg)).congr_deriv ?_
    have := p.ne'
    field_simp
  have c : ContinuousOn (fun v => q (1 / v)) (uIcc (1 / T₂) (1 / T₁)) := by
    rw [uIcc_of_le le]
    exact hq.comp (continuousOn_const.div continuousOn_id fun v hv => (inside v hv).1.ne') fun v hv => (inside v hv).2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  simp only [one_div_one_div]
  ring

/-- **Different strength of two specimens.** The logarithm of the creep rate is `c(T) + n (x - y)` with the exponent `n` and the
logarithm `y` of the strength. If the specimens at `T₁` and `T₂` have the strengths `y₁` and `y₂`, the activation energy from
the two creep rates differs from that at equal strength `y` by `Rg n (y₁ - y₂)/(1/T₁ - 1/T₂)`. -/
theorem strengthError {c : ℝ → ℝ} {Rg n x y y₁ y₂ T₁ T₂ : ℝ} :
    Rg * ((c T₂ + n * (x - y₂)) - (c T₁ + n * (x - y₁))) / (1 / T₁ - 1 / T₂)
      - Rg * ((c T₂ + n * (x - y)) - (c T₁ + n * (x - y))) / (1 / T₁ - 1 / T₂)
      = Rg * n * (y₁ - y₂) / (1 / T₁ - 1 / T₂) := by
  ring

/-! ## Examples with numbers -/

/-- One curve: `QD = 375`, `θ = 47`, `k = 3` and seven powers of the ratio. The activation energy at constant ratio is 234. -/
theorem Example.oneCurve_applied : ∃ Φ : ℝ → ℝ, ∀ T ∈ Icc (850 : ℝ) 950, ∀ x : ℝ,
    -375 / (0.008314 * T) + 3 * x + (fun u => 7 * u) (x - 47 / (0.008314 * T))
      = -(375 - 3 * 47) / (0.008314 * T) + Φ (x - 47 / (0.008314 * T)) :=
  have p {T : ℝ} (h : T ∈ Icc (850 : ℝ) 950) : T ≠ 0 := by linarith [h.1] |> fun h : 0 < T => h.ne'
  oneCurve (d := fun T => -375 / (0.008314 * T)) (s := fun T => 47 / (0.008314 * T)) (F := fun u => 7 * u)
    (by norm_num) (by norm_num) (fun T h => by simpa using arrhenius (-375) (Rg := 0.008314) (by norm_num) (p h))
    (fun T h => arrhenius 47 (by norm_num) (p h))

/-- Two parallel power laws with the exponents 1 and 6 and the activation energies 140 and 540: `θ = 80`. -/
theorem Example.twoPowerLaws_applied : ∃ (c : ℝ) (Φ : ℝ → ℝ), ∀ T x : ℝ,
    log (exp (0 - 140 / (0.008314 * T) + 1 * x) + exp (0 - 540 / (0.008314 * T) + 6 * x))
      = -(140 - 1 * 80) / (0.008314 * T) + Φ (x - (c + 80 / (0.008314 * T))) := by
  obtain ⟨c, Φ, h⟩ := twoPowerLaws (A₁ := 0) (A₂ := 0) (Q₁ := 140) (Q₂ := 540) (m₁ := 1) (m₂ := 6) (Rg := 0.008314) (by norm_num)
  refine ⟨c, Φ, fun T x => ?_⟩
  have := (h T).1 x
  norm_num at this ⊢
  exact this

/-- Constant density and strength: `ln F = 7 u` gives the exponent 8. -/
theorem Example.velocityOnly_applied : HasDerivAt (fun y : ℝ => 0 + 2 * 1 + y + (fun u => 7 * u) (y - 0)) (1 + 7) 1 :=
  velocityOnly (F := fun u => 7 * u) (by simpa using (hasDerivAt_id' ((1 : ℝ) - 0)).const_mul 7)

/-- Modulus of ferrite (Frost and Ashby) at 873 K: `θ` lies between 5.8 and 5.9 kJ/mol. -/
theorem Example.activation_value : (5.8 : ℝ) < 0.008314 * 873 ^ 2 * (1.09 / 1810) / (1 - 1.09 * (873 - 300) / 1810) ∧
    (0.008314 : ℝ) * 873 ^ 2 * (1.09 / 1810) / (1 - 1.09 * (873 - 300) / 1810) < 5.9 := by
  constructor <;> norm_num

/-- Exercise on the evaluation of creep rates: `θ = 5` and `QD = 405`. -/
theorem Example.twoEquations_value {θ QD : ℝ} (h₁ : 450 - 420 = θ * (12 - 6)) (h₂ : 420 - QD = θ * (6 - 3)) : θ = 5 ∧ QD = 405 := by
  constructor <;> linarith

/-- Exercise on rapid changes of stress: the exponents 6 and 12 give `β η = 1` in one law, and `β = 9`, `γ = 2/3` in the other. -/
theorem Example.threeEquations_value {β η b γ : ℝ} (h₁ : (1 + β * η) * 6 = 12) (h₂ : 6 = 3 + b * (1 - γ)) (h₃ : 12 = 3 + b) :
    β * η = 1 ∧ b = 9 ∧ γ = 2 / 3 := by
  have : b = 9 := by linarith
  subst this
  refine ⟨by linarith, rfl, by linarith⟩

/-- Internal stress: the creep rate `σ²` at the stress 3 has the exponent 2 and the internal stress 3/2. -/
theorem Example.internalStress_applied : (2 : ℝ) = 1 / (1 - (3 - 3 ^ 2 / 6) / 3) :=
  (internalStress (v := fun s => s ^ 2) (σ := 3) (v' := 6) (n := 2) (by norm_num) (by norm_num) (by norm_num)
    ((hasDerivAt_pow 2 3).congr_deriv (by norm_num)) (by
      have h := ((hasDerivAt_id' (log 3)).const_mul (2 : ℝ))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv (by norm_num)
      simp [log_pow])).2

/-- Same microstructure: the logarithm of the creep rate is `3 y - z`, and the microstructure `z = max 1 (y - 2)` changes only above
`y = 3`. At `y = 2` the minimum creep rate has one exponent, and it is the 3 of the constant microstructure. -/
theorem Example.sameMicrostructure_applied : ∃! m : ℝ, HasDerivAt (fun y : ℝ => 3 * y - max 1 (y - 2)) m 2 := by
  have near : ∀ᶠ y : ℝ in 𝓝 2, max 1 (y - 2) = 1 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)] with y hy
    exact max_eq_left (by linarith [mem_Iio.1 hy])
  have d : HasDerivAt (fun y : ℝ => 3 * y - 1) 3 2 := ((hasDerivAt_id' _).const_mul 3).sub_const 1 |>.congr_deriv (by norm_num)
  refine ⟨3, d.congr_of_eventuallyEq (near.mono fun y h => by simp only [h]), fun m hm => Eq.symm ?_⟩
  exact sameMicrostructure (M := fun y z => 3 * y - z) (z := fun y => max 1 (y - 2)) (Eventually.of_forall fun _ => rfl)
    (near.mono fun y h => by rw [h]; norm_num) hm (by norm_num [d])

/-- Stress rate: `σ = 150 - 1600 t` and `ε = 0.01 t` with `E = 160000`. -/
theorem Example.stressRate_applied : HasDerivAt (fun t : ℝ => 150 - 1600 * t) (-160000 * 0.01) 0 :=
  (stressRate (ε := fun t => 0.01 * t) (c := 150 / 160000) (by norm_num) (by norm_num)
    (Eventually.of_forall fun u => by ring) (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 0.01)).1

/-- Follow-up: `σ = 150 - 800 t` and `ε = 0.01 t` with `E = 160000` and `Z = 2`. -/
theorem Example.followUp_applied : HasDerivAt (fun t : ℝ => 150 - 800 * t) (-(160000 / 2) * 0.01) 0 :=
  (followUp (ε := fun t => 0.01 * t) (c := 300 / 160000) (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun u => by ring) (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 0.01)).1

/-- Theorem 2 with numbers: the examples and exercises on the equation of state and on relaxation. -/
theorem Example.exponents_value : (10.69 : ℝ) < 10 - 80 / 68700 * (-600) ∧ (10 : ℝ) - 80 / 68700 * (-600) < 10.7 ∧
    (10 : ℝ) - 160 / 160000 * 2000 = 8 ∧ (10.18 : ℝ) < 10.9 + 80 / 68700 * (-615) ∧ (10.9 : ℝ) + 80 / 68700 * (-615) < 10.19 ∧
    (12 : ℝ) + 150 / 150000 * (-2000) = 10 := by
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
    (fun a b h => by simpa using h) (fun u => by simpa using (hasDerivAt_id' u).const_mul 7) monotone_const
    (by norm_num) (h 1) (h 0)

/-- Mean activation energy: a constant activation energy of 500 between 773 and 823 K. -/
theorem Example.meanEnergy_applied : 0.008314 * (-500 / (0.008314 * 823) - -500 / (0.008314 * 773)) / (1 / 773 - 1 / 823)
    = (∫ _v in (1 / 823 : ℝ)..(1 / 773), (500 : ℝ)) / (1 / 773 - 1 / 823) :=
  meanEnergy (f := fun T => -500 / (0.008314 * T)) (q := fun _ => 500) (by norm_num) (by norm_num) (by norm_num)
    (fun T h => by
      have p : (0 : ℝ) < T := by linarith [h.1]
      simpa using arrhenius (-500) (Rg := 0.008314) (by norm_num) p.ne') continuousOn_const

/-- Different strength: 0.05 in the logarithm, the exponent 10, 773.15 and 823.15 K: between 52 and 54 kJ/mol. -/
theorem Example.energyPerShift_value : (52 : ℝ) < 0.008314 * 10 * 0.05 / (1 / 773.15 - 1 / 823.15) ∧
    (0.008314 : ℝ) * 10 * 0.05 / (1 / 773.15 - 1 / 823.15) < 54 := by
  constructor <;> norm_num

end StrengthNotes
