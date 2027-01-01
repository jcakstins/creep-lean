module

public import StressExponent.ActivationEnergy
public import StressExponent.GeneralForm

/-!
# Temperature dependence of a strength

The general form of the creep rate for positive values, the apparent activation energy of laws with
a strength that depends on temperature, and its ratio to the exponent.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponentNotes

/-- **Arrhenius factor.** `exp(-Q₀/(Rg T))` has the apparent activation energy `Q₀`. -/
theorem arrhenius (Q₀ : ℝ) {Rg T : ℝ} (hR : Rg ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T => log (exp (-(Q₀ / (Rg * T))))) (Q₀ / (Rg * T ^ 2)) T := by
  simpa only [log_exp, neg_div] using StressExponent.inverse Q₀ hR hT

/-- **Spacing that does not depend on temperature.** The strength `G b/l` has the `θ` of the
modulus. -/
theorem spacingTheta {G : ℝ → ℝ} {b l Rg T θ : ℝ} (hG : ∀ T, 0 < G T) (hb : 0 < b) (hl : 0 < l)
    (h : HasDerivAt (fun T => log (G T)) (-θ / (Rg * T ^ 2)) T) :
    HasDerivAt (fun T => log (G T * b / l)) (-θ / (Rg * T ^ 2)) T := by
  have e : (fun T => log (G T * b / l)) = fun T => log (G T) + (log b - log l) := by
    funext t; rw [log_div (mul_pos (hG t) hb).ne' hl.ne', log_mul (hG t).ne' hb.ne']; ring
  rw [e]; exact h.add_const _

/-- **General form for positive values.** `a` and `b'` are the two scalings, for positive stress,
modulus, lengths and strengths only. The rate is `σ^(m+2)/G²` times a function of the ratios
`σ l_i/(G b)` and `σ/s_j`. -/
theorem formPositive {I K : Type*} {R : ℝ → ℝ → (I → ℝ) → (K → ℝ) → ℝ} {m b : ℝ} (hb : 0 < b)
    (a : ∀ c > 0, ∀ σ > 0, ∀ G > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
      R (c * σ) G (fun i => l i / c) (fun j => c * s j) = c ^ (m + 2) * R σ G l s)
    (b' : ∀ c > 0, ∀ σ > 0, ∀ G > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
      R (c * σ) (c * G) l (fun j => c * s j) = c ^ m * R σ G l s) :
    ∃ F : (I → ℝ) → (K → ℝ) → ℝ, ∀ σ > 0, ∀ G > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
      R σ G l s = σ ^ (m + 2) / G ^ 2 * F (fun i => σ * l i / (G * b)) (fun j => σ / s j) := by
  refine ⟨fun u v => R 1 1 (fun i => u i * b) (fun j => (v j)⁻¹), fun σ hσ G hG l s hl hs => ?_⟩
  have h1 := b' G hG (σ / G) (div_pos hσ hG) 1 one_pos l (fun j => s j / G) hl
    (fun j => div_pos (hs j) hG)
  have h2 := a (σ / G) (div_pos hσ hG) 1 one_pos 1 one_pos (fun i => σ * l i / (G * b) * b)
    (fun j => (σ / s j)⁻¹) (fun i => by have := hl i; positivity)
    (fun j => by have := hs j; positivity)
  have e1 : (fun j => G * (s j / G)) = s := by funext j; field_simp
  have e2 : (fun i => σ * l i / (G * b) * b / (σ / G)) = l := by funext i; field_simp
  have e3 : (fun j => σ / G * (σ / s j)⁻¹) = fun j => s j / G := by
    funext j
    have := hs j
    field_simp
  rw [e1, mul_one, mul_div_cancel₀ _ hG.ne'] at h1
  rw [e2, e3, mul_one] at h2
  have e4 : G ^ m * (σ / G) ^ (m + 2) = σ ^ (m + 2) / G ^ 2 := by
    have : (0 : ℝ) < G ^ m := rpow_pos_of_pos hG m
    rw [div_rpow hσ.le hG.le, rpow_add hG, rpow_two]
    field_simp
  rw [h1, h2, ← mul_assoc, e4]

/-- **General form without lengths and strengths.** The rate is proportional to `σ^(m+2)/G²`. -/
theorem formConstant {R : ℝ → ℝ → ℝ} {m : ℝ}
    (a : ∀ c > 0, ∀ σ > 0, ∀ G > 0, R (c * σ) G = c ^ (m + 2) * R σ G)
    (b : ∀ c > 0, ∀ σ > 0, ∀ G > 0, R (c * σ) (c * G) = c ^ m * R σ G) :
    ∃ A, ∀ σ > 0, ∀ G > 0, R σ G = A * σ ^ (m + 2) / G ^ 2 := by
  obtain ⟨A, h⟩ := StressExponent.noScale (R := fun σ G _ _ => R σ G)
    (fun c hc σ hσ G hG _ _ => a c hc σ hσ G hG) (fun c hc σ hσ G hG _ _ => b c hc σ hσ G hG)
  exact ⟨A, fun σ hσ G hG => h σ hσ G hG Empty.elim Empty.elim⟩

/-- **Force and the two stresses.** The force from the applied stress and from the fields `g` of the
other dislocations is multiplied by `c` if the applied stress and the modulus are multiplied by `c`
at constant positions. `B` stands for `b²/(2π(1-ν))`. -/
theorem forceLinear {E J : Type*} [AddCommGroup E] [Module ℝ E] (A : Finset J) (g : J → E)
    (w : J → ℝ) (e : E) (χ b B σ G c : ℝ) :
    (χ * b * (c * σ)) • e + (c * G * B * χ) • ∑ j ∈ A, w j • g j
      = c • ((χ * b * σ) • e + (G * B * χ) • ∑ j ∈ A, w j • g j) := by
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

/-- **Condition (b) for a motion without events.** `r t` are the positions of all dislocations, `v`
their velocities for the stress, the modulus, the strengths and the positions, at constant lengths.
The velocities are `c^m` times as high if all stresses are `c` times as high. Then `r (c^m t)` is a
motion at the stresses multiplied by `c`. A strain `e` that depends on the positions has the rate
`c^m a` for long times if it has the rate `a` for `r`. -/
theorem commonFactor {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → ℝ → (K → ℝ) → E → E} {r : ℝ → E} {e : E → ℝ} {σ G c m a : ℝ} {s : K → ℝ} (hc : 0 < c)
    (hv : ∀ q, v (c * σ) (c * G) (fun j => c * s j) q = c ^ m • v σ G s q)
    (h : ∀ t > 0, HasDerivAt r (v σ G s (r t)) t)
    (lim : Tendsto (fun t => e (r t) / t) atTop (𝓝 a)) :
    (∀ t > 0, HasDerivAt (fun t => r (c ^ m * t))
        (v (c * σ) (c * G) (fun j => c * s j) (r (c ^ m * t))) t) ∧
    Tendsto (fun t => e (r (c ^ m * t)) / t) atTop (𝓝 (c ^ m * a)) := by
  have p : 0 < c ^ m := rpow_pos_of_pos hc m
  constructor
  · intro t ht
    rw [hv]
    have d : HasDerivAt (fun t => c ^ m * t) (c ^ m) t := by
      simpa using (hasDerivAt_id' t).const_mul (c ^ m)
    exact HasDerivAt.scomp t (h (c ^ m * t) (mul_pos p ht)) d
  · have l := (lim.comp (tendsto_id.const_mul_atTop p)).const_mul (c ^ m)
    refine l.congr fun t => ?_
    simp only [Function.comp_def, id]
    field_simp

/-- **Ratio as a weighted mean.** From `n = k + Σ β` and `Q = QD + Σ β θ` with `n > k` and no
negative `β`. -/
theorem weightedMean {K : Type*} [Fintype K] {k n Q QD : ℝ} {β θ : K → ℝ} (hn : n = k + ∑ j, β j)
    (hQ : Q = QD + ∑ j, β j * θ j) (h : k < n) (hβ : ∀ j, 0 ≤ β j) :
    (Q - QD) / (n - k) = ∑ j, β j / (∑ i, β i) * θ j ∧ (∀ j, 0 ≤ β j / ∑ i, β i) ∧
    ∑ j, β j / (∑ i, β i) = 1 := by
  have p : 0 < ∑ j, β j := by linarith
  refine ⟨?_, fun j => div_nonneg (hβ j) p.le, by rw [← Finset.sum_div, div_self p.ne']⟩
  rw [show n - k = ∑ j, β j by linarith, show Q - QD = ∑ j, β j * θ j by linarith, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Bypass, distance from the line of one strength.** `g₁` and `g₂` are the activation free
energies at two stresses, with the relation of Theorem 5 of `stress-exponent` at both. -/
theorem bypassDifference {Rg T θ k QD n₁ n₂ Q₁ Q₂ g₁ g₂ : ℝ} (hR : 0 < Rg * T) (hθ : 0 < Rg * T + θ)
    (h₁ : g₁ / (Rg * T) = (Q₁ - QD - θ * (n₁ - k)) / (Rg * T + θ))
    (h₂ : g₂ / (Rg * T) = (Q₂ - QD - θ * (n₂ - k)) / (Rg * T + θ)) :
    Q₁ = QD + θ * (n₁ - k) + g₁ * (1 + θ / (Rg * T)) ∧
      Q₂ - Q₁ = θ * (n₂ - n₁) + (1 + θ / (Rg * T)) * (g₂ - g₁) := by
  have one {g Q n : ℝ} (h : g / (Rg * T) = (Q - QD - θ * (n - k)) / (Rg * T + θ)) :
      Q = QD + θ * (n - k) + g * (1 + θ / (Rg * T)) := by
    have e : g * (1 + θ / (Rg * T)) = g / (Rg * T) * (Rg * T + θ) := by
      have := left_ne_zero_of_mul hR.ne'
      have := right_ne_zero_of_mul hR.ne'
      field_simp
    rw [e, h, div_mul_cancel₀ _ hθ.ne']; ring
  exact ⟨one h₁, by linear_combination one h₂ - one h₁⟩

/-- **Bypass with a linear activation free energy** `g₀ (S - σ)/S₀`. `S` is the strength with the
`θ` of its temperature dependence, `S₀` a fixed stress. The exponent is `k + g₀ σ/(S₀ Rg T)` and the
apparent activation energy `QD + g₀ (S - σ)/S₀ + θ g₀ S/(S₀ Rg T)`. -/
theorem linearBypass {d S : ℝ → ℝ} {k g₀ S₀ Rg QD θ x T : ℝ} (hR : 0 < Rg) (hT : 0 < T)
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt S (-θ * S T / (Rg * T ^ 2)) T) :
    let f := fun x T => d T + k * x - g₀ * (S T - exp x) / S₀ / (Rg * T)
    HasDerivAt (fun x => f x T) (k + g₀ * exp x / (S₀ * (Rg * T))) x ∧
      HasDerivAt (fun T => f x T)
        ((QD + g₀ * (S T - exp x) / S₀ + θ * g₀ * S T / (S₀ * (Rg * T))) / (Rg * T ^ 2)) T := by
  intro f
  constructor
  · have h := (((hasDerivAt_id' x).const_mul k).const_add (d T)).fun_sub
      (((((hasDerivAt_exp x).const_sub (S T)).const_mul g₀).div_const S₀).div_const (Rg * T))
    refine h.congr_deriv ?_
    rw [← div_div]; ring
  · have h := (hd.add_const (k * x)).fun_sub
      ((((hs.sub_const (exp x)).const_mul g₀).div_const S₀).fun_div
        ((hasDerivAt_id' T).const_mul Rg) (by positivity))
    refine h.congr_deriv ?_
    rcases eq_or_ne S₀ 0 with rfl | h0
    · simp
    · field_simp; ring

/-- **Bypass with a decreasing exponent.** The activation free energy `G = S v · (S/σ)` has the form
of Theorem 5 of `stress-exponent` with `g(y) = 1/y`. It decreases with stress. Here
`n - k = G/(Rg T)` and `Q - QD = (n - k)(Rg T + 2 θ)`. -/
theorem bypassInverse {d S : ℝ → ℝ} {k v Rg QD θ x T : ℝ} (hR : 0 < Rg) (hT : 0 < T)
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt S (-θ * S T / (Rg * T ^ 2)) T) :
    let G := fun x T => S T * v * (S T / exp x)
    HasDerivAt (fun x => d T + k * x - G x T / (Rg * T)) (k + G x T / (Rg * T)) x ∧
      HasDerivAt (fun T => d T + k * x - G x T / (Rg * T))
        ((QD + G x T / (Rg * T) * (Rg * T + 2 * θ)) / (Rg * T ^ 2)) T := by
  intro G
  have e : ∀ x T, G x T = S T ^ 2 * v * exp (-x) := fun x T => by simp only [G]; rw [exp_neg]; ring
  constructor
  · simp only [e]
    have h := (((hasDerivAt_id' x).const_mul k).const_add (d T)).fun_sub
      ((((hasDerivAt_neg x).exp).const_mul (S T ^ 2 * v)).div_const (Rg * T))
    exact h.congr_deriv (by ring)
  · simp only [e]
    have h := (hd.add_const (k * x)).fun_sub
      ((((hs.fun_pow 2).mul_const v).mul_const (exp (-x))).fun_div ((hasDerivAt_id' T).const_mul Rg)
        (by positivity))
    refine h.congr_deriv ?_
    field_simp; ring

/-- **The bound of class (b) needs `Δn > 0`.** For the law of `bypassInverse`, with positive `S`,
`v` and `θ`, a higher stress gives a lower activation free energy and a lower exponent, and the
ratio of the differences is `Rg T + 2 θ`, which is above `θ`. -/
theorem bypassRatio {S v k Rg T QD θ σ₁ σ₂ : ℝ} (hS : 0 < S) (hv : 0 < v) (hR : 0 < Rg * T)
    (hθ : 0 < θ) (h₁ : 0 < σ₁) (h : σ₁ < σ₂) :
    let G := fun σ : ℝ => S * v * (S / σ)
    let n := fun σ => k + G σ / (Rg * T)
    let Q := fun σ => QD + G σ / (Rg * T) * (Rg * T + 2 * θ)
    G σ₂ < G σ₁ ∧ n σ₂ < n σ₁ ∧ (Q σ₂ - Q σ₁) / (n σ₂ - n σ₁) = Rg * T + 2 * θ ∧
    θ < Rg * T + 2 * θ := by
  intro G n Q
  have g : G σ₂ < G σ₁ := mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hS h₁ h) (by positivity)
  have l : n σ₂ < n σ₁ := by simpa only [n, add_lt_add_iff_left] using div_lt_div_of_pos_right g hR
  refine ⟨g, l, ?_, by linarith⟩
  rw [div_eq_iff (sub_neg.2 l).ne]; simp only [n, Q]; ring

/-- **Strength that decreases with the duration, other form.** From the two equations of
Theorem 7 (e) of `stress-exponent`, with `Q₀ = QD + β θ`. -/
theorem durationForm {β η Q Qc Q₀ : ℝ} (h : (1 + β * η) * Q = Q₀ + β * η * Qc) :
    (1 + β * η) * (Q - Qc) = Q₀ - Qc := by
  linear_combination h

/-- **Threshold law at several temperatures**, `D (σ - s)^k` with the threshold `s = S T`. Its
apparent activation energy is `QD + θ k s/(σ - s)`, and `n - k = k s/(σ - s)`. -/
theorem thresholdEnergy {d S : ℝ → ℝ} {k Rg QD θ σ T : ℝ} (h : S T < σ)
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt S (-θ * S T / (Rg * T ^ 2)) T) :
    HasDerivAt (fun T => d T + k * log (σ - S T))
      ((QD + θ * (k * S T / (σ - S T))) / (Rg * T ^ 2)) T ∧
    k * σ / (σ - S T) - k = k * S T / (σ - S T) := by
  have p : 0 < σ - S T := sub_pos.2 h
  constructor
  · refine (hd.fun_add (((hs.const_sub σ).log p.ne').const_mul k)).congr_deriv ?_
    have : σ - S T ≠ 0 := p.ne'
    rw [add_div]; congr 1
    field_simp
  · field_simp; ring

end StressExponentNotes
