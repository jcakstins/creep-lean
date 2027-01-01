module

public import Mathlib

/-!
# Relations behind the origin of the high stress exponent

These are steps that the textbook derives. They are not in the drafts `creep-exponent` and `stress-exponent`. The names are those of the textbook: `σ` stress,
`G` shear modulus, `b` Burgers vector, `l` length, `s` strength, `T` temperature, `Rg` gas constant, `n` stress exponent, `Q`
apparent activation energy, `θ` temperature dependence of a strength. `x` is the logarithm of the stress. A slope against the
logarithm of a quantity is the derivative with respect to its logarithm.
-/

open Real Set Filter MeasureTheory
open scoped Topology BigOperators

@[expose] public noncomputable section

namespace StressExponentNotes

/-! ## Exponent and activation energy of the classical model -/

/-- **Power law at a multiple of the stress.** `c` times the stress makes the rate `A σ^n` `c^n` times as high. -/
theorem multiple {A σ c n : ℝ} (hc : 0 < c) (hσ : 0 < σ) : A * (c * σ) ^ n = c ^ n * (A * σ ^ n) := by
  rw [mul_rpow hc.le hσ.le]; ring

/-- Twice the stress at the exponents 3 and 10, and twice a length with the sensitivity 2. -/
theorem multipleCase : (2 : ℝ) ^ (3 : ℝ) = 8 ∧ (2 : ℝ) ^ (10 : ℝ) = 1024 ∧ (2 : ℝ) ^ (2 : ℝ) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]; norm_num
  · rw [show (10 : ℝ) = (10 : ℕ) by norm_num, rpow_natCast]; norm_num
  · rw [show (2 : ℝ) ^ (2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by exact_mod_cast rpow_natCast 2 2]; norm_num

/-- **Slope of a power law.** The logarithm of `B σ^p` has the slope `p` against the logarithm of the stress. -/
theorem powerSlope {B p : ℝ} (hB : 0 < B) (x : ℝ) : HasDerivAt (fun x => log (B * exp x ^ p)) p x := by
  have e : (fun x => log (B * exp x ^ p)) = fun x => log B + p * x := by
    funext x
    rw [log_mul hB.ne' (rpow_pos_of_pos (exp_pos x) p).ne', log_rpow (exp_pos x), log_exp]
  rw [e]
  simpa using ((hasDerivAt_id x).const_mul p).const_add (log B)

/-- **Exponent from the quotient of rate and power.** If the rate `R` is positive and has the exponent `n`, the slope of
`ln (R/σ^k)` is `n - k`. -/
theorem excess {R : ℝ → ℝ} {k n x : ℝ} (pos : ∀ x, 0 < R (exp x)) (h : HasDerivAt (fun x => log (R (exp x))) n x) :
    HasDerivAt (fun x => log (R (exp x) / exp x ^ k)) (n - k) x := by
  have e : (fun x => log (R (exp x) / exp x ^ k)) = fun x => log (R (exp x)) - k * x := by
    funext x
    rw [log_div (pos x).ne' (rpow_pos_of_pos (exp_pos x) k).ne', log_rpow (exp_pos x), log_exp]
  rw [e]
  exact (h.fun_sub ((hasDerivAt_id' x).const_mul k)).congr_deriv (by ring)

/-- **Length and strength.** A length `l` and the strength `G b/l` give the same ratio to the stress. A length `c` times as
short is a strength `c` times as high. -/
theorem lengthAsStrength (σ G b l c : ℝ) :
    σ * l / (G * b) = σ / (G * b / l) ∧ G * b / (l / c) = c * (G * b / l) := by
  refine ⟨(div_div_eq_mul_div _ _ _).symm, ?_⟩
  rw [div_div_eq_mul_div]; ring

/-- **Spacing of dislocations** whose density `ρ` follows from `σ = α G b √ρ`. -/
theorem spacing {α G b ρ σ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (h : σ = α * G * b * √ρ) : 1 / √ρ = α * G * b / σ := by
  have : 0 < √ρ := sqrt_pos.2 hρ
  rw [div_eq_div_iff this.ne' hσ.ne', one_mul, h]

/-- A strength with `θ = 30` kJ/mol decreases by 0.47 % per kelvin at 600 °C: `θ/(Rg T²)` in 1/K. -/
theorem decreaseCase : 0.00465 < 30 / (0.008314 * (873.15 : ℝ) ^ 2) ∧ 30 / (0.008314 * (873.15 : ℝ) ^ 2) < 0.00475 := by
  constructor <;> norm_num

/-- **Necessary condition for another exponent.** `a`: the exchange of stress against lengths and strengths, for all positive
values. If the rate is positive and has an exponent other than `m + 2` at one point, it depends on a length or a strength. -/
theorem necessary {ι κ : Type*} {R : ℝ → (ι → ℝ) → (κ → ℝ) → ℝ} {m n x : ℝ} {l : ι → ℝ} {s : κ → ℝ}
    (a : ∀ c > 0, ∀ σ > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
      R (c * σ) l s = c ^ (m + 2) * R σ (fun i => c * l i) (fun j => s j / c))
    (pos : ∀ σ > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) → 0 < R σ l s)
    (hl : ∀ i, 0 < l i) (hs : ∀ j, 0 < s j)
    (h : HasDerivAt (fun x => log (R (exp x) l s)) n x) (hn : n ≠ m + 2) :
    ∃ σ > 0, ∃ l' s', (∀ i, 0 < l' i) ∧ (∀ j, 0 < s' j) ∧ R σ l' s' ≠ R σ l s := by
  by_contra! H
  refine hn (h.unique ?_)
  have e : (fun x => log (R (exp x) l s)) = fun x => log (R 1 l s * exp x ^ (m + 2)) := by
    funext y
    have h1 := a (exp y) (exp_pos y) 1 one_pos l s hl hs
    rw [mul_one, H 1 one_pos _ _ (fun i => mul_pos (exp_pos y) (hl i)) (fun j => div_pos (hs j) (exp_pos y))] at h1
    rw [h1, mul_comm]
  rw [e]
  exact powerSlope (pos 1 one_pos l s hl hs) x

/-- The rate `σ^3 (σ/s)^7` with one strength `s`. -/
def caseRate (σ : ℝ) (_ s : Unit → ℝ) : ℝ := σ ^ (10 : ℝ) * s () ^ (-7 : ℝ)

/-- It has the exponent 10 and depends on the strength, here at 100. -/
theorem Example.necessary_applied : ∃ σ > 0, ∃ l' s' : Unit → ℝ, (∀ i, 0 < l' i) ∧ (∀ j, 0 < s' j) ∧
    caseRate σ l' s' ≠ caseRate σ (fun _ => 1) (fun _ => 100) := by
  refine necessary (R := caseRate) (m := 1) (n := 10) (x := 5) (fun c hc σ hσ l s _ hs => ?_) (fun σ hσ l s _ hs => ?_)
    (fun _ => one_pos) (fun _ => by norm_num) ?_ (by norm_num)
  · have h0 := hs ()
    have h1 := rpow_pos_of_pos hc 7
    simp only [caseRate]
    rw [mul_rpow hc.le hσ.le, div_rpow h0.le hc.le, rpow_neg hc.le, show (10 : ℝ) = (1 + 2) + 7 by norm_num, rpow_add hc]
    field_simp
  · exact mul_pos (rpow_pos_of_pos hσ _) (rpow_pos_of_pos (hs ()) _)
  · simpa only [caseRate, mul_comm] using powerSlope (B := (100 : ℝ) ^ (-7 : ℝ)) (p := 10) (by positivity) 5

/-- **Thermal stress in bypass.** With the activation free energy `S v g > 0` at constant strength `S` the exponent of the
Arrhenius factor is `S g` divided by the thermal stress `Rg T/v`, and the factor increases with temperature. -/
theorem thermalStress {S v g Rg T T' : ℝ} (hv : v ≠ 0) (hG : 0 < S * v * g) (hR : 0 < Rg) (hT : 0 < T) (h : T < T') :
    S * v * g / (Rg * T) = S * g / (Rg * T / v) ∧ exp (-(S * v * g / (Rg * T))) < exp (-(S * v * g / (Rg * T'))) := by
  refine ⟨by field_simp, exp_lt_exp.2 (neg_lt_neg ?_)⟩
  exact div_lt_div_of_pos_left hG (by positivity) (mul_lt_mul_of_pos_left h hR)

/-! ## Scaling of stress, length and strength -/

/-- **Density of the scaled copy.** `N` dislocations in a cell with sides `c` times as short. -/
theorem density (N L c : ℝ) : N / (L / c) ^ 2 = c ^ 2 * (N / L ^ 2) := by
  rw [div_pow, div_div_eq_mul_div]; ring

/-- **Factor of the time.** Positions divided by `c` follow a velocity `c^m` times as high only if the time runs `c^(m+1)`
times as fast. -/
theorem timeFactor {c m a v : ℝ} (hc : 0 < c) (hv : v ≠ 0) : 1 / c * a * v = c ^ m * v ↔ a = c ^ (m + 1) := by
  rw [mul_left_inj' hv, rpow_add hc, rpow_one]
  constructor
  · intro h; rw [← h]; field_simp
  · rintro rfl; field_simp

/-- The factor `2^(10.7 - 3)` of the example for heat C of Type 316H steel. -/
theorem factorCase : 207.5 < (2 : ℝ) ^ (7.7 : ℝ) ∧ (2 : ℝ) ^ (7.7 : ℝ) < 208.5 := by
  have e : ((2 : ℝ) ^ (7.7 : ℝ)) ^ 10 = 2 ^ 77 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), show (7.7 : ℝ) * ((10 : ℕ) : ℝ) = ((77 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have p : (0 : ℝ) ≤ 2 ^ (7.7 : ℝ) := by positivity
  constructor
  · refine lt_of_pow_lt_pow_left₀ 10 p ?_
    rw [e]; norm_num
  · refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
    rw [e]; norm_num

/-- **Process with a fixed rate** `a` beside a cubic law. The sum does not scale with `c^3`, and its exponent is below 3. -/
theorem fixedRate {B a : ℝ} (hB : 0 < B) (ha : 0 < a) :
    (∀ c σ, 0 < c → c ≠ 1 → B * (c * σ) ^ 3 + a ≠ c ^ 3 * (B * σ ^ 3 + a)) ∧
      ∀ x, HasDerivAt (fun x => log (B * exp x ^ 3 + a)) (3 * (B * exp x ^ 3) / (B * exp x ^ 3 + a)) x ∧
        3 * (B * exp x ^ 3) / (B * exp x ^ 3 + a) < 3 := by
  refine ⟨fun c σ hc h1 h => ?_, fun x => ?_⟩
  · have : a * (c ^ 3 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact ha.ne' h
    · have h3 : c ^ 3 = 1 := by linarith
      exact h1 ((pow_eq_one_iff_of_nonneg hc.le (by norm_num)).1 h3)
  · have p : 0 < B * exp x ^ 3 := by positivity
    constructor
    · have h := ((((hasDerivAt_exp x).fun_pow 3).const_mul B).add_const a).log (by positivity)
      refine h.congr_deriv ?_
      simp; ring
    · rw [div_lt_iff₀ (by positivity)]; linarith

/-- **Fixed length and fixed time.** The scaled copy needs the length `l/c` and the time `t/c^(m+1)`. They are the same as
before only for `c = 1`. -/
theorem fixedScale {c l t m : ℝ} (hc : 0 < c) (hl : 0 < l) (ht : 0 < t) (hm : m + 1 ≠ 0) :
    (l / c = l ↔ c = 1) ∧ (t / c ^ (m + 1) = t ↔ c = 1) := by
  constructor
  · rw [div_eq_iff hc.ne', eq_comm, mul_eq_left₀ hl.ne']
  · rw [div_eq_iff (rpow_pos_of_pos hc _).ne', eq_comm, mul_eq_left₀ ht.ne']
    have h := rpow_left_inj hc.le zero_le_one hm
    rwa [one_rpow] at h

/-! ### Velocity law with a reduced mobility

The definitions `Setting`, `State`, `shrink`, `Speed` and `Speed.Power` are those of the draft `creep-exponent`, repeated here because
a file of a draft cannot be imported. `Speed.Power` is the hypothesis `hV` of its theorem `edges_covariant`. -/

/-- The stress, the side of the periodic cell, and the lengths and strengths of the list. -/
structure Setting (ι κ : Type*) where
  stress : ℝ
  cell : ℝ
  length : ι → ℝ
  strength : κ → ℝ

/-- All stresses `c` times as high and all lengths `c` times as short. -/
def Setting.zoom {ι κ : Type*} (S : Setting ι κ) (c : ℝ) : Setting ι κ :=
  ⟨c * S.stress, S.cell / c, fun i => S.length i / c, fun k => c * S.strength k⟩

/-- The dislocations that exist, their coordinates, and further numbers without a unit. -/
abbrev State (E Ω : Type*) := Finset ℕ × (ℕ → E) × Ω

/-- The same arrangement, `c` times as small. -/
def shrink {E Ω : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) (s : State E Ω) : State E Ω := (s.1, fun i => c⁻¹ • s.2.1 i, s.2.2)

/-- A velocity law. The velocity may depend on the setting, on the whole state and on the force. -/
abbrev Speed (F Ω ι κ : Type*) := Setting ι κ → State ((ℝ × ℝ) × F) Ω → ℕ → ℝ × ℝ → (ℝ × ℝ) × F

/-- The velocity is multiplied by `c^m` if the force and the strengths are multiplied by `c` and the lengths divided by `c`. -/
def Speed.Power {F Ω ι κ : Type*} [AddCommGroup F] [Module ℝ F] (V : Speed F Ω ι κ) (m : ℝ) : Prop :=
  ∀ c > 0, ∀ S s i f, V (S.zoom c) (shrink c s) i (c • f) = c ^ m • V S s i f

/-- The velocity law of the simulation with one strength. The mobilities `M` of glide and `C` of climb are divided by `slow` as long as the
magnitude of the force does not exceed `b` times the strength. The further coordinate is the distance of glide. -/
def reduced {Ω ι : Type*} (b M C slow : ℝ) : Speed ℝ Ω ι Unit := fun S _ _ f =>
  let r := if √(f.1 ^ 2 + f.2 ^ 2) ≤ b * S.strength () then 1 / slow else 1
  ((r * (M * f.1), r * (C * f.2)), |r * (M * f.1)|)

/-- **Reduced mobility.** With the strength on the list this velocity law has `m = 1`. -/
theorem reduced_power {Ω ι : Type*} (b M C slow : ℝ) : (reduced b M C slow : Speed ℝ Ω ι Unit).Power 1 := by
  intro c hc S s i f
  have r : √((c * f.1) ^ 2 + (c * f.2) ^ 2) = c * √(f.1 ^ 2 + f.2 ^ 2) := by
    rw [show (c * f.1) ^ 2 + (c * f.2) ^ 2 = c ^ 2 * (f.1 ^ 2 + f.2 ^ 2) by ring, sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
  have t : √((c * f.1) ^ 2 + (c * f.2) ^ 2) ≤ b * (c * S.strength ()) ↔ √(f.1 ^ 2 + f.2 ^ 2) ≤ b * S.strength () := by
    rw [r, mul_left_comm]; exact mul_le_mul_iff_right₀ hc
  have a : ∀ x y : ℝ, x * (y * (c * f.1)) = c * (x * (y * f.1)) := fun x y => by ring
  have d : ∀ x y : ℝ, x * (y * (c * f.2)) = c * (x * (y * f.2)) := fun x y => by ring
  simp only [reduced, Setting.zoom, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, t, rpow_one, Prod.smul_mk, a, d, abs_mul c, abs_of_pos hc]

/-- **Form of a creep rate without lengths.** If `c` times the stress and all strengths make the rate `c^(m+2)` times as high, the rate is
`σ^(m+2)` times a function of the ratios of the strengths and the stress. For `m = 0` the power is 2. -/
theorem strengthForm {K : Type*} {R : ℝ → (K → ℝ) → ℝ} {m σ : ℝ} {s : K → ℝ}
    (h : ∀ c > 0, ∀ σ > 0, ∀ s : K → ℝ, (∀ j, 0 < s j) → R (c * σ) (fun j => c * s j) = c ^ (m + 2) * R σ s) (hσ : 0 < σ)
    (hs : ∀ j, 0 < s j) : R σ s = σ ^ (m + 2) * R 1 (fun j => s j / σ) := by
  have := h σ hσ 1 one_pos (fun j => s j / σ) fun j => div_pos (hs j) hσ
  simpa only [mul_one, mul_div_cancel₀ _ hσ.ne'] using this

/-- Elastic field between two parallel screw dislocations, without the factor `G b/(2π)`: `1/r` along the connecting line. -/
def screw (r : ℝ × ℝ) : ℝ × ℝ := (r.1 / (r.1 ^ 2 + r.2 ^ 2), r.2 / (r.1 ^ 2 + r.2 ^ 2))

/-- Force on the dislocation `i` from the applied stress `σ` along `e` and from all dislocations `A` and their copies `K` of the
cell with side `L`. `χ` are the signs, `B` stands for `G b²/(2π)`. -/
def screwForce (b B : ℝ) (e : ℝ × ℝ) (χ : ℕ → ℝ) (A : Finset ℕ) (K : Finset (ℝ × ℝ)) (σ L : ℝ) (r : ℕ → ℝ × ℝ) (i : ℕ) : ℝ × ℝ :=
  (χ i * b * σ) • e + ∑ p ∈ A ×ˢ K, (B * χ i * χ p.1) • screw (r i - r p.1 - L • p.2)

/-- **Screw dislocations.** In the scaled copy at `c` times the stress every force is `c` times as high. -/
theorem screwScaled {b B σ L c : ℝ} {e : ℝ × ℝ} {χ : ℕ → ℝ} {A : Finset ℕ} {K : Finset (ℝ × ℝ)} {r : ℕ → ℝ × ℝ} (hc : 0 < c)
    (i : ℕ) : screwForce b B e χ A K (c * σ) (L / c) (fun i => c⁻¹ • r i) i = c • screwForce b B e χ A K σ L r i := by
  have one (q : ℝ × ℝ) : screw (c⁻¹ • q) = c • screw q := by
    have : (c⁻¹ * q.1) ^ 2 + (c⁻¹ * q.2) ^ 2 = (c ^ 2)⁻¹ * (q.1 ^ 2 + q.2 ^ 2) := by field_simp
    ext
    · simp only [screw, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, this]
      rw [mul_div_mul_comm]; field_simp
    · simp only [screw, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, this]
      rw [mul_div_mul_comm]; field_simp
  unfold screwForce
  rw [smul_add, Finset.smul_sum]
  congr 1
  · rw [smul_smul]; congr 1; ring
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [show c⁻¹ • r i - c⁻¹ • r p.1 - (L / c) • p.2 = c⁻¹ • (r i - r p.1 - L • p.2) by
      rw [smul_sub, smul_sub, smul_smul, div_eq_inv_mul], one, smul_comm]

/-- **Field that falls as `1/r²`.** At the distance `r/c` it is `c²` times as high. With a width `h` of the defect that is divided by
`c` too, it is `c` times as high. -/
theorem squareField {h r c : ℝ} (hc : c ≠ 0) :
    h / (r / c) ^ 2 = c ^ 2 * (h / r ^ 2) ∧ h / c / (r / c) ^ 2 = c * (h / r ^ 2) := by
  constructor
  · rw [div_pow, div_div_eq_mul_div]; ring
  · rw [div_pow, div_div_eq_mul_div]; field_simp

/-! ## Sum rule for the exponent -/

/-- **Law with one strength**, `B σ^k (σ/s)^β`. The sensitivities are `k + β` for the stress and `-β` for the strength. `c` times the
stress changes the rate by `c^(k+β)`, `c` times the strength by `c^(-β)`, and both together by `c^k`. -/
theorem oneStrength {B k β x z : ℝ} (hB : 0 < B) :
    let R := fun σ s : ℝ => B * σ ^ k * (σ / s) ^ β
    HasDerivAt (fun x => log (R (exp x) (exp z))) (k + β) x ∧ HasDerivAt (fun z => log (R (exp x) (exp z))) (-β) z ∧
      ∀ c > 0, ∀ σ > 0, ∀ s > 0, R (c * σ) s = c ^ (k + β) * R σ s ∧ R σ (c * s) = c ^ (-β) * R σ s ∧
        R (c * σ) (c * s) = c ^ k * R σ s := by
  intro R
  have e : ∀ x z, log (R (exp x) (exp z)) = log B + k * x + β * (x - z) := fun x z => by
    simp only [R]
    rw [← exp_sub, log_mul (by positivity) (by positivity), log_mul hB.ne' (by positivity), log_rpow (exp_pos _), log_exp,
      log_rpow (exp_pos _), log_exp]
  refine ⟨?_, ?_, fun c hc σ hσ s hs => ⟨?_, ?_, ?_⟩⟩
  · simp only [e]
    exact ((((hasDerivAt_id' x).const_mul k).const_add (log B)).fun_add (((hasDerivAt_id' x).sub_const z).const_mul β)).congr_deriv
      (by ring)
  · simp only [e]
    exact ((((hasDerivAt_id' z).const_sub x).const_mul β).const_add (log B + k * x)).congr_deriv (by ring)
  · simp only [R]
    rw [mul_rpow hc.le hσ.le, mul_div_assoc, mul_rpow hc.le (by positivity), rpow_add hc]; ring
  · simp only [R]
    rw [show σ / (c * s) = c⁻¹ * (σ / s) by field_simp, mul_rpow (by positivity) (by positivity), inv_rpow hc.le, rpow_neg hc.le]
    ring
  · simp only [R]
    rw [mul_div_mul_left _ _ hc.ne', mul_rpow hc.le hσ.le]; ring

/-- The law `σ^3 (σ/s)^7` at 1.5 times the stress and the strength. -/
theorem Example.oneStrength_applied : (fun σ s : ℝ => 1 * σ ^ (3 : ℝ) * (σ / s) ^ (7 : ℝ)) (1.5 * 100) (1.5 * 200)
    = 1.5 ^ (3 : ℝ) * (fun σ s : ℝ => 1 * σ ^ (3 : ℝ) * (σ / s) ^ (7 : ℝ)) 100 200 :=
  ((oneStrength (B := 1) (k := 3) (β := 7) (x := 0) (z := 0) one_pos).2.2 1.5 (by norm_num) 100 (by norm_num) 200
    (by norm_num)).2.2

/-- The function of the next theorem: `y z (y + z)/(y² + z²)`, and 0 at the origin. -/
def kink (y z : ℝ) : ℝ := y * z * (y + z) / (y ^ 2 + z ^ 2)

/-- The logarithm of a rate with two entries of the list. The arguments are the logarithms of the stress and of the entries. The sign `a` or
`b` is 1 for a length and -1 for a strength. -/
def kinkRate (a b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := 3 * p.1 + kink (p.1 + a * p.2.1) (p.1 + b * p.2.2)

/-- **Partial derivatives alone are not sufficient**, for two lengths, two strengths, or one of each. The rate obeys the scaling law with
`m + 2 = 3`. At the origin its exponent is 4 and the two sensitivities are 0. It is not totally differentiable there. -/
theorem partialOnly {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (∀ x y z u, kinkRate a b (x + u, y - a * u, z - b * u) = kinkRate a b (x, y, z) + 3 * u) ∧
    HasDerivAt (fun x => kinkRate a b (x, 0, 0)) 4 0 ∧ HasDerivAt (fun y => kinkRate a b (0, y, 0)) 0 0 ∧
    HasDerivAt (fun z => kinkRate a b (0, 0, z)) 0 0 ∧ ¬DifferentiableAt ℝ (kinkRate a b) (0, 0, 0) := by
  have ha' : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb' : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  have h₀ : ∀ x y z u, kinkRate a b (x + u, y - a * u, z - b * u) = kinkRate a b (x, y, z) + 3 * u := fun x y z u => by
    have e₁ : x + u + a * (y - a * u) = x + a * y := by linear_combination -u * ha'
    have e₂ : x + u + b * (z - b * u) = x + b * z := by linear_combination -u * hb'
    simp only [kinkRate, e₁, e₂]; ring
  have h₁ : HasDerivAt (fun x => kinkRate a b (x, 0, 0)) 4 0 := by
    have e : (fun x : ℝ => kinkRate a b (x, 0, 0)) = fun x => 4 * x := by
      funext x
      rcases eq_or_ne x 0 with rfl | h
      · simp [kinkRate, kink]
      · simp only [kinkRate, kink, mul_zero, add_zero]; field_simp; ring
    rw [e]; simpa using (hasDerivAt_id (0 : ℝ)).const_mul 4
  have h₂ : HasDerivAt (fun y => kinkRate a b (0, y, 0)) 0 0 := by
    have e : (fun y : ℝ => kinkRate a b (0, y, 0)) = fun _ => 0 := by funext y; simp [kinkRate, kink]
    rw [e]; exact hasDerivAt_const _ _
  have h₃ : HasDerivAt (fun z => kinkRate a b (0, 0, z)) 0 0 := by
    have e : (fun z : ℝ => kinkRate a b (0, 0, z)) = fun _ => 0 := by funext z; simp [kinkRate, kink]
    rw [e]; exact hasDerivAt_const _ _
  refine ⟨h₀, h₁, h₂, h₃, fun h => ?_⟩
  obtain ⟨D, hD⟩ := h
  have along {p : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} (h0 : p 0 = (0, 0, 0)) (hp : HasDerivAt p v 0) :
      HasDerivAt (fun t => kinkRate a b (p t)) (D v) 0 :=
    (show HasFDerivAt (kinkRate a b) D (p 0) by rw [h0]; exact hD).comp_hasDerivAt 0 hp
  have i := hasDerivAt_id' (0 : ℝ)
  have c := hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have m (q : ℝ) : HasDerivAt (fun t : ℝ => -q * t) (-q) 0 := by simpa using i.const_mul (-q)
  have d₁ := (along rfl (i.prodMk (c.prodMk c))).unique h₁
  have d₂ := (along rfl (c.prodMk (i.prodMk c))).unique h₂
  have d₃ := (along rfl (c.prodMk (c.prodMk i))).unique h₃
  have d₄ : D (1, -a, -b) = 3 := by
    refine (along (by simp) (i.prodMk ((m a).prodMk (m b)))).unique ?_
    have e : (fun t : ℝ => kinkRate a b (t, -a * t, -b * t)) = fun t => 3 * t := by
      funext t
      have := h₀ 0 0 0 t
      simpa [kinkRate, kink] using this
    rw [e]; simpa using i.const_mul 3
  have s : ((1, -a, -b) : ℝ × ℝ × ℝ) = (1, 0, 0) + (-a) • (0, 1, 0) + (-b) • (0, 0, 1) := by simp
  rw [s, map_add, map_add, map_smul, map_smul, d₁, d₂, d₃] at d₄
  norm_num at d₄

/-- One length and one strength: the sum `n + q - p` is 4 and not 3. -/
theorem Example.partialOnly_applied : HasDerivAt (fun x => kinkRate 1 (-1) (x, 0, 0)) 4 0 ∧ (4 : ℝ) + 0 - 0 ≠ 3 :=
  ⟨(partialOnly (Or.inl rfl) (Or.inr rfl)).2.1, by norm_num⟩

/-- **A list with a single entry.** `a` is 1 for a length and -1 for a strength, and `f x y` is the logarithm of the rate. If the scaling law
holds and the exponent `n` exists, the sensitivity to the entry exists too, and it is `a (n - m - 2)`. Total differentiability is not needed. -/
theorem singleEntry {f : ℝ → ℝ → ℝ} {a m n x y : ℝ} (ha : a = 1 ∨ a = -1)
    (h : ∀ x y u, f (x + u) (y - a * u) = f x y + (m + 2) * u) (hn : HasDerivAt (fun x => f x y) n x) :
    HasDerivAt (fun y => f x y) (a * (n - (m + 2))) y := by
  have ha' : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have e : (fun z => f x z) = fun z => f (x + a * (z - y)) y + (m + 2) * (-a * (z - y)) := by
    funext z
    have := h (x + a * (z - y)) y (-a * (z - y))
    rw [show x + a * (z - y) + -a * (z - y) = x by ring, show y - a * (-a * (z - y)) = z by linear_combination (z - y) * ha'] at this
    exact this
  have l : HasDerivAt (fun z : ℝ => x + a * (z - y)) a y := by
    simpa using (((hasDerivAt_id' y).sub_const y).const_mul a).const_add x
  have c : HasDerivAt (fun z => f (x + a * (z - y)) y) (n * a) y := by
    have hn' : HasDerivAt (fun x => f x y) n (x + a * (y - y)) := by simpa using hn
    exact hn'.comp y l
  rw [e]
  exact (c.fun_add ((((hasDerivAt_id' y).sub_const y).const_mul (-a)).const_mul (m + 2))).congr_deriv (by ring)

/-- The law `3 x + 7 (x - y)` of one strength with the exponent 10: its sensitivity to the strength is -7. -/
theorem Example.singleEntry_applied : HasDerivAt (fun y => (fun x y : ℝ => 3 * x + 7 * (x - y)) 5 y) (-1 * (10 - (1 + 2))) 4 :=
  singleEntry (f := fun x y => 3 * x + 7 * (x - y)) (m := 1) (n := 10) (Or.inr rfl) (fun x y u => by ring)
    ((((hasDerivAt_id' (5 : ℝ)).const_mul 3).fun_add (((hasDerivAt_id' (5 : ℝ)).sub_const 4).const_mul 7)).congr_deriv (by norm_num))

/-- **Spacing of particles**, `B σ^k (σ l/(G b))^p`: the sensitivity is `k + p` for the stress and `p` for the length. -/
theorem particles {B k p M x y : ℝ} (hB : 0 < B) (hM : 0 < M) :
    HasDerivAt (fun x => log (B * exp x ^ k * (exp x * exp y / M) ^ p)) (k + p) x ∧
      HasDerivAt (fun y => log (B * exp x ^ k * (exp x * exp y / M) ^ p)) p y := by
  have e : ∀ x y, log (B * exp x ^ k * (exp x * exp y / M) ^ p) = log B + k * x + p * (x + y - log M) := fun x y => by
    rw [← exp_add, log_mul (by positivity) (by positivity), log_mul hB.ne' (by positivity), log_rpow (exp_pos _), log_exp,
      log_rpow (by positivity), log_div (by positivity) hM.ne', log_exp]
  constructor
  · simp only [e]
    exact ((((hasDerivAt_id' x).const_mul k).const_add (log B)).fun_add
      ((((hasDerivAt_id' x).add_const y).sub_const (log M)).const_mul p)).congr_deriv (by ring)
  · simp only [e]
    exact (((((hasDerivAt_id' y).const_add x).sub_const (log M)).const_mul p).const_add (log B + k * x)).congr_deriv (by ring)

/-- **Threshold stress.** The sensitivity of `B (σ - s)^k` to the threshold `s` is `-k s/(σ - s)`. Together with the exponent
`k σ/(σ - s)` it gives `k`. -/
theorem thresholdStrength {B k σ z : ℝ} (hB : 0 < B) (h : exp z < σ) :
    HasDerivAt (fun z => log (B * (σ - exp z) ^ k)) (-k * exp z / (σ - exp z)) z ∧
      k * σ / (σ - exp z) + -k * exp z / (σ - exp z) = k := by
  have p : 0 < σ - exp z := sub_pos.2 h
  constructor
  · have d := ((((hasDerivAt_exp z).const_sub σ).log p.ne').const_mul k).const_add (log B)
    refine (d.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [(continuous_exp.tendsto z).eventually_lt_const h] with y hy
    have q : 0 < σ - exp y := sub_pos.2 hy
    rw [log_mul hB.ne' (rpow_pos_of_pos q k).ne', log_rpow q]
  · field_simp; ring

/-- A threshold of 100 MPa at 150 MPa, and a threshold higher by 1 %: the rate decreases by the part `1 - 0.98³`, about 5.9 %. -/
theorem thresholdCase : 3 * (150 : ℝ) / (150 - 100) = 9 ∧ -3 * (100 : ℝ) / (150 - 100) = -6 ∧
    ((150 - 1.01 * 100) / (150 - 100) : ℝ) ^ 3 = 0.98 ^ 3 ∧ (0.0585 : ℝ) < 1 - 0.98 ^ 3 ∧ 1 - 0.98 ^ 3 < (0.0595 : ℝ) := by
  norm_num

/-- **Fixed number of sources.** `N` sources per volume have the distance `l = N^(-1/3)`. The law `σ^4.5 N^(-1/2)` is `σ^4.5 l^1.5`, and
it is cubic if `N` is proportional to the cube of the stress. -/
theorem sources {N C σ : ℝ} (hN : 0 < N) (hC : 0 < C) (hσ : 0 < σ) :
    N ^ (-(1 / 2) : ℝ) = (N ^ (-(1 / 3) : ℝ)) ^ (3 / 2 : ℝ) ∧
      σ ^ (4.5 : ℝ) * (C * σ ^ (3 : ℝ)) ^ (-(1 / 2) : ℝ) = C ^ (-(1 / 2) : ℝ) * σ ^ (3 : ℝ) := by
  constructor
  · rw [← rpow_mul hN.le]; norm_num
  · rw [mul_rpow hC.le (by positivity), ← rpow_mul hσ.le, mul_left_comm, ← rpow_add hσ]; norm_num

/-- **Threshold for a given exponent.** The exponent `k σ/(σ - s)` has the value `n` if `s/σ = 1 - k/n`. -/
theorem thresholdRatio {k n σ s : ℝ} (hn : n ≠ 0) (hσ : 0 < σ) (hs : s < σ) :
    k * σ / (σ - s) = n ↔ s / σ = 1 - k / n := by
  have p : σ - s ≠ 0 := (sub_pos.2 hs).ne'
  rw [div_eq_iff p, div_eq_iff hσ.ne', sub_mul, one_mul, div_mul_eq_mul_div, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
    div_eq_iff hn]
  constructor <;> intro h <;> linarith

/-- The rows of the table: threshold ratio `1 - 3/n` and factor `2^(n-3)`. -/
theorem thresholdTable : (1 - 3 / 5 : ℝ) = 0.4 ∧ |(1 - 3 / 7 : ℝ) - 0.57| < 0.005 ∧ (1 - 3 / 10 : ℝ) = 0.7 ∧ (1 - 3 / 15 : ℝ) = 0.8 ∧
    (2 : ℝ) ^ (5 - 3) = 4 ∧ (2 : ℝ) ^ (7 - 3) = 16 ∧ (2 : ℝ) ^ (10 - 3) = 128 ∧ (2 : ℝ) ^ (15 - 3) = 4096 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

/-- **Half the threshold.** In the law `(σ - s)^3` half the threshold multiplies the rate by `1/2³` of the factor that twice the stress gives. For
`s/σ = 0.7` this is 10.2, and the mean exponent from `σ` to `2σ` is 6.3. -/
theorem thresholdHalved : (∀ σ s : ℝ, ((σ - s / 2) / (σ - s)) ^ 3 = ((2 * σ - s) / (σ - s)) ^ 3 / 2 ^ 3) ∧
    |((1 - 0.7 / 2) / (1 - 0.7) : ℝ) ^ 3 - 10.2| < 0.05 ∧ |log (((2 * 1 - 0.7) / (1 - 0.7) : ℝ) ^ 3) / log 2 - 6.3| < 0.05 := by
  have l : 0 < log 2 := log_pos (by norm_num)
  refine ⟨fun σ s => by rw [← div_pow, div_div, mul_comm (σ - s) 2, ← div_div]; congr 2; ring, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> norm_num
  · have e : log (((2 * 1 - 0.7) / (1 - 0.7) : ℝ) ^ 3) = 3 * log (13 / 3) := by
      rw [show ((2 * 1 - 0.7) / (1 - 0.7) : ℝ) = 13 / 3 by norm_num, log_pow]; norm_num
    have key : ∀ (x y : ℝ) (i j : ℕ), 0 < x → x ^ i < y ^ j → i * log x < j * log y := fun x y i j hx h => by
      rw [← log_pow, ← log_pow]; exact log_lt_log (pow_pos hx i) h
    have a := key 2 (13 / 3) 25 12 two_pos (by norm_num)
    have b := key (13 / 3) 2 43 91 (by norm_num) (by rw [div_pow, div_lt_iff₀ (by positivity)]; norm_num)
    push_cast at a b
    have a' : 6.25 < 3 * log (13 / 3) / log 2 := by rw [lt_div_iff₀ l]; linarith
    have b' : 3 * log (13 / 3) / log 2 < 6.35 := by rw [div_lt_iff₀ l]; linarith
    rw [e, abs_lt]; constructor <;> linarith

/-- **One obstacle, two descriptions.** `M = G b`. The strength `M/l` has the logarithm `ln M - ln l`. If the logarithm `f` of the rate has
the sensitivity `q` to this strength, it has the sensitivity `-q` to the length. -/
theorem sameObstacle {f : ℝ → ℝ} {M q y : ℝ} (hM : 0 < M) (h : HasDerivAt f q (log (M / exp y))) :
    HasDerivAt (fun y => f (log (M / exp y))) (-q) y := by
  have e : (fun y => log (M / exp y)) = fun y => log M - y := by
    funext y; rw [log_div hM.ne' (exp_pos y).ne', log_exp]
  have d : HasDerivAt (fun y => log (M / exp y)) (-1) y := by rw [e]; simpa using (hasDerivAt_id' y).const_sub (log M)
  exact (h.comp y d).congr_deriv (by ring)

/-- **Sensitivity to a ratio.** `Φ` is the logarithm of a rate as a function of the logarithms of the ratios `σ/s_j`. If it has the
sensitivity `β` to the ratio `j`, the rate has the sensitivity `-β` to the strength `j`. -/
theorem ratio {K : Type*} [DecidableEq K] {Φ : (K → ℝ) → ℝ} {ζ : K → ℝ} {x β : ℝ} (j : K)
    (h : HasDerivAt (fun u => Φ (Function.update (fun i => x - ζ i) j u)) β (x - ζ j)) :
    HasDerivAt (fun z => Φ (fun i => x - Function.update ζ j z i)) (-β) (ζ j) := by
  have e : (fun z => Φ (fun i => x - Function.update ζ j z i))
      = (fun u => Φ (Function.update (fun i => x - ζ i) j u)) ∘ fun z => x - z := by
    funext z
    simp only [Function.comp_def]
    congr 1
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simp [Function.update_of_ne hi]
  rw [e]
  exact (HasDerivAt.comp (ζ j) h ((hasDerivAt_id' (ζ j)).const_sub x)).congr_deriv (by ring)

/-- **Sum rule solved for the exponent**, with the sensitivities `p` to the lengths, `q` to the strengths and `β = -q` to the
ratios. -/
theorem solved {I K : Type*} [Fintype I] [Fintype K] {n m : ℝ} {p : I → ℝ} {q β : K → ℝ}
    (h : n + ∑ j, q j - ∑ i, p i = m + 2) :
    n = m + 2 + ∑ i, p i - ∑ j, q j ∧ ((∀ j, β j = -q j) → n = m + 2 + ∑ i, p i + ∑ j, β j) := by
  refine ⟨by linarith, fun hβ => ?_⟩
  simp only [hβ, Finset.sum_neg_distrib]; linarith

/-- A case with the exponent 10, one length with 1.5 and one strength with -5.5. -/
theorem Example.solved_applied : (10 : ℝ) = 1 + 2 + ∑ _ : Unit, (1.5 : ℝ) - ∑ _ : Unit, (-5.5 : ℝ) :=
  (solved (β := fun _ : Unit => 5.5) (by norm_num)).1

/-- **Hyperbolic sine, sensitivity to the strength.** `ln (σ^k sinh(σ/s))` with `s = exp z` has the slope `-y coth y`, `y = σ/s`. -/
theorem sinhStrength {k σ z : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun z => k * log σ + log (sinh (σ / exp z)))
      (-(σ / exp z * cosh (σ / exp z) / sinh (σ / exp z))) z := by
  have p : 0 < sinh (σ / exp z) := sinh_pos_iff.2 (by positivity)
  have e : (fun z => σ / exp z) = fun z => σ * exp (-z) := by funext z; rw [exp_neg]; rfl
  have d : HasDerivAt (fun z => σ / exp z) (-(σ / exp z)) z := by
    rw [e, show -(σ / exp z) = σ * (exp (-z) * -1) by rw [exp_neg]; ring]
    exact ((hasDerivAt_neg z).exp).const_mul σ
  exact ((d.sinh.log p.ne').const_add (k * log σ)).congr_deriv (by ring)

/-- **Process with a fixed frequency.** `f` is the logarithm of the rate. Its arguments are the logarithms of the stress, the lengths, the
strengths and the frequency. In the scaled history the frequency is `c^(m+1)` times as high. The sum rule has the additional term
`(m+1) a`. If the rate is proportional to the frequency, `a = 1`, and the other terms have the sum 1. -/
theorem frequency {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    {f : ℝ × (I → ℝ) × (K → ℝ) × ℝ → ℝ} {m x w : ℝ} {l : I → ℝ} {s : K → ℝ} {D : ℝ × (I → ℝ) × (K → ℝ) × ℝ →L[ℝ] ℝ}
    (a : ∀ᶠ u in 𝓝 (0 : ℝ), f (x + u, fun i => l i - u, fun j => s j + u, w + (m + 1) * u) = f (x, l, s, w) + (m + 2) * u)
    (hD : HasFDerivAt f D (x, l, s, w)) :
    D (1, 0, 0, 0) + ∑ j, D (0, 0, Pi.single j 1, 0) - ∑ i, D (0, Pi.single i 1, 0, 0) + (m + 1) * D (0, 0, 0, 1) = m + 2 ∧
      ((∃ g : ℝ × (I → ℝ) × (K → ℝ) → ℝ, ∀ x l s w, f (x, l, s, w) = g (x, l, s) + w) →
        D (0, 0, 0, 1) = 1 ∧ D (1, 0, 0, 0) + ∑ j, D (0, 0, Pi.single j 1, 0) - ∑ i, D (0, Pi.single i 1, 0, 0) = 1) := by
  have along {p : ℝ → ℝ × (I → ℝ) × (K → ℝ) × ℝ} {v} (h0 : p 0 = (x, l, s, w)) (hp : HasDerivAt p v 0) :
      HasDerivAt (fun t => f (p t)) (D v) 0 :=
    (show HasFDerivAt f D (p 0) by rw [h0]; exact hD).comp_hasDerivAt 0 hp
  have i := hasDerivAt_id' (0 : ℝ)
  have h₁ : HasDerivAt (fun u : ℝ => ((x + u, fun i => l i - u, fun j => s j + u, w + (m + 1) * u) :
      ℝ × (I → ℝ) × (K → ℝ) × ℝ)) (1, fun _ => -1, fun _ => 1, m + 1) 0 := by
    refine (i.const_add x).prodMk ((hasDerivAt_pi.2 fun j => ?_).prodMk ((hasDerivAt_pi.2 fun j => i.const_add _).prodMk ?_))
    · simpa using i.const_sub (l j)
    · simpa using (i.const_mul (m + 1)).const_add w
  have h₂ : HasDerivAt (fun u : ℝ => f (x, l, s, w) + (m + 2) * u) (m + 2) 0 := by
    simpa using (i.const_mul (m + 2)).const_add (f (x, l, s, w))
  have e := (along (by simp) h₁).unique (h₂.congr_of_eventuallyEq a)
  have v : ((1, fun _ => -1, fun _ => 1, m + 1) : ℝ × (I → ℝ) × (K → ℝ) × ℝ) = (1, 0, 0, 0)
      + ∑ j, ((0, 0, Pi.single j 1, 0) : ℝ × (I → ℝ) × (K → ℝ) × ℝ)
      - ∑ i, ((0, Pi.single i 1, 0, 0) : ℝ × (I → ℝ) × (K → ℝ) × ℝ) + (m + 1) • (0, 0, 0, 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [Prod.fst_sum]
    · funext j; simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · funext j; simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  have r : D (1, 0, 0, 0) + ∑ j, D (0, 0, Pi.single j 1, 0) - ∑ i, D (0, Pi.single i 1, 0, 0) + (m + 1) * D (0, 0, 0, 1)
      = m + 2 := by
    rw [← e, v, map_add, map_sub, map_add, map_sum, map_sum, map_smul, smul_eq_mul]
  refine ⟨r, fun ⟨g, hg⟩ => ?_⟩
  have one : D (0, 0, 0, 1) = 1 := by
    have h : HasDerivAt (fun u : ℝ => ((x, l, s, w + u) : ℝ × (I → ℝ) × (K → ℝ) × ℝ)) (0, 0, 0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (i.const_add w)))
    refine (along (by simp) h).unique ?_
    simp only [hg, ← add_assoc]
    exact i.const_add _
  exact ⟨one, by rw [one] at r; linarith⟩

/-! ## Temperature dependence of a strength -/

/-- **Arrhenius factor.** `exp(-Q₀/(Rg T))` has the apparent activation energy `Q₀`. -/
theorem arrhenius (Q₀ : ℝ) {Rg T : ℝ} (hR : Rg ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun T => log (exp (-(Q₀ / (Rg * T))))) (Q₀ / (Rg * T ^ 2)) T := by
  simp only [log_exp]
  have h := ((hasDerivAt_inv hT).const_mul (Q₀ / Rg)).fun_neg
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_ <;> field_simp

/-- **Spacing that does not depend on temperature.** The strength `G b/l` has the `θ` of the modulus. -/
theorem spacingTheta {G : ℝ → ℝ} {b l Rg T θ : ℝ} (hG : ∀ T, 0 < G T) (hb : 0 < b) (hl : 0 < l)
    (h : HasDerivAt (fun T => log (G T)) (-θ / (Rg * T ^ 2)) T) :
    HasDerivAt (fun T => log (G T * b / l)) (-θ / (Rg * T ^ 2)) T := by
  have e : (fun T => log (G T * b / l)) = fun T => log (G T) + (log b - log l) := by
    funext t; rw [log_div (mul_pos (hG t) hb).ne' hl.ne', log_mul (hG t).ne' hb.ne']; ring
  rw [e]; exact h.add_const _

/-- **General form for positive values.** `a` and `b'` are the two scalings, for positive stress, modulus, lengths and strengths only. The
rate is `σ^(m+2)/G²` times a function of the ratios `σ l_i/(G b)` and `σ/s_j`. -/
theorem formPositive {I K : Type*} {R : ℝ → ℝ → (I → ℝ) → (K → ℝ) → ℝ} {m b : ℝ} (hb : 0 < b)
    (a : ∀ c > 0, ∀ σ > 0, ∀ G > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
      R (c * σ) G (fun i => l i / c) (fun j => c * s j) = c ^ (m + 2) * R σ G l s)
    (b' : ∀ c > 0, ∀ σ > 0, ∀ G > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
      R (c * σ) (c * G) l (fun j => c * s j) = c ^ m * R σ G l s) :
    ∃ F : (I → ℝ) → (K → ℝ) → ℝ, ∀ σ > 0, ∀ G > 0, ∀ l s, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
      R σ G l s = σ ^ (m + 2) / G ^ 2 * F (fun i => σ * l i / (G * b)) (fun j => σ / s j) := by
  refine ⟨fun u v => R 1 1 (fun i => u i * b) (fun j => (v j)⁻¹), fun σ hσ G hG l s hl hs => ?_⟩
  have h1 := b' G hG (σ / G) (div_pos hσ hG) 1 one_pos l (fun j => s j / G) hl (fun j => div_pos (hs j) hG)
  have h2 := a (σ / G) (div_pos hσ hG) 1 one_pos 1 one_pos (fun i => σ * l i / (G * b) * b) (fun j => (σ / s j)⁻¹)
    (fun i => by have := hl i; positivity) (fun j => by have := hs j; positivity)
  have e1 : (fun j => G * (s j / G)) = s := by funext j; field_simp
  have e2 : (fun i => σ * l i / (G * b) * b / (σ / G)) = l := by funext i; field_simp
  have e3 : (fun j => σ / G * (σ / s j)⁻¹) = fun j => s j / G := by funext j; have := hs j; field_simp
  rw [e1, mul_one, mul_div_cancel₀ _ hG.ne'] at h1
  rw [e2, e3, mul_one] at h2
  have e4 : G ^ m * (σ / G) ^ (m + 2) = σ ^ (m + 2) / G ^ 2 := by
    have : (0 : ℝ) < G ^ m := rpow_pos_of_pos hG m
    rw [div_rpow hσ.le hG.le, rpow_add hG, rpow_two]
    field_simp
  rw [h1, h2, ← mul_assoc, e4]

/-- It applies to the rate `σ³/G² · (σ l/(G b)) (σ/s)²` with one length and one strength. -/
theorem Example.formPositive_applied : ∃ F : (Unit → ℝ) → (Unit → ℝ) → ℝ, ∀ σ > 0, ∀ G > 0, ∀ l s : Unit → ℝ, (∀ i, 0 < l i) → (∀ j, 0 < s j) →
    (fun (σ G : ℝ) (l s : Unit → ℝ) => σ ^ (1 + 2 : ℝ) / G ^ 2 * (σ * l () / G * (σ / s ()) ^ 2)) σ G l s
      = σ ^ (1 + 2 : ℝ) / G ^ 2 * F (fun i => σ * l i / (G * 0.25)) (fun j => σ / s j) :=
  formPositive (m := 1) (by norm_num)
    (fun c hc σ hσ G hG l s _ hs => by
      have := hs ()
      simp only
      rw [mul_div_mul_left _ _ hc.ne', mul_rpow hc.le hσ.le]
      field_simp)
    (fun c hc σ hσ G hG l s _ hs => by
      have := hs ()
      simp only
      rw [mul_div_mul_left _ _ hc.ne', mul_rpow hc.le hσ.le, rpow_add hc, rpow_one, rpow_two]
      field_simp)

/-- **General form without lengths and strengths.** The rate is proportional to `σ^(m+2)/G²`. -/
theorem formConstant {R : ℝ → ℝ → ℝ} {m : ℝ} (a : ∀ c > 0, ∀ σ > 0, ∀ G > 0, R (c * σ) G = c ^ (m + 2) * R σ G)
    (b : ∀ c > 0, ∀ σ > 0, ∀ G > 0, R (c * σ) (c * G) = c ^ m * R σ G) :
    ∃ A, ∀ σ > 0, ∀ G > 0, R σ G = A * σ ^ (m + 2) / G ^ 2 := by
  obtain ⟨F, hF⟩ := formPositive (I := Empty) (K := Empty) (R := fun σ G _ _ => R σ G) (b := 1) one_pos
    (fun c hc σ hσ G hG _ _ _ _ => a c hc σ hσ G hG) (fun c hc σ hσ G hG _ _ _ _ => b c hc σ hσ G hG)
  refine ⟨F Empty.elim Empty.elim, fun σ hσ G hG => ?_⟩
  have h := hF σ hσ G hG Empty.elim Empty.elim (fun i => i.elim) (fun j => j.elim)
  rw [Subsingleton.elim (fun i : Empty => σ * i.elim / (G * 1)) Empty.elim,
    Subsingleton.elim (fun j : Empty => σ / j.elim) Empty.elim] at h
  rw [h]; ring

/-- **Force and the two stresses.** The force from the applied stress and from the fields `g` of the other dislocations is multiplied
by `c` if the applied stress and the modulus are multiplied by `c` at constant positions. `B` stands for `b²/(2π(1-ν))`. -/
theorem forceLinear {E J : Type*} [AddCommGroup E] [Module ℝ E] (A : Finset J) (g : J → E) (w : J → ℝ) (e : E)
    (χ b B σ G c : ℝ) : (χ * b * (c * σ)) • e + (c * G * B * χ) • ∑ j ∈ A, w j • g j
      = c • ((χ * b * σ) • e + (G * B * χ) • ∑ j ∈ A, w j • g j) := by
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

/-- **Condition (b) for a motion without events.** `r t` are the positions of all dislocations, `v` their velocities for the stress, the
modulus, the strengths and the positions, at constant lengths. The velocities are `c^m` times as high if all stresses are `c` times as
high. Then `r (c^m t)` is a motion at the stresses multiplied by `c`. A strain `e` that depends on the positions has the rate `c^m a`
for long times if it has the rate `a` for `r`. -/
theorem commonFactor {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → ℝ → (K → ℝ) → E → E} {r : ℝ → E}
    {e : E → ℝ} {σ G c m a : ℝ} {s : K → ℝ} (hc : 0 < c)
    (hv : ∀ q, v (c * σ) (c * G) (fun j => c * s j) q = c ^ m • v σ G s q) (h : ∀ t > 0, HasDerivAt r (v σ G s (r t)) t)
    (lim : Tendsto (fun t => e (r t) / t) atTop (𝓝 a)) :
    (∀ t > 0, HasDerivAt (fun t => r (c ^ m * t)) (v (c * σ) (c * G) (fun j => c * s j) (r (c ^ m * t))) t) ∧
      Tendsto (fun t => e (r (c ^ m * t)) / t) atTop (𝓝 (c ^ m * a)) := by
  have p : 0 < c ^ m := rpow_pos_of_pos hc m
  constructor
  · intro t ht
    rw [hv]
    have d : HasDerivAt (fun t => c ^ m * t) (c ^ m) t := by simpa using (hasDerivAt_id' t).const_mul (c ^ m)
    exact HasDerivAt.scomp t (h (c ^ m * t) (mul_pos p ht)) d
  · have l := (lim.comp (tendsto_id.const_mul_atTop p)).const_mul (c ^ m)
    refine l.congr fun t => ?_
    simp only [Function.comp_def, id]
    field_simp

/-- It applies to one dislocation with the velocity `σ` under the strain `10⁻³` times its path, at twice the stress. -/
theorem Example.commonFactor_applied : Tendsto (fun t : ℝ => (fun q : ℝ => 1e-3 * q) ((fun t => 50 * t) ((2 : ℝ) ^ (1 : ℝ) * t)) / t) atTop
    (𝓝 ((2 : ℝ) ^ (1 : ℝ) * 0.05)) := by
  refine (commonFactor (K := Empty) (v := fun σ _ _ _ => σ) (r := fun t => 50 * t) (σ := 50) (G := 6e4) (s := Empty.elim)
    (by norm_num) (fun q => by simp) (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (50 : ℝ)) ?_).2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp; norm_num

/-- **Ratio as a weighted mean.** From `n = k + Σ β` and `Q = QD + Σ β θ` with `n > k` and no negative `β`. -/
theorem weightedMean {K : Type*} [Fintype K] {k n Q QD : ℝ} {β θ : K → ℝ} (hn : n = k + ∑ j, β j)
    (hQ : Q = QD + ∑ j, β j * θ j) (h : k < n) (hβ : ∀ j, 0 ≤ β j) :
    (Q - QD) / (n - k) = ∑ j, β j / (∑ i, β i) * θ j ∧ (∀ j, 0 ≤ β j / ∑ i, β i) ∧ ∑ j, β j / (∑ i, β i) = 1 := by
  have p : 0 < ∑ j, β j := by linarith
  refine ⟨?_, fun j => div_nonneg (hβ j) p.le, by rw [← Finset.sum_div, div_self p.ne']⟩
  rw [show n - k = ∑ j, β j by linarith, show Q - QD = ∑ j, β j * θ j by linarith, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Two strengths with `β = 5, 2` and `θ = 30, 4` kJ/mol. -/
theorem Example.weightedMean_applied : ((438 : ℝ) - 280) / (10 - 3) = ∑ j : Fin 2, ![5, 2] j / (∑ i : Fin 2, ![5, 2] i) * ![30, 4] j :=
  (weightedMean (k := 3) (n := 10) (Q := 438) (QD := 280) (β := ![5, 2]) (θ := ![30, 4])
    (by simp [Fin.sum_univ_two]; norm_num) (by simp [Fin.sum_univ_two]; norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num)).1

/-- The numbers of the examples for one strength, in kJ/mol: `Q` for `θ = 30` and `θ = 6` at `n = 10`, and for the heat with `n = 10.1` and
`Q = 502` the `θ` that belongs to `QD = 280` and the `QD` that belongs to `θ = 3.7`. -/
theorem lineCases : (280 : ℝ) + 30 * (10 - 3) = 490 ∧ (280 : ℝ) + 6 * (10 - 3) = 322 ∧
    |((502 : ℝ) - 280) / (10.1 - 3) - 31| < 0.5 ∧ |((502 : ℝ) - 3.7 * (10.1 - 3)) - 476| < 0.5 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-- **Bypass, distance from the line of one strength.** `g₁` and `g₂` are the activation free energies at two stresses, with the relation of
the draft's Theorem 5 at both. -/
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

/-- Exercise 1, kJ/mol: the ratio of the differences is 2, the line for `θ = 6` is not met, its bound is, and the activation free energy
decreases by 15.5. -/
theorem exerciseBypass : ((414 : ℝ) - 400) / (12 - 5) = 2 ∧ (414 : ℝ) - 400 ≠ 6 * (12 - 5) ∧ (414 : ℝ) - 400 ≤ 6 * (12 - 5) ∧
    ∀ g₁ g₂ : ℝ, (414 : ℝ) - 400 = 6 * (12 - 5) + (1 + 6 / 7.43) * (g₂ - g₁) → |g₂ - g₁ + 15.5| < 0.05 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun g₁ g₂ h => ?_⟩
  norm_num at h
  rw [abs_lt]; constructor <;> linarith

/-- **Bypass with a linear activation free energy** `g₀ (S - σ)/S₀`. `S` is the strength with the `θ` of its temperature dependence, `S₀` a fixed
stress. The exponent is `k + g₀ σ/(S₀ Rg T)` and the apparent activation energy `QD + g₀ (S - σ)/S₀ + θ g₀ S/(S₀ Rg T)`. -/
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
      ((((hs.sub_const (exp x)).const_mul g₀).div_const S₀).fun_div ((hasDerivAt_id' T).const_mul Rg) (by positivity))
    refine h.congr_deriv ?_
    rcases eq_or_ne S₀ 0 with rfl | h0
    · simp
    · field_simp; ring

/-- The example of the textbook: `k = 3`, `g₀ = 155` and `QD = 280` kJ/mol, `S = S₀ = 850` MPa with `θ = 4.33` kJ/mol, 300 MPa at 894.15 K.
The exponent is 10.4, `Q` is 471 and the ratio `(Q - QD)/(n - k)` 26 kJ/mol. At a higher stress `Q` is lower. -/
theorem linearBypassCase :
    let y := 0.008314 * (894.15 : ℝ)
    let n := 3 + 155 * 300 / (850 * y)
    let Q := fun σ : ℝ => 280 + 155 * (850 - σ) / 850 + 4.33 * 155 * 850 / (850 * y)
    |n - 10.4| < 0.05 ∧ |Q 300 - 471| < 0.5 ∧ |(Q 300 - 280) / (n - 3) - 26| < 0.5 ∧ ∀ σ σ', σ < σ' → Q σ' < Q σ := by
  intro y n Q
  refine ⟨?_, ?_, ?_, fun σ σ' h => ?_⟩
  · simp only [n, y]; rw [abs_lt]; constructor <;> norm_num
  · simp only [Q, y]; rw [abs_lt]; constructor <;> norm_num
  · simp only [Q, n, y]; rw [abs_lt]; constructor <;> norm_num
  · simp only [Q]; linarith

/-- **Bypass with a decreasing exponent.** The activation free energy `G = S v · (S/σ)` has the form of the draft's Theorem 5 with `g(y) = 1/y`.
It decreases with stress. Here `n - k = G/(Rg T)` and `Q - QD = (n - k)(Rg T + 2 θ)`. -/
theorem bypassInverse {d S : ℝ → ℝ} {k v Rg QD θ x T : ℝ} (hR : 0 < Rg) (hT : 0 < T)
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt S (-θ * S T / (Rg * T ^ 2)) T) :
    let G := fun x T => S T * v * (S T / exp x)
    HasDerivAt (fun x => d T + k * x - G x T / (Rg * T)) (k + G x T / (Rg * T)) x ∧
      HasDerivAt (fun T => d T + k * x - G x T / (Rg * T)) ((QD + G x T / (Rg * T) * (Rg * T + 2 * θ)) / (Rg * T ^ 2)) T := by
  intro G
  have e : ∀ x T, G x T = S T ^ 2 * v * exp (-x) := fun x T => by simp only [G]; rw [exp_neg]; ring
  constructor
  · simp only [e]
    have h := (((hasDerivAt_id' x).const_mul k).const_add (d T)).fun_sub
      ((((hasDerivAt_neg x).exp).const_mul (S T ^ 2 * v)).div_const (Rg * T))
    exact h.congr_deriv (by ring)
  · simp only [e]
    have h := (hd.add_const (k * x)).fun_sub
      ((((hs.fun_pow 2).mul_const v).mul_const (exp (-x))).fun_div ((hasDerivAt_id' T).const_mul Rg) (by positivity))
    refine h.congr_deriv ?_
    field_simp; ring

/-- **The bound of class (b) needs `Δn > 0`.** For the law of `bypassInverse`, with positive `S`, `v` and `θ`, a higher stress gives a lower
activation free energy and a lower exponent, and the ratio of the differences is `Rg T + 2 θ`, which is above `θ`. -/
theorem bypassRatio {S v k Rg T QD θ σ₁ σ₂ : ℝ} (hS : 0 < S) (hv : 0 < v) (hR : 0 < Rg * T) (hθ : 0 < θ) (h₁ : 0 < σ₁) (h : σ₁ < σ₂) :
    let G := fun σ : ℝ => S * v * (S / σ)
    let n := fun σ => k + G σ / (Rg * T)
    let Q := fun σ => QD + G σ / (Rg * T) * (Rg * T + 2 * θ)
    G σ₂ < G σ₁ ∧ n σ₂ < n σ₁ ∧ (Q σ₂ - Q σ₁) / (n σ₂ - n σ₁) = Rg * T + 2 * θ ∧ θ < Rg * T + 2 * θ := by
  intro G n Q
  have g : G σ₂ < G σ₁ := mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hS h₁ h) (by positivity)
  have l : n σ₂ < n σ₁ := by simpa only [n, add_lt_add_iff_left] using div_lt_div_of_pos_right g hR
  refine ⟨g, l, ?_, by linarith⟩
  rw [div_eq_iff (sub_neg.2 l).ne]; simp only [n, Q]; ring

/-- At 850 K with `θ = 5` kJ/mol, `G/(Rg T) = 2` and 1 at `σ` and `2σ`, and `k = 3`: the exponent falls from 5 to 4, and the ratio is 17 kJ/mol. -/
theorem bypassRatioCase : (3 : ℝ) + 2 = 5 ∧ (3 : ℝ) + 1 = 4 ∧ |0.008314 * (850 : ℝ) + 2 * 5 - 17| < 0.1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩; rw [abs_lt]; constructor <;> norm_num

/-- **Strength that decreases with the duration, other form.** From the two equations of the draft's Theorem 7 (e), with
`Q₀ = QD + β θ`. -/
theorem durationForm {β η Q Qc Q₀ : ℝ} (h : (1 + β * η) * Q = Q₀ + β * η * Qc) : (1 + β * η) * (Q - Qc) = Q₀ - Qc := by
  linear_combination h

/-- The example with `θ = 6`, `QD = 488`, `Qc = 230` kJ/mol, `k = 3` and `β = 7`. -/
theorem durationCase : (3 : ℝ) + 7 = 10 ∧ (488 : ℝ) + 7 * 6 = 530 ∧ ((530 : ℝ) - 230) / 10 = 30 := by norm_num

/-- **Threshold law at several temperatures**, `D (σ - s)^k` with the threshold `s = S T`. Its apparent activation energy is
`QD + θ k s/(σ - s)`, and `n - k = k s/(σ - s)`. -/
theorem thresholdEnergy {d S : ℝ → ℝ} {k Rg QD θ σ T : ℝ} (h : S T < σ)
    (hd : HasDerivAt d (QD / (Rg * T ^ 2)) T) (hs : HasDerivAt S (-θ * S T / (Rg * T ^ 2)) T) :
    HasDerivAt (fun T => d T + k * log (σ - S T)) ((QD + θ * (k * S T / (σ - S T))) / (Rg * T ^ 2)) T ∧
      k * σ / (σ - S T) - k = k * S T / (σ - S T) := by
  have p : 0 < σ - S T := sub_pos.2 h
  constructor
  · refine (hd.fun_add (((hs.const_sub σ).log p.ne').const_mul k)).congr_deriv ?_
    have : σ - S T ≠ 0 := p.ne'
    rw [add_div]; congr 1
    field_simp
  · field_simp; ring

/-! ## Threshold stress, parallel mechanisms and distributed strengths -/

/-- **Threshold, high stress.** The exponent `k σ/(σ - s)` tends to `k`. -/
theorem thresholdLimit (k s : ℝ) : Tendsto (fun σ => k * σ / (σ - s)) atTop (𝓝 k) := by
  have h : Tendsto (fun σ => k + k * s / (σ - s)) atTop (𝓝 (k + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop s] with σ hσ
  have : σ - s ≠ 0 := (sub_pos.2 hσ).ne'
  field_simp; ring

/-- For `y > 0` the value of `y coth y` lies between `y` and `y + 1`. -/
theorem cothBounds {y : ℝ} (hy : 0 < y) : y < y * cosh y / sinh y ∧ y * cosh y / sinh y < y + 1 := by
  have p : 0 < sinh y := sinh_pos_iff.2 hy
  constructor
  · rw [lt_div_iff₀ p]; exact mul_lt_mul_of_pos_left (sinh_lt_cosh y) hy
  · rw [div_lt_iff₀ p]
    have e : cosh y - sinh y = exp (-y) := cosh_sub_sinh y
    have h : y * exp (-y) < sinh y := by
      rw [sinh_eq]
      have h1 : 2 * y + 1 < exp (2 * y) := add_one_lt_exp (by positivity)
      have h2 : exp y = exp (2 * y) * exp (-y) := by rw [← exp_add]; congr 1; ring
      have h3 := exp_pos (-y)
      rw [h2]; nlinarith
    nlinarith

/-- **Thermal activation, low and high stress.** The exponent `k + y coth y` tends to `k + 1` for `y → 0` and grows without
bound. -/
theorem sinhLimits (k : ℝ) : Tendsto (fun y => k + y * cosh y / sinh y) (𝓝[>] 0) (𝓝 (k + 1)) ∧
    Tendsto (fun y => k + y * cosh y / sinh y) atTop atTop := by
  constructor
  · refine tendsto_const_nhds.add ?_
    have d : HasDerivAt sinh 1 0 := by simpa using hasDerivAt_sinh 0
    have h : Tendsto (fun y => cosh y / (y⁻¹ * sinh y)) (𝓝[>] 0) (𝓝 (1 / 1)) := by
      refine Tendsto.div ?_ ?_ one_ne_zero
      · simpa using (continuous_cosh.tendsto 0).mono_left nhdsWithin_le_nhds
      · have := d.tendsto_slope_zero_right
        simp only [zero_add, sinh_zero, sub_zero, smul_eq_mul] at this
        exact this
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : y ≠ 0 := (mem_Ioi.1 hy).ne'
    field_simp
  · refine tendsto_atTop_add_const_left _ _ (tendsto_atTop_mono' _ ?_ tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with y hy using (cothBounds hy).1.le

/-- **Two parallel power laws**, `A₁ σ^a + A₂ σ^c` with `a < c`. `w` is the share of the second. The exponent is `a + w (c - a)`, lies between
`a` and `c`, increases with the slope `w (1 - w) (c - a)² > 0`, and tends to `a` at low and to `c` at high stress. -/
theorem twoPowers {A₁ A₂ a c : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) (h : a < c) :
    let r := fun x => A₁ * exp x ^ a + A₂ * exp x ^ c
    let w := fun x => A₂ * exp x ^ c / r x
    let n := fun x => a + w x * (c - a)
    (∀ x, HasDerivAt (fun x => log (r x)) (n x) x ∧ a < n x ∧ n x < c ∧
      HasDerivAt n (w x * (1 - w x) * (c - a) ^ 2) x ∧ 0 < w x * (1 - w x) * (c - a) ^ 2) ∧
      Tendsto n atBot (𝓝 a) ∧ Tendsto n atTop (𝓝 c) := by
  intro r w n
  have pa (x : ℝ) : 0 < A₁ * exp x ^ a := by positivity
  have pc (x : ℝ) : 0 < A₂ * exp x ^ c := by positivity
  have pr (x : ℝ) : 0 < r x := add_pos (pa x) (pc x)
  have hp (B p x : ℝ) : HasDerivAt (fun x => B * exp x ^ p) (p * (B * exp x ^ p)) x := by
    have e : (fun x => B * exp x ^ p) = fun x => B * exp (x * p) := by funext y; rw [← exp_mul]
    rw [e, ← exp_mul]
    exact ((((hasDerivAt_id' x).mul_const p).exp).const_mul B).congr_deriv (by ring)
  have dr (x : ℝ) : HasDerivAt r (a * (A₁ * exp x ^ a) + c * (A₂ * exp x ^ c)) x := (hp A₁ a x).fun_add (hp A₂ c x)
  have w0 (x : ℝ) : 0 < w x := div_pos (pc x) (pr x)
  have w1 (x : ℝ) : w x < 1 := (div_lt_one (pr x)).2 (by simp only [r]; linarith [pa x])
  have hca : 0 < c - a := sub_pos.2 h
  have ew (x : ℝ) : w x = (1 + A₁ / A₂ * exp (-((c - a) * x)))⁻¹ := by
    simp only [w, r]
    rw [show exp (-((c - a) * x)) = exp x ^ a / exp x ^ c by rw [← exp_mul, ← exp_mul, ← exp_sub]; congr 1; ring]
    have := pc x; have := pa x
    have h3 : 0 < exp x ^ c := by positivity
    field_simp
    ring
  refine ⟨fun x => ⟨?_, by nlinarith [w0 x, mul_pos (w0 x) hca], by nlinarith [w1 x, mul_pos (sub_pos.2 (w1 x)) hca], ?_,
    by have := w0 x; have := sub_pos.2 (w1 x); positivity⟩, ?_, ?_⟩
  · refine ((dr x).log (pr x).ne').congr_deriv ?_
    have := (pr x).ne'
    simp only [n, w]; field_simp; simp only [r]; ring
  · refine ((((hp A₂ c x).fun_div (dr x) (pr x).ne').mul_const (c - a)).const_add a).congr_deriv ?_
    have := (pr x).ne'
    simp only [w]; field_simp; simp only [r]; ring
  · have t : Tendsto (fun x => exp (-((c - a) * x))) atBot atTop :=
      tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp (tendsto_id.const_mul_atBot hca))
    have t' : Tendsto w atBot (𝓝 0) := by
      simp only [funext ew]
      exact (tendsto_atTop_add_const_left _ 1 (t.const_mul_atTop (div_pos h₁ h₂))).inv_tendsto_atTop
    simpa [n] using (t'.mul_const (c - a)).const_add a
  · have t : Tendsto (fun x => exp (-((c - a) * x))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hca))
    have t' : Tendsto w atTop (𝓝 1) := by
      simp only [funext ew]
      simpa using ((t.const_mul (A₁ / A₂)).const_add 1).inv₀ (by simp)
    simpa [n] using (t'.mul_const (c - a)).const_add a

/-- The exponents 3 and 13 with equal constants, at the stress 1. -/
theorem Example.twoPowers_applied : (fun x => (3 : ℝ) + 1 * exp x ^ (13 : ℝ) / (1 * exp x ^ (3 : ℝ) + 1 * exp x ^ (13 : ℝ)) * (13 - 3)) 0 < 13 :=
  ((twoPowers (A₁ := 1) (A₂ := 1) (a := 3) (c := 13) one_pos one_pos (by norm_num)).1 0).2.2.1

/-- **Largest increase for two power laws.** `w (1 - w) d²` is at most `d²/4`, with equality only for equal shares. -/
theorem largestIncrease {w d : ℝ} (hd : d ≠ 0) : w * (1 - w) * d ^ 2 ≤ d ^ 2 / 4 ∧ (w * (1 - w) * d ^ 2 = d ^ 2 / 4 ↔ w = 1 / 2) := by
  have p : 0 < d ^ 2 := by positivity
  have e : d ^ 2 / 4 - w * (1 - w) * d ^ 2 = (w - 1 / 2) ^ 2 * d ^ 2 := by ring
  refine ⟨by nlinarith [mul_nonneg (sq_nonneg (w - 1 / 2)) p.le], fun h => ?_, ?_⟩
  · have z : (w - 1 / 2) ^ 2 * d ^ 2 = 0 := by rw [← e, h, sub_self]
    have := pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 z).resolve_right p.ne')
    linarith
  · rintro rfl; ring

/-- Two mechanisms with the exponents 3 and 13 and equal rates: the exponent 8 and the increase 25. At 1.04 times the stress the exponent is
8.97. -/
theorem equalRatesCase : (1 / 2 : ℝ) * 3 + 1 / 2 * 13 = 8 ∧ (1 / 2 : ℝ) * (3 - 8) ^ 2 + 1 / 2 * (13 - 8) ^ 2 = 25 ∧
    |3 + (1.04 : ℝ) ^ 13 / (1.04 ^ 3 + 1.04 ^ 13) * (13 - 3) - 8.97| < 0.005 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_lt]; constructor <;> norm_num

/-- **Positive variance.** With positive shares and two different exponents the weighted variance of the exponents is positive. -/
theorem variancePositive {I : Type*} [Fintype I] {w n : I → ℝ} (N : ℝ) (hw : ∀ i, 0 < w i) {i j : I} (h : n i ≠ n j) :
    0 < ∑ i, w i * (n i - N) ^ 2 := by
  have z : n i ≠ N ∨ n j ≠ N := by by_contra! H; exact h (H.1.trans H.2.symm)
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)) ?_
  rcases z with z | z
  · exact ⟨i, Finset.mem_univ i, mul_pos (hw i) (sq_pos_of_ne_zero (sub_ne_zero.2 z))⟩
  · exact ⟨j, Finset.mem_univ j, mul_pos (hw j) (sq_pos_of_ne_zero (sub_ne_zero.2 z))⟩

/-- **Mean of the exponent over the logarithm of the stress.** `f` is the logarithm of the rate, `n` its slope, continuous between the two
stresses. The mean of `n` is the slope between the two end points. -/
theorem meanExponent {f n : ℝ → ℝ} {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) (hf : ∀ x ∈ Icc x₁ x₂, HasDerivAt f (n x) x)
    (hn : ContinuousOn n (Icc x₁ x₂)) : (∫ x in x₁..x₂, n x) / (x₂ - x₁) = (f x₂ - f x₁) / (x₂ - x₁) := by
  rw [← uIcc_of_le h] at hf hn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hn.intervalIntegrable]

/-- A single power law with the exponent 10 from 69 to 241 MPa: the rate divided by `σ^3` increases by the factor `(241/69)^7`. -/
theorem growthCase : (6000 : ℝ) < (241 / 69) ^ 7 := by norm_num

/-- **Unbounded distribution, example.** For `φ(y) = exp(-y)` and `β = 7` the integral is `6! = 720`. -/
theorem factorial : ∫ y in Ioi (0 : ℝ), y ^ ((7 : ℝ) - 1) * exp (-y) = 720 := by
  have h := Gamma_eq_integral (s := 7) (by norm_num)
  have g : Gamma 7 = 720 := by
    have := Gamma_nat_eq_factorial 6
    rw [show ((6 : ℕ) : ℝ) + 1 = 7 by norm_num] at this
    rw [this]; norm_num [Nat.factorial]
  rw [← g, h]
  exact setIntegral_congr_fun measurableSet_Ioi fun y _ => mul_comm _ _

/-- **Exponent of a single region.** In the example with `φ(y) = e^(-y)` and `k = 3` a region of the strength `s` has the exponent `3 + s/σ`. It
is 10 only at `σ = s/7`. -/
theorem regionExponent (s x : ℝ) :
    HasDerivAt (fun x => log (exp x ^ (3 : ℝ) * exp (-(s / exp x)))) (3 + s / exp x) x ∧ (3 + s / exp x = 10 ↔ exp x = s / 7) := by
  constructor
  · have e : (fun x => log (exp x ^ (3 : ℝ) * exp (-(s / exp x)))) = fun x => 3 * x - s * exp (-x) := by
      funext x
      rw [log_mul (by positivity) (by positivity), log_exp, log_rpow (exp_pos x), log_exp, exp_neg]; ring
    rw [e]
    refine (((hasDerivAt_id' x).const_mul 3).fun_sub (((hasDerivAt_neg x).exp).const_mul s)).congr_deriv ?_
    rw [exp_neg]; ring
  · have p := exp_pos x
    rw [← eq_sub_iff_add_eq', div_eq_iff p.ne', eq_div_iff (by norm_num)]
    constructor <;> intro h <;> linarith

/-- **Unbounded distribution, failure of the condition.** If the rate function `φ` is `q > 0` for all ratios above `y₀`, the integral does
not exist for `β > 0`. -/
theorem notIntegrable {φ : ℝ → ℝ} {β q y₀ : ℝ} (hβ : 0 < β) (hq : 0 < q) (h : ∀ y > y₀, φ y = q) :
    ¬IntegrableOn (fun y => y ^ (β - 1) * φ y) (Ioi 0) := by
  intro H
  have p : 0 < max y₀ 1 := lt_max_of_lt_right one_pos
  have a := (H.mono_set (Ioi_subset_Ioi p.le)).mul_const q⁻¹
  have b : IntegrableOn (fun y : ℝ => y ^ (β - 1)) (Ioi (max y₀ 1)) := by
    refine IntegrableOn.congr_fun a (fun y hy => ?_) measurableSet_Ioi
    have : y₀ < y := (le_max_left _ _).trans_lt hy
    simp only [h y this]
    field_simp
  have := (integrableOn_Ioi_rpow_iff p).1 b
  linarith

/-- **Volume fraction and rate of a bounded distribution.** The density of the strengths is `β s^(β-1)/s_m^β` from 0 to `s_m`. Its integral
up to `s_m` is 1, and up to the stress `σ` it is the fraction `(σ/s_m)^β`. If regions with a strength below `σ` creep at the rate `σ^k` and the others at
`σ^k/S`, the sum of the rates is `σ^k (f + (1 - f)/S)`. -/
theorem boundedRate {β k S sm σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (hs : 0 < sm) :
    let p := fun s : ℝ => β * s ^ (β - 1) / sm ^ β
    (∫ s in (0 : ℝ)..sm, p s) = 1 ∧ (∫ s in (0 : ℝ)..σ, p s) = (σ / sm) ^ β ∧
      (∫ s in (0 : ℝ)..σ, p s * σ ^ k) + (∫ s in σ..sm, p s * (σ ^ k / S))
        = σ ^ k * ((σ / sm) ^ β + (1 - (σ / sm) ^ β) / S) := by
  intro p
  have q : sm ^ β ≠ 0 := (rpow_pos_of_pos hs β).ne'
  have one (a b : ℝ) : (∫ s in a..b, p s) = (b ^ β - a ^ β) / sm ^ β := by
    have e : p = fun s => β / sm ^ β * s ^ (β - 1) := by funext s; simp only [p]; ring
    rw [e, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [one, zero_rpow hβ.ne', sub_zero, div_self q]
  · rw [one, zero_rpow hβ.ne', sub_zero, div_rpow hσ.le hs.le]
  · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, one, one, zero_rpow hβ.ne', sub_zero,
      div_rpow hσ.le hs.le]
    have : (sm ^ β - σ ^ β) / sm ^ β = 1 - σ ^ β / sm ^ β := by rw [sub_div, div_self q]
    rw [this]; ring

/-- **Bounded distribution as two power laws.** With the highest strength `s_m` the rate is the sum of two power laws with the exponents `k`
and `k + β`. -/
theorem boundedTwo {B k β S sm σ : ℝ} (hσ : 0 < σ) (hs : 0 < sm) :
    B * σ ^ k * ((σ / sm) ^ β + (1 - (σ / sm) ^ β) / S)
      = B / S * σ ^ k + B * (1 - 1 / S) * sm ^ (-β) * σ ^ (k + β) := by
  rw [div_rpow hσ.le hs.le, rpow_add hσ, rpow_neg hs.le]; ring

/-- **Two power laws as a bounded distribution.** For every sum of two power laws and every factor `S > 1` there are a constant `B` and a highest
strength `s_m` for which the bounded distribution has the same rate. It describes a distribution for stresses below `s_m`. -/
theorem twoBounded {A₁ A₂ k β S : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) (hβ : 0 < β) (hS : 1 < S) :
    ∃ B > 0, ∃ sm > 0, ∀ σ > 0, A₁ * σ ^ k + A₂ * σ ^ (k + β) = B * σ ^ k * ((σ / sm) ^ β + (1 - (σ / sm) ^ β) / S) := by
  have hS0 : 0 < S := by linarith
  have q : 0 < A₁ * (S - 1) / A₂ := div_pos (mul_pos h₁ (by linarith)) h₂
  refine ⟨A₁ * S, by positivity, (A₁ * (S - 1) / A₂) ^ (1 / β), rpow_pos_of_pos q _, fun σ hσ => ?_⟩
  rw [boundedTwo hσ (rpow_pos_of_pos q _), ← rpow_mul q.le, show 1 / β * -β = -1 by field_simp, rpow_neg_one]
  have : S - 1 ≠ 0 := by linarith
  field_simp

/-- **Bounded distribution, increase of the exponent.** The exponent `k + β w` has the slope `β² w (1 - w) > 0`. `x` and `μ` are the logarithms
of the stress and of the highest strength. -/
theorem boundedIncrease {k β S μ x : ℝ} (hβ : 0 < β) (hS : 1 < S) :
    let p := fun x => exp (β * (x - μ))
    let w := fun x => p x * (1 - 1 / S) / (p x * (1 - 1 / S) + 1 / S)
    HasDerivAt (fun x => k + β * w x) (β ^ 2 * (w x * (1 - w x))) x ∧ 0 < β ^ 2 * (w x * (1 - w x)) := by
  intro p w
  have hS0 : 0 < S := by linarith
  have hi : 0 < 1 / S := by positivity
  have hj : 0 < 1 - 1 / S := by rw [sub_pos, div_lt_one hS0]; exact hS
  have hp : 0 < p x := exp_pos _
  have hd : 0 < p x * (1 - 1 / S) + 1 / S := by positivity
  have h1 : HasDerivAt p (p x * β) x := by simpa [p] using (((hasDerivAt_id x).sub_const μ).const_mul β).exp
  have hw : 0 < w x := by simp only [w]; positivity
  have hw1 : w x < 1 := by simp only [w]; rw [div_lt_one hd]; linarith
  have h2 := h1.mul_const (1 - 1 / S)
  refine ⟨(((h2.fun_div (h2.add_const (1 / S)) hd.ne').const_mul β).const_add k).congr_deriv ?_, ?_⟩
  · simp only [w]
    generalize p x = P at *
    generalize 1 - 1 / S = a at *
    generalize 1 / S = i at *
    field_simp
  · have := sub_pos.2 hw1; positivity

/-- **Range with at least half of the increase.** It begins at `s_m (S - 1)^(-1/β)`. This is below `s_m` only for `S > 2`. Where the volume
fraction is `1/(S - 1)`, the weight is one half. -/
theorem halfRange {β S sm : ℝ} (hβ : 0 < β) (hS : 1 < S) (hs : 0 < sm) :
    (sm * (S - 1) ^ (-1 / β) < sm ↔ 2 < S) ∧
      1 / (S - 1) * (1 - 1 / S) / (1 / (S - 1) * (1 - 1 / S) + 1 / S) = 1 / 2 := by
  have h1 : 0 < S - 1 := by linarith
  constructor
  · rw [mul_lt_iff_lt_one_right hs, neg_div, rpow_neg h1.le, inv_lt_one_iff₀]
    have hb : 0 < 1 / β := by positivity
    constructor
    · rintro (h | h)
      · exact absurd (rpow_pos_of_pos h1 _) (not_lt.2 h)
      · by_contra! H
        exact absurd h (not_lt.2 (rpow_le_one h1.le (by linarith) hb.le))
    · exact fun h => Or.inr (one_lt_rpow (by linarith) hb)
  · have e : 1 / (S - 1) * (1 - 1 / S) = 1 / S := by field_simp
    have : 0 < S := by linarith
    rw [e]; field_simp; norm_num

/-- The example with `β = 7`, `S = 129` and `s_m = 200` MPa: the range begins at 100 MPa, with the exponent 6.5. -/
theorem halfCase : (200 : ℝ) * (129 - 1) ^ (-1 / 7 : ℝ) = 100 ∧ (100 / 200 : ℝ) ^ (7 : ℝ) = 1 / (129 - 1) ∧
    (3 : ℝ) + 7 * (1 / 2) = 6.5 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [show (129 - 1 : ℝ) = 2 ^ (7 : ℝ) by rw [show (7 : ℝ) = (7 : ℕ) by norm_num, rpow_natCast]; norm_num,
      ← rpow_mul (by norm_num), show (7 : ℝ) * (-1 / 7) = -1 by norm_num, rpow_neg_one]
    norm_num
  · rw [show (7 : ℝ) = (7 : ℕ) by norm_num, rpow_natCast]; norm_num

/-- The exponents of the two examples with `k = 3`: a threshold of 100 MPa at 150, 200 and 400 MPa, and thermal activation with `s = 20` MPa at
140 and 200 MPa, that is `y = 7` and `y = 10`. -/
theorem formCases : 3 * (150 : ℝ) / (150 - 100) = 9 ∧ 3 * (200 : ℝ) / (200 - 100) = 6 ∧ 3 * (400 : ℝ) / (400 - 100) = 4 ∧
    |3 + 7 * cosh 7 / sinh 7 - 10| < 0.001 ∧ |3 + 10 * cosh 10 / sinh 10 - 13| < 0.001 := by
  have near {y : ℝ} (h7 : 7 ≤ y) (h10 : y ≤ 10) : |3 + y * cosh y / sinh y - (3 + y)| < 0.001 := by
    have p : 0 < sinh y := sinh_pos_iff.2 (by linarith)
    have e : cosh y - sinh y = exp (-y) := cosh_sub_sinh y
    have big : 1000 < exp y := by
      have h := exp_one_gt_d9
      have h1 : (2.7 : ℝ) ^ 7 < exp 1 ^ 7 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      rw [← exp_natCast_mul] at h1
      have h2 : exp (((7 : ℕ) : ℝ) * 1) ≤ exp y := exp_le_exp.2 (by simpa using h7)
      have h3 : (1000 : ℝ) < 2.7 ^ 7 := by norm_num
      exact h3.trans (h1.trans_le h2)
    have small : exp (-y) < 1 / 1000 := by
      rw [exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) big
    have hs : 499 < sinh y := by rw [sinh_eq]; linarith
    have r : 3 + y * cosh y / sinh y - (3 + y) = y * exp (-y) / sinh y := by rw [← e]; field_simp; ring
    have pos := exp_pos (-y)
    rw [r, abs_of_pos (by positivity), div_lt_iff₀ p]
    nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simpa using (by norm_num : (3 : ℝ) + 7 = 10) ▸ near (y := 7) le_rfl (by norm_num)
  · simpa using (by norm_num : (3 : ℝ) + 10 = 13) ▸ near (y := 10) (by norm_num) le_rfl

/-- **Threshold law and power law together**, `(u - 1)^3 + e u^10` with `u = σ/s > 1`: the exponent, and its values for `e = 10⁻⁹` at 2, 10 and 30
times the threshold. It decreases and then increases. -/
theorem mixed {e s x : ℝ} (he : 0 ≤ e) (hs : 0 < s) (h : s < exp x) :
    HasDerivAt (fun x => log ((exp x / s - 1) ^ 3 + e * (exp x / s) ^ 10))
      ((3 * (exp x / s) * (exp x / s - 1) ^ 2 + 10 * e * (exp x / s) ^ 10) / ((exp x / s - 1) ^ 3 + e * (exp x / s) ^ 10)) x := by
  have u : 1 < exp x / s := (one_lt_div hs).2 h
  have p : 0 < (exp x / s - 1) ^ 3 + e * (exp x / s) ^ 10 := by have := sub_pos.2 u; positivity
  have d := (hasDerivAt_exp x).div_const s
  refine ((((d.sub_const 1).fun_pow 3).fun_add ((d.fun_pow 10).const_mul e)).log p.ne').congr_deriv ?_
  congr 1
  norm_num; ring

/-- The values at 2, 10 and 30 times the threshold: 6.0, 3.4 and 9.7. -/
theorem mixedCases : let n := fun u : ℝ => (3 * u * (u - 1) ^ 2 + 10 * 1e-9 * u ^ 10) / ((u - 1) ^ 3 + 1e-9 * u ^ 10)
    |n 2 - 6| < 0.05 ∧ |n 10 - 3.4| < 0.05 ∧ |n 30 - 9.7| < 0.05 := by
  intro n
  refine ⟨?_, ?_, ?_⟩ <;> simp only [n] <;> rw [abs_lt] <;> constructor <;> norm_num

/-- `y coth y` has the value 7 for some `y` between 1 and 7. -/
theorem cothSeven : ∃ y : ℝ, 0 < y ∧ y * cosh y / sinh y = 7 := by
  have c : ContinuousOn (fun y : ℝ => y * cosh y / sinh y) (Icc 1 7) :=
    (continuous_id.mul continuous_cosh).continuousOn.div continuous_sinh.continuousOn
      fun y hy => (sinh_pos_iff.2 (one_pos.trans_le hy.1)).ne'
  have l := (cothBounds one_pos).2
  have r := (cothBounds (y := 7) (by norm_num)).1
  have l' : (1 : ℝ) + 1 ≤ 7 := by norm_num
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 7) c ⟨l.le.trans l', r.le⟩
  exact ⟨y, by linarith [hy.1], e⟩

/-- **The exponent 10 at one stress in every form**, with `k = 3`: a threshold, thermal activation, the exponents 3 and 17 with equal rates, a
bounded distribution with `β = 14` and `S = 3` at the volume fraction 1/2, and an unbounded distribution with `β = 7`. -/
theorem everyForm {σ : ℝ} (hσ : 0 < σ) :
    (∃ s, 0 < s ∧ s < σ ∧ 3 * σ / (σ - s) = 10) ∧ (∃ s, 0 < s ∧ 3 + σ / s * cosh (σ / s) / sinh (σ / s) = 10) ∧
      (∃ A > 0, 3 + A * σ ^ (17 : ℝ) / (σ ^ (3 : ℝ) + A * σ ^ (17 : ℝ)) * (17 - 3) = 10) ∧
      (∃ sm, σ < sm ∧ (σ / sm) ^ (14 : ℝ) = 1 / 2 ∧ (3 : ℝ) + 14 * (1 / 2 * (1 - 1 / 3) / (1 / 2 * (1 - 1 / 3) + 1 / 3)) = 10) ∧
      (3 : ℝ) + 7 = 10 := by
  refine ⟨⟨0.7 * σ, by positivity, by linarith, ?_⟩, ?_, ⟨σ ^ (-14 : ℝ), by positivity, ?_⟩, ⟨2 ^ (1 / 14 : ℝ) * σ, ?_, ?_, by norm_num⟩,
    by norm_num⟩
  · rw [div_eq_iff (by linarith : σ - 0.7 * σ ≠ 0)]; ring
  · obtain ⟨y, p, e⟩ := cothSeven
    refine ⟨σ / y, by positivity, ?_⟩
    rw [div_div_cancel₀ hσ.ne', e]; norm_num
  · rw [← rpow_add hσ, show (-14 : ℝ) + 17 = 3 by norm_num]
    have : 0 < σ ^ (3 : ℝ) := by positivity
    field_simp; norm_num
  · exact lt_mul_of_one_lt_left hσ (one_lt_rpow (by norm_num) (by norm_num))
  · rw [mul_comm, ← div_div, div_self hσ.ne', one_div, inv_rpow (by positivity), ← rpow_mul (by norm_num)]; norm_num

/-- Exercise 1: two rates with the ratio 512 at 100 and 200 MPa. The mean exponent is 9. The cubic threshold law with this ratio has the threshold
`600/7` MPa, with the exponents 21 and 5.25. -/
theorem exerciseThreshold : log 512 / log (200 / 100) = 9 ∧
    (∀ s : ℝ, s < 100 → (((200 - s) / (100 - s)) ^ 3 = 512 ↔ s = 600 / 7)) ∧
    3 * (100 : ℝ) / (100 - 600 / 7) = 21 ∧ 3 * (200 : ℝ) / (200 - 600 / 7) = 5.25 := by
  refine ⟨?_, fun s hs => ?_, by norm_num, by norm_num⟩
  · rw [show (512 : ℝ) = 2 ^ 9 by norm_num, show (200 / 100 : ℝ) = 2 by norm_num, log_pow]
    have : log 2 ≠ 0 := (log_pos one_lt_two).ne'
    field_simp; norm_num
  · have p : 0 < 100 - s := by linarith
    rw [show (512 : ℝ) = 8 ^ 3 by norm_num, pow_left_inj₀ (div_nonneg (by linarith) p.le) (by norm_num) (by norm_num), div_eq_iff p.ne']
    constructor <;> intro h <;> linarith

/-! ## Cases with numbers: the conditions can be met -/

/-- `excess` for the rate `2 σ^10` and the power 3: the slope is 7. -/
theorem Example.excess_applied : HasDerivAt (fun x => log ((fun σ : ℝ => 2 * σ ^ (10 : ℝ)) (exp x) / exp x ^ (3 : ℝ))) (10 - 3) 5 :=
  excess (R := fun σ : ℝ => 2 * σ ^ (10 : ℝ)) (fun x => by positivity) (powerSlope two_pos 5)

/-- `screwScaled` for two dislocations of opposite sign in one cell, at 1.5 times the stress. -/
theorem Example.screwScaled_applied : screwForce 1 1 (1, 0) (fun i => (-1) ^ i) {0, 1} {(0, 0)} (1.5 * 2) (10 / 1.5) (fun i => (1.5 : ℝ)⁻¹ • ((i : ℝ), (i : ℝ))) 0
    = (1.5 : ℝ) • screwForce 1 1 (1, 0) (fun i => (-1) ^ i) {0, 1} {(0, 0)} 2 10 (fun i => ((i : ℝ), (i : ℝ))) 0 :=
  screwScaled (by norm_num) 0

/-- `spacingTheta` for a modulus with `θ = 6` kJ/mol, whose logarithm is `11 + 6/(Rg T)`, at 900 K. -/
theorem Example.arrhenius_applied : HasDerivAt (fun T => log (exp (11 + 6 / (0.008314 * T)) * 0.25 / 100)) (-6 / (0.008314 * 900 ^ 2)) 900 := by
  refine spacingTheta (G := fun T => exp (11 + 6 / (0.008314 * T))) (fun T => exp_pos _) (by norm_num) (by norm_num) ?_
  have h := (arrhenius (-6) (Rg := 0.008314) (T := 900) (by norm_num) (by norm_num)).const_add 11
  simp only [log_exp] at h ⊢
  simpa [neg_div] using h

/-- `formConstant` for the rate `7 σ^3/G^2`. -/
theorem Example.formConstant_applied : ∃ A, ∀ σ > 0, ∀ G > 0, (fun σ G : ℝ => 7 * σ ^ (1 + 2 : ℝ) / G ^ 2) σ G = A * σ ^ (1 + 2 : ℝ) / G ^ 2 :=
  formConstant (R := fun σ G : ℝ => 7 * σ ^ (1 + 2 : ℝ) / G ^ 2) (m := 1)
    (fun c hc σ hσ G hG => by rw [mul_rpow hc.le hσ.le]; ring)
    (fun c hc σ hσ G hG => by
      rw [mul_rpow hc.le hσ.le, rpow_add hc, rpow_one, rpow_two]; field_simp)

/-- `frequency` for the rate `σ ω`, `m = 1`, without lengths and strengths: the remaining exponent is 1. -/
theorem Example.frequency_applied : ∃ D : ℝ × (Empty → ℝ) × (Empty → ℝ) × ℝ →L[ℝ] ℝ,
    HasFDerivAt (fun q : ℝ × (Empty → ℝ) × (Empty → ℝ) × ℝ => q.1 + q.2.2.2) D (5, Empty.elim, Empty.elim, 2) ∧
      D (1, 0, 0, 0) = 1 := by
  let D := ContinuousLinearMap.fst ℝ ℝ ((Empty → ℝ) × (Empty → ℝ) × ℝ) + (ContinuousLinearMap.snd ℝ (Empty → ℝ) ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Empty → ℝ) ((Empty → ℝ) × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ ((Empty → ℝ) × (Empty → ℝ) × ℝ)))
  have hD : HasFDerivAt (fun q : ℝ × (Empty → ℝ) × (Empty → ℝ) × ℝ => q.1 + q.2.2.2) D (5, Empty.elim, Empty.elim, 2) :=
    D.hasFDerivAt
  have h := (frequency (m := 1) (Eventually.of_forall fun u => by simp only; ring) hD).2 ⟨fun p => p.1, fun x l s w => rfl⟩
  exact ⟨D, hD, by simpa using h.2⟩

/-- `ratio` for the rate `(σ/s₀)^5 (σ/s₁)^2`, at the second strength. -/
theorem Example.ratio_applied : HasDerivAt (fun z => (fun y : Fin 2 → ℝ => 5 * y 0 + 2 * y 1) (fun i => 3 - Function.update ![1, 2] 1 z i)) (-2)
    ((![1, 2] : Fin 2 → ℝ) 1) := by
  refine ratio (Φ := fun y : Fin 2 → ℝ => 5 * y 0 + 2 * y 1) 1 ?_
  simpa using ((hasDerivAt_id' (3 - 2 : ℝ)).const_mul 2).const_add (5 * (3 - 1))

/-- `meanExponent` for the exponent `3 + x` between 0 and 2: the mean is 4. -/
theorem Example.meanExponent_applied : (∫ x in (0 : ℝ)..2, (3 + x)) / (2 - 0) = 4 := by
  rw [meanExponent (f := fun x => 3 * x + x ^ 2 / 2) (by norm_num) (fun x _ => ?_) (by fun_prop)]
  · norm_num
  · exact (((hasDerivAt_id' x).const_mul 3).fun_add ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by norm_num)

/-- `notIntegrable` for a constant rate function and `β = 7`. -/
theorem Example.notIntegrable_applied : ¬IntegrableOn (fun y : ℝ => y ^ ((7 : ℝ) - 1) * (fun _ => 1e-2) y) (Ioi 0) :=
  notIntegrable (φ := fun _ => 1e-2) (y₀ := 1) (by norm_num) (by norm_num) fun _ _ => rfl

/-- `variancePositive` for the exponents 3 and 13 with the shares 1/2. -/
theorem Example.variancePositive_applied : 0 < ∑ i : Fin 2, (fun _ => (1 / 2 : ℝ)) i * ((![3, 13] : Fin 2 → ℝ) i - 8) ^ 2 :=
  variancePositive (w := fun _ => 1 / 2) 8 (fun _ => by norm_num) (i := 0) (j := 1) (by norm_num)

/-- `linearBypass` for constant `d` and a strength with `θ = 0`. -/
theorem Example.linearBypass_applied : HasDerivAt (fun x => (fun _ => 0) 900 + 3 * x - 155 * ((fun _ : ℝ => (850 : ℝ)) 900 - exp x) / 850 / (0.008314 * 900))
    (3 + 155 * exp 5 / (850 * (0.008314 * 900))) 5 :=
  (linearBypass (d := fun _ => 0) (S := fun _ => 850) (QD := 0) (θ := 0) (by norm_num) (by norm_num)
    (by simpa using hasDerivAt_const _ _) (by simpa using hasDerivAt_const _ _)).1

/-- `strengthForm` for the law `σ² sinh(σ/s)` of thermally activated glide with `m = 0`, at 140 and 20 MPa. -/
theorem Example.strengthForm_applied : (fun (σ : ℝ) (s : Unit → ℝ) => σ ^ (2 : ℝ) * sinh (σ / s ())) 140 (fun _ => 20)
    = 140 ^ (0 + 2 : ℝ) * (fun (σ : ℝ) (s : Unit → ℝ) => σ ^ (2 : ℝ) * sinh (σ / s ())) 1 (fun _ => 20 / 140) :=
  strengthForm (R := fun (σ : ℝ) (s : Unit → ℝ) => σ ^ (2 : ℝ) * sinh (σ / s ())) (m := 0) (σ := 140) (s := fun _ => 20)
    (fun c hc σ hσ s _ => by
      simp only [mul_div_mul_left _ _ hc.ne', mul_rpow hc.le hσ.le, zero_add, mul_assoc]) (by norm_num) fun _ => by norm_num

/-- Particles at the distance 200 nm with `G b = 20,000` MPa nm have the strength 100 MPa. At the stress 140 MPa the creep
rate is the fourth power of the 40 MPa above it. Its sensitivity to the strength is -10 and that to the distance is 10. -/
theorem Example.sameObstacle_applied :
    HasDerivAt (fun y => 4 * log (140 - exp (log (20000 / exp y)))) 10 (log 200) := by
  have s : exp (log (20000 / exp (log 200))) = 100 := by
    rw [exp_log (by norm_num : (0 : ℝ) < 200), exp_log (by norm_num)]; norm_num
  have h : HasDerivAt (fun z => 4 * log (140 - exp z)) (-10) (log (20000 / exp (log 200))) := by
    refine ((((hasDerivAt_exp _).const_sub 140).log (by rw [s]; norm_num)).const_mul 4).congr_deriv ?_
    rw [s]; norm_num
  exact (sameObstacle (f := fun z => 4 * log (140 - exp z)) (by norm_num) h).congr_deriv (by norm_num)

end StressExponentNotes
