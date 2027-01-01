module

public import StressExponent.ActivationEnergy
public import OpenNotes.Cavities
public import OpenNotes.CrackTip
public import OpenNotes.Exponent
public import OpenNotes.Microstructure
public import OpenNotes.VaryingLoad

/-!
# Cases with numbers

The conditions of the theorems can be met together, and the numbers of the text and of the
exercises.
-/

open Set Real Filter
open scoped Topology

@[expose] public noncomputable section

namespace OpenNotes

/-! ## Rupture by cavities -/

/-- `constantShape` applied to a cavity with `k₂ = 5`, `k₃ = 1`, the length 2 and the volume 8 at
the age 8. -/
theorem Example.constantShape_applied :
    (5 : ℝ) * 2 ^ 2 = 5 * (1 / 1) ^ (2 / 3 : ℝ) * 8 ^ (2 / 3 : ℝ) :=
  constantShape one_pos zero_le_one (by norm_num) (by norm_num) (by norm_num)

/-- `growthEnergy` applied to numbers in kJ/mol: `Qt = 305`, `Q₁ = 408` and `p = 1` give the growth
energy 202. -/
theorem Example.growthEnergy_applied : (202 : ℝ) = 305 - (408 - 305) / 1 :=
  growthEnergy one_pos (by norm_num)

/-- `cavityEnergy` applied to numbers: `Q₁ = 2`, `Q₂ = 4` and `p = 1` give the activation energy
3. -/
theorem Example.cavityEnergy_applied :
    HasDerivAt (fun T => log (1 / exp (3 / T))) ((2 + 1 * 4) / (1 + 1) / (1 * 5 ^ 2)) 5 :=
  cavityEnergy (D₁ := fun T => exp (-2 / T)) (D₂ := fun T => exp (-4 / T)) (a := 1 / 2)
    one_pos one_pos zero_le_one (fun _ => exp_pos _) (fun _ => exp_pos _) (fun _ => exp_pos _)
    (fun T => by
      have h : exp (-2 / T) * exp (-4 / T) * exp (3 / T) ^ 2 = 1 := by
        rw [← exp_natCast_mul, ← exp_add, ← exp_add, exp_eq_one_iff]; push_cast; ring
      norm_num [h])
    (by simpa using StressExponent.inverse 2 (c := 1) (T := 5) one_ne_zero (by norm_num))
    (by simpa using StressExponent.inverse 4 (c := 1) (T := 5) one_ne_zero (by norm_num))

/-! ## Exponent at constant microstructure -/

/-- **Error of the exponent.** An error of 0.8 in the exponent changes the calculated rate after a
reduction of the stress by 20 % by a factor between 1.19 and 1.20. -/
theorem exponentError : 1.19 < ((0.8 : ℝ) ^ (0.8 : ℝ))⁻¹ ∧ ((0.8 : ℝ) ^ (0.8 : ℝ))⁻¹ < 1.2 := by
  have p : 0 < ((0.8 : ℝ) ^ (0.8 : ℝ))⁻¹ := by positivity
  have h : (((0.8 : ℝ) ^ (0.8 : ℝ))⁻¹) ^ 5 = (5 / 4) ^ 4 := by
    rw [inv_pow, ← rpow_mul_natCast (by norm_num),
      show (0.8 : ℝ) * (5 : ℕ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
    norm_num
  constructor
  · by_contra! g
    have := pow_le_pow_left₀ p.le g 5
    rw [h] at this; norm_num at this
  · by_contra! g
    have := pow_le_pow_left₀ (by norm_num) g 5
    rw [h] at this; norm_num at this

/-- With `k = 3` and the rate `0.8^11` after the reduction by 20 %, the rate after the reduction by
30 % is between 0.21 and 0.22 times that of a constant exponent. -/
theorem thresholdNumber {u : ℝ} (h : u ^ 3 = 0.8 ^ 11) :
    0.21 * 0.7 ^ 11 < (3 / 2 * u - 1 / 2) ^ 3 ∧ (3 / 2 * u - 1 / 2) ^ 3 < 0.22 * 0.7 ^ 11 := by
  have pos : 0 ≤ u := (Odd.pow_nonneg_iff (by decide : Odd 3)).1 (by rw [h]; norm_num)
  have lo : 0.44122 < u := lt_of_pow_lt_pow_left₀ 3 pos (by rw [h]; norm_num)
  have up : u < 0.44133 := lt_of_pow_lt_pow_left₀ 3 (by norm_num) (by rw [h]; norm_num)
  constructor
  · calc (0.21 * 0.7 ^ 11 : ℝ) < (3 / 2 * 0.44122 - 1 / 2) ^ 3 := by norm_num
      _ < _ := by gcongr
  · calc _ < (3 / 2 * 0.44133 - 1 / 2 : ℝ) ^ 3 := by gcongr; linarith
      _ < _ := by norm_num

/-- The same for `k = 4`: between 0.47 and 0.49 times the rate of a constant exponent. -/
theorem thresholdFour {u : ℝ} (pos : 0 ≤ u) (h : u ^ 4 = 0.8 ^ 11) :
    0.47 * 0.7 ^ 11 < (3 / 2 * u - 1 / 2) ^ 4 ∧ (3 / 2 * u - 1 / 2) ^ 4 < 0.49 * 0.7 ^ 11 := by
  have lo : 0.541 < u := lt_of_pow_lt_pow_left₀ 4 pos (by rw [h]; norm_num)
  have up : u < 0.542 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [h]; norm_num)
  constructor
  · calc (0.47 * 0.7 ^ 11 : ℝ) < (3 / 2 * 0.541 - 1 / 2) ^ 4 := by norm_num
      _ < _ := by gcongr
  · calc _ < (3 / 2 * 0.542 - 1 / 2 : ℝ) ^ 4 := by gcongr; linarith
      _ < _ := by norm_num

/-- **Bypass of one strength, two reductions.** The creep rate after a change of the stress to `x`
is `x^3 exp(c (x - 1))`. If it is `0.8^11` for `x = 0.8`, it is between 1.19 and 1.20 times `0.7^11`
for `x = 0.7`. -/
theorem bypassPair {c : ℝ} (h : 0.8 ^ 3 * exp (c * (0.8 - 1)) = 0.8 ^ 11) :
    1.19 * 0.7 ^ 11 < 0.7 ^ 3 * exp (c * (0.7 - 1)) ∧
      0.7 ^ 3 * exp (c * (0.7 - 1)) < 1.2 * 0.7 ^ 11 := by
  have e : exp (c * (0.8 - 1)) = 0.8 ^ 8 := by linear_combination h / 0.8 ^ 3
  have e' : exp (c * (0.7 - 1)) = 0.8 ^ 12 := by
    have : exp (c * (0.7 - 1)) ^ 2 = (0.8 ^ 12) ^ 2 := by
      have s : ((2 : ℕ) : ℝ) * (c * (0.7 - 1)) = (3 : ℕ) * (c * (0.8 - 1)) := by push_cast; ring
      rw [← exp_natCast_mul, s, exp_natCast_mul, e]
      norm_num
    exact (pow_left_inj₀ (exp_pos _).le (by norm_num) two_ne_zero).1 this
  rw [e']; constructor <;> norm_num

/-- `equalRate` applied to `F y = y`, the exponent 10 and strengths with `θ` of 45 and 30. -/
theorem Example.equalRate_applied : (10 : ℝ) = 10 ∧ (730 : ℝ) - 580 = (45 - 30) * 10 :=
  equalRate (F := id) (N := fun _ => 10) (D := 1) (y₁ := 2) (y₂ := 2) (QD := 280)
    one_ne_zero Function.injective_id rfl rfl rfl (by norm_num) (by norm_num)

/-- At `σ = G/1000` the exponent of `lineEnergy` is lower by 0.14 to 0.15 for `j = 1`. -/
theorem lineEnergyNumber : 0.14 < 1 / log 1000 ∧ 1 / log 1000 < 0.15 := by
  have e : log 1000 = 3 * (log 2 + log 5) := by
    rw [show (1000 : ℝ) = (2 * 5) ^ 3 by norm_num, log_pow, log_mul (by norm_num) (by norm_num)]
    norm_num
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  have c : 1.6 < log 5 := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have h : exp (1.6 : ℝ) ^ 5 = exp 1 ^ 8 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
    by_contra! f
    have p := pow_le_pow_left₀ (by norm_num) f 5
    rw [h] at p
    have q := pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (n := 8) (by norm_num)
    norm_num at p q
    linarith
  have d : log 5 < 1.65 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have h : exp (1.65 : ℝ) ^ 20 = exp 1 ^ 33 := by
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      norm_num
    by_contra! f
    have p := pow_le_pow_left₀ (exp_pos _).le f 20
    rw [h] at p
    have q := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (n := 33) (by norm_num)
    norm_num at p q
    linarith
  have l : 0 < log 1000 := by rw [e]; linarith
  constructor
  · rw [lt_div_iff₀ l, e]; linarith
  · rw [div_lt_iff₀ l, e]; linarith

/-! ## Change of the microstructure -/

/-- `oneVariable` applied to `f y = -y` and the creep rate `2 y`. Before the time 0 the state of one
specimen decreases as `exp (-u)`, and that of the other increases as `exp u`. -/
theorem Example.oneVariable_applied : ∀ u ∈ Icc (0 : ℝ) 1, 2 * exp (-u) = 2 * exp (-|u|) :=
  have d : ∀ u : ℝ, HasDerivAt (fun u => exp (-u)) (-exp (-u)) u := fun u => by
    simpa using (hasDerivAt_neg' u).exp
  oneVariable (f := fun y => -y) (g := fun y => 2 * y) (y₁ := fun u => exp (-u))
    (y₂ := fun u => exp (-|u|)) (K := 1) (LipschitzWith.id.neg) (fun _ _ h => by simpa using h)
    (fun u _ => (d u).hasDerivWithinAt) (by fun_prop)
    (fun u hu => by
      rw [abs_of_nonneg hu.1]
      refine (d u).hasDerivWithinAt.congr (fun v hv => ?_) ?_
      · rw [abs_of_nonneg (hu.1.trans hv)]
      · rw [abs_of_nonneg hu.1])
    (by fun_prop) (by simp)

/-- With the exponent 11 at constant microstructure, `k = 3` and `θ = 6`, the ratio 47 kJ/mol needs
a softening whose activation energy is 469 kJ/mol below that of the rate-controlling process. -/
theorem softeningNumber {QD Qc : ℝ} : (QD + 8 * 6 - Qc) / (3 + 8) = 47 ↔ QD - Qc = 469 := by
  rw [div_eq_iff (by norm_num)]
  constructor <;> intro h <;> linarith

/-- `dissolution` applied to a constant modulus, `w = exp (-3/T)` and `f₀ = 1`. -/
theorem Example.dissolution_applied :
    HasDerivAt (fun T => log (1 * 1 * (1 - exp (-3 / T)) ^ (1 / 2 : ℝ)))
      (-(0 + 3 / 2 * (exp (-3 / 5) / (1 - exp (-3 / 5)))) / (1 * 5 ^ 2)) 5 :=
  dissolution (G := fun _ => 1) (w := fun T => exp (-3 / T)) one_pos
    (by rw [exp_lt_one_iff]; norm_num) one_pos continuousAt_const
    ((hasDerivAt_const (5 : ℝ) (log 1)).congr_deriv (by norm_num))
    (by simpa using (StressExponent.inverse 3 (c := 1) (T := 5) one_ne_zero (by norm_num)).exp)

/-- With `θG = 6` and half of the particles dissolved, `θ = 45` needs a heat of solution of
78 kJ/mol. -/
theorem dissolutionNumber {H : ℝ} : 6 + H / 2 * (0.5 / (1 - 0.5)) = 45 ↔ H = 78 := by
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-! ## Tip of a growing crack -/

/-- `smallestZone` applied to `n = 5`: the flux 4 at the radius 1 supplies the energy 2 at the
radius 1/4. -/
theorem Example.smallestZone_applied : (4 : ℝ) * (1 / 4 / 1) ^ ((5 - 3) / (5 - 1) : ℝ) = 2 :=
  (smallestZone (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)).2 (by norm_num)

/-- `growingRate` applied to `n = 3` and constants equal to 1, at the distance 1. -/
theorem Example.growingRate_applied :
    (1 : ℝ) * ((1 / (1 * 1 * 1)) ^ (1 / (3 - 1) : ℝ)) ^ (3 : ℝ)
      = 1 * (1 / (1 * 1)) ^ (3 / (3 - 1) : ℝ) * 1 ^ (-(3 / (3 - 1) : ℝ)) :=
  growingRate one_pos one_pos one_pos one_pos

/-- `stationaryStrain` applied to `n = 3` and constants equal to 1: between the distances 1 and 0
the creep strain grows by 4. -/
theorem Example.stationaryStrain_applied :
    ∫ s in (0 : ℝ)..1, 1 * s ^ (-(3 / (3 + 1) : ℝ)) / 1 = 4 := by
  rw [stationaryStrain (by norm_num), zero_rpow (by norm_num), one_rpow]; norm_num

/-- With `E = 150,000` MPa, `σ = 150` MPa, `ω = 1` and `d = 5` the limit of `h` in `adaptedZone` is
50,000. -/
theorem adaptedZoneNumber : 10 * 5 * 150000 / (1 * 150) = (50000 : ℝ) := by norm_num

/-- `fluxLimit` applied to `Φ = 1 + r^2`, whose limit is not zero. -/
theorem Example.fluxLimit_applied : ∃ L, Tendsto (fun r : ℝ => 1 + r ^ 2) (𝓝[>] 0) (𝓝 L) := by
  refine fluxLimit one_pos (M := 1) (fun a ha b _ hab => ?_) fun a ha b hb => ?_
  · have := ha.1.le; change 1 + a ^ 2 ≤ 1 + b ^ 2; gcongr
  · have := hb.1; have := hb.2; nlinarith [sq_nonneg a]

/-! ## Varying load -/

/-- `powerOfLoad` applied to `W σ = |σ|^4`, the load factor 2 and the fields not below 1. -/
theorem Example.powerOfLoad_applied :
    sInf ((fun σ : ℝ => |σ| ^ (3 + 1 : ℝ)) '' ((fun σ => (2 : ℝ) • σ) '' Ici 1))
      = 2 ^ (3 + 1 : ℝ) * sInf ((fun σ : ℝ => |σ| ^ (3 + 1 : ℝ)) '' Ici 1) :=
  powerOfLoad two_pos
    (fun σ => by rw [smul_eq_mul, abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _), abs_two]) _

/-- `loadBlocks` applied to two blocks of the length 1 with the load factor 1, without
redistribution, and the least time 2. -/
theorem Example.loadBlocks_applied :
    (1 : ℝ) ≤ ∑ i ∈ Finset.range 2, (((i + 1 : ℕ) : ℝ) - (i : ℝ) + 0) / (2 / 1 ^ (1 : ℝ)) :=
  loadBlocks (a := fun i => (i : ℝ)) (l := fun _ => 1) (τ := fun _ => 0) (g := fun _ => 1)
    (μ := 2) two_pos two_pos (fun _ => one_pos) (fun _ => le_rfl) (by simp)
    (fun i _ => by push_cast; linarith) (fun _ _ => intervalIntegrable_const)
    (fun i _ => by norm_num) (by norm_num)

/-- `lifeFractions` with numbers. The least time is 1000 h at the reference load. The body is 600 h
at this load and 280 h at a load that is 10 % higher, with `j = 4`. The life fractions 0.60 and 0.41
have the sum 1.01. -/
theorem Example.lifeFractions_applied :
    (1 : ℝ) ≤ 600 / (1000 / 1 ^ (4 : ℝ)) + 280 / (1000 / 1.1 ^ (4 : ℝ)) := by
  have h := lifeFractions (k := 2) (l := ![1, 1.1] ∘ Fin.ofNat 2) (t := ![600, 280] ∘ Fin.ofNat 2)
    (s := 1000) (j := 4) (by norm_num)
    (fun i => by rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [Fin.ofNat, h]; norm_num)
    (by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num]
      simp only [rpow_natCast]
      norm_num [Finset.sum_range_succ])
  simpa [Finset.sum_range_succ] using h

end OpenNotes
