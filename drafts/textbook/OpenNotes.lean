module

public import Mathlib

/-!
# Open questions of the textbook: relations behind them

Each theorem says what a proposed mechanism or a proposed test would mean. None of them says that a steel has the mechanism.
`x` is the logarithm of the stress, `Rg` the gas constant and `T` the absolute temperature.
-/

open Set Real Filter
open scoped Topology

@[expose] public noncomputable section

namespace OpenNotes

/-! ## Rupture by cavities -/

/-- Cavities form at the constant rate `N` and each has the area `(B w)^p` at the age `w`. The area of all cavities at the time
`t` is `N B^p t^(1+p)/(1+p)`. -/
theorem cavityArea {N B p t : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ p) (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t, N * (B * (t - u)) ^ p = N * B ^ p * t ^ (1 + p) / (1 + p) := by
  have p1 : p + 1 ≠ 0 := by positivity
  calc ∫ u in (0 : ℝ)..t, N * (B * (t - u)) ^ p = ∫ u in (0 : ℝ)..t, N * B ^ p * (t - u) ^ p := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le ht] at hu
        show N * (B * (t - u)) ^ p = N * B ^ p * (t - u) ^ p
        rw [mul_rpow hB (by linarith [hu.2]), mul_assoc]
    _ = N * B ^ p * ∫ w in (0 : ℝ)..t, w ^ p := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun w => w ^ p) t]
        simp
    _ = _ := by
        rw [integral_rpow (Or.inl (by linarith)), zero_rpow p1, add_comm p 1]
        ring

/-- **Constant shape.** A cavity of the constant shape `k₂ L²` (area) and `k₃ L³` (volume) with the length `L`, whose volume is
`c w` at the age `w`, has an area that is proportional to `w^(2/3)`. -/
theorem constantShape {k₂ k₃ c L w : ℝ} (h₃ : 0 < k₃) (hc : 0 ≤ c) (hL : 0 ≤ L) (hw : 0 ≤ w) (volume : k₃ * L ^ 3 = c * w) :
    k₂ * L ^ 2 = k₂ * (c / k₃) ^ (2 / 3 : ℝ) * w ^ (2 / 3 : ℝ) := by
  have h : c / k₃ * w = L ^ 3 := by rw [div_mul_eq_mul_div, ← volume]; field_simp
  rw [mul_assoc, ← mul_rpow (by positivity) hw, h, ← rpow_natCast L 3, ← rpow_mul hL, ← rpow_natCast L 2]
  norm_num

theorem Example.constantShape_applied : (5 : ℝ) * 2 ^ 2 = 5 * (1 / 1) ^ (2 / 3 : ℝ) * 8 ^ (2 / 3 : ℝ) :=
  constantShape one_pos zero_le_one (by norm_num) (by norm_num) (by norm_num)

/-- **Activation energy of rupture by cavities.** At one ratio of stress to strength, cavities form at the rate `c₁ D₁(T)` and
grow with the factor `c₂ D₂(T)`. Rupture at a given area `a` means that `c₁ D₁ (c₂ D₂)^p tr^(1+p)/(1+p) = a`. The activation energy
of the reciprocal life is then the mean of `Q₁` and `Q₂` with the weights `1` and `p`. -/
theorem cavityEnergy {D₁ D₂ tr : ℝ → ℝ} {c₁ c₂ a p Rg T Q₁ Q₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 ≤ p)
    (pos₁ : ∀ T, 0 < D₁ T) (pos₂ : ∀ T, 0 < D₂ T) (pos : ∀ T, 0 < tr T)
    (rupture : ∀ T, c₁ * D₁ T * (c₂ * D₂ T) ^ p * tr T ^ (1 + p) / (1 + p) = a)
    (h₁ : HasDerivAt (fun T => log (D₁ T)) (Q₁ / (Rg * T ^ 2)) T)
    (h₂ : HasDerivAt (fun T => log (D₂ T)) (Q₂ / (Rg * T ^ 2)) T) :
    HasDerivAt (fun T => log (1 / tr T)) ((Q₁ + p * Q₂) / (1 + p) / (Rg * T ^ 2)) T := by
  have p1 : 0 < 1 + p := by positivity
  have e : ∀ T, log (1 / tr T) = (log c₁ + log (D₁ T) + p * (log c₂ + log (D₂ T)) - log (a * (1 + p))) / (1 + p) := by
    intro T
    have h : a * (1 + p) = c₁ * D₁ T * (c₂ * D₂ T) ^ p * tr T ^ (1 + p) := by rw [← rupture T]; field_simp
    have q₁ := pos₁ T
    have q₂ := pos₂ T
    have q := pos T
    rw [h, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_rpow q,
      log_rpow (by positivity), log_mul hc₁.ne' q₁.ne', log_mul hc₂.ne' q₂.ne', one_div, log_inv]
    field_simp
    ring
  rw [show (fun T => log (1 / tr T)) = _ from funext e]
  refine (((h₁.const_add _).add ((h₂.const_add _).const_mul p)).sub_const _).div_const (1 + p) |>.congr_deriv ?_
  ring

/-- The growth energy that belongs to measured `Q₁` and `Qt`. -/
theorem growthEnergy {Q₁ Q₂ Qt p : ℝ} (hp : 0 < p) (h : Qt = (Q₁ + p * Q₂) / (1 + p)) : Q₂ = Qt - (Q₁ - Qt) / p := by
  rw [h]; field_simp; ring

theorem Example.growthEnergy_applied : (202 : ℝ) = 305 - (408 - 305) / 1 := growthEnergy one_pos (by norm_num)

private theorem inverse (Q : ℝ) {T : ℝ} (hT : T ≠ 0) : HasDerivAt (fun T => log (exp (-Q / T))) (Q / (1 * T ^ 2)) T := by
  simp only [log_exp]
  refine ((hasDerivAt_inv hT).const_mul (-Q)).congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun T => ?_)
  · field_simp
  · simp [div_eq_mul_inv]

/-- `cavityEnergy` applied to numbers: `Q₁ = 2`, `Q₂ = 4` and `p = 1` give the activation energy 3. -/
theorem Example.cavityEnergy_applied : HasDerivAt (fun T => log (1 / exp (3 / T))) ((2 + 1 * 4) / (1 + 1) / (1 * 5 ^ 2)) 5 :=
  cavityEnergy (D₁ := fun T => exp (-2 / T)) (D₂ := fun T => exp (-4 / T)) (a := 1 / 2) one_pos one_pos zero_le_one
    (fun _ => exp_pos _) (fun _ => exp_pos _) (fun _ => exp_pos _)
    (fun T => by
      have h : exp (-2 / T) * exp (-4 / T) * exp (3 / T) ^ 2 = 1 := by
        rw [← exp_natCast_mul, ← exp_add, ← exp_add, exp_eq_one_iff]; push_cast; ring
      norm_num [h])
    (inverse 2 (by norm_num)) (inverse 4 (by norm_num))

/-! ## Exponent at constant microstructure -/

/-- **Bypass of obstacles of one strength.** The rate `σ^k exp(c σ)` has the exponent `n = k + c σ`, which increases with stress:
`dn/d ln σ = n - k`. -/
theorem bypass (k c x : ℝ) : HasDerivAt (fun x => k * x + c * exp x) (k + c * exp x) x ∧
    HasDerivAt (fun x => k + c * exp x) ((k + c * exp x) - k) x := by
  constructor
  · exact (((hasDerivAt_id' x).const_mul k).add ((hasDerivAt_exp x).const_mul c)).congr_deriv (by ring)
  · exact (((hasDerivAt_exp x).const_mul c).const_add k).congr_deriv (by ring)

/-- **Error of the exponent.** An error of 0.8 in the exponent changes the calculated rate after a reduction of the stress by 20 % by
a factor between 1.19 and 1.20. -/
theorem exponentError : 1.19 < ((0.8 : ℝ) ^ (0.8 : ℝ))⁻¹ ∧ ((0.8 : ℝ) ^ (0.8 : ℝ))⁻¹ < 1.2 := by
  have p : 0 < ((0.8 : ℝ) ^ (0.8 : ℝ))⁻¹ := by positivity
  have h : (((0.8 : ℝ) ^ (0.8 : ℝ))⁻¹) ^ 5 = (5 / 4) ^ 4 := by
    rw [inv_pow, ← rpow_mul_natCast (by norm_num), show (0.8 : ℝ) * (5 : ℕ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
  constructor
  · by_contra! g
    have := pow_le_pow_left₀ p.le g 5
    rw [h] at this; norm_num at this
  · by_contra! g
    have := pow_le_pow_left₀ (by norm_num) g 5
    rw [h] at this; norm_num at this

/-- **Threshold stress, two reductions.** Before the change the stress is 1 and the threshold stress `t`. The creep rate after a
reduction by 20 %, relative to that before, is `u^k`, and after a reduction by 30 % it is `(3u/2 - 1/2)^k`, where
`u = (0.8 - t)/(1 - t)`. -/
theorem thresholdPair {t : ℝ} (ht : t ≠ 1) : (0.7 - t) / (1 - t) = 3 / 2 * ((0.8 - t) / (1 - t)) - 1 / 2 := by
  have : 1 - t ≠ 0 := sub_ne_zero.2 ht.symm
  field_simp; ring

/-- With `k = 3` and the rate `0.8^11` after the reduction by 20 %, the rate after the reduction by 30 % is between 0.21 and 0.22 times
that of a constant exponent. -/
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

/-- **Bypass of one strength, two reductions.** The creep rate after a change of the stress to `x` is `x^3 exp(c (x - 1))`. If it is
`0.8^11` for `x = 0.8`, it is between 1.19 and 1.20 times `0.7^11` for `x = 0.7`. -/
theorem bypassPair {c : ℝ} (h : 0.8 ^ 3 * exp (c * (0.8 - 1)) = 0.8 ^ 11) :
    1.19 * 0.7 ^ 11 < 0.7 ^ 3 * exp (c * (0.7 - 1)) ∧ 0.7 ^ 3 * exp (c * (0.7 - 1)) < 1.2 * 0.7 ^ 11 := by
  have e : exp (c * (0.8 - 1)) = 0.8 ^ 8 := by linear_combination h / 0.8 ^ 3
  have e' : exp (c * (0.7 - 1)) = 0.8 ^ 12 := by
    have : exp (c * (0.7 - 1)) ^ 2 = (0.8 ^ 12) ^ 2 := by
      rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (c * (0.7 - 1)) = (3 : ℕ) * (c * (0.8 - 1)) by push_cast; ring, exp_natCast_mul, e]; norm_num
    exact (pow_left_inj₀ (exp_pos _).le (by norm_num) two_ne_zero).1 this
  rw [e']; constructor <;> norm_num

/-! ## Fracture zone in the field of a growing crack -/

/-- **Flux by scaling.** In the field of a growing crack the stress at the distance `r` is `(v/(A E r))^(1/(n-1))` times a number,
and the energy flux through the circle is a number `β` times `σ² r/E`. The flux is then proportional to `r^((n-3)/(n-1))`. -/
theorem fluxScaling {β v A E r n : ℝ} (hA : 0 < A) (hE : 0 < E) (hv : 0 < v) (hr : 0 < r) (hn : 1 < n) :
    β * ((v / (A * E * r)) ^ (1 / (n - 1))) ^ 2 * r / E
      = β / E * (v / (A * E)) ^ (2 / (n - 1)) * r ^ ((n - 3) / (n - 1)) := by
  have n1 : n - 1 ≠ 0 := by linarith
  have h : ((v / (A * E * r)) ^ (1 / (n - 1))) ^ 2 = (v / (A * E)) ^ (2 / (n - 1)) * r ^ (-(2 / (n - 1))) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity), show v / (A * E * r) = v / (A * E) * r⁻¹ by field_simp,
      mul_rpow (by positivity) (by positivity), inv_rpow hr.le, ← rpow_neg hr.le]
    norm_num
    congr 2 <;> ring
  have h' : r ^ (-(2 / (n - 1))) * r = r ^ ((n - 3) / (n - 1)) := by
    rw [← rpow_add_one hr.ne']; congr 1; field_simp; ring
  rw [h, ← h']; ring

/-- **Smallest fracture zone.** A flux that follows `r^((n-3)/(n-1))` supplies the energy `Γ` at the radius `r₀` exactly if `r₀` is
`r₁ (Γ/Φ₁)^((n-1)/(n-3))`, where `Φ₁` is the flux at `r₁`. -/
theorem smallestZone {Φ₁ Γ r₀ r₁ n : ℝ} (hΦ : 0 < Φ₁) (hΓ : 0 < Γ) (h₀ : 0 < r₀) (h₁ : 0 < r₁) (hn : 3 < n) :
    Φ₁ * (r₀ / r₁) ^ ((n - 3) / (n - 1)) = Γ ↔ r₀ = r₁ * (Γ / Φ₁) ^ ((n - 1) / (n - 3)) := by
  have a : n - 1 ≠ 0 := by linarith
  have b : n - 3 ≠ 0 := by linarith
  have c : (n - 3) / (n - 1) * ((n - 1) / (n - 3)) = 1 := by field_simp
  have c' : (n - 1) / (n - 3) * ((n - 3) / (n - 1)) = 1 := by field_simp
  constructor
  · intro h
    have : Γ / Φ₁ = (r₀ / r₁) ^ ((n - 3) / (n - 1)) := by rw [← h]; field_simp
    rw [this, ← rpow_mul (by positivity), c, rpow_one]; field_simp
  · intro h
    have : r₀ / r₁ = (Γ / Φ₁) ^ ((n - 1) / (n - 3)) := by rw [h]; field_simp
    rw [this, ← rpow_mul (by positivity), c', rpow_one]; field_simp

/-- **One speed.** If a zone of fixed size `r₀` inside this field needs the fixed energy `Γ`, the speed is determined. The load does
not occur in the result. -/
theorem oneSpeed {β v A E r₀ n Γ : ℝ} (hβ : 0 < β) (hA : 0 < A) (hE : 0 < E) (hv : 0 < v) (hr : 0 < r₀) (hn : 1 < n)
    (hΓ : β / E * (v / (A * E)) ^ (2 / (n - 1)) * r₀ ^ ((n - 3) / (n - 1)) = Γ) :
    v = A * E * (Γ * E / β) ^ ((n - 1) / 2) * r₀ ^ (-((n - 3) / 2)) := by
  have n1 : n - 1 ≠ 0 := by linarith
  have e : Γ * E / β = (v / (A * E)) ^ (2 / (n - 1)) * r₀ ^ ((n - 3) / (n - 1)) := by rw [← hΓ]; field_simp
  rw [e, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity), ← rpow_mul hr.le,
    show 2 / (n - 1) * ((n - 1) / 2) = 1 by field_simp, show (n - 3) / (n - 1) * ((n - 1) / 2) = (n - 3) / 2 by field_simp,
    rpow_one, rpow_neg hr.le]
  have : r₀ ^ ((n - 3) / 2) ≠ 0 := by positivity
  field_simp

theorem Example.smallestZone_applied : (4 : ℝ) * (1 / 4 / 1) ^ ((5 - 3) / (5 - 1) : ℝ) = 2 :=
  (smallestZone (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)).2 (by norm_num)

/-- **Creep rate in the field of a growing crack.** For the stress `[v/(A E r)]^(1/(n-1))` the creep rate `A σ^n` varies as
`r^(-n/(n-1))`, with a factor that contains the speed and not the load. -/
theorem growingRate {v A E r n : ℝ} (hA : 0 < A) (hE : 0 < E) (hv : 0 < v) (hr : 0 < r) :
    A * ((v / (A * E * r)) ^ (1 / (n - 1))) ^ n = A * (v / (A * E)) ^ (n / (n - 1)) * r ^ (-(n / (n - 1))) := by
  rw [← rpow_mul (by positivity), show 1 / (n - 1) * n = n / (n - 1) by ring,
    show v / (A * E * r) = v / (A * E) / r by field_simp, div_rpow (by positivity) hr.le, rpow_neg hr.le]
  ring

/-- **Creep strain that the field of a stationary crack would leave at a growing tip.** A material point comes closer to the tip at
the speed `v`, and the creep rate at the distance `s` is `k s^(-n/(n+1))`. Between the distances `L` and `r` the creep strain grows by
`(n+1) k/v (L^(1/(n+1)) - r^(1/(n+1)))`, which stays finite for `r → 0`. -/
theorem stationaryStrain {k v n r L : ℝ} (hn : 0 < n) :
    ∫ s in r..L, k * s ^ (-(n / (n + 1))) / v = (n + 1) * k / v * (L ^ (1 / (n + 1)) - r ^ (1 / (n + 1))) := by
  have h : -(n / (n + 1)) + 1 = 1 / (n + 1) := by field_simp; ring
  have h0 : -1 < -(n / (n + 1)) := by
    have : 0 < 1 / (n + 1) := by positivity
    linarith
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_rpow (Or.inl h0), h]
  field_simp

/-- **Opening of a strip far ahead of the tip.** The stress falls as `x^(-1/(n+1))` and the strip opens at a rate proportional to the
power `N` of the stress. The opening collected from all distances beyond `X` is finite only for `N > n + 1`. -/
theorem stripOpening {n N X : ℝ} (hn : 0 < n) (hX : 0 < X) :
    MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(N / (n + 1)))) (Ioi X) ↔ n + 1 < N := by
  rw [integrableOn_Ioi_rpow_iff hX, neg_lt_neg_iff, one_lt_div (by positivity)]

/-- `growingRate` and `stationaryStrain` with `n = 3` and all constants equal to 1, at the distance 1. -/
theorem Example.growingRate_applied : (1 : ℝ) * ((1 / (1 * 1 * 1)) ^ (1 / (3 - 1) : ℝ)) ^ (3 : ℝ) = 1 * (1 / (1 * 1)) ^ (3 / (3 - 1) : ℝ) * 1 ^ (-(3 / (3 - 1) : ℝ)) :=
  growingRate one_pos one_pos one_pos one_pos

theorem Example.stationaryStrain_applied : ∫ s in (0 : ℝ)..1, 1 * s ^ (-(3 / (3 + 1) : ℝ)) / 1 = 4 := by
  rw [stationaryStrain (by norm_num), zero_rpow (by norm_num), one_rpow]; norm_num

/-! ## Adaptation in the zone at the tip -/

/-- **Adaptation that is needed.** In the zone where elastic and creep strain rates are of the same size the group is `ω h σ/E`
(`CrackTipExponentNotes.groupElastic`). It exceeds ten times the difference `d` of the exponents exactly if `h` exceeds
`10 d E/(ω σ)`. -/
theorem adaptedZone {ω h σ E d : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hE : 0 < E) :
    10 * d < ω * h * σ / E ↔ 10 * d * E / (ω * σ) < h := by
  rw [lt_div_iff₀ hE, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- With `E = 150,000` MPa, `σ = 150` MPa, `ω = 1` and `d = 5` the limit is 50,000. -/
theorem adaptedZoneNumber : 10 * 5 * 150000 / (1 * 150) = (50000 : ℝ) := by norm_num

/-! ## Heats at equal creep rate -/

/-- **Two heats with one law and two strengths.** The creep rate at constant microstructure is `D F(σ/s)` with an injective `F`. Two
heats with the same rate at one temperature have the same ratio `y = σ/s`. If their exponents are values `N y` of one function and
their activation energies are `QD + θ n`, the exponents are equal and the activation energies differ by `(θ₁ - θ₂) n`. -/
theorem equalRate {F N : ℝ → ℝ} {D y₁ y₂ QD θ₁ θ₂ n₁ n₂ Q₁ Q₂ : ℝ} (hD : D ≠ 0) (hF : Function.Injective F)
    (rates : D * F y₁ = D * F y₂) (h₁ : n₁ = N y₁) (h₂ : n₂ = N y₂) (e₁ : Q₁ = QD + θ₁ * n₁) (e₂ : Q₂ = QD + θ₂ * n₂) :
    n₁ = n₂ ∧ Q₁ - Q₂ = (θ₁ - θ₂) * n₁ := by
  have y : y₁ = y₂ := hF (mul_left_cancel₀ hD rates)
  have n : n₁ = n₂ := by rw [h₁, h₂, y]
  exact ⟨n, by rw [e₁, e₂, ← n]; ring⟩

/-- `equalRate` applied to `F y = y`, the exponent 10 and strengths with `θ` of 45 and 30. -/
theorem Example.equalRate_applied : (10 : ℝ) = 10 ∧ (730 : ℝ) - 580 = (45 - 30) * 10 :=
  equalRate (F := id) (N := fun _ => 10) (D := 1) (y₁ := 2) (y₂ := 2) (QD := 280) one_ne_zero Function.injective_id rfl rfl rfl
    (by norm_num) (by norm_num)

/-! ## One state variable -/

/-- **Test for one state variable.** At constant stress and temperature the state `y` changes at the rate `f y`, and the creep rate
`g y` is different for different states. Two specimens with any histories that have the same creep rate at the time `0` have the
same creep rate at all later times. -/
theorem oneVariable {f g y₁ y₂ : ℝ → ℝ} {K : NNReal} {t : ℝ} (hf : LipschitzWith K f) (hg : Function.Injective g)
    (h₁ : ∀ u ∈ Ico 0 t, HasDerivWithinAt y₁ (f (y₁ u)) (Ici u) u) (c₁ : ContinuousOn y₁ (Icc 0 t))
    (h₂ : ∀ u ∈ Ico 0 t, HasDerivWithinAt y₂ (f (y₂ u)) (Ici u) u) (c₂ : ContinuousOn y₂ (Icc 0 t))
    (same : g (y₁ 0) = g (y₂ 0)) : ∀ u ∈ Icc 0 t, g (y₁ u) = g (y₂ u) := by
  intro _ hu
  exact congrArg g (ODE_solution_unique (v := fun _ => f) (fun _ => hf) c₁ h₁ c₂ h₂ (hg same) hu)

/-- `oneVariable` applied to `f y = -y` and the creep rate `2 y`. Before the time 0 the state of one specimen decreases as `exp (-u)`,
and that of the other increases as `exp u`. -/
theorem Example.oneVariable_applied : ∀ u ∈ Icc (0 : ℝ) 1, 2 * exp (-u) = 2 * exp (-|u|) :=
  have d : ∀ u : ℝ, HasDerivAt (fun u => exp (-u)) (-exp (-u)) u := fun u => by simpa using (hasDerivAt_neg' u).exp
  oneVariable (f := fun y => -y) (g := fun y => 2 * y) (y₁ := fun u => exp (-u)) (y₂ := fun u => exp (-|u|)) (K := 1)
    (LipschitzWith.id.neg) (fun _ _ h => by simpa using h) (fun u _ => (d u).hasDerivWithinAt) (by fun_prop)
    (fun u hu => by
      rw [abs_of_nonneg hu.1]
      refine (d u).hasDerivWithinAt.congr (fun v hv => ?_) ?_
      · rw [abs_of_nonneg (hu.1.trans hv)]
      · rw [abs_of_nonneg hu.1])
    (by fun_prop) (by simp)

/-! ## Strength from particles -/

/-- **Coarsening during the test.** In the class of Theorem 7 (e) of `StressExponent.lean`, two stresses at one temperature give
`ΔQ/Δn = (QD + β θ - Qc)/(k + β)`. If the activation energy `Qc` of the softening is not below that of the rate-controlling
process, `QD`, this is not above the `θ` of the strength before softening. -/
theorem coarsening {k β θ QD Qc : ℝ} (hk : 0 ≤ k) (hβ : 0 < β) (hθ : 0 ≤ θ) (h : QD ≤ Qc) :
    (QD + β * θ - Qc) / (k + β) ≤ θ := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hk hθ]

/-- With the exponent 11 at constant microstructure, `k = 3` and `θ = 6`, the ratio 47 kJ/mol needs a softening whose activation energy
is 469 kJ/mol below that of the rate-controlling process. -/
theorem softeningNumber {QD Qc : ℝ} : (QD + 8 * 6 - Qc) / (3 + 8) = 47 ↔ QD - Qc = 469 := by
  rw [div_eq_iff (by norm_num)]
  constructor <;> intro h <;> linarith

/-- **Strength from particles that dissolve.** The strength is `c G f^(1/2)` with the volume fraction `f = f₀ - w` of the particles.
`w` is the part that is dissolved in equilibrium, with the heat of solution `H`. The strength has the `θ` of the modulus plus
`H/2 · w/(f₀ - w)`. -/
theorem dissolution {G w : ℝ → ℝ} {Rg T θG H f₀ c : ℝ} (hG : 0 < G T) (hf : w T < f₀) (hc : 0 < c)
    (cG : ContinuousAt G T) (dG : HasDerivAt (fun T => log (G T)) (-θG / (Rg * T ^ 2)) T)
    (dw : HasDerivAt w (w T * (H / (Rg * T ^ 2))) T) :
    HasDerivAt (fun T => log (c * G T * (f₀ - w T) ^ (1 / 2 : ℝ))) (-(θG + H / 2 * (w T / (f₀ - w T))) / (Rg * T ^ 2)) T := by
  have pos : 0 < f₀ - w T := by linarith
  have d := (dG.const_add (log c)).add (((dw.const_sub f₀).log pos.ne').const_mul (1 / 2))
  refine (d.congr_of_eventuallyEq ?_).congr_deriv (by field_simp; ring)
  filter_upwards [cG.eventually (lt_mem_nhds hG), dw.continuousAt.eventually (gt_mem_nhds hf)] with u a b
  rw [log_mul (by positivity) (rpow_pos_of_pos (by linarith) _).ne', log_mul hc.ne' a.ne', log_rpow (by linarith)]
  rfl

/-- `dissolution` applied to a constant modulus, `w = exp (-3/T)` and `f₀ = 1`. -/
theorem Example.dissolution_applied : HasDerivAt (fun T => log (1 * 1 * (1 - exp (-3 / T)) ^ (1 / 2 : ℝ)))
    (-(0 + 3 / 2 * (exp (-3 / 5) / (1 - exp (-3 / 5)))) / (1 * 5 ^ 2)) 5 :=
  dissolution (G := fun _ => 1) (w := fun T => exp (-3 / T)) one_pos (by rw [exp_lt_one_iff]; norm_num) one_pos
    continuousAt_const ((hasDerivAt_const (5 : ℝ) (log 1)).congr_deriv (by norm_num))
    (by
      have d : HasDerivAt (fun T : ℝ => -3 / T) (3 / (1 * 5 ^ 2)) 5 := by
        refine (((hasDerivAt_inv (by norm_num : (5 : ℝ) ≠ 0)).const_mul (-3)).congr_deriv (by norm_num)).congr_of_eventuallyEq
          (Eventually.of_forall fun T => by simp [div_eq_mul_inv])
      exact d.exp)

/-- With `θG = 6` and half of the particles dissolved, `θ = 45` needs a heat of solution of 78 kJ/mol. -/
theorem dissolutionNumber {H : ℝ} : 6 + H / 2 * (0.5 / (1 - 0.5)) = 45 ↔ H = 78 := by
  constructor <;> intro h <;> norm_num at h ⊢ <;> linarith

/-! ## Low stress -/

/-- With the velocity exponent 1 and the stress exponent 1, the sum rule gives `-2` for the exponents of the lengths less those of
the strengths. -/
theorem lowStress {n m lengths strengths : ℝ} (rule : n + strengths - lengths = m + 2) (hm : m = 1) (hn : n = 1) :
    lengths - strengths = -2 := by linarith

/-! ## Energy flux at the tip -/

/-- **Limit of the flux at the tip.** The flux `Φ` does not increase towards the tip, and two of its values differ by at most
`M`, the whole dissipation in the disc per area of new crack. Then the flux has a limit. -/
theorem fluxLimit {Φ : ℝ → ℝ} {R M : ℝ} (hR : 0 < R) (mono : MonotoneOn Φ (Ioo 0 R))
    (finite : ∀ r₁ ∈ Ioo 0 R, ∀ r₂ ∈ Ioo 0 R, Φ r₂ - Φ r₁ ≤ M) : ∃ L, Tendsto Φ (𝓝[>] 0) (𝓝 L) := by
  have h : BddBelow (Φ '' Ioo 0 R) := by
    refine ⟨Φ (R / 2) - M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    linarith [finite r hr (R / 2) ⟨by linarith, by linarith⟩]
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hR) h⟩

/-- `fluxLimit` applied to `Φ = 1 + r^2`, whose limit is not zero. -/
theorem Example.fluxLimit_applied : ∃ L, Tendsto (fun r : ℝ => 1 + r ^ 2) (𝓝[>] 0) (𝓝 L) := by
  refine fluxLimit one_pos (M := 1) (fun a ha b _ hab => ?_) fun a ha b hb => ?_
  · have := ha.1.le; change 1 + a ^ 2 ≤ 1 + b ^ 2; gcongr
  · have := hb.1; have := hb.2; nlinarith [sq_nonneg a]

/-! ## Varying load, hindered contraction -/

/-- **Creep power under a proportional load.** The creep power `W` of a stress field is homogeneous of the degree `n + 1`. If all
loads are multiplied by `l > 0`, the fields in equilibrium are multiplied by `l`, and the least creep power by `l^(n+1)`. -/
theorem powerOfLoad {V : Type*} [AddCommGroup V] [Module ℝ V] {W : V → ℝ} {n l : ℝ} (hl : 0 < l)
    (hom : ∀ σ, W (l • σ) = l ^ (n + 1) * W σ) (fields : Set V) :
    sInf (W '' ((fun σ => l • σ) '' fields)) = l ^ (n + 1) * sInf (W '' fields) := by
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (by positivity : 0 ≤ l ^ (n + 1))]
  congr 1
  ext w
  simp only [mem_image, mem_smul_set, exists_exists_and_eq_and, hom, smul_eq_mul]

/-- `powerOfLoad` applied to `W σ = |σ|^4`, the load factor 2 and the fields not below 1. -/
theorem Example.powerOfLoad_applied : sInf ((fun σ : ℝ => |σ| ^ (3 + 1 : ℝ)) '' ((fun σ => (2 : ℝ) • σ) '' Ici 1))
    = 2 ^ (3 + 1 : ℝ) * sInf ((fun σ : ℝ => |σ| ^ (3 + 1 : ℝ)) '' Ici 1) :=
  powerOfLoad two_pos (fun σ => by rw [smul_eq_mul, abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _), abs_two]) _

/-- **Factor of the growth law.** `c` is the `C*` at the reference load and `l^(n+1) c` that at the load factor `l`. The growth law
`D C*^q` then has the factor `l^((n+1) q)` in front of its value at the reference load. -/
theorem loadFactor {D c l n q : ℝ} (hl : 0 < l) (hc : 0 ≤ c) :
    D * (l ^ (n + 1) * c) ^ q = D * (l ^ ((n + 1) * q) * c ^ q) := by
  rw [mul_rpow (by positivity) hc, ← rpow_mul hl.le]

/-- **Sum of life fractions.** The load factor is `l i` during the time `t i`. `s` is the least time at the reference load, and
`s/l^j` that at the load factor `l`. If the sum of `l^j t` is at least `s`, the sum of the life fractions is at least 1. -/
theorem lifeFractions {k : ℕ} {l t : ℕ → ℝ} {s j : ℝ} (hs : 0 < s) (hl : ∀ i, 0 < l i)
    (bound : s ≤ ∑ i ∈ Finset.range k, l i ^ j * t i) : 1 ≤ ∑ i ∈ Finset.range k, t i / (s / l i ^ j) := by
  have e : ∑ i ∈ Finset.range k, t i / (s / l i ^ j) = (∑ i ∈ Finset.range k, l i ^ j * t i) / s := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := rpow_pos_of_pos (hl i) j
    field_simp
  rw [e, le_div_iff₀ hs, one_mul]; exact bound

/-- **Redistribution after a change of the load.** With the redistribution time `τ` the growth law for early creep gives in the time `t` the
growth of steady creep in the time `((τ + t)^μ - τ^μ)^(1/μ)` (`CrackLife.tip_int`). This is at most `t + τ`. -/
theorem blockTime {μ τ t : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) (ht : 0 ≤ t) : ((τ + t) ^ μ - τ ^ μ) ^ (1 / μ) ≤ t + τ := by
  have a : τ ^ μ ≤ (τ + t) ^ μ := rpow_le_rpow hτ (by linarith) hμ.le
  have b : 0 ≤ τ ^ μ := by positivity
  calc ((τ + t) ^ μ - τ ^ μ) ^ (1 / μ) ≤ ((τ + t) ^ μ) ^ (1 / μ) := rpow_le_rpow (by linarith) (by linarith) (by positivity)
    _ = t + τ := by rw [← rpow_mul (by linarith), mul_one_div_cancel hμ.ne', rpow_one, add_comm]

/-- **Blocks of constant load with redistribution.** The load factor is `l i` between the times `a i` and `a (i+1)`. The integral
of the factor `g` of the growth law over this block is `l^j` times the value of `blockTime`. If the integral of `g` over all blocks is
at least the least time `s` at the reference load, the life fractions with the times `t + τ` have at least the sum 1. -/
theorem loadBlocks {k : ℕ} {a l τ : ℕ → ℝ} {g : ℝ → ℝ} {s j μ : ℝ} (hs : 0 < s) (hμ : 0 < μ) (hl : ∀ i, 0 < l i)
    (hτ : ∀ i, 0 ≤ τ i) (start : a 0 = 0) (order : ∀ i < k, a i ≤ a (i + 1))
    (int : ∀ i < k, IntervalIntegrable g MeasureTheory.volume (a i) (a (i + 1)))
    (block : ∀ i < k, ∫ t in (a i)..(a (i + 1)), g t
      = l i ^ j * ((τ i + (a (i + 1) - a i)) ^ μ - τ i ^ μ) ^ (1 / μ))
    (bound : s ≤ ∫ t in (0 : ℝ)..(a k), g t) :
    1 ≤ ∑ i ∈ Finset.range k, (a (i + 1) - a i + τ i) / (s / l i ^ j) := by
  rw [← start, ← intervalIntegral.sum_integral_adjacent_intervals int] at bound
  have e : ∑ i ∈ Finset.range k, (a (i + 1) - a i + τ i) / (s / l i ^ j)
      = (∑ i ∈ Finset.range k, l i ^ j * (a (i + 1) - a i + τ i)) / s := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := rpow_pos_of_pos (hl i) j
    field_simp
  rw [e, le_div_iff₀ hs, one_mul]
  refine bound.trans (Finset.sum_le_sum fun i hi => ?_)
  have hi := Finset.mem_range.1 hi
  rw [block i hi]
  exact mul_le_mul_of_nonneg_left (blockTime hμ (hτ i) (by linarith [order i hi])) (rpow_pos_of_pos (hl i) j).le

/-- `loadBlocks` applied to two blocks of the length 1 with the load factor 1, without redistribution, and the least time 2. -/
theorem Example.loadBlocks_applied : (1 : ℝ) ≤ ∑ i ∈ Finset.range 2, (((i + 1 : ℕ) : ℝ) - (i : ℝ) + 0) / (2 / 1 ^ (1 : ℝ)) :=
  loadBlocks (a := fun i => (i : ℝ)) (l := fun _ => 1) (τ := fun _ => 0) (g := fun _ => 1) (μ := 2) two_pos two_pos
    (fun _ => one_pos) (fun _ => le_rfl) (by simp) (fun i _ => by push_cast; linarith)
    (fun _ _ => intervalIntegrable_const) (fun i _ => by norm_num) (by norm_num)

/-- The least time is 1000 h at the reference load. The body is 600 h at this load and 280 h at a load that is 10 % higher, with
`j = 4`. The life fractions 0.60 and 0.41 have the sum 1.01. -/
theorem Example.lifeFractions_applied : (1 : ℝ) ≤ 600 / (1000 / 1 ^ (4 : ℝ)) + 280 / (1000 / 1.1 ^ (4 : ℝ)) := by
  have h := lifeFractions (k := 2) (l := ![1, 1.1] ∘ Fin.ofNat 2) (t := ![600, 280] ∘ Fin.ofNat 2) (s := 1000) (j := 4)
    (by norm_num)
    (fun i => by rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [Fin.ofNat, h]; norm_num)
    (by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num]
      simp only [rpow_natCast]
      norm_num [Finset.sum_range_succ])
  simpa [Finset.sum_range_succ] using h

/-- **Hindered contraction.** Under the tension `σ` with no strain in one transverse direction, the stress in this direction is
`σ/2` at constant volume, and the equivalent stress is `√3/2 σ`. -/
theorem hindered {σ : ℝ} (hσ : 0 ≤ σ) : σ / 2 - (σ + σ / 2 + 0) / 3 = 0 ∧
    √(((σ - σ / 2) ^ 2 + (σ / 2 - 0) ^ 2 + (0 - σ) ^ 2) / 2) = √3 / 2 * σ := by
  constructor
  · ring
  · rw [show ((σ - σ / 2) ^ 2 + (σ / 2 - 0) ^ 2 + (0 - σ) ^ 2) / 2 = 3 * (σ / 2) ^ 2 by ring, sqrt_mul (by norm_num),
      sqrt_sq (by positivity)]
    ring

/-! ## Line energy of dislocations -/

/-- **Logarithm of the line energy.** If the creep rate contains the `j`-th power of `ln(G/σ)`, the exponent changes by
`-j/ln(G/σ)`. `g` is the logarithm of `G`, and `N` the exponent without this factor. -/
theorem lineEnergy {N j g x : ℝ} (hx : x < g) : HasDerivAt (fun x => N * x + j * log (g - x)) (N - j / (g - x)) x := by
  have h : HasDerivAt (fun x => g - x) (-1) x := by simpa using (hasDerivAt_id' x).const_sub g
  refine (((hasDerivAt_id' x).const_mul N).add ((h.log (by linarith)).const_mul j)).congr_deriv ?_
  ring

/-- At `σ = G/1000` the change is between 0.14 and 0.15 for `j = 1`. -/
theorem lineEnergyNumber : 0.14 < 1 / log 1000 ∧ 1 / log 1000 < 0.15 := by
  have e : log 1000 = 3 * (log 2 + log 5) := by
    rw [show (1000 : ℝ) = (2 * 5) ^ 3 by norm_num, log_pow, log_mul (by norm_num) (by norm_num)]; norm_num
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
    have h : exp (1.65 : ℝ) ^ 20 = exp 1 ^ 33 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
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

end OpenNotes
