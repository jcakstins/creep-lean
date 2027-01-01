module

public import RuptureTimeScale.Relation
public import RuptureTimeScale.Slope

/-!
# Cases with numbers

A steel with damage `x`, which begins at 0 and is 1 at rupture: `dx/dt = D y⁴/(1 - x)` and the creep
rate `D 0.1 y⁵/(1 - x)`, a case of the equations of Kachanov and Rabotnov. Then
`x = 1 - √(1 - 2 D y⁴ t)`, `tr = 1/(2 D y⁴)`, and the minimum creep rate is the initial one,
`0.1 D y⁵`.
-/

open Real Set Filter
open scoped Topology

@[expose] public noncomputable section

namespace RuptureTimeScale

/-- The same with numbers: `ε = 0.02` and `Dc g = 2 · 10⁻⁶` per hour give 10,000 h, for a state that
grows with the factor 7. -/
theorem Example.givenStrain_applied :
    ∃ tr x e, Test (⟨univ, fun _ _ => 1, fun _ _ => 1e-6, fun _ _ e => 0.02 ≤ e, 0⟩ : Steel ℝ)
      2 7 1 x e tr ∧ tr = 10000 := by
  have t : Test (⟨univ, fun _ _ => 1, fun _ _ => 1e-6, fun _ _ e => 0.02 ≤ e, 0⟩ : Steel ℝ) 2 7 1
      (fun t => 7 * t) (fun t => 2e-6 * t) 10000 :=
    { state := fun t _ => by simpa using ((hasDerivAt_id' t).const_mul (7 : ℝ)).hasDerivWithinAt
      strain := fun t _ =>
        (((hasDerivAt_id' t).const_mul (2e-6 : ℝ)).congr_deriv (by norm_num)).hasDerivWithinAt
      inside := fun _ _ => mem_univ _
      contState := by fun_prop
      contStrain := by fun_prop
      startState := by simp
      startStrain := by simp
      rupture := ⟨⟨by norm_num, by norm_num⟩, fun u hu => by
          have := hu.2
          simp only at this
          linarith⟩ }
  exact ⟨_, _, _, t,
    (givenStrain (g := 1e-6) two_pos (by norm_num) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
      (by norm_num) t).trans (by norm_num)⟩

/-- The steel of the examples. The state is the damage, which is 0 at the start and 1 at rupture. -/
def damaging : Steel ℝ where
  region := Iio 1
  change y x := y ^ 4 / (1 - x)
  creep y x := 0.1 * y ^ 5 / (1 - x)
  broken _ x _ := 1 ≤ x
  start := 0

/-- Its damage at the time `t`, at the reduced stress `y` and with the factor `Ds` of the change of
state. After rupture the square root is 0 in Lean and the damage stays 1. -/
def damage (Ds y t : ℝ) : ℝ := 1 - √(1 - 2 * Ds * y ^ 4 * t)

/-- The law of this steel meets the condition of the theorems. -/
theorem damaging_regular (y : ℝ) : LocallyLipschitzOn damaging.region (damaging.change y) :=
  regular isOpen_Iio (contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) fun _ h =>
    sub_ne_zero.2 (ne_of_gt h))

/-- Its criterion of rupture does not contain the creep strain. -/
theorem damaging_strainless : Strainless damaging := fun _ _ _ _ h => h

/-- The closed form is a test in the sense of `Test`, for any factors. -/
theorem damaging_test (Dc : ℝ) {Ds y : ℝ} (hD : 0 < Ds) (hy : 0 < y) :
    Test damaging Dc Ds y (damage Ds y) (fun t => 0.1 * y * (Dc / Ds) * damage Ds y t)
      (1 / (2 * Ds * y ^ 4)) := by
  have k : 0 < 2 * Ds * y ^ 4 := by positivity
  have inside : ∀ {t}, t ∈ Ico 0 (1 / (2 * Ds * y ^ 4)) → 0 < 1 - 2 * Ds * y ^ 4 * t :=
    fun {t} ht => by
    have := (lt_div_iff₀ k).1 ht.2
    linarith
  have deriv : ∀ {t}, t ∈ Ico 0 (1 / (2 * Ds * y ^ 4)) →
      HasDerivAt (damage Ds y) (Ds * (y ^ 4 / √(1 - 2 * Ds * y ^ 4 * t))) t := fun {t} ht => by
    have a := ((((hasDerivAt_id' t).const_mul (2 * Ds * y ^ 4)).const_sub 1).sqrt
      (inside ht).ne').const_sub 1
    refine a.congr_deriv ?_
    have := (sqrt_pos.2 (inside ht)).ne'
    field_simp
  have cont : Continuous (damage Ds y) := by unfold damage; fun_prop
  exact
    { state := fun t ht => by simpa [damaging, damage] using (deriv ht).hasDerivWithinAt
      strain := fun t ht =>
        ((deriv ht).const_mul (0.1 * y * (Dc / Ds))).hasDerivWithinAt.congr_deriv (by
        have := (sqrt_pos.2 (inside ht)).ne'
        simp only [damaging, damage, sub_sub_cancel]
        field_simp)
      inside := fun t ht => by
        have := sqrt_pos.2 (inside ht)
        simp only [damaging, damage, mem_Iio]; linarith
      contState := cont.continuousOn
      contStrain := (cont.const_mul _).continuousOn
      startState := by simp [damaging, damage]
      startStrain := by simp [damage]
      rupture := ⟨⟨(one_div_pos.2 k).le, by
        simp only [damaging, damage, mul_one_div_cancel k.ne', sub_self, sqrt_zero, sub_zero,
          le_refl]⟩, fun t ht => by
        have h : √(1 - 2 * Ds * y ^ 4 * t) ≤ 0 := by
          have := ht.2
          simp only [damaging, damage] at this; linarith
        have := sqrt_eq_zero'.1 (le_antisymm h (sqrt_nonneg _))
        exact (div_le_iff₀ k).2 (by linarith)⟩ }

/-- Its minimum creep rate is the initial one. -/
theorem damaging_rate {Dc Ds y : ℝ} (hc : 0 < Dc) (hD : 0 < Ds) (hy : 0 < y) :
    MinRate damaging Dc y (damage Ds y) (1 / (2 * Ds * y ^ 4)) (0.1 * Dc * y ^ 5) := by
  have k : 0 < 2 * Ds * y ^ 4 := by positivity
  constructor
  · exact ⟨0, ⟨le_rfl, one_div_pos.2 k⟩, by simp [damaging, damage]; ring⟩
  · rintro _ ⟨t, ht, rfl⟩
    have p : 0 < 1 - 2 * Ds * y ^ 4 * t := by
      have := (lt_div_iff₀ k).1 ht.2
      linarith
    have l : √(1 - 2 * Ds * y ^ 4 * t) ≤ 1 := sqrt_le_one.2 (by nlinarith [mul_nonneg k.le ht.1])
    simp only [damaging, damage, sub_sub_cancel]
    rw [show 0.1 * Dc * y ^ 5 = Dc * (0.1 * y ^ 5) by ring]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (sqrt_pos.2 p)).2
      (mul_le_of_le_one_right (by positivity) l)) hc.le

/-- `timeScale`. The test with the factors 1 gives that with the factors 4. -/
theorem Example.timeScale_applied :
    Test damaging (4 * 1) (4 * 1) 1 (fun t => damage 1 1 (4 * t))
      (fun t => 0.1 * 1 * (1 / 1) * damage 1 1 (4 * t)) (1 / (2 * 1 * 1 ^ 4) / 4) :=
  timeScale (by norm_num) (damaging_test 1 one_pos one_pos)

/-- `commonFactor`. The factors 1 and 4 at `σ/s = 1` give the times to rupture 1/2 and 1/8. -/
theorem Example.commonFactor_applied : (1 : ℝ) * (1 / 2) = 4 * (1 / 8) := by
  have a := (commonFactor one_pos (by norm_num : (0 : ℝ) < 4) (damaging_regular 1)
    (damaging_test 1 one_pos one_pos) (damaging_test 4 (by norm_num) one_pos)).1
  norm_num at a ⊢

/-- `oneFactor`. All stresses and temperatures, the factor `10¹⁴ exp (-300/(R T))` and the strength
`10 exp (20/(R T))`, with `R T` in kJ/mol. -/
theorem Example.oneFactor_applied :
    ∃ τ ρ : ℝ → ℝ, ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      10 ^ 14 * exp (-300 / (0.0083145 * p.2))
          * (1 / (2 * (10 ^ 14 * exp (-300 / (0.0083145 * p.2)))
            * (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ^ 4))
        = τ (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ∧
      0.1 * (10 ^ 14 * exp (-300 / (0.0083145 * p.2)))
          * (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ^ 5
        = 10 ^ 14 * exp (-300 / (0.0083145 * p.2))
          * ρ (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ∧
      0.1 * (10 ^ 14 * exp (-300 / (0.0083145 * p.2)))
          * (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ^ 5
          * (1 / (2 * (10 ^ 14 * exp (-300 / (0.0083145 * p.2)))
            * (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) ^ 4))
        = ρ (p.1 / (10 * exp (20 / (0.0083145 * p.2))))
          * τ (p.1 / (10 * exp (20 / (0.0083145 * p.2)))) :=
  oneFactor (L := damaging) (D := fun T => 10 ^ 14 * exp (-300 / (0.0083145 * T)))
    (s := fun T => 10 * exp (20 / (0.0083145 * T))) (fun _ _ => by positivity)
    (fun _ _ => damaging_regular _)
    (fun p hp => damaging_test _ (by positivity) (div_pos hp.1 (by positivity)))
    (fun p hp => damaging_rate (by positivity) (by positivity) (div_pos hp.1 (by positivity)))

/-- `twoFactors`. The creep rate has the factors 1 and 3, the damage the factors 1 and 2. The times
to rupture are 1/2 and 1/4. -/
theorem Example.twoFactors_applied : (1 : ℝ) * (1 / 2) = 2 * (1 / 4) := by
  have a := (twoFactors damaging_strainless one_pos two_pos (damaging_regular 1)
    (damaging_test 1 one_pos one_pos) (damaging_test 3 two_pos one_pos)).1
  norm_num at a ⊢

/-! The rates of this steel as functions of the stress `σ` and of `v = 1/(R T)` in mol/kJ: the
strength `exp (20 v)` has `θ = 20` kJ/mol, and a factor `exp (-Q v)` the activation energy `Q`. The
creep rate has the exponent 5 and `1/tr` the exponent 4. -/

/-- The rate `exp (-Q v) A (σ/s)^k` with the strength `s = exp (20 v)`, at the stress `σ`. -/
def power (Q A : ℝ) (k : ℕ) (σ v : ℝ) : ℝ := exp (-Q * v) * (A * (σ / exp (20 * v)) ^ k)

/-- The derivative of the logarithm of `exp (c v)`. -/
theorem linear (c v : ℝ) : HasDerivAt (fun w => log (exp (c * w))) c v := by
  simpa using (hasDerivAt_id' v).const_mul c

/-- This rate has one factor, one strength and a power of the reduced stress. -/
theorem power_scaled (Q : ℝ) {A σ : ℝ} (k : ℕ) (v : ℝ) (hA : 0 < A) (hσ : 0 < σ) :
    Scaled (fun w => exp (-Q * w)) (fun w => exp (20 * w)) (fun y => A * y ^ k) (power Q A k) σ v :=
  ⟨hσ, .of_forall fun _ => exp_pos _, .of_forall fun _ => exp_pos _, by
    filter_upwards [Ioi_mem_nhds (div_pos hσ (exp_pos (20 * v)))] with y hy
    exact mul_pos hA (pow_pos hy k), .of_forall fun _ => rfl⟩

/-- The same for a time to rupture that is the inverse of such a rate. -/
theorem life_scaled (Q : ℝ) {A σ : ℝ} (k : ℕ) (v : ℝ) (hA : 0 < A) (hσ : 0 < σ) :
    Scaled (fun w => exp (-Q * w)) (fun w => exp (20 * w)) (fun y => A * y ^ k)
      (fun σ v => 1 / (1 / power Q A k σ v)) σ v := by
  simpa only [one_div_one_div] using power_scaled Q k v hA hσ

/-- `apparent`. The exponent is `k` and the activation energy `Q + 20 k`. -/
theorem power_apparent (Q : ℝ) {A σ : ℝ} (k : ℕ) (v : ℝ) (hA : 0 < A) (hσ : 0 < σ) :
    Apparent (power Q A k) σ v k (Q + 20 * k) := by
  have y0 : 0 < σ / exp (20 * v) := div_pos hσ (exp_pos _)
  have a := apparent (power_scaled Q k v hA hσ) ((hasDerivAt_pow k (σ / exp (20 * v))).const_mul A)
    (linear (-Q) v) (linear 20 v)
  have e : σ / exp (20 * v) * (A * (k * (σ / exp (20 * v)) ^ (k - 1)))
    / (A * (σ / exp (20 * v)) ^ k) = k := by
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rwa [e] at a

/-- The same for a time to rupture that is the inverse of such a rate. -/
theorem life_apparent (Q : ℝ) {A σ : ℝ} (k : ℕ) (v : ℝ) (hA : 0 < A) (hσ : 0 < σ) :
    Apparent (fun σ v => 1 / (1 / power Q A k σ v)) σ v k (Q + 20 * k) := by
  simpa only [one_div_one_div] using power_apparent Q k v hA hσ

/-- The power of the reduced stress has a derivative. -/
theorem smooth (A : ℝ) (k : ℕ) (y : ℝ) : DifferentiableAt ℝ (fun y : ℝ => A * y ^ k) y := by
  fun_prop

/-- `fromTests`. All tests on the steel of the examples at positive stresses, with two factors, near
100 MPa and 873 K. -/
theorem Example.fromTests_applied :
    ∃ Φ Θ : ℝ → ℝ, Scaled (fun w => exp (-300 * w)) (fun w => exp (20 * w)) Φ
      (fun σ v => 0.1 * exp (-300 * v) * (σ / exp (20 * v)) ^ 5) 100 (1 / (0.0083145 * 873)) ∧
    Scaled (fun w => exp (-240 * w)) (fun w => exp (20 * w)) Θ
      (fun σ v => 1 / (1 / (2 * exp (-240 * v) * (σ / exp (20 * v)) ^ 4))) 100
      (1 / (0.0083145 * 873)) :=
  fromTests (L := damaging) (P := Ioi 0 ×ˢ univ) (Dc := fun w => exp (-300 * w))
    (Ds := fun w => exp (-240 * w)) (s := fun w => exp (20 * w))
    (r := fun σ v => 0.1 * exp (-300 * v) * (σ / exp (20 * v)) ^ 5)
    (tr := fun σ v => 1 / (2 * exp (-240 * v) * (σ / exp (20 * v)) ^ 4))
    (x := fun σ v => damage (exp (-240 * v)) (σ / exp (20 * v)))
    (e := fun σ v t => 0.1 * (σ / exp (20 * v)) * (exp (-300 * v) / exp (-240 * v))
      * damage (exp (-240 * v)) (σ / exp (20 * v)) t)
    (prod_mem_nhds (Ioi_mem_nhds (by norm_num)) univ_mem) (by norm_num) (.inr damaging_strainless)
    (fun _ _ => exp_pos _) (fun _ _ => exp_pos _) (fun _ _ => exp_pos _)
    (fun _ _ => damaging_regular _)
    (fun p hp => damaging_test _ (exp_pos _) (div_pos hp.1 (exp_pos _)))
    (fun p hp => damaging_rate (exp_pos _) (exp_pos _) (div_pos hp.1 (exp_pos _)))
    (fun p hp => by have := div_pos hp.1 (exp_pos (20 * p.2)); positivity)

/-- An activation energy of 400 kJ/mol in `v` is that in `T`, at 873 K. -/
theorem Example.inTemperature_applied :
    HasDerivAt (fun T : ℝ => (fun w => -400 * w) (1 / (0.0083145 * T)))
      (400 / (0.0083145 * 873 ^ 2)) 873 :=
  (inTemperature (by norm_num) (by norm_num)).1
    (((hasDerivAt_id' _).const_mul (-400 : ℝ)).congr_deriv (mul_one _))

/-- `difference`. One factor with 300 kJ/mol: the apparent activation energies are 400 and 380
kJ/mol, and `20 = 20 (5 - 4)`. -/
theorem Example.difference_applied :
    (400 : ℝ) - 380 = 20 * (5 - 4) ∧ ((20 : ℝ) ≠ 0 → ((400 : ℝ) = 380 ↔ (5 : ℝ) = 4)) := by
  have a := power_apparent 300 (A := 0.1) (σ := 100) 5 0.1378 (by norm_num) (by norm_num)
  have b := life_apparent 300 (A := 2) (σ := 100) 4 0.1378 (by norm_num) (by norm_num)
  have c := difference (power_scaled 300 5 _ (by norm_num) (by norm_num))
    (life_scaled 300 4 _ (by norm_num) (by norm_num)) (smooth _ _ _) (smooth _ _ _) (linear _ _)
    (linear _ _) a b
  norm_num at c ⊢

/-- `sameRatio`. The same steel at 100 and 200 MPa. -/
theorem Example.power_apparent_applied :
    ((400 : ℝ) - 380) / (5 - 4) = 20 ∧ ((400 : ℝ) - 380) / (5 - 4) = 20 := by
  have a := fun (σ : ℝ) (h : 0 < σ) => power_apparent 300 (A := 0.1) 5 0.1378 (by norm_num) h
  have b := fun (σ : ℝ) (h : 0 < σ) => life_apparent 300 (A := 2) 4 0.1378 (by norm_num) h
  have c := sameRatio (power_scaled 300 5 _ (by norm_num) (by norm_num))
    (life_scaled 300 4 _ (by norm_num) (by norm_num))
    (power_scaled 300 5 _ (by norm_num) (by norm_num))
    (life_scaled 300 4 _ (by norm_num) (by norm_num)) (smooth _ _ _) (smooth _ _ _) (smooth _ _ _)
    (smooth _ _ _) (linear _ _) (linear _ _) (a 100 (by norm_num)) (b 100 (by norm_num))
    (a 200 (by norm_num)) (b 200 (by norm_num)) (by norm_num) (by norm_num)
  norm_num at c ⊢

/-- `constantRatio`. Along constant `σ/s` the activation energies of the creep rate and of `1/tr`
are both 300 kJ/mol. -/
theorem Example.constantRatio_applied :
    HasDerivAt (fun w => log (power 300 0.1 5 (100 / exp (20 * 0.1378) * exp (20 * w)) w))
      (-300) 0.1378 ∧
    HasDerivAt (fun w => log (1 / (1 / power 300 2 4 (100 / exp (20 * 0.1378) * exp (20 * w)) w)))
      (-300) 0.1378 :=
  ⟨constantRatio (power_scaled (σ := 100) 300 5 _ (by norm_num) (by norm_num)) (by fun_prop)
      (linear _ _),
    constantRatio (life_scaled (σ := 100) 300 4 _ (by norm_num) (by norm_num)) (by fun_prop)
      (linear _ _)⟩

/-- `constantRatio` with a modulus that is 500 times the strength. -/
theorem Example.constantModulusRatio_applied :
    HasDerivAt (fun w =>
      log (power 300 0.1 5 (100 / (500 * exp (20 * 0.1378)) * (500 * exp (20 * w))) w))
      (-300) 0.1378 :=
  constantModulusRatio (E := fun w => 500 * exp (20 * w)) (c := 1 / 500)
    (power_scaled (σ := 100) 300 5 _ (by norm_num) (by norm_num)) (.of_forall fun w => by ring)
    (by fun_prop) (linear _ _)

/-- `shift`. The steel of the examples at `σ/s = 1` with the factors 16 and 1: minimum creep
rates 1.6 and 0.1, times to rupture 1/32 and 1/2. For `m = 3/4` the two values of `r^m tr` have the
ratio `16^(-1/4) = 1/2`. -/
theorem Example.shift_applied :
    (1.6 : ℝ) ^ (3 / 4 : ℝ) * (1 / 32) / (0.1 ^ (3 / 4 : ℝ) * (1 / 2))
      = (16 / 1) ^ (3 / 4 - 1 : ℝ) :=
  shift _ (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The ratio of `shift` as a number. -/
theorem Example.power_value : ((16 : ℝ) / 1) ^ (3 / 4 - 1 : ℝ) = 1 / 2 := by
  rw [show (16 : ℝ) / 1 = 2 ^ (4 : ℝ) by norm_num, ← rpow_mul two_pos.le]
  norm_num [rpow_neg_one]

/-- `equalFactors`. A test with the factor 2 has the creep rate 0.2 and the life 1/4. A second test
at the same `σ/s` has the factor `D`, the creep rate `0.1 D` and the life `1/(2 D)`. One relation
with `m = 4/5` contains both only for `D = 2`. -/
theorem Example.equalFactors_applied :
    ∃! D : ℝ, 0 < D ∧ (0.1 * D) ^ (4 / 5 : ℝ) * (1 / (2 * D)) = 0.2 ^ (4 / 5 : ℝ) * (1 / 4) := by
  refine ⟨2, ⟨two_pos, by norm_num⟩, fun D ⟨hD, same⟩ => ?_⟩
  exact equalFactors (r₁ := 0.1 * D) (r₂ := 0.2) (t₁ := 1 / (2 * D)) (t₂ := 1 / 4) hD two_pos
    (by positivity) (by positivity) (by field_simp; norm_num) (by field_simp; norm_num)
    (by norm_num) same rfl

/-- `excluded`. Damage and creep with the factors 16 and 1 at two temperatures. -/
theorem Example.excluded_applied :
    ¬ ∃ C, (0.1 * 16 * 1 ^ 5 : ℝ) ^ (4 / 5 : ℝ) * (1 / (2 * 16 * 1 ^ 4)) = C ∧
    (0.1 * 1 * 1 ^ 5 : ℝ) ^ (4 / 5 : ℝ) * (1 / (2 * 1 * 1 ^ 4)) = C :=
  excluded (by norm_num) one_pos (damaging_regular 1) (damaging_test 16 (by norm_num) one_pos)
    (damaging_test 1 one_pos one_pos) (damaging_rate (by norm_num) (by norm_num) one_pos)
    (damaging_rate one_pos one_pos one_pos) (by norm_num) (by norm_num) (by norm_num)

/-- 300 kJ/mol at 873 and 923 K. -/
theorem Example.activated_applied :
    10 ^ 14 * exp (-300 / (0.0083145 * 873)) ≠ 10 ^ 14 * exp (-300 / (0.0083145 * 923)) :=
  activated (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `twoEnergies`. Creep with 300 and damage with 240 kJ/mol: the apparent activation energies are
400 and 320 kJ/mol. -/
theorem Example.power_apparent_applied_2 :
    (400 : ℝ) = 300 + 20 * 5 ∧ (320 : ℝ) = 240 + 20 * 4 ∧
    (400 : ℝ) - 320 = 300 - 240 + 20 * (5 - 4) := by
  have a := power_apparent 300 (A := 0.1) (σ := 100) 5 0.1378 (by norm_num) (by norm_num)
  have b := life_apparent 240 (A := 2) (σ := 100) 4 0.1378 (by norm_num) (by norm_num)
  have c := twoEnergies (power_scaled 300 5 _ (by norm_num) (by norm_num))
    (life_scaled 240 4 _ (by norm_num) (by norm_num)) (smooth _ _ _) (smooth _ _ _) (linear _ _)
    (linear _ _) (linear _ _) a b
  norm_num at c ⊢

/-- `slopeTemperature`. The slope along temperature at constant `σ/s` is `-240/300`. -/
theorem Example.slopeTemperature_applied :
    Tendsto (fun w =>
      (log (1 / power 240 2 4 (100 / exp (20 * 0.1378) * exp (20 * w)) w)
      - log (1 / power 240 2 4 100 0.1378))
      / (log (power 300 0.1 5 (100 / exp (20 * 0.1378) * exp (20 * w)) w)
      - log (power 300 0.1 5 100 0.1378))) (𝓝[≠] 0.1378) (𝓝 (-(240 / 300))) :=
  slopeTemperature (v := 0.1378) (s := fun w => exp (20 * w)) (r := power 300 0.1 5)
    (tr := fun σ v => 1 / power 240 2 4 σ v)
    (power_scaled (σ := 100) 300 5 _ (by norm_num) (by norm_num))
    (life_scaled (σ := 100) 240 4 _ (by norm_num) (by norm_num)) (by fun_prop) (linear _ _)
    (linear _ _) (by norm_num)

/-- `slopeStress`. The slope along stress is `-4/5`. -/
theorem Example.slopeStress_applied :
    Tendsto (fun x => (log (1 / power 240 2 4 (exp x) 0.1378) - log (1 / power 240 2 4 100 0.1378))
      / (log (power 300 0.1 5 (exp x) 0.1378) - log (power 300 0.1 5 100 0.1378))) (𝓝[≠] (log 100))
      (𝓝 (-((4 : ℕ) / (5 : ℕ)))) :=
  slopeStress (tr := fun σ v => 1 / power 240 2 4 σ v) (by norm_num)
    (power_apparent 300 5 _ (by norm_num) (by norm_num)).stress
    (life_apparent 240 4 _ (by norm_num) (by norm_num)).stress (by norm_num)

/-- `slopeStress`, constant stress. The slope along temperature at 100 MPa is
`-(240 + 20 · 4)/(300 + 20 · 5) = -320/400`. -/
theorem Example.slopeConstantStress_applied :
    Tendsto (fun w => (log (1 / power 240 2 4 100 w) - log (1 / power 240 2 4 100 0.1378))
      / (log (power 300 0.1 5 100 w) - log (power 300 0.1 5 100 0.1378))) (𝓝[≠] 0.1378)
      (𝓝 (-((240 + 20 * (4 : ℕ)) / (300 + 20 * (5 : ℕ))))) :=
  slopeConstantStress (tr := fun σ v => 1 / power 240 2 4 σ v)
    (power_apparent 300 5 _ (by norm_num) (by norm_num))
    (life_apparent 240 4 _ (by norm_num) (by norm_num)) (by norm_num)

/-- With `Q₂ = Q₁ 4/5` all tests lie on one relation with `m = 4/5`. -/
theorem onOneLine {σ : ℝ} (hσ : 0 < σ) (Q₁ Q₂ m v : ℝ) (k j : ℕ) (hQ : Q₂ = m * Q₁)
    (hk : (j : ℝ) = m * k) : power Q₁ 0.1 k σ v ^ m * (1 / power Q₂ 2 j σ v) = 0.1 ^ m / 2 := by
  have y0 : 0 < σ / exp (20 * v) := div_pos hσ (exp_pos _)
  have a := (exp_pos (-Q₂ * v)).ne'
  have b := (pow_pos y0 j).ne'
  have e₁ : exp (-Q₁ * v) ^ m = exp (-Q₂ * v) := by rw [← exp_mul, hQ]; congr 1; ring
  have e₂ : ((σ / exp (20 * v)) ^ k) ^ m = (σ / exp (20 * v)) ^ j := by
    rw [← rpow_natCast, ← rpow_mul y0.le, mul_comm (k : ℝ), ← hk, rpow_natCast]
  simp only [power]
  rw [mul_rpow (exp_pos _).le (by positivity), mul_rpow (by norm_num) (by positivity), e₁, e₂]
  field_simp

/-- `oneExponent`. Creep with 300 and damage with 240 kJ/mol, the exponents 5 and 4, and one
relation with `m = 4/5`. -/
theorem Example.oneExponent_applied : (240 : ℝ) / 300 = 4 / 5 ∧ (4 : ℝ) / 5 = 4 / 5 := by
  have a := (oneExponent (tr := fun σ v => 1 / power 240 2 4 σ v) (m := 4 / 5)
    (C := 0.1 ^ (4 / 5 : ℝ) / 2) (σ := 100)
    (power_scaled 300 (A := 0.1) 5 0.1378 (by norm_num) (by norm_num))
    (life_scaled 240 4 _ (by norm_num) (by norm_num)) (by fun_prop) (linear _ _) (linear _ _)
    (power_apparent 300 5 _ (by norm_num) (by norm_num)).stress
    (life_apparent 240 4 _ (by norm_num) (by norm_num)).stress
    (.of_forall fun w => onOneLine (by positivity) _ _ _ _ _ _ (by norm_num) (by norm_num))
    (.of_forall fun x => onOneLine (exp_pos x) _ _ _ _ _ _ (by norm_num) (by norm_num))).2.2
    (by norm_num) (by norm_num)
  norm_num at a ⊢

/-- `oneFactorExponent`. One factor with 300 kJ/mol, the exponent 5 for both rates, and `r tr`
constant. -/
theorem Example.oneFactorExponent_applied : (1 : ℝ) = 1 ∧ ((5 : ℕ) : ℝ) = (5 : ℕ) :=
  oneFactorExponent (tr := fun σ v => 1 / power 300 2 5 σ v) (m := 1) (C := 0.1 ^ (1 : ℝ) / 2)
    (σ := 100) (power_scaled 300 (A := 0.1) 5 0.1378 (by norm_num) (by norm_num))
    (life_scaled 300 5 _ (by norm_num) (by norm_num)) (by fun_prop) (linear _ _) (by norm_num)
    (power_apparent 300 5 _ (by norm_num) (by norm_num)).stress
    (life_apparent 300 5 _ (by norm_num) (by norm_num)).stress
    (.of_forall fun w => onOneLine (by positivity) _ _ _ _ _ _ (by norm_num) (by norm_num))
    (.of_forall fun x => onOneLine (exp_pos x) _ _ _ _ _ _ (by norm_num) (by norm_num))

end RuptureTimeScale
