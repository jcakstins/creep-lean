module

public import Part1.CreepScatter

/-!
# Topic 1, Part R — reading published relaxation records

Formulas used to compare the master curve with published creep-fatigue tests. The source of the
records fits the stress of a dwell by `σ(t) = σ₀·(1 − B·ln(1 + β·t))`.

* `R1` the damage of such a record is the reference damage times a function of `B` and of the
  relaxation ratio. The start stress, the follow-up factor, the modulus and the ductility
  coefficient cancel, so records can be compared with the master curve without them.
* `R2` Norton relaxation has the same logarithmic form to first order, with `B = 1/(n − 1)`.
* `R3` the diffusion-controlled regime of the ductility as a pair of exponents.
-/

@[expose] public section

open Set MeasureTheory

namespace Part1

/-- The fitted stress of a relaxation record. -/
noncomputable def recordStress (B β σ₀ t : ℝ) : ℝ := σ₀ * (1 - B * Real.log (1 + β * t))

/-- The creep rate of the record, `−(Z/E)·dσ/dt`. -/
noncomputable def recordRate (E Z B β σ₀ t : ℝ) : ℝ := Z * σ₀ / E * (B * β / (1 + β * t))

/-- The damage of a record over its reference damage, as a function of the constant `B` of the
fit and the relaxation ratio `x`. -/
noncomputable def recordCurve (n₁ m₁ B x : ℝ) : ℝ :=
  B ^ (1 - n₁) * (Real.exp ((1 - x) / B) - 1) ^ (-n₁) *
    ∫ u in (0 : ℝ)..((1 - x) / B), Real.exp (n₁ * u) * (1 - B * u) ^ m₁

/-- **R1 (the damage of a logarithmic relaxation record).** Let the stress of a dwell be
`σ₀·(1 − B·ln(1 + β·t))`, positive to the end, so that its creep rate is
`(Z·σ₀/E)·B·β/(1 + β·t)`. For the ductility `C·ε̇^n₁·σ^(−m₁)` the damage of the dwell is the
reference damage times a function of `B` and of the relaxation ratio `x = σ(T)/σ₀` alone. -/
theorem record_damage_eq {E Z B β σ₀ T C n₁ m₁ : ℝ} (hE : 0 < E) (hZ : 0 < Z) (hB : 0 < B)
    (hβ : 0 < β) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C) (hpos : 0 < recordStress B β σ₀ T) :
    (∀ t, 0 ≤ t → HasDerivAt (recordStress B β σ₀) (-(E / Z) * recordRate E Z B β σ₀ t) t) ∧
      ∫ t in (0 : ℝ)..T, recordRate E Z B β σ₀ t /
          smde C n₁ m₁ (recordRate E Z B β σ₀ t) (recordStress B β σ₀ t)
        = dwellRefDamage E Z σ₀ T C n₁ m₁ * recordCurve n₁ m₁ B (recordStress B β σ₀ T / σ₀) := by
  have hlin : ∀ t, 0 ≤ t → 0 < 1 + β * t := fun t ht => by positivity
  have hlog : ∀ t, 0 ≤ t → HasDerivAt (fun t => Real.log (1 + β * t)) (β / (1 + β * t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => 1 + β * t) β t := by
      simpa using ((hasDerivAt_id t).const_mul β).const_add 1
    exact h1.log (hlin t ht).ne'
  constructor
  · intro t ht
    refine ((((hlog t ht).const_mul B).const_sub 1).const_mul σ₀).congr_deriv ?_
    have := hlin t ht
    unfold recordRate
    field_simp
  -- the substitution `u = ln(1 + β·t)`
  have hU : (1 - recordStress B β σ₀ T / σ₀) / B = Real.log (1 + β * T) := by
    unfold recordStress
    field_simp
    ring
  have hstress : ∀ t ∈ Icc 0 T, 0 < 1 - B * Real.log (1 + β * t) := by
    intro t ht
    have h1 : 0 < 1 - B * Real.log (1 + β * T) := (pos_iff_pos_of_mul_pos hpos).mp hσ₀
    have h2 : Real.log (1 + β * t) ≤ Real.log (1 + β * T) := by
      apply Real.log_le_log (hlin t ht.1)
      have := mul_le_mul_of_nonneg_left ht.2 hβ.le
      linarith
    have := mul_le_mul_of_nonneg_left h2 hB.le
    linarith
  have hs : 0 < Z * σ₀ / E := by positivity
  set K := (Z * σ₀ / E) ^ (1 - n₁) * B ^ (1 - n₁) * β ^ (-n₁) * σ₀ ^ m₁ / C with hK
  have hint : ∀ t ∈ uIcc 0 T, recordRate E Z B β σ₀ t /
        smde C n₁ m₁ (recordRate E Z B β σ₀ t) (recordStress B β σ₀ t)
      = K * ((fun u => Real.exp (n₁ * u) * (1 - B * u) ^ m₁) (Real.log (1 + β * t))
          * (β / (1 + β * t))) := by
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    have hl := hlin t ht.1
    have hp := hstress t ht
    have hr : 0 < recordRate E Z B β σ₀ t := by
      unfold recordRate
      positivity
    have h1 : recordRate E Z B β σ₀ t / (recordRate E Z B β σ₀ t) ^ n₁
        = (Z * σ₀ / E) ^ (1 - n₁) * (B ^ (1 - n₁) * β ^ (1 - n₁)) * (1 + β * t) ^ (n₁ - 1) := by
      have h2 : recordRate E Z B β σ₀ t / (recordRate E Z B β σ₀ t) ^ n₁
          = recordRate E Z B β σ₀ t ^ (1 - n₁) := by
        rw [Real.rpow_sub hr, Real.rpow_one]
      rw [h2]
      unfold recordRate
      rw [Real.mul_rpow hs.le (by positivity), Real.div_rpow (by positivity) hl.le,
        Real.mul_rpow hB.le hβ.le, show n₁ - 1 = -(1 - n₁) by ring, Real.rpow_neg hl.le]
      ring
    have h3 : β ^ (1 - n₁) = β ^ (-n₁) * β := by
      rw [show 1 - n₁ = -n₁ + 1 by ring, Real.rpow_add hβ, Real.rpow_one]
    have h4 : (1 + β * t) ^ (n₁ - 1) = Real.exp (n₁ * Real.log (1 + β * t)) / (1 + β * t) := by
      rw [Real.rpow_sub_one hl.ne', Real.rpow_def_of_pos hl, mul_comm n₁]
    have h5 : recordStress B β σ₀ t ^ (-m₁)
        = (σ₀ ^ m₁ * (1 - B * Real.log (1 + β * t)) ^ m₁)⁻¹ := by
      unfold recordStress
      rw [Real.rpow_neg (mul_pos hσ₀ hp).le, Real.mul_rpow hσ₀.le hp.le]
    have h6 := Real.rpow_pos_of_pos hσ₀ m₁
    have h7 := Real.rpow_pos_of_pos hp m₁
    have h8 := Real.rpow_pos_of_pos hr n₁
    calc recordRate E Z B β σ₀ t /
          smde C n₁ m₁ (recordRate E Z B β σ₀ t) (recordStress B β σ₀ t)
        = recordRate E Z B β σ₀ t / (recordRate E Z B β σ₀ t) ^ n₁
            * (σ₀ ^ m₁ * (1 - B * Real.log (1 + β * t)) ^ m₁) / C := by
          unfold smde
          rw [h5]
          field_simp
      _ = _ := by
          rw [h1, h3, h4, hK]
          ring
  have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := T)
    (f := fun t => Real.log (1 + β * t)) (f' := fun t => β / (1 + β * t))
    (g := fun u => Real.exp (n₁ * u) * (1 - B * u) ^ m₁)
    (fun t ht => hlog t (by rw [uIcc_of_le hT.le] at ht; exact ht.1))
    (by
      rw [uIcc_of_le hT.le]
      exact continuousOn_const.div (by fun_prop) fun t ht => (hlin t ht.1).ne')
    (by
      rw [uIcc_of_le hT.le]
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) ?_)
      rintro _ ⟨t, ht, rfl⟩
      exact Or.inl (hstress t ht).ne')
  rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const_mul]
  simp only [Function.comp_def, mul_zero, add_zero, Real.log_one] at hcomp
  rw [hcomp]
  unfold recordCurve dwellRefDamage
  have hbT : 0 < β * T := mul_pos hβ hT
  rw [hU, Real.exp_log (hlin T hT.le), show 1 + β * T - 1 = β * T by ring,
    Real.mul_rpow hβ.le hT.le, hK]
  have h9 : Z * σ₀ / E / smde C n₁ m₁ (Z * σ₀ / (E * T)) σ₀
      = (Z * σ₀ / E) ^ (1 - n₁) * T ^ n₁ * σ₀ ^ m₁ / C := by
    unfold smde
    rw [show Z * σ₀ / (E * T) = Z * σ₀ / E / T by field_simp, Real.div_rpow hs.le hT.le,
      Real.rpow_neg hσ₀.le, Real.rpow_sub hs, Real.rpow_one]
    have h6 := Real.rpow_pos_of_pos hσ₀ m₁
    have h7 := Real.rpow_pos_of_pos hT n₁
    have h8 := Real.rpow_pos_of_pos hs n₁
    field_simp
  have h10 : T ^ n₁ * T ^ (-n₁) = 1 := by
    rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
  rw [h9]
  set I := ∫ u in (0 : ℝ)..(Real.log (1 + β * T)), Real.exp (n₁ * u) * (1 - B * u) ^ m₁
  calc (Z * σ₀ / E) ^ (1 - n₁) * B ^ (1 - n₁) * β ^ (-n₁) * σ₀ ^ m₁ / C * I
      = (Z * σ₀ / E) ^ (1 - n₁) * B ^ (1 - n₁) * β ^ (-n₁) * σ₀ ^ m₁ / C * I * 1 := by ring
    _ = _ := by
        rw [← h10]
        ring

/-- **R2 (Norton relaxation is logarithmic to first order).** With
`y = ln(1 + (n − 1)·(E·A/Z)·σ₀^(n−1)·t)/(n − 1)` the relaxation ratio of a Norton dwell is
`exp(−y)`, which lies between `1 − y` and `1 − y + y²/2`. A record fitted by
`1 − B·ln(1 + β·t)` therefore has the shape of Norton relaxation with `B = 1/(n − 1)`, that is
`n = 1 + 1/B`, to first order in the relaxed fraction. -/
theorem norton_relaxation_logarithmic {E A n Z σ₀ t : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (ht : 0 ≤ t) :
    let y := Real.log (1 + (n - 1) * (E * A / Z) * σ₀ ^ (n - 1) * t) / (n - 1)
    nortonRelax E A n Z σ₀ t / σ₀ = Real.exp (-y) ∧
      1 - y ≤ nortonRelax E A n Z σ₀ t / σ₀ ∧
      nortonRelax E A n Z σ₀ t / σ₀ ≤ 1 - y + y ^ 2 / 2 := by
  intro y
  have hn' : 0 < n - 1 := by linarith
  have hp := Real.rpow_pos_of_pos hσ₀ (n - 1)
  have hbase : 0 < 1 + (n - 1) * (E * A / Z) * σ₀ ^ (n - 1) * t := by positivity
  have hy : 0 ≤ y := div_nonneg (Real.log_nonneg (by
    have : 0 ≤ (n - 1) * (E * A / Z) * σ₀ ^ (n - 1) * t := by positivity
    linarith)) hn'.le
  have hx : nortonRelax E A n Z σ₀ t / σ₀ = Real.exp (-y) := by
    have h1 : σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * t
        = σ₀ ^ (1 - n) * (1 + (n - 1) * (E * A / Z) * σ₀ ^ (n - 1) * t) := by
      have h2 : σ₀ ^ (1 - n) * σ₀ ^ (n - 1) = 1 := by
        rw [← Real.rpow_add hσ₀, show 1 - n + (n - 1) = 0 by ring, Real.rpow_zero]
      calc σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * t
          = σ₀ ^ (1 - n) + (σ₀ ^ (1 - n) * σ₀ ^ (n - 1)) * ((n - 1) * (E * A / Z) * t) := by
            rw [h2, one_mul]
        _ = _ := by ring
    have h3 : (1 - n) * (1 / (1 - n)) = 1 := by
      have : (1 - n) ≠ 0 := by
        intro h
        linarith
      field_simp
    unfold nortonRelax
    rw [h1, Real.mul_rpow (Real.rpow_pos_of_pos hσ₀ _).le hbase.le, ← Real.rpow_mul hσ₀.le, h3,
      Real.rpow_one, mul_div_cancel_left₀ _ hσ₀.ne', Real.rpow_def_of_pos hbase]
    congr 1
    simp only [y]
    rw [show 1 - n = -(n - 1) by ring]
    field_simp
  refine ⟨hx, ?_, ?_⟩
  · rw [hx]
    linarith [Real.add_one_le_exp (-y)]
  · rw [hx, Real.exp_neg]
    have h1 := Real.quadratic_le_exp_of_nonneg hy
    have h2 : 0 < 1 + y + y ^ 2 / 2 := by positivity
    have h3 : (Real.exp y)⁻¹ ≤ (1 + y + y ^ 2 / 2)⁻¹ := inv_anti₀ h2 h1
    refine h3.trans ?_
    rw [inv_le_iff_one_le_mul₀ h2]
    nlinarith [sq_nonneg (y ^ 2)]

/-- **R3 (a rupture time inversely proportional to the stress, as a pair of exponents).** A
rupture time `R/σ` is the damage rate `σ/R`. For a Norton creep law it is reproduced by the
ductility with `n₁ = 1`, `m₁ = 1`, `C = R` and by the one with `n₁ = (n − 1)/n`, `m₁ = 0`,
`C = R·A^(1/n)`. Both pairs give `q = 1 + m₁ − n·n₁ = 2 − n`. -/
theorem inverse_stress_rupture_exponents {A n R s : ℝ} (hA : 0 < A) (hn : 1 < n) (hR : 0 < R)
    (hs : 0 < s) :
    damageRate (smde R 1 1) (norton A n) s = s / R ∧
      damageRate (smde (R * A ^ (1 / n)) ((n - 1) / n) 0) (norton A n) s = s / R ∧
      1 + 1 - n * 1 = 2 - n ∧ 1 + 0 - n * ((n - 1) / n) = 2 - n := by
  have hn0 : n ≠ 0 := by linarith
  have hA' := Real.rpow_pos_of_pos hA (1 / n)
  refine ⟨?_, ?_, by ring, by field_simp; ring⟩
  · rw [damageRate_smde_norton hA hR hs, Real.rpow_one, show n * (1 - 1) + 1 = (1 : ℝ) by ring,
      Real.rpow_one]
    field_simp
  · rw [damageRate_smde_norton hA (mul_pos hR hA') hs,
      show n * (1 - (n - 1) / n) + 0 = 1 by field_simp; ring, Real.rpow_one, mul_assoc,
      ← Real.rpow_add hA, show 1 / n + (n - 1) / n = 1 by field_simp; ring, Real.rpow_one]
    field_simp

end Part1
