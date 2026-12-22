module

public import Part1.CreepScatter

/-!
# Topic 1, Part H — a dwell under constraint: a mean stress that does not relax

Creep strain is deviatoric, so creep relaxes the equivalent stress `σ` of a dwell but not a mean
stress that the surrounding material holds in place. Write the mean stress as a part
proportional to `σ` plus a constrained part `σ_c` that stays constant. Multiaxial ductility
models of exponential form (Rice and Tracey, Manjoine, Spindler) then give

    ε_f = C · ε̇^n₁ · σ^(−m₁) · exp(−c/σ),      c = λ·σ_c ≥ 0,

where `λ` is the constant of the model and every factor that does not change through the dwell
is inside `C`. For `c = 0` this is the ductility of Parts E and F.

Proved here, for Norton creep and constant follow-up:

* `H1` the damage on the creep clock, as `F0`.
* `H4` the master curve survives: the damage is a reference damage times a function of the
  relaxation ratio and of the constraint `a = c/σ₀` alone.
* `H2` if `c/σ₀ ≥ 1 + m₁ − n₁`, the damage per dwell rises strictly with the creep coefficient
  for every creep coefficient. The single maximum of `F4` is gone: the fastest creep law is
  the worst case.
* `H3` for any `c > 0` the damage per dwell has no bound that holds for every creep
  coefficient. The bound of `F10` does not survive constraint.

`ConstraintThreshold.lean` adds `H6`: between no constraint and that of `H2` there is one critical
constraint, from which the damage rises with every increase of the creep coefficient.

`H2` needs no derivative. On the clock, `d_c = (T/C)·∫₀¹ A^(1−n₁)·G(A·T·v) dv`, with `G` the
damage rate per unit of clock. The integrand rises with `A` at every `v` because
`w^(1−n₁)·G(w)` is a constant times `(k·w/(1+k·w))^(1−n₁)`, which rises, times
`y^(−b/(n−1))·exp(a·y^(1/(n−1)))` in `y = 1 + k·w`, which does not fall when `a ≥ b`.
-/

@[expose] public section

open Set Filter Topology

namespace Part1

/-- **SMDE ductility under constraint.** The ductility `smde` times `exp(−c/σ)`: the effect of
a mean stress that does not relax, in a multiaxial ductility model of exponential form.
`c = λ·σ_c`, with `σ_c` the constrained part of the mean stress and `λ` the constant of the
model (`p + 3q/2` for Spindler's model, `3/2` for Rice and Tracey). -/
noncomputable def smdeConstrained (C n₁ m₁ c rate σ : ℝ) : ℝ :=
  smde C n₁ m₁ rate σ * Real.exp (-(c / σ))

/-- **Per-dwell damage for Norton creep under constraint**, with constant follow-up `Z`. -/
noncomputable def nortonConstrainedDamage (E A n Z σ₀ T C n₁ m₁ c : ℝ) : ℝ :=
  dwellDamage (smdeConstrained C n₁ m₁ c) (norton A n) (nortonRelax E A n Z σ₀) T

/-- The damage rate per unit of creep clock under constraint, without the factor
`A/(C·A^n₁)`: `S(u)^p · exp(c/S(u))` with `S = relaxClock`. -/
noncomputable def clockDamageRate (E n Z σ₀ p c u : ℝ) : ℝ :=
  relaxClock E n Z σ₀ u ^ p * Real.exp (c / relaxClock E n Z σ₀ u)

/-- **Reference damage of a dwell under constraint**: `dwellRefDamage` with the constrained
ductility at the start-of-dwell stress. It contains no creep law. -/
noncomputable def dwellRefDamageConstrained (E Z σ₀ T C n₁ m₁ c : ℝ) : ℝ :=
  (Z * σ₀ / E) / smdeConstrained C n₁ m₁ c (Z * σ₀ / (E * T)) σ₀

/-- **Master curve under constraint**, as a function of the relaxation ratio `x = σ(T)/σ₀` and
of the constraint `a = c/σ₀`:
`Φ_a(x) = ((x^(1−n) − 1)/(n−1))^(−n₁) · ∫ₓ¹ s^(m₁ − n·n₁) · exp(a·(1/s − 1)) ds`.
For `a = 0` it is `masterCurve`. -/
noncomputable def masterCurveConstrained (n n₁ m₁ a x : ℝ) : ℝ :=
  ((x ^ (1 - n) - 1) / (n - 1)) ^ (-n₁) *
    ∫ s in x..1, s ^ (m₁ - n * n₁) * Real.exp (a * (1 / s - 1))

/-- The damage rate under constraint for Norton creep, at positive stress. -/
theorem damageRate_smdeConstrained_norton {A n C n₁ m₁ c s : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hs : 0 < s) :
    damageRate (smdeConstrained C n₁ m₁ c) (norton A n) s =
      A / (C * A ^ n₁) * (s ^ (n * (1 - n₁) + m₁) * Real.exp (c / s)) := by
  have h := damageRate_smde_norton (n := n) (n₁ := n₁) (m₁ := m₁) hA hC hs
  unfold damageRate at h
  unfold damageRate smdeConstrained
  rw [Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul, h]
  ring

section clock
variable {E n Z σ₀ : ℝ}

theorem relaxClock_continuousOn (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) :
    ContinuousOn (fun u => relaxClock E n Z σ₀ u) (Ici 0) := by
  unfold relaxClock
  exact ContinuousOn.rpow_const (by fun_prop)
    (fun u hu => Or.inl (clock_base_pos hE hn hZ hσ₀ hu).ne')

theorem clockDamageRate_continuousOn (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀)
    (p c : ℝ) : ContinuousOn (clockDamageRate E n Z σ₀ p c) (Ici 0) := by
  have hS := relaxClock_continuousOn hE hn hZ hσ₀
  have hpos : ∀ u ∈ Ici (0 : ℝ), relaxClock E n Z σ₀ u ≠ 0 :=
    fun u hu => (relaxClock_pos hE hn hZ hσ₀ hu).ne'
  unfold clockDamageRate
  exact (hS.rpow_const (fun u hu => Or.inl (hpos u hu))).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.div hS hpos))

theorem clockDamageRate_pos (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (p c : ℝ)
    {u : ℝ} (hu : 0 ≤ u) : 0 < clockDamageRate E n Z σ₀ p c u := by
  unfold clockDamageRate
  exact mul_pos (Real.rpow_pos_of_pos (relaxClock_pos hE hn hZ hσ₀ hu) _) (Real.exp_pos _)

theorem clockDamageRate_intervalIntegrable (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z)
    (hσ₀ : 0 < σ₀) (p c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (clockDamageRate E n Z σ₀ p c) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine (clockDamageRate_continuousOn hE hn hZ hσ₀ p c).mono ?_
  intro u hu
  exact (le_min ha hb).trans hu.1

end clock

/-- **H1 (clock form of the damage under constraint).**
`d_c = (1/(C·A^n₁)) · ∫₀^{A·T} S(u)^p · exp(c/S(u)) du`, with `S = relaxClock` and
`p = n(1−n₁) + m₁`. For `c = 0` this is `F0`. -/
theorem nortonConstrainedDamage_clock {E A n Z σ₀ T C n₁ m₁ c : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) :
    nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ c =
      1 / (C * A ^ n₁) *
        ∫ u in (0 : ℝ)..(A * T), clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c u := by
  set p := n * (1 - n₁) + m₁ with hp
  unfold nortonConstrainedDamage dwellDamage
  have hcongr : ∫ t in (0 : ℝ)..T,
      damageRate (smdeConstrained C n₁ m₁ c) (norton A n) (nortonRelax E A n Z σ₀ t)
      = ∫ t in (0 : ℝ)..T, A / (C * A ^ n₁) * clockDamageRate E n Z σ₀ p c (A * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT] at ht
    have hpos : 0 < nortonRelax E A n Z σ₀ t := nortonRelax_pos hE hA hn hZ hσ₀ ht.1
    simp only
    rw [damageRate_smdeConstrained_norton hA hC hpos, nortonRelax_eq_clock]
    rfl
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (clockDamageRate E n Z σ₀ p c) hA.ne',
    mul_zero, smul_eq_mul]
  have h1 : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  field_simp

/-! ### Under enough constraint the fastest creep law is the worst case -/

/-- `y ↦ y^(−β)·exp(a·y^γ)` does not fall on `y ≥ 1` when `β ≤ a·γ`. -/
theorem rpow_neg_mul_exp_mono {a β γ y₁ y₂ : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ) (hβ : β ≤ a * γ)
    (hy₁ : 1 ≤ y₁) (hy : y₁ ≤ y₂) :
    y₁ ^ (-β) * Real.exp (a * y₁ ^ γ) ≤ y₂ ^ (-β) * Real.exp (a * y₂ ^ γ) := by
  have h1 : 0 < y₁ := by linarith
  have h2 : 0 < y₂ := by linarith
  have hL1 : 0 ≤ Real.log y₁ := Real.log_nonneg hy₁
  have hL : Real.log y₁ ≤ Real.log y₂ := Real.log_le_log h1 hy
  rw [Real.rpow_def_of_pos h1 (-β), Real.rpow_def_of_pos h2 (-β), Real.rpow_def_of_pos h1 γ,
    Real.rpow_def_of_pos h2 γ, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hd : 0 ≤ (Real.log y₂ - Real.log y₁) * γ := mul_nonneg (sub_nonneg.mpr hL) hγ
  have hexp : Real.exp (Real.log y₁ * γ) + (Real.log y₂ - Real.log y₁) * γ
      ≤ Real.exp (Real.log y₂ * γ) := by
    have hsplit : Real.exp (Real.log y₂ * γ)
        = Real.exp (Real.log y₁ * γ) * Real.exp ((Real.log y₂ - Real.log y₁) * γ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hone : 1 ≤ Real.exp (Real.log y₁ * γ) := Real.one_le_exp (mul_nonneg hL1 hγ)
    have hstep : (Real.log y₂ - Real.log y₁) * γ + 1
        ≤ Real.exp ((Real.log y₂ - Real.log y₁) * γ) := Real.add_one_le_exp _
    have h3 := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (Real.log y₁ * γ)).le
    have h4 := le_mul_of_one_le_left hd hone
    rw [hsplit]
    linarith
  have hA := mul_le_mul_of_nonneg_left hexp ha
  have hB := mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr hL)
  linarith

section constraint
variable {E n Z σ₀ : ℝ}

/-- `c/S(u) = (c/σ₀)·(1 + k·u)^(1/(n−1))`: the constraint term on the dimensionless clock. -/
theorem div_relaxClock_eq (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (c : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    c / relaxClock E n Z σ₀ u = c / σ₀ * (1 + clockRate E n Z σ₀ * u) ^ (1 / (n - 1)) := by
  have hk := clockRate_pos hE hn hZ hσ₀
  have hY : 0 < 1 + clockRate E n Z σ₀ * u := by
    have := mul_nonneg hk.le hu
    linarith
  have hexp : 1 / (1 - n) = -(1 / (n - 1)) := by
    rw [← neg_div_neg_eq, neg_sub, neg_div]
  have hzpos : 0 < (1 + clockRate E n Z σ₀ * u) ^ (1 / (n - 1)) := Real.rpow_pos_of_pos hY _
  rw [relaxClock_eq_mul hE hn hZ hσ₀ hu, hexp, Real.rpow_neg hY.le]
  field_simp

/-- The weighted damage rate `w^(1−n₁)·G(w)` as a constant times a factor that rises with `w`
times a factor that does not fall when the constraint is strong enough. -/
theorem clock_weighted_rate_eq {n₁ m₁ c w : ℝ} (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z)
    (hσ₀ : 0 < σ₀) (hw : 0 < w) :
    w ^ (1 - n₁) * clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c w
      = σ₀ ^ (n * (1 - n₁) + m₁) / clockRate E n Z σ₀ ^ (1 - n₁)
        * (clockRate E n Z σ₀ * w / (1 + clockRate E n Z σ₀ * w)) ^ (1 - n₁)
        * ((1 + clockRate E n Z σ₀ * w) ^ (-((1 + m₁ - n₁) / (n - 1)))
            * Real.exp (c / σ₀ * (1 + clockRate E n Z σ₀ * w) ^ (1 / (n - 1)))) := by
  have hk := clockRate_pos hE hn hZ hσ₀
  unfold clockDamageRate
  rw [relaxClock_rpow_eq _ hE hn hZ hσ₀ hw.le, div_relaxClock_eq hE hn hZ hσ₀ c hw.le]
  obtain ⟨k, hkdef⟩ : ∃ k, k = clockRate E n Z σ₀ := ⟨_, rfl⟩
  rw [← hkdef] at hk ⊢
  have hY : 0 < 1 + k * w := by positivity
  have hkw : 0 < k * w := mul_pos hk hw
  have hn1 : n - 1 ≠ 0 := by
    intro h
    linarith
  have hwpow : (k * w) ^ (1 - n₁) = k ^ (1 - n₁) * w ^ (1 - n₁) := Real.mul_rpow hk.le hw.le
  have hdiv : (k * w / (1 + k * w)) ^ (1 - n₁)
      = (k * w) ^ (1 - n₁) / (1 + k * w) ^ (1 - n₁) := Real.div_rpow hkw.le hY.le _
  have hYpow : (1 + k * w) ^ (-((1 + m₁ - n₁) / (n - 1)))
      = (1 + k * w) ^ (1 - n₁) * (1 + k * w) ^ (-((n * (1 - n₁) + m₁) / (n - 1))) := by
    rw [← Real.rpow_add hY]
    congr 1
    field_simp
    ring
  have h1 : 0 < k ^ (1 - n₁) := Real.rpow_pos_of_pos hk _
  have h2 : 0 < (1 + k * w) ^ (1 - n₁) := Real.rpow_pos_of_pos hY _
  rw [hdiv, hYpow, hwpow]
  field_simp

/-- With `c/σ₀ ≥ 1 + m₁ − n₁`, the weighted damage rate `w^(1−n₁)·G(w)` rises strictly with
the clock. -/
theorem clock_weighted_rate_strictMono {n₁ m₁ c w₁ w₂ : ℝ} (hE : 0 < E) (hn : 1 < n)
    (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hn₁ : n₁ < 1) (hc : 0 ≤ c)
    (hcb : (1 + m₁ - n₁) * σ₀ ≤ c) (hw₁ : 0 < w₁) (hw : w₁ < w₂) :
    w₁ ^ (1 - n₁) * clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c w₁
      < w₂ ^ (1 - n₁) * clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c w₂ := by
  have hk := clockRate_pos hE hn hZ hσ₀
  have hw₂ : 0 < w₂ := hw₁.trans hw
  rw [clock_weighted_rate_eq hE hn hZ hσ₀ hw₁, clock_weighted_rate_eq hE hn hZ hσ₀ hw₂]
  obtain ⟨k, hkdef⟩ : ∃ k, k = clockRate E n Z σ₀ := ⟨_, rfl⟩
  rw [← hkdef] at hk ⊢
  have hn1 : 0 < n - 1 := by linarith
  have hkw : k * w₁ < k * w₂ := mul_lt_mul_of_pos_left hw hk
  have hkw₁ : 0 < k * w₁ := mul_pos hk hw₁
  have hY₁ : 0 < 1 + k * w₁ := by positivity
  have hY₂ : 0 < 1 + k * w₂ := by positivity
  have hK : 0 < σ₀ ^ (n * (1 - n₁) + m₁) / k ^ (1 - n₁) :=
    div_pos (Real.rpow_pos_of_pos hσ₀ _) (Real.rpow_pos_of_pos hk _)
  have hbase : k * w₁ / (1 + k * w₁) < k * w₂ / (1 + k * w₂) := by
    rw [div_lt_div_iff₀ hY₁ hY₂]
    nlinarith
  have hf1 : (k * w₁ / (1 + k * w₁)) ^ (1 - n₁) < (k * w₂ / (1 + k * w₂)) ^ (1 - n₁) :=
    Real.rpow_lt_rpow (div_pos hkw₁ hY₁).le hbase (by linarith)
  have hβ : (1 + m₁ - n₁) / (n - 1) ≤ c / σ₀ * (1 / (n - 1)) := by
    have hle : 1 + m₁ - n₁ ≤ c / σ₀ := (le_div_iff₀ hσ₀).mpr hcb
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hle hn1.le
  have hf2 := rpow_neg_mul_exp_mono (div_nonneg hc hσ₀.le) (one_div_pos.mpr hn1).le hβ
    (by linarith : (1 : ℝ) ≤ 1 + k * w₁) (by linarith : 1 + k * w₁ ≤ 1 + k * w₂)
  have hf2pos : 0 < (1 + k * w₁) ^ (-((1 + m₁ - n₁) / (n - 1)))
      * Real.exp (c / σ₀ * (1 + k * w₁) ^ (1 / (n - 1))) :=
    mul_pos (Real.rpow_pos_of_pos hY₁ _) (Real.exp_pos _)
  have hprod := mul_lt_mul hf1 hf2 hf2pos (Real.rpow_nonneg (div_pos (hkw₁.trans hkw) hY₂).le _)
  have := mul_lt_mul_of_pos_left hprod hK
  linarith

end constraint

/-- The damage per dwell under constraint as an integral over the unit interval. The creep
coefficient is inside the integrand only. -/
theorem nortonConstrainedDamage_unit {E A n Z σ₀ T C n₁ m₁ c : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hC : 0 < C) :
    nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ c =
      T / C * ∫ v in (0 : ℝ)..1,
        A ^ (1 - n₁) * clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c (A * T * v) := by
  have hAT : A * T ≠ 0 := (mul_pos hA hT).ne'
  rw [nortonConstrainedDamage_clock hE hA hn hZ hσ₀ hT.le hC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c) hAT,
    mul_zero, mul_one, smul_eq_mul, Real.rpow_sub hA, Real.rpow_one]
  have h1 : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  field_simp

/-- **H2 (under enough constraint the fastest creep law is the worst case).** If the
constrained part of the mean stress is large enough that `c/σ₀ ≥ 1 + m₁ − n₁`, the damage per
dwell rises strictly with the creep coefficient `A`, for every `A > 0`. Compare `F4`: without
constraint (`c = 0`) the damage has a single maximum in `A` and falls beyond it. -/
theorem nortonConstrainedDamage_strictMono_A {E n Z σ₀ T C n₁ m₁ c : ℝ}
    (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C)
    (hn₁ : n₁ < 1) (hc : 0 ≤ c) (hcb : (1 + m₁ - n₁) * σ₀ ≤ c) :
    StrictMonoOn (fun A => nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ c) (Ioi 0) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  rw [mem_Ioi] at hA₁ hA₂
  simp only
  rw [nortonConstrainedDamage_unit hE hA₁ hn hZ hσ₀ hT hC,
    nortonConstrainedDamage_unit hE hA₂ hn hZ hσ₀ hT hC]
  have hcont : ∀ A, 0 < A → ContinuousOn (fun v =>
      A ^ (1 - n₁) * clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c (A * T * v))
      (Icc 0 1) := by
    intro A hA
    refine continuousOn_const.mul
      ((clockDamageRate_continuousOn hE hn hZ hσ₀ _ c).comp (by fun_prop) ?_)
    intro v hv
    exact mul_nonneg (mul_pos hA hT).le hv.1
  have hpt : ∀ v ∈ Ioc (0 : ℝ) 1,
      A₁ ^ (1 - n₁) * clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c (A₁ * T * v)
        < A₂ ^ (1 - n₁) * clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c (A₂ * T * v) := by
    intro v hv
    have hTv : 0 < T * v := mul_pos hT hv.1
    have hw₁ : 0 < A₁ * (T * v) := mul_pos hA₁ hTv
    have hw : A₁ * (T * v) < A₂ * (T * v) := mul_lt_mul_of_pos_right hlt hTv
    have h := clock_weighted_rate_strictMono (m₁ := m₁) hE hn hZ hσ₀ hn₁ hc hcb hw₁ hw
    rw [Real.mul_rpow hA₁.le hTv.le, Real.mul_rpow hA₂.le hTv.le] at h
    have hpos : 0 < (T * v) ^ (1 - n₁) := Real.rpow_pos_of_pos hTv _
    rw [mul_assoc A₁, mul_assoc A₂]
    exact lt_of_mul_lt_mul_right (by linarith) hpos.le
  have hint := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := 0) (b := 1) zero_lt_one (hcont A₁ hA₁) (hcont A₂ hA₂) (fun v hv => (hpt v hv).le)
    ⟨1, ⟨zero_le_one, le_rfl⟩, hpt 1 ⟨zero_lt_one, le_rfl⟩⟩
  exact mul_lt_mul_of_pos_left hint (div_pos hT hC)

/-! ### No bound that holds for every creep coefficient -/

/-- Under any constraint the damage rate per unit of clock grows without limit as the stress
relaxes: `exp(c/S)` outgrows every power of `S`. -/
theorem clockDamageRate_tendsto_atTop {E n Z σ₀ : ℝ} (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z)
    (hσ₀ : 0 < σ₀) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (clockDamageRate E n Z σ₀ p c) atTop atTop := by
  have hk := clockRate_pos hE hn hZ hσ₀
  have hn1 : 0 < n - 1 := by linarith
  have hz : Tendsto (fun u : ℝ => (1 + clockRate E n Z σ₀ * u) ^ (1 / (n - 1))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hn1)).comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop hk))
  have hmain := ((tendsto_exp_mul_div_rpow_atTop p (c / σ₀) (div_pos hc hσ₀)).comp
    hz).const_mul_atTop (Real.rpow_pos_of_pos hσ₀ p)
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have hY : 0 < 1 + clockRate E n Z σ₀ * u := by
    have := mul_nonneg hk.le hu
    linarith
  have hzp : ((1 + clockRate E n Z σ₀ * u) ^ (1 / (n - 1))) ^ p
      = (1 + clockRate E n Z σ₀ * u) ^ (p / (n - 1)) := by
    rw [← Real.rpow_mul hY.le]
    congr 1
    ring
  have hzpos : 0 < (1 + clockRate E n Z σ₀ * u) ^ (p / (n - 1)) := Real.rpow_pos_of_pos hY _
  simp only [Function.comp_apply]
  unfold clockDamageRate
  rw [relaxClock_rpow_eq p hE hn hZ hσ₀ hu, div_relaxClock_eq hE hn hZ hσ₀ c hu, hzp,
    Real.rpow_neg hY.le]
  field_simp

/-- **H3 (no bound without a creep coefficient under constraint).** For any constraint
`c > 0` and any number `M`, some creep coefficient gives a damage per dwell above `M`.
Compare `F10`: without constraint the damage never exceeds `κ` times the reference damage. -/
theorem nortonConstrainedDamage_unbounded {E n Z σ₀ T C n₁ m₁ c : ℝ}
    (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C)
    (hn₁ : n₁ ≤ 1) (hc : 0 < c) (M : ℝ) :
    ∃ A, 0 < A ∧ M < nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ c := by
  have htend := clockDamageRate_tendsto_atTop hE hn hZ hσ₀ (n * (1 - n₁) + m₁) hc
  obtain ⟨U₀, hU₀⟩ := (tendsto_atTop_atTop.mp htend) (2 * C * (|M| + 1) / T)
  have hint := fun (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) =>
    clockDamageRate_intervalIntegrable hE hn hZ hσ₀ (n * (1 - n₁) + m₁) c ha hb
  obtain ⟨A, hAdef⟩ : ∃ A, A = max 1 (2 * max U₀ 0 / T) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hAdef ▸ le_max_left _ _
  have hA : 0 < A := by linarith
  have hATpos : 0 < A * T := mul_pos hA hT
  have hAU : U₀ ≤ A * T / 2 := by
    have h1 : 2 * max U₀ 0 / T ≤ A := hAdef ▸ le_max_right _ _
    rw [div_le_iff₀ hT] at h1
    have h2 : U₀ ≤ max U₀ 0 := le_max_left _ _
    linarith
  refine ⟨A, hA, ?_⟩
  rw [nortonConstrainedDamage_clock hE hA hn hZ hσ₀ hT.le hC]
  have hhalf : 0 ≤ A * T / 2 := by positivity
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (A * T / 2) le_rfl hhalf) (hint (A * T / 2) (A * T) hhalf hATpos.le)
  have hfirst : 0 ≤ ∫ u in (0 : ℝ)..(A * T / 2),
      clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c u :=
    intervalIntegral.integral_nonneg hhalf
      (fun u hu => (clockDamageRate_pos hE hn hZ hσ₀ _ c hu.1).le)
  have hsecond := intervalIntegral.integral_mono_on (a := A * T / 2) (b := A * T)
    (f := fun _ => 2 * C * (|M| + 1) / T)
    (g := clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c) (by linarith)
    intervalIntegrable_const (hint (A * T / 2) (A * T) hhalf hATpos.le)
    (fun u hu => hU₀ u (hAU.trans hu.1))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hsecond
  have hval : (A * T - A * T / 2) * (2 * C * (|M| + 1) / T) = C * A * (|M| + 1) := by
    field_simp
    ring
  have hI : C * A * (|M| + 1)
      ≤ ∫ u in (0 : ℝ)..(A * T), clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c u := by
    rw [← hsplit]
    linarith
  have hAn : A ^ n₁ ≤ A := by
    calc A ^ n₁ ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 hn₁
      _ = A := Real.rpow_one A
  have hAnpos : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  have hM : 0 ≤ |M| + 1 := by positivity
  have hfinal : |M| + 1 ≤ 1 / (C * A ^ n₁) *
      ∫ u in (0 : ℝ)..(A * T), clockDamageRate E n Z σ₀ (n * (1 - n₁) + m₁) c u := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (mul_pos hC hAnpos)]
    have h1 : (|M| + 1) * (C * A ^ n₁) ≤ (|M| + 1) * (C * A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAn hC.le) hM
    linarith
  linarith [le_abs_self M]

/-! ### The master curve under constraint -/

/-- Reciprocal constrained ductility along a Norton creep law, for positive stress. -/
theorem inv_smdeConstrained_norton {A n C n₁ m₁ c s : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hs : 0 < s) :
    1 / smdeConstrained C n₁ m₁ c (norton A n s) s
      = 1 / (C * A ^ n₁) * (s ^ (m₁ - n * n₁) * Real.exp (c / s)) := by
  unfold smdeConstrained
  rw [Real.exp_neg, one_div, mul_inv, inv_inv, ← one_div, inv_smde_norton hA hC hs]
  ring

/-- The damage per dwell under constraint as an integral over the stresses passed through. -/
theorem nortonConstrainedDamage_stress_integral {E A n Z σ₀ T C n₁ m₁ c : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (hC : 0 < C) :
    nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ c =
      Z / (E * C * A ^ n₁) *
        ∫ s in (nortonRelax E A n Z σ₀ T)..σ₀, s ^ (m₁ - n * n₁) * Real.exp (c / s) := by
  have hprop := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hdw := nortonRelax_isDwell (T := T) hE hA hn hZ hσ₀
  have hσT : 0 < nortonRelax E A n Z σ₀ T := nortonRelax_pos hE hA hn hZ hσ₀ hT
  have hle : nortonRelax E A n Z σ₀ T ≤ σ₀ := nortonRelax_le_start hE hA hn hZ hσ₀ hT
  have heq : EqOn (fun s => 1 / smdeConstrained C n₁ m₁ c (norton A n s) s)
      (fun s => 1 / (C * A ^ n₁) * (s ^ (m₁ - n * n₁) * Real.exp (c / s)))
      (Icc (nortonRelax E A n Z σ₀ T) σ₀) :=
    fun s hs => inv_smdeConstrained_norton hA hC (hσT.trans_le hs.1)
  have hcont : ContinuousOn (fun s => 1 / smdeConstrained C n₁ m₁ c (norton A n s) s)
      (Icc (nortonRelax E A n Z σ₀ T) σ₀) := by
    refine ContinuousOn.congr ?_ heq
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · intro s hs
      exact (Real.continuousAt_rpow_const s _
        (Or.inl (hσT.trans_le hs.1).ne')).continuousWithinAt
    · exact Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div continuousOn_id (fun s hs => (hσT.trans_le hs.1).ne'))
  unfold nortonConstrainedDamage
  rw [dwellDamage_eq_stress_integral hE hZ hprop.1 hprop.2.2 hprop.2.1 hσ₀.le hT hdw hcont]
  rw [intervalIntegral.integral_congr
    (g := fun s => 1 / (C * A ^ n₁) * (s ^ (m₁ - n * n₁) * Real.exp (c / s)))
    (by rw [uIcc_of_le hle]; exact heq)]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Scaling the constrained stress integral to the unit interval:
`∫ₐᵇ s^r·exp(c/s) ds = b^(r+1)·exp(c/b)·∫_{a/b}^1 t^r·exp((c/b)·(1/t − 1)) dt`. -/
theorem integral_rpow_exp_scale (r c : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, s ^ r * Real.exp (c / s)
      = b ^ (r + 1) * Real.exp (c / b) *
        ∫ t in (a / b)..1, t ^ r * Real.exp (c / b * (1 / t - 1)) := by
  have hb : 0 < b := ha.trans_le hab
  have hx : 0 < a / b := div_pos ha hb
  have hx1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  have hcongr : ∫ t in (a / b)..1, (fun s : ℝ => s ^ r * Real.exp (c / s)) (b * t)
      = ∫ t in (a / b)..1,
          b ^ r * Real.exp (c / b) * (t ^ r * Real.exp (c / b * (1 / t - 1))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx1] at ht
    have ht0 : 0 < t := hx.trans_le ht.1
    have hexp : Real.exp (c / (b * t)) = Real.exp (c / b) * Real.exp (c / b * (1 / t - 1)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    simp only
    rw [Real.mul_rpow hb.le ht0.le, hexp]
    ring
  have hsub := intervalIntegral.integral_comp_mul_left (a := a / b) (b := 1)
    (fun s : ℝ => s ^ r * Real.exp (c / s)) hb.ne'
  have hba : b * (a / b) = a := by field_simp
  rw [hcongr, intervalIntegral.integral_const_mul, mul_one, hba, smul_eq_mul] at hsub
  rw [Real.rpow_add_one hb.ne']
  have hback : ∫ s in a..b, s ^ r * Real.exp (c / s)
      = b * (b⁻¹ * ∫ s in a..b, s ^ r * Real.exp (c / s)) := by field_simp
  rw [hback, ← hsub]
  ring

/-- The factor in front of the unit-interval integral of `F9`, written with the reference
damage: `Z/(E·C·A^n₁)·σ₀^(m₁−n·n₁+1) = dwellRefDamage · ((x^(1−n) − 1)/(n−1))^(−n₁)` at the
relaxation ratio `x = σ(T)/σ₀`. -/
theorem masterCurve_prefactor {E A n Z σ₀ T C n₁ m₁ : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hC : 0 < C) :
    Z / (E * C * A ^ n₁) * σ₀ ^ (m₁ - n * n₁ + 1) =
      dwellRefDamage E Z σ₀ T C n₁ m₁ *
        (((nortonRelax E A n Z σ₀ T / σ₀) ^ (1 - n) - 1) / (n - 1)) ^ (-n₁) := by
  have hn1 : n - 1 ≠ 0 := by
    intro h
    linarith
  have hB : ((nortonRelax E A n Z σ₀ T / σ₀) ^ (1 - n) - 1) / (n - 1)
      = E / Z * σ₀ ^ (n - 1) * A * T := by
    rw [relaxRatio_rpow hE hA hn hZ hσ₀ hT.le]
    unfold clockRate
    field_simp
    ring
  have hBpos : 0 < E / Z * σ₀ ^ (n - 1) * A * T := by
    have := Real.rpow_pos_of_pos hσ₀ (n - 1)
    positivity
  have hRpos : 0 < Z * σ₀ / (E * T) := by positivity
  have hRB : (Z * σ₀ / (E * T)) ^ n₁ * (E / Z * σ₀ ^ (n - 1) * A * T) ^ n₁
      = A ^ n₁ * σ₀ ^ (n * n₁) := by
    rw [← Real.mul_rpow hRpos.le hBpos.le]
    have hprod : Z * σ₀ / (E * T) * (E / Z * σ₀ ^ (n - 1) * A * T) = A * σ₀ ^ n := by
      have hsplit : σ₀ ^ n = σ₀ ^ (n - 1) * σ₀ := by
        rw [← Real.rpow_add_one hσ₀.ne' (n - 1)]
        congr 1
        ring
      rw [hsplit]
      field_simp
    rw [hprod, Real.mul_rpow hA.le (Real.rpow_nonneg hσ₀.le n), ← Real.rpow_mul hσ₀.le]
  have hneg : (E / Z * σ₀ ^ (n - 1) * A * T) ^ (-n₁)
      = ((E / Z * σ₀ ^ (n - 1) * A * T) ^ n₁)⁻¹ := Real.rpow_neg hBpos.le _
  have hm : σ₀ ^ (-m₁) = (σ₀ ^ m₁)⁻¹ := Real.rpow_neg hσ₀.le _
  have hpow : σ₀ ^ (m₁ - n * n₁ + 1) = σ₀ ^ m₁ / σ₀ ^ (n * n₁) * σ₀ := by
    rw [Real.rpow_add_one hσ₀.ne', Real.rpow_sub hσ₀]
  have h1 : 0 < A ^ n₁ := Real.rpow_pos_of_pos hA _
  have h2 : 0 < σ₀ ^ (n * n₁) := Real.rpow_pos_of_pos hσ₀ _
  have h3 : 0 < σ₀ ^ m₁ := Real.rpow_pos_of_pos hσ₀ _
  have h4 : 0 < (Z * σ₀ / (E * T)) ^ n₁ := Real.rpow_pos_of_pos hRpos _
  have h5 : 0 < (E / Z * σ₀ ^ (n - 1) * A * T) ^ n₁ := Real.rpow_pos_of_pos hBpos _
  have hA' : A ^ n₁ = (Z * σ₀ / (E * T)) ^ n₁ * (E / Z * σ₀ ^ (n - 1) * A * T) ^ n₁
      / σ₀ ^ (n * n₁) := by
    rw [hRB]
    field_simp
  unfold dwellRefDamage smde
  rw [hB, hneg, hm, hpow, hA']
  field_simp

/-- **H4 (master curve under constraint).** With a mean stress that does not relax, the damage
of a dwell is still a reference damage, which contains no creep law, times a function of the
relaxation ratio `σ(T)/σ₀`. That function now also depends on the constraint `a = c/σ₀`.
For `c = 0` this is `F9`. -/
theorem nortonConstrainedDamage_eq_masterCurve {E A n Z σ₀ T C n₁ m₁ c : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hC : 0 < C) :
    nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ c =
      dwellRefDamageConstrained E Z σ₀ T C n₁ m₁ c *
        masterCurveConstrained n n₁ m₁ (c / σ₀) (nortonRelax E A n Z σ₀ T / σ₀) := by
  have hσT : 0 < nortonRelax E A n Z σ₀ T := nortonRelax_pos hE hA hn hZ hσ₀ hT.le
  have hle : nortonRelax E A n Z σ₀ T ≤ σ₀ := nortonRelax_le_start hE hA hn hZ hσ₀ hT.le
  have hpre := masterCurve_prefactor (C := C) (n₁ := n₁) (m₁ := m₁) hE hA hn hZ hσ₀ hT hC
  have href : dwellRefDamageConstrained E Z σ₀ T C n₁ m₁ c
      = dwellRefDamage E Z σ₀ T C n₁ m₁ * Real.exp (c / σ₀) := by
    unfold dwellRefDamageConstrained dwellRefDamage smdeConstrained
    rw [Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul]
  rw [nortonConstrainedDamage_stress_integral hE hA hn hZ hσ₀ hT.le hC,
    integral_rpow_exp_scale (m₁ - n * n₁) c hσT hle, href]
  unfold masterCurveConstrained
  calc Z / (E * C * A ^ n₁) * (σ₀ ^ (m₁ - n * n₁ + 1) * Real.exp (c / σ₀) *
        ∫ t in (nortonRelax E A n Z σ₀ T / σ₀)..1,
          t ^ (m₁ - n * n₁) * Real.exp (c / σ₀ * (1 / t - 1)))
      = Z / (E * C * A ^ n₁) * σ₀ ^ (m₁ - n * n₁ + 1) * (Real.exp (c / σ₀) *
        ∫ t in (nortonRelax E A n Z σ₀ T / σ₀)..1,
          t ^ (m₁ - n * n₁) * Real.exp (c / σ₀ * (1 / t - 1))) := by ring
    _ = _ := by
      rw [hpre]
      ring

/-- **H4a (no constraint).** Without a held mean stress the master curve of `H4` is that of
`F9`. -/
theorem masterCurveConstrained_zero (n n₁ m₁ x : ℝ) :
    masterCurveConstrained n n₁ m₁ 0 x = masterCurve n n₁ m₁ x := by
  simp [masterCurveConstrained, masterCurve]

/-! ### Where the ductility under constraint comes from -/

/-- The von Mises equivalent stress of three principal stresses. -/
noncomputable def vonMises (s₁ s₂ s₃ : ℝ) : ℝ :=
  Real.sqrt (((s₁ - s₂) ^ 2 + (s₂ - s₃) ^ 2 + (s₃ - s₁) ^ 2) / 2)

/-- A multiaxial ductility factor of exponential form, of the three principal stresses:
`exp[α·(1 − σ₁/σ) + β·(1/2 − 3·σ_m/(2σ))]` with `σ₁` the largest principal stress, `σ_m` the
mean stress and `σ` the equivalent stress. It is 1 in uniaxial tension. `α = 0` gives the form
of Rice and Tracey. -/
noncomputable def multiaxialFactor (α β s₁ s₂ s₃ : ℝ) : ℝ :=
  Real.exp (α * (1 - max s₁ (max s₂ s₃) / vonMises s₁ s₂ s₃)
    + β * (1 / 2 - 3 * ((s₁ + s₂ + s₃) / 3) / (2 * vonMises s₁ s₂ s₃)))

/-- **H5 (the ductility of a dwell with a held mean stress).** Let the deviatoric stress keep its
direction as it relaxes: the principal stresses are `σ·dᵢ + σ_m`, where `d` is deviatoric and
has unit equivalent stress. Let the mean stress be `σ_m = g·σ + σ_h`, with `σ_h` held. Then `σ`
is the equivalent stress, and the ductility `C·ε̇^n₁·σ^(−m₁)` times the multiaxial factor is
`smdeConstrained` with `c = (α + 3β/2)·σ_h`: everything else in the factor is a constant and
joins `C`. -/
theorem smde_mul_multiaxialFactor {C n₁ m₁ α β g σh σ rate d₁ d₂ d₃ : ℝ} (hσ : 0 < σ)
    (hdev : d₁ + d₂ + d₃ = 0) (hunit : vonMises d₁ d₂ d₃ = 1) :
    vonMises (σ * d₁ + (g * σ + σh)) (σ * d₂ + (g * σ + σh)) (σ * d₃ + (g * σ + σh)) = σ ∧
      smde C n₁ m₁ rate σ *
          multiaxialFactor α β (σ * d₁ + (g * σ + σh)) (σ * d₂ + (g * σ + σh))
            (σ * d₃ + (g * σ + σh))
        = smdeConstrained
            (C * Real.exp (α * (1 - max d₁ (max d₂ d₃) - g) + β * (1 / 2 - 3 * g / 2)))
            n₁ m₁ ((α + 3 * β / 2) * σh) rate σ := by
  have hvm : vonMises (σ * d₁ + (g * σ + σh)) (σ * d₂ + (g * σ + σh)) (σ * d₃ + (g * σ + σh))
      = σ := by
    have h1 : ((σ * d₁ + (g * σ + σh) - (σ * d₂ + (g * σ + σh))) ^ 2
          + (σ * d₂ + (g * σ + σh) - (σ * d₃ + (g * σ + σh))) ^ 2
          + (σ * d₃ + (g * σ + σh) - (σ * d₁ + (g * σ + σh))) ^ 2) / 2
        = σ ^ 2 * (((d₁ - d₂) ^ 2 + (d₂ - d₃) ^ 2 + (d₃ - d₁) ^ 2) / 2) := by ring
    unfold vonMises at hunit ⊢
    rw [h1, Real.sqrt_mul (sq_nonneg σ), hunit, Real.sqrt_sq hσ.le, mul_one]
  refine ⟨hvm, ?_⟩
  have hmax : max (σ * d₁ + (g * σ + σh)) (max (σ * d₂ + (g * σ + σh)) (σ * d₃ + (g * σ + σh)))
      = σ * max d₁ (max d₂ d₃) + (g * σ + σh) := by
    rw [max_add_add_right, max_add_add_right, mul_max_of_nonneg _ _ hσ.le,
      mul_max_of_nonneg _ _ hσ.le]
  unfold multiaxialFactor smdeConstrained
  rw [hvm, hmax, show smde (C * Real.exp (α * (1 - max d₁ (max d₂ d₃) - g)
      + β * (1 / 2 - 3 * g / 2))) n₁ m₁ rate σ = smde C n₁ m₁ rate σ
        * Real.exp (α * (1 - max d₁ (max d₂ d₃) - g) + β * (1 / 2 - 3 * g / 2)) by
      unfold smde
      ring, mul_assoc, ← Real.exp_add]
  congr 2
  rw [show (σ * d₁ + (g * σ + σh) + (σ * d₂ + (g * σ + σh)) + (σ * d₃ + (g * σ + σh))) / 3
    = σ * (d₁ + d₂ + d₃) / 3 + (g * σ + σh) by ring, hdev]
  field_simp
  ring

end Part1
