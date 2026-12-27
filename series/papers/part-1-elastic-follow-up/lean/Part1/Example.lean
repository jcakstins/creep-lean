module

public import Part1.Existence
public import Part1.HardeningPrimaryLoadGeneral
public import Part1.HardeningPrimaryLoadLimit
public import Part1.ScatterShelves

/-!
# Examples that meet the conditions of the theorems

A theorem whose conditions contradict each other says nothing. Here every theorem of this part that
has conditions on a function is applied to a dwell that is written out in full, so its conditions
can be met together. The modulus is 1 throughout.

* `square`: Norton creep with the exponent 2 from the stress 1. The stress is `1/R(t)`, where `R`
  starts at 1 and grows at the rate `k/Z(t)`. In `varying` the follow-up factor rises from 1
  towards 2 as `2/(1 + exp(−t))`.
* `settling`: creep rates proportional to stress, with a primary load. The stress falls from
  `S + d` towards `S` as `S + d·exp(−k·t/Z)`.
* `restarted`: primary creep that is restarted at every dwell, with the rate `σ³/ε`, which is
  infinite at the start. The creep strain is `√(2t)/(1 + √(2t)/Z)`.
* `both`: primary load and strain hardening, with the rate `σ²/ε`, from the stress 2 towards 1.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part1.Example

/-! ## Norton creep with the exponent 2 -/

theorem norton_two {k s : ℝ} (hs : 0 ≤ s) : norton k 2 s = k * s ^ 2 := by
  rw [norton_of_nonneg hs, Real.rpow_two]

theorem norton_scaled (k n : ℝ) : (fun s => k * norton 1 n s) = norton k n := by
  funext s
  unfold norton
  split_ifs <;> ring

/-- `A5` for the exponent 2. -/
theorem two_law {k : ℝ} (hk : 0 ≤ k) :
    Monotone (norton k 2) ∧ Continuous (norton k 2) ∧ norton k 2 0 = 0 :=
  norton_properties hk two_pos

/-- **A dwell with the exponent 2.** The stress is `1/R(t)`, with `R(0) = 1` and `dR/dt = k/Z`. -/
theorem square {k : ℝ} {Z R : ℝ → ℝ} (h0 : R 0 = 1) (hR : ∀ t, 0 ≤ t → HasDerivAt R (k / Z t) t)
    (hp : ∀ t, 0 ≤ t → 0 < R t) (T : ℝ) : IsDwell 1 Z (norton k 2) 1 T fun t => (R t)⁻¹ :=
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => (R t)⁻¹) (-(1 / Z t) * norton k 2 (R t)⁻¹) t :=
    fun t ht => ((hR t ht).inv (hp t ht).ne').congr_deriv (by
      rw [norton_two (inv_nonneg.2 (hp t ht).le)]
      ring)
  ⟨by simp [h0], fun t ht => (hd t ht.1).continuousAt.continuousWithinAt,
    fun t ht => (hd t ht.1).hasDerivWithinAt⟩

/-- **A constant follow-up factor**: the stress is `1/(1 + k·t/Z)`. -/
theorem steady {k Z : ℝ} (hk : 0 ≤ k) (hZ : 0 < Z) (T : ℝ) :
    IsDwell 1 (fun _ => Z) (norton k 2) 1 T fun t => (1 + k / Z * t)⁻¹ :=
  square (by simp) (fun t _ => (((hasDerivAt_id t).const_mul (k / Z)).const_add 1).congr_deriv
    (mul_one _)) (fun t ht => show 0 < 1 + k / Z * t by positivity) T

/-- The follow-up factor of `varying`. -/
noncomputable def rising (t : ℝ) : ℝ := 2 / (1 + Real.exp (-t))

theorem rising_bounds {t : ℝ} (ht : 0 ≤ t) : 1 ≤ rising t ∧ rising t ≤ 2 := by
  have h1 := Real.exp_pos (-t)
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold rising
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

/-- **A follow-up factor that rises from 1 towards 2.** -/
theorem varying (T : ℝ) :
    IsDwell 1 rising (norton 1 2) 1 T fun t => (1 + (1 + t - Real.exp (-t)) / 2)⁻¹ := by
  refine square (by simp) (fun t _ => ?_) (fun t ht => ?_) T
  · refine ((((hasDerivAt_id t).const_add 1).sub (hasDerivAt_neg t).exp).div_const 2 |>.const_add 1
      ).congr_deriv ?_
    unfold rising
    simp
  · have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith

theorem one_law : Monotone (norton 1 2) ∧ Continuous (norton 1 2) ∧ norton 1 2 0 = 0 :=
  two_law zero_le_one

theorem rising_pos {T : ℝ} : ∀ t ∈ Ico 0 T, 0 < rising t := fun _ ht =>
  one_pos.trans_le (rising_bounds ht.1).1

/-- `A1` and `A4`: the closed form of Norton relaxation is `1/(1 + t)` here, for there is only one
history. -/
theorem closed_form {t : ℝ} (ht : 0 ≤ t) : nortonRelax 1 1 2 1 1 t = (1 + 1 / 1 * t)⁻¹ :=
  dwell_unique one_pos (fun _ _ => one_pos) one_law.1
    (nortonRelax_isDwell one_pos one_pos one_lt_two one_pos one_pos) (steady zero_le_one one_pos t)
    ⟨ht, le_rfl⟩

/-- `A2` for `varying`. -/
theorem bounds_apply (T : ℝ) :
    (∀ t ∈ Icc 0 T, 0 ≤ (1 + (1 + t - Real.exp (-t)) / 2)⁻¹ ∧
      (1 + (1 + t - Real.exp (-t)) / 2)⁻¹ ≤ 1) ∧
      AntitoneOn (fun t => (1 + (1 + t - Real.exp (-t)) / 2)⁻¹) (Icc 0 T) :=
  dwell_bounds one_pos rising_pos one_law.1 one_law.2.2 zero_le_one (varying T)

/-- `A7` for the follow-up factor `rising` and the start stress 3. -/
theorem exists_applies (T : ℝ) (hT : 0 ≤ T) : ∃ σ, IsDwell 1 rising (norton 1 2) 3 T σ := by
  have h := norton_exists_dwell (A := 1) (n := 2) one_pos zero_le_one one_le_two hT
  refine exists_dwell one_pos hT (fun t ht => one_pos.trans_le (rising_bounds ht.1).1) ?_ one_law.1
    h.1.locallyLipschitzOn one_law.2.2 (by norm_num)
  unfold rising
  exact (continuous_const.div (by fun_prop) fun t => by positivity).continuousOn

/-- `A7a` for a primary load at 2/3 of the start stress. -/
theorem exists_floor_applies (T : ℝ) (hT : 0 ≤ T) :
    ∃ σ, IsFloorDwell 1 2 (norton 1 2) 2 3 T σ :=
  (norton_exists_dwell one_pos zero_le_one one_le_two hT).2.2 2 2 3 two_pos (by norm_num)

/-- `A3`: half of the start stress is gone after the time 1, so the creep strain is 1/2. -/
theorem creepStrain_applies : creepStrain (norton 1 2) (fun t => (1 + 1 / 1 * t)⁻¹) 1 = 1 / 2 := by
  rw [creepStrain_eq one_pos one_pos one_law.2.1 (steady zero_le_one one_pos 1) 1
    ⟨zero_le_one, le_rfl⟩]
  norm_num

/-- The integral of `1/(1 + k·t)` over the time 1. -/
theorem integral_hyperbola {k : ℝ} (hk : 0 < k) :
    ∫ t in (0 : ℝ)..1, (1 + k * t)⁻¹ = Real.log (1 + k) / k := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.log (1 + k * t) / k) (1 + k * t)⁻¹ t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : 0 < 1 + k * t := by
      have := mul_nonneg hk.le ht.1
      linarith
    refine ((((hasDerivAt_id t).const_mul k).const_add 1).log h1.ne').div_const k |>.congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    have := mul_nonneg hk.le ht.1
    linarith

theorem square_rises : MonotoneOn (fun s : ℝ => s) (Icc 0 1) := fun _ _ _ _ h => h

/-- `C1`: the dwell with the rising factor lies between those with the factors 1 and 2. -/
theorem sandwich_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    (1 + 1 / 1 * t)⁻¹ ≤ (1 + (1 + t - Real.exp (-t)) / 2)⁻¹ ∧
      (1 + (1 + t - Real.exp (-t)) / 2)⁻¹ ≤ (1 + 1 / 2 * t)⁻¹ :=
  stress_sandwich one_pos one_pos (fun _ ht => rising_bounds ht.1) one_law.1 one_law.2.2 zero_le_one
    (varying T) (steady zero_le_one one_pos T) (steady zero_le_one two_pos T)

/-- `C2` and `B5`: the mean stress over the time 1 lies between `log 2` and `2·log(3/2)`, and below
the start stress. -/
theorem mean_applies : Real.log 2 ≤ ∫ t in (0 : ℝ)..1, (1 + (1 + t - Real.exp (-t)) / 2)⁻¹ ∧
    ∫ t in (0 : ℝ)..1, (1 + (1 + t - Real.exp (-t)) / 2)⁻¹ ≤ 2 * Real.log (3 / 2) ∧
    ∫ t in (0 : ℝ)..1, (1 + (1 + t - Real.exp (-t)) / 2)⁻¹ ≤ 1 * 1 := by
  have h := integral_sandwich one_pos one_pos (fun _ ht => rising_bounds ht.1) one_law.1
    one_law.2.2 zero_le_one zero_le_one square_rises (varying 1) (steady zero_le_one one_pos 1)
    (steady zero_le_one two_pos 1)
  rw [integral_hyperbola (by norm_num), integral_hyperbola (by norm_num)] at h
  refine ⟨le_of_eq_of_le ?_ h.1, h.2.trans_eq ?_, integral_le_no_relaxation one_pos rising_pos
    one_law.1 one_law.2.2 zero_le_one zero_le_one square_rises (varying 1)⟩
  · norm_num
  · norm_num
    ring

/-- `B1` and `B3`: with the factor 2 in place of 1 the creep strain rises from 1/2 to 2/3. -/
theorem follow_up_applies :
    creepStrain (norton 1 2) (fun t => (1 + 1 / 1 * t)⁻¹) 1 ≤
      creepStrain (norton 1 2) (fun t => (1 + 1 / 2 * t)⁻¹) 1 ∧
    creepStrain (norton 1 2) (fun t => (1 + 1 / 2 * t)⁻¹) 1 = 2 / 3 := by
  refine ⟨creepStrain_mono_Z one_pos one_pos one_le_two one_law.1 one_law.2.2 zero_le_one
    zero_le_one (steady zero_le_one one_pos 1) (steady zero_le_one two_pos 1), ?_⟩
  rw [creepStrain_eq one_pos two_pos one_law.2.1 (steady zero_le_one two_pos 1) 1
    ⟨zero_le_one, le_rfl⟩]
  norm_num

/-- `B4` and `E5`: the damage per dwell with a ductility that is the root of the creep rate, held
between 1/10 and 10. -/
theorem damage_applies :
    dwellDamage (smdeShelved 1 (1 / 2) 0 (1 / 10) 10) (norton 1 2) (fun t => (1 + 1 / 1 * t)⁻¹) 1 ≤
      dwellDamage (smdeShelved 1 (1 / 2) 0 (1 / 10) 10) (norton 1 2)
        (fun t => (1 + 1 / 2 * t)⁻¹) 1 :=
  dwellDamage_mono_Z one_pos one_pos one_le_two one_law.1 one_law.2.2 zero_le_one zero_le_one
    ((smdeShelved_damageRate_monotone one_pos two_pos one_pos (by norm_num) (by norm_num)).mono
      fun _ h => h.1) (steady zero_le_one one_pos 1) (steady zero_le_one two_pos 1)

/-- `E8`: the ductility of the form quoted from R5 gives a damage rate that rises with stress. -/
theorem r5_applies :
    MonotoneOn (damageRate (smdeR5 1 (1 / 2) 0 (1 / 10) 1 1) (norton 1 2)) (Ici 0) :=
  smdeR5_damageRate_monotone one_pos two_pos one_pos (by norm_num) one_pos zero_le_one (by norm_num)

/-- `E5d`: a ductility `1/(1 + σ)`, which falls with stress. -/
theorem falling_ductility :
    MonotoneOn (damageRate (fun _ s => (1 + s)⁻¹) (norton 1 2)) (Ici 0) :=
  damageRate_stressOnly_monotoneOn (one_law.1.monotoneOn _) (fun s hs => one_law.2.2 ▸ one_law.1 hs)
    (fun s hs _ _ h => inv_anti₀ (by linarith [mem_Ici.1 hs]) (by linarith))
    fun s hs => inv_pos.2 (by linarith [mem_Ici.1 hs])

theorem falling_continuous (a : ℝ) :
    ContinuousOn (fun s : ℝ => 1 / (fun (_ : ℝ) s => (1 + s)⁻¹) (norton 1 2 s) s) (Icc a 1) := by
  simp only [one_div, inv_inv]
  fun_prop

theorem integral_one_add (a : ℝ) :
    ∫ s in a..1, 1 / (1 + s)⁻¹ = 3 / 2 - (a + a ^ 2 / 2) := by
  simp only [one_div, inv_inv]
  rw [intervalIntegral.integral_add (f := fun _ => 1) (g := fun s => s) (by simp)
    (continuous_id.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]
  ring

/-- `E1`: the damage per dwell is the integral of `1 + σ` over the stresses from 1/2 to 1. -/
theorem range_applies :
    dwellDamage (fun _ s => (1 + s)⁻¹) (norton 1 2) (fun t => (1 + 1 / 1 * t)⁻¹) 1 = 7 / 8 := by
  rw [dwellDamage_eq_stress_integral one_pos one_pos one_law.1 one_law.2.2 one_law.2.1 zero_le_one
    zero_le_one (steady zero_le_one one_pos 1) (falling_continuous _), integral_one_add]
  norm_num

/-- `E11`: per unit of the follow-up factor the damage falls from 7/8 to 11/18. -/
theorem proportion_applies :
    dwellDamage (fun _ s => (1 + s)⁻¹) (norton 1 2) (fun t => (1 + 1 / 2 * t)⁻¹) 1 / 2 ≤ 7 / 8 := by
  have h := dwellDamage_div_Z_antitone (εf := fun _ s => (1 + s)⁻¹) one_pos one_pos one_le_two
    one_law.1 one_law.2.2 one_law.2.1 zero_le_one zero_le_one (steady zero_le_one one_pos 1)
    (steady zero_le_one two_pos 1) (falling_continuous _) fun s hs => by
      have h1 : (0 : ℝ) ≤ s := le_trans (by norm_num) hs.1
      positivity
  rwa [range_applies, div_one] at h

/-- `E12`: a ductility that equals the creep rate, but is never below 1/10. -/
theorem shelf_applies :
    dwellDamage (fun r _ => max (1 / 10) r) (norton 1 2) (fun t => (1 + 1 / 1 * t)⁻¹) 1 ≤ 10 :=
  (dwellDamage_le_of_shelf one_pos one_pos one_law.1 one_law.2.2 one_law.2.1 zero_le_one zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 10) (steady zero_le_one one_pos 1)
    fun _ _ => le_max_left _ _).trans_eq (by norm_num)

/-- `E7`: a cycle of two dwells with the factors 1 and 2 is bounded by two dwells with the
factor 2. -/
theorem cycle_applies : Real.log 2 + 2 * Real.log (3 / 2) ≤ 2 * (2 * Real.log (3 / 2)) := by
  have h := bounding_cycle (N := 2) (Z := ![1, 2]) (σ₀ := ![1, 1]) (T := ![1, 1])
    (σ := ![fun t => (1 + 1 / 1 * t)⁻¹, fun t => (1 + 1 / 2 * t)⁻¹]) one_pos one_law.1 one_law.2.2
    square_rises (fun _ hx => hx.1) (by norm_num [Fin.forall_fin_two])
    (by norm_num [Fin.forall_fin_two]) (by norm_num [Fin.forall_fin_two])
    (Fin.forall_fin_two.2 ⟨steady zero_le_one one_pos 1, steady zero_le_one two_pos 1⟩)
    (steady zero_le_one two_pos 1)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [integral_hyperbola (by norm_num), integral_hyperbola (by norm_num)] at h
  norm_num at h ⊢
  linarith

/-! ## A creep law that is multiplied by a factor -/

theorem scaled {k : ℝ} (hk : 0 ≤ k) (T : ℝ) :
    IsDwell 1 (fun _ => 1) (fun s => k * norton 1 2 s) 1 T fun t => (1 + k / 1 * t)⁻¹ := by
  rw [norton_scaled]
  exact steady hk one_pos T

/-- `F6a`: twice the creep rate runs through the same stresses in half the time. -/
theorem clock_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    (1 + 1 / 1 * t)⁻¹ = (1 + 2 / 1 * (1 * t / 2))⁻¹ :=
  scaled_law_history one_pos one_pos one_law.1 one_pos one_le_two (scaled zero_le_one T)
    (scaled zero_le_two T)

/-- `F6` and `F7`: with the ductility `1/(1 + σ)`, twice the creep rate raises the damage. -/
theorem faster_applies :
    dwellDamage (fun _ s => (1 + s)⁻¹) (fun s => 1 * norton 1 2 s) (fun t => (1 + 1 / 1 * t)⁻¹) 1 ≤
      dwellDamage (fun _ s => (1 + s)⁻¹) (fun s => 2 * norton 1 2 s)
        (fun t => (1 + 2 / 1 * t)⁻¹) 1 :=
  dwellDamage_mono_creepRate_of_stressOnly one_pos one_pos one_law.1 one_law.2.2 zero_le_one
    zero_le_one one_pos one_le_two
    (fun s hs _ _ h => inv_anti₀ (by linarith [hs.1]) (by linarith))
    (fun s hs => inv_pos.2 (by linarith [hs.1])) (scaled zero_le_one 1) (scaled zero_le_two 1)

/-- `F16a`: the law with twice the creep rate has the lower stress, and over the time 1 the mean
stress `log(3)/2` against `log 2`. -/
theorem slower_applies : Real.log 3 / 2 ≤ Real.log 2 := by
  have h := (integral_mono_of_slower_law one_pos one_pos (two_law zero_le_two).1
    (two_law zero_le_two).2.2 one_law.1 one_law.2.2 zero_le_one zero_le_one
    (fun t ht => by
      have h1 : (0 : ℝ) ≤ (1 + 1 / 1 * t)⁻¹ := by
        have := ht.1
        positivity
      rw [norton_two h1, norton_two h1]
      nlinarith [sq_nonneg (1 + 1 / 1 * t)⁻¹]) square_rises
    (steady zero_le_two one_pos 1) (steady zero_le_one one_pos 1)).2
  rw [integral_hyperbola (by norm_num), integral_hyperbola (by norm_num)] at h
  norm_num at h
  exact h

/-! ## Creep rates proportional to stress, with a primary load -/

theorem norton_one (k s : ℝ) : norton k 1 s = k * s := by
  unfold norton
  split_ifs <;> simp

theorem line : Monotone (norton 1 1) ∧ Continuous (norton 1 1) ∧ norton 1 1 0 = 0 :=
  norton_properties zero_le_one one_pos

/-- **Relaxation towards a primary load**: the stress falls from `S + d` towards `S`. -/
theorem settling (k Z S d T : ℝ) : IsFloorDwell 1 Z (norton k 1) S (S + d) T
    fun t => S + d * Real.exp (-(k / Z * t)) := by
  have hd : ∀ t, HasDerivAt (fun t => S + d * Real.exp (-(k / Z * t)))
      (-(1 / Z) * (norton k 1 (S + d * Real.exp (-(k / Z * t))) - norton k 1 S)) t := fun t =>
    ((((hasDerivAt_id t).const_mul (k / Z)).neg.exp.const_mul d).const_add S).congr_deriv (by
      rw [norton_one, norton_one]
      simp only [id, Pi.neg_apply]
      ring)
  exact ⟨by simp, fun t _ => (hd t).continuousAt.continuousWithinAt,
    fun t _ => (hd t).hasDerivWithinAt⟩

/-- **The same creep law without a primary load**: the stress falls from 2 towards 0. -/
theorem fading (T : ℝ) :
    IsDwell 1 (fun _ => 1) (norton 1 1) 2 T fun t => 2 * Real.exp (-(1 / 1 * t)) := by
  have h := settling 1 1 0 2 T
  simp only [IsFloorDwell, line.2.2, sub_zero, zero_add] at h
  exact h

theorem settling_two (T : ℝ) :
    IsFloorDwell 1 1 (norton 1 1) 1 2 T fun t => 1 + 1 * Real.exp (-(1 / 1 * t)) := by
  convert settling 1 1 1 1 T using 1
  norm_num

/-- The same dwell with the follow-up factor 2. -/
theorem settling_slow (T : ℝ) :
    IsFloorDwell 1 2 (norton 1 1) 1 2 T fun t => 1 + 1 * Real.exp (-(1 / 2 * t)) := by
  convert settling 1 2 1 1 T using 1
  norm_num

/-- `D1`. -/
theorem floor_applies (T : ℝ) :
    (∀ t ∈ Icc 0 T, 1 ≤ 1 + 1 * Real.exp (-(1 / 1 * t)) ∧ 1 + 1 * Real.exp (-(1 / 1 * t)) ≤ 2) ∧
      AntitoneOn (fun t => 1 + 1 * Real.exp (-(1 / 1 * t))) (Icc 0 T) :=
  floor_bounds one_pos one_pos line.1 one_le_two (settling_two T)

/-- `D3`: a long dwell settles at the stress of the primary load. -/
theorem long_applies : Tendsto (fun t => 1 + 1 * Real.exp (-(1 / 1 * t))) atTop (𝓝 1) :=
  floor_tendsto one_pos one_pos (norton_strictMono one_pos one_pos) one_le_two settling_two

/-- `D2`: the stress is above that of the older rule, which holds the relaxation without a primary
load at the primary-load stress. -/
theorem clip_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    max (2 * Real.exp (-(1 / 1 * t))) 1 ≤ 1 + 1 * Real.exp (-(1 / 1 * t)) :=
  floor_dominates_clip one_pos one_pos line.1 line.2.2 zero_le_one one_le_two (settling_two T)
    (fading T)

/-- `D2b`: so is its mean over the time 1. -/
theorem clip_integral_applies : ∫ t in (0 : ℝ)..1, max (2 * Real.exp (-(1 / 1 * t))) 1 ≤
    ∫ t in (0 : ℝ)..1, (1 + 1 * Real.exp (-(1 / 1 * t))) :=
  floor_integral_dominates_clip one_pos one_pos line.1 line.2.2 zero_le_one one_le_two zero_le_one
    (h := fun s => s) (fun _ _ _ _ h => h) (settling_two 1) (fading 1)

/-- `D4`: the primary load adds the creep strain 1 in the time 1. -/
theorem floor_creepStrain_applies :
    creepStrain (norton 1 1) (fun t => 1 + 1 * Real.exp (-(1 / 1 * t))) 1 = 2 - Real.exp (-1) := by
  rw [floor_creepStrain_eq one_pos one_pos line.2.1 (settling_two 1) 1 ⟨zero_le_one, le_rfl⟩,
    norton_one]
  norm_num
  ring

/-- `D4a`: the factor from the whole creep strain is larger than 1 by `1/(1 − e⁻¹)`. -/
theorem convert_applies :
    (2 - Real.exp (-1)) / (1 - Real.exp (-1)) = 1 + 1 / (1 - Real.exp (-1)) := by
  have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h := follow_up_factor_convert one_pos one_pos line.2.1 (settling_two 1) 1
    ⟨zero_le_one, le_rfl⟩ (by norm_num; linarith)
  rw [floor_creepStrain_applies, norton_one] at h
  have h2 : (2 : ℝ) - (1 + 1 * Real.exp (-(1 / 1 * 1))) = 1 - Real.exp (-1) := by
    norm_num
    ring
  rw [h2] at h
  simpa using h

/-- `D5` and `D6`: a larger follow-up factor keeps the stress higher. -/
theorem floor_follow_up_applies (T : ℝ) (hT : 0 ≤ T) :
    (∀ t ∈ Icc 0 T, 1 + 1 * Real.exp (-(1 / 1 * t)) ≤ 1 + 1 * Real.exp (-(1 / 2 * t))) ∧
      ∫ t in (0 : ℝ)..T, (1 + 1 * Real.exp (-(1 / 1 * t))) ≤
        ∫ t in (0 : ℝ)..T, (1 + 1 * Real.exp (-(1 / 2 * t))) :=
  ⟨floor_stress_mono_Zs one_pos one_pos one_le_two line.1 one_le_two (settling_two T)
    (settling_slow T), floor_integral_mono_Zs one_pos one_pos one_le_two line.1 one_le_two hT
      (h := fun s => s) (fun _ _ _ _ h => h) (settling_two T) (settling_slow T)⟩

/-- `D8`: a higher primary load, with the same drop above it, keeps the stress higher. -/
theorem primary_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    1 + 1 * Real.exp (-(1 / 1 * t)) ≤ 3 / 2 + 1 * Real.exp (-(1 / 1 * t)) :=
  floor_stress_mono_primary one_pos one_pos line.1 (by norm_num) one_le_two (by norm_num)
    (settling_two T) (settling 1 1 (3 / 2) 1 T)

/-- `E9` and `D7`: the damage per dwell with the shelved ductility of `damage_applies`. -/
theorem floor_damage_applies :
    dwellDamage (smdeShelved 1 (1 / 2) 0 (1 / 10) 10) (norton 1 1)
        (fun t => 1 + 1 * Real.exp (-(1 / 1 * t))) 1 ≤
      dwellDamage (smdeShelved 1 (1 / 2) 0 (1 / 10) 10) (norton 1 1)
        (fun t => 1 + 1 * Real.exp (-(1 / 2 * t))) 1 :=
  norton_smdeShelved_floor_damage_mono_Z one_pos one_pos one_pos one_pos one_le_two zero_le_one
    one_le_two zero_le_one one_pos (by norm_num) (by norm_num) (settling_two 1) (settling_slow 1)

/-- `E10`: the same with the ductility of the form quoted from R5. -/
theorem floor_r5_applies :
    dwellDamage (smdeR5 1 (1 / 2) 0 (1 / 10) 1 1) (norton 1 1)
        (fun t => 1 + 1 * Real.exp (-(1 / 1 * t))) 1 ≤
      dwellDamage (smdeR5 1 (1 / 2) 0 (1 / 10) 1 1) (norton 1 1)
        (fun t => 1 + 1 * Real.exp (-(1 / 2 * t))) 1 :=
  norton_smdeR5_floor_damage_mono_Z one_pos one_pos one_pos one_pos one_le_two zero_le_one
    one_le_two zero_le_one one_pos (by norm_num) one_pos zero_le_one (by norm_num) (settling_two 1)
    (settling_slow 1)

/-- `F8`: with a primary load too, a faster creep rate raises the damage when the ductility depends
on stress only. -/
theorem floor_faster_applies :
    dwellDamage (fun _ s => (1 + s)⁻¹) (fun s => 1 * norton 1 1 s)
        (fun t => 1 + 1 * Real.exp (-(1 / 1 * t))) 1 ≤
      dwellDamage (fun _ s => (1 + s)⁻¹) (fun s => 2 * norton 1 1 s)
        (fun t => 1 + 1 * Real.exp (-(2 / 1 * t))) 1 := by
  refine floor_dwellDamage_mono_creepRate_of_stressOnly (σss := 1) (σ₀ := 1 + 1) one_pos one_pos
    line.1 (by rw [norton_one]; norm_num) (by norm_num) zero_le_one one_pos one_le_two
    (fun s hs _ _ h => inv_anti₀ (by linarith [hs.1]) (by linarith))
    (fun s hs => inv_pos.2 (by linarith [hs.1])) ?_ ?_
  · rw [norton_scaled]
    exact settling 1 1 1 1 1
  · rw [norton_scaled]
    exact settling 2 1 1 1 1

/-! ## Primary creep that is restarted at every dwell -/

/-- The creep rate `σ³/ε`. -/
noncomputable def cubicRate (s e : ℝ) : ℝ := norton 1 3 s / e ^ (1 : ℝ)

/-- The creep strain of `restarted`. -/
noncomputable def grown (Z t : ℝ) : ℝ := √(2 * t) / (1 + √(2 * t) / Z)

theorem cubicRate_eq {s e : ℝ} (hs : 0 ≤ s) : cubicRate s e = s ^ 3 / e := by
  unfold cubicRate
  rw [norton_of_nonneg hs, one_mul, Real.rpow_one, Real.rpow_ofNat]

theorem grown_pos {Z t : ℝ} (hZ : 0 < Z) (ht : 0 < t) : 0 < grown Z t := by
  unfold grown
  positivity

/-- The stress that is left. -/
theorem grown_stress {Z t : ℝ} (hZ : 0 < Z) : 1 - 1 / Z * grown Z t = (1 + √(2 * t) / Z)⁻¹ := by
  have h1 : 0 < 1 + √(2 * t) / Z := by positivity
  unfold grown
  field_simp
  ring

/-- **Primary creep restarted at the start of the dwell**, with the rate `σ³/ε`. -/
theorem restarted {Z : ℝ} (hZ : 0 < Z) (T : ℝ) : IsSHDwell 1 Z cubicRate 1 0 T (grown Z) := by
  refine ⟨by simp [grown], ?_, fun t ht => grown_pos hZ ht.1, fun t ht => ?_⟩
  · unfold grown
    exact (Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity).continuousOn
  · have h0 : 0 < √(2 * t) := Real.sqrt_pos.2 (by linarith [ht.1])
    have h1 : HasDerivAt (fun t => √(2 * t)) (1 / √(2 * t)) t :=
      (((hasDerivAt_id t).const_mul 2).sqrt (by simpa using ht.1.ne')).congr_deriv (by
        simp only [id]
        field_simp)
    have h2 : 0 < 1 + √(2 * t) / Z := by positivity
    refine ((h1.div ((h1.div_const Z).const_add 1) h2.ne').congr_deriv ?_).hasDerivWithinAt
    rw [grown_stress hZ, cubicRate_eq (by positivity), zero_add, grown]
    generalize √(2 * t) = y at h0 h2 ⊢
    field_simp
    ring

/-- After the time 2 the creep strain is 2/3 with the factor 1, and 1 with the factor 2. -/
theorem grown_two : grown 1 2 = 2 / 3 ∧ grown 2 2 = 1 := by
  have h : √(2 * 2 : ℝ) = 2 := Real.sqrt_mul_self zero_le_two
  constructor <;> norm_num [grown, h]

theorem cubicRate_mono : ∀ e, 0 < e → Monotone fun s => cubicRate s e := fun e he _ _ h =>
  div_le_div_of_nonneg_right ((norton_properties zero_le_one (by norm_num)).1 h)
    (Real.rpow_nonneg he.le _)

theorem cubicRate_zero : ∀ e, (0 : ℝ) < e → cubicRate 0 e = 0 := fun e _ => by
  rw [cubicRate_eq le_rfl]
  simp

theorem cubicRate_anti : ∀ s, 0 ≤ s → AntitoneOn (cubicRate s) (Ioi 0) := fun s hs x hx y _ h => by
  rw [cubicRate_eq hs, cubicRate_eq hs]
  exact div_le_div_of_nonneg_left (by positivity) hx h

/-- `G1` and `G2`: with the follow-up factor 2 in place of 1, more creep strain and more stress. -/
theorem restarted_applies (T : ℝ) : (∀ t ∈ Icc 0 T, grown 1 t ≤ grown 2 t) ∧
    ∀ t ∈ Icc 0 T, 1 - 1 / 1 * grown 1 t ≤ 1 - 1 / 2 * grown 2 t :=
  ⟨sh_strain_mono_Z one_pos one_pos one_le_two zero_le_one cubicRate_mono cubicRate_zero
    cubicRate_anti (restarted one_pos T) (restarted two_pos T),
  sh_stress_mono_Z one_pos one_pos one_le_two zero_le_one cubicRate_mono cubicRate_zero
    cubicRate_anti (restarted one_pos T) (restarted two_pos T)⟩

/-- `G4a`: with the ductility `1/σ` the damage per dwell is 4/9, though the creep rate is infinite
at the start. -/
theorem restarted_strain_applies : ∫ t in (0 : ℝ)..2,
    (1 - 1 / 1 * grown 1 t) * cubicRate (1 - 1 / 1 * grown 1 t) (0 + grown 1 t) = 4 / 9 := by
  rw [sh_damage_eq_strain_integral (g := fun s => s) one_pos one_pos zero_le_one zero_le_two
    cubicRate_mono cubicRate_zero continuousOn_id (restarted one_pos 2), grown_two.1,
    intervalIntegral.integral_sub (by simp) ((by fun_prop : Continuous fun x : ℝ =>
      1 / 1 * x).intervalIntegrable _ _)]
  simp only [div_one, one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]
  norm_num

/-- `G4`: with the follow-up factor 2 this damage is not lower. -/
theorem restarted_damage_applies : 4 / 9 ≤ ∫ t in (0 : ℝ)..2,
    (1 - 1 / 2 * grown 2 t) * cubicRate (1 - 1 / 2 * grown 2 t) (0 + grown 2 t) :=
  restarted_strain_applies.symm.trans_le (sh_damage_mono_Z_of_rate_independent (g := fun s => s)
    one_pos one_pos one_le_two zero_le_one zero_le_two cubicRate_mono cubicRate_zero cubicRate_anti
    (fun _ _ _ _ h => h) continuousOn_id (fun _ hs => hs.1) (restarted one_pos 2)
    (restarted two_pos 2))

/-- `G6a`, and with it `G0a`, `G3`, `G5`, `G5b` and `G6`: the same with a ductility that is the root
of the creep rate, held between 1/10 and 10. -/
theorem restarted_shelved_applies : ∫ t in (0 : ℝ)..2,
      norton 1 3 (1 - 1 / 1 * grown 1 t) / (0 + grown 1 t) ^ (1 : ℝ) /
        smdeShelved 1 (1 / 2) 0 (1 / 10) 10
          (norton 1 3 (1 - 1 / 1 * grown 1 t) / (0 + grown 1 t) ^ (1 : ℝ))
          (1 - 1 / 1 * grown 1 t) ≤
    ∫ t in (0 : ℝ)..2,
      norton 1 3 (1 - 1 / 2 * grown 2 t) / (0 + grown 2 t) ^ (1 : ℝ) /
        smdeShelved 1 (1 / 2) 0 (1 / 10) 10
          (norton 1 3 (1 - 1 / 2 * grown 2 t) / (0 + grown 2 t) ^ (1 : ℝ))
          (1 - 1 / 2 * grown 2 t) :=
  sh_powerLaw_damage_mono_Z one_pos one_pos one_le_two one_pos le_rfl zero_le_two one_pos
    (by norm_num) zero_le_one one_pos (by norm_num) le_rfl (by norm_num) (by norm_num)
    (restarted one_pos 2) (restarted two_pos 2)

/-- `F6b`: twice the creep rate gives the same creep strain in half the time. -/
theorem restarted_clock_applies (T : ℝ) :
    IsSHDwell 1 1 (fun s e => 2 * cubicRate s e) 1 0 T fun t => grown 1 (2 * t) :=
  sh_scaled_law_history two_pos (restarted one_pos (2 * T))

/-- The creep rate of `restarted` falls all the time. -/
theorem restarted_rate {t : ℝ} (ht : 0 < t) :
    cubicRate (1 - 1 / 1 * grown 1 t) (0 + grown 1 t) = (√(2 * t) * (1 + √(2 * t)) ^ 2)⁻¹ := by
  have h0 : 0 < √(2 * t) := Real.sqrt_pos.2 (by linarith)
  rw [grown_stress one_pos, cubicRate_eq (by positivity), zero_add, grown, div_one]
  field_simp

/-- The ductility of `restarted_shelved_applies` is at the edge of a shelf at one instant only. -/
theorem restarted_edge (e : ℝ) : {u ∈ Ioc (0 : ℝ) 2 |
    smde 1 (1 / 2) 0 (1 * cubicRate (1 - 1 / 1 * grown 1 u) (0 + grown 1 u))
      (1 - 1 / 1 * grown 1 u) = e}.Subsingleton := by
  have hs : ∀ u ∈ {u ∈ Ioc (0 : ℝ) 2 |
      smde 1 (1 / 2) 0 (1 * cubicRate (1 - 1 / 1 * grown 1 u) (0 + grown 1 u))
        (1 - 1 / 1 * grown 1 u) = e},
      0 < √(2 * u) ∧ ((√(2 * u) * (1 + √(2 * u)) ^ 2)⁻¹) ^ (1 / 2 : ℝ) = e := fun u hu => by
    obtain ⟨hu0, hu1⟩ := hu
    rw [restarted_rate hu0.1, smde, neg_zero, Real.rpow_zero, one_mul, one_mul, mul_one] at hu1
    exact ⟨Real.sqrt_pos.2 (by linarith [hu0.1]), hu1⟩
  intro u hu v hv
  obtain ⟨hu0, hu1⟩ := hs u hu
  obtain ⟨hv0, hv1⟩ := hs v hv
  have h1 := inv_injective ((Real.rpow_left_inj (by positivity) (by positivity) (by norm_num)).1
    (hu1.trans hv1.symm))
  have h2 : √(2 * u) = √(2 * v) := by
    generalize √(2 * u) = x at hu0 h1 ⊢
    generalize √(2 * v) = y at hv0 h1 ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (mul_lt_mul'' h (by gcongr) hu0.le (by positivity) :
        x * (1 + x) ^ 2 < y * (1 + y) ^ 2).ne h1
    · exact (mul_lt_mul'' h (by gcongr) hv0.le (by positivity) :
        y * (1 + y) ^ 2 < x * (1 + x) ^ 2).ne' h1
  have h3 := (Real.sqrt_inj (by linarith [hu.1.1]) (by linarith [hv.1.1])).1 h2
  linarith

/-- `F18b` for the dwell of `restarted` with the length 1: the derivative of the damage with
respect to a factor `k` on the creep rate, at `k = 1`. -/
theorem restarted_sensitivity_applies : HasDerivAt
    (fun k => ∫ t in (0 : ℝ)..1, k * cubicRate (1 - 1 / 1 * grown 1 (k * t)) (0 + grown 1 (k * t)) /
      smdeShelved 1 (1 / 2) 0 (1 / 10) 10
        (k * cubicRate (1 - 1 / 1 * grown 1 (k * t)) (0 + grown 1 (k * t)))
        (1 - 1 / 1 * grown 1 (k * t)))
    ((1 * (1 * cubicRate (1 - 1 / 1 * grown 1 (1 * 1)) (0 + grown 1 (1 * 1)) /
        smdeShelved 1 (1 / 2) 0 (1 / 10) 10
          (1 * cubicRate (1 - 1 / 1 * grown 1 (1 * 1)) (0 + grown 1 (1 * 1)))
          (1 - 1 / 1 * grown 1 (1 * 1)))
      - 1 / 2 * ∫ t in (0 : ℝ)..1,
        if 1 / 10 < smde 1 (1 / 2) 0
              (1 * cubicRate (1 - 1 / 1 * grown 1 (1 * t)) (0 + grown 1 (1 * t)))
              (1 - 1 / 1 * grown 1 (1 * t)) ∧
            smde 1 (1 / 2) 0 (1 * cubicRate (1 - 1 / 1 * grown 1 (1 * t)) (0 + grown 1 (1 * t)))
              (1 - 1 / 1 * grown 1 (1 * t)) < 10
        then 1 * cubicRate (1 - 1 / 1 * grown 1 (1 * t)) (0 + grown 1 (1 * t)) /
          smdeShelved 1 (1 / 2) 0 (1 / 10) 10
            (1 * cubicRate (1 - 1 / 1 * grown 1 (1 * t)) (0 + grown 1 (1 * t)))
            (1 - 1 / 1 * grown 1 (1 * t))
        else 0) / 1) 1 := by
  have h := restarted one_pos 2
  refine sh_shelved_damage_hasDerivAt_rate (F := cubicRate) (σ := fun t => 1 - 1 / 1 * grown 1 t)
    (U := 2) one_pos (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (fun s e hs he => ?_)
    ?_ (continuousOn_const.sub (continuousOn_const.mul h.cont)) (fun u _ => ?_) h.cont h.pos h.deriv
    ?_
  · rw [cubicRate_eq hs.le]
    exact div_pos (by positivity) he
  · exact ((norton_properties zero_le_one (by norm_num)).2.1.comp continuous_fst).continuousOn.div
      ((Real.continuous_rpow_const zero_le_one).comp continuous_snd).continuousOn
      fun q hq => (Real.rpow_pos_of_pos hq.2 _).ne'
  · rw [grown_stress one_pos]
    positivity
  · refine measure_mono_null ?_ (measure_union_null ((restarted_edge (1 / 10)).measure_zero volume)
      ((restarted_edge 10).measure_zero volume))
    rintro u ⟨hu, hu1 | hu1⟩
    exacts [Or.inl ⟨hu, hu1⟩, Or.inr ⟨hu, hu1⟩]

/-- **Primary and secondary creep in one law.** With a secondary rate `σ/10` the primary rate is
the larger one up to the time 2, so the history is that of `restarted`. -/
theorem restarted_twoStage {Z : ℝ} (hZ : 1 ≤ Z) :
    IsSHDwell 1 Z (twoStageRate 1 3 1 (1 / 10) 1) 1 0 2 (grown Z) := by
  have hZ0 := one_pos.trans_le hZ
  have h := restarted hZ0 2
  refine ⟨h.init, h.cont, h.pos, fun t ht => (h.deriv t ht).congr_deriv ?_⟩
  have h0 : 0 < √(2 * t) := Real.sqrt_pos.2 (by linarith [ht.1])
  have h1 : √(2 * t) ≤ 2 := by
    rw [Real.sqrt_le_left two_pos.le]
    linarith [ht.2]
  have h2 : √(2 * t) / Z ≤ √(2 * t) := div_le_self h0.le hZ
  have h3 : 0 < √(2 * t) / Z := div_pos h0 hZ0
  refine (max_eq_left ?_).symm
  change norton (1 / 10) 1 _ ≤ cubicRate _ _
  rw [grown_stress hZ0, norton_one, cubicRate_eq (by positivity), zero_add, grown]
  generalize √(2 * t) / Z = x at h2 h3 ⊢
  generalize √(2 * t) = y at h0 h1 h2 ⊢
  have h4 : 0 < 1 + x := by linarith
  rw [show ((1 + x)⁻¹) ^ 3 / (y / (1 + x)) = (1 + x)⁻¹ * (1 / (y * (1 + x))) by field_simp,
    mul_comm (1 / 10 : ℝ)]
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) (by positivity)
  nlinarith

/-- `G11a`, and with it `G11`: the damage per dwell for the law of `restarted_twoStage`. -/
theorem twoStage_applies : ∫ t in (0 : ℝ)..2,
      twoStageRate 1 3 1 (1 / 10) 1 (1 - 1 / 1 * grown 1 t) (0 + grown 1 t) /
        smdeShelved 1 (1 / 2) 0 (1 / 10) 10
          (twoStageRate 1 3 1 (1 / 10) 1 (1 - 1 / 1 * grown 1 t) (0 + grown 1 t))
          (1 - 1 / 1 * grown 1 t) ≤
    ∫ t in (0 : ℝ)..2,
      twoStageRate 1 3 1 (1 / 10) 1 (1 - 1 / 2 * grown 2 t) (0 + grown 2 t) /
        smdeShelved 1 (1 / 2) 0 (1 / 10) 10
          (twoStageRate 1 3 1 (1 / 10) 1 (1 - 1 / 2 * grown 2 t) (0 + grown 2 t))
          (1 - 1 / 2 * grown 2 t) :=
  sh_twoStage_damage_mono_Z one_pos one_pos one_le_two one_pos le_rfl zero_le_two one_pos
    (by norm_num) le_rfl (by norm_num) zero_le_one one_pos (by norm_num) le_rfl (by norm_num)
    (by norm_num) (restarted_twoStage le_rfl) (restarted_twoStage one_le_two)

/-! ## Primary load and strain hardening together -/

/-- The law `σ²/ε` meets the conditions of `G12` and `G12a` for the primary-load stress 1. -/
theorem squareRate_floorLaw : FloorLaw squareRate 1 0 ∧
    ContinuousOn (fun q : ℝ × ℝ => squareRate q.1 q.2) (Ici 1 ×ˢ Ioi 0) :=
  separable_floorLaw (c := fun e => e ^ (1 : ℝ)) one_law.1 one_law.2.1
    (by rw [norton_two zero_le_one]; norm_num) (fun e he => Real.rpow_pos_of_pos he _)
    (fun x hx _ _ h => Real.rpow_le_rpow (le_of_lt hx) h zero_le_one)
    (Real.continuous_rpow_const zero_le_one).continuousOn

/-- **A dwell with both**: from the stress 2 towards 1, with the creep rate `σ²/ε`. The stress and
the creep strain are given functions of a clock `θ` that runs at the rate `1/ε`. -/
theorem both {Z : ℝ} (hZ : 0 < Z) (T : ℝ) : ∃ θ : ℝ → ℝ, IsSHFloorDwell 1 Z squareRate 1 2 0 T
    (fun t => clockStress (1 / Z) 2 (θ t)) (fun t => clockStrain (1 / Z) 2 (θ t)) := by
  have hg : 0 < 1 / Z := one_div_pos.2 hZ
  obtain ⟨θ, c, m, z, d, -⟩ := exists_inverse_clock (g := clockStrain (1 / Z) 2)
    (fun τ hτ => (clockStrain_hasDerivAt hg one_lt_two hτ).continuousAt.continuousWithinAt)
    fun τ hτ => (clockStrain_bounds hg one_lt_two hτ).1
  exact ⟨θ, squareRate_dwell hg one_lt_two c m z d⟩

/-- `G8` and `G12`, `G9` and `G12a`: with the follow-up factor 2 in place of 1 the stress, the creep
strain and, for the ductility `1/σ`, the damage are not lower. -/
theorem both_applies (T : ℝ) (hT : 0 ≤ T) : ∃ σ₁ ε₁ σ₂ ε₂ : ℝ → ℝ,
    IsSHFloorDwell 1 1 squareRate 1 2 0 T σ₁ ε₁ ∧ IsSHFloorDwell 1 2 squareRate 1 2 0 T σ₂ ε₂ ∧
      ((∀ t ∈ Icc 0 T, ε₁ t ≤ ε₂ t) ∧ ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t) ∧
      ∫ t in (0 : ℝ)..T, σ₁ t * squareRate (σ₁ t) (0 + ε₁ t) ≤
        ∫ t in (0 : ℝ)..T, σ₂ t * squareRate (σ₂ t) (0 + ε₂ t) := by
  obtain ⟨θ₁, h₁⟩ := both one_pos T
  obtain ⟨θ₂, h₂⟩ := both two_pos T
  exact ⟨_, _, _, _, h₁, h₂,
    shFloor_general_mono_Z one_pos one_pos one_le_two one_le_two squareRate_floorLaw.1 h₁ h₂,
    shFloor_general_damage_mono_Z one_pos one_pos one_le_two one_le_two hT squareRate_floorLaw.1
      squareRate_floorLaw.2 (g := fun s => s) (fun _ _ _ _ h => h) continuousOn_id zero_le_one
      h₁ h₂⟩

/-- `G8` and `G9` on their own conditions, for the same two dwells. -/
theorem both_separable_applies (T : ℝ) (hT : 0 ≤ T) : ∃ σ₁ ε₁ σ₂ ε₂ : ℝ → ℝ,
    IsSHFloorDwell 1 1 squareRate 1 2 0 T σ₁ ε₁ ∧ IsSHFloorDwell 1 2 squareRate 1 2 0 T σ₂ ε₂ ∧
      ((∀ t ∈ Icc 0 T, ε₁ t ≤ ε₂ t) ∧ ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t) ∧
      ∫ t in (0 : ℝ)..T, σ₁ t * squareRate (σ₁ t) (0 + ε₁ t) ≤
        ∫ t in (0 : ℝ)..T, σ₂ t * squareRate (σ₂ t) (0 + ε₂ t) := by
  obtain ⟨θ₁, h₁⟩ := both one_pos T
  obtain ⟨θ₂, h₂⟩ := both two_pos T
  have hs : ∀ s, 1 < s → norton 1 2 1 < norton 1 2 s := fun s h =>
    norton_strictMono one_pos two_pos h
  have h0 : 0 ≤ norton 1 2 1 := by rw [norton_two zero_le_one]; norm_num
  have hc : ∀ e : ℝ, 0 < e → 0 < e ^ (1 : ℝ) := fun e he => Real.rpow_pos_of_pos he _
  have hm : MonotoneOn (fun e : ℝ => e ^ (1 : ℝ)) (Ioi 0) := fun x hx _ _ h =>
    Real.rpow_le_rpow (le_of_lt hx) h zero_le_one
  exact ⟨_, _, _, _, h₁, h₂,
    shFloor_mono_Z one_pos one_pos one_le_two one_le_two one_law.1 one_law.2.1 hs h0 hc hm h₁ h₂,
    shFloor_damage_mono_Z_of_rate_independent one_pos one_pos one_le_two one_le_two hT one_law.1
      one_law.2.1 hs h0 hc hm (g := fun s => s) (fun _ _ _ _ h => h) continuousOn_id zero_le_one
      h₁ h₂⟩

/-- `F6c`: twice the creep rate runs through the same history in half the time. -/
theorem both_clock_applies (T : ℝ) : ∃ θ : ℝ → ℝ,
    IsSHFloorDwell 1 1 (fun s e => 2 * squareRate s e) 1 2 0 T
      (fun t => clockStress (1 / 1) 2 (θ (2 * t)))
      (fun t => clockStrain (1 / 1) 2 (θ (2 * t))) := by
  obtain ⟨θ, h⟩ := both one_pos (2 * T)
  exact ⟨θ, shFloor_scaled_law_history two_pos h⟩

end Part1.Example
