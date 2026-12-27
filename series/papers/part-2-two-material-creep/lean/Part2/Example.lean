module

public import Part2.Energy
public import Part2.Graded
public import Part2.Mirror

/-!
# Examples that meet the conditions of the theorems

A theorem whose conditions contradict each other says nothing. Here every theorem of this part that
has conditions on a function is applied to a structure that is written out in full, so its
conditions can be met together. All bars have the modulus 1, bar 2 of `matched` alone has 2.

* `linear`: two bars of equal area under the mean stress 1, with creep rates proportional to
  stress. Bar 2 creeps three times as slowly as bar 1, and in the steady state it carries 3/2 and
  bar 1 carries 1/2. In `shedding` bar 2 starts at the stress 2, in `gaining` at the stress 1, and
  in `faster` it starts at 1 beside a partner that creeps 5/3 times as fast as in `gaining`.
* `matched`: two bars whose elastic stresses are those of the steady state.
* `unloaded`: two bars of equal area without load, with the exponent 2. Bar 2 starts at the
  stress 1, bar 1 at −1.
* `slices`: a layer of two slices with the strengths 1 and 2, beside a bulk with the strength 1.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Part1

namespace Part2.Example

/-! ## Two bars under load, with creep rates proportional to stress -/

theorem norton_one (A s : ℝ) : norton A 1 s = A * s := by
  unfold norton
  split_ifs <;> simp

theorem linear_mono {A : ℝ} (hA : 0 ≤ A) : Monotone (norton A 1) :=
  (norton_properties hA one_pos).1

theorem half_pos : (0 : ℝ) < 1 / 2 := by norm_num

theorem followUp_two : followUp 1 1 (1 / 2) (1 / 2) = 2 := by norm_num [followUp]

/-- The derivative of `exp (-(k t))`. -/
theorem decay (k t : ℝ) :
    HasDerivAt (fun t => Real.exp (-(k * t))) (-(k * Real.exp (-(k * t)))) t :=
  (((hasDerivAt_id t).const_mul k).neg.exp).congr_deriv (by simp [mul_comm])

/-- **Two bars with creep rates proportional to stress.** Bar 1 has the coefficient `a`, bar 2 the
coefficient 1/3. The steady-state stress of bar 2 is `S`, it starts at `S + d`, and the difference
falls as `exp (-(k t))`. -/
theorem linear {a S k : ℝ} (hk : k = (1 + 3 * a) / 6) (hk' : k ≠ 0) (hS : S * (1 + 3 * a) = 6 * a)
    (d T : ℝ) : IsTwoBar 1 1 (1 / 2) (1 / 2) (norton a 1) (norton (1 / 3) 1) 1 (2 - 2 * S - 2 * d) T
      (fun t => 2 - S - d * Real.exp (-(k * t))) (fun t => S + d * Real.exp (-(k * t)))
      (fun t => S / 3 * t - a * d / k * (1 - Real.exp (-(k * t))))
      (fun t => S / 3 * t + d / (3 * k) * (1 - Real.exp (-(k * t)))) := by
  have h1 : ∀ x t, HasDerivAt (fun t => S / 3 * t + x / k * (1 - Real.exp (-(k * t))))
      (S / 3 + x * Real.exp (-(k * t))) t := fun x t =>
    (((hasDerivAt_id t).const_mul (S / 3)).add
      (((decay k t).const_sub 1).const_mul (x / k))).congr_deriv (by field_simp)
  have hc₁ : ∀ t, HasDerivAt (fun t => S / 3 * t - a * d / k * (1 - Real.exp (-(k * t))))
      (norton a 1 (2 - S - d * Real.exp (-(k * t)))) t := fun t => by
    refine ((h1 (-(a * d)) t).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    · rw [norton_one]
      linear_combination hS / 3
    · ring
  have hc₂ : ∀ t, HasDerivAt (fun t => S / 3 * t + d / (3 * k) * (1 - Real.exp (-(k * t))))
      (norton (1 / 3) 1 (S + d * Real.exp (-(k * t)))) t := fun t => by
    refine ((h1 (d / 3) t).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    · rw [norton_one]
      ring
    · simp only
      field_simp
  exact
    { equil := fun t _ => by ring
      compat := fun t _ => by
        have h2 : a * d / k + d / (3 * k) = 2 * d := by
          field_simp
          rw [hk]
          ring
        linear_combination (-(1 - Real.exp (-(k * t)))) * h2
      init₁ := by simp
      init₂ := by simp
      cont₁ := fun t _ => (hc₁ t).continuousAt.continuousWithinAt
      cont₂ := fun t _ => (hc₂ t).continuousAt.continuousWithinAt
      creep₁ := fun t _ => (hc₁ t).hasDerivWithinAt
      creep₂ := fun t _ => (hc₂ t).hasDerivWithinAt }

/-- **The bar that sheds stress**: bar 2 starts at 2 and falls to 3/2. -/
theorem shedding (T : ℝ) :
    IsTwoBar 1 1 (1 / 2) (1 / 2) (norton 1 1) (norton (1 / 3) 1) 1 (-2) T
      (fun t => 1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)))
      (fun t => 3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)))
      (fun t => t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t))))
      (fun t => t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t)))) := by
  convert linear (a := 1) (S := 3 / 2) (k := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (1 / 2) T using 2 <;> ring

/-- **The bar that gains stress**: after elastic loading bar 2 starts at 1 and rises to 3/2. -/
theorem gaining (T : ℝ) :
    IsTwoBar 1 1 (1 / 2) (1 / 2) (norton 1 1) (norton (1 / 3) 1) 1 0 T
      (fun t => 1 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)))
      (fun t => 3 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)))
      (fun t => t / 2 + 3 / 4 * (1 - Real.exp (-(2 / 3 * t))))
      (fun t => t / 2 - 1 / 4 * (1 - Real.exp (-(2 / 3 * t)))) := by
  convert linear (a := 1) (S := 3 / 2) (k := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (-1 / 2) T using 2 <;> ring

/-- **The same start beside a faster partner**: bar 2 rises from 1 to 5/3. -/
theorem faster (T : ℝ) :
    IsTwoBar 1 1 (1 / 2) (1 / 2) (norton (5 / 3) 1) (norton (1 / 3) 1) 1 0 T
      (fun t => 1 / 3 + 2 / 3 * Real.exp (-(1 * t))) (fun t => 5 / 3 - 2 / 3 * Real.exp (-(1 * t)))
      (fun t => 5 / 9 * t + 10 / 9 * (1 - Real.exp (-(1 * t))))
      (fun t => 5 / 9 * t - 2 / 9 * (1 - Real.exp (-(1 * t)))) := by
  convert linear (a := 5 / 3) (S := 5 / 3) (k := 1) (by norm_num) (by norm_num) (by norm_num)
    (-2 / 3) T using 2 <;> ring

/-- The steady state: 3/2 in bar 2. -/
theorem steady : redistLaw (1 / 2) (1 / 2) (norton 1 1) (norton (1 / 3) 1) 1 (3 / 2) = 0 := by
  norm_num [redistLaw, partnerStress, norton_one]

theorem start_shedding : startStress 1 1 (1 / 2) (1 / 2) 1 (-2) = 2 := by
  norm_num [startStress, followUp]

theorem start_gaining : startStress 1 1 (1 / 2) (1 / 2) 1 0 = 1 := by
  norm_num [startStress, followUp]

theorem third_nonneg : (0 : ℝ) ≤ 1 / 3 := by norm_num

/-- The steady rate. -/
theorem rate_half : norton (1 / 3) 1 (3 / 2) = 1 / 2 := by norm_num [norton_one]

/-- `S1` for `shedding`. -/
theorem bounds_apply {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, 3 / 2 ≤ 3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)) ∧
      3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)) ≤ 2 := by
  have h := (twoBar_bounds one_pos one_pos half_pos half_pos hT (linear_mono zero_le_one)
    (linear_mono third_nonneg) steady (by rw [start_shedding]; norm_num) (shedding T)).1
  rwa [start_shedding] at h

/-- `S2` for `shedding`: with the steady rate 1/2 and the follow-up factor 2. -/
theorem creepStrain_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    1 / 2 * t ≤ t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t))) ∧
      t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t))) ≤
        1 / 2 * t + 2 * (2 - (3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)))) ∧
      1 / 2 * t - 2 * (2 - (3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)))) ≤
        t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t))) ∧
      t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t))) ≤ 1 / 2 * t := by
  have h := twoBar_creepStrain_bounds one_pos one_pos half_pos half_pos (linear_mono zero_le_one)
    (linear_mono third_nonneg) steady (by rw [start_shedding]; norm_num) (shedding T)
  have hr : norton (1 / 3) 1 (3 / 2) = 1 / 2 := by norm_num [norton_one]
  simpa only [hr, start_shedding, followUp_two, div_one] using h

/-- `S2a` for `shedding`: the allowance is 1. -/
theorem allowance_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    |t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t))) - 1 / 2 * t| ≤ 1 ∧
      |t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t))) - 1 / 2 * t| ≤ 1 := by
  have h := twoBar_allowance one_pos one_pos half_pos half_pos (linear_mono zero_le_one)
    (linear_mono third_nonneg) steady (by rw [start_shedding]; norm_num) (shedding T)
  have hr : norton (1 / 3) 1 (3 / 2) = 1 / 2 := by norm_num [norton_one]
  have ha : 2 * (2 - (3 / 2 : ℝ)) = 1 := by norm_num
  simpa only [hr, start_shedding, followUp_two, div_one, ha] using h

/-- `S2b` for `shedding`: bar 2 has reached a creep strain `e` at the instant `t`. -/
theorem time_applies {t e : ℝ} (ht : 0 ≤ t) (he : 0 < e)
    (hreach : t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t))) = e) :
    1 - 1 / e ≤ t / (e / (1 / 2)) ∧ t / (e / (1 / 2)) ≤ 1 := by
  have h := twoBar_time_to_strain one_pos one_pos half_pos half_pos (linear_mono zero_le_one)
    (linear_mono third_nonneg) steady (by rw [start_shedding]; norm_num) (shedding t)
    ⟨ht, le_rfl⟩ he hreach
  have hr : norton (1 / 3) 1 (3 / 2) = 1 / 2 := by norm_num [norton_one]
  have ha : 2 * (2 - (3 / 2 : ℝ)) = 1 := by norm_num
  simpa only [hr, start_shedding, followUp_two, div_one, ha] using h

/-- `S2c` for `gaining`. -/
theorem time_gaining_applies {t e : ℝ} (ht : 0 ≤ t) (he : 0 < e)
    (hreach : t / 2 - 1 / 4 * (1 - Real.exp (-(2 / 3 * t))) = e) :
    1 ≤ t / (e / (1 / 2)) ∧ t / (e / (1 / 2)) ≤ 1 + 1 / e := by
  have h := twoBar_time_to_strain_gaining one_pos one_pos half_pos half_pos
    (linear_mono zero_le_one) (linear_mono third_nonneg) steady
    (by rw [start_gaining]; norm_num) (gaining t) ⟨ht, le_rfl⟩ he hreach
  have hr : norton (1 / 3) 1 (3 / 2) = 1 / 2 := by norm_num [norton_one]
  have ha : 2 * (3 / 2 - (1 : ℝ)) = 1 := by norm_num
  simpa only [hr, start_gaining, followUp_two, div_one, ha] using h

/-- **The single-point equation with primary load** for bar 2, from the start `3/2 + d`. -/
theorem single (d T : ℝ) : IsFloorDwell 1 (followUp 1 1 (1 / 2) (1 / 2)) (norton (1 / 3) 1) (3 / 2)
    (3 / 2 + d) T (fun t => 3 / 2 + d * Real.exp (-(1 / 6 * t))) := by
  have h1 : ∀ t, HasDerivAt (fun t => 3 / 2 + d * Real.exp (-(1 / 6 * t)))
      (d * -(1 / 6 * Real.exp (-(1 / 6 * t)))) t := fun t =>
    ((decay (1 / 6) t).const_mul d).const_add (3 / 2)
  refine ⟨by simp, fun t _ => (h1 t).continuousAt.continuousWithinAt, fun t _ => ?_⟩
  refine (h1 t).hasDerivWithinAt.congr_deriv ?_
  rw [followUp_two, norton_one, norton_one]
  ring

theorem single_shedding (T : ℝ) :
    IsFloorDwell 1 (followUp 1 1 (1 / 2) (1 / 2)) (norton (1 / 3) 1) (3 / 2)
      (startStress 1 1 (1 / 2) (1 / 2) 1 (-2)) T
      (fun t => 3 / 2 + 1 / 2 * Real.exp (-(1 / 6 * t))) := by
  rw [start_shedding]
  convert single (1 / 2) T using 1
  norm_num

theorem single_gaining (T : ℝ) :
    IsFloorDwell 1 (followUp 1 1 (1 / 2) (1 / 2)) (norton (1 / 3) 1) (3 / 2)
      (startStress 1 1 (1 / 2) (1 / 2) 1 0) T
      (fun t => 3 / 2 - 1 / 2 * Real.exp (-(1 / 6 * t))) := by
  rw [start_gaining]
  convert single (-1 / 2) T using 2 <;> ring

/-- `S3` for `shedding`: the bar relaxes four times as fast as the single point. -/
theorem upper_applies {T : ℝ} (hT : 0 ≤ T) : ∀ t ∈ Icc 0 T,
    3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)) ≤ 3 / 2 + 1 / 2 * Real.exp (-(1 / 6 * t)) :=
  twoBar_le_floorDwell one_pos one_pos half_pos half_pos hT (linear_mono zero_le_one)
    (linear_mono third_nonneg) steady (by rw [start_shedding]; norm_num) (shedding T)
    (single_shedding T)

theorem square_mono {a b : ℝ} (ha : 0 ≤ a) : MonotoneOn (fun s : ℝ => s ^ 2) (Icc a b) :=
  fun _ hx _ _ hxy => pow_le_pow_left₀ (ha.trans hx.1) hxy 2

/-- `S4` for `shedding`, with a damage rate equal to the square of the stress. -/
theorem integrals_apply {T : ℝ} (hT : 0 ≤ T) :
    9 / 4 * T ≤ ∫ t in (0 : ℝ)..T, (3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t))) ^ 2 ∧
      ∫ t in (0 : ℝ)..T, (3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t))) ^ 2 ≤
        ∫ t in (0 : ℝ)..T, (3 / 2 + 1 / 2 * Real.exp (-(1 / 6 * t))) ^ 2 := by
  have h := twoBar_integral_bounds (g := fun s => s ^ 2) one_pos one_pos half_pos half_pos hT
    (linear_mono zero_le_one) (linear_mono third_nonneg) steady
    (by rw [start_shedding]; norm_num) (square_mono (by norm_num)) (shedding T) (single_shedding T)
  have hs : ((3 : ℝ) / 2) ^ 2 = 9 / 4 := by norm_num
  simpa only [hs] using h

/-- `S10` for `shedding`: the creep strain of either bar from its stress. -/
theorem creep_applies {T : ℝ} (hT : 0 ≤ T) :
    T / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * T))) =
        ∫ t in (0 : ℝ)..T, norton 1 1 (1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t))) ∧
      T / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * T))) =
        ∫ t in (0 : ℝ)..T, norton (1 / 3) 1 (3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t))) :=
  twoBar_creep_eq_integral one_pos one_pos half_pos half_pos hT (linear_mono zero_le_one)
    (linear_mono third_nonneg) (shedding T)

/-- `S4a` for `shedding`. -/
theorem creep_bounds_apply {T : ℝ} (hT : 0 ≤ T) :
    1 / 2 * T ≤ T / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * T))) ∧
      T / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * T))) ≤
        ∫ t in (0 : ℝ)..T, norton (1 / 3) 1 (3 / 2 + 1 / 2 * Real.exp (-(1 / 6 * t))) := by
  have h := twoBar_creep_le_floorDwell one_pos one_pos half_pos half_pos hT
    (linear_mono zero_le_one) (linear_mono third_nonneg) steady
    (by rw [start_shedding]; norm_num) (shedding T) (single_shedding T)
  rwa [rate_half] at h

/-- `S9a` for `gaining`. -/
theorem creep_bounds_gaining_apply {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, norton (1 / 3) 1 (3 / 2 - 1 / 2 * Real.exp (-(1 / 6 * t))) ≤
        T / 2 - 1 / 4 * (1 - Real.exp (-(2 / 3 * T))) ∧
      T / 2 - 1 / 4 * (1 - Real.exp (-(2 / 3 * T))) ≤ 1 / 2 * T := by
  have h := floorDwell_le_twoBar_creep one_pos one_pos half_pos half_pos hT
    (linear_mono zero_le_one) (linear_mono third_nonneg) steady
    (by rw [start_gaining]; norm_num) (gaining T) (single_gaining T)
  rwa [rate_half] at h

/-- `S8` for `gaining`. -/
theorem lower_applies {T : ℝ} (hT : 0 ≤ T) : ∀ t ∈ Icc 0 T,
    3 / 2 - 1 / 2 * Real.exp (-(1 / 6 * t)) ≤ 3 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)) ∧
      3 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)) ≤ 3 / 2 :=
  floorDwell_le_twoBar one_pos one_pos half_pos half_pos hT (linear_mono zero_le_one)
    (linear_mono third_nonneg) steady (by rw [start_gaining]; norm_num) (gaining T)
    (single_gaining T)

/-- `S9` for `gaining`, with a damage rate equal to the square of the stress. -/
theorem integrals_gaining_apply {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (3 / 2 - 1 / 2 * Real.exp (-(1 / 6 * t))) ^ 2 ≤
        ∫ t in (0 : ℝ)..T, (3 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t))) ^ 2 ∧
      ∫ t in (0 : ℝ)..T, (3 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t))) ^ 2 ≤ 9 / 4 * T := by
  have h := twoBar_integral_bounds_gaining (g := fun s => s ^ 2) one_pos one_pos half_pos half_pos
    hT (linear_mono zero_le_one) (linear_mono third_nonneg) steady
    (by rw [start_gaining]; norm_num)
    (square_mono (by rw [start_gaining]; norm_num)) (gaining T) (single_gaining T)
  have hs : ((3 : ℝ) / 2) ^ 2 = 9 / 4 := by norm_num
  simpa only [hs] using h

/-- `S5a` for `gaining`: bar 1 starts at 1 and falls to 1/2. -/
theorem tension_applies {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc 0 T, 0 ≤ 1 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)) :=
  twoBar_partner_tension one_pos one_pos half_pos half_pos hT (linear_mono zero_le_one)
    (linear_mono third_nonneg) steady (by norm_num [partnerStress]) (by simp) (gaining T)

/-- `S5` for `gaining` and `faster`. -/
theorem partner_applies {T : ℝ} (hT : 0 ≤ T) : ∀ t ∈ Icc 0 T,
    3 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)) ≤ 5 / 3 - 2 / 3 * Real.exp (-(1 * t)) :=
  twoBar_stress_mono_partner one_pos one_pos half_pos half_pos hT (linear_mono zero_le_one)
    (linear_mono third_nonneg) (fun s hs => by rw [norton_one, norton_one]; linarith) (gaining T)
    (tension_applies hT) (faster T)

/-- `S6` for `shedding`. -/
theorem limit_applies :
    Tendsto (fun t => 3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t))) atTop (𝓝 (3 / 2)) :=
  twoBar_tendsto one_pos one_pos half_pos half_pos (linear_mono zero_le_one)
    (norton_strictMono (by norm_num) one_pos) steady (by rw [start_shedding]; norm_num) shedding

theorem steady_eq : nortonSteady (1 / 2) (1 / 2) 1 (1 / 3) 1 1 = 3 / 2 := by
  norm_num [nortonSteady]

theorem constant_eq : 1 / timeConstant 1 1 (1 / 2) (1 / 2) 1 1
    (partnerStress (1 / 2) (1 / 2) 1 (3 / 2)) (3 / 2) (norton (1 / 3) 1 (3 / 2)) = 2 / 3 := by
  norm_num [timeConstant, partnerStress, norton_one]

/-- `N8` for `shedding`: the time constant is 3/2. -/
theorem constant_applies :
    Tendsto (fun t => -Real.log (3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)) - 3 / 2) / t) atTop
      (𝓝 (2 / 3)) := by
  have h := twoBar_norton_timeConstant one_pos one_pos half_pos half_pos one_pos
    (by norm_num : (0 : ℝ) < 1 / 3) one_pos one_pos
    (by rw [steady_eq, start_shedding]; norm_num) shedding
  rwa [steady_eq, constant_eq] at h

/-- `N8a` for `gaining`: the time constant is the same from below. -/
theorem constant_gaining_applies :
    Tendsto (fun t => -Real.log |3 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)) - 3 / 2| / t) atTop
      (𝓝 (2 / 3)) := by
  have h := twoBar_norton_timeConstant_abs one_pos one_pos half_pos half_pos one_pos
    (by norm_num : (0 : ℝ) < 1 / 3) one_pos one_pos
    (by rw [steady_eq, start_gaining]; norm_num) gaining
  rwa [steady_eq, constant_eq] at h

/-- **Two bars with matching ratios**: bar 2 is twice as stiff as bar 1 and creeps half as fast.
Under the mean stress 3/2 both creep at the rate 1 from the start. -/
theorem matched (T : ℝ) : IsTwoBar 1 2 (1 / 2) (1 / 2) (norton 1 1) (norton (1 / 2) 1) (3 / 2) 0 T
    (fun _ => 1) (fun _ => 2) (fun t => t) (fun t => t) := by
  have hc : ∀ {A s : ℝ}, A * s = 1 → ∀ t : ℝ, HasDerivAt (fun t => t) (norton A 1 s) t :=
    fun h t => by
      rw [norton_one, h]
      exact hasDerivAt_id' t
  exact
    { equil := fun t _ => by norm_num
      compat := fun t _ => by ring
      init₁ := rfl
      init₂ := rfl
      cont₁ := continuousOn_id
      cont₂ := continuousOn_id
      creep₁ := fun t _ => (hc (by norm_num) t).hasDerivWithinAt
      creep₂ := fun t _ => (hc (by norm_num) t).hasDerivWithinAt }

/-- `N3a` for `matched`: the stresses 1 and 2 are those of the steady state at every instant. -/
theorem matched_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    1 = partnerStress (1 / 2) (1 / 2) (3 / 2) (nortonSteady (1 / 2) (1 / 2) 1 (1 / 2) 1 (3 / 2)) ∧
      2 = nortonSteady (1 / 2) (1 / 2) 1 (1 / 2) 1 (3 / 2) :=
  twoBar_norton_matched one_pos two_pos half_pos half_pos one_pos half_pos one_pos (by norm_num)
    (by norm_num) (matched T)

/-- `L1b`: a layer of half the area and three times the strength lowers the rate. -/
theorem reduction_above_one : 1 < (1 / 2 + 1 / 2 * 3 : ℝ) ^ (2 : ℝ) :=
  (one_lt_reduction_iff half_pos half_pos (by norm_num) (by norm_num) two_pos).2 (by norm_num)

/-- `R0`: two decays compared through their rates. -/
theorem comparison_applies {T : ℝ} :
    ∀ t ∈ Icc 0 T, Real.exp (-(2 * t)) ≤ Real.exp (-(1 * t)) :=
  comparison_principle (fun t _ => (decay 2 t).continuousAt.continuousWithinAt)
    (fun t _ => (decay 2 t).hasDerivWithinAt)
    (fun t _ => (decay 1 t).continuousAt.continuousWithinAt)
    (fun t _ => (decay 1 t).hasDerivWithinAt) (by simp)
    fun t _ h => by linarith [Real.exp_pos (-(2 * t))]

/-! ## The same two bars as a case of many -/

/-- `M5` for `shedding`. -/
theorem many (T : ℝ) : IsBars ![1, 1] ![1 / 2, 1 / 2] ![norton 1 1, norton (1 / 3) 1] 1 ![0, -2] T
    (fun t => (1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t))) / 1 +
      (t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t)))))
    ![fun t => 1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)),
      fun t => 3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t))]
    ![fun t => t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t))),
      fun t => t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t)))] :=
  (shedding T).isBars

theorem pos_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ i, 0 < ![a, b] i := by
  simp [Fin.forall_fin_two, ha, hb]

theorem laws_mono : ∀ i, Monotone (![norton 1 1, norton (1 / 3) 1] i) :=
  Fin.forall_fin_two.2 ⟨linear_mono zero_le_one, linear_mono third_nonneg⟩

theorem steady_load : ∑ i, ![(1 : ℝ) / 2, 1 / 2] i * ![1 / 2, 3 / 2] i = 1 := by
  norm_num [Fin.sum_univ_two]

theorem steady_rate :
    ∀ i, ![norton 1 1, norton (1 / 3) 1] i (![(1 : ℝ) / 2, 3 / 2] i) = 1 / 2 := by
  norm_num [Fin.forall_fin_two, norton_one]

/-- The start over-strains of `shedding` are −1/2 and 1/2. -/
theorem spread : ∀ i, overStrain ![1, 1] ![1 / 2, 3 / 2]
    ![fun t => 1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)),
      fun t => 3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t))] i = ![-1 / 2, 1 / 2] i := by
  norm_num [Fin.forall_fin_two, overStrain]

theorem spread_lo : ∀ i, -1 / 2 ≤ overStrain ![1, 1] ![1 / 2, 3 / 2]
    ![fun t => 1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)),
      fun t => 3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t))] i := by
  intro i
  rw [spread]
  revert i
  norm_num [Fin.forall_fin_two]

theorem spread_hi : ∀ i, overStrain ![1, 1] ![1 / 2, 3 / 2]
    ![fun t => 1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)),
      fun t => 3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t))] i ≤ 1 / 2 := by
  intro i
  rw [spread]
  revert i
  norm_num [Fin.forall_fin_two]

/-- `M1` for bar 2 of `shedding`: its creep strain is at most 1 ahead of the steady-state line. -/
theorem many_creepStrain_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    1 / 2 - 1 / 2 ≤ t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t))) - 1 / 2 * t ∧
      t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t))) - 1 / 2 * t ≤ 1 / 2 - -1 / 2 := by
  have h := bars_creepStrain_bounds (pos_two one_pos one_pos) (pos_two half_pos half_pos) laws_mono
    steady_load steady_rate spread_lo spread_hi (many T) 1
  rw [spread] at h
  exact h

/-- `M2` for `shedding`. -/
theorem many_totalStrain_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    -(1 / 2) ≤ 1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)) +
        (t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t)))) - 0 - 1 / 2 * t ∧
      1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)) +
        (t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t)))) - 0 - 1 / 2 * t ≤ -(-1 / 2) := by
  have h := bars_totalStrain_bounds (pos_two one_pos one_pos) (pos_two half_pos half_pos) laws_mono
    steady_load steady_rate spread_lo spread_hi (many T)
  simpa only [div_one, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_div, mul_one, add_zero]
    using h

/-- `M3` for bar 2 of `shedding`. -/
theorem many_stress_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    |3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)) - 3 / 2| ≤ 1 * (1 / 2 - -1 / 2) :=
  bars_stress_bounds (pos_two one_pos one_pos) (pos_two half_pos half_pos) laws_mono
    steady_load steady_rate spread_lo spread_hi (many T) 1

/-- `M7` for `shedding`: bar 2 is cut into two slices of a quarter of the area each. -/
theorem slices_apply (T : ℝ) :
    ∃ ε σ c, IsBars (fun j => ![1, 1] (![0, 1, 1] j)) ![1 / 2, 1 / 4, 1 / 4]
      (fun j => ![norton 1 1, norton (1 / 3) 1] (![0, 1, 1] j)) 1 (fun j => ![0, -2] (![0, 1, 1] j))
      T ε σ c ∧
      ∀ j : Fin 3, overStrain (fun j => ![1, 1] (![0, 1, 1] j))
        (fun j => ![1 / 2, 3 / 2] (![0, 1, 1] j)) σ j = ![-1 / 2, 1 / 2, 1 / 2] j := by
  obtain ⟨h1, -, h2⟩ := (many T).slices steady_load ![0, 1, 1] (ψ := ![1 / 2, 1 / 4, 1 / 4])
    (by
      simp only [Fin.forall_fin_two, Finset.sum_filter, Fin.sum_univ_three]
      norm_num)
  refine ⟨_, _, _, h1, fun j => (h2 j).trans ((spread _).trans ?_)⟩
  revert j
  simp [Fin.forall_fin_succ]

/-- `M8`: of two halves with the weights 1 and 2, the second carries 4/3, at most 2. -/
theorem shared_applies : 1 * 2 / (1 / 2 * 1 + 1 / 2 * 2) ≤ 1 * 2 / (1 : ℝ) := by
  have h := shared_stress_le (φ := ![1 / 2, 1 / 2]) (w := ![1, 2]) (P := 1)
    (pos_two half_pos half_pos) (by norm_num [Fin.sum_univ_two]) one_pos
    (by norm_num [Fin.forall_fin_two]) zero_le_one 1
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- `U1` for `shedding`: the energy of the difference is `exp(−4t/3)/8`. -/
theorem energy_applies (T : ℝ) :
    AntitoneOn (fun t => Real.exp (-(2 / 3 * t)) ^ 2 / 8) (Icc 0 T) := by
  refine (bars_energy_antitone (pos_two one_pos one_pos) (pos_two half_pos half_pos) laws_mono
    steady_load steady_rate (many T)).congr fun t _ => ?_
  simp only [differenceEnergy, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `U2` for bar 2 of `shedding`. -/
theorem energy_stress_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    |3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)) - 3 / 2| ≤ √(1 / 2) := by
  intro t ht
  refine (bars_stress_le_energy (pos_two one_pos one_pos) (pos_two half_pos half_pos) laws_mono
    steady_load steady_rate (many T) 1 t ht).trans (Real.sqrt_le_sqrt ?_)
  simp only [spread, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `U2a` for `shedding`: the bound is `√2` times the start difference 1/2. -/
theorem energy_bound_applies :
    √(2 * 1 * (1 / 2 * 1 * (-1 / 2) ^ 2 / 2 + 1 / 2 * 1 * (1 / 2) ^ 2 / 2) / (1 / 2)) =
      √2 * (1 * |(1 / 2 : ℝ)|) := by
  have h := energy_bound_twoBar (q₁ := -1 / 2) (q₂ := 1 / 2) one_pos one_pos half_pos half_pos
    (by norm_num)
  rwa [followUp_two] at h

/-- `U2b` for bar 2 of `shedding`: its stress stays within the start difference 1/2. -/
theorem energy_bound_start_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    |3 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)) - 3 / 2| ≤ 1 / 2 := by
  intro t ht
  refine (energy_bound_twoBar_start (s₁ := 1 / 2) (s₂ := 3 / 2) (r := 1 / 2) one_pos one_pos
    half_pos half_pos (laws_mono 0) (laws_mono 1) (by norm_num) (by norm_num [norton])
    (by norm_num [norton]) (shedding T) t ht).trans (le_of_eq ?_)
  norm_num

/-- `U3` for `gaining`: both bars start at the elastic strain 1. -/
theorem elastic_applies : (1 / 2 * (1 / 2) ^ 2 / (2 * 1) + 1 / 2 * (3 / 2) ^ 2 / (2 * 1)) -
    (1 / 2 * 1 ^ 2 / (2 * 1) + 1 / 2 * 1 ^ 2 / (2 * 1)) = (1 / 8 : ℝ) := by
  have h := elastic_energy_difference (E := ![1, 1]) (φ := ![1 / 2, 1 / 2]) (s := ![1 / 2, 3 / 2])
    (σ := ![fun t => 1 / 2 + 1 / 2 * Real.exp (-(2 / 3 * t)),
      fun t => 3 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t))]) (e := 1) (pos_two one_pos one_pos)
    (by norm_num [Fin.forall_fin_two]) (by norm_num [Fin.sum_univ_two])
  norm_num [Fin.sum_univ_two, overStrain] at h ⊢

/-- `M4` for the exponent 2 and the coefficients 1 and 1/4 under the mean stress 3: the second bar
carries twice the stress of the first, and both creep at the rate 4. -/
theorem norton_share : (1 / 2 * 2 + 1 / 2 * 4 = (3 : ℝ)) ∧ norton 1 2 2 = 4 ∧
    norton (1 / 4) 2 4 = 4 := by
  have hq : ((1 : ℝ) / 4) ^ (-(1 / 2) : ℝ) = 2 := by
    rw [show (1 : ℝ) / 4 = 2 ^ (-2 : ℝ) by rw [Real.rpow_neg zero_le_two, Real.rpow_two]; norm_num,
      ← Real.rpow_mul zero_le_two]
    norm_num
  have h := nortonBars_steady (φ := ![1 / 2, 1 / 2]) (A := ![1, 1 / 4]) (n := 2) (P := 3)
    (pos_two half_pos half_pos) (pos_two one_pos (by norm_num)) two_pos (by norm_num)
  simp only [Fin.sum_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, hq,
    Real.one_rpow, Real.rpow_two] at h
  norm_num at h ⊢
  exact h

/-- `M4a`: the stresses 1/2 and 3/2 are the only ones that carry the load with one creep rate. -/
theorem steady_only {x y r : ℝ} (h : 1 / 2 * x + 1 / 2 * y = 1) (hx : norton 1 1 x = r)
    (hy : norton (1 / 3) 1 y = r) : x = 1 / 2 ∧ y = 3 / 2 := by
  have h1 := bars_steady_unique (φ := ![1 / 2, 1 / 2]) (s := ![x, y]) (s' := ![1 / 2, 3 / 2])
    (f := ![norton 1 1, norton (1 / 3) 1]) (P := 1) (r := r) (r' := 1 / 2)
    (pos_two half_pos half_pos)
    (Fin.forall_fin_two.2
      ⟨norton_strictMono one_pos one_pos, norton_strictMono (by norm_num) one_pos⟩)
    (by simpa [Fin.sum_univ_two] using h) (Fin.forall_fin_two.2 ⟨hx, hy⟩) steady_load
    steady_rate
  exact ⟨congrFun h1 0, congrFun h1 1⟩

/-! ## Two bars without load -/

/-- The stress `1/(1 + k t)`. -/
noncomputable def fade (k t : ℝ) : ℝ := (1 + k * t)⁻¹

theorem fade_pos {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) : 0 < fade k t := by
  unfold fade
  positivity

theorem fade_deriv {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    HasDerivAt (fade k) (-(k * fade k t ^ 2)) t := by
  have h1 : 1 + k * t ≠ 0 := by positivity
  refine ((((hasDerivAt_id' t).const_mul k).const_add 1).inv h1).congr_deriv ?_
  unfold fade
  field_simp

theorem norton_two {A s : ℝ} (hs : 0 ≤ s) : norton A 2 s = A * s ^ 2 := by
  rw [norton_of_nonneg hs, Real.rpow_two]

theorem norton_two_neg {A s : ℝ} (hs : 0 < s) : norton A 2 (-s) = -(A * s ^ 2) := by
  unfold norton
  rw [ite_eq_right (by linarith), neg_neg, Real.rpow_two]

/-- **Two bars without load**, with the exponent 2. Bar 1 has the coefficient `a`, bar 2 the
coefficient 1, and `k = (1 + a)/2`. -/
theorem unloaded {a k : ℝ} (ha : 0 ≤ a) (hk : k = (1 + a) / 2) (T : ℝ) :
    IsTwoBar 1 1 (1 / 2) (1 / 2) (norton a 2) (norton 1 2) 0 (-2) T
      (fun t => -fade k t) (fade k) (fun t => -(a / k) * (1 - fade k t))
      (fun t => 1 / k * (1 - fade k t)) := by
  have hk0 : 0 < k := by rw [hk]; positivity
  have h1 : ∀ x t, 0 ≤ t → HasDerivAt (fun t => x / k * (1 - fade k t)) (x * fade k t ^ 2) t :=
    fun x t ht => (((fade_deriv hk0.le ht).const_sub 1).const_mul (x / k)).congr_deriv (by
      field_simp)
  have hc₁ : ∀ t, 0 ≤ t →
      HasDerivAt (fun t => -(a / k) * (1 - fade k t)) (norton a 2 (-fade k t)) t := fun t ht => by
    rw [norton_two_neg (fade_pos hk0.le ht)]
    simpa only [neg_div, neg_mul] using h1 (-a) t ht
  have hc₂ : ∀ t, 0 ≤ t →
      HasDerivAt (fun t => 1 / k * (1 - fade k t)) (norton 1 2 (fade k t)) t := fun t ht => by
    rw [norton_two (fade_pos hk0.le ht).le]
    exact h1 1 t ht
  exact
    { equil := fun t _ => by ring
      compat := fun t _ => by
        have h2 : a / k + 1 / k = 2 := by
          field_simp
          rw [hk]
          ring
        linear_combination (-(1 - fade k t)) * h2
      init₁ := by simp [fade]
      init₂ := by simp [fade]
      cont₁ := fun t ht => (hc₁ t ht.1).continuousAt.continuousWithinAt
      cont₂ := fun t ht => (hc₂ t ht.1).continuousAt.continuousWithinAt
      creep₁ := fun t ht => (hc₁ t ht.1).hasDerivWithinAt
      creep₂ := fun t ht => (hc₂ t ht.1).hasDerivWithinAt }

theorem start_unloaded : startStress 1 1 (1 / 2) (1 / 2) 0 (-2) = 1 := by
  norm_num [startStress, followUp]

theorem effective (a : ℝ) : 1 + a * (1 / 2 / (1 / 2)) ^ (2 : ℝ) = 1 + a := by norm_num

/-- `N4`: with a partner of the coefficient 3 the stress is `1/(1 + 2t)`, the closed form of the
single point with the coefficient 4. -/
theorem relaxation_applies (T : ℝ) :
    EqOn (fade 2) (nortonRelax 1 (1 + 3) 2 2 1) (Icc 0 T) := by
  have h := twoBar_zero_load_eq_nortonRelax one_pos one_pos half_pos half_pos (by norm_num) one_pos
    one_lt_two (by rw [start_unloaded]; exact one_pos)
    (unloaded (a := 3) (k := 2) (by norm_num) (by norm_num) T)
  rwa [effective, followUp_two, start_unloaded] at h

/-- With the ductility `ε̇^(1/2)/σ` the damage of bar 2 is `T/(1 + k T)`. -/
theorem damage_eq {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T) :
    dwellDamage (smde 1 (1 / 2) 1) (norton 1 2) (fade k) T = T / (1 + k * T) := by
  have h1 : ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun t => 1 / k * (1 - fade k t))
        (damageRate (smde 1 (1 / 2) 1) (norton 1 2) (fade k t)) t := fun t ht => by
    rw [uIcc_of_le hT] at ht
    have hp := fade_pos hk.le ht.1
    refine (((fade_deriv hk.le ht.1).const_sub 1).const_mul (1 / k)).congr_deriv ?_
    rw [damageRate_smde_norton one_pos one_pos hp]
    norm_num
    field_simp
  have h2 : ContinuousOn (fun t => damageRate (smde 1 (1 / 2) 1) (norton 1 2) (fade k t))
      (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    have h3 : ContinuousOn (fun t => fade k t ^ 2) (Icc 0 T) := fun t ht =>
      ((fade_deriv hk.le ht.1).continuousAt.pow 2).continuousWithinAt
    refine h3.congr fun t ht => ?_
    simp only
    rw [damageRate_smde_norton one_pos one_pos (fade_pos hk.le ht.1)]
    norm_num
  unfold dwellDamage
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2.intervalIntegrable]
  have h4 : 1 + k * T ≠ 0 := by positivity
  simp only [fade, mul_zero, add_zero, inv_one, sub_self, sub_zero]
  field_simp
  ring

/-- `N5` for the partner of the coefficient 3: a quarter of the creep rate, and with the exponent
`1 − n₁ = 1/2` half of the damage of the single point. -/
theorem damage_applies {T : ℝ} (hT : 0 ≤ T) :
    T / (1 + 2 * T) = (1 / (1 + 3)) ^ (1 - 1 / 2 : ℝ) *
      nortonSmdeDamage 1 (1 + 3) 2 2 1 T 1 (1 / 2) 1 := by
  have h := twoBar_zero_load_damage (C := 1) (n₁ := 1 / 2) (m₁ := 1) one_pos one_pos half_pos
    half_pos (by norm_num) one_pos one_lt_two one_pos hT
    (by rw [start_unloaded]; exact one_pos)
    (unloaded (a := 3) (k := 2) (by norm_num) (by norm_num) T)
  rwa [damage_eq two_pos hT, effective, followUp_two, start_unloaded] at h

/-- `N9` for partners of the coefficients 1 and 3. -/
theorem damage_falls {T : ℝ} (hT : 0 < T) : T / (1 + 2 * T) < T / (1 + 1 * T) := by
  have h := twoBar_zero_load_damage_strictAnti (C := 1) (n₁ := 1 / 2) (m₁ := 1) one_pos one_pos
    half_pos half_pos zero_le_one (by norm_num : (1 : ℝ) < 3) one_pos one_lt_two one_pos
    (by norm_num) hT (by rw [start_unloaded]; exact one_pos)
    (unloaded (k := 1) zero_le_one (by norm_num) T)
    (unloaded (k := 2) (by norm_num) (by norm_num) T)
  rwa [damage_eq two_pos hT.le, damage_eq one_pos hT.le] at h

/-- `S5b` for partners of the coefficients 1 and 3, in compression. -/
theorem compression_applies {T : ℝ} (hT : 0 ≤ T) : ∀ t ∈ Icc 0 T, fade 2 t ≤ fade 1 t :=
  twoBar_stress_anti_partner one_pos one_pos half_pos half_pos hT
    (norton_properties zero_le_one two_pos).1 (norton_properties zero_le_one two_pos).1
    (fun s hs => by
      rcases hs.eq_or_lt with rfl | h
      · simp [norton]
      · rw [show s = -(-s) by ring, norton_two_neg (neg_pos.2 h), norton_two_neg (neg_pos.2 h)]
        nlinarith [sq_nonneg s])
    (unloaded (k := 1) zero_le_one (by norm_num) T)
    (fun t ht => neg_nonpos.2 (fade_pos zero_le_one ht.1).le)
    (unloaded (a := 3) (k := 2) (by norm_num) (by norm_num) T)

/-! ## A layer of two slices -/

/-- The strength of the coefficient 1/4 with the exponent 2. -/
theorem strength_quarter : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
  rw [show (1 / 4 : ℝ) = 2 ^ (-2 : ℝ) by
    rw [Real.rpow_neg two_pos.le, Real.rpow_two]; norm_num, ← Real.rpow_mul two_pos.le]
  norm_num

theorem mean_strength : meanStrength ![1 / 4, 1 / 4] ![1, 1 / 4] 2 = 3 / 2 := by
  simp only [meanStrength, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    strength_quarter, Real.one_rpow]
  norm_num

theorem mean_coefficient : equivalentCoefficient ![1 / 4, 1 / 4] ![1, 1 / 4] 2 = 4 / 9 := by
  rw [equivalentCoefficient, mean_strength, Real.rpow_neg (by norm_num), Real.rpow_two]
  norm_num

theorem quarter_pos : (0 : ℝ) < 1 / 4 := by norm_num

/-- `G1`, `M4` and `G5`: slices of the strengths 1 and 2 beside a bulk of the strength 1, under the
mean stress 1. The slices carry 4/5 and 8/5, the uniform layer 6/5, and the bulk 4/5 in both. Every
bar creeps at the rate `(4/5)²`. -/
theorem slices :
    (1 / 4 * (4 / 5 * 1) + 1 / 4 * (4 / 5 * 2) + 1 / 2 * (4 / 5) = (1 : ℝ) ∧
      norton (1 / 4) 2 (4 / 5 * 2) = (4 / 5) ^ (2 : ℝ)) ∧
    ((1 / 4 + 1 / 4) * (4 / 5 * (3 / 2)) + 1 / 2 * (4 / 5) = (1 : ℝ) ∧
      norton (4 / 9) 2 (4 / 5 * (3 / 2)) = (4 / 5) ^ (2 : ℝ)) ∧
    norton 1 2 (4 / 5) = (4 / 5) ^ (2 : ℝ) := by
  have h := uniform_layer_in_section (κ := Unit) (φ := ![1 / 4, 1 / 4]) (A := ![1, 1 / 4])
    (ψ := fun _ => 1 / 2) (B := fun _ => 1) (n := 2) (P := 1) (pos_two quarter_pos quarter_pos)
    (pos_two one_pos quarter_pos) (fun _ => half_pos) (fun _ => one_pos) two_pos zero_le_one
  have hs := equivalentCoefficient_strength (n := 2) (pos_two quarter_pos quarter_pos)
    (pos_two one_pos quarter_pos)
  rw [mean_strength, mean_coefficient] at hs
  have hr : (1 : ℝ) / (1 / 4 + 1 / 4 * 2 + 1 / 2) = 4 / 5 := by norm_num
  simp only [mean_coefficient, hs (by norm_num), Fin.sum_univ_two, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, strength_quarter, Real.one_rpow,
    Finset.univ_unique, Finset.sum_singleton, mul_one, hr] at h
  obtain ⟨⟨h1, -, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  exact ⟨⟨by rw [mul_one]; exact h1, h2⟩, ⟨h3, h4⟩, h5 ()⟩

/-- `G2`: the slice of the strength 2 carries 4/3 times the stress of the uniform layer. -/
theorem slice_applies : 4 / 5 * 2 = 2 / (3 / 2) * (4 / 5 * (3 / 2 : ℝ)) := by
  have h := (slice_stress_over_uniform (φ := ![1 / 4, 1 / 4]) (A := ![1, 1 / 4]) (n := 2)
    (pos_two quarter_pos quarter_pos) (pos_two one_pos quarter_pos) two_pos).1 1 (4 / 5)
  have hs := equivalentCoefficient_strength (n := 2) (pos_two quarter_pos quarter_pos)
    (pos_two one_pos quarter_pos) two_pos
  rwa [hs, mean_strength, Matrix.cons_val_one, Matrix.cons_val_fin_one, strength_quarter] at h

/-- `G3`: the mean coefficient is 5/8, and the strength that belongs to it is below 3/2. -/
theorem coefficient_applies : (5 / 8 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 2 ∧ (4 / 9 : ℝ) ≤ 5 / 8 := by
  have h := mean_coefficient_understates (φ := ![1 / 4, 1 / 4]) (A := ![1, 1 / 4]) (n := 2)
    (pos_two quarter_pos quarter_pos) (pos_two one_pos quarter_pos) two_pos
  have hm : (1 / 4 * 1 + 1 / 4 * (1 / 4)) / (1 / 4 + 1 / 4) = (5 / 8 : ℝ) := by norm_num
  simpa only [mean_strength, mean_coefficient, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hm] using h

/-- `G4`: the mean reduction of the creep rate is 5/2, and the strength that belongs to it is above
3/2. -/
theorem reduction_applies : (3 / 2 : ℝ) ≤ (5 / 2) ^ (1 / 2 : ℝ) := by
  have h := mean_reduction_overstates (φ := ![1 / 4, 1 / 4]) (A := ![1, 1 / 4]) (n := 2)
    (pos_two quarter_pos quarter_pos) (pos_two one_pos quarter_pos) one_le_two
  have hm : (1 / 4 * (1 : ℝ)⁻¹ + 1 / 4 * (1 / 4)⁻¹) / (1 / 4 + 1 / 4) = 5 / 2 := by norm_num
  simpa only [mean_strength, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hm]
    using h

end Part2.Example
