module

public import CrackLife.HinderedBar
public import CrackLife.Transient

/-!
# Cases with numbers

The conditions of the theorems on the life speak of all motions, all times and all points of the
fronts. Here are cases that meet them.

* `Wires`: a bundle of wires with the cross-section area 1 and the length 1, for `n = 3`, `A = 1`
  and `P = 1`. One front cuts more and more of them. `bar_life` (`Wires.Example.bar_life_applied`),
  `bar_life` with hindered contraction (`Wires.Example.walled_life_applied`,
  `walled_life_free_applied`, `partly_walled_life_applied`) and the comparison of two sets of cracks
  (`Wires.Example.creepPower_mono_applied`).
* `Example.front`: a front at `C* = 1` with primary creep whose rate has no bound at the start.
  `Early.life` (`Early.Example.life_applied`) and `Transient.life`
  (`Transient.Example.life_applied`).
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLife

/-! ## `bar_life`: a bundle of wires -/

namespace Wires

/-- The uncut share of the section at time `t`. -/
def rest (t : ℝ) : ℝ := 9 / 10 - t / 2

theorem rest_pos {t : ℝ} (h : t ≤ 4 / 5) : 0 < rest t := by
  unfold rest
  linarith

/-- The creep power of this bar with the uncut share `a`. -/
theorem power_eq {a : ℝ} (ha : 0 < a) : barPower (1 / 2) 1 1 3 a = 1 / (4 * a ^ 3) := by
  unfold barPower
  rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  push_cast
  field_simp

/-- `C*` of the front, for `0 ≤ t ≤ 4/5`. -/
def release (t : ℝ) : ℝ := max 1 (3 / (4 * rest t ^ 4))

theorem release_eq {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 4 / 5) : release t = 3 / (4 * rest t ^ 4) := by
  have hr := rest_pos h
  have h1 : rest t ≤ 9 / 10 := by
    unfold rest
    linarith
  refine max_eq_right ?_
  rw [le_div_iff₀ (by positivity)]
  have := pow_le_pow_left₀ hr.le h1 4
  norm_num at this ⊢
  linarith

/-- The creep power rises by what the front releases. -/
theorem deriv_power {t : ℝ} (h : t ≤ 4 / 5) :
    HasDerivAt (fun t => 1 / (4 * rest t ^ 3)) (3 / (4 * rest t ^ 4) * (1 / 2)) t := by
  have hr := (rest_pos h).ne'
  have h1 : HasDerivAt rest (-(1 / 2)) t :=
    ((hasDerivAt_id' t).div_const 2).const_sub (9 / 10)
  have h2 := ((h1.pow 3).const_mul 4).inv (mul_ne_zero four_ne_zero (pow_ne_zero 3 hr))
  simp only [one_div]
  convert h2 using 1
  simp only [Pi.pow_apply]
  push_cast
  field_simp

theorem rest_cont : Continuous rest := by
  unfold rest
  fun_prop

theorem cont : ContinuousOn (fun t => release t * (1 / 2)) (Icc 0 (4 / 5)) := by
  have : ContinuousOn (fun t => 3 / (4 * rest t ^ 4) * (1 / 2)) (Icc 0 (4 / 5)) := by
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const
      (continuous_const.mul (rest_cont.pow 4)).continuousOn fun t ht => ?_) continuousOn_const
    exact mul_ne_zero four_ne_zero (pow_ne_zero 4 (rest_pos ht.2).ne')
  exact this.congr fun t ht => by simp only [release_eq ht.1 ht.2]

/-- One front of length 1 that moves at the speed 1/2, below the law `v = C*^0.85`. -/
def growth : Growth Unit 1 (17 / 20) 1 (4 / 5) where
  ν := (volume : Measure ℝ).prod (Measure.dirac ())
  C := fun z => release z.1
  v := fun _ => 1 / 2
  Ω := fun t => 1 / (4 * rest t ^ 3)
  C_nonneg := fun z => zero_le_one.trans (le_max_left _ _)
  v_nonneg := fun _ => by norm_num
  law := fun z => by
    have : 1 ≤ release z.1 ^ (17 / 20 : ℝ) := Real.one_le_rpow (le_max_left _ _) (by norm_num)
    linarith
  length_le := fun a b _ _ _ => by simp
  v_int := integrableOn_const (by simp)
  power_int := by
    have h : IntegrableOn (fun t => release t * (1 / 2)) (Ioc 0 (4 / 5)) :=
      (cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact h.comp_fst _
  balance := fun a b ha hab hb => by
    rw [← Measure.prod_restrict]
    have e := integral_fun_fst (μ := volume.restrict (Ioc a b))
      (ν := (Measure.dirac ()).restrict univ) (fun t => release t * (1 / 2))
    rw [e]
    simp only [Measure.restrict_univ, probReal_univ, one_smul]
    rw [← intervalIntegral.integral_of_le hab]
    have sub : uIcc a b ⊆ Icc 0 (4 / 5) := by
      rw [uIcc_of_le hab]
      exact Icc_subset_Icc ha hb
    refine le_of_eq (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 1 / (4 * rest t ^ 3)) (fun t ht => ?_)
      ((cont.mono sub).intervalIntegrable))
    rw [release_eq (sub ht).1 (sub ht).2]
    exact deriv_power (sub ht).2

theorem area_eq {t : ℝ} (h0 : 0 ≤ t) : growth.area t = t / 2 := by
  change ∫ z in Ioc 0 t ×ˢ univ, (1 / 2 : ℝ) ∂((volume : Measure ℝ).prod (Measure.dirac ())) = _
  rw [setIntegral_const, Measure.real, Measure.prod_prod]
  simp [h0]
  ring

/-- `Growth.one_step` for this front. In the time 4/5 it grows by the area 2/5, and the creep power
rises from 250/729 to 2. The left side is 0.18 and the right side 1.23. -/
theorem Example.one_step_applied :
    (2 / 5 : ℝ) ^ (1 + 17 / 20 : ℝ) ≤ 4 / 5 * (2 - 250 / 729) ^ (17 / 20 : ℝ) := by
  have h := growth.one_step one_pos (by norm_num) zero_le_one (by norm_num)
  have rise : growth.Ω (4 / 5) - growth.Ω 0 = 2 - 250 / 729 := by
    change 1 / (4 * rest (4 / 5) ^ 3) - 1 / (4 * rest 0 ^ 3) = _
    norm_num [rest]
  rwa [area_eq (by norm_num), rise, one_mul, one_mul,
    show (4 / 5 : ℝ) / 2 = 2 / 5 by norm_num] at h

/-- The section: a line of length 1. -/
abbrev F : Measure ℝ := volume.restrict (Ioc 0 1)

/-- The cut part of the section at time `t`, which is `0 < y ≤ 1/10 + t/2`. -/
def cut (t : ℝ) : Set ℝ := Iic (1 / 10 + t / 2)

theorem cut_meas (t : ℝ) : MeasurableSet (cut t) := measurableSet_Iic

theorem F_univ : F.real univ = 1 := by simp [F, Measure.real]

theorem F_cut {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 4 / 5) : F.real (cut t) = 1 / 10 + t / 2 := by
  rw [Measure.real, F, cut, Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    min_eq_right (by linarith), Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem F_rest {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 4 / 5) : F.real (cut t)ᶜ = rest t := by
  rw [measureReal_compl (cut_meas t), F_univ, F_cut h0 h]
  unfold rest
  ring

/-- The creep power of the bundle at time `t`. -/
theorem power_cut {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 4 / 5) :
    creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut t) m}
      = 1 / (4 * rest t ^ 3) := by
  have hr := rest_pos h
  have hF := F_rest h0 h
  rw [creepPower_bundle one_pos three_pos (by norm_num) zero_le_one (cut_meas t) (hF ▸ hr), hF,
    power_eq hr]

/-! The conditions on the steps, which all four cases below share: two steps of 1/5 of the grown
area, from a cut share of 1/10 to 1/2. -/

theorem steps_rise : StrictMono fun i : ℕ => (i : ℝ) / 5 := fun a b h => by
  change (a : ℝ) / 5 < b / 5
  gcongr

theorem reached : ((2 : ℕ) : ℝ) / 5 ≤ growth.area (4 / 5) := by
  rw [area_eq (by norm_num)]
  norm_num

theorem room : ∀ i ≤ 2, 0 < F.real univ - 1 / 10 - ((i : ℕ) : ℝ) / 5 := fun i hi => by
  have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
  rw [F_univ]
  linarith

theorem area_cut : ∀ t ∈ Icc (0 : ℝ) (4 / 5), F.real (cut t) ≤ 1 / 10 + growth.area t :=
  fun t ht => by rw [F_cut ht.1 ht.2, area_eq ht.1]

/-- `bar_life` applied: two steps of 1/5, from a cut share of 1/10 to 1/2. -/
theorem Example.bar_life_applied : ∑ i ∈ Finset.range 2, ((i + 1 : ℕ) / 5 - (i : ℕ) / 5 : ℝ)
    * (if i = 0 then 5 * (1 / (4 * (7 / 10) ^ 3) - 1 / 4) else
        5 * (1 / (4 * (1 / 2) ^ 3) - 1 / (4 * (7 / 10) ^ 3)) : ℝ) ^ (-(17 / 20 : ℝ))
      ≤ 1 * 1 * (4 / 5) := by
  refine bar_life (F := F) (H := 1 / 2) (P := 1) (A := 1) (n := 3) (a₀ := 1 / 10) growth one_pos
    (by norm_num) zero_le_one (by norm_num) one_pos (by norm_num) (by norm_num) zero_le_one cut
    (fun t => {m | IsAxial F (1 / 2) 1 (cut t) m}) (fun t _ => cut_meas t)
    (fun t _ m hm => hm) (intact_axial _ (stretch_axial _))
    (fun t ht => (power_cut ht.1 ht.2).symm) area_cut 2 (fun i => (i : ℝ) / 5) _ (by simp)
    steps_rise reached room ?_ ?_ ?_ ?_
  · intro i hi
    interval_cases i <;> norm_num
  · intro i hi
    obtain rfl : i = 0 := by omega
    norm_num
  · intro _
    rw [F_univ, power_eq (by norm_num), power_eq (by norm_num)]
    norm_num
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [F_univ, power_eq (by norm_num), power_eq (by norm_num)]
    norm_num

/-- The bundle with the share 1/10 of its section cut, and with the share 1/2 cut. In the second
case more wires are free to part, and the creep power is not lower. It is `1 / (4 · 0.9 ^ 3) = 0.34`
in the first case and 2 in the second. -/
theorem Example.creepPower_mono_applied :
    creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut 0) m} ≤
      creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut (4 / 5)) m} ∧
    creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut 0) m}
      = 1 / (4 * 0.9 ^ 3) ∧
    creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut (4 / 5)) m} = 2 := by
  refine ⟨creepPower_mono (norton_nonneg zero_le_one zero_le_three)
    (fun m hm => hm.mono (Iic_subset_Iic.2 (by norm_num))) ?_, ?_, ?_⟩
  · refine powers_bar_nonempty (by norm_num) zero_le_three (cut_meas _) ?_ fun m hm => hm
    rw [F_rest (by norm_num) le_rfl]
    exact rest_pos le_rfl
  · rw [power_cut le_rfl (by norm_num), rest]
    norm_num
  · rw [power_cut (by norm_num) le_rfl, rest]
    norm_num

/-! ## `bar_life` with hindered contraction: the same wires -/

/-- The uniform stretching without strain along the second axis, for any cut wires. -/
theorem wall_axial (Z : Set ℝ) : IsAxial F (1 / 2) 1 Z (wallMotion F (1 / 2) 1 1 3 ∅) :=
  (uniform_axial MeasurableSet.empty (squeeze_axial _)).mono (empty_subset Z)

/-- With hindered contraction the creep power is 9/16 of that with free contraction. -/
theorem wall_power (a : ℝ) (ha : 0 < a) :
    barPower (1 / 2) 1 (wallFactor 3 * 1) 3 a = 9 / 16 * (1 / (4 * a ^ 3)) := by
  rw [barPower_scale, power_eq ha, wallFactor_three]

/-- The creep power of the bundle at time `t`, with hindered contraction. -/
theorem wall_cut {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 4 / 5) :
    creepPower (bar F (1 / 2)) (norton 1 3)
        {m | IsAxial F (1 / 2) 1 (cut t) m ∧ ∀ x, m.rate x (1, 1) = 0}
      = 9 / 16 * (1 / (4 * rest t ^ 3)) := by
  have hr := rest_pos h
  have hF := F_rest h0 h
  rw [creepPower_walled_bundle one_pos three_pos (by norm_num) zero_le_one (cut_meas t) (hF ▸ hr),
    hF, wall_power _ hr]

/-- The uniform stretching is one of the motions without strain along the second axis. -/
theorem wall_mem (Z : Set ℝ) : wallMotion F (1 / 2) 1 1 3 ∅
    ∈ {m | IsAxial F (1 / 2) 1 Z m ∧ ∀ x, m.rate x (1, 1) = 0} :=
  ⟨wall_axial Z, fun x => by simp [wallMotion, squeeze_wall]⟩

/-- `walled_life` applied to the wires of the example above, now with hindered contraction and
`n = 3`: two steps of 1/5, from a cut share of 1/10 to 1/2. The creep power is 9/16 of the one with
free contraction. -/
theorem Example.walled_life_applied : ∑ i ∈ Finset.range 2, ((i + 1 : ℕ) / 5 - (i : ℕ) / 5 : ℝ)
    * (9 / 16 * if i = 0 then 5 * (1 / (4 * (7 / 10) ^ 3) - 1 / 4) else
        5 * (1 / (4 * (1 / 2) ^ 3) - 1 / (4 * (7 / 10) ^ 3)) : ℝ) ^ (-(17 / 20 : ℝ))
      ≤ 1 * (9 / 16) ^ (-(17 / 20 : ℝ)) * 1 * (4 / 5) := by
  refine walled_life (F := F) (H := 1 / 2) (P := 1) (A := 1) (n := 3) (a₀ := 1 / 10)
    (growth.scale (c := 9 / 16) (by norm_num)) (by positivity) (by norm_num) zero_le_one
    (by norm_num) one_pos (by norm_num) (by norm_num) zero_le_one cut
    (fun t => {m | IsAxial F (1 / 2) 1 (cut t) m ∧ ∀ x, m.rate x (1, 1) = 0})
    (fun t _ => cut_meas t) (fun t _ m hm => hm) (wall_mem _)
    (fun t ht => (wall_cut ht.1 ht.2).symm) area_cut 2 (fun i => (i : ℝ) / 5) _ (by simp)
    steps_rise reached room ?_ ?_ ?_ ?_
  · intro i hi
    interval_cases i <;> norm_num
  · intro i hi
    obtain rfl : i = 0 := by omega
    norm_num
  · intro _
    rw [F_univ, wall_power _ (by norm_num), wall_power _ (by norm_num)]
    norm_num
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [F_univ, wall_power _ (by norm_num), wall_power _ (by norm_num)]
    norm_num

/-- `walled_life_free` applied to the same wires with hindered contraction. -/
theorem Example.walled_life_free_applied :
    ∑ i ∈ Finset.range 2, ((i + 1 : ℕ) / 5 - (i : ℕ) / 5 : ℝ)
    * (if i = 0 then 5 * (1 / (4 * (7 / 10) ^ 3) - 1 / 4) else
        5 * (1 / (4 * (1 / 2) ^ 3) - 1 / (4 * (7 / 10) ^ 3)) : ℝ) ^ (-(17 / 20 : ℝ))
      ≤ 1 * (9 / 16) ^ (-(17 / 20 : ℝ)) * 1 * (4 / 5) := by
  refine walled_life_free (F := F) (H := 1 / 2) (P := 1) (A := 1) (n := 3) (a₀ := 1 / 10)
    (growth.scale (c := 9 / 16) (by norm_num)) (by positivity) (by norm_num) zero_le_one
    (by norm_num) one_pos (by norm_num) (by norm_num) zero_le_one cut
    (fun t => {m | IsAxial F (1 / 2) 1 (cut t) m ∧ ∀ x, m.rate x (1, 1) = 0})
    (fun t _ => cut_meas t) (fun t _ m hm => hm) (wall_mem _)
    (fun t ht => (wall_cut ht.1 ht.2).symm) area_cut 2 (fun i => (i : ℝ) / 5) _ (by simp)
    steps_rise reached room ?_ ?_ ?_ ?_
  · intro i hi
    interval_cases i <;> norm_num
  · intro i hi
    obtain rfl : i = 0 := by omega
    norm_num
  · intro _
    rw [F_univ, power_eq (by norm_num), power_eq (by norm_num)]
    norm_num
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [F_univ, power_eq (by norm_num), power_eq (by norm_num)]
    norm_num

/-- `partly_walled_life` applied to the same wires with free contraction, for which the smaller
estimate at the start is also true. -/
theorem Example.partly_walled_life_applied :
    ∑ i ∈ Finset.range 2, ((i + 1 : ℕ) / 5 - (i : ℕ) / 5 : ℝ)
    * (if i = 0 then 5 * (1 / (4 * (7 / 10) ^ 3) - 9 / 64) else
        5 * (1 / (4 * (1 / 2) ^ 3) - 1 / (4 * (7 / 10) ^ 3)) : ℝ) ^ (-(17 / 20 : ℝ))
      ≤ 1 * 1 * (4 / 5) := by
  refine partly_walled_life (F := F) (H := 1 / 2) (P := 1) (A := 1) (n := 3) (a₀ := 1 / 10) growth
    one_pos (by norm_num) zero_le_one (by norm_num) one_pos (by norm_num) (by norm_num)
    zero_le_one cut (fun t => {m | IsAxial F (1 / 2) 1 (cut t) m}) (fun t _ => cut_meas t)
    (fun t _ m hm => hm) (wall_axial _) (fun t ht => (power_cut ht.1 ht.2).symm) area_cut 2
    (fun i => (i : ℝ) / 5) _ (by simp) steps_rise reached room ?_ ?_ ?_ ?_
  · intro i hi
    interval_cases i <;> norm_num
  · intro i hi
    obtain rfl : i = 0 := by omega
    norm_num
  · intro _
    rw [F_univ, wall_power _ (by norm_num), power_eq (by norm_num)]
    norm_num
  · intro i hi
    obtain rfl : i = 0 := by omega
    rw [F_univ, power_eq (by norm_num), power_eq (by norm_num)]
    norm_num

end Wires

/-! ## `Early.life` and `Transient.life`: primary creep whose rate has no bound at the start -/

/-- With numbers: `q = 1/2`, a redistribution time of 3 and a least time of 4 in steady creep leave
a least time of 2. The simpler bound is 4 - 3 = 1. -/
theorem Transient.Example.least_value : least (1 / (1 - 1 / 2)) 3 4 = 2 := by
  rw [least, show (1 : ℝ) / (1 - 1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast,
    Real.rpow_natCast, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul]
  <;> norm_num

/-- Primary creep: the creep rate over the rate of secondary creep at the time `t > 0`. It has no
bound near the time of loading. For `t ≤ 0` its value is 1. -/
def Example.fast (t : ℝ) : ℝ := 1 + 1 / √t

/-- The integral of `Example.fast` from the time 0 to the time `t ≥ 0`. -/
def Example.fastStrain (t : ℝ) : ℝ := t + 2 * √t

theorem Example.fast_pos (t : ℝ) : 0 < Example.fast t := by
  unfold Example.fast
  positivity

theorem Example.fast_measurable : Measurable Example.fast := by
  unfold Example.fast
  fun_prop

/-- The rate can be integrated from the time 0, although it has no bound there. -/
theorem Example.fast_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn Example.fast (Ioc a b) ∧
      ∫ t in Ioc a b, Example.fast t = Example.fastStrain b - Example.fastStrain a := by
  have hc : ContinuousOn Example.fastStrain (Icc a b) := by
    unfold Example.fastStrain
    fun_prop
  have hd : ∀ t ∈ Ioo a b, HasDerivAt Example.fastStrain (Example.fast t) t := fun t ht => by
    have h0 : 0 < t := ha.trans_lt ht.1
    refine ((hasDerivAt_id' t).add ((Real.hasDerivAt_sqrt h0.ne').const_mul 2)).congr_deriv ?_
    unfold Example.fast
    field_simp
  have i := intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun t _ => (Example.fast_pos t).le
  refine ⟨i, ?_⟩
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 i)

/-- One front of the length 1 with `C* = 1`, whose speed is `k` times `Example.fast`. -/
def Example.front (k T : ℝ) (hk : 0 ≤ k) (hT : 0 ≤ T) : Cracks Unit 1 T where
  ν := Transient.line 1
  C := fun _ => 1
  v := fun z => k * Example.fast z.1
  Ω := fun t => k * Example.fastStrain t
  C_nonneg := fun _ => zero_le_one
  v_nonneg := fun z => mul_nonneg hk (Example.fast_pos z.1).le
  length_le := fun s _ _ => by
    rw [Measure.prod_prod]
    simp
  v_int := Transient.line_integrable ((Example.fast_int le_rfl hT).1.const_mul k)
  power_int := by
    simp only [one_mul]
    exact Transient.line_integrable ((Example.fast_int le_rfl hT).1.const_mul k)
  balance := fun a b ha hab _ => by
    simp only [one_mul]
    rw [Transient.line_int zero_le_one (fun t => k * Example.fast t), integral_const_mul,
      (Example.fast_int ha hab).2]
    exact le_of_eq (by ring)

theorem Example.front_area {k T t : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) (ht : 0 ≤ t) :
    (Example.front k T hk hT).area t = k * Example.fastStrain t := by
  change ∫ z in Ioc 0 t ×ˢ univ, k * Example.fast z.1 ∂(Transient.line 1) = _
  rw [Transient.line_int zero_le_one (fun t => k * Example.fast t), integral_const_mul,
    (Example.fast_int le_rfl ht).2]
  simp [Example.fastStrain]

namespace Early

/-- A front of the length 1 with `C* = 1` and the growth constant `D = 1`, which grows `1 + 1 / √t`
times as fast as in steady creep. In the time 4 it grows by 8, in two steps of 4, and the integral
of the factor is also 8: the bound is reached. In steady creep the time would be 8. -/
theorem Example.life_applied :
    ∑ i ∈ Finset.range 2, (((i + 1 : ℕ) : ℝ) * 4 - (i : ℕ) * 4) * 1 ^ (-(17 / 20) : ℝ)
        ≤ 1 * 1 * ∫ t in (0 : ℝ)..4, (1 + 1 / √t) ∧
      ∫ t in (0 : ℝ)..4, (1 + 1 / √t) = 8 := by
  have s4 : Example.fastStrain 4 = 8 := by
    rw [Example.fastStrain, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  let e : Early Unit 1 (17 / 20) 1 4 Example.fast :=
    { Example.front 1 4 zero_le_one zero_le_four with law := fun z _ => by simp [Example.front] }
  have ar : ∀ t, 0 ≤ t → e.area t = 1 * Example.fastStrain t := fun t ht =>
    Example.front_area zero_le_one zero_le_four ht
  refine ⟨?_, ?_⟩
  · refine e.life one_pos (by norm_num) zero_le_one zero_le_four Example.fast_measurable
      (Example.fast_int le_rfl zero_le_four).1 (fun t _ => Example.fast_pos t) 2
      (fun i => (i : ℝ) * 4) (fun i => (i : ℝ) * 4) (fun _ => 1) (by simp) ?_ ?_ ?_ ?_
      (fun _ _ => one_pos) (fun _ _ => le_rfl) (fun i _ => by ring)
    · intro a b h
      exact mul_lt_mul_of_pos_right (by exact_mod_cast h) four_pos
    · rw [ar 4 zero_le_four, s4]
      norm_num
    · change _ ≤ 1 * Example.fastStrain 0
      simp [Example.fastStrain]
    · intro i _ t ht ha
      rw [ar t ht.1] at ha
      exact ha.le
  · rw [intervalIntegral.integral_of_le zero_le_four]
    refine (Example.fast_int le_rfl zero_le_four).2.trans ?_
    rw [s4]
    simp [Example.fastStrain]

end Early

namespace Transient

/-- The law of R5 with `q = 1/2`, `D = 1` and the redistribution time 3, for a front of the length 1
with `C* = 1`. Primary creep has the factor `h = 1 + 1 / √t`. The speed of the front is `4/5 h`,
which the law allows. In the time 9/4 the front grows by more than 4, and steady creep needs the
time 4 for a growth of 4. The integral of `h` is at least 2 by the theorem. Its value is 21/4. -/
theorem Example.life_applied :
    least (1 / (1 - 1 / 2)) 3 4 ≤ 9 / 4 + 2 * √(9 / 4) ∧
      4 - 3 ≤ least (1 / (1 - 1 / 2)) 3 4 := by
  have sq : √(9 / 4 : ℝ) = 3 / 2 := by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- the speed `4/5 h` is allowed: with `u = √t` the difference of the squares has no negative term
  have law : ∀ t ∈ Ioc (0 : ℝ) (9 / 4), 4 / 5 * Example.fast t
      ≤ 1 * (Example.fast t * tip 2 (Example.fastStrain t / 3) * 1) ^ (1 / 2 : ℝ) := fun t ht => by
    have h0 := Example.fast_pos t
    rw [one_mul, mul_one, ← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 < u ∧ t = u ^ 2 :=
      ⟨√t, Real.sqrt_pos.2 ht.1, (Real.sq_sqrt ht.1.le).symm⟩
    have gap : (1 + (u ^ 2 + 2 * u) / 3) ^ 2 - 1 = u * (u + 2) * (u ^ 2 + 2 * u + 6) / 9 := by ring
    rw [Example.fastStrain, tip, Example.fast, Real.sqrt_sq hu.le, Real.rpow_two, gap, ← sub_nonneg]
    have e : (1 + 1 / u) * ((1 + (u ^ 2 + 2 * u) / 3) ^ 2
          / (u * (u + 2) * (u ^ 2 + 2 * u + 6) / 9)) - (4 / 5 * (1 + 1 / u)) ^ 2
        = (1 + u) * (u ^ 3 * (9 * u + 20) + 26 * (u - 1) ^ 2 + 7)
          / (25 * (u ^ 2 * (u + 2) * (u ^ 2 + 2 * u + 6))) := by
      field_simp
      ring
    rw [e]
    positivity
  let e : Transient Unit 1 (1 / 2) 1 (9 / 4) 2 3 Example.fast Example.fastStrain :=
    { Example.front (4 / 5) (9 / 4) (by norm_num) (by norm_num) with
      r := fun z => Example.fastStrain z.1 / 3
      ratio := fun _ _ => le_rfl
      law := fun z hz => law z.1 hz }
  have ar : ∀ t, 0 ≤ t → e.area t = 4 / 5 * Example.fastStrain t := fun t ht =>
    Example.front_area (by norm_num) (by norm_num) ht
  have hm : Measurable Example.fastStrain := by
    unfold Example.fastStrain
    fun_prop
  have h := e.life one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)
    three_pos Example.fast_measurable (Example.fast_int le_rfl (by norm_num)).1
    (fun t _ => le_add_of_nonneg_right (by positivity)) hm (fun t ht => ?_) 2
    (fun i => (i : ℝ) * 2) (fun i => (i : ℝ) * 2) (fun _ => 1) (by simp)
    (fun a b h => mul_lt_mul_of_pos_right (by exact_mod_cast h) two_pos) ?_ ?_ ?_
    (fun _ _ => one_pos) (fun _ _ => le_rfl) (fun i _ => by ring)
  · norm_num [Finset.sum_range_succ, Example.fastStrain] at h ⊢
    exact h
  · rw [intervalIntegral.integral_of_le ht.1, (Example.fast_int le_rfl ht.1).2]
    simp [Example.fastStrain]
  · rw [ar _ (by norm_num), Example.fastStrain, sq]
    norm_num
  · change _ ≤ 4 / 5 * Example.fastStrain 0
    simp [Example.fastStrain]
  · intro i _ t ht ha
    rw [ar t ht.1] at ha
    exact ha.le

end Transient

end CrackLife
