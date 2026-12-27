module

public import Part4.Rings

/-!
# Tubes that meet the conditions of the theorems

A theorem whose conditions contradict each other says nothing. Here the theorems of this part are
applied to tubes that are written out in full, so their conditions can be met together. The creep
exponent is 2, which keeps the numbers simple.

* `graded`: inner radius 1, outer radius 2, the pressure 1 and the creep strength `r²`, four times
  as high at the outer surface as at the bore. The radial stress is `r − 2`.
* `plain`: the same tube with the strength 1 everywhere.
* `rings`: three rings between the radii 1, 2, 3 and 6 with the strengths 1, 2 and 4, and the same
  tube with one uniform layer of strength 3 from the radius 2.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set MeasureTheory

open Part1 Part2 Part3

namespace Part4.Example

theorem root_pos : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)

theorem root_sq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The powers of the radius for the exponent 2. -/
theorem power {s : ℝ} (hs : 0 < s) : s ^ (-(2 / (2 : ℝ)) - 1) = 1 / s ^ 2 ∧
    s ^ (-(2 / (2 : ℝ))) = 1 / s := by
  constructor
  · rw [show -(2 / (2 : ℝ)) - 1 = -2 by norm_num, Real.rpow_neg hs.le, Real.rpow_two, one_div]
  · rw [show -(2 / (2 : ℝ)) = -1 by norm_num, Real.rpow_neg hs.le, Real.rpow_one, one_div]

/-- The flow rule for the exponent 2 at a point where the axial stress is the mean of the others. -/
theorem flowRate_two {κ σr σt σz : ℝ} (hκ : 0 < κ) (hlt : σr < σt) (hz : σz = (σr + σt) / 2) :
    vonMises σr σt σz = √3 / 2 * (σt - σr) ∧ ∀ s, flowRate κ 2 σr σt σz s =
      3 * √3 / 4 * (σt - σr) / κ ^ 2 * (s - (σr + σt) / 2) := by
  have h3 := root_pos
  have hd : 0 < σt - σr := sub_pos.mpr hlt
  have hv : vonMises σr σt σz = √3 / 2 * (σt - σr) := by rw [hz, vonMises_planeStrain hlt.le]
  refine ⟨hv, fun s => ?_⟩
  rw [flowRate, hv, hz, Real.rpow_two]
  field_simp
  ring

/-! ## A tube that is graded through the wall -/

theorem graded_mises {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) :
    vonMises (r - 2) (2 * r - 2) ((3 * r - 4) / 2) = √3 / 2 * r := by
  rw [(flowRate_two one_pos (by linarith [hr.1]) (by ring)).1]
  ring

/-- **The steady state of the graded tube.** -/
theorem graded : IsSteadyTube 1 2 2 1 (fun r => r ^ 2) ∅ (fun r => r - 2) (fun r => 2 * r - 2)
    (fun r => (3 * r - 4) / 2) (fun r => 3 * √3 / 8 * (1 / r)) := by
  have flow : ∀ r ∈ Icc (1 : ℝ) 2, ∀ s,
      flowRate (r ^ 2) 2 (r - 2) (2 * r - 2) ((3 * r - 4) / 2) s =
        3 * √3 / 4 / r ^ 3 * (s - (3 * r - 4) / 2) := by
    intro r hr s
    have hr0 : 0 < r := one_pos.trans_le hr.1
    rw [(flowRate_two (by positivity) (by linarith) (by ring)).2]
    field_simp
    ring
  refine ⟨by fun_prop, ?_, fun r hr => ?_, by norm_num, by norm_num, fun r hr => ?_, fun r hr => ?_,
    fun r hr => ?_⟩
  · exact continuousOn_const.mul (continuousOn_const.div continuousOn_id fun r hr =>
      (one_pos.trans_le hr.1).ne')
  · have hr0 : r ≠ 0 := (one_pos.trans hr.1.1).ne'
    exact ((hasDerivAt_id r).sub_const 2).congr_deriv (by field_simp; ring)
  · have hr0 : r ≠ 0 := (one_pos.trans hr.1.1).ne'
    rw [flow r (Ioo_subset_Icc_self hr.1)]
    refine (((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr0).const_mul _).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  · have hr0 : r ≠ 0 := (one_pos.trans_le hr.1).ne'
    rw [flow r hr]
    field_simp
    ring
  · rw [flow r hr, sub_self, mul_zero]

theorem graded_pos : ∀ r ∈ Icc (1 : ℝ) 2, 0 < r ^ 2 := fun r hr => by
  have : 0 < r := one_pos.trans_le hr.1
  positivity

theorem graded_integrand {r : ℝ} (hr : r ∈ uIcc (1 : ℝ) 2) :
    r ^ 2 * r ^ (-(2 / (2 : ℝ)) - 1) = 1 := by
  rw [uIcc_of_le (by norm_num)] at hr
  have hr0 : 0 < r := one_pos.trans_le hr.1
  rw [(power hr0).1]
  field_simp

theorem graded_integrable :
    IntervalIntegrable (fun s => s ^ 2 * s ^ (-(2 / (2 : ℝ)) - 1)) volume 1 2 :=
  (intervalIntegrable_const (c := (1 : ℝ))).congr fun _ hr =>
    (graded_integrand (uIoc_subset_uIcc hr)).symm

theorem graded_strength : wallStrength 1 2 2 (fun r => r ^ 2) = 1 := by
  rw [wallStrength, intervalIntegral.integral_congr fun _ hr => graded_integrand hr]
  norm_num

/-- `C1a`, and with it `C1` and `C5a`: the axial force over `π` is that of the end caps. -/
theorem graded_force : ∫ r in (1 : ℝ)..2, 2 * r * ((3 * r - 4) / 2) = 1 := by
  have := (graded.axial_force one_pos (by norm_num) two_pos one_pos graded_pos countable_empty
    graded_integrable).2
  simpa using this

/-- `C2b`, and with it `C2a`: the bore creeps at the rate 3/4, so with the uniaxial ductility 12 and
a factor of 1/2 its damage is one after the time 8. The surface then has the hoop strain
3√3/4. -/
theorem graded_damage : ∫ _ in (0 : ℝ)..8, 3 * √3 / 8 * (1 / 2) / 2 = 3 * √3 / 4 := by
  have h3 := root_pos
  have := graded.surface_strain_of_damage (x := 1) (t := 8) (F := 1 / 2) (d := 12) one_pos
    (by norm_num) two_pos one_pos graded_pos countable_empty graded_integrable (by norm_num)
    (by norm_num) (by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, graded_mises ⟨le_rfl, by norm_num⟩,
        intervalIntegral.integral_const, Real.rpow_two]
      simp only [smul_eq_mul]
      field_simp
      rw [root_sq]
      norm_num)
  rw [this]
  ring

/-- `C4b` and `C4c`: at the radius 8/5 the triaxiality is `1/(2√3)`, half of that of the surface,
and Cocks and Ashby's factor there is at least its value at the surface. -/
theorem graded_factor : Real.sinh (2 * 1 / 3) / Real.sinh (2 * 1 * (1 / √3)) ≤
    Real.sinh (2 * 1 / 3) / Real.sinh (2 * 1 * (1 / (2 * √3))) := by
  have h3 := root_pos
  have hr : (8 / 5 : ℝ) ∈ Icc (1 : ℝ) 2 := by constructor <;> norm_num
  exact (graded.factor_ge_surface one_pos (by norm_num) two_pos one_pos graded_pos countable_empty
    graded_integrable hr (by
      rw [graded_mises hr]
      field_simp
      norm_num)).2.2.2.2.2.2 (Ioi 0) _
    (published_factors_antitone (p := 0) (q := 1) (by norm_num) one_pos).2.1
    (show 0 < 1 / (2 * √3) by positivity) (show 0 < 1 / √3 by positivity)

/-- `C4a`: at the outer surface the hoop stress is `2/√3` times the von Mises stress. -/
theorem graded_surface : (2 * 2 - 2) / vonMises (2 - 2) (2 * 2 - 2) ((3 * 2 - 4) / 2) = 2 / √3 :=
  (graded.free_surface one_pos (by norm_num) two_pos one_pos graded_pos countable_empty
    graded_integrable).2.2 fun _ s => s

/-- `C7a`: in a wall of one strength the ratio of radial to von Mises stress at the bore is `−1/√3`.
Here the strength rises from the bore to the surface, and the ratio is lower. -/
theorem graded_ratio :
    (1 - 2) / vonMises (1 - 2) (2 * 1 - 2) ((3 * 1 - 4) / 2) < -(1 / √3) := by
  have hr : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by constructor <;> norm_num
  have h := (graded.layer_ratio_le one_pos (by norm_num) two_pos one_pos graded_pos countable_empty
    graded_integrable hr).2.2 (by norm_num) fun s hs => by nlinarith [hs.1]
  refine h.trans_eq ?_
  rw [div_self two_ne_zero, Real.rpow_one]
  ring

/-- `C5` and `C7` with the constant `c = √3/2`: the radial stress rises by 1 through the wall, and
at the bore it is −1, below the −1/2 of a ring of one strength. -/
theorem graded_given :
    (2 : ℝ) - 2 - (1 - 2) = 2 / √3 * (√3 / 2) * wallStrength 1 2 2 (fun r => r ^ 2) ∧
      (1 : ℝ) - 2 ≤ -(1 / 2) := by
  have h3 := root_pos
  have he : ∀ r ∈ Icc (1 : ℝ) 2, √3 / 2 * r = √3 / 2 * r ^ 2 * r ^ (-(2 / (2 : ℝ))) := by
    intro r hr
    have hr0 : 0 < r := one_pos.trans_le hr.1
    rw [(power hr0).2]
    field_simp
  have hd : ∀ r ∈ Icc (1 : ℝ) 2,
      HasDerivAt (fun r : ℝ => r - 2) (2 / √3 * (√3 / 2 * r) / r) r := by
    intro r hr
    have hr0 : r ≠ 0 := (one_pos.trans_le hr.1).ne'
    exact ((hasDerivAt_id r).sub_const 2).congr_deriv (by field_simp)
  refine ⟨(cylinder_steady_state one_pos (by fun_prop) he hd).1 2 ⟨by norm_num, le_rfl⟩, ?_⟩
  have := graded_layer_radial_le (r := 1) one_pos two_pos (by positivity) (by fun_prop) he hd
    ⟨le_rfl, by norm_num⟩ (by norm_num) fun s hs => by nlinarith [hs.1]
  refine this.trans (le_of_eq ?_)
  rw [(power one_pos).2, (power two_pos).2]
  field_simp
  norm_num

/-- `C2`: a displacement `1/r + r/10`, whose two strains add up to 1/5 at every radius. The bound is
reached. -/
theorem strain_between :
    |2 * ((1 / 2 : ℝ) + 2 / 10) - 1 * (1 / 1 + 1 / 10)| ≤ 1 / 5 * (2 ^ 2 - 1 ^ 2) / 2 := by
  refine cylinder_strain_from_surface (u := fun r => 1 / r + r / 10)
    (du := fun r => -(1 / r ^ 2) + 1 / 10) one_pos one_le_two (fun r hr => ?_) (fun r hr => ?_) 1
    ⟨le_rfl, one_le_two⟩
  · have hr0 : r ≠ 0 := (one_pos.trans_le hr.1).ne'
    refine (((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr0).add
      ((hasDerivAt_id r).div_const 10)).congr_deriv ?_
    simp only [id]
    ring
  · have hr0 : r ≠ 0 := (one_pos.trans_le hr.1).ne'
    refine le_of_eq ?_
    rw [show -(1 / r ^ 2) + 1 / 10 + (1 / r + r / 10) / r = 1 / 5 by field_simp; ring]
    norm_num

/-! ## The same tube without the grading -/

/-- **The steady state of the plain tube.** -/
theorem plain : IsSteadyTube 1 2 2 1 (fun _ => 1) ∅ (fun r => 1 - 2 * (1 / r)) (fun _ => 1)
    (fun r => 1 - 1 / r) (fun r => 3 * √3 / 2 * (1 / r)) := by
  have flow : ∀ r ∈ Icc (1 : ℝ) 2, ∀ s, flowRate 1 2 (1 - 2 * (1 / r)) 1 (1 - 1 / r) s =
      3 * √3 / 2 / r * (s - (1 - 1 / r)) := by
    intro r hr s
    have hr0 : 0 < r := one_pos.trans_le hr.1
    rw [(flowRate_two one_pos (by linarith [one_div_pos.mpr hr0]) (by ring)).2]
    ring
  have inv : ∀ r ∈ Ioo (1 : ℝ) 2 \ ∅, HasDerivAt (fun r : ℝ => 1 / r) (-(1 / r ^ 2)) r := by
    intro r hr
    have hr0 : r ≠ 0 := (one_pos.trans hr.1.1).ne'
    exact ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr0).congr_deriv (by
      simp only [id]
      ring)
  have cont : ContinuousOn (fun r : ℝ => 1 / r) (Icc 1 2) :=
    continuousOn_const.div continuousOn_id fun r hr => (one_pos.trans_le hr.1).ne'
  refine ⟨continuousOn_const.sub (continuousOn_const.mul cont), continuousOn_const.mul cont,
    fun r hr => ?_, by norm_num, by norm_num, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact (((inv r hr).const_mul 2).const_sub 1).congr_deriv (by ring)
  · rw [flow r (Ioo_subset_Icc_self hr.1)]
    exact ((inv r hr).const_mul _).congr_deriv (by ring)
  · rw [flow r hr]
    ring
  · rw [flow r hr, sub_self, mul_zero]

theorem plain_integrable :
    IntervalIntegrable (fun s => (1 : ℝ) * s ^ (-(2 / (2 : ℝ)) - 1)) volume 1 2 := by
  refine ContinuousOn.intervalIntegrable fun s hs => ?_
  rw [uIcc_of_le one_le_two] at hs
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
    (Or.inl (one_pos.trans_le hs.1).ne'))).continuousWithinAt

theorem plain_strength : wallStrength 1 2 2 (fun _ => 1) = 1 / 2 := by
  simp only [wallStrength, one_mul]
  rw [ring_weight one_pos one_le_two two_pos, (power one_pos).2, (power two_pos).2]
  norm_num

/-- `C8`: the grading makes the wall creep four times as slowly. With a ductility of the surface
eight times lower it reaches a given damage in half the time of the plain tube. The factor is
Manjoine's first form. -/
theorem graded_time : 1 / surfaceDamageRate 2 2 1 (fun T _ => 1 / (3 * T)) (fun r => r ^ 2)
      (fun r => r - 2) (fun r => 2 * r - 2) (fun r => (3 * r - 4) / 2) /
    (1 / surfaceDamageRate 2 2 (8 * 1) (fun T _ => 1 / (3 * T)) (fun _ => 1)
      (fun r => 1 - 2 * (1 / r)) (fun _ => 1) (fun r => 1 - 1 / r)) = 1 / 2 := by
  have h3 := root_pos
  rw [surface_damage_time_ratio one_pos one_lt_two two_pos one_pos one_pos (by norm_num) one_pos
    (by positivity) graded_pos (fun _ _ => one_pos) countable_empty graded_integrable
    plain_integrable graded plain, graded_strength, plain_strength, Real.rpow_two]
  norm_num

/-! ## A tube of rings -/

/-- The strength of three rings. -/
noncomputable def stepped (r : ℝ) : ℝ := if r < 2 then 1 else if r < 3 then 2 else 4

/-- The strength of the same tube with one uniform layer. -/
noncomputable def layered (r : ℝ) : ℝ := if r < 2 then 1 else 3

/-- The edges of the rings. -/
def edge : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ => 6

/-- The strengths of the rings. -/
def strength : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | _ => 4

theorem edge_lt : ∀ j < 3, edge j < edge (j + 1) := by
  intro j hj
  interval_cases j <;> norm_num [edge]

theorem stepped_ring : ∀ j < 3, ∀ r ∈ Ioo (edge j) (edge (j + 1)), stepped r = strength j := by
  intro j hj r hr
  interval_cases j <;> simp only [edge] at hr <;> obtain ⟨h1, h2⟩ := hr <;>
    simp only [stepped, strength]
  · rw [ite_eq_left h2]
  · rw [ite_eq_right (not_lt.mpr h1.le), ite_eq_left h2]
  · rw [ite_eq_right (by linarith), ite_eq_right (not_lt.mpr h1.le)]

theorem layered_ring : ∀ j < 3, ∀ r ∈ Ioo (edge j) (edge (j + 1)),
    layered r = if j < 1 then strength j else 3 := by
  intro j hj r hr
  interval_cases j <;> simp only [edge] at hr <;> obtain ⟨h1, h2⟩ := hr <;>
    simp only [layered, strength]
  · rw [ite_eq_left h2]
    norm_num
  · rw [ite_eq_right (not_lt.mpr h1.le)]
    norm_num
  · rw [ite_eq_right (by linarith)]
    norm_num

theorem stepped_pos (r : ℝ) : 0 < stepped r := by
  unfold stepped
  split_ifs <;> norm_num

theorem layered_pos (r : ℝ) : 0 < layered r := by
  unfold layered
  split_ifs <;> norm_num

/-- The strengths are continuous but for the jumps at the edges of the rings. -/
theorem steps_continuous : ∀ r ∈ Ioo (1 : ℝ) 6 \ {2, 3},
    ContinuousAt stepped r ∧ ContinuousAt layered r := by
  intro r hr
  have h2 : r ≠ 2 := fun h => hr.2 (by simp [h])
  have h3 : r ≠ 3 := fun h => hr.2 (by simp [h])
  have below : ∀ c : ℝ, r < c → ∀ᶠ s in nhds r, s < c := fun c h => gt_mem_nhds h
  have above : ∀ c : ℝ, c < r → ∀ᶠ s in nhds r, ¬ s < c := fun c h =>
    (lt_mem_nhds h).mono fun s hs => not_lt.mpr hs.le
  rcases h2.lt_or_gt with h | h
  · constructor <;> refine (continuousAt_const (y := (1 : ℝ))).congr ?_ <;>
      filter_upwards [below 2 h] with s hs <;> simp [stepped, layered, hs]
  · refine ⟨?_, (continuousAt_const (y := (3 : ℝ))).congr ?_⟩
    · rcases h3.lt_or_gt with h' | h'
      · refine (continuousAt_const (y := (2 : ℝ))).congr ?_
        filter_upwards [above 2 h, below 3 h'] with s hs hs'
        simp only [stepped, hs, hs', ite_true, ite_false]
      · refine (continuousAt_const (y := (4 : ℝ))).congr ?_
        filter_upwards [above 2 h, above 3 h'] with s hs hs'
        simp only [stepped, hs, hs', ite_false]
    · filter_upwards [above 2 h] with s hs
      simp only [layered, hs, ite_false]

theorem stepped_integral : IntervalIntegrable
      (fun s => stepped s * s ^ (-(2 / (2 : ℝ)) - 1)) volume 1 6 ∧
    wallStrength 1 6 2 stepped = 3 / 2 := by
  obtain ⟨h1, h2⟩ := wallStrength_rings (n := 2) (N := 3) two_pos
    (by norm_num [edge]) edge_lt stepped_ring
  refine ⟨h1, h2.trans ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ringShare, edge, strength]
  rw [(power one_pos).2, (power two_pos).2, (power three_pos).2, (power (by norm_num)).2]
  norm_num

theorem layered_integral : IntervalIntegrable
    (fun s => layered s * s ^ (-(2 / (2 : ℝ)) - 1)) volume 1 6 :=
  (wallStrength_rings (n := 2) (N := 3) two_pos (by norm_num [edge]) edge_lt layered_ring).1

/-- `C5b`, `C5c`, `C6a` and `C6b` for a tube of three rings and the pressure `√3`. Both tubes have a
steady state, and in both the von Mises stress is 1 at the bore. The shares of the two rings of the
layer are equal, so the uniform layer has the mean strength 3. At the radius 5 the ring carries 4/5
and the uniform layer 3/5. The ring is four times as strong as the bore and has less stress, but its
reduced stress is the greater. -/
theorem rings : ∃ σr σt σz v σr' σt' σz' v' : ℝ → ℝ,
    IsSteadyTube 1 6 2 (√3) stepped {2, 3} σr σt σz v ∧
      IsSteadyTube 1 6 2 (√3) layered {2, 3} σr' σt' σz' v' ∧
      vonMises (σr 1) (σt 1) (σz 1) = 1 ∧ vonMises (σr 5) (σt 5) (σz 5) = 4 / 5 ∧
      vonMises (σr' 5) (σt' 5) (σz' 5) = 3 / 5 ∧ σt (3 / 2) = σt' (3 / 2) ∧
      vonMises (σr 1) (σt 1) (σz 1) * 1 ^ (2 / 2 : ℝ) <
        vonMises (σr 5) (σt 5) (σz 5) * 5 ^ (2 / 2 : ℝ) := by
  have h3 := root_pos
  have hsq := root_sq
  have hD : ({2, 3} : Set ℝ).Countable := (Set.toFinite _).countable
  have m1 : StronglyMeasurable stepped :=
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)).stronglyMeasurable
  have m2 : StronglyMeasurable layered :=
    (Measurable.ite measurableSet_Iio measurable_const measurable_const).stronglyMeasurable
  obtain ⟨i1, w1⟩ := stepped_integral
  obtain ⟨σr, σt, σz, v, h⟩ := exists_isSteadyTube (P := √3) (D := {2, 3}) one_pos
    (by norm_num : (1 : ℝ) < 6) two_pos h3 (fun r _ => stepped_pos r)
    (fun r hr => (steps_continuous r hr).1) m1 i1
  obtain ⟨σr', σt', σz', v', h'⟩ := exists_isSteadyTube (P := √3) (D := {2, 3}) one_pos
    (by norm_num : (1 : ℝ) < 6) two_pos h3 (fun r _ => layered_pos r)
    (fun r hr => (steps_continuous r hr).2) m2 layered_integral
  have mem1 : (1 : ℝ) ∈ Icc (1 : ℝ) 6 := by constructor <;> norm_num
  have mem5 : (5 : ℝ) ∈ Icc (1 : ℝ) 6 := by constructor <;> norm_num
  have e1 : vonMises (σr 1) (σt 1) (σz 1) = 1 := by
    rw [(h.solution one_pos (by norm_num) two_pos h3 (fun r _ => stepped_pos r) hD i1 1
      mem1).2.2.1, w1, (power one_pos).2, show stepped 1 = 1 by norm_num [stepped]]
    linear_combination (1 / 3) * hsq
  have e5 : vonMises (σr 5) (σt 5) (σz 5) = 4 / 5 := by
    rw [(h.solution one_pos (by norm_num) two_pos h3 (fun r _ => stepped_pos r) hD i1 5
      mem5).2.2.1, w1, (power (by norm_num)).2, show stepped 5 = 4 by norm_num [stepped]]
    linear_combination (4 / 15) * hsq
  obtain ⟨-, -, below, inside⟩ := uniform_layer_in_tube (x := edge) (k := strength) (N := 3)
    (m := 1) (kbar := 3) two_pos h3 (by norm_num [edge]) edge_lt (by norm_num)
    (fun j hj => by interval_cases j <;> norm_num [strength])
    (by
      simp only [Finset.sum_Ico_eq_sum_range, Nat.add_one_sub_one, Finset.sum_range_succ,
        Finset.sum_range_zero, ringShare, edge, strength]
      rw [(power two_pos).2, (power three_pos).2, (power (by norm_num)).2]
      norm_num)
    (fun r _ => stepped_pos r) (fun r _ => layered_pos r) stepped_ring layered_ring hD h h'
  have e5' := inside 2 (by norm_num) (by norm_num) 5 (by constructor <;> norm_num [edge])
  refine ⟨σr, σt, σz, v, σr', σt', σz', v', h, h', e1, e5, ?_,
    (below 0 one_pos (3 / 2) (by constructor <;> norm_num [edge])).2.2.1,
    (h.reduced_stress_lt_iff one_pos (by norm_num) two_pos h3 (fun r _ => stepped_pos r) hD i1 mem1
      mem5).mpr (by norm_num [stepped])⟩
  rw [e5] at e5'
  simp only [strength] at e5'
  linarith

end Part4.Example
