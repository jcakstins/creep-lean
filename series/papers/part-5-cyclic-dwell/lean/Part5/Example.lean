module

public import Part5.PlasticCycle

/-!
# Examples that meet the conditions of the theorems

A theorem whose conditions contradict each other says nothing. Here every theorem of this part that
has conditions is applied to a section, a slice or a cycle that is written out in full, so its
conditions can be met together. The modulus is 1 unless it is given.

* `section_followUp` is a section of two unlike slices with the follow-up factor 2. Each has half
  of the area. The harder slice starts at three times the stress of the softer one and creeps at
  5/9 of its rate at the same stress. `section_held` is such a section with its strain held.
* The Norton slices creep with the exponent 3. The layer creeps 8 times more slowly than the bulk,
  so its creep strength is twice the bulk's.
* `unloading` and `reloading` are the steps of the steady cycle of a slice with the yield stress 2
  in the elastic stress range 3, whose dwell takes off the stress 1/2.

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set Filter Topology

open Part1 Part2

namespace Part5.Example

/-! ## Two unlike slices -/

/-- The derivative of `b·exp (−(a t))`. -/
theorem decay (a b t : ℝ) :
    HasDerivAt (fun t => b * Real.exp (-(a * t))) (-(b * (a * Real.exp (-(a * t))))) t :=
  ((((hasDerivAt_id t).const_mul a).neg.exp).const_mul b).congr_deriv (by
    change b * (Real.exp (-(a * t)) * -(a * 1)) = _
    ring)

/-- What a slice with the stress `b·exp (−(a t))` has lost at the time `t`, times `q`. -/
noncomputable def lost (a b q t : ℝ) : ℝ := q * (b - b * Real.exp (-(a * t)))

theorem lost_deriv (a b q t : ℝ) :
    HasDerivAt (lost a b q) (q * (b * (a * Real.exp (-(a * t))))) t :=
  (((decay a b t).const_sub b).const_mul q).congr_deriv (by ring)

theorem lost_zero (a b q : ℝ) : lost a b q 0 = 0 := by simp [lost]

/-- A slice with a linear creep law in a dwell of the single-point model. -/
theorem linear_isDwell {a b z T : ℝ} (hz : 0 < z) :
    IsDwell 1 (fun _ => z) (fun s => z * a * s) b T (fun t => b * Real.exp (-(a * t))) := by
  refine ⟨by simp, fun t _ => (decay a b t).continuousAt.continuousWithinAt, fun t _ => ?_⟩
  refine (decay a b t).hasDerivWithinAt.congr_deriv ?_
  field_simp

/-- **Two unlike slices with the follow-up factor 2.** Their stresses are `exp (−t)` and
`3·exp (−t)`, and their creep rates `3s` and `5s/3` at the stress `s`. The softer slice carries the
plastic strain 2 of an earlier load step. -/
theorem section_followUp (T : ℝ) : IsFollowUpBars (fun _ => 1) (fun _ => 1 / 2)
    ![fun s => 3 * s, fun s => 5 / 3 * s] 2 ![2, 0] T
    (fun t => 5 - 2 * Real.exp (-(1 * t)))
    ![fun t => 1 * Real.exp (-(1 * t)), fun t => 3 * Real.exp (-(1 * t))]
    ![lost 1 1 3, lost 1 3 (5 / 3)] where
  followUp t _ := by
    simp [Fin.sum_univ_two]
    ring
  compat i t _ := by
    fin_cases i <;> simp [lost] <;> ring
  init i := by fin_cases i <;> simp [lost_zero]
  cont i := by
    fin_cases i
    · exact fun t _ => (lost_deriv 1 1 3 t).continuousAt.continuousWithinAt
    · exact fun t _ => (lost_deriv 1 3 (5 / 3) t).continuousAt.continuousWithinAt
  creep i t _ := by
    fin_cases i
    · exact (lost_deriv 1 1 3 t).hasDerivWithinAt.congr_deriv (by simp)
    · exact (lost_deriv 1 3 (5 / 3) t).hasDerivWithinAt.congr_deriv (by simp)

theorem one_pos_all : ∀ _ : Fin 2, (0 : ℝ) < 1 := fun _ => one_pos

theorem half_pos_all : ∀ _ : Fin 2, (0 : ℝ) < 1 / 2 := fun _ => by norm_num

theorem section_laws : ∀ i : Fin 2, ∀ s, 0 ≤ s →
    0 ≤ (![fun s => 3 * s, fun s => 5 / 3 * s] : Fin 2 → ℝ → ℝ) i s := by
  intro i s hs
  fin_cases i
  · exact mul_nonneg three_pos.le hs
  · exact mul_nonneg (by norm_num) hs

theorem section_tension (T : ℝ) : ∀ i : Fin 2, ∀ t ∈ Icc 0 T,
    0 ≤ (![fun t => 1 * Real.exp (-(1 * t)), fun t => 3 * Real.exp (-(1 * t))] :
      Fin 2 → ℝ → ℝ) i t := by
  intro i t _
  fin_cases i
  · exact mul_nonneg zero_le_one (Real.exp_pos _).le
  · exact mul_nonneg three_pos.le (Real.exp_pos _).le

/-- `F0`: the strain of this section is what a structure in series with it feeds back. -/
theorem followUp_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    (5 - 2 * Real.exp (-t)) - (5 - 2 * Real.exp (-0)) =
      (1 + 1 * 1 * 1 / 1 - 1) * (2 * Real.exp (-0) - 2 * Real.exp (-t)) / 1 :=
  (followUp_of_series (L := 1) (a := 1) (Ebar := 1) (C := 1)
    (ε := fun t => 5 - 2 * Real.exp (-t)) (S := fun t => 2 * Real.exp (-t)) one_pos one_pos
    one_pos zero_le_one fun t _ => by ring).1

/-- `F1`, `F2` and `F3` for the harder slice: what each says of its creep strain. -/
theorem creepStrain_applies {T t : ℝ} (ht : t ∈ Icc 0 T) :
    lost 1 3 (5 / 3) t = 2 * (1 - Real.exp (-t)) + 3 * (1 - Real.exp (-t)) ∧
      1 / 2 * lost 1 1 3 t + 1 / 2 * lost 1 3 (5 / 3) t = 2 * (2 * (1 - Real.exp (-t))) ∧
      lost 1 3 (5 / 3) t - (1 / 2 * lost 1 1 3 t + 1 / 2 * lost 1 3 (5 / 3) t) =
        3 * (1 - Real.exp (-t)) - 2 * (1 - Real.exp (-t)) := by
  have h1 := followUpBars_creepStrain_eq (section_followUp T) 1 ht
  have h2 := followUpBars_mean_creepStrain one_pos_all half_pos_all (section_followUp T) ht
  have h3 := followUpBars_excess one_pos_all half_pos_all (section_followUp T) 1 ht
  simp [Fin.sum_univ_two] at h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `F4`, `F5` and `F5a` for the harder slice. -/
theorem excess_applies {T t : ℝ} (ht : t ∈ Icc 0 T) (h0 : 0 < t) :
    lost 1 3 (5 / 3) t ≤ 2 + 3 ∧
      lost 1 3 (5 / 3) t - (1 / 2 * lost 1 1 3 t + 1 / 2 * lost 1 3 (5 / 3) t) ≤ 3 ∧
      lost 1 3 (5 / 3) t / (1 / 2 * lost 1 1 3 t + 1 / 2 * lost 1 3 (5 / 3) t) - 1 ≤
        3 / (2 * (2 * (1 - Real.exp (-t)))) := by
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1 := followUpBars_creepStrain_le one_pos_all half_pos_all one_le_two (section_tension T)
    (section_followUp T) 1 ht
  have h2 := followUpBars_excess_le one_pos_all half_pos_all two_pos section_laws
    (section_tension T) (section_followUp T) 1 ht
  have h3 := followUpBars_excess_share_le one_pos_all half_pos_all two_pos section_laws
    (section_tension T) (section_followUp T) 1 ht (by simp [Fin.sum_univ_two]; linarith)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one,
    neg_zero, Real.exp_zero, add_halves, div_one] at h1 h2 h3
  refine ⟨by linarith, h2, h3.trans_eq ?_⟩
  congr 1
  ring

/-- `F6`: the stress of the harder slice changes at the rate `(1 − 1/2)·4·exp (−t) − 5·exp (−t)`. -/
theorem stressRate_applies {T t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => 3 * Real.exp (-(1 * t)))
      ((1 - 1 / 2) * (4 * Real.exp (-t)) - 5 * Real.exp (-t)) (Ici t) t := by
  have h := followUpBars_stress_hasDeriv one_pos_all half_pos_all two_pos (section_followUp T) 1 ht
  refine (h.congr_deriv ?_ : _)
  simp [meanRate, Fin.sum_univ_two]
  ring

/-- `F1a`: two slices of a section with the follow-up factor 3. The softer one is at its yield
stress 1 and stays there, so it takes plastic strain. The harder one goes from 3 to 2. -/
theorem yielding_applies : (2 : ℝ) - (1 / 2 * 1 + 1 / 2 * 2) ≤ 3 := by
  have h := (inelasticStrain_of_dwell (E := fun _ => 1) (φ := fun _ => 1 / 2) (Zs := 3)
    (σ₀ := ![1, 3]) (σ₁ := ![1, 2]) (d := ![1, 2]) (Δε := 1) one_pos_all half_pos_all (by norm_num)
    (fun i => by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two]) 1).2.2
    (fun i => by fin_cases i <;> norm_num) (by norm_num)
  simpa [Fin.sum_univ_two] using h

/-- `F0a`: the same slices made alike are the single-point dwell with the factor 3. -/
theorem homogeneous_applies (T : ℝ) : IsFollowUpBars (fun _ : Fin 2 => 1) (fun _ => 1 / 2)
    (fun _ s => 3 * (1 / 3) * s) 3 (fun _ => 0) T
    (fun t => 2 * Real.exp (-(1 / 3 * t)) / 1 + 3 * (2 - 2 * Real.exp (-(1 / 3 * t))) / 1)
    (fun _ t => 2 * Real.exp (-(1 / 3 * t)))
    (fun _ t => 3 * (2 - 2 * Real.exp (-(1 / 3 * t))) / 1) :=
  homogeneous_isFollowUpBars one_pos half_pos_all three_pos (linear_isDwell three_pos)

/-- **Two unlike slices at a held strain.** The stresses are `exp (−t)` and `3·exp (−t/2)`. -/
theorem section_held (T : ℝ) : IsFollowUpBars (fun _ => 1) (fun _ => 1 / 2)
    ![fun s => 1 * s, fun s => 1 / 2 * s] 1 ![2, 0] T (fun _ => 3)
    ![fun t => 1 * Real.exp (-(1 * t)), fun t => 3 * Real.exp (-(1 / 2 * t))]
    ![lost 1 1 1, lost (1 / 2) 3 1] where
  followUp t _ := by simp
  compat i t _ := by
    fin_cases i <;> simp [lost]
    ring
  init i := by fin_cases i <;> simp [lost_zero]
  cont i := by
    fin_cases i
    · exact fun t _ => (lost_deriv 1 1 1 t).continuousAt.continuousWithinAt
    · exact fun t _ => (lost_deriv (1 / 2) 3 1 t).continuousAt.continuousWithinAt
  creep i t _ := by
    fin_cases i
    · exact (lost_deriv 1 1 1 t).hasDerivWithinAt.congr_deriv (by simp)
    · exact (lost_deriv (1 / 2) 3 1 t).hasDerivWithinAt.congr_deriv (by simp; ring)

/-- `F9`: each of them relaxes on its own. -/
theorem held_isDwell (T : ℝ) :
    IsDwell 1 (fun _ => 1) (fun s => 1 / 2 * s) 3 T (fun t => 3 * Real.exp (-(1 / 2 * t))) := by
  have h := followUpBars_isDwell_of_strainControl one_pos_all half_pos_all (section_held T) 1
  simpa using h

/-! ## The layer against the bulk in one dwell -/

/-- `H1` for these two slices, with the factor `q = 2`: at every instant the harder slice has at
least the creep strain of the softer one. -/
theorem more_applies {T t : ℝ} (ht : t ∈ Icc 0 T) :
    2 * (1 * Real.exp (-(1 * t))) ≤ 3 * Real.exp (-(1 / 2 * t)) ∧
      (1 - 1 * Real.exp (-(1 * t))) / 1 ≤ (3 - 3 * Real.exp (-(1 / 2 * t))) / 1 := by
  have hB : IsDwell 1 (fun _ => 1) (fun s => 1 * s) 1 T (fun t => 1 * Real.exp (-(1 * t))) := by
    simpa using linear_isDwell (a := 1) (b := 1) (T := T) one_pos
  have h := hardSlice_creep_ge (q := 2) one_pos one_pos
    (fun a b hab => by linarith : Monotone fun s : ℝ => 1 / 2 * s)
    (fun a b hab => by linarith : Monotone fun s : ℝ => 1 * s) (by norm_num)
    (fun s _ => by linarith) (fun s hs => by linarith) zero_le_one (by norm_num)
    (held_isDwell T) hB t ht
  exact ⟨h.1, h.2.2⟩

/-- The creep strength of the layer over the bulk's is 2. -/
theorem strength : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
  rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The Norton dwell of a slice of the layer. -/
theorem layer_isDwell {E s T : ℝ} (hE : 0 < E) (hs : 0 < s) :
    IsDwell E (fun _ => 1) (norton (1 / 8) 3) s T (nortonRelax E (1 / 8) 3 1 s) :=
  nortonRelax_isDwell hE (by norm_num) (by norm_num) one_pos hs

/-- The Norton dwell of the bulk from the stress 1. -/
theorem bulk_isDwell (T : ℝ) :
    IsDwell 1 (fun _ => 1) (norton 1 3) 1 T (nortonRelax 1 1 3 1 1) :=
  nortonRelax_isDwell one_pos one_pos (by norm_num) one_pos one_pos

/-- `H1a`: the layer has 3/2 times the modulus of the bulk and starts at twice its stress. -/
theorem criterion_applies {T t : ℝ} (ht : t ∈ Icc 0 T) :
    (1 - nortonRelax 1 1 3 1 1 t) / 1 ≤ (2 - nortonRelax (3 / 2) (1 / 8) 3 1 2 t) / (3 / 2) :=
  (nortonSlice_creep_ge (k := 8) (by norm_num) one_pos (by rw [strength]; norm_num) one_pos
    (by norm_num) (by norm_num) zero_le_one (by rw [strength]; norm_num)
    (layer_isDwell (by norm_num) two_pos) (bulk_isDwell T) t ht).2

/-- `H2`: the same layer from the stress of the bulk. -/
theorem less_applies {T t : ℝ} (ht : t ∈ Icc 0 T) :
    (1 - nortonRelax (3 / 2) (1 / 8) 3 1 1 t) / (3 / 2) ≤ (1 - nortonRelax 1 1 3 1 1 t) / 1 :=
  hardSlice_creep_le one_pos (by norm_num) (norton_properties (by norm_num) (by norm_num)).1
    (norton_properties zero_le_one (by norm_num)).1
    (norton_properties zero_le_one (by norm_num)).2.2
    (fun s hs => by
      rw [norton_of_nonneg hs, norton_of_nonneg hs]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hs _))
    zero_le_one le_rfl (layer_isDwell (by norm_num) one_pos) (bulk_isDwell T) t ht

/-- A slice that is twice as strong as the bulk in creep has the creep rate of the bulk at half of
its stress. -/
theorem layer_law : (fun s => norton 1 3 (s / 2)) = norton (1 / 8) 3 := by
  funext s
  unfold norton
  by_cases h : 0 ≤ s
  · rw [ite_eq_left h, ite_eq_left (by positivity), Real.div_rpow h two_pos.le]
    norm_num
    ring
  · push Not at h
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), show -(s / 2) = -s / 2 by ring,
      Real.div_rpow (by linarith) two_pos.le]
    norm_num
    ring

/-- `H3`, `H3a` and `H3b`: the layer from twice the start of the bulk follows the curve of the bulk
with stress and time doubled. -/
theorem scaled_applies {T t : ℝ} (ht : t ∈ Icc 0 T) :
    nortonRelax 1 (1 / 8) 3 1 2 t = 2 * nortonRelax 1 1 3 1 1 (t / 2) ∧
      (1 - nortonRelax 1 1 3 1 1 t) / 1 ≤ (2 * 1 - nortonRelax 1 (1 / 8) 3 1 2 t) / 1 ∧
      (2 * 1 - nortonRelax 1 (1 / 8) 3 1 2 t) / 1 ≤ 2 * ((1 - nortonRelax 1 1 3 1 1 t) / 1) := by
  have hp := norton_properties (A := 1) (n := 3) zero_le_one (by norm_num)
  refine scaledSlice_spec one_pos one_le_two hp.1 hp.2.2 zero_le_one (bulk_isDwell T) ?_ ht
  rw [layer_law, mul_one]
  exact layer_isDwell one_pos two_pos

/-- `H4d`: the layer has 3/2 times the modulus of the bulk and starts at 8/5 of its stress. Its
creep rate is at least that of the bulk exactly from the time 9/8 on, and up to then its creep
strain is below the bulk's. -/
theorem crossover_applies {T t : ℝ} (ht : t ∈ Icc 0 T) :
    (norton 1 3 (nortonRelax 1 1 3 1 1 t) ≤
        norton (1 / 8) 3 (nortonRelax (3 / 2 * 1) (1 / 8) 3 1 (8 / 5) t) ↔ 9 / 8 ≤ t) ∧
      (0 < t → t ≤ 9 / 8 →
        (8 / 5 - nortonRelax (3 / 2 * 1) (1 / 8) 3 1 (8 / 5) t) / (3 / 2 * 1) <
          (1 - nortonRelax 1 1 3 1 1 t) / 1) := by
  have h := slice_crossover (k := 8) (m := 3 / 2) one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by rw [strength]; norm_num) one_pos (by norm_num)
    (layer_isDwell (by norm_num) (by norm_num : (0 : ℝ) < 8 / 5)) (bulk_isDwell T) ht
  have e1 : (8 : ℝ) ^ ((3 - 1) / 3 : ℝ) = 4 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have e2 : (8 : ℝ) ^ (-1 / 3 : ℝ) = 1 / 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have e3 : (8 / 5 : ℝ) ^ (1 - 3 : ℝ) = 25 / 64 := by
    rw [show (1 - 3 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    norm_num
  have e4 : (4 * (25 / 64) - 1) / ((3 - 1) * 1 * 1 * (1 - 3 / 2 * (1 / 2))) = (9 / 8 : ℝ) := by
    norm_num
  rwa [e1, e2, e3, Real.one_rpow, e4] at h

/-- `H4e`: every dwell from there that is long enough ends with more creep strain in the layer. -/
theorem longDwell_applies : ∃ T₀, ∀ T ≥ T₀, (1 - nortonRelax 1 1 3 1 1 T) / 1 <
    (8 / 5 - nortonRelax (3 / 2) (1 / 8) 3 1 (8 / 5) T) / (3 / 2) := by
  obtain ⟨T₀, h⟩ := slice_ahead_in_long_dwell (EL := 3 / 2) (EB := 1) (AL := 1 / 8) (AB := 1)
    (n := 3) (σ0L := 8 / 5) (σ0B := 1) (by norm_num) one_pos (by norm_num) one_pos (by norm_num)
    (by norm_num) one_pos (by norm_num)
  exact ⟨T₀, fun T hT => h T hT _ _ (layer_isDwell (by norm_num) (by norm_num)) (bulk_isDwell T)⟩

/-- `H5a` and `H5b`: the layer with 3/2 times the modulus and twice the creep strength of the bulk
has at least the creep strain of the bulk in every dwell from twice its stress, and at most that
from 3/2 times its stress. -/
theorem complete_applies {T : ℝ} (hT : 0 ≤ T) :
    (1 - nortonRelax 1 1 3 1 1 T) / 1 ≤
        (2 - nortonRelax (3 / 2 * 1) (1 / 8) 3 1 2 T) / (3 / 2 * 1) ∧
      (3 / 2 - nortonRelax (3 / 2 * 1) (1 / 8) 3 1 (3 / 2) T) / (3 / 2 * 1) ≤
        (1 - nortonRelax 1 1 3 1 1 T) / 1 := by
  have h1 := (start_criterion_iff (E := 1) (A := 1) (n := 3) (m := 3 / 2) (k := 8) (σ0L := 2)
    (σ0B := 1) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) two_pos.le
    one_pos.le).1.2 (by rw [strength]; norm_num)
  have h2 := (start_criterion_iff (E := 1) (A := 1) (n := 3) (m := 3 / 2) (k := 8) (σ0L := 3 / 2)
    (σ0B := 1) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    one_pos.le).2.2 (by rw [strength]; norm_num)
  exact ⟨(nortonSlices_creep_le_iff (by norm_num) one_pos (by norm_num) one_pos (by norm_num)
      two_pos one_pos).2 h1 T hT _ _ (layer_isDwell (by norm_num) two_pos) (bulk_isDwell T),
    (nortonSlices_creep_le_iff one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
      one_pos (by norm_num)).2 h2 T hT _ _ (bulk_isDwell T)
      (layer_isDwell (by norm_num) (by norm_num))⟩

/-- `H5a`: from 8/5 of the stress of the bulk the layer is neither ahead in every dwell nor behind
in every dwell. -/
theorem between_applies :
    (¬ ∀ T, 0 ≤ T → ∀ σL σB : ℝ → ℝ,
        IsDwell (3 / 2) (fun _ => 1) (norton (1 / 8) 3) (8 / 5) T σL →
        IsDwell 1 (fun _ => 1) (norton 1 3) 1 T σB →
          (1 - σB T) / 1 ≤ (8 / 5 - σL T) / (3 / 2)) ∧
      ¬ ∀ T, 0 ≤ T → ∀ σB σL : ℝ → ℝ, IsDwell 1 (fun _ => 1) (norton 1 3) 1 T σB →
        IsDwell (3 / 2) (fun _ => 1) (norton (1 / 8) 3) (8 / 5) T σL →
          (8 / 5 - σL T) / (3 / 2) ≤ (1 - σB T) / 1 := by
  rw [nortonSlices_creep_le_iff (by norm_num) one_pos (by norm_num) one_pos (by norm_num)
      (by norm_num) one_pos,
    nortonSlices_creep_le_iff one_pos (by norm_num) one_pos (by norm_num) (by norm_num) one_pos
      (by norm_num)]
  refine ⟨fun h => absurd h.2 (not_le.2 ?_), fun h => absurd h.1 (by norm_num)⟩
  rw [norton_of_nonneg (by norm_num), norton_of_nonneg zero_le_one]
  norm_num

/-! ## The cycle -/

/-- **Unloading from the stress 1/2 through the range 3.** The slice yields in compression at 2. -/
theorem unloading : IsPlasticStep 1 2 (fun u => 3 - 3 * u) (fun u => max (-2) (1 / 2 - 3 * u))
    (fun u => min 0 (5 / 2 - 3 * u)) where
  cont := by fun_prop
  elastic u _ := by
    rcases le_total u (5 / 6) with h | h
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      norm_num
      ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      norm_num
      ring
  yield u hu := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hu.1])⟩
  up x _ y _ hxy _ := min_le_min_left _ (by linarith)
  down x hx y _ hxy h := by
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy := h y ⟨hlt, le_rfl⟩
    have : 1 / 2 - 3 * y > -2 := by
      by_contra hc
      rw [max_eq_left (by linarith)] at hy
      exact lt_irrefl _ hy
    rw [min_eq_left (by linarith : (0 : ℝ) ≤ 5 / 2 - 3 * y)]
    exact min_le_left _ _

/-- **Reloading from there.** The slice stays elastic and ends at the stress 1. -/
theorem reloading :
    IsPlasticStep 1 2 (fun u => 3 * u) (fun u => -2 + 3 * u) (fun _ => -(1 / 2)) where
  cont := by fun_prop
  elastic u _ := by ring
  yield u hu := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  up _ _ _ _ _ _ := le_rfl
  down _ _ _ _ _ _ := le_rfl

theorem falling (a b : ℝ) (hb : 0 ≤ b) : AntitoneOn (fun u : ℝ => a - b * u) (Icc 0 1) :=
  fun x _ y _ hxy => by
    have := mul_le_mul_of_nonneg_left hxy hb
    simp only
    linarith

theorem rising : MonotoneOn (fun u : ℝ => 3 * u) (Icc 0 1) := fun x _ y _ hxy => by
  simp only
  linarith

/-- `K0`: the stress after the unloading. -/
theorem step_applies : max (-2) (1 / 2 - 3 * 1) =
    clampY 2 (max (-2) (1 / 2 - 3 * 0) + 1 * (3 - 3 * 1 - (3 - 3 * 0))) :=
  (unloading.stress_eq one_pos (Or.inl (falling 3 3 (by norm_num)))).1

/-- `K0b` and `K5a`: this slice is in its steady cycle. It starts the dwell at 1, and the unloading
takes the plastic strain 1/2 in compression. -/
theorem cycle_applies : (-2 + 3 * 1 : ℝ) = nextStart 2 (1 * 3) 1 (1 / 2) ∧
    min 0 (5 / 2 - 3 * 1) - min 0 (5 / 2 - 3 * 0) = -((1 / 2) / 1 : ℝ) := by
  have h0 : max (-2) (1 / 2 - 3 * 0) = (1 : ℝ) - 1 / 2 := by norm_num
  have h1 : (-2 + 3 * 0 : ℝ) = max (-2) (1 / 2 - 3 * 1) := by norm_num
  exact ⟨nextStart_of_plasticSteps one_pos unloading reloading (falling 3 3 (by norm_num)) rising
      (by norm_num) (by norm_num) h0 h1,
    (steadyCycle_plastic (E := 1) (Δε := 3) one_pos (by norm_num) (by norm_num) (by norm_num)
      unloading reloading (falling 3 3 (by norm_num)) rising (by norm_num) (by norm_num)
      (by rw [h0]; norm_num) h1).2.1⟩

/-- `K0a` and `K0c`: the same slice with follow-up. Its dwell takes off the stress 1/4 while the
strain grows by 1/4. The next dwell starts at 1 again, for every way of unloading that the laws of
plasticity allow. -/
theorem followUpCycle_applies : ∃ σ p : ℝ → ℝ, σ 0 = 3 / 4 ∧
    IsPlasticStep 1 2 (fun u => 13 / 4 - 13 / 4 * u) σ p ∧ σ 1 = -2 ∧
      (-2 + 3 * 1 : ℝ) = nextStart 2 (1 * 3) 1 (1 / 4 + 1 * (1 / 4)) := by
  obtain ⟨σ, p, h0, h⟩ := exists_isPlasticStep (E := 1) (σy := 2) (s := 3 / 4)
    (e := fun u => 13 / 4 - 13 / 4 * u) one_pos (by rw [abs_of_pos] <;> norm_num) (by fun_prop)
    (falling _ _ (by norm_num))
  have h1 : σ 1 = -2 := by
    rw [(h.stress_eq one_pos (Or.inl (falling _ _ (by norm_num)))).1, h0]
    norm_num [clampY]
  exact ⟨σ, p, h0, h, h1, nextStart_of_followUp one_pos h reloading (falling _ _ (by norm_num))
    rising (by norm_num) (by norm_num) (by rw [h0]; norm_num) (by rw [h1]; norm_num)⟩

/-- `K3e`: a start that repeats when the dwell takes off 1/2 is the range less the yield stress. -/
theorem repeat_applies : (1 : ℝ) = min 2 (3 - 2) :=
  steadyStart_of_repeat (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [nextStart, clampY])

/-- The start-of-dwell stresses of a slice with the yield stress 2 in the range 3. Each dwell takes
off a quarter of the stress. They are 2, 3/2, 9/8, 1, 1 and so on. -/
noncomputable def quarterStart : ℕ → ℝ
  | 0 => 2
  | k + 1 => max (quarterStart k - quarterStart k / 4) (3 - 2)

/-- `K3`: they tend to 1. -/
theorem fall_applies : Tendsto quarterStart atTop (𝓝 (max (3 - 2) 0)) :=
  (startStress_tendsto (ρ := fun x => x / 4) (fun x hx => by positivity) (fun x hx => by linarith)
    (fun ℓ hℓ => ⟨ℓ / 4, by positivity, fun x hx => by linarith⟩) (by norm_num [quarterStart])
    (by norm_num [quarterStart]) fun _ => rfl).2

/-- The start-of-dwell stresses of a slice that creeps in proportion to its stress. -/
noncomputable def linearStart : ℕ → ℝ
  | 0 => 2
  | k + 1 => nextStart 2 3 (linearStart k)
      (linearStart k - linearStart k * Real.exp (-(1 / 5 * 1)))

/-- `K3a` and `K3b` for this slice, with dwells of the length 1. -/
theorem steady_applies : Tendsto linearStart atTop (𝓝 (max 0 (min 2 (3 - 2)))) :=
  (startStress_tendsto_steady (E := 1) (T := 1) (f := fun s => 1 / 5 * s)
    (S := fun x t => x * Real.exp (-(1 / 5 * t))) one_pos one_pos
    (fun a b hab => by linarith : Monotone fun s : ℝ => 1 / 5 * s) (by norm_num)
    (fun x hx => by positivity)
    (fun x _ => by simpa using linear_isDwell (a := 1 / 5) (b := x) (T := 1) one_pos)
    two_pos (by norm_num) (by norm_num [linearStart]) (by norm_num [linearStart]) fun _ => rfl).1

/-- The start-of-dwell stresses of a slice of the layer with Norton creep. -/
noncomputable def nortonStart : ℕ → ℝ
  | 0 => 2
  | k + 1 => nextStart 2 3 (nortonStart k)
      (nortonStart k - nortonFrom 1 (1 / 8) 3 (nortonStart k) 1)

/-- `K3c` for this slice. -/
theorem nortonSteady_applies : Tendsto nortonStart atTop (𝓝 (max 0 (min 2 (3 - 2)))) :=
  (nortonStart_tendsto_steady one_pos (by norm_num) (by norm_num) one_pos two_pos (by norm_num)
    (by norm_num [nortonStart]) (by norm_num [nortonStart]) fun _ => rfl).1

/-- `K4`: a slice that loses half of its stress in every dwell and never yields in compression. -/
theorem once_applies (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k / 2 ≤ (1 / 2) ^ 0 :=
  (total_drop_le (E := 1) (s := fun k => (1 / 2 : ℝ) ^ k) (ρ := fun k => (1 / 2 : ℝ) ^ k / 2)
    one_pos (fun k => by rw [pow_succ]; ring) (fun k => by positivity) N).1

/-- `K6`: a slice of the layer with 3/2 times the modulus, twice the creep strength and three times
the yield stress of the bulk, in the elastic stress ranges 4 and 3 of the bulk yield stress. It has
at least the creep strain of the bulk in the first and at most that of the bulk in the second. -/
theorem regions_apply {T : ℝ} (hT : 0 ≤ T) :
    (1 - nortonRelax 1 1 3 1 1 T) / 1 ≤
        (3 - nortonRelax (3 / 2 * 1) (1 / 8) 3 1 3 T) / (3 / 2 * 1) ∧
      (3 / 2 - nortonRelax (3 / 2 * 1) (1 / 8) 3 1 (3 / 2) T) / (3 / 2 * 1) ≤
        (1 - nortonRelax 1 1 3 1 1 T) / 1 := by
  have b1 : max 0 (min (1 : ℝ) (4 - 1)) = 1 := by norm_num
  have l1 : max 0 (min (3 : ℝ) (3 / 2 * 4 - 3)) = 3 := by norm_num
  have b2 : max 0 (min (1 : ℝ) (3 - 1)) = 1 := by norm_num
  have l2 : max 0 (min (3 : ℝ) (3 / 2 * 3 - 3)) = 3 / 2 := by norm_num
  have bulk := bulk_isDwell T
  have high := layer_isDwell (E := 3 / 2 * 1) (s := 3) (T := T) (by norm_num) (by norm_num)
  have low := layer_isDwell (E := 3 / 2 * 1) (s := 3 / 2) (T := T) (by norm_num) (by norm_num)
  have h1 := (steadyCycle_regions (A := 1) (n := 3) (m := 3 / 2) (k := 8) (σB := 1) (σy := 3)
    (R := 4) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) one_pos hT
    (by rw [b1]; exact bulk) (by rw [l1]; exact high)).2
    (by rw [strength]; norm_num) (by rw [strength]; norm_num)
  have h2 := (steadyCycle_regions (A := 1) (n := 3) (m := 3 / 2) (k := 8) (σB := 1) (σy := 3)
    (R := 3) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) one_pos hT
    (by rw [b2]; exact bulk) (by rw [l2]; exact low)).1
    (by rw [strength]; norm_num) (by rw [strength]; norm_num)
  rw [bulk.init, high.init] at h1
  rw [bulk.init, low.init] at h2
  exact ⟨h1, h2⟩

/-- `K6a`: the same slice in the elastic stress range 19/6 of the bulk yield stress, between the two
ranges of `K6`. It starts at 7/4 and the bulk at 1. It has less creep strain than the bulk in some
dwells and more in others. -/
theorem between_ranges_apply :
    (∃ T, 0 ≤ T ∧ ∃ sL sB : ℝ → ℝ,
      IsDwell (3 / 2 * 1) (fun _ => 1) (norton (1 / 8) 3) (7 / 4) T sL ∧
      IsDwell 1 (fun _ => 1) (norton 1 3) 1 T sB ∧
      (sL 0 - sL T) / (3 / 2 * 1) < (sB 0 - sB T) / 1) ∧
    ∃ T, 0 ≤ T ∧ ∃ sL sB : ℝ → ℝ,
      IsDwell (3 / 2 * 1) (fun _ => 1) (norton (1 / 8) 3) (7 / 4) T sL ∧
      IsDwell 1 (fun _ => 1) (norton 1 3) 1 T sB ∧
      (sB 0 - sB T) / 1 < (sL 0 - sL T) / (3 / 2 * 1) := by
  have h := steadyCycle_between (E := 1) (A := 1) (n := 3) (m := 3 / 2) (k := 8) (σB := 1)
    (σy := 3) (R := 19 / 6) one_pos one_pos (by norm_num) (by norm_num) (by norm_num) one_pos
    (by rw [strength]; norm_num) (by rw [strength]; norm_num) (by rw [strength]; norm_num)
  have l : max 0 (min (3 : ℝ) (3 / 2 * (19 / 6) - 3)) = 7 / 4 := by norm_num
  have b : max 0 (min (1 : ℝ) (19 / 6 - 1)) = 1 := by norm_num
  rw [l, b] at h
  exact h

end Part5.Example
