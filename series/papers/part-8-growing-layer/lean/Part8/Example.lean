module

public import Part8.GrowingMetal
public import Part8.Layer

/-!
# Examples that meet the conditions of the theorems

A theorem whose conditions contradict each other says nothing. Here every theorem of this part is
applied to a body or a section that is written out in full, so its conditions can be met together.

* The section has the same area of metal and of layer and the mean stress 1. The finished layer is
  three times as stiff as the metal and creeps three times as slowly. In `forming` its modulus grows
  under load, in `formed` it is there from the first hour with the stress of the metal, and in
  `finished` it was there before the load, with an elastic start.
* In `flowing_again` the finished layer was there before a load above the yield stress of the metal,
  which then flows again. In `soft` the layer creeps faster than the metal.
* The body is a point in shear whose modulus of elasticity and of hardening grow, and which creeps
  and yields at the same time. In `softening` it does not harden and its yield stress falls.

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set Filter Topology MeasureTheory Part7
open scoped InnerProductSpace

namespace Part8.Example

/-! ## A section with a layer -/

theorem share_half : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num

/-- The derivative of `exp (-(a t))`. -/
theorem decay (a t : ℝ) :
    HasDerivAt (fun t => Real.exp (-(a * t))) (-(a * Real.exp (-(a * t)))) t := by
  exact (((hasDerivAt_id t).const_mul a).neg.exp).congr_deriv (by simp [mul_comm])

theorem decay_le_one {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : Real.exp (-(a * t)) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ha ht))

/-- One over the modulus of the layer that forms: 1 at the start, as in the metal, and in the end
1/3. -/
noncomputable def compliance (t : ℝ) : ℝ := 1 / 3 + 2 / 3 * Real.exp (-(1 / 2 * t))

theorem compliance_antitone : Antitone compliance := fun t z htz => by
  have := Real.exp_le_exp.2 (show -(1 / 2 * z) ≤ -(1 / 2 * t) by linarith)
  simp only [compliance]
  linarith

theorem compliance_ge (t : ℝ) : 1 / 3 ≤ compliance t := by
  have := Real.exp_pos (-(1 / 2 * t))
  simp only [compliance]
  linarith

/-- The stress of a layer that starts at the mean stress and goes to 3/2 at the pace `a`. -/
noncomputable def layerStress (a t : ℝ) : ℝ := 3 / 2 - 1 / 2 * Real.exp (-(a * t))

theorem layerStress_mem {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : layerStress a t ∈ Icc 1 (3 / 2) := by
  have h1 := decay_le_one ha ht
  have h2 := Real.exp_pos (-(a * t))
  constructor <;> simp only [layerStress] <;> linarith

theorem layerStress_deriv (a t : ℝ) :
    HasDerivAt (layerStress a) (a / 2 * Real.exp (-(a * t))) t :=
  (((decay a t).const_mul (1 / 2)).const_sub (3 / 2)).congr_deriv (by ring)

/-- The creep rate of the layer that forms. -/
noncomputable def formingRate (t : ℝ) : ℝ :=
  1 / 2 + Real.exp (-(1 / 2 * t)) * (1 - Real.exp (-(1 / 2 * t))) / 6

/-- The creep strain of the layer that forms. -/
noncomputable def formingCreep (t : ℝ) : ℝ :=
  t / 2 - Real.exp (-(1 / 2 * t)) / 3 + Real.exp (-(1 / 2 * t)) ^ 2 / 6

/-- The strain of the section whose layer forms. -/
noncomputable def formingStrain (t : ℝ) : ℝ := t / 2 - Real.exp (-(1 / 2 * t)) / 2

theorem formingCreep_deriv (t : ℝ) : HasDerivAt formingCreep (formingRate t) t :=
  ((((hasDerivAt_id t).div_const 2).sub ((decay (1 / 2) t).div_const 3)).add
    (((decay (1 / 2) t).pow 2).div_const 6)).congr_deriv (by simp only [formingRate]; ring)

/-- **A layer that forms under load.** The metal creeps at the rate of its stress. -/
theorem forming (T : ℝ) : IsLayered (1 / 2) 1 T (fun _ => 1) compliance
    formingStrain (fun t => 1 / 2 + Real.exp (-(1 / 2 * t)) / 4)
    (fun t => 2 - layerStress (1 / 2) t) (layerStress (1 / 2))
    (fun t => 1 / 2 / 2 * Real.exp (-(1 / 2 * t))) (fun t => 2 - layerStress (1 / 2) t)
    formingRate := by
  have hε : ∀ t, HasDerivAt formingStrain
      (1 / 2 + Real.exp (-(1 / 2 * t)) / 4) t := fun t =>
    (((hasDerivAt_id t).div_const 2).sub ((decay (1 / 2) t).div_const 2)).congr_deriv (by ring)
  exact
    { share := share_half
      posB := fun _ => one_pos
      posL := fun t => by linarith [compliance_ge t]
      equil := fun t _ => by ring
      contε := fun t _ => (hε t).continuousAt.continuousWithinAt
      contσ := fun t _ => (layerStress_deriv _ t).continuousAt.continuousWithinAt
      rateε := fun t _ => (hε t).hasDerivWithinAt
      rateσ := fun t _ => (layerStress_deriv _ t).hasDerivWithinAt
      layer := fun t _ => by simp only [compliance, formingRate]; ring
      metal := fun t _ => by simp only [layerStress]; ring }

/-- **The finished layer from the first hour, with the stress of the metal at the start.** -/
theorem formed (T : ℝ) : IsLayered (1 / 2) 1 T (fun _ => 1) (fun _ => 1 / 3)
    (fun t => t / 2) (fun _ => 1 / 2) (fun t => 2 - layerStress 1 t) (layerStress 1)
    (fun t => 1 / 2 * Real.exp (-(1 * t))) (fun t => 2 - layerStress 1 t)
    (fun t => layerStress 1 t / 3) :=
  { share := share_half
    posB := fun _ => one_pos
    posL := fun _ => by norm_num
    equil := fun t _ => by ring
    contε := by fun_prop
    contσ := fun t _ => (layerStress_deriv _ t).continuousAt.continuousWithinAt
    rateε := fun t _ => ((hasDerivAt_id t).div_const 2).hasDerivWithinAt
    rateσ := fun t _ => (layerStress_deriv _ t).hasDerivWithinAt
    layer := fun t _ => by simp only [layerStress]; ring
    metal := fun t _ => by simp only [layerStress]; ring }

/-- **The finished layer that was there before the load.** Its elastic stress, 3/2, is also its
steady stress. -/
theorem finished (T : ℝ) : IsLayered (1 / 2) 1 T (fun _ => 1) (fun _ => 1 / 3)
    (fun t => t / 2) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 3 / 2) (fun _ => 0)
    (fun _ => 1 / 2) (fun _ => 1 / 2) :=
  { share := share_half
    posB := fun _ => one_pos
    posL := fun _ => by norm_num
    equil := fun t _ => by norm_num
    contε := by fun_prop
    contσ := continuousOn_const
    rateε := fun t _ => ((hasDerivAt_id t).div_const 2).hasDerivWithinAt
    rateσ := fun t _ => hasDerivWithinAt_const _ _ _
    layer := fun t _ => by norm_num
    metal := fun t _ => by norm_num }

/-- The conditions of `W10` hold for the layer that forms. -/
theorem stress_applies (T : ℝ) : ∀ t ∈ Icc 0 T, layerStress (1 / 2) t ∈ Icc 1 (3 / 2) :=
  (forming T).stress (fB := id) (by norm_num [layerStress]) monotone_id (fun _ _ => rfl)
    (by norm_num)
    (fun t ht h => absurd h (not_lt.2 (layerStress_mem (by norm_num) ht.1).1))
    fun t ht h => absurd h (not_lt.2 (layerStress_mem (by norm_num) ht.1).2)

theorem formingCreep_cont (T : ℝ) : ContinuousOn formingCreep (Icc 0 T) :=
  fun t _ => (formingCreep_deriv t).continuousAt.continuousWithinAt

/-- The conditions of `W11` hold for the layer that forms. -/
theorem lag_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    formingStrain t - formingStrain 0 - (formingCreep t - formingCreep 0) ∈
      Icc (compliance t * (layerStress (1 / 2) t - 1))
        (compliance 0 * (3 / 2 - 1) - compliance t * (3 / 2 - layerStress (1 / 2) t)) :=
  (forming T).lag (by norm_num [layerStress]) (stress_applies T)
  compliance_antitone (formingCreep_cont T) fun t _ => (formingCreep_deriv t).hasDerivWithinAt

/-- The conditions of `W12` hold for the layer that forms. -/
theorem creep_le_plain_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    formingCreep t - formingCreep 0 ≤ formingStrain t - formingStrain 0 ∧
      formingStrain t - formingStrain 0 ≤ t * 1 := (forming T).creep_le_plain (fB := id)
  (by norm_num [layerStress]) monotone_id (fun _ _ => rfl) (stress_applies T) antitone_const
  compliance_antitone (formingCreep_cont T) fun t _ => (formingCreep_deriv t).hasDerivWithinAt

/-- The conditions of `W13` hold for the layer that forms, with the ductility `δ`. -/
theorem damage_applies {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) :
    formingCreep T / δ - formingCreep 0 / δ ≤ (formingStrain T - formingStrain 0) / δ ∧
      formingCreep T / δ - formingCreep 0 / δ ≤ T * 1 / δ := (forming T).damage (fB := id)
  (D := fun t => formingCreep t / δ) (q := formingRate) (by norm_num [layerStress]) hT monotone_id
  (fun _ _ => rfl) (stress_applies T) antitone_const compliance_antitone (formingCreep_cont T)
  (fun t _ => (formingCreep_deriv t).hasDerivWithinAt) (fun _ _ => le_rfl) hδ
  ((formingCreep_cont T).div_const δ)
  fun t _ => ⟨_, le_rfl, ((formingCreep_deriv t).div_const δ).hasDerivWithinAt⟩

theorem third_monotone : Monotone fun x : ℝ => x / 3 := fun _ _ h => by
  simp only
  linarith

/-- The creep strain of the layer in `formed`. -/
noncomputable def formedCreep (t : ℝ) : ℝ := t / 2 + Real.exp (-(1 * t)) / 6

theorem formedCreep_deriv (t : ℝ) : HasDerivAt formedCreep (layerStress 1 t / 3) t :=
  (((hasDerivAt_id t).div_const 2).add ((decay 1 t).div_const 6)).congr_deriv
    (by simp only [layerStress]; ring)

/-- The conditions of `W14` hold for `formed` and `finished`. -/
theorem excess_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    layerStress 1 t ≤ 3 / 2 ∧ formedCreep t - formedCreep 0 ≤ t / 2 - 0 / 2 ∧
      t / 2 - 0 / 2 - (formedCreep t - formedCreep 0) ≤
        (1 / 3 + 1 * (1 / 2) / (1 - 1 / 2)) * (3 / 2 - layerStress 1 0) :=
  (formed T).excess (finished T) (fB := id)
  (fL := fun _ x => x / 3) monotone_id (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => third_monotone)
  (fun _ _ => rfl) (fun _ _ => by norm_num) (by norm_num [layerStress])
  (C' := fun t => t / 2)
  (fun t _ => (formedCreep_deriv t).continuousAt.continuousWithinAt) (by fun_prop)
  (fun t _ => (formedCreep_deriv t).hasDerivWithinAt)
  fun t _ => ((hasDerivAt_id t).div_const 2).hasDerivWithinAt

/-- The conditions of `W15` hold for `forming` and `finished`. -/
theorem whole_life_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    layerStress (1 / 2) t ≤ 3 / 2 ∧
      t / 2 - 0 / 2 - (formingCreep t - formingCreep 0) ≤
        (1 / 3 + 1 * (1 / 2) / (1 - 1 / 2)) * (3 / 2 - 1) + (compliance 0 - 1 / 3) * (3 / 2 - 1) :=
  (forming T).whole_life (finished T) (fB := id)
  (fL := fun _ x => x / 3) (by norm_num [layerStress]) (by norm_num) (stress_applies T)
  compliance_antitone compliance_ge monotone_id (fun _ _ => rfl) (fun _ _ => rfl)
  (fun _ _ => third_monotone)
  (fun t ht => by
    have h1 := decay_le_one (a := 1 / 2) (by norm_num) ht.1
    have h2 := Real.exp_pos (-(1 / 2 * t))
    simp only [layerStress, formingRate]
    nlinarith)
  (fun _ _ => by norm_num)
  (fun _ _ x hx => by
    simp only [id]
    rw [le_div_iff₀ (by norm_num)]
    linarith)
  (formingCreep_cont T) (C' := fun t => t / 2) (by fun_prop)
  (fun t _ => (formingCreep_deriv t).hasDerivWithinAt)
  fun t _ => ((hasDerivAt_id t).div_const 2).hasDerivWithinAt

/-- The conditions of `W26` hold for `formed`: its layer starts below its steady stress. -/
theorem finished_creep_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    layerStress 1 0 ≤ layerStress 1 t ∧ formedCreep t - formedCreep 0 ≤ t / 2 - 0 / 2 ∧
      t / 2 - 0 / 2 ≤ t * 1 := (formed T).finished_creep_le_plain (fB := id) (s := 3 / 2)
  (by norm_num [layerStress]) monotone_id (fun _ _ => rfl) (fun _ _ h => by linarith)
  (fun t _ => (formedCreep_deriv t).continuousAt.continuousWithinAt)
  fun t _ => (formedCreep_deriv t).hasDerivWithinAt

/-- The stress of a finished layer whose metal flows again. It falls from 7/4 to the steady stress
3/2. -/
noncomputable def fallingStress (t : ℝ) : ℝ := 3 / 2 + 1 / 4 * Real.exp (-(2 / 3 * t))

/-- The creep strain of that layer. -/
noncomputable def fallingCreep (t : ℝ) : ℝ := t / 2 - 1 / 8 * Real.exp (-(2 / 3 * t))

/-- The plastic strain that its metal does after the load has come. -/
noncomputable def secondFlow (t : ℝ) : ℝ := 1 / 6 - 1 / 6 * Real.exp (-(2 / 3 * t))

theorem fallingStress_deriv (t : ℝ) :
    HasDerivAt fallingStress (-(1 / 6 * Real.exp (-(2 / 3 * t)))) t :=
  (((decay (2 / 3) t).const_mul (1 / 4)).const_add (3 / 2)).congr_deriv (by ring)

theorem fallingCreep_deriv (t : ℝ) : HasDerivAt fallingCreep (fallingStress t / 3) t :=
  (((hasDerivAt_id t).div_const 2).sub ((decay (2 / 3) t).const_mul (1 / 8))).congr_deriv
    (by simp only [fallingStress]; ring)

theorem secondFlow_deriv (t : ℝ) : HasDerivAt secondFlow (1 / 9 * Real.exp (-(2 / 3 * t))) t :=
  (((decay (2 / 3) t).const_mul (1 / 6)).const_sub (1 / 6)).congr_deriv (by ring)

/-- **A finished layer whose metal flows again.** The metal hardens: its yield stress is `1/4 + 3/2
p` after the plastic strain `p`. As the layer relaxes, the metal takes over the load, flows and
creeps. -/
theorem flowing_again (T : ℝ) : IsLayered (1 / 2) 1 T (fun _ => 1) (fun _ => 1 / 3)
    (fun t => t / 2 - 1 / 24 * Real.exp (-(2 / 3 * t)))
    (fun t => 1 / 2 + 1 / 36 * Real.exp (-(2 / 3 * t))) (fun t => 2 - fallingStress t) fallingStress
    (fun t => -(1 / 6 * Real.exp (-(2 / 3 * t))))
    (fun t => 2 - fallingStress t + 1 / 9 * Real.exp (-(2 / 3 * t)))
    (fun t => fallingStress t / 3) := by
  have hε : ∀ t, HasDerivAt (fun t => t / 2 - 1 / 24 * Real.exp (-(2 / 3 * t)))
      (1 / 2 + 1 / 36 * Real.exp (-(2 / 3 * t))) t := fun t =>
    (((hasDerivAt_id t).div_const 2).sub ((decay (2 / 3) t).const_mul (1 / 24))).congr_deriv
      (by ring)
  exact
    { share := share_half
      posB := fun _ => one_pos
      posL := fun _ => by norm_num
      equil := fun t _ => by ring
      contε := fun t _ => (hε t).continuousAt.continuousWithinAt
      contσ := fun t _ => (fallingStress_deriv t).continuousAt.continuousWithinAt
      rateε := fun t _ => (hε t).hasDerivWithinAt
      rateσ := fun t _ => (fallingStress_deriv t).hasDerivWithinAt
      layer := fun t _ => by simp only [fallingStress]; ring
      metal := fun t _ => by simp only [fallingStress]; ring }

/-- The conditions of `W25` hold for `forming` and `flowing_again`. The load alone would flow the
metal by 1/2, and none of that had come before the layer relaxed. -/
theorem yield_applies (T : ℝ) : ∀ t ∈ Icc 0 T, layerStress (1 / 2) t ≤ fallingStress t ∧
    fallingCreep t - fallingCreep 0 - (formingCreep t - formingCreep 0) ≤
      (1 / 3 + 1 * (1 / 2) / (1 - 1 / 2)) * (fallingStress 0 - 1) +
        (compliance 0 - 1 / 3) * (3 / 2 - 1) + (1 / 2 - secondFlow 0) :=
  (forming T).whole_life_of_yield (flowing_again T) (fB := id) (fL := fun _ x => x / 3)
    (Y := fun p => 1 / 4 + 3 / 2 * p) (by norm_num [layerStress]) (by norm_num [fallingStress])
    (stress_applies T) compliance_antitone compliance_ge monotone_id (fun _ _ => rfl)
    (fun _ _ => rfl) (fun t _ => by positivity) (fun _ _ => third_monotone)
    (fun t ht => by
      have h1 := decay_le_one (a := 1 / 2) (by norm_num) ht.1
      have h2 := Real.exp_pos (-(1 / 2 * t))
      simp only [layerStress, formingRate]
      nlinarith)
    (fun _ _ => rfl)
    (fun _ _ => (steady_stress share_half monotone_id third_monotone (by norm_num)).1)
    (formingCreep_cont T) (fun t _ => (fallingCreep_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (formingCreep_deriv t).hasDerivWithinAt)
    (fun t _ => (fallingCreep_deriv t).hasDerivWithinAt)
    (fun t _ => (secondFlow_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (secondFlow_deriv t).hasDerivWithinAt) (fun x y h => by linarith)
    (fun t _ => Or.inr (by simp only [secondFlow, fallingStress]; linarith)) (by norm_num)
    (by norm_num [secondFlow])

/-- The stress of a layer that creeps twice as fast as the metal: it falls. -/
noncomputable def softStress (t : ℝ) : ℝ := 2 / 3 + 1 / 3 * Real.exp (-(3 / 2 * t))

/-- The creep strain of that layer. -/
noncomputable def softCreep (t : ℝ) : ℝ := 4 / 3 * t - 4 / 9 * Real.exp (-(3 / 2 * t))

theorem softCreep_deriv (t : ℝ) : HasDerivAt softCreep (2 * softStress t) t :=
  (((hasDerivAt_id t).const_mul (4 / 3)).sub ((decay (3 / 2) t).const_mul (4 / 9))).congr_deriv
    (by simp only [softStress]; ring)

/-- **A layer that creeps faster than the metal beside it.** -/
theorem soft (T : ℝ) : IsLayered (1 / 2) 1 T (fun _ => 1) (fun _ => 1)
    (fun t => 4 / 3 * t - 1 / 9 * Real.exp (-(3 / 2 * t)))
    (fun t => 4 / 3 + 1 / 6 * Real.exp (-(3 / 2 * t))) (fun t => 2 - softStress t) softStress
    (fun t => -(1 / 2 * Real.exp (-(3 / 2 * t)))) (fun t => 2 - softStress t)
    (fun t => 2 * softStress t) := by
  have hε : ∀ t, HasDerivAt (fun t => 4 / 3 * t - 1 / 9 * Real.exp (-(3 / 2 * t)))
      (4 / 3 + 1 / 6 * Real.exp (-(3 / 2 * t))) t := fun t =>
    (((hasDerivAt_id t).const_mul (4 / 3)).sub ((decay (3 / 2) t).const_mul (1 / 9))).congr_deriv
      (by ring)
  have hσ : ∀ t, HasDerivAt softStress (-(1 / 2 * Real.exp (-(3 / 2 * t)))) t := fun t =>
    (((decay (3 / 2) t).const_mul (1 / 3)).const_add (2 / 3)).congr_deriv (by ring)
  exact
    { share := share_half
      posB := fun _ => one_pos
      posL := fun _ => one_pos
      equil := fun t _ => by ring
      contε := fun t _ => (hε t).continuousAt.continuousWithinAt
      contσ := fun t _ => (hσ t).continuousAt.continuousWithinAt
      rateε := fun t _ => (hε t).hasDerivWithinAt
      rateσ := fun t _ => (hσ t).hasDerivWithinAt
      layer := fun t _ => by simp only [softStress]; ring
      metal := fun t _ => by simp only [softStress]; ring }

/-- The conditions of `W24` hold for `soft`: no metal creeps faster than twice its stress. -/
theorem fastest_applies (T : ℝ) : ∀ t ∈ Icc 0 T, softCreep t - softCreep 0 ≤ t * (2 * 1) := by
  have h1 : ∀ t ∈ Ico 0 T, softStress t ≤ 1 := fun t ht => by
    have := decay_le_one (a := 3 / 2) (by norm_num) ht.1
    simp only [softStress]
    linarith
  exact (soft T).creep_le_fastest (F := fun x => 2 * x) (by norm_num [softStress])
    (fun _ _ h => by simp only; linarith) (fun t ht => by linarith [h1 t ht]) (fun _ _ => le_rfl)
    antitone_const antitone_const (fun t _ => (softCreep_deriv t).continuousAt.continuousWithinAt)
    fun t _ => (softCreep_deriv t).hasDerivWithinAt

/-! ## Two fibres of one modulus -/

/-- The stress of the slow fibre `0` and of the plain metal, fibre `1`. -/
noncomputable def fibreStress (j : Fin 2) (t : ℝ) : ℝ :=
  if j = 0 then layerStress (2 / 3) t else 2 - layerStress (2 / 3) t

/-- The creep strain of the two fibres. -/
noncomputable def fibreCreep (j : Fin 2) (t : ℝ) : ℝ :=
  t / 2 + (if j = 0 then 1 else -3) * (Real.exp (-(2 / 3 * t)) - 1) / 4

/-- The strain that the two fibres share. -/
noncomputable def fibreStrain (t : ℝ) : ℝ :=
  t / 2 + 5 / 4 - 1 / 4 * Real.exp (-(2 / 3 * t))

/-- The creep laws of the two fibres: Norton laws with the exponent 1, one three times as strong as
the other. -/
noncomputable def fibreLaw (j : Fin 2) (_ : ℝ) (x : ℝ) : ℝ := (if j = 0 then 1 / 3 else 1) * x

theorem fibreFactor_mem (j : Fin 2) : (if j = 0 then 1 / 3 else 1 : ℝ) ∈ Icc (1 / 3) 1 := by
  split_ifs <;> norm_num

/-- The conditions of `W16` hold for two fibres that follow different Norton laws. -/
theorem slowest_fibre_applies (T : ℝ) : ∀ t ∈ Icc 0 T,
    (∀ j, 0 ≤ fibreStress j t ∧ fibreStress j t ≤ fibreStress 0 t) ∧ 1 ≤ fibreStress 0 t ∧
      fibreStress 1 t ≤ 1 ∧ fibreCreep 0 t ≤ fibreStrain t - fibreStrain 0 ∧
        fibreStrain t - fibreStrain 0 ≤ t * 1 :=
  slowest_fibre (φ := fun _ : Fin 2 => 1 / 2) (κ := 1) (P := 1) (ε := fibreStrain)
  (σ := fibreStress) (c := fibreCreep) (f := fibreLaw) (f₀ := id) (i := 0) (k := 1)
  (fun _ => by norm_num) (by norm_num) one_pos zero_le_one
  (fun t _ => by simp [fibreStress]; ring)
  (fun j t _ => by fin_cases j <;> simp [fibreStress, fibreCreep, fibreStrain, layerStress] <;>
    ring)
  (fun j => by fin_cases j <;> simp [fibreCreep])
  (fun j => by unfold fibreCreep; fun_prop)
  (fun j t _ => by
    have h1 : HasDerivAt (fibreCreep j) (1 / 2 + (if j = 0 then 1 else -3) *
        (-(2 / 3 * Real.exp (-(2 / 3 * t)))) / 4) t :=
      ((hasDerivAt_id t).div_const 2).add
        ((((decay (2 / 3) t).sub_const 1).const_mul _).div_const 4)
    refine h1.hasDerivWithinAt.congr_deriv ?_
    fin_cases j <;> simp [fibreLaw, fibreStress, layerStress] <;> ring)
  (fun j _ _ _ hx => mul_nonneg (by linarith [(fibreFactor_mem j).1]) hx)
  (fun j _ _ _ hx =>
    mul_nonpos_of_nonneg_of_nonpos (by linarith [(fibreFactor_mem j).1]) hx)
  (fun _ _ x y h => by
    simp only [fibreLaw, ite_true]
    linarith)
  monotone_id
  (fun _ _ => by funext x; simp [fibreLaw])
  (fun j _ _ x hx => by
    simpa [fibreLaw] using mul_le_mul_of_nonneg_right (fibreFactor_mem j).1 hx)
  (fun j _ _ x hx => by
    simpa [fibreLaw] using mul_le_mul_of_nonneg_right (fibreFactor_mem j).2 hx)

/-! ## A body that stiffens, hardens, creeps and yields -/

/-- Two shears of the size 1 at right angles. The displacement drives only the first. -/
noncomputable def shear : Tensor 3 := EuclideanSpace.single (0, 1) 1

@[inherit_doc shear]
noncomputable def shear' : Tensor 3 := EuclideanSpace.single (1, 2) 1

theorem norm_shear : ‖shear‖ = 1 := by simp [shear]

theorem norm_shear' : ‖shear'‖ = 1 := by simp [shear']

theorem inner_shear : ⟪shear', shear⟫_ℝ = 0 := by
  simp [shear, shear', EuclideanSpace.inner_single_left]

theorem dev_shear (x y : ℝ) : Tensor.dev (x • shear + y • shear') = x • shear + y • shear' := by
  have h1 : Tensor.trace shear = 0 := by simp [Tensor.trace, shear, Fin.sum_univ_three]
  have h2 : Tensor.trace shear' = 0 := by simp [Tensor.trace, shear', Fin.sum_univ_three]
  simp [Tensor.dev, h1, h2]

/-- **A body of one point whose compliance `S` falls.** The displacement `u` shears it by `u`. -/
noncomputable def body {S : ℝ → ℝ} (hS : ∀ t, 0 < S t) (hanti : Antitone S) :
    GrowingSolid Unit ℝ (Tensor 3) where
  φ _ := 1
  S _ t := S t • LinearMap.id
  Y _ := LinearMap.toSpanSingleton ℝ (Tensor 3) shear
  s _ := S
  φ_pos _ := one_pos
  s_pos _ := hS
  symm _ t x y := by simp [inner_smul_left, inner_smul_right]
  coercive _ t x := by simp [inner_smul_left]
  stiffens _ x t z htz := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, conj_trivial]
    exact mul_le_mul_of_nonneg_right (hanti htz) real_inner_self_nonneg

/-- The load `p` on the displacement. -/
noncomputable def load (p : ℝ → ℝ) (t : ℝ) : ℝ →ₗ[ℝ] ℝ := p t • LinearMap.id

/-- Under the load `p` the body carries the stress `p`, and beside it any stress `q` that no load
drives. Its displacement `u` then sets its creep rate. -/
theorem body_run {S p q u p' q' u' : ℝ → ℝ} {σ r : ℝ → Tensor 3} (hS : ∀ t, 0 < S t)
    (hanti : Antitone S) (hp : ∀ t, HasDerivAt p (p' t) t) (hq : ∀ t, HasDerivAt q (q' t) t)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hσ : ∀ t, σ t = p t • shear + q t • shear')
    (hr : ∀ t, r t = (u' t - S t * p' t) • shear + (-(S t * q' t)) • shear') (T : ℝ) :
    (body hS hanti).IsRun (load p) (fun _ _ => 0) T u (fun _ => σ) fun _ => r := by
  obtain rfl : σ = fun t => p t • shear + q t • shear' := funext hσ
  obtain rfl : r = fun t => (u' t - S t * p' t) • shear + (-(S t * q' t)) • shear' := funext hr
  have h1 : ∀ i t z, HasDerivAt ((body hS hanti).rest (fun _ _ => 0) u
      (fun _ t => p t • shear + q t • shear') t i)
      ((u' z - S t * p' z) • shear + (-(S t * q' z)) • shear') z := fun i t z => by
    refine ((((hu z).sub ((hp z).const_mul (S t))).smul_const shear).add
      (((hq z).const_mul (S t)).neg.smul_const shear')).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
    simp only [GrowingSolid.rest, body, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_zero, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    module
  refine ⟨fun t _ v => ?_, fun i t _ => (h1 i t t).continuousAt.continuousWithinAt,
    fun i t _ => (h1 i t t).hasDerivWithinAt⟩
  simp [GrowingSolid.now, body, load, inner_add_left, inner_smul_left, inner_smul_right, norm_shear,
    inner_shear, mul_comm]

/-- The creep law of the body: the rate is the stress. -/
def law : Set (Tensor 3 × Tensor 3) := {p | p.2 = p.1}

/-- For this law the gap of the state `(σ', σ')` with the harm `c ‖r‖` is at most
`c ‖σ'‖ + c² / 4`. -/
theorem law_gap {c : ℝ} (hc : 0 ≤ c) (σ' : Tensor 3) :
    HarmGapLE law (fun _ y => c * ‖y‖) σ' σ' (c * ‖σ'‖ + c ^ 2 / 4) := fun p hp => by
  obtain ⟨x, y⟩ := p
  obtain rfl : y = x := hp
  have h1 : ⟪σ' - y, y - σ'⟫_ℝ = -‖σ' - y‖ ^ 2 := by
    rw [← neg_sub σ' y, inner_neg_right, real_inner_self_eq_norm_sq]
  have h2 : ‖y‖ ≤ ‖σ'‖ + ‖σ' - y‖ := by
    simpa [norm_sub_rev] using norm_add_le σ' (y - σ')
  simp only [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 hc, sq_nonneg (‖σ' - y‖ - c / 2)]

/-- A compliance that falls with time. -/
noncomputable def falling (t : ℝ) : ℝ := Real.exp (-t)

theorem falling_pos (t : ℝ) : 0 < falling t := Real.exp_pos _

theorem falling_antitone : Antitone falling := fun _ _ h => Real.exp_le_exp.2 (neg_le_neg h)

theorem falling_deriv (t : ℝ) : HasDerivAt falling (-falling t) t :=
  (hasDerivAt_id t).neg.exp.congr_deriv (by simp [falling])

/-- The course of a locked-in stress that relaxes in the body with the compliance `falling`. -/
noncomputable def relaxing (t : ℝ) : ℝ := Real.exp (-Real.exp t)

theorem relaxing_deriv (t : ℝ) : HasDerivAt relaxing (-(Real.exp t * relaxing t)) t :=
  (Real.hasDerivAt_exp t).neg.exp.congr_deriv (by simp [relaxing, mul_comm])

theorem relaxing_mem (t : ℝ) : relaxing t ∈ Icc 0 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos t).le)⟩

theorem falling_mul (t : ℝ) : falling t * Real.exp t = 1 := by
  rw [falling, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem relaxing_rate (t : ℝ) : falling t * (Real.exp t * relaxing t) = relaxing t := by
  rw [← mul_assoc, falling_mul, one_mul]

/-- The displacement of the body under the load `1 + k + t`. -/
noncomputable def shift (k t : ℝ) : ℝ := (1 + k) * (1 + t) + t ^ 2 / 2 + 2 * (1 - falling t)

theorem shift_deriv (k t : ℝ) : HasDerivAt (shift k) (1 + k + t + 2 * falling t) t :=
  (((((hasDerivAt_id t).const_add 1).const_mul (1 + k)).add
    (((hasDerivAt_id t).pow 2).div_const 2)).add
      (((falling_deriv t).const_sub 1).const_mul 2)).congr_deriv (by simp)

/-- The stress of the body under this load, with a locked-in stress of the size `q`. -/
noncomputable def stress (k q t : ℝ) : Tensor 3 :=
  (1 + k + t) • shear + (q * relaxing t) • shear'

theorem stress_cont (k q : ℝ) : Continuous (stress k q) := by
  unfold stress relaxing
  fun_prop

/-- The body with the compliance `falling`. -/
noncomputable def stiffening : GrowingSolid Unit ℝ (Tensor 3) := body falling_pos falling_antitone

/-- **The body creeps and flows.** The load `1 + k + t` grows, and the body creeps at the rate of
its stress and flows plastically at the rate `falling t`. -/
theorem flowing (T k q : ℝ) : stiffening.IsRun (load fun t => 1 + k + t) (fun _ _ => 0) T (shift k)
    (fun _ => stress k q) fun _ t => stress k q t + falling t • shear := by
  refine body_run falling_pos falling_antitone (fun t => (hasDerivAt_id t).const_add (1 + k))
    (fun t => (relaxing_deriv t).const_mul q) (shift_deriv k) (fun _ => rfl) (fun t => ?_) T
  have h1 : -(falling t * (q * -(Real.exp t * relaxing t))) = q * relaxing t := by
    linear_combination q * relaxing t * falling_mul t
  rw [h1, stress]
  module

/-- **The metal of the body yields all the time.** Its yield stress is 1, its back stress `t`, and
its hardening modulus `exp t` grows. -/
theorem yielding (T : ℝ) : IsGrowingFlow Real.exp (fun _ => 1) T (stress 0 0) (fun t => t • shear)
    fun t => falling t • shear := by
  have h1 : ∀ t : ℝ, Tensor.dev (stress 0 0 t - t • shear) = shear := fun t => by
    have h2 : stress 0 0 t - t • shear = (1 : ℝ) • shear + (0 : ℝ) • shear' := by
      rw [stress]
      module
    rw [h2, dev_shear, one_smul, zero_smul, add_zero]
  exact
    { hardens := Or.inl Real.exp_pos
      cont := by fun_prop
      rate := fun t _ => by
        refine ((hasDerivAt_id t).smul_const shear).hasDerivWithinAt.congr_deriv ?_
        rw [smul_smul, mul_comm, falling_mul]
      volume := fun t _ => by simp [Tensor.trace, shear, Fin.sum_univ_three]
      below := fun t _ => by rw [h1, norm_shear]
      along := fun t _ => by
        rw [h1, norm_shear, one_smul, norm_smul, norm_shear, mul_one, Real.norm_of_nonneg
          (falling_pos t).le]
      yields := fun t _ => Or.inr (by rw [h1, norm_shear]) }

/-- The conditions of `W3` hold: the body with a locked-in stress at the start and the one without
follow one creep law and flow at one rate. -/
theorem energy_applies {T : ℝ} (hT : 0 ≤ T) :
    ((stiffening.now T).energy fun _ => stress 0 1 T - stress 0 0 T) ≤
      (stiffening.now 0).energy fun _ => stress 0 1 0 - stress 0 0 0 :=
  (flowing T 0 0).energy_le hT (flowing T 0 1) fun _ _ _ => by
    rw [add_sub_add_right_eq_sub]
    exact real_inner_self_nonneg

theorem falling_cont : Continuous falling := by
  unfold falling
  fun_prop

theorem ductility_gap_cont : Continuous fun t => ∑ i, stiffening.φ i * (2 * ‖stress 0 1 t‖ +
    2 ^ 2 / 4 + (2 * ‖falling t • shear‖ -
      ⟪stress 0 1 t - (1 + t) • shear, falling t • shear⟫_ℝ)) := by
  have h1 := stress_cont 0 1
  have h2 := falling_cont
  fun_prop

theorem ductility_harm_cont :
    Continuous fun t => ∑ i, stiffening.φ i * (1 * (1 * ‖stress 0 0 t‖ / 1)) := by
  have h1 := stress_cont 0 0
  fun_prop

/-- The conditions of `W5` hold, and with them those of `W4`. The trial holds a locked-in stress
and another back stress than the body. The ductility of the body is 1 and its lower limit 1/2, and
its yield stress is 1, between the limits 1 and 2. -/
theorem ductility_applies {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in 0..T, ∑ i, stiffening.φ i * (1 * (1 * ‖stress 0 0 t‖ / 1)) ≤
      ((∫ t in 0..T, ∑ i, stiffening.φ i * (2 * ‖stress 0 1 t‖ + 2 ^ 2 / 4 +
        (2 * ‖falling t • shear‖ - ⟪stress 0 1 t - (1 + t) • shear, falling t • shear⟫_ℝ))) +
        (((stiffening.now 0).energy fun _ => stress 0 1 0 - stress 0 0 0) +
          ∑ i, stiffening.φ i * (‖((1 : ℝ) + 0) • shear - (0 : ℝ) • shear‖ ^ 2 / Real.exp 0) / 2)) /
        1 := by
  have h1 : ∀ t ∈ Ioo 0 T,
      HasDerivWithinAt (fun t => (1 + t) • shear) (Real.exp t • falling t • shear) (Ioi t) t :=
    fun t _ => by
      refine (((hasDerivAt_id t).const_add 1).smul_const shear).hasDerivWithinAt.congr_deriv ?_
      rw [smul_smul, mul_comm, falling_mul]
  have h2 : ∀ t, ‖Tensor.dev (stress 0 1 t - (1 + t) • shear)‖ ≤ 1 := fun t => by
    have h3 : stress 0 1 t - (1 + t) • shear = (0 : ℝ) • shear + relaxing t • shear' := by
      rw [stress]
      module
    rw [h3, dev_shear, zero_smul, zero_add, norm_smul, norm_shear', mul_one,
      Real.norm_of_nonneg (relaxing_mem t).1]
    exact (relaxing_mem t).2
  have h3 : ∀ t, HarmGapLE law (fun _ y => 1 * (1 * (1 * ‖y‖ / (1 / 2)))) (stress 0 1 t)
      (stress 0 1 t) (2 * ‖stress 0 1 t‖ + 2 ^ 2 / 4) := fun t p hp =>
    (le_of_eq (by ring)).trans (law_gap (c := 2) zero_le_two (stress 0 1 t) p hp)
  have h4 := ductilityExhaustion_le (A := stiffening) (k := 1) (s := 1) (w := fun _ => 1)
    (δ := fun _ _ => 1) (H := fun _ => Real.exp) (R := fun _ _ => 1) (Rmin := fun _ _ => 1)
    (Rmax := fun _ _ => 2) (δmin := fun _ _ => 1 / 2) (M := fun _ _ => law)
    (Φ := fun _ t => 2 * ‖stress 0 1 t‖ + 2 ^ 2 / 4) hT one_pos zero_le_one (fun _ => zero_le_one)
    (fun _ _ => by norm_num) (fun _ _ _ => by norm_num) (fun _ => Real.exp_monotone)
    (fun _ _ _ => by norm_num) (flowing T 0 0) (fun _ => yielding T) (fun _ _ _ => rfl)
    (flowing T 0 1) (X' := fun _ t => (1 + t) • shear) (fun _ => Or.inl Real.exp_pos)
    (fun _ => by fun_prop) (fun _ => h1) (fun _ => (yielding T).volume) (fun _ t _ => h2 t)
    (fun _ t _ => h3 t)
    ductility_gap_cont.integrableOn_Icc ductility_harm_cont.integrableOn_Icc
  exact h4

/-- The conditions of `W6` hold for the extra load `k`. -/
theorem displacement_applies {T k : ℝ} (hT : 0 ≤ T) (hk : 0 < k) :
    shift 0 T ≤ shift k T - k * ((1 + falling T) / 2) +
      (∫ _ in 0..T, ∑ i, stiffening.φ i * 0) / k := by
  have h1 : (stiffening.IsRun (fun t => load (fun t => 1 + 0 + t) t + k • LinearMap.id)
      (fun _ _ => 0) T (shift k) (fun _ => stress k 0)
      fun _ t => stress k 0 t + falling t • shear) := by
    convert flowing T k 0 using 2 with t
    rw [load, load, ← add_smul]
    congr 1
    ring
  have h2 : ∀ t, (stiffening.now t).Balances (fun _ => shear) LinearMap.id := fun t v => by
    simp [stiffening, GrowingSolid.now, body, inner_smul_right, norm_shear]
  have h3 : ∀ k, stiffening.rest (fun _ _ => 0) (shift k) (fun _ => stress k 0) 0 () 0 = 0 :=
    fun k => by
      simp [GrowingSolid.rest, stiffening, body, shift, stress, falling]
  refine GrowingSolid.oneRun_bounds (P := LinearMap.id) (Φ := fun _ _ => 0) (u₀ := 1)
    (u₁ := falling T)
    (M := fun _ t => {p | p.2 = p.1 + falling t • shear}) hT hk (h2 0) (fun _ => ?_) (h2 T)
    (fun _ => ?_) (flowing T 0 0) (fun _ _ _ => rfl) h1 (fun _ => by rw [h3, h3])
    (fun _ t _ p hp => ?_) (by simp)
  · simp [stiffening, body, falling]
  · simp [stiffening, body]
  · rw [show p.2 = p.1 + falling t • shear from hp, add_sub_add_right_eq_sub, ← neg_sub p.1,
      inner_neg_left, neg_nonpos]
    exact real_inner_self_nonneg

/-- The displacement of the body under the load `1 + t` if it creeps but does not flow. -/
noncomputable def creepShift (t : ℝ) : ℝ := 1 + t + t ^ 2 / 2 + (1 - falling t)

/-- The conditions of `W19` hold. The yield stress `1 + k + t` keeps the body from flowing. The
trial, with the extra load `k`, flows at the rate `falling t`. -/
theorem displacement_of_yield_applies {T k : ℝ} (hT : 0 ≤ T) (hk : 0 < k) :
    creepShift T ≤ shift k T - k * ((1 + falling T) / 2) + (∫ t in 0..T, ∑ i, stiffening.φ i * (0 +
      ((1 + k + t) * ‖falling t • shear‖ -
        ⟪stress k 0 t - t • shear, falling t • shear⟫_ℝ))) / k := by
  have hrun : stiffening.IsRun (load fun t => 1 + t) (fun _ _ => 0) T creepShift
      (fun _ => stress 0 0) fun _ t => stress 0 0 t + (0 : Tensor 3) := by
    refine body_run falling_pos falling_antitone (q := fun _ => 0) (q' := fun _ => 0)
      (u' := fun t => 1 + t + falling t) (fun t => (hasDerivAt_id t).const_add 1)
      (fun t => hasDerivAt_const t 0) (fun t => ?_) (fun t => by simp [stress])
      (fun t => ?_) T
    · exact ((((hasDerivAt_id t).const_add 1).add (((hasDerivAt_id t).pow 2).div_const 2)).add
        ((falling_deriv t).const_sub 1)).congr_deriv (by simp)
    · rw [stress]
      module
  have hrun' : stiffening.IsRun (fun t => load (fun t => 1 + t) t + k • LinearMap.id)
      (fun _ _ => 0) T (shift k) (fun _ => stress k 0)
      fun _ t => stress k 0 t + falling t • shear := by
    convert flowing T k 0 using 2 with t
    rw [load, load, ← add_smul]
    congr 1
    ring
  have hdev : ∀ x : ℝ, ‖Tensor.dev (x • shear)‖ = |x| := fun x => by
    rw [← add_zero (x • shear), ← zero_smul ℝ shear', dev_shear, zero_smul, add_zero, norm_smul,
      norm_shear, mul_one, Real.norm_eq_abs]
  have hσ : ∀ k t, stress k 0 t = (1 + k + t) • shear := fun k t => by
    rw [stress]
    module
  have hp : IsGrowingFlow Real.exp (fun t => 1 + k + t) T (stress 0 0) (fun _ => 0) fun _ => 0 :=
    { hardens := Or.inl Real.exp_pos
      cont := continuousOn_const
      rate := fun t _ => (hasDerivWithinAt_const t _ _).congr_deriv (smul_zero _).symm
      volume := fun t _ => by simp [Tensor.trace]
      below := fun t ht => by
        rw [sub_zero, hσ, hdev, abs_of_nonneg] <;> linarith [ht.1]
      along := fun t _ => by simp
      yields := fun t _ => Or.inl rfl }
  have h2 : ∀ t, (stiffening.now t).Balances (fun _ => shear) LinearMap.id := fun t v => by
    simp [stiffening, GrowingSolid.now, body, inner_smul_right, norm_shear]
  refine displacement_le (P := LinearMap.id) (Φ := fun _ _ => 0) (u₀ := 1) (u₁ := falling T)
    (H := fun _ => Real.exp) (Rmin := fun _ _ => 1 + k) (Rmax := fun _ t => 1 + k + t)
    (X' := fun _ t => t • shear) (M := fun _ _ => law) hT hk (fun _ => Real.exp_monotone)
    (fun _ t ht => ⟨by linarith [ht.1], le_rfl⟩) (h2 0) (fun _ => ?_) (h2 T) (fun _ => ?_) hrun
    (fun _ => hp) (fun _ _ _ => rfl) hrun' (fun _ => Or.inl Real.exp_pos) (fun _ => by fun_prop)
    (fun _ => (yielding T).rate) (fun _ => (yielding T).volume) (fun _ t _ => ?_) (fun _ => ?_)
    (fun _ => zero_smul ℝ shear) (fun _ t _ p hp => ?_) ?_
  · simp [stiffening, body, falling]
  · simp [stiffening, body]
  · rw [hσ, ← sub_smul, hdev, add_sub_cancel_right, abs_of_pos (by linarith)]
  · simp [GrowingSolid.rest, stiffening, body, shift, creepShift, stress, falling]
  · rw [show p.2 = p.1 from hp, ← neg_sub p.1, inner_neg_left, neg_nonpos]
    exact real_inner_self_nonneg
  · have h3 := stress_cont k 0
    have h4 := falling_cont
    exact Continuous.integrableOn_Icc (by fun_prop)

/-- A locked-in stress that relaxes without a load. -/
theorem unloaded (T : ℝ) : stiffening.IsRun (fun _ => 0) (fun _ _ => 0) T (fun _ => 0)
    (fun _ t => relaxing t • shear') fun _ t => relaxing t • shear' + (0 : Tensor 3) := by
  have h1 : (fun _ => 0) = load fun _ => 0 := by
    funext t
    simp [load]
  rw [h1]
  exact body_run falling_pos falling_antitone (fun t => hasDerivAt_const t 0) relaxing_deriv
    (fun t => hasDerivAt_const t 0) (fun _ => by simp) (fun t => by simp [relaxing_rate]) T

theorem relaxing_cont : Continuous relaxing := by
  unfold relaxing
  fun_prop

/-- The conditions of `W7` hold for a locked-in stress that relaxes. -/
theorem lockedIn_applies {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in 0..T, ∑ i, stiffening.φ i * ⟪relaxing t • shear', relaxing t • shear'⟫_ℝ ≤
      ((stiffening.now 0).energy fun _ => relaxing 0 • shear') +
        ∑ i, stiffening.φ i * (‖(0 : Tensor 3)‖ ^ 2 / Real.exp 0) / 2 := by
  have h1 := relaxing_cont
  exact GrowingSolid.creepWork_le_of_lockedIn (A := stiffening) (X := fun _ _ => (0 : Tensor 3))
    (b := fun _ _ => 0) (h := fun _ => Real.exp) hT (fun _ => Real.exp_pos)
    (fun _ => Real.exp_monotone) (unloaded T) (fun _ => continuousOn_const)
    (fun _ t _ => by simpa using hasDerivWithinAt_const t (Ioi t) (0 : Tensor 3)) (by simp)
    (ContinuousOn.integrableOn_Icc (by fun_prop))

theorem one_antitone : Antitone fun _ : ℝ => (1 : ℝ) := antitone_const

/-- The conditions of `W8` hold: the run of the body that stiffens is a run of the body with the
constant compliance 1 as well, with another creep rate. -/
theorem course_applies (T : ℝ) : (body (fun _ => one_pos) one_antitone).IsRun
    (load fun t => 1 + 0 + t) (fun _ _ => 0) T (shift 0) (fun _ => stress 0 0)
    fun i t => stress 0 0 t + falling t • shear +
      (stiffening.S i t - (body (fun _ => one_pos) one_antitone).S i t) shear := by
  have h1 : stress 0 0 = fun t => (1 + t) • shear := by
    funext t
    rw [stress]
    module
  refine GrowingSolid.IsRun.of_stiffness (A' := stiffening)
    (A := body (fun _ => one_pos) one_antitone)
    (w := fun _ _ => shear) rfl rfl (flowing T 0 0)
    (fun _ => (stress_cont 0 0).continuousOn)
    fun _ t _ => ?_
  rw [h1]
  simpa using (((hasDerivAt_id t).const_add 1).smul_const shear).hasDerivWithinAt

/-- The body under the steady load 1, with a locked-in stress that relaxes. -/
theorem steady (T : ℝ) : stiffening.IsRun (fun _ => load (fun _ => 1) 0) (fun _ _ => 0) T
    (fun t => t) (fun _ t => shear + relaxing t • shear')
    fun _ t => shear + relaxing t • shear' + (0 : Tensor 3) :=
  body_run falling_pos falling_antitone (p := fun _ => 1) (fun t => hasDerivAt_const t 1)
    relaxing_deriv (fun t => hasDerivAt_id t) (fun _ => by simp)
    (fun t => by simp [relaxing_rate]) T

theorem steady_gap : HarmGapLE law (fun _ y => 1 * ‖y‖) shear (stiffening.Y () 1)
    (1 * ‖shear‖ + 1 ^ 2 / 4) := by
  simpa [stiffening, body] using law_gap zero_le_one shear

theorem steady_harm_cont :
    Continuous fun t => ∑ i, stiffening.φ i * ‖shear + relaxing t • shear'‖ := by
  have h1 := relaxing_cont
  fun_prop

/-- The conditions of `W9` hold for the steady stress `shear` and the harm `‖r‖`. -/
theorem every_course_applies {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in 0..T, ∑ i, stiffening.φ i * ‖shear + relaxing t • shear'‖ ≤
      (T * ∑ i, stiffening.φ i * (1 * ‖shear‖ + 1 ^ 2 / 4) +
        (((stiffening.now 0).energy fun _ => shear - (shear + relaxing 0 • shear')) +
          ∑ i, stiffening.φ i * (‖(0 : Tensor 3)‖ ^ 2 / Real.exp 0) / 2)) / 1 := by
  have h1 := GrowingSolid.harm_le_of_steady (A := stiffening) (X := fun _ _ => (0 : Tensor 3))
    (b := fun _ _ => 0) (h := fun _ => Real.exp) (w := 1) (M := fun _ => law)
    (g := fun _ _ _ y => ‖y‖) (σ' := fun _ => shear) (k := 1)
    (Φ := fun _ => 1 * ‖shear‖ + 1 ^ 2 / 4) hT one_pos (fun _ => Real.exp_pos)
    (fun _ => Real.exp_monotone) (steady T) (fun _ => continuousOn_const)
    (fun _ t _ => by simpa using hasDerivWithinAt_const t (Ioi t) (0 : Tensor 3)) (fun _ _ _ => rfl)
    (by simp)
    (fun v => by simp [stiffening, body, load, inner_smul_right, norm_shear])
    (fun _ _ _ => steady_gap) steady_harm_cont.integrableOn_Icc
  exact h1

/-! ## A body that yields without hardening -/

/-- A locked-in stress that relaxes by creep and by plastic flow. -/
noncomputable def halving (t : ℝ) : ℝ := Real.exp (-(2 * Real.exp t))

theorem halving_deriv (t : ℝ) : HasDerivAt halving (-(2 * Real.exp t * halving t)) t :=
  ((Real.hasDerivAt_exp t).const_mul 2).neg.exp.congr_deriv (by simp [halving, mul_comm])

theorem halving_mem (t : ℝ) : halving t ∈ Icc 0 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [Real.exp_pos t])⟩

/-- The stress of the body under the steady load `p`, with a locked-in stress. -/
noncomputable def softStressOf (p t : ℝ) : Tensor 3 := p • shear + halving t • shear'

theorem softStressOf_cont (p : ℝ) : Continuous (softStressOf p) := by
  unfold softStressOf halving
  fun_prop

/-- **The body creeps and flows under a steady load**, each at the rate of its stress. -/
theorem softening (T p : ℝ) : stiffening.IsRun (fun _ => load (fun _ => p) 0) (fun _ _ => 0) T
    (fun t => 2 * p * t) (fun _ => softStressOf p)
    fun _ t => softStressOf p t + softStressOf p t := by
  refine body_run falling_pos falling_antitone (p := fun _ => p) (fun t => hasDerivAt_const t p)
    halving_deriv (fun t => ((hasDerivAt_id t).const_mul (2 * p)).congr_deriv (mul_one _))
    (fun _ => rfl) (fun t => ?_) T
  have h1 : -(falling t * -(2 * Real.exp t * halving t)) = 2 * halving t := by
    linear_combination 2 * halving t * falling_mul t
  rw [h1, softStressOf]
  module

theorem dev_softStressOf (p t : ℝ) : Tensor.dev (softStressOf p t) = softStressOf p t :=
  dev_shear p _

/-- **Its metal does not harden and yields all the time**, as its yield stress falls. -/
theorem softening_yields (T p : ℝ) : IsGrowingFlow 0 (fun t => ‖softStressOf p t‖) T
    (softStressOf p) 0 (softStressOf p) where
  hardens := Or.inr rfl
  cont := continuousOn_const
  rate := fun t _ => (hasDerivWithinAt_const t _ (0 : Tensor 3)).congr_deriv (by simp)
  volume := fun t _ => by simp [Tensor.trace, softStressOf, shear, shear', Fin.sum_univ_three]
  below := fun t _ => by simp [dev_softStressOf]
  along := fun t _ => by simp [dev_softStressOf]
  yields := fun t _ => Or.inr (by simp [dev_softStressOf])

theorem one_le_softStressOf (t : ℝ) : 1 ≤ ‖softStressOf 1 t‖ := by
  have h1 : ⟪softStressOf 1 t, shear⟫_ℝ = 1 := by
    simp [softStressOf, inner_add_left, inner_smul_left, inner_shear, norm_shear]
  simpa [h1, norm_shear] using real_inner_le_norm (softStressOf 1 t) shear

theorem softStressOf_le_two (t : ℝ) : ‖softStressOf 1 t‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_shear, norm_shear', Real.norm_of_nonneg (halving_mem t).1]
  norm_num
  linarith [(halving_mem t).2]

theorem softStressOf_harm_cont :
    Continuous fun t => ∑ i, stiffening.φ i * (1 * (1 * ‖softStressOf 1 t‖ / 1)) := by
  have h1 := softStressOf_cont 1
  fun_prop

/-- The conditions of `W18` hold. The body flows and the trial does not. Nothing is known about the
creep at a stress above 2, which the body cannot reach. -/
theorem perfect_applies {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in 0..T, ∑ i, stiffening.φ i * (1 * (1 * ‖softStressOf 1 t‖ / 1)) ≤
      ((∫ _ in 0..T, ∑ i, stiffening.φ i * (2 * ‖shear‖ + 2 ^ 2 / 4 +
        (2 * ‖(0 : Tensor 3)‖ - ⟪shear, (0 : Tensor 3)⟫_ℝ))) +
        (stiffening.now 0).energy fun _ => shear - softStressOf 1 0) / 1 := by
  have hrun' : stiffening.IsRun (fun _ => load (fun _ => 1) 0) (fun _ _ => 0) T (fun t => t)
      (fun _ _ => shear) fun _ _ => shear + (0 : Tensor 3) :=
    body_run falling_pos falling_antitone (p := fun _ => 1) (q := fun _ => 0) (q' := fun _ => 0)
      (fun t => hasDerivAt_const t 1) (fun t => hasDerivAt_const t 0) (fun t => hasDerivAt_id t)
      (fun _ => by simp) (fun t => by simp) T
  have hdev : Tensor.dev shear = shear := by simpa using dev_shear 1 0
  exact ductilityExhaustion_le_of_perfect (A := stiffening) (k := 1) (s := 1) (w := fun _ => 1)
    (δ := fun _ _ => 1) (δmin := fun _ _ => 1 / 2) (R := fun _ t => ‖softStressOf 1 t‖)
    (Rmin := fun _ _ => 1) (Rmax := fun _ _ => 2) (M := fun _ _ => law ∪ {p | 2 < ‖Tensor.dev p.1‖})
    (σ' := fun _ _ => shear) (q' := fun _ _ => shear) (a' := fun _ _ => 0)
    (Φ := fun _ _ => 2 * ‖shear‖ + 2 ^ 2 / 4) hT one_pos zero_le_one (fun _ => zero_le_one)
    (fun _ _ => by norm_num) (fun _ _ _ => by norm_num)
    (fun _ t _ => ⟨one_le_softStressOf t, softStressOf_le_two t⟩) (softening T 1)
    (fun _ => softening_yields T 1) (fun _ _ _ => Or.inl rfl) hrun'
    (fun _ _ _ => by simp [Tensor.trace]) (fun _ _ _ => by rw [hdev, norm_shear])
    (fun _ _ _ p hp => by
      have h1 : ‖Tensor.dev p.1‖ ≤ 2 := hp.2
      have h2 : p ∈ law := hp.1.resolve_right fun h => h1.not_gt h
      exact (le_of_eq (by ring)).trans (law_gap (c := 2) zero_le_two shear p h2))
    continuous_const.integrableOn_Icc softStressOf_harm_cont.integrableOn_Icc

/-- The conditions of `W20` hold for the locked-in stress that relaxes by creep and flow. -/
theorem creepWork_applies {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in 0..T, ∑ i, stiffening.φ i * ⟪softStressOf 0 t, softStressOf 0 t⟫_ℝ ≤
      ((stiffening.now 0).energy fun _ => softStressOf 0 0) +
        ∑ i, stiffening.φ i * (‖(0 : Tensor 3)‖ ^ 2 / 0) / 2 := by
  have h1 := softStressOf_cont 0
  have h2 : stiffening.IsRun (fun _ => 0) (fun _ _ => 0) T (fun t => 2 * 0 * t)
      (fun _ => softStressOf 0) fun _ t => softStressOf 0 t + softStressOf 0 t := by
    convert softening T 0 using 2
    simp [load]
  exact creepWork_le (A := stiffening) (H := fun _ => 0) (X := fun _ => 0)
    (R := fun _ t => ‖softStressOf 0 t‖) hT (fun _ => monotone_const) h2
    (fun _ => softening_yields T 0) (Continuous.integrableOn_Icc (by fun_prop))

/-- The conditions of `W21` hold for the steady stress `shear` and the ductility 1, with its lower
limit 1/2. -/
theorem steady_yield_applies {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in 0..T, ∑ i, stiffening.φ i * (1 * (1 * ‖softStressOf 1 t‖ / 1)) ≤
      (T * ∑ i, stiffening.φ i * (2 * ‖shear‖ + 2 ^ 2 / 4) +
        (((stiffening.now 0).energy fun _ => shear - softStressOf 1 0) +
          ∑ i, stiffening.φ i * (‖(0 : Tensor 3)‖ ^ 2 / 0) / 2)) / 1 := by
  have hdev : Tensor.dev shear = shear := by simpa using dev_shear 1 0
  exact ductilityExhaustion_le_of_steady (A := stiffening) (H := fun _ => 0) (X := fun _ => 0)
    (R := fun _ t => ‖softStressOf 1 t‖) (k := 1) (s := 1) (w := fun _ => 1) (δ := fun _ _ => 1)
    (δmin := fun _ => 1 / 2) (M := fun _ => law) (σ' := fun _ => shear) (v := 1)
    (Φ := fun _ => 2 * ‖shear‖ + 2 ^ 2 / 4) hT one_pos zero_le_one (fun _ => zero_le_one)
    (fun _ => by norm_num) (fun _ _ _ => by norm_num) (fun _ => monotone_const) (softening T 1)
    (fun _ => softening_yields T 1) (fun _ _ _ => rfl)
    (fun v => by simp [stiffening, body, load, inner_smul_right, norm_shear])
    (fun _ t _ => by rw [hdev, norm_shear]; exact one_le_softStressOf t)
    (fun _ p hp => (le_of_eq (by simp [stiffening, body]; ring)).trans
      (law_gap (c := 2) zero_le_two shear p hp)) softStressOf_harm_cont.integrableOn_Icc

/-! ## Hooke's law and a bar -/

/-- **A plate of two elements in plane stress.** The modulus of the first stays 1, that of the
second is `exp t`, and Poisson's ratio of both is 3/10. -/
noncomputable def plate (Y : Fin 2 → ℝ →ₗ[ℝ] Tensor 2) : GrowingSolid (Fin 2) ℝ (Tensor 2) :=
  growingMesh (fun _ => 1) (fun j t => if j = 0 then 1 else Real.exp t) (fun _ => 3 / 10) Y
    (fun _ => one_pos) (fun j t => by split_ifs <;> positivity)
    (fun j t z h => by simp only; split_ifs; exacts [le_rfl, Real.exp_le_exp.2 h])
    (fun _ => by norm_num) fun _ => by norm_num

/-- The conditions of `W22` hold for the metal of that plate: its elastic energy falls from the time
0 to the time 1. -/
theorem hooke_applies (a : Tensor 2) :
    ⟪Tensor.hooke (Real.exp 1) (3 / 10) a, a⟫_ℝ ≤ ⟪Tensor.hooke (Real.exp 0) (3 / 10) a, a⟫_ℝ :=
  hooke_antitone Real.exp_pos Real.exp_monotone (by norm_num) (by norm_num) a zero_le_one

/-- The conditions of `W23` hold for a bar with the exponent 2: `A = 2`, `P = 3`, `δ = 1`. -/
theorem steady_bar_applies :
    IsLeast {Φ | HarmGapLE {p : ℝ × ℝ | 0 ≤ p.1 * p.2 ∧ |p.2| ≤ 2 * |p.1| ^ (2 : ℝ)}
      (fun _ y => 3 * 1 / 2 * (‖y‖ / 1)) 3 0 Φ} 27 := by
  have h1 := steady_bar (A := 2) (P := 3) (n := 2) (δ := 1)
    (M := {p : ℝ × ℝ | 0 ≤ p.1 * p.2 ∧ |p.2| ≤ 2 * |p.1| ^ (2 : ℝ)}) zero_le_two three_pos
    one_le_two one_pos (fun _ h => h) (by norm_num)
  convert h1 using 1
  norm_num

end Part8.Example
