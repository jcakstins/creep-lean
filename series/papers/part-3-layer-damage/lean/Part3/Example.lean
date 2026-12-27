module

public import Part2.Example
public import Part3.RoundBar
public import Part3.Service

/-!
# Examples that meet the conditions of the theorems

A theorem whose conditions contradict each other says nothing. Here every theorem of this part that
has conditions on a function is applied to a structure that is written out in full, so its
conditions can be met together. All bars have the modulus 1.

* `Part2.Example.shedding`: two bars of equal area under the mean stress 1, with creep rates
  proportional to stress. Bar 2, the layer, is three times as strong as bar 1 before loading. It
  starts at the stress 2 and falls to 3/2.
* `gradual`: the same bulk and load, with a layer that hardens under the load. Its strength rises
  from 3/2 to 3 times that of the bulk, and its stress from 1 to 3/2.
* `rates`: a layer of two slices with the strengths 1 and 2 beside a bulk with the strength 1.
* `IsLayeredBar`: a round bar of radius 1 whose outer half is twice as strong as its core.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology Part1 Part2 Part2.Example

namespace Part3.Example

/-! ## A layer that was hard before loading -/

/-- `D1` for the layer: the strain gained by the bars, and the elastic strain the layer has shed. -/
theorem creepStrain_applies {t : ℝ} (ht : 0 ≤ t) :
    t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t))) =
      (t / 2 - 1 / 4 * (1 - Real.exp (-(2 / 3 * t)))) -
        (1 / 2 * Real.exp (-(2 / 3 * t)) - 1 / 2) := by
  have h := bars_creepStrain_eq (many t) 1 ⟨ht, le_rfl⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one, mul_zero, neg_zero,
    Real.exp_zero] at h
  linarith

/-- `D2` for the layer: its creep strain is ahead of the strain gained by 1/2, to within 1. -/
theorem measured_applies {t : ℝ} (ht : 0 ≤ t) :
    |1 / 2 * (1 - Real.exp (-(2 / 3 * t))) - 1 / 2| ≤ 1 := by
  have h := bars_creepStrain_near_measured (pos_two one_pos one_pos) (pos_two half_pos half_pos)
    laws_mono steady_load steady_rate spread_lo spread_hi (many t) 1 t ⟨ht, le_rfl⟩
  rw [spread] at h
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one, mul_zero, neg_zero,
    Real.exp_zero] at h
  convert h using 2 <;> ring

/-- `D3`: the bulk has the ductility 1 and the layer 3. When the creep strain of the layer has
reached 3, that of the bulk has reached 1, although the layer is three times as strong. -/
theorem order_applies {t : ℝ} (ht : 0 ≤ t) (h : 3 ≤ t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t)))) :
    1 ≤ t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t))) :=
  bars_damage_order (d := ![1, 3]) (i := 0) (j := 1) (pos_two one_pos one_pos)
    (pos_two half_pos half_pos) laws_mono steady_load steady_rate spread_lo spread_hi (many t)
    (by norm_num) t ⟨ht, le_rfl⟩ h

theorem third_strict : StrictMono (norton (1 / 3) 1) := fun x y h => by
  rw [norton_one, norton_one]
  linarith

/-- `S3`: the layer has crept more than the bars have gained. The excess starts at zero, never
falls and tends to 1/2. -/
theorem excess_applies :
    (∀ t, 0 ≤ t → 0 ≤ 1 / 2 * (1 - Real.exp (-(2 / 3 * t))) ∧
      1 / 2 * (1 - Real.exp (-(2 / 3 * t))) ≤ 1 / 2) ∧
      MonotoneOn (fun t => 1 / 2 * (1 - Real.exp (-(2 / 3 * t)))) (Ici 0) ∧
      Tendsto (fun t => 1 / 2 * (1 - Real.exp (-(2 / 3 * t)))) atTop (𝓝 (1 / 2)) := by
  have h := precarburised_layer_excess one_pos one_pos half_pos half_pos (linear_mono zero_le_one)
    (linear_mono third_nonneg) steady (by rw [start_shedding]; norm_num) shedding
  simp only [mul_zero, neg_zero, Real.exp_zero, div_one, mul_one, sub_self, zero_div, add_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have he : ∀ t : ℝ, t / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * t))) -
      (1 / 2 - 1 / 2 * Real.exp (-(2 / 3 * t)) + (t / 2 - 3 / 4 * (1 - Real.exp (-(2 / 3 * t))))) =
      1 / 2 * (1 - Real.exp (-(2 / 3 * t))) := fun t => by ring
  simp only [he, sub_zero] at h1 h2 h3
  refine ⟨fun t ht => ⟨(h1 t ht).2.1, (h1 t ht).2.2.trans (by norm_num)⟩, h2, ?_⟩
  convert h3 third_strict using 2
  norm_num

/-! ## A layer that hardens under the load -/

/-- The creep strength of the layer of `gradual` over that of the bulk: 3/2 at the start, rising
to 3. -/
noncomputable def gain (t : ℝ) : ℝ :=
  (9 - 3 * Real.exp (-(1 / 3 * t))) / (3 + Real.exp (-(1 / 3 * t)))

theorem gain_mem {t : ℝ} (ht : 0 ≤ t) : gain t ∈ Icc 1 3 := by
  have h0 := Real.exp_pos (-(1 / 3 * t))
  have h1 : Real.exp (-(1 / 3 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold gain
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

/-- **A layer that hardens under the load.** Bulk and layer are alike in area and in modulus, and
the bulk creeps at the rate `σ`. The layer creeps at the rate `σ/r(t)`, with the strength ratio
`r(t) = (9 − 3·exp(−t/3))/(3 + exp(−t/3))`. -/
theorem gradual (T : ℝ) :
    IsHardeningLayer 1 (1 / 2) (norton 1 1) (fun t => norton (1 * gain t ^ (-1 : ℝ)) 1) 1 T
      (fun t => 2 + t / 2 - Real.exp (-(1 / 3 * t)))
      (fun t => 1 / 2 + 1 / 2 * Real.exp (-(1 / 3 * t)))
      (fun t => 3 / 2 - 1 / 2 * Real.exp (-(1 / 3 * t)))
      (fun t => t / 2 + 3 / 2 * (1 - Real.exp (-(1 / 3 * t))))
      (fun t => t / 2 + 1 / 2 * (1 - Real.exp (-(1 / 3 * t)))) := by
  have h1 : ∀ x t, HasDerivAt (fun t => t / 2 + x * (1 - Real.exp (-(1 / 3 * t))))
      (1 / 2 + x / 3 * Real.exp (-(1 / 3 * t))) t := fun x t =>
    (((hasDerivAt_id t).div_const 2).add
      (((decay (1 / 3) t).const_sub 1).const_mul x)).congr_deriv (by ring)
  have hB : ∀ t, HasDerivAt (fun t => t / 2 + 3 / 2 * (1 - Real.exp (-(1 / 3 * t))))
      (norton 1 1 (1 / 2 + 1 / 2 * Real.exp (-(1 / 3 * t)))) t := fun t =>
    (h1 (3 / 2) t).congr_deriv (by rw [norton_one]; ring)
  have hL : ∀ t ∈ Ico 0 T, HasDerivAt (fun t => t / 2 + 1 / 2 * (1 - Real.exp (-(1 / 3 * t))))
      (norton (1 * gain t ^ (-1 : ℝ)) 1 (3 / 2 - 1 / 2 * Real.exp (-(1 / 3 * t)))) t :=
    fun t ht => (h1 (1 / 2) t).congr_deriv (by
      have h0 := Real.exp_pos (-(1 / 3 * t))
      have h2 : Real.exp (-(1 / 3 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      have h3 : 3 - Real.exp (-(1 / 3 * t)) ≠ 0 := by linarith
      rw [norton_one, Real.rpow_neg_one, gain, inv_div]
      generalize Real.exp (-(1 / 3 * t)) = x at h3 ⊢
      rw [show 9 - 3 * x = 3 * (3 - x) by ring]
      field_simp)
  exact
    { equil := fun t _ => by ring
      compatB := fun t _ => by ring
      compatL := fun t _ => by ring
      initB := by simp
      initL := by simp
      contB := fun t _ => (h1 (3 / 2) t).continuousAt.continuousWithinAt
      contL := fun t _ => (h1 (1 / 2) t).continuousAt.continuousWithinAt
      creepB := fun t _ => (hB t).hasDerivWithinAt
      creepL := fun t ht => (hL t ht).hasDerivWithinAt }

/-- `S1` and `S2`: the creep strain of the layer is below the strain gained by the bars, by at most
1/2. -/
theorem lag_applies {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 / 2 - 1 / 2 * Real.exp (-(1 / 3 * t)) ∧
      1 / 2 - 1 / 2 * Real.exp (-(1 / 3 * t)) ≤ 1 / 2 := by
  have h := hardening_layer_lag (A := 1) (n := 1) (ρ := 3) one_pos half_pos (by norm_num) one_pos
    one_pos (by norm_num) zero_le_one (fun t ht => gain_mem ht.1) (gradual t) t ⟨ht, le_rfl⟩
  simp only [mul_zero, neg_zero, Real.exp_zero, zero_div, add_zero] at h
  constructor <;> linarith [h.1, h.2.2]

/-- `S4` for `shedding` and `gradual`: whatever strain the layer that hardens under the load has
been taken to, the other bars reach the same gain of strain at some instant. The layer that was
hard before loading has then crept more, by at most 1. -/
theorem creeps_more_applies {t : ℝ} (ht : 0 ≤ t) :
    ∃ u, 0 ≤ u ∧
      u / 2 - 1 / 4 * (1 - Real.exp (-(2 / 3 * u))) = t / 2 + (1 - Real.exp (-(1 / 3 * t))) ∧
      0 ≤ u / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * u))) -
        (t / 2 + 1 / 2 * (1 - Real.exp (-(1 / 3 * t)))) ∧
      u / 2 + 1 / 4 * (1 - Real.exp (-(2 / 3 * u))) -
        (t / 2 + 1 / 2 * (1 - Real.exp (-(1 / 3 * t)))) ≤ 1 := by
  have h1 : Real.exp (-(1 / 3 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨u, hu, hgain⟩ := intermediate_value_Icc
    (show (0 : ℝ) ≤ t + 2 * (1 - Real.exp (-(1 / 3 * t))) + 1 / 2 by linarith)
    (f := fun u => u / 2 - 1 / 4 * (1 - Real.exp (-(2 / 3 * u)))) (by fun_prop)
    (show t / 2 + (1 - Real.exp (-(1 / 3 * t))) ∈ Icc _ _ from
      ⟨by simp only [mul_zero, neg_zero, Real.exp_zero]; linarith, by
        have := Real.exp_pos (-(2 / 3 * (t + 2 * (1 - Real.exp (-(1 / 3 * t))) + 1 / 2)))
        linarith⟩)
  refine ⟨u, hu.1, hgain, ?_⟩
  have h := precarburised_layer_creeps_more (m := -2) (s := 3 / 2) (T₁ := u) (T₂ := t) one_pos
    half_pos (by norm_num) (linear_mono zero_le_one) (linear_mono third_nonneg)
    (by norm_num [norton_one]) zero_le_one (by norm_num) (by norm_num [norton_one])
    (fun v hv x hx => by
      have hg := gain_mem hv.1
      have h0 : 0 < gain v := one_pos.trans_le hg.1
      simp only [norton_one, Real.rpow_neg_one, one_mul]
      refine ⟨mul_le_mul_of_nonneg_right ?_ hx,
        mul_le_of_le_one_left hx (inv_le_one_of_one_le₀ hg.1)⟩
      rw [one_div]
      exact inv_anti₀ h0 hg.2)
    (fun v hv x hx => by
      have h0 : 0 < gain v := one_pos.trans_le (gain_mem hv.1).1
      simp only [norton_one, Real.rpow_neg_one, one_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h0.le) hx.le)
    (by rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, start_shedding]; norm_num)
    (by rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; exact shedding u) (gradual t)
    ⟨hu.1, le_rfl⟩ ⟨ht, le_rfl⟩ (by
      simp only [mul_zero, neg_zero, Real.exp_zero] at hgain ⊢
      linarith)
  simp only [mul_zero, neg_zero, Real.exp_zero] at h
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-! ## A layer of two slices, with the ductility `σ^(−2)` -/

/-- `D4`: the slice of the strength 2 carries 8/5 and creeps at the rate 16/25. -/
theorem damage_applies : damageRate (smde 1 0 2) (norton (1 / 4) 2) (8 / 5) = 1024 / 625 := by
  have h := norton_smde_steady_damageRate (A := fun _ : Unit => 1 / 4) (C := fun _ => 1) (n := 2)
    (n₁ := 0) (m₁ := 2) (r := 4 / 5) (fun _ => quarter_pos) (fun _ => one_pos) two_pos
    (by norm_num) ()
  rw [strength_quarter, show (4 / 5 * 2 : ℝ) = 8 / 5 by norm_num] at h
  rw [h, sub_zero, Real.rpow_one]
  norm_num

/-- `D5` and `D6`: beside a bulk of the strength 1 and the share 1/2, under the mean stress 1, that
slice is damaged 16/9 times as fast as the uniform layer of the same mean strength, which carries
6/5. -/
theorem rates : damageRate (smde 1 0 2) (norton (1 / 4) 2) (8 / 5) =
    16 / 9 * damageRate (smde 1 0 2) (norton (4 / 9) 2) (6 / 5) := by
  have h := ((graded_section_against_uniform (φ := ![1 / 4, 1 / 4]) (A := ![1, 1 / 4])
    (φB := 1 / 2) (AB := 1) (C := 1) (n := 2) (n₁ := 0) (m₁ := 2) (P := 1) (R := 4 / 5)
    (pos_two quarter_pos quarter_pos) (pos_two one_pos quarter_pos) half_pos one_pos one_pos
    two_pos one_pos two_pos.le (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, strength_quarter, Real.one_rpow]
      norm_num)).2.2 1).2
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, strength_quarter, mean_strength,
    mean_coefficient] at h
  norm_num at h ⊢
  exact h

/-! ## A round bar with a layer -/

/-- **A round bar of radius 1 whose layer, outside the radius 1/2, is twice as strong as its core.**
It creeps at the axial rate 1. Creep rates are proportional to stress, so the factor of the
Levy-Mises rule is 3/2 in the core and 3/4 in the layer. The equations are those of `T5`. -/
structure IsLayeredBar (σr σt σz dσr u : ℝ → ℝ) : Prop where
  cont : ContinuousOn σr (Ioc 0 1)
  deriv : ∀ r ∈ Ioo (0 : ℝ) 1 \ {1 / 2}, HasDerivAt σr (dσr r) r
  equil : ∀ r ∈ Ioo (0 : ℝ) 1 \ {1 / 2}, r * dσr r = σt r - σr r
  free : σr 1 = 0
  velocity : ContinuousOn u (Icc 0 1)
  radial : ∀ r ∈ Ioo (0 : ℝ) 1 \ {1 / 2},
    HasDerivAt u ((if r < 1 / 2 then 3 / 2 else 3 / 4) * (σr r - (σr r + σt r + σz r) / 3)) r
  hoop : ∀ r ∈ Ioc (0 : ℝ) 1 \ {1 / 2},
    u r / r = (if r < 1 / 2 then 3 / 2 else 3 / 4) * (σt r - (σr r + σt r + σz r) / 3)
  axial : ∀ r ∈ Ioc (0 : ℝ) 1 \ {1 / 2},
    1 = (if r < 1 / 2 then 3 / 2 else 3 / 4) * (σz r - (σr r + σt r + σz r) / 3)

/-- The uniaxial state with the axial stress 1 in the core and 2 in the layer solves the
equations. -/
theorem layered_bar :
    IsLayeredBar 0 0 (fun r => if r < 1 / 2 then 1 else 2) 0 (fun r => -(r / 2)) where
  cont := continuousOn_const
  deriv := fun r _ => hasDerivAt_const r 0
  equil := fun r _ => by simp
  free := rfl
  velocity := by fun_prop
  radial := fun r _ => ((hasDerivAt_id r).div_const 2).neg.congr_deriv (by
    simp only [Pi.zero_apply]
    split_ifs <;> norm_num)
  hoop := fun r hr => by
    have := hr.1.1.ne'
    simp only [Pi.zero_apply]
    split_ifs <;> field_simp <;> norm_num
  axial := fun r _ => by
    simp only [Pi.zero_apply]
    split_ifs <;> norm_num

/-- It is the only solution, by `T5`. -/
theorem layered_bar_only {σr σt σz dσr u : ℝ → ℝ} (h : IsLayeredBar σr σt σz dσr u) :
    ∀ r ∈ Ioc (0 : ℝ) 1 \ {1 / 2},
      σr r = 0 ∧ σt r = 0 ∧ σz r = if r < 1 / 2 then 1 else 2 := by
  intro r hr
  have h' := bar_steady_uniaxial_full (countable_singleton (1 / 2 : ℝ)) h.cont h.deriv h.equil
    h.free (fun r _ => by split_ifs <;> norm_num) h.velocity h.radial h.hoop h.axial
  have h1 := h'.1 r hr.1
  have h2 := h'.2 r hr
  have h3 := h.axial r hr
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2] at h3
  split_ifs at h3 ⊢ <;> linarith

/-- `T1`, `T2` and `T5`: the bar has one steady state, and it is uniaxial. -/
theorem layered_bar_applies :
    IsLayeredBar 0 0 (fun r => if r < 1 / 2 then 1 else 2) 0 (fun r => -(r / 2)) ∧
      ∀ σr σt σz dσr u : ℝ → ℝ, IsLayeredBar σr σt σz dσr u → ∀ r ∈ Ioc (0 : ℝ) 1 \ {1 / 2},
        σr r = 0 ∧ σt r = 0 ∧ σz r = if r < 1 / 2 then 1 else 2 :=
  ⟨layered_bar, fun _ _ _ _ _ h => layered_bar_only h⟩

end Part3.Example
