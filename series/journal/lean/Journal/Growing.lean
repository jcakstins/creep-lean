import Part8.Layer
import Journal.Assessment

/-!
# Steps of the article on a layer that forms under load

The technical papers prove the bounds (`W10` to `W15` of Part VIII). The article draws further
conclusions from them and from the equations of the section. Each is proved here.
-/

open Set Filter Topology

namespace Journal

variable {φ P T EL EB : ℝ}

/-! ## The simplified assessment -/

/-- **The bound needs no final state.** `Part8.IsLayered.damage` asks for a stress `s` that the
layer does not exceed. The highest stress that the layer reaches can take its place. It is enough
that the layer strains no faster than the bulk at equal stress. -/
theorem damage_without_final_state {κB κL ε e σB σL v rB rL fB C q D : ℝ → ℝ} {δ : ℝ}
    (h : Part8.IsLayered φ P T κB κL ε e σB σL v rB rL) (h₀ : σL 0 = P) (hT : 0 ≤ T)
    (hfB : Monotone fB) (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t))
    (hslow : ∀ t ∈ Ico 0 T, rL t ≤ fB (σL t)) (hκB : Antitone κB) (hκ : Antitone κL)
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t)
    (hq : ∀ t ∈ Ico 0 T, q t ≤ rL t) (hδ : 0 < δ) (hD : ContinuousOn D (Icc 0 T))
    (hD' : ∀ t ∈ Ico 0 T, ∃ y ≤ q t / δ, HasDerivWithinAt D y (Ici t) t) :
    D T - D 0 ≤ (ε T - ε 0) / δ ∧ D T - D 0 ≤ T * fB P / δ := by
  obtain ⟨m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) h.contσ
  have hPs : P ≤ σL m := h₀ ▸ hmax (left_mem_Icc.2 hT)
  have hσ := h.stress (s := σL m) h₀ hfB hB hPs
    (fun t ht hlt => (hslow t ht).trans (hfB hlt.le))
    (fun t ht hlt => absurd (hmax (Ico_subset_Icc_self ht)) (not_le.2 hlt))
  exact h.damage h₀ hT hfB hB hσ hκB hκ hC hC' hq hδ hD hD'

/-- **The excess creep strain after elastic loading.** The bound of `Part8.IsLayered.whole_life`,
with the stress that a layer takes when a section is loaded elastically, in one term. -/
theorem excess_after_elastic_loading (hEB : 0 < EB) (hEL : 0 < EL) (hφ : φ ∈ Ioo 0 1) (s : ℝ) :
    (1 / EL + 1 / EB * φ / (1 - φ)) * (EL * P / (φ * EL + (1 - φ) * EB) - P)
      + (1 / EB - 1 / EL) * (s - P) = s * (1 / EB - 1 / EL) :=
  excess_closed_form (Part8.excess_of_elastic_start hEB hEL hφ)

/-! ## Elastic changes of load -/

/-- **How layer and bulk share a load that acts elastically.** `L` and `B` are the changes of the
two stresses under the change `P` of the mean stress, with one common change of strain. This gives
the stresses of a layer that is present before loading, those after a restart, the change on
unloading, and, for the total form without creep, the stresses at any time. -/
theorem elastic_share {L B : ℝ} (hφ : φ ∈ Ioo 0 1) (hEL : 0 < EL) (hEB : 0 < EB)
    (hload : φ * L + (1 - φ) * B = P) (hstrain : L / EL = B / EB) :
    L = EL * P / (φ * EL + (1 - φ) * EB) ∧ B = EB * P / (φ * EL + (1 - φ) * EB) := by
  have h1 : 0 < 1 - φ := by linarith [hφ.2]
  have hpos : 0 < φ * EL + (1 - φ) * EB := add_pos (mul_pos hφ.1 hEL) (mul_pos h1 hEB)
  rw [div_eq_div_iff hEL.ne' hEB.ne'] at hstrain
  rw [eq_div_iff hpos.ne', eq_div_iff hpos.ne', ← hload]
  exact ⟨by linear_combination (1 - φ) * hstrain, by linear_combination -φ * hstrain⟩

/-- **Residual stress of a layer that formed under load.** Layer and bulk both carry `P` when the
load is removed. The removal changes their stresses by `L` and `B`, elastically. -/
theorem residual_stress {L B : ℝ} (hφ : φ ∈ Ioo 0 1) (hEL : 0 < EL) (hEB : 0 < EB)
    (hload : φ * (P + L) + (1 - φ) * (P + B) = 0) (hstrain : L / EL = B / EB) :
    P + L = -((1 - φ) * (EL - EB) / (φ * EL + (1 - φ) * EB)) * P := by
  have h1 : 0 < 1 - φ := by linarith [hφ.2]
  obtain ⟨D, hD⟩ : ∃ D, D = φ * EL + (1 - φ) * EB := ⟨_, rfl⟩
  have hpos : D ≠ 0 := hD ▸ (add_pos (mul_pos hφ.1 hEL) (mul_pos h1 hEB)).ne'
  rw [(elastic_share (P := -P) hφ hEL hEB (by linear_combination hload) hstrain).1, ← hD]
  field_simp
  rw [hD]
  ring

/-- **A restart restores the stresses.** The load is removed and applied again, both elastically. -/
theorem restart {L B L' B' : ℝ} (hφ : φ ∈ Ioo 0 1) (hEL : 0 < EL) (hEB : 0 < EB)
    (hoff : φ * L + (1 - φ) * B = -P) (hstrain : L / EL = B / EB)
    (hon : φ * L' + (1 - φ) * B' = P) (hstrain' : L' / EL = B' / EB) :
    L + L' = 0 ∧ B + B' = 0 := by
  obtain ⟨h1, h2⟩ := elastic_share hφ hEL hEB hoff hstrain
  obtain ⟨h3, h4⟩ := elastic_share hφ hEL hEB hon hstrain'
  rw [h1, h2, h3, h4]
  constructor <;> ring

/-- With the total form both strains are the sum of an elastic and an inelastic part. The inelastic
strains of layer and bulk then differ by the difference of the elastic strains. -/
theorem total_form_difference {ε L B cL cB : ℝ} (hL : ε = L / EL + cL) (hB : ε = B / EB + cB) :
    cL - cB = B / EB - L / EL := by linarith

/-! ## Early creep -/

/-- **The ratio of two creep strains just after loading is the ratio of the creep rates.** -/
theorem early_ratio {c c' : ℝ → ℝ} {r r' : ℝ} (h0 : c 0 = 0) (h0' : c' 0 = 0) (hr : r ≠ 0)
    (hc : HasDerivWithinAt c r (Ioi 0) 0) (hc' : HasDerivWithinAt c' r' (Ioi 0) 0) :
    Tendsto (fun t => c' t / c t) (𝓝[>] 0) (𝓝 (r' / r)) := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hc hc'
  refine (hc'.div hc hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t ≠ 0 := (mem_Ioi.1 ht).ne'
  simp only [Pi.div_apply, slope_def_field, h0, h0', sub_zero]
  field_simp

/-- **The creep rates of the two layers just after loading.** The layer that formed under load
carries `P`, the one that was there before carries its elastic share. Both creep at the rate
`A * σ ^ n`. -/
theorem early_rates {A n : ℝ} (hA : A ≠ 0) (hP : 0 < P) (hφ : φ ∈ Ioo 0 1) (hEL : 0 < EL)
    (hEB : 0 < EB) :
    A * (EL * P / (φ * EL + (1 - φ) * EB)) ^ n / (A * P ^ n) =
      (EL / (φ * EL + (1 - φ) * EB)) ^ n := by
  have hpos : 0 < φ * EL + (1 - φ) * EB :=
    add_pos (mul_pos hφ.1 hEL) (mul_pos (by linarith [hφ.2]) hEB)
  rw [mul_div_mul_left _ _ hA, mul_div_right_comm, Real.mul_rpow (div_pos hEL hpos).le hP.le,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hP n).ne']

/-! ## The normalised problem -/

/-- **Few parameters.** The bulk creeps at the rate `A * σ ^ n` and the layer more slowly by the
factor `k`. Neither is in compression. With the stress of the layer over `P` and the time over the
redistribution time `P / (EB * (A * P ^ n))`, only the ratio of the moduli, `φ`, `n` and `k` are
left. The share `φ` may be zero, which is the thin layer. -/
theorem normalised_stress {A n k : ℝ} {σ v : ℝ → ℝ} (hφ : φ ∈ Ico 0 1) (hEL : 0 < EL)
    (hEB : 0 < EB) (hA : 0 < A) (hP : 0 < P) (hσ : ∀ t ∈ Ico 0 T, 0 ≤ σ t)
    (hσ' : ∀ t ∈ Ico 0 T, φ * σ t ≤ P) (hrate : ∀ t ∈ Ico 0 T, HasDerivWithinAt σ (v t) (Ici t) t)
    (hv : ∀ t ∈ Ico 0 T, v t * (1 / EL + φ / ((1 - φ) * EB)) =
      A * ((P - φ * σ t) / (1 - φ)) ^ n - A * σ t ^ n / k) :
    let red := P / (EB * (A * P ^ n))
    let y := fun x => σ (red * x) / P
    ∀ x, red * x ∈ Ico 0 T → HasDerivWithinAt y
      ((((1 - φ * y x) / (1 - φ)) ^ n - y x ^ n / k) / (EB / EL + φ / (1 - φ))) (Ici x) x := by
  intro red y x hx
  have h1 : 0 < 1 - φ := by linarith [hφ.2]
  have hPn : 0 < P ^ n := Real.rpow_pos_of_pos hP n
  have hred : 0 < red := div_pos hP (mul_pos hEB (mul_pos hA hPn))
  have hy : σ (red * x) = P * y x := by
    simp only [y]
    field_simp
  have hchain : HasDerivWithinAt y (v (red * x) * red / P) (Ici x) x := by
    refine HasDerivWithinAt.div_const ?_ P
    refine (hrate _ hx).comp x (((hasDerivWithinAt_id x _).const_mul red).congr_deriv
      (mul_one red)) fun z hz => ?_
    exact mul_le_mul_of_nonneg_left hz hred.le
  refine hchain.congr_deriv ?_
  have hy0 : 0 ≤ y x := div_nonneg (hσ _ hx) hP.le
  have hb0 : 0 ≤ (1 - φ * y x) / (1 - φ) := by
    refine div_nonneg ?_ h1.le
    have := hσ' _ hx
    rw [hy] at this
    nlinarith
  have hbulk : (P - φ * σ (red * x)) / (1 - φ) = P * ((1 - φ * y x) / (1 - φ)) := by
    rw [hy]
    ring
  have h := hv _ hx
  rw [hbulk, hy, Real.mul_rpow hP.le hb0, Real.mul_rpow hP.le hy0] at h
  have hD : 0 < EB / EL + φ / (1 - φ) :=
    add_pos_of_pos_of_nonneg (div_pos hEB hEL) (div_nonneg hφ.1 h1.le)
  have hK : EB * (1 / EL + φ / ((1 - φ) * EB)) = EB / EL + φ / (1 - φ) := by
    field_simp
  rw [eq_div_iff hD.ne', ← hK]
  have hr : red / P * (EB * (A * P ^ n)) = 1 := by
    simp only [red]
    field_simp
  linear_combination (EB * red / P) * h +
    (((1 - φ * y x) / (1 - φ)) ^ n - y x ^ n / k) * hr

/-- **The creep strain of a thin layer.** `y` is its stress over `P` and `x` the time over the
redistribution time. `z` is its creep strain over the elastic strain `P / EB`, and `m` the ratio
`EL / EB` of the moduli. -/
theorem thin_layer_strain {m n k X : ℝ} {y z : ℝ → ℝ} (hm : m ≠ 0) (hy : ContinuousOn y (Icc 0 X))
    (hy' : ∀ x ∈ Ico 0 X, HasDerivWithinAt y (m * (1 - y x ^ n / k)) (Ici x) x)
    (hz : ContinuousOn z (Icc 0 X)) (hz0 : z 0 = 0)
    (hz' : ∀ x ∈ Ico 0 X, HasDerivWithinAt z (y x ^ n / k) (Ici x) x) :
    ∀ x ∈ Icc 0 X, z x = x - (y x - y 0) / m := by
  intro x hx
  have h := constant_of_has_deriv_right_zero (f := fun u => z u + y u / m - u)
    ((hz.add (hy.div_const m)).sub continuousOn_id)
    (fun u hu => (((hz' u hu).add ((hy' u hu).div_const m)).sub
      (hasDerivWithinAt_id u _)).congr_deriv (by field_simp; ring)) x hx
  simp only [hz0, zero_add, sub_zero] at h
  linear_combination h

/-- **The thin layers of the two sequences** differ in creep strain by the difference of the elastic
strains of the two materials at `P`, less the strain that belongs to the stress that still separates
them. They start with the stresses `P` and `P * EL / EB`. -/
theorem thin_layer_difference {x y y' : ℝ} (hEL : 0 < EL) (hEB : 0 < EB) :
    P / EB * (x - (y' - EL / EB) / (EL / EB)) - P / EB * (x - (y - 1) / (EL / EB)) =
      P * (1 / EB - 1 / EL) - P / EL * (y' - y) := by
  field_simp
  ring

end Journal
