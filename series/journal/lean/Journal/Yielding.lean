import Part8.Example

/-!
# A layer that is present before loading, beside a bulk that yields

The article on a layer that is present before loading compares the creep strain of the layer with
that of the same section without a layer. Here the bulk may yield when the load is applied, and may
go on to yield while the layer relaxes. The model is `Part8.IsLayered`, the section of Part VIII.
-/

open Set

namespace Journal

open Part8

variable {φ P T kB kL r q ρ : ℝ} {ε e σB σL v rB rL C a p : ℝ → ℝ} {fB Y : ℝ → ℝ}
  {fL : ℝ → ℝ → ℝ}

/-- **What the homogeneous assessment misses if the bulk yields.** The layer is present before the
load is applied and starts at the stress `σL 0`. The bulk creeps by the law `fB`, which does not
fall with stress, and yields at the rate `a`. Its yield stress after the plastic strain `p` is `Y
p`, which rises with `p`. Up to the stress `r` the layer creeps no faster than the bulk beside it,
and `r` lies between `P` and the stress of the layer at the start. The plastic strain `q` hardens
the bulk at least to the stress that it carries beside a layer at `r`. This stress is at most `P`,
so that the plastic strain that `P` alone causes will do for `q`. Then the stress of the layer
never falls below `r`, the plastic strain of the bulk never exceeds `q`, and the inelastic strain
of the layer exceeds the creep strain `t * fB P` of the section without a layer by at most two
terms. The first is the elastic strain that the layer sheds. The second is the plastic strain that
the bulk had still to do when the load had been applied. -/
theorem creepStrain_le_homogeneous_of_yield
    (h : IsLayered φ P T (fun _ => kB) (fun _ => kL) ε e σB σL v rB rL)
    (hPr : P ≤ r) (hr : r ≤ σL 0) (hfB : Monotone fB)
    (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t) + a t) (ha : ∀ t ∈ Ico 0 T, 0 ≤ a t)
    (hL : ∀ t ∈ Ico 0 T, rL t = fL t (σL t))
    (hs : ∀ t ∈ Ico 0 T, ∀ x ≤ r, fL t x ≤ fB ((P - φ * x) / (1 - φ)))
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t)
    (hp : ContinuousOn p (Icc 0 T)) (hp' : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (a t) (Ici t) t)
    (hY : StrictMono Y) (hyield : ∀ t ∈ Ico 0 T, a t = 0 ∨ Y (p t) ≤ σB t)
    (hq : (P - φ * r) / (1 - φ) ≤ Y q) (hp₀ : p 0 ≤ q) :
    ∀ t ∈ Icc 0 T, r ≤ σL t ∧ p t ≤ q ∧
      C t - C 0 ≤ t * fB P + (kL + kB * φ / (1 - φ)) * (σL 0 - r) + (q - p 0) := by
  have hφ : 0 < 1 - φ := by linarith [h.share.2]
  have hK : 0 < kL + kB * φ / (1 - φ) := h.compliance_pos 0
  have hσB : ∀ t ∈ Icc 0 T, σB t = (P - φ * σL t) / (1 - φ) := fun t ht => by
    rw [eq_div_iff hφ.ne', ← h.equil t ht]
    ring
  have hlow : ∀ t ∈ Icc 0 T, r ≤ σL t :=
    Part1.comparison (u := fun _ => r) (u' := fun _ => 0) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) h.contσ h.rateσ hr fun t ht hlt => by
        refine nonneg_of_mul_nonneg_left ?_ hK
        rw [h.gain t ht, hB t ht, hL t ht, hσB t (Ico_subset_Icc_self ht)]
        linarith [hs t ht _ hlt.le, ha t ht]
  have hbulk : ∀ t ∈ Icc 0 T, σB t ≤ (P - φ * r) / (1 - φ) := fun t ht => by
    rw [hσB t ht]
    exact div_le_div_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left (hlow t ht) h.share.1.le]) hφ.le
  have hmean : (P - φ * r) / (1 - φ) ≤ P := by
    rw [div_le_iff₀ hφ]
    nlinarith [h.share.1]
  have hflow : ∀ t ∈ Icc 0 T, p t ≤ q :=
    Part1.comparison (v' := fun _ => 0) hp hp' continuousOn_const
      (fun t _ => hasDerivWithinAt_const t _ _) hp₀ fun t ht hlt => by
        refine (hyield t ht).elim (fun h3 => h3.le) fun h3 => ?_
        linarith [hY hlt, hbulk t (Ico_subset_Icc_self ht)]
  intro t ht
  refine ⟨hlow t ht, hflow t ht, ?_⟩
  have h1 := Part1.comparison
    (u := fun t => C t - C 0 + (kL + kB * φ / (1 - φ)) * (σL t - σL 0) - (p t - p 0))
    (v := fun t => t * fB P) (v' := fun _ => fB P)
    (((hC.sub continuousOn_const).add (continuousOn_const.mul
      (h.contσ.sub continuousOn_const))).sub (hp.sub continuousOn_const))
    (fun z hz => (((hC' z hz).sub_const _).add (((h.rateσ z hz).sub_const _).const_mul _)).sub
      ((hp' z hz).sub_const _))
    (by fun_prop) (fun z _ => by simpa using ((hasDerivAt_id z).mul_const (fB P)).hasDerivWithinAt)
    (by simp) (fun z hz _ => by
      have h2 := h.gain z hz
      have h3 := hfB ((hbulk z (Ico_subset_Icc_self hz)).trans hmean)
      rw [hB z hz] at h2
      linarith) t ht
  have h2 := mul_le_mul_of_nonneg_left (hlow t ht) hK.le
  have h3 := hflow t ht
  linarith

/-- The conditions hold for `Part8.Example.flowing_again`: a layer that is three times as stiff as
the bulk and creeps three times as slowly, and a bulk that yields again while the layer relaxes. -/
theorem yield_applies (T : ℝ) : ∀ t ∈ Icc 0 T, 3 / 2 ≤ Example.fallingStress t ∧
    Example.secondFlow t ≤ 1 / 2 ∧ Example.fallingCreep t - Example.fallingCreep 0 ≤
      t * 1 + (1 / 3 + 1 * (1 / 2) / (1 - 1 / 2)) * (Example.fallingStress 0 - 3 / 2) +
        (1 / 2 - Example.secondFlow 0) :=
  creepStrain_le_homogeneous_of_yield (Example.flowing_again T) (fB := id) (fL := fun _ x => x / 3)
    (Y := fun p => 1 / 4 + 3 / 2 * p) (by norm_num) (by norm_num [Example.fallingStress])
    monotone_id (fun _ _ => rfl) (fun t _ => by positivity) (fun _ _ => rfl)
    (fun _ _ => (steady_stress Example.share_half monotone_id Example.third_monotone
      (by norm_num)).1)
    (fun t _ => (Example.fallingCreep_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (Example.fallingCreep_deriv t).hasDerivWithinAt)
    (fun t _ => (Example.secondFlow_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (Example.secondFlow_deriv t).hasDerivWithinAt) (fun x y h => by linarith)
    (fun t _ => Or.inr (by simp only [Example.secondFlow, Example.fallingStress]; linarith))
    (by norm_num) (by norm_num [Example.secondFlow])

/-- **No correction although the bulk has yielded on loading.** One exponent is not needed: the
layer creeps at the stress `x` as fast as the bulk at `x / ρ`. If the ratio of the stresses at the
start is at most `ρ`, and the layer starts at or above the mean stress, the bulk is unloaded, does
not yield in the dwell, and the assessment without a layer is conservative at every time. -/
theorem homogeneous_conservative_after_yield
    (h : IsLayered φ P T (fun _ => kB) (fun _ => kL) ε e σB σL v rB rL)
    (hP : P ≤ σL 0) (hfB : Monotone fB) (hρ : 0 < ρ)
    (hratio : σL 0 ≤ ρ * σB 0) (hT : 0 ≤ T)
    (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t) + a t) (ha : ∀ t ∈ Ico 0 T, 0 ≤ a t)
    (hL : ∀ t ∈ Ico 0 T, rL t = fB (σL t / ρ))
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t)
    (hp : ContinuousOn p (Icc 0 T)) (hp' : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (a t) (Ici t) t)
    (hY : StrictMono Y) (hyield : ∀ t ∈ Ico 0 T, a t = 0 ∨ Y (p t) ≤ σB t)
    (h₀ : σB 0 ≤ Y (p 0)) :
    ∀ t ∈ Icc 0 T, p t ≤ p 0 ∧ C t - C 0 ≤ t * fB P := by
  have hφ : 0 < 1 - φ := by linarith [h.share.2]
  have hσ₀ : (P - φ * σL 0) / (1 - φ) = σB 0 := by
    rw [div_eq_iff hφ.ne', ← h.equil 0 ⟨le_rfl, hT⟩]
    ring
  intro t ht
  have h1 := creepStrain_le_homogeneous_of_yield (fL := fun _ x => fB (x / ρ)) (q := p 0)
    h hP le_rfl hfB hB ha hL (fun _ _ x hx => hfB (by
      rw [div_le_iff₀ hρ]
      have h2 : σB 0 ≤ (P - φ * x) / (1 - φ) := by
        rw [← hσ₀]
        exact div_le_div_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_left hx h.share.1.le]) hφ.le
      nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le])) hC hC' hp hp' hY hyield
    (hσ₀.trans_le h₀) le_rfl t ht
  exact ⟨h1.2.1, by simpa using h1.2.2⟩

/-- The steady-state stress of the layer meets the condition of the theorem on its creep rate. -/
theorem slower_below_steady (hφ : φ ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ) (hfB : Monotone fB) {x : ℝ}
    (hx : x ≤ ρ * P / (1 + φ * (ρ - 1))) : fB (x / ρ) ≤ fB ((P - φ * x) / (1 - φ)) := by
  have h1 : 0 < 1 - φ := by linarith [hφ.2]
  have h2 : 0 < 1 + φ * (ρ - 1) := by nlinarith [mul_pos hφ.1 hρ]
  refine hfB ?_
  rw [le_div_iff₀ h2] at hx
  rw [div_le_div_iff₀ hρ h1]
  nlinarith

/-- The allowance of Theorem 1 for two bars is `K` times the stress that the layer sheds. -/
theorem allowance_eq {EL EB L₀ B₀ Ls Bs : ℝ} (hφ : φ ∈ Ioo (0 : ℝ) 1) (hEL : 0 < EL)
    (hEB : 0 < EB) (hload : φ * L₀ + (1 - φ) * B₀ = φ * Ls + (1 - φ) * Bs) (hLs : Ls ≤ L₀) :
    (L₀ - Ls) / EL - min ((L₀ - Ls) / EL) ((B₀ - Bs) / EB) =
      (1 / EL + 1 / EB * φ / (1 - φ)) * (L₀ - Ls) := by
  have h1 : 0 < 1 - φ := by linarith [hφ.2]
  have h2 : B₀ - Bs = -(φ / (1 - φ)) * (L₀ - Ls) := by
    field_simp
    linarith
  have h3 : (B₀ - Bs) / EB ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by
    rw [h2]
    nlinarith [div_pos hφ.1 h1]) hEB.le
  rw [min_eq_right (h3.trans (div_nonneg (by linarith) hEL.le)), h2]
  field_simp
  ring

/-- The stress ratio after loading, if the bulk has the plastic strain `p` and the layer none. -/
theorem ratio_after_loading {EL EB L₀ B₀ p : ℝ} (hEL : 0 < EL) (hEB : 0 < EB) (hB : 0 < B₀)
    (hstrain : L₀ / EL = B₀ / EB + p) : L₀ / B₀ = EL / EB * (1 + EB * p / B₀) := by
  field_simp at hstrain ⊢
  linarith

/-- The first limiting strain range is at least two yield strains of the bulk on the condition of
Corollary 4(a), and only then. -/
theorem two_yield_strains {s m ρ : ℝ} (hm : 0 < m) :
    2 ≤ (s + min m ρ) / m ↔ 2 * m - min m ρ ≤ s := by
  rw [le_div_iff₀ hm]
  constructor <;> intro h <;> linarith

/-- The mean stress can take the place of the steady-state stress of the layer: if the layer creeps
no faster than the bulk at `P`, it creeps no faster than the bulk beside it up to `P`. -/
theorem mean_stress_admissible {fB fL : ℝ → ℝ} {φ P : ℝ} (hφ : φ ∈ Ioo 0 1) (hfB : Monotone fB)
    (hfL : Monotone fL) (hP : fL P ≤ fB P) : ∀ x ≤ P, fL x ≤ fB ((P - φ * x) / (1 - φ)) := by
  intro x hx
  refine (hfL hx).trans (hP.trans (hfB ?_))
  rw [le_div_iff₀ (by linarith [hφ.2])]
  nlinarith [hφ.1]

/-- The conditions of `homogeneous_conservative_after_yield` hold for `Part8.Example.formed`: the
layer starts at the stress of the bulk, which is then at its yield stress, and creeps as fast as the
bulk at a third of the stress. -/
theorem after_yield_applies {T : ℝ} (hT : 0 ≤ T) : ∀ t ∈ Icc 0 T, (1 / 2 : ℝ) ≤ 1 / 2 ∧
    Example.formedCreep t - Example.formedCreep 0 ≤ t * 1 :=
  homogeneous_conservative_after_yield (Example.formed T) (fB := id) (a := fun _ => 0)
    (p := fun _ => 1 / 2) (Y := fun x => 1 / 2 + x) (ρ := 3) (by norm_num [Example.layerStress])
    monotone_id (by norm_num) (by norm_num [Example.layerStress]) hT (fun _ _ => by simp)
    (fun _ _ => le_rfl) (fun _ _ => by simp)
    (fun t _ => (Example.formedCreep_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (Example.formedCreep_deriv t).hasDerivWithinAt) continuousOn_const
    (fun t _ => hasDerivWithinAt_const t _ _) (fun x y h => by simpa using h)
    (fun _ _ => Or.inl rfl) (by norm_num [Example.layerStress])

end Journal
