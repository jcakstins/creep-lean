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

variable {φ P T kB kL r q : ℝ} {ε e σB σL v rB rL C a p : ℝ → ℝ} {fB Y : ℝ → ℝ} {fL : ℝ → ℝ → ℝ}

/-- **What the homogeneous assessment misses if the bulk yields.** The layer is present before the
load is applied and starts at the stress `σL 0`. The bulk creeps by the law `fB`, which does not
fall with stress, and yields at the rate `a`. Its yield stress after the plastic strain `p` is `Y
p`, which rises with `p`, and `q` is the plastic strain that the mean stress `P` alone causes in the
bulk material. Up to the stress `r` the layer creeps no faster than the bulk beside it, and `r` lies
between `P` and the stress of the layer at the start. Then the stress of the layer never falls below
`r`, and its inelastic strain exceeds the creep strain `t * fB P` of the section without a layer by
at most two terms. The first is the elastic strain that the layer sheds. The second is the plastic
strain that the bulk had still to do when the load had been applied. -/
theorem creepStrain_le_homogeneous_of_yield
    (h : IsLayered φ P T (fun _ => kB) (fun _ => kL) ε e σB σL v rB rL)
    (hPr : P ≤ r) (hr : r ≤ σL 0) (hfB : Monotone fB)
    (hB : ∀ t ∈ Ico 0 T, rB t = fB (σB t) + a t) (ha : ∀ t ∈ Ico 0 T, 0 ≤ a t)
    (hL : ∀ t ∈ Ico 0 T, rL t = fL t (σL t))
    (hs : ∀ t ∈ Ico 0 T, ∀ x ≤ r, fL t x ≤ fB ((P - φ * x) / (1 - φ)))
    (hC : ContinuousOn C (Icc 0 T)) (hC' : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (rL t) (Ici t) t)
    (hp : ContinuousOn p (Icc 0 T)) (hp' : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (a t) (Ici t) t)
    (hY : StrictMono Y) (hyield : ∀ t ∈ Ico 0 T, a t = 0 ∨ Y (p t) ≤ σB t) (hq : Y q = P)
    (hp₀ : p 0 ≤ q) :
    ∀ t ∈ Icc 0 T, r ≤ σL t ∧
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
  have hbulk : ∀ t ∈ Icc 0 T, σB t ≤ P := fun t ht => by
    rw [hσB t ht, div_le_iff₀ hφ]
    nlinarith [h.share.1, hlow t ht]
  have hflow : ∀ t ∈ Icc 0 T, p t ≤ q :=
    Part1.comparison (v' := fun _ => 0) hp hp' continuousOn_const
      (fun t _ => hasDerivWithinAt_const t _ _) hp₀ fun t ht hlt => by
        refine (hyield t ht).elim (fun h3 => h3.le) fun h3 => ?_
        linarith [hY hlt, hbulk t (Ico_subset_Icc_self ht)]
  intro t ht
  refine ⟨hlow t ht, ?_⟩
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
      have h3 := hfB (hbulk z (Ico_subset_Icc_self hz))
      rw [hB z hz] at h2
      linarith) t ht
  have h2 := mul_le_mul_of_nonneg_left (hlow t ht) hK.le
  have h3 := hflow t ht
  linarith

/-- The conditions hold for `Part8.Example.flowing_again`: a layer that is three times as stiff as
the bulk and creeps three times as slowly, and a bulk that yields again while the layer relaxes. -/
theorem yield_applies (T : ℝ) : ∀ t ∈ Icc 0 T, 3 / 2 ≤ Example.fallingStress t ∧
    Example.fallingCreep t - Example.fallingCreep 0 ≤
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

end Journal
