module

public import Part7.Comparison

/-!
# Structures with one way to move

The strain at every point is a fixed multiple `b i` of one displacement `w`: bars in parallel
(`b i = 1`), a circular shaft in torsion (`b i` is the radius), a beam whose neutral axis cannot
move (`b i` is the distance from it). In these structures creep at one point always adds load to
the others, so two runs bound every material.

| Part | Content |
|---|---|
| B | creep strain and displacement lie between the slow and the fast run; what follows for stress |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Part7

/-- **A structure with one displacement `w`.** Point `i` has modulus `E i`, weight `φ i` (its share
of the area or volume) and strain `b i * w`. `Q` is the load that does work on `w`, and `m i` is a
mismatch strain such as thermal expansion. Both may vary with time. `σ i` and `c i` are the stress
and the creep strain. The positive direction of stress and strain at each point is chosen so that
`b i` is not negative. -/
structure IsOneParameter {ι : Type*} [Fintype ι] (E φ b : ι → ℝ) (Q : ℝ → ℝ) (m : ι → ℝ → ℝ)
    (T : ℝ) (w : ℝ → ℝ) (σ c : ι → ℝ → ℝ) : Prop where
  equil : ∀ t ∈ Icc 0 T, ∑ i, φ i * b i * σ i t = Q t
  compat : ∀ i, ∀ t ∈ Icc 0 T, σ i t / E i + c i t + m i t = b i * w t

section
variable {ι : Type*} [Fintype ι] {E φ b : ι → ℝ} {Q w : ℝ → ℝ} {m σ c r : ι → ℝ → ℝ} {T : ℝ}

/-- The stiffness of the structure: the load for a unit displacement. -/
def stiffness (E φ b : ι → ℝ) : ℝ := ∑ i, φ i * b i ^ 2 * E i

/-- The coupling of a structure with one displacement. -/
noncomputable def coupling [DecidableEq ι] (E φ b : ι → ℝ) (i j : ι) : ℝ :=
  E i * b i * (φ j * b j * E j) / stiffness E φ b - if i = j then E i else 0

/-- The stress without creep: that of the elastic structure under the load and the mismatch. -/
noncomputable def elasticStress (E φ b : ι → ℝ) (Q : ℝ → ℝ) (m : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  E i * (b i * ((Q t + ∑ j, φ j * b j * E j * m j t) / stiffness E φ b) - m i t)

theorem stiffness_pos (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i) (hb : ∃ i, b i ≠ 0) :
    0 < stiffness E φ b := by
  obtain ⟨i, hi⟩ := hb
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · have := hE j
    have := hφ j
    positivity
  · have := hE i
    have := hφ i
    positivity

/-- The displacement is the elastic one for the load, the mismatch and the creep strains. -/
theorem IsOneParameter.displacement_eq (hE : ∀ i, 0 < E i) (hK : 0 < stiffness E φ b)
    (h : IsOneParameter E φ b Q m T w σ c) {t : ℝ} (ht : t ∈ Icc 0 T) :
    w t = (Q t + ∑ j, φ j * b j * E j * (c j t + m j t)) / stiffness E φ b := by
  rw [eq_div_iff hK.ne', ← h.equil t ht, ← Finset.sum_add_distrib, stiffness, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := h.compat i t ht
  have := (hE i).ne'
  have e2 : σ i t = E i * (b i * w t - c i t - m i t) := by
    rw [← e]
    field_simp
    ring
  rw [e2]
  ring

/-- The stress is the elastic stress plus what the creep strains add through the coupling. -/
theorem IsOneParameter.stress_eq [DecidableEq ι] (hE : ∀ i, 0 < E i)
    (hK : 0 < stiffness E φ b) (h : IsOneParameter E φ b Q m T w σ c) (i : ι) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    σ i t = stress (coupling E φ b) (elasticStress E φ b Q m) c i t := by
  have e := h.compat i t ht
  have hw := h.displacement_eq hE hK ht
  have := (hE i).ne'
  have e2 : σ i t = E i * (b i * w t - c i t - m i t) := by
    rw [← e]
    field_simp
    ring
  have hsum : ∑ j, coupling E φ b i j * c j t =
      E i * b i * (∑ j, φ j * b j * E j * c j t) / stiffness E φ b - E i * c i t := by
    simp only [coupling, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [stress, elasticStress, hsum, e2, hw]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- **B1 (bars, shafts and beams with a fixed axis).** In a structure with one displacement, let
the creep rate at each point lie between a slow curve `lo` and a fast curve `hi`, neither of which
decreases with stress. The load and the mismatch strains may vary with time. Then the creep strain
at every point and instant lies between those of the slow run and the fast run. -/
theorem oneParameter_creepStrain {lo hi : ι → ℝ → ℝ → ℝ} {wLo wHi : ℝ → ℝ}
    {σLo σHi cLo cHi rLo rHi : ι → ℝ → ℝ}
    (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i) (hb : ∀ i, 0 ≤ b i) (hb' : ∃ i, b i ≠ 0)
    (hlo : ∀ i, ∀ t ∈ Ico 0 T, Monotone (lo i t)) (hhi : ∀ i, ∀ t ∈ Ico 0 T, Monotone (hi i t))
    (s : IsOneParameter E φ b Q m T w σ c) (sL : IsOneParameter E φ b Q m T wLo σLo cLo)
    (sH : IsOneParameter E φ b Q m T wHi σHi cHi)
    (h : IsHistory T c r) (hL : IsHistory T cLo rLo) (hH : IsHistory T cHi rHi)
    (hband : ∀ i, ∀ t ∈ Ico 0 T, r i t ∈ Icc (lo i t (σ i t)) (hi i t (σ i t)))
    (hrL : ∀ i, ∀ t ∈ Ico 0 T, rLo i t = lo i t (σLo i t))
    (hrH : ∀ i, ∀ t ∈ Ico 0 T, rHi i t = hi i t (σHi i t))
    (h0L : ∀ i, cLo i 0 = c i 0) (h0H : ∀ i, cHi i 0 = c i 0) :
    ∀ i, ∀ t ∈ Icc 0 T, c i t ∈ Icc (cLo i t) (cHi i t) := by
  classical
  have hK := stiffness_pos hE hφ hb'
  -- the reference strain is the strain of the structure, or any positive strain where that is zero
  let v : ι → ℝ := fun i => if b i = 0 then 1 else b i
  have hv : ∀ i, 0 < v i := by
    intro i
    by_cases h0 : b i = 0
    · simp [v, h0]
    · simpa [v, h0] using lt_of_le_of_ne (hb i) (Ne.symm h0)
  refine creepStrain_mem_two_runs (G := coupling E φ b) (a := elasticStress E φ b Q m) (v := v)
    hv (fun i j hij => ?_) (fun i => ?_) hlo hhi h hL hH ?_ ?_ ?_ h0L h0H
  · rw [coupling, ite_eq_right hij, sub_zero]
    have := hE i
    have := hE j
    have := hφ j
    have := hb i
    have := hb j
    positivity
  · have e : ∑ j, coupling E φ b i j * v j = E i * b i - E i * v i := by
      have e1 : ∑ j, φ j * b j * E j * v j = stiffness E φ b := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h0 : b j = 0
        · simp [h0]
        · simp only [v, h0, ite_false]
          ring
      have e2 : ∑ j, coupling E φ b i j * v j =
          E i * b i * (∑ j, φ j * b j * E j * v j) / stiffness E φ b - E i * v i := by
        simp only [coupling, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e2, e1, mul_div_assoc, div_self hK.ne', mul_one]
    rw [e]
    by_cases h0 : b i = 0
    · simp only [v, h0, ite_true]
      linarith [hE i]
    · simp [v, h0]
  · intro i t ht
    rw [← s.stress_eq hE hK i (Ico_subset_Icc_self ht)]
    exact hband i t ht
  · intro i t ht
    rw [← sL.stress_eq hE hK i (Ico_subset_Icc_self ht)]
    exact hrL i t ht
  · intro i t ht
    rw [← sH.stress_eq hE hK i (Ico_subset_Icc_self ht)]
    exact hrH i t ht

/-- **B2 (the displacement follows the creep strain).** In two histories of the same structure
under the same load and mismatch, if the first has no more creep strain than the second at any
point, it has no more displacement. With `B1`: the displacement of every material in the band lies
between those of the two runs. -/
theorem oneParameter_displacement_le {w' : ℝ → ℝ} {σ' c' : ι → ℝ → ℝ} {t : ℝ}
    (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i) (hb : ∀ i, 0 ≤ b i) (hb' : ∃ i, b i ≠ 0)
    (s : IsOneParameter E φ b Q m T w σ c) (s' : IsOneParameter E φ b Q m T w' σ' c')
    (ht : t ∈ Icc 0 T) (hc : ∀ i, c i t ≤ c' i t) : w t ≤ w' t := by
  have hK := stiffness_pos hE hφ hb'
  rw [s.displacement_eq hE hK ht, s'.displacement_eq hE hK ht]
  refine div_le_div_of_nonneg_right ?_ hK.le
  gcongr with i _
  · have := hE i
    have := hφ i
    have := hb i
    positivity
  · exact hc i

/-- **B3 (what the two runs say about stress).** Where the creep strain and the displacement of a
history lie between those of two others, as `B1` and `B2` give, its stress lies between the stresses
of those two, widened by the elastic stress of the gap between their creep strains. The gap grows
with time, so this bound becomes loose. -/
theorem oneParameter_stress_mem {wLo wHi : ℝ → ℝ} {σLo σHi cLo cHi : ι → ℝ → ℝ} {t : ℝ}
    (hE : ∀ i, 0 < E i) (hb : ∀ i, 0 ≤ b i) (s : IsOneParameter E φ b Q m T w σ c)
    (sL : IsOneParameter E φ b Q m T wLo σLo cLo) (sH : IsOneParameter E φ b Q m T wHi σHi cHi)
    (ht : t ∈ Icc 0 T) (hc : ∀ i, c i t ∈ Icc (cLo i t) (cHi i t)) (hw : w t ∈ Icc (wLo t) (wHi t))
    (i : ι) : σ i t ∈ Icc (σLo i t - E i * (cHi i t - cLo i t))
      (σHi i t + E i * (cHi i t - cLo i t)) := by
  have hE' := (hE i).ne'
  have e := s.compat i t ht
  have eL := sL.compat i t ht
  have eH := sH.compat i t ht
  have h1 := mul_le_mul_of_nonneg_left hw.1 (hb i)
  have h2 := mul_le_mul_of_nonneg_left hw.2 (hb i)
  constructor
  · have h3 : σLo i t / E i - (cHi i t - cLo i t) ≤ σ i t / E i := by linarith [(hc i).2]
    have h4 := mul_le_mul_of_nonneg_left h3 (hE i).le
    rwa [mul_sub, mul_div_cancel₀ _ hE', mul_div_cancel₀ _ hE'] at h4
  · have h3 : σ i t / E i ≤ σHi i t / E i + (cHi i t - cLo i t) := by linarith [(hc i).1]
    have h4 := mul_le_mul_of_nonneg_left h3 (hE i).le
    rwa [mul_add, mul_div_cancel₀ _ hE', mul_div_cancel₀ _ hE'] at h4

end

end Part7
