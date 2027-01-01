module

public import Part7.Comparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Structures with one way to move

The strain at every point is a fixed multiple `b i` of one displacement `w`: bars in parallel
(`b i = 1`), a circular shaft in torsion (`b i` is the radius), a beam whose neutral axis cannot
move (`b i` is the distance from it). In these structures creep at one point always adds load to
the others, so two runs bound every material.

| Part | Content |
|---|---|
| B | creep strain, displacement and damage lie between the slow and the fast run |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part7

/-- The part of a function above zero has a derivative from the right wherever the function has
one. It counts where the function is positive, or is zero and about to rise. -/
theorem hasDerivWithinAt_posPart {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivWithinAt f f' (Ici t) t) :
    HasDerivWithinAt (fun z => max (f z) 0) (if 0 < f t ∨ f t = 0 ∧ 0 < f' then f' else 0)
      (Ici t) t := by
  rcases lt_trichotomy (f t) 0 with h0 | h0 | h0
  · rw [ite_eq_right (by rintro (h1 | h1) <;> linarith [h1])]
    refine (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq ?_
      (max_eq_right h0.le)
    filter_upwards [h.continuousWithinAt.eventually_lt_const h0] with z hz using max_eq_right hz.le
  · have h1 : (if 0 < f t ∨ f t = 0 ∧ 0 < f' then f' else 0) = max f' 0 := by
      rcases le_or_gt f' 0 with h2 | h2
      · rw [ite_eq_right (by rintro (h3 | h3) <;> linarith [h3]), max_eq_right h2]
      · rw [ite_eq_left (Or.inr ⟨h0, h2⟩), max_eq_left h2.le]
    rw [h1, ← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have h2 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h.Ioi_of_Ici
    refine (h2.max tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h3 : 0 < z - t := sub_pos.2 hz
    rw [slope_def_field, slope_def_field, h0, max_self, sub_zero, sub_zero,
      ← max_div_div_right h3.le, zero_div]
  · rw [ite_eq_left (Or.inl h0)]
    refine h.congr_of_eventuallyEq ?_ (max_eq_left h0.le)
    filter_upwards [h.continuousWithinAt.eventually_const_lt h0] with z hz using max_eq_left hz.le

/-- **B4 (two runs bound the damage where no stress changes its sign).** At a point let the creep
strain `x` lie at the time `T` between those of two runs, as `B1` and `G2` give, and let all three
start alike. The damage grows at the rate `|q| / δ`, with a ductility `δ` that is nowhere below
`δmin`. If the creep rate `q` is never negative, because the stress never changes its sign, the
damage is at most the creep strain of the fast run over the least ductility. With a constant
ductility the damage is no less than the creep strain of the slow run over it. If the rate `qHi` of
the fast run is never negative either, the upper limit is the damage of the fast run with the least
ductility. -/
theorem damage_mem_two_runs {T : ℝ} {x q δ xLo xHi qHi : ℝ → ℝ} {δmin : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn x (Icc 0 T)) (hq : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (q t) (Ici t) t)
    (hpos : ∀ t ∈ Ico 0 T, 0 ≤ q t) (hδ : 0 < δmin) (hmin : ∀ t ∈ Ico 0 T, δmin ≤ δ t)
    (hx : x T ∈ Icc (xLo T) (xHi T)) (hL : xLo 0 = x 0) (hH : xHi 0 = x 0)
    (hcH : ContinuousOn xHi (Icc 0 T))
    (hqH : ∀ t ∈ Ico 0 T, HasDerivWithinAt xHi (qHi t) (Ici t) t)
    (hint : IntervalIntegrable (fun t => |q t| / δ t) volume 0 T) :
    ∫ t in 0..T, |q t| / δ t ≤ (xHi T - xHi 0) / δmin ∧
      (xLo T - xLo 0) / δmin ≤ ∫ t in 0..T, |q t| / δmin ∧
      ((∀ t ∈ Ico 0 T, 0 ≤ qHi t) →
        (xHi T - xHi 0) / δmin = ∫ t in 0..T, |qHi t| / δmin) := by
  have key : ∀ {y p : ℝ → ℝ}, ContinuousOn y (Icc 0 T) →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt y (p t) (Ici t) t) → (∀ t ∈ Ico 0 T, 0 ≤ p t) →
      IntervalIntegrable (fun t => |p t| / δmin) volume 0 T ∧
        ∫ t in 0..T, |p t| / δmin = (y T - y 0) / δmin := fun {y p} hy hp hp0 => by
    have h1 : ∀ t ∈ Ioo 0 T, HasDerivWithinAt y (p t) (Ioi t) t := fun t ht =>
      (hp t (Ioo_subset_Ico_self ht)).Ioi_of_Ici
    have h2 : IntervalIntegrable p volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        (intervalIntegral.integrableOn_deriv_right_of_nonneg hy h1
          fun t ht => hp0 t (Ioo_subset_Ico_self ht))
    refine ⟨h2.abs.div_const _, ?_⟩
    rw [intervalIntegral.integral_div,
      ← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hy h1 h2,
      intervalIntegral.integral_congr_Ioo_of_le hT fun t ht =>
        abs_of_nonneg (hp0 t (Ioo_subset_Ico_self ht))]
  obtain ⟨h1, h2⟩ := key hc hq hpos
  refine ⟨?_, ?_, fun hposH => (key hcH hqH hposH).2.symm⟩
  · refine (intervalIntegral.integral_mono_on_of_le_Ioo hT hint h1 fun t ht => ?_).trans ?_
    · exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hmin t (Ioo_subset_Ico_self ht))
    · rw [h2, hH]
      exact div_le_div_of_nonneg_right (by linarith [hx.2]) hδ.le
  · rw [h2, hL]
    exact div_le_div_of_nonneg_right (by linarith [hx.1]) hδ.le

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
of those two, widened by the elastic stress of the difference between their creep strains. That
difference can be large, and then this limit is wide. -/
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

/-- **B5 (under a steady load no tension turns into compression).** In a structure with one
displacement let the load `P` and the mismatch strains `e` be steady, and let every point creep in
the direction of its stress, at any rate. If no stress is negative at the start, none ever is. -/
theorem oneParameter_tension {P : ℝ} {e : ι → ℝ} (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hb : ∀ i, 0 ≤ b i) (hb' : ∃ i, b i ≠ 0)
    (s : IsOneParameter E φ b (fun _ => P) (fun i _ => e i) T w σ c) (h : IsHistory T c r)
    (hsign : ∀ i, ∀ t ∈ Ico 0 T, (0 ≤ σ i t → 0 ≤ r i t) ∧ (σ i t ≤ 0 → r i t ≤ 0))
    (h0 : ∀ i, 0 ≤ σ i 0) : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ σ i t := by
  classical
  have hK := stiffness_pos hE hφ hb'
  set K := stiffness E φ b with hKdef
  -- the stress as a function of the creep strains, for all time
  let S : ι → ℝ → ℝ := stress (coupling E φ b) (elasticStress E φ b (fun _ => P) fun i _ => e i) c
  have hS : ∀ i, ∀ t ∈ Icc 0 T, σ i t = S i t := fun i t ht => s.stress_eq hE hK i ht
  let W : ℝ → ℝ := fun t => (∑ j, φ j * b j * E j * r j t) / K
  have hSd : ∀ i, ∀ t ∈ Ico 0 T, HasDerivWithinAt (S i) (E i * (b i * W t - r i t)) (Ici t) t := by
    intro i t ht
    have h1 : HasDerivWithinAt (S i) (∑ j, coupling E φ b i j * r j t) (Ici t) t := by
      exact (HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (h.rate j t ht).const_mul (coupling E φ b i j)).const_add _
    convert h1 using 1
    simp only [coupling, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, W, mul_sub, Finset.sum_div, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hSc : ∀ i, ContinuousOn (S i) (Icc 0 T) := fun i =>
    continuousOn_const.add (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (h.cont j))
  -- the weight of a point, or any weight where the displacement does not strain it
  let v : ι → ℝ := fun i => if b i = 0 then 1 else b i
  have hv : ∀ i, 0 < v i ∧ b i ≤ v i ∧ v i * b i = b i ^ 2 := by
    intro i
    by_cases h1 : b i = 0
    · simp [v, h1]
    · have := lt_of_le_of_ne (hb i) (Ne.symm h1)
      simp only [v, h1, ite_false]
      exact ⟨this, le_rfl, by ring⟩
  -- the total compression never grows
  let N : ℝ → ℝ := fun t => ∑ i, φ i * v i * max (-S i t) 0
  let I : ℝ → ι → Prop := fun t i => 0 < -S i t ∨ -S i t = 0 ∧ 0 < -(E i * (b i * W t - r i t))
  have hNd : ∀ t ∈ Ico 0 T, HasDerivWithinAt N
      (∑ i, φ i * v i * if I t i then -(E i * (b i * W t - r i t)) else 0) (Ici t) t := fun t ht =>
    HasDerivWithinAt.fun_sum fun i _ =>
      (hasDerivWithinAt_posPart (hSd i t ht).fun_neg).const_mul _
  have hNc : ContinuousOn N (Icc 0 T) := continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul ((hSc i).neg.sup continuousOn_const)
  have hle : ∀ t ∈ Ico 0 T,
      (∑ i, φ i * v i * if I t i then -(E i * (b i * W t - r i t)) else 0) ≤ 0 := by
    intro t ht
    have hr : ∀ i, (I t i → r i t ≤ 0) ∧ (¬ I t i → 0 ≤ r i t) := fun i => by
      have h1 := hsign i t ht
      rw [hS i t (Ico_subset_Icc_self ht)] at h1
      refine ⟨fun h2 => h1.2 ?_, fun h2 => h1.1 ?_⟩
      · rcases h2 with h2 | h2 <;> linarith [h2]
      · by_contra h3
        exact h2 (Or.inl (by linarith))
    let A : ℝ := ∑ i, if I t i then φ i * v i * E i * r i t else 0
    let L : ℝ := ∑ i, if I t i then φ i * b i ^ 2 * E i else 0
    have hsum : (∑ i, φ i * v i * if I t i then -(E i * (b i * W t - r i t)) else 0) =
        A - L * W t := by
      simp only [A, L, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · linear_combination (-(φ i * E i * W t)) * (hv i).2.2
      · ring
    have hA : A ≤ 0 := Finset.sum_nonpos fun i _ => by
      split_ifs with h1
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_pos (mul_pos (hφ i) (hv i).1) (hE i)).le ((hr i).1 h1)
      · exact le_rfl
    have hL : 0 ≤ L ∧ L ≤ K := by
      have h1 : ∀ i, 0 ≤ φ i * b i ^ 2 * E i := fun i =>
        mul_nonneg (mul_nonneg (hφ i).le (sq_nonneg _)) (hE i).le
      refine ⟨Finset.sum_nonneg fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩ <;> split_ifs
      · exact h1 i
      · exact le_rfl
      · exact le_rfl
      · exact h1 i
    have hW : A ≤ K * W t := by
      simp only [W]
      rw [mul_div_cancel₀ _ hK.ne']
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := mul_pos (hφ i) (hE i)
      split_ifs with h2
      · have h3 := mul_le_mul_of_nonneg_left (hv i).2.1 h1.le
        have h4 := mul_le_mul_of_nonpos_right h3 ((hr i).1 h2)
        linarith
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hφ i).le (hb i)) (hE i).le) ((hr i).2 h2)
    rw [hsum]
    refine nonpos_of_mul_nonpos_left (b := K) ?_ hK
    have h1 := mul_le_mul_of_nonneg_left hW hL.1
    have h2 := mul_nonpos_of_nonpos_of_nonneg hA (sub_nonneg.2 hL.2)
    linarith
  intro i t ht
  have hN := family_le_of_max_nonincreasing (ι := Unit) (h := fun _ => N) (M := 0) (fun _ => hNc)
    (fun _ => hNd) (fun _ => ?_) (fun t ht _ _ _ => hle t ht) () t ht
  · have h1 : ∀ i ∈ Finset.univ, 0 ≤ φ i * v i * max (-S i t) 0 := fun i _ =>
      mul_nonneg (mul_pos (hφ i) (hv i).1).le (le_max_right _ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (le_antisymm hN (Finset.sum_nonneg h1)) i
      (Finset.mem_univ i)
    have h3 := (mul_eq_zero.1 h2).resolve_left (mul_pos (hφ i) (hv i).1).ne'
    rw [hS i t ht]
    linarith [le_max_left (-S i t) 0]
  · refine (Finset.sum_eq_zero fun i _ => ?_).le
    have h1 := h0 i
    rw [hS i 0 ⟨le_rfl, ht.1.trans ht.2⟩] at h1
    rw [max_eq_right (by linarith), mul_zero]

/-- **B6 (under a steady load in tension everything fast is the worst case for the damage).** Take
the structure of `B1` under a steady load and steady mismatch strains, with no compression at the
start. The two curves of the band are zero at zero stress. Then at every point the damage of every
material in the band, whose ductility is nowhere below `δmin`, is at most that of the fast run with
that ductility. -/
theorem oneParameter_damage {P : ℝ} {e : ι → ℝ} {lo hi : ι → ℝ → ℝ → ℝ} {wHi : ℝ → ℝ}
    {σHi cHi rHi : ι → ℝ → ℝ} {δ : ι → ℝ → ℝ} {δmin : ι → ℝ} (hT : 0 ≤ T)
    (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i) (hb : ∀ i, 0 ≤ b i) (hb' : ∃ i, b i ≠ 0)
    (hlo : ∀ i, ∀ t ∈ Ico 0 T, Monotone (lo i t)) (hhi : ∀ i, ∀ t ∈ Ico 0 T, Monotone (hi i t))
    (hlo0 : ∀ i, ∀ t ∈ Ico 0 T, lo i t 0 = 0) (hhi0 : ∀ i, ∀ t ∈ Ico 0 T, hi i t 0 = 0)
    (s : IsOneParameter E φ b (fun _ => P) (fun i _ => e i) T w σ c)
    (sH : IsOneParameter E φ b (fun _ => P) (fun i _ => e i) T wHi σHi cHi)
    (h : IsHistory T c r) (hH : IsHistory T cHi rHi)
    (hband : ∀ i, ∀ t ∈ Ico 0 T, r i t ∈ Icc (lo i t (σ i t)) (hi i t (σ i t)))
    (hrH : ∀ i, ∀ t ∈ Ico 0 T, rHi i t = hi i t (σHi i t)) (h0H : ∀ i, cHi i 0 = c i 0)
    (hstart : ∀ i, 0 ≤ σ i 0) (hδ : ∀ i, 0 < δmin i) (hmin : ∀ i, ∀ t ∈ Ico 0 T, δmin i ≤ δ i t)
    (hint : ∀ i, IntervalIntegrable (fun t => |r i t| / δ i t) volume 0 T) (i : ι) :
    ∫ t in 0..T, |r i t| / δ i t ≤ ∫ t in 0..T, |rHi i t| / δmin i := by
  classical
  have hK := stiffness_pos hE hφ hb'
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hsign : ∀ {f : ℝ → ℝ}, Monotone f → f 0 = 0 → ∀ x, (0 ≤ x → 0 ≤ f x) ∧ (x ≤ 0 → f x ≤ 0) :=
    fun hf hf0 x => ⟨fun hx => hf0 ▸ hf hx, fun hx => hf0 ▸ hf hx⟩
  have hpos := oneParameter_tension hE hφ hb hb' s h (fun i t ht =>
    ⟨fun h1 => ((hsign (hlo i t ht) (hlo0 i t ht) _).1 h1).trans (hband i t ht).1,
      fun h1 => (hband i t ht).2.trans ((hsign (hhi i t ht) (hhi0 i t ht) _).2 h1)⟩) hstart
  have hposH := oneParameter_tension hE hφ hb hb' sH hH (fun i t ht => by
    rw [hrH i t ht]
    exact hsign (hhi i t ht) (hhi0 i t ht) _) fun i => by
      have h1 := hstart i
      rw [s.stress_eq hE hK i h0] at h1
      rw [sH.stress_eq hE hK i h0]
      simpa only [stress, h0H] using h1
  -- the material is its own slow run
  have hle := oneParameter_creepStrain (lo := fun i t _ => r i t) hE hφ hb hb'
    (fun _ _ _ => monotone_const) hhi s s sH h h hH (fun i t ht => ⟨le_rfl, (hband i t ht).2⟩)
    (fun _ _ _ => rfl) hrH (fun _ => rfl) h0H i T ⟨hT, le_rfl⟩
  have h1 := damage_mem_two_runs (xLo := c i) hT (h.cont i) (h.rate i)
    (fun t ht => ((hsign (hlo i t ht) (hlo0 i t ht) _).1
      (hpos i t (Ico_subset_Icc_self ht))).trans (hband i t ht).1) (hδ i) (hmin i) hle rfl
    (h0H i) (hH.cont i) (hH.rate i) (hint i)
  refine h1.1.trans (h1.2.2 fun t ht => ?_).le
  rw [hrH i t ht]
  exact (hsign (hhi i t ht) (hhi0 i t ht) _).1 (hposH i t (Ico_subset_Icc_self ht))
end

end Part7
