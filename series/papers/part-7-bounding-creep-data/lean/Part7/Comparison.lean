module

public import Mathlib

/-!
# Two runs that bound every material

A structure is reduced to finitely many points. Creep strain at one point changes the stress at
the others, linearly: the stress at point `i` is `a i t + ∑ j, G i j * c j t`, where `a` is the
stress the structure would have without creep and `G i j` is the *coupling*, the stress that a
unit of creep strain at `j` causes at `i`.

The material is not given by a law. All that is assumed is that the creep rate at each point
lies between two curves that do not decrease with stress. Inside that band the rate may depend on
anything: hardening, damage, the past, the batch of steel.

| Part | Content |
|---|---|
| A | if creep never unloads another point, a slow run and a fast run bound every material |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Part7

/-- **A finite family whose largest member cannot rise.** Let `h i` be finitely many functions,
continuous on `[a, b]` with right derivatives on `[a, b)`. If, at every instant, each member
that is the largest of the family and lies above `M` has a non-positive right derivative, and
every member starts at or below `M`, then every member stays at or below `M`. -/
theorem family_le_of_max_nonincreasing {ι : Type*} [Finite ι] {h h' : ι → ℝ → ℝ} {a b M : ℝ}
    (hc : ∀ i, ContinuousOn (h i) (Icc a b))
    (hd : ∀ i, ∀ t ∈ Ico a b, HasDerivWithinAt (h i) (h' i t) (Ici t) t)
    (h0 : ∀ i, h i a ≤ M)
    (hmax : ∀ t ∈ Ico a b, ∀ i, (∀ j, h j t ≤ h i t) → M < h i t → h' i t ≤ 0) :
    ∀ i, ∀ t ∈ Icc a b, h i t ≤ M := by
  -- For every δ > 0 the family stays below the rising fence `M + δ·(1 + (t - a))`.
  have key : ∀ δ > 0, ∀ t ∈ Icc a b, ∀ i, h i t ≤ M + δ * (1 + (t - a)) := by
    intro δ hδ
    set B : ℝ → ℝ := fun t => M + δ * (1 + (t - a)) with hB
    have hBc : Continuous B := by rw [hB]; fun_prop
    have hBd : ∀ t, HasDerivAt B δ t := by
      intro t
      rw [hB]
      simpa using (((hasDerivAt_id t).sub_const a).const_add 1 |>.const_mul δ).const_add M
    set s : Set ℝ := {t | ∀ i, h i t ≤ B t} with hs
    have hclosed : IsClosed (s ∩ Icc a b) := by
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
      · have : s = univ := by
          ext t
          simp [hs]
        rw [this, univ_inter]
        exact isClosed_Icc
      · have : s ∩ Icc a b = ⋂ i, {t | t ∈ Icc a b ∧ h i t ≤ B t} := by
          ext t
          simp only [hs, mem_inter_iff, mem_ofPred_eq, mem_iInter]
          exact ⟨fun ⟨h1, h2⟩ i => ⟨h2, h1 i⟩, fun h1 => ⟨fun j => (h1 j).2, (h1 i₀).1⟩⟩
        rw [this]
        exact isClosed_iInter fun i => isClosed_Icc.isClosed_le (hc i) hBc.continuousOn
    have hstart : a ∈ s := by
      intro i
      have : B a = M + δ := by simp [hB]
      linarith [h0 i]
    have hsub : Icc a b ⊆ s := by
      refine hclosed.Icc_subset_of_forall_exists_gt hstart ?_
      rintro x ⟨hxs, hx⟩ y hy
      -- every member is below the fence just after `x`
      have hev : ∀ i, ∀ᶠ z in 𝓝[>] x, h i z < B z := by
        intro i
        rcases (hxs i).lt_or_eq with hlt | heq
        · have hsubset : Ioc x b ⊆ Icc a b := fun z hz => ⟨hx.1.trans hz.1.le, hz.2⟩
          have hcont : ContinuousWithinAt (fun z => B z - h i z) (Ioc x b) x :=
            ((hBc.continuousOn.sub (hc i)) x ⟨hx.1, hx.2.le⟩).mono hsubset
          have hpos : 0 < B x - h i x := by linarith
          have h2 := hcont.eventually (Ioi_mem_nhds hpos)
          rw [nhdsWithin_Ioc_eq_nhdsGT hx.2] at h2
          exact h2.mono fun z hz => by
            have : 0 < B z - h i z := hz
            linarith
        · have hbig : ∀ j, h j x ≤ h i x := fun j => heq ▸ hxs j
          have hgt : M < h i x := by
            rw [heq]
            have : 0 < δ * (1 + (x - a)) := mul_pos hδ (by linarith [hx.1])
            simp only [hB]
            linarith
          have hle := hmax x hx i hbig hgt
          have hder : HasDerivWithinAt (fun z => B z - h i z) (δ - h' i x) (Ioi x) x :=
            ((hBd x).hasDerivWithinAt.sub (hd i x hx)).Ioi_of_Ici
          have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hder
          have hpos : 0 < δ - h' i x := by linarith
          have h1 := hslope.eventually (Ioi_mem_nhds hpos)
          filter_upwards [h1, self_mem_nhdsWithin] with z hz hzx
          rw [slope_def_field] at hz
          have hzx' : 0 < z - x := sub_pos.2 hzx
          have := (div_pos_iff_of_pos_right hzx').1 hz
          simp only [heq, sub_self, sub_zero] at this
          linarith
      have hall : ∀ᶠ z in 𝓝[>] x, ∀ i, h i z < B z := eventually_all.2 hev
      have hIoc : Ioc x y ∈ 𝓝[>] x := Ioc_mem_nhdsGT hy
      obtain ⟨z, hz, hzI⟩ := (hall.and hIoc).exists
      exact ⟨z, fun i => (hz i).le, hzI⟩
    intro t ht i
    exact hsub ht i
  intro i t ht
  have hc1 : 0 < 1 + (t - a) := by linarith [ht.1]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have := key (η / (1 + (t - a))) (div_pos hη hc1) t ht i
  rwa [div_mul_cancel₀ η hc1.ne'] at this

/-- The stress at point `i` when the creep strains are `c`: the stress `a i t` that the structure
would have without creep, plus what the creep strain at every point `j` adds through the
coupling `G i j`. -/
def stress {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (a c : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  a i t + ∑ j, G i j * c j t

/-- **A creep history** on `[0, T]`: continuous creep strains `c` with creep rates `r`. The rates
may jump, so the derivative is taken from the right. -/
structure IsHistory {ι : Type*} (T : ℝ) (c r : ι → ℝ → ℝ) : Prop where
  cont : ∀ i, ContinuousOn (c i) (Icc 0 T)
  rate : ∀ i, ∀ t ∈ Ico 0 T, HasDerivWithinAt (c i) (r i t) (Ici t) t

section
variable {ι : Type*} [Fintype ι] {G : ι → ι → ℝ} {v : ι → ℝ} {a c c' r r' : ι → ℝ → ℝ}
  {f lo hi : ι → ℝ → ℝ → ℝ} {T : ℝ}

/-- The comparison behind everything here, with a direction of its own at each point, the sign of
`v i`. Creep strain is measured as a multiple of the reference strain `v i`. -/
theorem ratio_le (hv : ∀ i, v i ≠ 0) (hG : ∀ i j, i ≠ j → 0 ≤ G i j * v j / v i)
    (hGv : ∀ i, (∑ j, G i j * v j) / v i ≤ 0) (hf : ∀ i, ∀ t ∈ Ico 0 T, Monotone (f i t))
    (h : IsHistory T c r) (h' : IsHistory T c' r')
    (hr : ∀ i, ∀ t ∈ Ico 0 T, r i t / v i ≤ f i t (stress G a c i t) / v i)
    (hr' : ∀ i, ∀ t ∈ Ico 0 T, f i t (stress G a c' i t) / v i ≤ r' i t / v i)
    (h0 : ∀ i, c i 0 / v i ≤ c' i 0 / v i) :
    ∀ i, ∀ t ∈ Icc 0 T, c i t / v i ≤ c' i t / v i := by
  have key := family_le_of_max_nonincreasing (a := 0) (b := T) (M := 0)
    (h := fun i t => (c i t - c' i t) / v i) (h' := fun i t => (r i t - r' i t) / v i)
    (fun i => ((h.cont i).sub (h'.cont i)).div_const _)
    (fun i t ht => ((h.rate i t ht).sub (h'.rate i t ht)).div_const _)
    (fun i => by have := h0 i; rw [sub_div]; linarith) ?_
  · intro i t ht
    have := key i t ht
    rw [sub_div] at this
    linarith
  intro t ht i hmax hpos
  -- the lead in stress at the point whose creep strain leads most is not positive
  have hstress : (stress G a c i t - stress G a c' i t) / v i ≤ 0 := by
    have e : (stress G a c i t - stress G a c' i t) / v i =
        ∑ j, G i j * v j / v i * ((c j t - c' j t) / v j) := by
      unfold stress
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hv j
      have := hv i
      field_simp
    rw [e]
    calc ∑ j, G i j * v j / v i * ((c j t - c' j t) / v j)
        ≤ ∑ j, G i j * v j / v i * ((c i t - c' i t) / v i) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rcases eq_or_ne i j with rfl | hij
          · exact le_rfl
          · exact mul_le_mul_of_nonneg_left (hmax j) (hG i j hij)
      _ = (∑ j, G i j * v j) / v i * ((c i t - c' i t) / v i) := by
          rw [← Finset.sum_mul, Finset.sum_div]
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hGv i) hpos.le
  have hlaw : f i t (stress G a c i t) / v i ≤ f i t (stress G a c' i t) / v i := by
    rcases lt_or_gt_of_ne (hv i) with hneg | hpos'
    · refine div_le_div_of_nonpos_of_le hneg.le (hf i t ht ?_)
      have := (div_nonpos_iff.1 hstress)
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    · refine div_le_div_of_nonneg_right (hf i t ht ?_) hpos'.le
      have := (div_le_iff₀ hpos').1 hstress
      linarith
  have h1 := hr i t ht
  have h2 := hr' i t ht
  change (r i t - r' i t) / v i ≤ 0
  rw [sub_div]
  linarith

/-- **A1 (more creep rate everywhere means more creep strain everywhere).** Suppose that creep at
one point never unloads another, `G i j ≥ 0` for `i ≠ j`, and that some strain field, positive at
every point, causes no tensile stress anywhere: a strain field that fits together causes none at
all. Let `f` be creep laws that do not decrease with stress. If one history creeps no faster than
`f` allows at its own stress, and another no slower, then the first never has more creep strain
than the second, at any point or instant. -/
theorem creepStrain_le (hv : ∀ i, 0 < v i) (hG : ∀ i j, i ≠ j → 0 ≤ G i j)
    (hGv : ∀ i, ∑ j, G i j * v j ≤ 0) (hf : ∀ i, ∀ t ∈ Ico 0 T, Monotone (f i t))
    (h : IsHistory T c r) (h' : IsHistory T c' r')
    (hr : ∀ i, ∀ t ∈ Ico 0 T, r i t ≤ f i t (stress G a c i t))
    (hr' : ∀ i, ∀ t ∈ Ico 0 T, f i t (stress G a c' i t) ≤ r' i t)
    (h0 : ∀ i, c i 0 ≤ c' i 0) :
    ∀ i, ∀ t ∈ Icc 0 T, c i t ≤ c' i t := by
  intro i t ht
  refine (div_le_div_iff_of_pos_right (hv i)).1 (ratio_le (G := G) (a := a) (f := f)
    (fun i => (hv i).ne') (fun i j hij => ?_) (fun i => ?_) hf h h' ?_ ?_ ?_ i t ht)
  · exact div_nonneg (mul_nonneg (hG i j hij) (hv j).le) (hv i).le
  · exact div_nonpos_of_nonpos_of_nonneg (hGv i) (hv i).le
  · exact fun i t ht => div_le_div_of_nonneg_right (hr i t ht) (hv i).le
  · exact fun i t ht => div_le_div_of_nonneg_right (hr' i t ht) (hv i).le
  · exact fun i => div_le_div_of_nonneg_right (h0 i) (hv i).le

/-- **A2 (two runs bound every material).** In a structure as in `A1`, let the creep rate at each
point lie between a slow curve `lo` and a fast curve `hi`, neither of which decreases with stress.
Nothing else is assumed of the material. Run the structure once with the slow curve everywhere and
once with the fast curve everywhere. At every point and instant the creep strain lies between
those of the two runs. -/
theorem creepStrain_mem_two_runs {cLo cHi rLo rHi : ι → ℝ → ℝ} (hv : ∀ i, 0 < v i)
    (hG : ∀ i j, i ≠ j → 0 ≤ G i j) (hGv : ∀ i, ∑ j, G i j * v j ≤ 0)
    (hlo : ∀ i, ∀ t ∈ Ico 0 T, Monotone (lo i t)) (hhi : ∀ i, ∀ t ∈ Ico 0 T, Monotone (hi i t))
    (h : IsHistory T c r) (hL : IsHistory T cLo rLo) (hH : IsHistory T cHi rHi)
    (hband : ∀ i, ∀ t ∈ Ico 0 T,
      r i t ∈ Icc (lo i t (stress G a c i t)) (hi i t (stress G a c i t)))
    (hrL : ∀ i, ∀ t ∈ Ico 0 T, rLo i t = lo i t (stress G a cLo i t))
    (hrH : ∀ i, ∀ t ∈ Ico 0 T, rHi i t = hi i t (stress G a cHi i t))
    (h0L : ∀ i, cLo i 0 = c i 0) (h0H : ∀ i, cHi i 0 = c i 0) :
    ∀ i, ∀ t ∈ Icc 0 T, c i t ∈ Icc (cLo i t) (cHi i t) := fun i t ht =>
  ⟨creepStrain_le (f := lo) (a := a) hv hG hGv hlo hL h (fun i t ht => (hrL i t ht).le)
      (fun i t ht => (hband i t ht).1) (fun i => (h0L i).le) i t ht,
    creepStrain_le (f := hi) (a := a) hv hG hGv hhi h hH (fun i t ht => (hband i t ht).2)
      (fun i t ht => (hrH i t ht).ge) (fun i => (h0H i).ge) i t ht⟩

end

end Part7
