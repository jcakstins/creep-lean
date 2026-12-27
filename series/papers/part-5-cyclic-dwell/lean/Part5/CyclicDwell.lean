module

public import Part2

/-!
# A dwell of a layered section with structural follow-up, and the cycle that repeats it

Part V of the series. A section is made of slices in parallel that share one total strain.
Each slice has its own modulus, creep law and yield stress. The section sits in a structure
that gives it an elastic follow-up factor `Zs`, and it is cycled with a tensile dwell.

* Part `F` is one dwell. The creep strain of a slice is the follow-up strain of the *section*
  plus the slice's own elastic stress drop (`F1`). The follow-up strain is therefore the same for
  every slice and is set by the drop of the mean stress, not by the stress of the layer. The creep
  strain of a slice exceeds the mean creep strain of the section by the difference of two elastic
  stress drops (`F3`), so by at most its own start-of-dwell elastic strain (`F5`), for any
  follow-up factor and any creep laws that do not creep backwards in tension. Each slice relaxes
  with a follow-up factor of its own, which is below `Zs` when the slice creeps faster than the
  section and above it when it creeps more slowly (`F6` to `F8`). A slice that also yields in the
  dwell obeys the same relations with its plastic strain added to its creep strain (`F1a`).
* Part `H` compares a hard slice with the bulk in a strain-controlled dwell (`Z = 1`). If the
  hard slice starts high enough and is not too stiff, it has at least the creep strain of the
  bulk for every dwell length (`H1`); if it starts no higher than the bulk and creeps no faster,
  it has at most that of the bulk (`H2`). A
  slice whose yield stress and creep strength are both `h` times those of the bulk follows the
  bulk's relaxation curve with stress and time both scaled by `h` (`H3`). For Norton's law, a
  slice that starts between the two cases and is stiffer than the bulk by less than its creep
  strength creeps more slowly than the bulk at first, and its creep rate overtakes the bulk's at a
  time given in closed form (`H4`).
* Part `K` is the cycle, for a slice that is elastic and perfectly plastic. A slice whose yield
  stress is at most half the elastic stress range starts every dwell at its yield stress
  (`K1`). A harder slice does not: creep in the dwell moves its cycle down, and its
  start-of-dwell stress falls from cycle to cycle towards the elastic stress range less the
  yield stress, or zero (`K2`, `K3`). A slice hard enough never to yield in compression has a
  total stress drop, over any number of dwells, of at most its first start-of-dwell stress
  (`K4`). A start-of-dwell stress that repeats is the same with follow-up as without (`K3e`).

| Part | Content |
|---|---|
| F | one dwell of slices in parallel with structural follow-up |
| H | a hard slice against the bulk in a strain-controlled dwell |
| K | the cycle: start-of-dwell stress of an elastic, perfectly plastic slice |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

open Part1 Part2

namespace Part5

/-! ## Part F: one dwell with structural follow-up -/

/-- **Slices in parallel in a dwell with structural follow-up.** As `IsBars`, but the load is
not fixed. The section is in series with an elastic structure, so that its total strain
grows as its mean stress falls:

    ε(t) − ε(0) = (Zs − 1)·(S(0) − S(t)) / Ē,   S = ∑ φᵢσᵢ,   Ē = ∑ φᵢEᵢ.

`Zs = 1` is a strain-controlled dwell. A large `Zs` approaches a fixed load.

* `followUp` : the relation above.
* `compat`   : every slice has the total strain `ε`; `m i` is the strain the slice carries
  besides elastic and creep strain (plastic strain from the cycle, for example).
* `creep`    : each slice creeps at the rate its own law gives at its own stress. -/
structure IsFollowUpBars {ι : Type*} [Fintype ι] (E φ : ι → ℝ) (f : ι → ℝ → ℝ) (Zs : ℝ)
    (m : ι → ℝ) (T : ℝ) (ε : ℝ → ℝ) (σ c : ι → ℝ → ℝ) : Prop where
  followUp : ∀ t ∈ Icc 0 T,
    ε t - ε 0 = (Zs - 1) * (∑ i, φ i * σ i 0 - ∑ i, φ i * σ i t) / ∑ i, φ i * E i
  compat : ∀ i, ∀ t ∈ Icc 0 T, σ i t / E i + c i t + m i = ε t
  init : ∀ i, c i 0 = 0
  cont : ∀ i, ContinuousOn (c i) (Icc 0 T)
  creep : ∀ i, ∀ t ∈ Ico 0 T, HasDerivWithinAt (c i) (f i (σ i t)) (Ici t) t

section
variable {ι : Type*} [Fintype ι] {E φ m : ι → ℝ} {f : ι → ℝ → ℝ} {Zs T : ℝ}
  {ε : ℝ → ℝ} {σ c : ι → ℝ → ℝ}

/-- **F1 (the creep strain of a slice in a dwell).** The creep strain of slice `i` is the
follow-up strain of the section plus the slice's own elastic stress drop:

    cᵢ(t) = (Zs − 1)·(S(0) − S(t))/Ē + (σᵢ(0) − σᵢ(t))/Eᵢ.

Exact, for any creep laws. The first term is the same for every slice. -/
theorem followUpBars_creepStrain_eq (h : IsFollowUpBars E φ f Zs m T ε σ c) (i : ι) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    c i t = (Zs - 1) * (∑ j, φ j * σ j 0 - ∑ j, φ j * σ j t) / ∑ j, φ j * E j
      + (σ i 0 - σ i t) / E i := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have e1 := h.compat i t ht
  have e0 := h.compat i 0 h0
  rw [h.init i] at e0
  have e2 := h.followUp t ht
  rw [sub_div]
  linarith

/-- **F2 (the mean creep strain is the follow-up strain of the mean stress).** Weighted by
area and modulus, the creep strains of the slices add up to `Zs` times the drop of the mean
stress: the section as a whole obeys the single-point relation `c̄ = Zs·ΔS/Ē`. -/
theorem followUpBars_mean_creepStrain [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (h : IsFollowUpBars E φ f Zs m T ε σ c) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ i, φ i * E i * c i t = Zs * (∑ j, φ j * σ j 0 - ∑ j, φ j * σ j t) := by
  have hĒ : 0 < ∑ j, φ j * E j :=
    Finset.sum_pos (fun j _ => mul_pos (hφ j) (hE j)) Finset.univ_nonempty
  have hterm : ∀ i, φ i * E i * c i t
      = (Zs - 1) * (∑ j, φ j * σ j 0 - ∑ j, φ j * σ j t) / (∑ j, φ j * E j) * (φ i * E i)
        + (φ i * σ i 0 - φ i * σ i t) := by
    intro i
    rw [followUpBars_creepStrain_eq h i ht]
    have := (hE i).ne'
    field_simp
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    div_mul_cancel₀ _ hĒ.ne']
  ring

/-- **F3 (a slice against the section).** The creep strain of slice `i` exceeds the mean creep
strain of the section by the slice's elastic stress drop less that of the mean stress:

    cᵢ − c̄ = (σᵢ(0) − σᵢ(t))/Eᵢ − (S(0) − S(t))/Ē.

The follow-up factor does not appear. -/
theorem followUpBars_excess [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (h : IsFollowUpBars E φ f Zs m T ε σ c) (i : ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    c i t - (∑ j, φ j * E j * c j t) / (∑ j, φ j * E j)
      = (σ i 0 - σ i t) / E i
        - (∑ j, φ j * σ j 0 - ∑ j, φ j * σ j t) / ∑ j, φ j * E j := by
  have hĒ : 0 < ∑ j, φ j * E j :=
    Finset.sum_pos (fun j _ => mul_pos (hφ j) (hE j)) Finset.univ_nonempty
  rw [followUpBars_mean_creepStrain hE hφ h ht, followUpBars_creepStrain_eq h i ht]
  field_simp
  ring

/-- **F1a (a dwell in which slices also yield).** Let slice `i` go from the stress `σ₀ᵢ` to `σᵢ` in
a dwell and take the inelastic strain `dᵢ`, which is its creep strain and, if it yields, its
plastic strain. All slices share the strain step `Δε`, the follow-up of the mean stress. Then `dᵢ`
is what `F1` gives, its mean is what `F2` gives, and if no `dᵢ` is negative and every slice ends in
tension, `dᵢ` exceeds the mean by at most `σ₀ᵢ/Eᵢ`, as in `F5`. -/
theorem inelasticStrain_of_dwell [Nonempty ι] {σ₀ σ₁ d : ι → ℝ} {Δε : ℝ} (hE : ∀ i, 0 < E i)
    (hφ : ∀ i, 0 < φ i) (hZ : 0 < Zs) (hcompat : ∀ i, σ₁ i / E i + d i = σ₀ i / E i + Δε)
    (hfollow : Δε = (Zs - 1) * (∑ j, φ j * σ₀ j - ∑ j, φ j * σ₁ j) / ∑ j, φ j * E j) (i : ι) :
    d i = (Zs - 1) * (∑ j, φ j * σ₀ j - ∑ j, φ j * σ₁ j) / (∑ j, φ j * E j)
        + (σ₀ i - σ₁ i) / E i ∧
      ∑ j, φ j * E j * d j = Zs * (∑ j, φ j * σ₀ j - ∑ j, φ j * σ₁ j) ∧
      ((∀ j, 0 ≤ d j) → 0 ≤ σ₁ i →
        d i - (∑ j, φ j * E j * d j) / (∑ j, φ j * E j) ≤ σ₀ i / E i) := by
  have hĒ : 0 < ∑ j, φ j * E j :=
    Finset.sum_pos (fun j _ => mul_pos (hφ j) (hE j)) Finset.univ_nonempty
  have hd : ∀ j, d j = Δε + (σ₀ j - σ₁ j) / E j := fun j => by
    rw [sub_div]
    linarith [hcompat j]
  have hmean : ∑ j, φ j * E j * d j = Zs * (∑ j, φ j * σ₀ j - ∑ j, φ j * σ₁ j) := by
    have hterm : ∀ j, φ j * E j * d j = Δε * (φ j * E j) + (φ j * σ₀ j - φ j * σ₁ j) := fun j => by
      rw [hd j]
      have := (hE j).ne'
      field_simp
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hfollow,
      div_mul_cancel₀ _ hĒ.ne']
    ring
  refine ⟨by rw [hd i, hfollow], hmean, fun hnn hσ => ?_⟩
  have hdrop : 0 ≤ ∑ j, φ j * σ₀ j - ∑ j, φ j * σ₁ j := by
    have h0 : 0 ≤ ∑ j, φ j * E j * d j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_pos (hφ j) (hE j)).le (hnn j)
    rw [hmean] at h0
    exact nonneg_of_mul_nonneg_right h0 hZ
  have h1 : (σ₀ i - σ₁ i) / E i ≤ σ₀ i / E i :=
    div_le_div_of_nonneg_right (by linarith) (hE i).le
  have h2 : d i - (∑ j, φ j * E j * d j) / (∑ j, φ j * E j) = (σ₀ i - σ₁ i) / E i
      - (∑ j, φ j * σ₀ j - ∑ j, φ j * σ₁ j) / ∑ j, φ j * E j := by
    rw [hmean, hd i, hfollow]
    field_simp
    ring
  rw [h2]
  linarith [div_nonneg hdrop hĒ.le]

/-- The creep strain of a slice does not fall while its stress is tensile. -/
theorem followUpBars_creepStrain_nonneg (hf : ∀ i s, 0 ≤ s → 0 ≤ f i s)
    (hσ : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ σ i t) (h : IsFollowUpBars E φ f Zs m T ε σ c) (i : ι) :
    ∀ t ∈ Icc 0 T, 0 ≤ c i t := by
  refine comparison (u := fun _ => (0 : ℝ)) (u' := fun _ => 0) continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) (h.cont i) (h.creep i) (by simp [h.init i]) ?_
  intro t ht _
  exact hf i _ (hσ i t (Ico_subset_Icc_self ht))

/-- The mean stress does not rise in a dwell in which every slice stays in tension. -/
theorem followUpBars_meanStress_le [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hZ : 0 < Zs) (hf : ∀ i s, 0 ≤ s → 0 ≤ f i s) (hσ : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ σ i t)
    (h : IsFollowUpBars E φ f Zs m T ε σ c) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ j, φ j * σ j t ≤ ∑ j, φ j * σ j 0 := by
  have hsum : 0 ≤ ∑ i, φ i * E i * c i t :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_pos (hφ i) (hE i)).le (followUpBars_creepStrain_nonneg hf hσ h i t ht)
  rw [followUpBars_mean_creepStrain hE hφ h ht] at hsum
  nlinarith [hsum, hZ]

/-- **F4 (a bound on the creep strain of a slice that needs no creep law).** With `Zs ≥ 1` and
every slice in tension through the dwell, the creep strain of slice `i` is at most the
follow-up strain of the start-of-dwell mean stress plus the slice's own start-of-dwell
elastic strain:

    cᵢ(t) ≤ (Zs − 1)·S(0)/Ē + σᵢ(0)/Eᵢ.

The follow-up factor enters only through the term with the mean stress, which a thin layer hardly
changes, and not through the higher stress of a hard layer. -/
theorem followUpBars_creepStrain_le [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hZ : 1 ≤ Zs) (hσ : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ σ i t)
    (h : IsFollowUpBars E φ f Zs m T ε σ c) (i : ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    c i t ≤ (Zs - 1) * (∑ j, φ j * σ j 0) / (∑ j, φ j * E j) + σ i 0 / E i := by
  have hĒ : 0 < ∑ j, φ j * E j :=
    Finset.sum_pos (fun j _ => mul_pos (hφ j) (hE j)) Finset.univ_nonempty
  have hS : 0 ≤ ∑ j, φ j * σ j t :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hφ j).le (hσ j t ht)
  rw [followUpBars_creepStrain_eq h i ht]
  have h1 : (Zs - 1) * (∑ j, φ j * σ j 0 - ∑ j, φ j * σ j t) / (∑ j, φ j * E j)
      ≤ (Zs - 1) * (∑ j, φ j * σ j 0) / (∑ j, φ j * E j) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hĒ.le
  have h2 : (σ i 0 - σ i t) / E i ≤ σ i 0 / E i :=
    div_le_div_of_nonneg_right (by linarith [hσ i t ht]) (hE i).le
  linarith

/-- **F5 (how far a slice can run ahead of the section).** With every slice in tension through
the dwell, and creep laws that do not creep backwards in tension, the creep strain of slice `i`
exceeds the mean creep strain of the section, weighted by area and modulus, by at most its
start-of-dwell elastic strain, whatever the follow-up factor:

    cᵢ(t) − c̄(t) ≤ σᵢ(0)/Eᵢ. -/
theorem followUpBars_excess_le [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hZ : 0 < Zs) (hf : ∀ i s, 0 ≤ s → 0 ≤ f i s) (hσ : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ σ i t)
    (h : IsFollowUpBars E φ f Zs m T ε σ c) (i : ι) {t : ℝ} (ht : t ∈ Icc 0 T) :
    c i t - (∑ j, φ j * E j * c j t) / (∑ j, φ j * E j) ≤ σ i 0 / E i := by
  have hĒ : 0 < ∑ j, φ j * E j :=
    Finset.sum_pos (fun j _ => mul_pos (hφ j) (hE j)) Finset.univ_nonempty
  rw [followUpBars_excess hE hφ h i ht]
  have hS := followUpBars_meanStress_le hE hφ hZ hf hσ h ht
  have h1 : 0 ≤ (∑ j, φ j * σ j 0 - ∑ j, φ j * σ j t) / ∑ j, φ j * E j :=
    div_nonneg (by linarith) hĒ.le
  have h2 : (σ i 0 - σ i t) / E i ≤ σ i 0 / E i :=
    div_le_div_of_nonneg_right (by linarith [hσ i t ht]) (hE i).le
  linarith

/-- **F5a (the same bound as a share of the mean creep strain).** Under the conditions of `F5`, as
soon as the mean stress has dropped, the creep strain of slice `i` over the mean creep strain `c̄`
of the section obeys

    cᵢ(t)/c̄(t) − 1 ≤ (σᵢ(0)/Eᵢ) / (Zs·(S(0) − S(t))/Ē).

For a given drop of the mean stress the right side is in proportion to `1/Zs`. -/
theorem followUpBars_excess_share_le [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hZ : 0 < Zs) (hf : ∀ i s, 0 ≤ s → 0 ≤ f i s) (hσ : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ σ i t)
    (h : IsFollowUpBars E φ f Zs m T ε σ c) (i : ι) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hdrop : ∑ j, φ j * σ j t < ∑ j, φ j * σ j 0) :
    c i t / ((∑ j, φ j * E j * c j t) / ∑ j, φ j * E j) - 1 ≤
      σ i 0 / E i / (Zs * (∑ j, φ j * σ j 0 - ∑ j, φ j * σ j t) / ∑ j, φ j * E j) := by
  have hĒ : 0 < ∑ j, φ j * E j :=
    Finset.sum_pos (fun j _ => mul_pos (hφ j) (hE j)) Finset.univ_nonempty
  have h1 := followUpBars_excess_le hE hφ hZ hf hσ h i ht
  rw [followUpBars_mean_creepStrain hE hφ h ht] at h1 ⊢
  have hpos : 0 < Zs * (∑ j, φ j * σ j 0 - ∑ j, φ j * σ j t) / ∑ j, φ j * E j :=
    div_pos (mul_pos hZ (sub_pos.2 hdrop)) hĒ
  rw [div_sub_one hpos.ne']
  exact div_le_div_of_nonneg_right h1 hpos.le

/-- The mean creep rate of the section, weighted by area and modulus. -/
noncomputable def meanRate {ι : Type*} [Fintype ι] (E φ : ι → ℝ) (f : ι → ℝ → ℝ)
    (σ : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ j, φ j * E j * f j (σ j t)) / ∑ j, φ j * E j

/-- The stress of a slice in terms of the creep strains. -/
theorem followUpBars_stress_eq [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hZ : 0 < Zs) (h : IsFollowUpBars E φ f Zs m T ε σ c) (i : ι) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    σ i t = σ i 0
      - E i * (c i t - (1 - 1 / Zs) * ((∑ j, φ j * E j * c j t) / ∑ j, φ j * E j)) := by
  have hĒ : 0 < ∑ j, φ j * E j :=
    Finset.sum_pos (fun j _ => mul_pos (hφ j) (hE j)) Finset.univ_nonempty
  have h1 := followUpBars_creepStrain_eq h i ht
  have h2 := followUpBars_mean_creepStrain hE hφ h ht
  have h3 : (∑ j, φ j * σ j 0 - ∑ j, φ j * σ j t) = (∑ j, φ j * E j * c j t) / Zs := by
    rw [h2]; field_simp
  rw [h3] at h1
  have hEi := (hE i).ne'
  have hc : c i t - (1 - 1 / Zs) * ((∑ j, φ j * E j * c j t) / ∑ j, φ j * E j)
      = (σ i 0 - σ i t) / E i := by
    rw [h1]; field_simp; ring
  rw [hc]; field_simp; ring

/-- **F6 (the stress rate of a slice).** Slice `i` relaxes at the rate

    dσᵢ/dt = Eᵢ·[ (1 − 1/Zs)·⟨f⟩ − fᵢ(σᵢ) ],

where `⟨f⟩` is the mean creep rate of the section. With `Zs = 1` the slices do not affect one
another. With `Zs > 1` the creep of the whole section feeds strain back into every slice. -/
theorem followUpBars_stress_hasDeriv [Nonempty ι] (hE : ∀ i, 0 < E i) (hφ : ∀ i, 0 < φ i)
    (hZ : 0 < Zs) (h : IsFollowUpBars E φ f Zs m T ε σ c) (i : ι) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (σ i)
      (E i * ((1 - 1 / Zs) * meanRate E φ f σ t - f i (σ i t))) (Ici t) t := by
  have hsum : HasDerivWithinAt (fun r => ∑ j, φ j * E j * c j r)
      (∑ j, φ j * E j * f j (σ j t)) (Ici t) t :=
    HasDerivWithinAt.fun_sum fun j _ => (h.creep j t ht).const_mul (φ j * E j)
  have hg : HasDerivWithinAt
      (fun r => σ i 0
        - E i * (c i r - (1 - 1 / Zs) * ((∑ j, φ j * E j * c j r) / ∑ j, φ j * E j)))
      (E i * ((1 - 1 / Zs) * meanRate E φ f σ t - f i (σ i t))) (Ici t) t := by
    have h1 := ((h.creep i t ht).sub
      ((hsum.div_const (∑ j, φ j * E j)).const_mul (1 - 1 / Zs))).const_mul (E i)
    have h2 := h1.const_sub (σ i 0)
    convert h2 using 1
    unfold meanRate; ring
  refine hg.congr_of_eventuallyEq ?_
    (followUpBars_stress_eq hE hφ hZ h i (Ico_subset_Icc_self ht))
  have hmem : Ico t T ∈ 𝓝[Ici t] t := Ico_mem_nhdsGE ht.2
  filter_upwards [hmem] with r hr
  exact followUpBars_stress_eq hE hφ hZ h i ⟨ht.1.trans hr.1, hr.2.le⟩

/-- The stress of a slice is continuous through the dwell. -/
theorem followUpBars_stress_continuousOn [Nonempty ι] (hE : ∀ i, 0 < E i)
    (hφ : ∀ i, 0 < φ i) (hZ : 0 < Zs) (h : IsFollowUpBars E φ f Zs m T ε σ c) (i : ι) :
    ContinuousOn (σ i) (Icc 0 T) := by
  have hsum : ContinuousOn (fun r => ∑ j, φ j * E j * c j r) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (h.cont j)
  have hg : ContinuousOn
      (fun r => σ i 0
        - E i * (c i r - (1 - 1 / Zs) * ((∑ j, φ j * E j * c j r) / ∑ j, φ j * E j)))
      (Icc 0 T) :=
    continuousOn_const.sub (continuousOn_const.mul
      ((h.cont i).sub (continuousOn_const.mul (hsum.div_const _))))
  exact hg.congr fun t ht => followUpBars_stress_eq hE hφ hZ h i ht

/-- **F7 (a slice that creeps faster than the section has a follow-up factor between one and
`Zs`).** Here `r` stands for the creep rate of the slice and `a` for the mean creep rate of
the section. If `a ≤ r`, the stress rate of the slice lies between that of a
strain-controlled dwell, `−E·r`, and that of a dwell with the structural factor,
`−(E/Zs)·r`. -/
theorem sliceRate_fast {Ei Zs a r : ℝ} (hEi : 0 < Ei) (hZ : 1 ≤ Zs) (ha : 0 ≤ a)
    (hfast : a ≤ r) :
    -Ei * r ≤ Ei * ((1 - 1 / Zs) * a - r) ∧ Ei * ((1 - 1 / Zs) * a - r) ≤ -(Ei / Zs) * r := by
  have hZ0 : 0 < Zs := by linarith
  have hw0 : 0 ≤ 1 - 1 / Zs := by
    rw [sub_nonneg, div_le_one hZ0]; exact hZ
  constructor
  · have := mul_nonneg hEi.le (mul_nonneg hw0 ha)
    nlinarith
  · have h1 : (1 - 1 / Zs) * a ≤ (1 - 1 / Zs) * r := mul_le_mul_of_nonneg_left hfast hw0
    have h2 : Ei * ((1 - 1 / Zs) * a - r) ≤ Ei * ((1 - 1 / Zs) * r - r) :=
      mul_le_mul_of_nonneg_left (by linarith) hEi.le
    have h3 : Ei * ((1 - 1 / Zs) * r - r) = -(Ei / Zs) * r := by field_simp; ring
    linarith

/-- **F8 (a slice that creeps more slowly than the section has a follow-up factor above
`Zs`).** If the creep rate `r` of the slice is at most the mean creep rate `a`, its stress
falls no faster than in a dwell with the structural factor. Its stress rises when
`r < (1 − 1/Zs)·a`. -/
theorem sliceRate_slow {Ei Zs a r : ℝ} (hEi : 0 < Ei) (hZ : 1 ≤ Zs) (hslow : r ≤ a) :
    -(Ei / Zs) * r ≤ Ei * ((1 - 1 / Zs) * a - r) ∧
      (r < (1 - 1 / Zs) * a → 0 < Ei * ((1 - 1 / Zs) * a - r)) := by
  have hZ0 : 0 < Zs := by linarith
  have hw0 : 0 ≤ 1 - 1 / Zs := by
    rw [sub_nonneg, div_le_one hZ0]; exact hZ
  constructor
  · have h1 : (1 - 1 / Zs) * r ≤ (1 - 1 / Zs) * a := mul_le_mul_of_nonneg_left hslow hw0
    have h2 : Ei * ((1 - 1 / Zs) * r - r) ≤ Ei * ((1 - 1 / Zs) * a - r) :=
      mul_le_mul_of_nonneg_left (by linarith) hEi.le
    have h3 : Ei * ((1 - 1 / Zs) * r - r) = -(Ei / Zs) * r := by field_simp; ring
    linarith
  · intro hlt
    exact mul_pos hEi (by linarith)

/-- **F9 (in a strain-controlled dwell each slice relaxes on its own).** With `Zs = 1` the
stress of slice `i` is the stress history of a dwell of the single-point model with
follow-up factor one, the slice's own creep law and its own start-of-dwell stress. -/
theorem followUpBars_isDwell_of_strainControl [Nonempty ι] (hE : ∀ i, 0 < E i)
    (hφ : ∀ i, 0 < φ i) (h : IsFollowUpBars E φ f 1 m T ε σ c) (i : ι) :
    IsDwell (E i) (fun _ => 1) (f i) (σ i 0) T (σ i) := by
  refine ⟨rfl, followUpBars_stress_continuousOn hE hφ one_pos h i, ?_⟩
  intro t ht
  have h1 := followUpBars_stress_hasDeriv hE hφ one_pos h i ht
  convert h1 using 1
  ring

end

/-! ## Part H: a hard slice against the bulk in a strain-controlled dwell -/

/-- **H1 (when a hard slice has more creep strain than the bulk for every dwell length).**
Two strain-controlled dwells: a slice `L` of the layer and the bulk `B`. Suppose that for
some factor `q > 0` and every tensile stress `s`

    f_B(s) ≤ f_L(q·s)   and   E_L·f_L(q·s) ≤ q·E_B·f_B(s),

and that the slice starts its dwell at least `q` times higher than the bulk. Then at every
instant the stress of the slice is at least `q` times that of the bulk, its creep rate is at
least that of the bulk, and so is its creep strain. -/
theorem hardSlice_creep_ge {EL EB q σ0L σ0B T : ℝ} {fL fB σL σB : ℝ → ℝ}
    (hEL : 0 < EL) (hEB : 0 < EB) (hfL : Monotone fL) (hfB : Monotone fB) (hfB0 : fB 0 = 0)
    (hlow : ∀ s, 0 ≤ s → fB s ≤ fL (q * s))
    (hup : ∀ s, 0 ≤ s → EL * fL (q * s) ≤ q * EB * fB s)
    (hσB : 0 ≤ σ0B) (hstart : q * σ0B ≤ σ0L)
    (hL : IsDwell EL (fun _ => 1) fL σ0L T σL) (hB : IsDwell EB (fun _ => 1) fB σ0B T σB) :
    ∀ t ∈ Icc 0 T, q * σB t ≤ σL t ∧ fB (σB t) ≤ fL (σL t) ∧
      (σ0B - σB t) / EB ≤ (σ0L - σL t) / EL := by
  have hbB := (dwell_bounds hEB (fun _ _ => one_pos) hfB hfB0 hσB hB).1
  have hstress : ∀ t ∈ Icc 0 T, q * σB t ≤ σL t := by
    refine comparison (continuousOn_const.mul hB.cont)
      (fun t ht => (hB.deriv t ht).const_mul q) hL.cont hL.deriv
      (by rw [hB.init, hL.init]; exact hstart) ?_
    intro t ht hlt
    have h1 : fL (σL t) ≤ fL (q * σB t) := hfL hlt.le
    have h2 := hup (σB t) (hbB t (Ico_subset_Icc_self ht)).1
    have h3 : EL * fL (σL t) ≤ EL * fL (q * σB t) := mul_le_mul_of_nonneg_left h1 hEL.le
    simp only [div_one]
    nlinarith
  have hrate : ∀ t ∈ Icc 0 T, fB (σB t) ≤ fL (σL t) := fun t ht =>
    (hlow (σB t) (hbB t ht).1).trans (hfL (hstress t ht))
  have hstrain : ∀ t ∈ Icc 0 T, (σ0B - σB t) / EB ≤ (σ0L - σL t) / EL := by
    refine comparison (u' := fun t => fB (σB t)) (v' := fun t => fL (σL t))
      ((continuousOn_const.sub hB.cont).div_const EB) ?_
      ((continuousOn_const.sub hL.cont).div_const EL) ?_
      (by rw [hB.init, hL.init]; simp) ?_
    · intro t ht
      have h1 := ((hB.deriv t ht).const_sub σ0B).div_const EB
      convert h1 using 1
      field_simp
    · intro t ht
      have h1 := ((hL.deriv t ht).const_sub σ0L).div_const EL
      convert h1 using 1
      field_simp
    · intro t ht _
      exact hrate t (Ico_subset_Icc_self ht)
  exact fun t ht => ⟨hstress t ht, hrate t ht, hstrain t ht⟩

/-- **H1a (Norton's law).** The bulk creeps as `A·σⁿ` and the slice `k` times more slowly at
the same stress. The slice may be stiffer than the bulk by up to the factor `k^(1/n)`. If it
starts its dwell at least `k^(1/n)` times higher than the bulk, that is if `(σ0L/σ0B)ⁿ ≥ k`, its
creep rate and its creep strain are at least those of the bulk at every instant of the dwell. -/
theorem nortonSlice_creep_ge {EL EB A n k σ0L σ0B T : ℝ} {σL σB : ℝ → ℝ}
    (hEL : 0 < EL) (hEB : 0 < EB) (hE : EL ≤ k ^ (1 / n) * EB)
    (hA : 0 < A) (hn : 0 < n) (hk : 0 < k) (hσB : 0 ≤ σ0B) (hstart : k ^ (1 / n) * σ0B ≤ σ0L)
    (hL : IsDwell EL (fun _ => 1) (norton (A / k) n) σ0L T σL)
    (hB : IsDwell EB (fun _ => 1) (norton A n) σ0B T σB) :
    ∀ t ∈ Icc 0 T, norton A n (σB t) ≤ norton (A / k) n (σL t) ∧
      (σ0B - σB t) / EB ≤ (σ0L - σL t) / EL := by
  have hq0 : 0 < k ^ (1 / n) := Real.rpow_pos_of_pos hk _
  have hqn : (k ^ (1 / n)) ^ n = k := by
    rw [← Real.rpow_mul hk.le, one_div, inv_mul_cancel₀ hn.ne', Real.rpow_one]
  have hval : ∀ s, 0 ≤ s → norton (A / k) n (k ^ (1 / n) * s) = norton A n s := by
    intro s hs
    rw [norton_of_nonneg (mul_nonneg hq0.le hs), norton_of_nonneg hs,
      Real.mul_rpow hq0.le hs, hqn]
    field_simp
  have hnn : ∀ s, 0 ≤ s → 0 ≤ norton A n s := fun s hs => by
    rw [norton_of_nonneg hs]; exact mul_nonneg hA.le (Real.rpow_nonneg hs _)
  have key := hardSlice_creep_ge (q := k ^ (1 / n)) hEL hEB
    (norton_properties (div_pos hA hk).le hn).1 (norton_properties hA.le hn).1
    (norton_properties hA.le hn).2.2
    (fun s hs => (hval s hs).ge)
    (fun s hs => by
      rw [hval s hs]
      exact mul_le_mul_of_nonneg_right hE (hnn s hs))
    hσB hstart hL hB
  exact fun t ht => ⟨(key t ht).2.1, (key t ht).2.2⟩

/-- **H2 (when a hard slice has less creep strain than the bulk for every dwell length).** If
the slice is at least as stiff as the bulk, creeps no faster than the bulk at the same
tensile stress, and starts its dwell no higher, its creep strain is at most that of the bulk
at every instant. -/
theorem hardSlice_creep_le {EL EB σ0L σ0B T : ℝ} {fL fB σL σB : ℝ → ℝ}
    (hEB : 0 < EB) (hE : EB ≤ EL) (hfL : Monotone fL) (hfB : Monotone fB) (hfB0 : fB 0 = 0)
    (hle : ∀ s, 0 ≤ s → fL s ≤ fB s) (hσB : 0 ≤ σ0B) (hstart : σ0L ≤ σ0B)
    (hL : IsDwell EL (fun _ => 1) fL σ0L T σL) (hB : IsDwell EB (fun _ => 1) fB σ0B T σB) :
    ∀ t ∈ Icc 0 T, (σ0L - σL t) / EL ≤ (σ0B - σB t) / EB := by
  have hEL : 0 < EL := hEB.trans_le hE
  have hbB := (dwell_bounds hEB (fun _ _ => one_pos) hfB hfB0 hσB hB).1
  refine comparison (u' := fun t => fL (σL t)) (v' := fun t => fB (σB t))
    ((continuousOn_const.sub hL.cont).div_const EL) ?_
    ((continuousOn_const.sub hB.cont).div_const EB) ?_
    (by rw [hB.init, hL.init]; simp) ?_
  · intro t ht
    have h1 := ((hL.deriv t ht).const_sub σ0L).div_const EL
    convert h1 using 1
    field_simp
  · intro t ht
    have h1 := ((hB.deriv t ht).const_sub σ0B).div_const EB
    convert h1 using 1
    field_simp
  · intro t ht hlt
    have hb := hbB t (Ico_subset_Icc_self ht)
    -- the slice has dropped by more strain than the bulk, so its stress is below the bulk's
    have hσ : σL t ≤ σB t := by
      rw [div_lt_div_iff₀ hEB hEL] at hlt
      have h1 : (σ0B - σB t) * EB ≤ (σ0B - σB t) * EL :=
        mul_le_mul_of_nonneg_left hE (by linarith [hb.2])
      nlinarith
    exact (hfL hσ).trans (hle _ hb.1)

/-- **H3 (a slice that is harder by one factor in yield and in creep).** If `σ` is a
strain-controlled dwell for the creep law `g`, then `t ↦ h·σ(t/h)` is the strain-controlled
dwell for the law `s ↦ g(s/h)` that starts `h` times higher. A slice whose creep strength and
start-of-dwell stress are both `h` times those of the bulk therefore follows the bulk's
relaxation curve with stress and time both multiplied by `h`. -/
theorem dwell_scaling {E h s₀ T : ℝ} {g σ : ℝ → ℝ} (hh : 0 < h)
    (hd : IsDwell E (fun _ => 1) g s₀ T σ) :
    IsDwell E (fun _ => 1) (fun s => g (s / h)) (h * s₀) (h * T) (fun t => h * σ (t / h)) := by
  have hmaps : MapsTo (fun t : ℝ => t / h) (Icc 0 (h * T)) (Icc 0 T) := fun t ht =>
    ⟨div_nonneg ht.1 hh.le, by rw [div_le_iff₀ hh]; linarith [ht.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [hd.init]
  · exact continuousOn_const.mul
      (hd.cont.comp (continuous_id.div_const h).continuousOn hmaps)
  · intro t ht
    have hth : t / h ∈ Ico 0 T :=
      ⟨div_nonneg ht.1 hh.le, by rw [div_lt_iff₀ hh]; linarith [ht.2]⟩
    have hinner : HasDerivWithinAt (fun t : ℝ => t / h) (1 / h) (Ici t) t :=
      ((hasDerivAt_id t).div_const h).hasDerivWithinAt
    have hmap : MapsTo (fun t : ℝ => t / h) (Ici t) (Ici (t / h)) := fun r hr =>
      div_le_div_of_nonneg_right hr hh.le
    have h1 := ((hd.deriv (t / h) hth).comp t hinner hmap).const_mul h
    have hσ : h * σ (t / h) / h = σ (t / h) := by field_simp
    convert h1 using 1
    · rfl
    · rw [hσ]
      field_simp

/-- **H3a (bounds for that slice).** With `h ≥ 1`, the creep strain of the harder slice of
`H3` at time `t` is at least that of the bulk and at most `h` times it. The stress drops are
written here; the creep strains are the drops divided by the modulus. -/
theorem dwell_scaling_bounds {E h s₀ T t : ℝ} {g σ : ℝ → ℝ} (hE : 0 < E) (hh : 1 ≤ h)
    (hg : Monotone g) (hg0 : g 0 = 0) (hs₀ : 0 ≤ s₀) (hd : IsDwell E (fun _ => 1) g s₀ T σ)
    (ht : t ∈ Icc 0 T) :
    s₀ - σ t ≤ h * s₀ - h * σ (t / h) ∧ h * s₀ - h * σ (t / h) ≤ h * (s₀ - σ t) := by
  have hh0 : 0 < h := by linarith
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hb := dwell_bounds hE (fun _ _ => one_pos) hg hg0 hs₀ hd
  have hgh : Monotone fun s => g (s / h) := fun a b hab =>
    hg (div_le_div_of_nonneg_right hab hh0.le)
  have hscaled := (dwell_scaling hh0 hd).mono (T' := T) (by nlinarith)
  have key := hardSlice_creep_ge (q := h) hE hE hgh hg hg0
    (fun s _ => by simp [mul_div_cancel_left₀ _ hh0.ne'])
    (fun s hs => by
      have h0 : 0 ≤ g s := hg0 ▸ hg hs
      simp only [mul_div_cancel_left₀ _ hh0.ne']
      have := mul_nonneg hE.le h0
      nlinarith)
    hs₀ le_rfl hscaled hd t ht
  constructor
  · have := key.2.2
    rw [div_le_div_iff_of_pos_right hE] at this
    exact this
  · have hth : t / h ∈ Icc 0 T :=
      ⟨div_nonneg ht.1 hh0.le, (div_le_self ht.1 hh).trans ht.2⟩
    have hanti := hb.2 hth ht (div_le_self ht.1 hh)
    nlinarith

/-- **H3b (the same for every solution).** With a monotone creep law a dwell has one stress history
(statement `A1` of Part I), so `H3` and `H3a` hold for the slice and the bulk themselves. Let both
relax for the time `T` at fixed strain, the bulk by the law `g` from `s₀` and the slice by `s ↦
g(s/h)` from `h·s₀`, with `h ≥ 1` and one modulus. Then the stress of the slice at time `t` is `h`
times that of the bulk at `t/h`, and its creep strain is between one and `h` times the bulk's. -/
theorem scaledSlice_spec {E h s₀ T t : ℝ} {g σB σL : ℝ → ℝ} (hE : 0 < E) (hh : 1 ≤ h)
    (hg : Monotone g) (hg0 : g 0 = 0) (hs₀ : 0 ≤ s₀) (hB : IsDwell E (fun _ => 1) g s₀ T σB)
    (hL : IsDwell E (fun _ => 1) (fun s => g (s / h)) (h * s₀) T σL) (ht : t ∈ Icc 0 T) :
    σL t = h * σB (t / h) ∧ (s₀ - σB t) / E ≤ (h * s₀ - σL t) / E ∧
      (h * s₀ - σL t) / E ≤ h * ((s₀ - σB t) / E) := by
  have hh0 : 0 < h := by linarith
  have hT : 0 ≤ T := ht.1.trans ht.2
  have heq : σL t = h * σB (t / h) :=
    dwell_unique hE (fun _ _ => one_pos) (fun a b hab => hg (div_le_div_of_nonneg_right hab hh0.le))
      hL ((dwell_scaling hh0 hB).mono (by nlinarith)) ht
  obtain ⟨h1, h2⟩ := dwell_scaling_bounds hE hh hg hg0 hs₀ hB ht
  rw [heq, mul_div_assoc']
  exact ⟨rfl, div_le_div_of_nonneg_right h1 hE.le, div_le_div_of_nonneg_right h2 hE.le⟩

theorem mul_rpow_neg_lt_one {m k n : ℝ} (hk : 0 < k) (hmk : m < k ^ (1 / n)) :
    m * k ^ (-1 / n) < 1 := by
  rw [neg_div, Real.rpow_neg hk.le, ← div_eq_mul_inv]
  exact (div_lt_one (Real.rpow_pos_of_pos hk _)).2 hmk

/-- **H4 (when the creep rate of the slice overtakes the bulk's).** Bulk and slice follow
Norton's law with exponent `n > 1`, the slice `k` times more slowly at the same stress. The slice
is `m < k^(1/n)` times as stiff as the bulk. Both relax at fixed strain from positive stresses, by
the closed form `nortonRelax` (statement `A4` of Part I). Then the creep rate of the slice is at
least that of the bulk exactly from the time

    t_r = (k^((n−1)/n)·σ0L^(1−n) − σ0B^(1−n)) / ((n−1)·E·A·(1 − m·k^(−1/n)))

onwards. The proof writes both rates as powers of `σ₀^(1−n) + (n−1)·E·A·t`, which is linear
in `t`, and takes the power `(1−n)/n`, which reverses the order. -/
theorem nortonSlice_rate_crossover {E A n m k σ0L σ0B t : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hm : 0 < m) (hk0 : 0 < k) (hmk : m < k ^ (1 / n))
    (hσB : 0 < σ0B) (hσL : 0 < σ0L) (ht : 0 ≤ t) :
    norton A n (nortonRelax E A n 1 σ0B t) ≤
        norton (A / k) n (nortonRelax (m * E) (A / k) n 1 σ0L t) ↔
      (k ^ ((n - 1) / n) * σ0L ^ (1 - n) - σ0B ^ (1 - n)) /
        ((n - 1) * E * A * (1 - m * k ^ (-1 / n))) ≤ t := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hp : n / (1 - n) < 0 := div_neg_of_pos_of_neg hn0 (by linarith)
  -- the two closed forms, written as powers of `uB` and `uL`
  obtain ⟨uB, huB⟩ : ∃ u, u = σ0B ^ (1 - n) + (n - 1) * (E * A) * t := ⟨_, rfl⟩
  obtain ⟨uL, huL⟩ : ∃ u, u = σ0L ^ (1 - n) + (n - 1) * (m * E * (A / k)) * t := ⟨_, rfl⟩
  have huBpos : 0 < uB := by
    have h1 : 0 < σ0B ^ (1 - n) := Real.rpow_pos_of_pos hσB _
    have h2 : 0 ≤ (n - 1) * (E * A) * t := by positivity
    linarith
  have huLpos : 0 < uL := by
    have h1 : 0 < σ0L ^ (1 - n) := Real.rpow_pos_of_pos hσL _
    have h2 : 0 ≤ (n - 1) * (m * E * (A / k)) * t := by positivity
    linarith
  have hrate : ∀ a u : ℝ, 0 < u →
      norton a n (u ^ (1 / (1 - n))) = a * u ^ (n / (1 - n)) := by
    intro a u hu
    rw [norton_of_nonneg (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le]
    congr 2
    ring
  unfold nortonRelax
  simp only [div_one]
  rw [← huB, ← huL, hrate A uB huBpos, hrate (A / k) uL huLpos]
  -- the constants `c = k^((n−1)/n)` and `d = k^(−1/n) = c/k`, with `m·d < 1`
  obtain ⟨c, hc⟩ : ∃ c, c = k ^ ((n - 1) / n) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = k ^ (-1 / n) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.rpow_pos_of_pos hk0 _
  have hd1 : m * d < 1 := hd ▸ mul_rpow_neg_lt_one hk0 hmk
  have hdc : d = c / k := by
    rw [hd, hc, show (-1 : ℝ) / n = (n - 1) / n - 1 by field_simp; ring, Real.rpow_sub hk0,
      Real.rpow_one]
  have hq : k ^ (1 / (n / (1 - n))) = c⁻¹ := by
    rw [hc, ← Real.rpow_neg hk0.le]
    congr 1
    field_simp
    ring
  have hq0 : 0 < k ^ (1 / (n / (1 - n))) := Real.rpow_pos_of_pos hk0 _
  have hkp : (k ^ (1 / (n / (1 - n)))) ^ (n / (1 - n)) = k := by
    rw [← Real.rpow_mul hk0.le, one_div, inv_mul_cancel₀ hp.ne, Real.rpow_one]
  rw [← hc, ← hd]
  have hD : 0 < (n - 1) * E * A * (1 - m * d) := by
    have : 0 < 1 - m * d := by linarith
    positivity
  rw [div_le_iff₀ hD]
  -- step 1: clear the creep coefficients
  have e1 : A * uB ^ (n / (1 - n)) ≤ A / k * uL ^ (n / (1 - n)) ↔
      k * uB ^ (n / (1 - n)) ≤ uL ^ (n / (1 - n)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    constructor
    · intro h
      exact le_of_mul_le_mul_left (by linarith : A * (k * uB ^ (n / (1 - n))) ≤
        A * uL ^ (n / (1 - n))) hA
    · intro h
      have := mul_le_mul_of_nonneg_left h hA.le
      linarith
  -- step 2: take the power `(1 − n)/n`, which reverses the order
  have e2 : k * uB ^ (n / (1 - n)) ≤ uL ^ (n / (1 - n)) ↔ uL ≤ c⁻¹ * uB := by
    rw [← hq]
    nth_rewrite 1 [← hkp]
    rw [← Real.mul_rpow hq0.le huBpos.le]
    exact Real.rpow_le_rpow_iff_of_neg (mul_pos hq0 huBpos) huLpos hp
  -- step 3: the rest is linear in `t`
  have e3 : uL ≤ c⁻¹ * uB ↔
      c * σ0L ^ (1 - n) - σ0B ^ (1 - n) ≤ t * ((n - 1) * E * A * (1 - m * d)) := by
    have hcu : c * uL = c * σ0L ^ (1 - n) + (n - 1) * E * A * (m * d) * t := by
      rw [huL, hdc]
      field_simp
    rw [inv_mul_eq_div, le_div_iff₀ hc0, mul_comm uL c, hcu, huB]
    constructor <;> intro h <;> linarith
  exact e1.trans (e2.trans e3)

/-- **H4a (the crossover time is positive exactly between the two cases).** The time `t_r` of
`H4` is positive if and only if the slice starts its dwell below `k^(1/n)` times the bulk's
stress. At or above that start the slice creeps at least as fast as the bulk from the
beginning, which is `H1a`. -/
theorem crossoverTime_pos_iff {E A n m k σ0L σ0B : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hk0 : 0 < k) (hmk : m < k ^ (1 / n))
    (hσB : 0 < σ0B) (hσL : 0 < σ0L) :
    0 < (k ^ ((n - 1) / n) * σ0L ^ (1 - n) - σ0B ^ (1 - n)) /
        ((n - 1) * E * A * (1 - m * k ^ (-1 / n))) ↔ σ0L < k ^ (1 / n) * σ0B := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hd1 : m * k ^ (-1 / n) < 1 := mul_rpow_neg_lt_one hk0 hmk
  have hD : 0 < (n - 1) * E * A * (1 - m * k ^ (-1 / n)) := by
    have : 0 < 1 - m * k ^ (-1 / n) := by linarith
    positivity
  have hq0 : 0 < k ^ (1 / n) := Real.rpow_pos_of_pos hk0 _
  have hcq : k ^ ((n - 1) / n) = ((k ^ (1 / n))⁻¹) ^ (1 - n) := by
    rw [← Real.rpow_neg hk0.le, ← Real.rpow_mul hk0.le]
    congr 1
    field_simp
    ring
  rw [div_pos_iff_of_pos_right hD, sub_pos, hcq,
    ← Real.mul_rpow (inv_pos.mpr hq0).le hσL.le,
    Real.rpow_lt_rpow_iff_of_neg hσB (mul_pos (inv_pos.mpr hq0) hσL) (by linarith),
    inv_mul_lt_iff₀ hq0]

/-! ## Part K: the cycle -/

/-- The stress of an elastic, perfectly plastic slice after a strain step from stress `s`
that would change the stress by `Δ` if the slice stayed elastic: the trial stress `s + Δ`,
held within the yield stress `σy`. -/
noncomputable def clampY (σy s : ℝ) : ℝ := max (-σy) (min σy s)

/-- The start-of-dwell stress of the next cycle. The slice starts a dwell at stress `s`, its
stress falls by `ρ` in the dwell, the strain is taken down through the strain range and back
up. `R` is the elastic stress range, the modulus times the strain range. -/
noncomputable def nextStart (σy R s ρ : ℝ) : ℝ := clampY σy (clampY σy (s - ρ - R) + R)

/-- **K1 (a slice that yields in both directions starts every dwell at yield).** If the
yield stress is at most half the elastic stress range, the next dwell starts at the yield
stress whatever the dwell before it did. -/
theorem nextStart_reset {σy R s ρ : ℝ} (hσy : 0 ≤ σy) (hR : 2 * σy ≤ R) (hs : s - ρ ≤ σy) :
    nextStart σy R s ρ = σy := by
  unfold nextStart clampY
  have h1 : min σy (s - ρ - R) = s - ρ - R := min_eq_right (by linarith)
  have h2 : max (-σy) (s - ρ - R) = -σy := max_eq_left (by linarith)
  rw [h1, h2, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- **K2 (a harder slice keeps what the dwell took away).** If the yield stress is more than
half the elastic stress range, the next dwell starts at the end-of-dwell stress of this one,
unless that is below `R − σy`, in which case it starts at `R − σy`. That lower value is the simple
estimate of the start-of-dwell stress for a cycle inside shakedown, here derived for the slice. -/
theorem nextStart_shift {σy R s ρ : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 2 * σy) (hs : s - ρ ≤ σy) :
    nextStart σy R s ρ = max (s - ρ) (R - σy) := by
  unfold nextStart clampY
  have h1 : min σy (s - ρ - R) = s - ρ - R := min_eq_right (by linarith)
  rw [h1]
  rcases le_total (-σy) (s - ρ - R) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right (by linarith), max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring

/-- **K3e (a steady start does not depend on the follow-up).** Let the start-of-dwell stress `s` of
a slice repeat from cycle to cycle, with a dwell that takes off `d > 0`: the stress drop, and with
elastic follow-up also the growth of the strain in the dwell times the modulus (`K0c`). Then `s` is
the yield stress or the range less the yield stress, whichever is lower. -/
theorem steadyStart_of_repeat {σy R s d : ℝ} (hσy : 0 ≤ σy) (hR0 : 0 ≤ R) (hs : s ≤ σy)
    (hd : 0 < d) (hrepeat : nextStart σy R s d = s) : s = min σy (R - σy) := by
  rcases le_total (2 * σy) R with hR | hR
  · rw [nextStart_reset hσy hR (by linarith)] at hrepeat
    rw [min_eq_left (by linarith), hrepeat]
  · rw [nextStart_shift hR0 hR (by linarith)] at hrepeat
    rw [min_eq_right (by linarith)]
    rcases max_cases (s - d) (R - σy) with ⟨h, -⟩ | ⟨h, -⟩
    · linarith
    · linarith

/-- **K3 (the start-of-dwell stress of a harder slice falls to `R − σy`, or to zero).** Let
`s k` be the start-of-dwell stress of cycle `k` of a slice with `R ≤ 2σy`, so that by `K2`
`s (k+1) = max (s k − ρ (s k)) (R − σy)`, where `ρ` gives the stress drop of a dwell from its
start stress. Suppose a dwell never takes the stress below zero, and takes at least a fixed
amount off any start stress above a positive level. Then the sequence does not rise, and it
tends to `max (R − σy) 0`. -/
theorem startStress_tendsto {σy R : ℝ} {ρ : ℝ → ℝ} {s : ℕ → ℝ}
    (hρ0 : ∀ x, 0 ≤ x → 0 ≤ ρ x) (hρle : ∀ x, 0 ≤ x → ρ x ≤ x)
    (hρpos : ∀ ℓ, 0 < ℓ → ∃ δ, 0 < δ ∧ ∀ x, ℓ ≤ x → δ ≤ ρ x)
    (hs0 : 0 ≤ s 0) (hs0' : R - σy ≤ s 0)
    (hstep : ∀ k, s (k + 1) = max (s k - ρ (s k)) (R - σy)) :
    Antitone s ∧ Tendsto s atTop (𝓝 (max (R - σy) 0)) := by
  have hnn : ∀ k, 0 ≤ s k := by
    intro k
    induction k with
    | zero => exact hs0
    | succ k ih =>
      rw [hstep k]
      exact le_max_of_le_left (by linarith [hρle (s k) ih])
  have hlow : ∀ k, R - σy ≤ s k := by
    intro k
    cases k with
    | zero => exact hs0'
    | succ k => rw [hstep k]; exact le_max_right _ _
  have hanti : Antitone s := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [hstep k]
    exact max_le (by linarith [hρ0 (s k) (hnn k)]) (hlow k)
  refine ⟨hanti, ?_⟩
  have hL : ∀ k, max (R - σy) 0 ≤ s k := fun k => max_le (hlow k) (hnn k)
  have hbdd : BddBelow (range s) := ⟨max (R - σy) 0, by rintro _ ⟨k, rfl⟩; exact hL k⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hinf : ⨅ k, s k = max (R - σy) 0 := by
    refine le_antisymm ?_ (le_ciInf hL)
    by_contra hcon
    rw [not_le] at hcon
    set ℓ := ⨅ k, s k with hℓ
    have hℓpos : 0 < ℓ := (le_max_right _ _).trans_lt hcon
    obtain ⟨δ, hδ, hδρ⟩ := hρpos ℓ hℓpos
    have hge : ∀ k, ℓ ≤ s k := fun k => ciInf_le hbdd k
    have hdrop : ∀ k, s (k + 1) ≤ s k - δ := by
      intro k
      have h1 := hstep k
      have h2 : R - σy < s (k + 1) :=
        (le_max_left _ _).trans_lt (hcon.trans_le (hge (k + 1)))
      have h3 : s (k + 1) = s k - ρ (s k) := by
        rcases max_cases (s k - ρ (s k)) (R - σy) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h1, h]
        · rw [h1, h] at h2; exact absurd h2 (lt_irrefl _)
      linarith [hδρ (s k) (hge k)]
    have hlin : ∀ k : ℕ, s k ≤ s 0 - k * δ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hdrop k
        push_cast
        linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((s 0 - ℓ) / δ)
    have h4 : s 0 - ℓ < N * δ := by rwa [div_lt_iff₀ hδ] at hN
    linarith [hlin N, hge N]
  rwa [hinf] at hlim

/-- **K4 (a slice that never yields in compression pays its creep strain once).** If each
dwell starts where the last one ended, `s (k+1) = s k − ρ k`, and the stress stays tensile,
the stress drops of any number of dwells add up to at most the first start-of-dwell stress.
Under strain control the creep strains are the drops divided by the modulus (`F1` with
`Zs = 1`), so they add up to at most the first elastic strain. For a single material this is the
known behaviour of a cycle that stays elastic: the stress relaxes from dwell to dwell as if
the cycles between them were not there. -/
theorem total_drop_le {E : ℝ} {s ρ : ℕ → ℝ} (hE : 0 < E)
    (hstep : ∀ k, s (k + 1) = s k - ρ k) (hnn : ∀ k, 0 ≤ s k) (N : ℕ) :
    ∑ k ∈ Finset.range N, ρ k ≤ s 0 ∧ ∑ k ∈ Finset.range N, ρ k / E ≤ s 0 / E := by
  have h1 : ∑ k ∈ Finset.range N, ρ k = s 0 - s N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, hstep N]; ring
  have h2 : ∑ k ∈ Finset.range N, ρ k ≤ s 0 := by
    rw [h1]
    linarith [hnn N]
  refine ⟨h2, ?_⟩
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right h2 hE.le

/-- **K4a (which slices never yield in compression).** A slice with `σy ≥ R` ends its dwell in
tension at `s − ρ`. On unloading its trial stress `s − ρ − R` is not below `−σy`, so it does not
yield, and its next dwell starts where this one ended. That is the condition of `K4`. -/
theorem nextStart_of_hard {σy R s ρ : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ σy) (hs : s - ρ ≤ σy)
    (hnn : 0 ≤ s - ρ) :
    clampY σy (s - ρ - R) = s - ρ - R ∧ nextStart σy R s ρ = s - ρ := by
  refine ⟨?_, ?_⟩
  · unfold clampY
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [nextStart_shift hR0 (by linarith) hs]
    exact max_eq_left (by linarith)

/-- **K5 (the steady cycle of a harder slice: creep strain is undone in compression).** At
its steady start-of-dwell stress `R − σy`, a slice with `σy ≤ R ≤ 2σy` whose dwell takes off
`ρ` reaches the compressive yield stress on unloading, and
returns to `R − σy` on reloading without yielding in tension. The plastic strain in
compression each cycle equals the creep strain of the dwell, `ρ/E`: the stress the slice
would have reached had it stayed elastic, `−σy − ρ`, lies `ρ` beyond yield. -/
theorem steadyCycle {σy R ρ : ℝ} (hR : R ≤ 2 * σy) (hR' : σy ≤ R) (hρ : 0 ≤ ρ) :
    clampY σy (R - σy - ρ - R) = -σy ∧ R - σy - ρ - R = -σy - ρ ∧
      nextStart σy R (R - σy) ρ = R - σy := by
  have hσy : 0 ≤ σy := by linarith
  refine ⟨?_, by ring, ?_⟩
  · unfold clampY
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [nextStart_shift (by linarith) hR (by linarith)]
    exact max_eq_right (by linarith)

end Part5
