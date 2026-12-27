module

public import Part7.Comparison

/-!
# A bar held at a fixed length

In a relaxation test a bar is stretched and then held. Its creep strain takes the place of elastic
strain, so its stress falls. The bar may already have crept, and its creep may slow down as it goes
on, so the band here depends on the stress and on the creep strain. After a reload a metal also has
a *delayed elastic strain*, which adds to the creep strain for a while.

| Part | Content |
|---|---|
| L | limits on the stress of a held bar, from creep tests |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set

namespace Part7

/-- One function that starts at or below `M`, and does not rise while it is above `M`, stays at or
below `M`. -/
theorem le_of_nonincreasing_above {h h' : ℝ → ℝ} {T M : ℝ} (hc : ContinuousOn h (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt h (h' t) (Ici t) t) (h0 : h 0 ≤ M)
    (hup : ∀ t ∈ Ico 0 T, M < h t → h' t ≤ 0) : ∀ t ∈ Icc 0 T, h t ≤ M :=
  family_le_of_max_nonincreasing (ι := Unit) (h := fun _ => h) (h' := fun _ => h')
    (fun _ => hc) (fun _ => hd) (fun _ => h0) (fun t ht _ _ => hup t ht) ()

variable {E s T : ℝ} {c r x x' X X' C R : ℝ → ℝ} {hi lo : ℝ → ℝ → ℝ}

/-- **L1 (the least stress of a held bar).** A bar is held at a fixed length from the stress `s`.
Since then it has the creep strain `c` and the delayed strain `x`, so its stress is
`s - E * (c + x)`. Let the creep rate be at most `hi` of the stress and the creep strain, where `hi`
does not decrease with stress and does not increase with creep strain. Let `X` and its rate bound
the delayed strain and its rate. Then the stress is never below that of the fast run, which creeps
at the rate `hi` and has the delayed strain `X`. -/
theorem heldBar_stress_ge (hE : 0 < E) (hσ : ∀ e, Monotone fun σ => hi σ e)
    (he : ∀ σ, Antitone (hi σ))
    (hcc : ContinuousOn c (Icc 0 T)) (hc : ∀ t ∈ Ico 0 T, HasDerivWithinAt c (r t) (Ici t) t)
    (hxc : ContinuousOn x (Icc 0 T)) (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (x' t) (Ici t) t)
    (hXc : ContinuousOn X (Icc 0 T)) (hX : ∀ t ∈ Ico 0 T, HasDerivWithinAt X (X' t) (Ici t) t)
    (hCc : ContinuousOn C (Icc 0 T)) (hC : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (R t) (Ici t) t)
    (hr : ∀ t ∈ Ico 0 T, r t ≤ hi (s - E * (c t + x t)) (c t))
    (hR : ∀ t ∈ Ico 0 T, R t = hi (s - E * (C t + X t)) (C t))
    (hle : ∀ t ∈ Ico 0 T, x t ≤ X t) (hle' : ∀ t ∈ Ico 0 T, x' t ≤ X' t)
    (h0 : c 0 + x 0 ≤ C 0 + X 0) :
    ∀ t ∈ Icc 0 T, s - E * (C t + X t) ≤ s - E * (c t + x t) := by
  have key := le_of_nonincreasing_above (M := 0) (T := T)
    (h := fun t => c t + x t - (C t + X t)) (h' := fun t => r t + x' t - (R t + X' t))
    ((hcc.add hxc).sub (hCc.add hXc))
    (fun t ht => ((hc t ht).add (hx t ht)).sub ((hC t ht).add (hX t ht)))
    (by linarith) (fun t ht hpos => ?_)
  · intro t ht
    have h1 : c t + x t ≤ C t + X t := by linarith [key t ht]
    linarith [mul_le_mul_of_nonneg_left h1 hE.le]
  · have h1 : C t + X t ≤ c t + x t := by linarith
    have h2 : C t ≤ c t := by linarith [hle t ht]
    have h3 : s - E * (c t + x t) ≤ s - E * (C t + X t) := by
      linarith [mul_le_mul_of_nonneg_left h1 hE.le]
    have h4 : hi (s - E * (c t + x t)) (c t) ≤ hi (s - E * (C t + X t)) (C t) :=
      (hσ _ h3).trans (he _ h2)
    linarith [hr t ht, hR t ht, hle' t ht]

/-- **L2 (the greatest stress of a held bar).** In the bar of `L1` let the creep rate be at least
`lo`, which does not decrease with stress and does not increase with creep strain, and let the
delayed strain be at most `X`. The slow run creeps at the rate `lo` under the stress that is left
when the whole of `X` has been taken off. Then the bar has at least the creep strain `C` of the slow
run. When the stress falls, delayed strain can come back. Let this be at most `j` for each unit by
which the stress is below `S`. Then the stress is never above
`s - E * (C - j * (S - s)) / (1 + E * j)`. For `j = 0` this is `s - E * C`. -/
theorem heldBar_stress_le {j : ℝ → ℝ} {S : ℝ} (hE : 0 < E) (hσ : ∀ e, Monotone fun σ => lo σ e)
    (he : ∀ σ, Antitone (lo σ))
    (hcc : ContinuousOn c (Icc 0 T)) (hc : ∀ t ∈ Ico 0 T, HasDerivWithinAt c (r t) (Ici t) t)
    (hCc : ContinuousOn C (Icc 0 T)) (hC : ∀ t ∈ Ico 0 T, HasDerivWithinAt C (R t) (Ici t) t)
    (hr : ∀ t ∈ Ico 0 T, lo (s - E * (c t + x t)) (c t) ≤ r t)
    (hR : ∀ t ∈ Ico 0 T, R t = lo (s - E * (C t + X t)) (C t))
    (hle : ∀ t ∈ Ico 0 T, x t ≤ X t) (h0 : C 0 ≤ c 0) (hj : ∀ t ∈ Icc 0 T, 0 ≤ j t)
    (hback : ∀ t ∈ Icc 0 T, -(j t * (S - (s - E * (c t + x t)))) ≤ x t) :
    ∀ t ∈ Icc 0 T, C t ≤ c t ∧
      s - E * (c t + x t) ≤ s - E * (C t - j t * (S - s)) / (1 + E * j t) := by
  have key := le_of_nonincreasing_above (M := 0) (T := T)
    (h := fun t => C t - c t) (h' := fun t => R t - r t)
    (hCc.sub hcc) (fun t ht => (hC t ht).sub (hc t ht)) (by linarith) (fun t ht hpos => ?_)
  · intro t ht
    have h1 : C t ≤ c t := by linarith [key t ht]
    have h2 : 0 < 1 + E * j t := by linarith [mul_nonneg hE.le (hj t ht)]
    refine ⟨h1, sub_le_sub_left ((div_le_iff₀ h2).2 ?_) _⟩
    have h3 : C t - j t * (S - s) ≤ (c t + x t) * (1 + E * j t) := by linarith [hback t ht]
    linarith [mul_le_mul_of_nonneg_left h3 hE.le]
  · have h1 : c t + x t ≤ C t + X t := by linarith [hle t ht]
    have h2 : c t ≤ C t := by linarith
    have h3 : s - E * (C t + X t) ≤ s - E * (c t + x t) := by
      linarith [mul_le_mul_of_nonneg_left h1 hE.le]
    have h4 : lo (s - E * (C t + X t)) (C t) ≤ lo (s - E * (c t + x t)) (c t) :=
      (hσ _ h3).trans (he _ h2)
    linarith [hr t ht, hR t ht]

/-- **L3 (the most that a delayed elastic strain can add).** The delayed strain is a sum of parts,
each of which goes to `J k` times the stress with the time constant `τ k`. The bar rested at the
stress `s₀`, where part `k` still had `q k ≥ 0` to lose, and is loaded to `s`. From then on the
stress `σ` does not rise. Then the delayed strain since the reload, and its rate, are at most those
under a stress that stays at `s`: `a t * (s - s₀)` and `a' t * (s - s₀)`, where `a t` is the delayed
strain for each unit of stress in a creep test. -/
theorem delayedStrain_le {κ : Type*} [Fintype κ] {J τ q : κ → ℝ} {y : κ → ℝ → ℝ} {σ : ℝ → ℝ}
    {s₀ : ℝ} (hJ : ∀ k, 0 ≤ J k) (hτ : ∀ k, 0 < τ k) (hq : ∀ k, 0 ≤ q k)
    (hσ : AntitoneOn σ (Icc 0 T)) (hσs : ∀ t ∈ Icc 0 T, σ t ≤ s) (hy0 : ∀ k, y k 0 = 0)
    (hyc : ∀ k, ContinuousOn (y k) (Icc 0 T))
    (hy : ∀ k, ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (y k) ((J k * (σ t - s₀) - q k - y k t) / τ k) (Ici t) t) :
    ∀ t ∈ Ico 0 T,
      ∑ k, y k t ≤ (∑ k, J k * (1 - Real.exp (-t / τ k))) * (s - s₀) ∧
      ∑ k, (J k * (σ t - s₀) - q k - y k t) / τ k ≤
        (∑ k, J k / τ k * Real.exp (-t / τ k)) * (s - s₀) := by
  -- `w` is what part `k` lacks against a stress that stays at `s`
  set w : κ → ℝ → ℝ := fun k t => J k * (1 - Real.exp (-t / τ k)) * (s - s₀) - y k t with hw
  have hexp : ∀ k t, HasDerivAt (fun t => J k * (1 - Real.exp (-t / τ k)) * (s - s₀))
      (J k / τ k * Real.exp (-t / τ k) * (s - s₀)) t := by
    intro k t
    have h1 : HasDerivAt (fun t : ℝ => -t / τ k) (-1 / τ k) t :=
      (hasDerivAt_id t).neg.div_const _
    convert ((h1.exp.const_sub 1).const_mul (J k)).mul_const (s - s₀) using 1
    ring
  have hwd : ∀ k, ∀ t ∈ Ico 0 T, HasDerivWithinAt (w k)
      ((J k * (s - σ t) + q k - w k t) / τ k) (Ici t) t := by
    intro k t ht
    convert (hexp k t).hasDerivWithinAt.sub (hy k t ht) using 1
    have := (hτ k).ne'
    simp only [hw]
    field_simp
    ring
  have hwc : ∀ k, ContinuousOn (w k) (Icc 0 T) := fun k =>
    ContinuousOn.sub (fun t _ => (hexp k t).continuousAt.continuousWithinAt) (hyc k)
  have hw0 : ∀ k, w k 0 = 0 := fun k => by simp [hw, hy0 k]
  have hlow : ∀ k, ∀ t ∈ Icc 0 T, 0 ≤ w k t := by
    intro k t ht
    have := le_of_nonincreasing_above (M := 0) (h := fun t => -w k t) (hwc k).neg
      (fun t ht => (hwd k t ht).neg) (by simp [hw0]) (fun t ht hpos => ?_) t ht
    · linarith
    · have h1 := mul_nonneg (hJ k) (sub_nonneg.2 (hσs t (Ico_subset_Icc_self ht)))
      have h2 : 0 ≤ (J k * (s - σ t) + q k - w k t) / τ k :=
        div_nonneg (by linarith [hq k]) (hτ k).le
      linarith
  have hupp : ∀ k, ∀ t ∈ Ico 0 T, w k t ≤ J k * (s - σ t) + q k := by
    intro k t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
    have h1 := mul_nonneg (hJ k) (sub_nonneg.2 (hσs t (Ico_subset_Icc_self ht)))
    refine le_of_nonincreasing_above (T := t) ((hwc k).mono hsub)
      (fun z hz => hwd k z ⟨hz.1, hz.2.trans ht.2⟩) (by rw [hw0]; linarith [hq k])
      (fun z hz hpos => ?_) t ⟨ht.1, le_rfl⟩
    have h2 : σ t ≤ σ z := hσ ⟨hz.1, hz.2.le.trans ht.2.le⟩ (Ico_subset_Icc_self ht) hz.2.le
    have h3 := mul_le_mul_of_nonneg_left (sub_le_sub_left h2 s) (hJ k)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hτ k).le
  intro t ht
  rw [Finset.sum_mul, Finset.sum_mul]
  refine ⟨Finset.sum_le_sum fun k _ => ?_, Finset.sum_le_sum fun k _ => ?_⟩
  · have := hlow k t (Ico_subset_Icc_self ht)
    simp only [hw] at this
    linarith
  · have h1 := hupp k t ht
    have h2 : J k / τ k * Real.exp (-t / τ k) * (s - s₀) -
        (J k * (σ t - s₀) - q k - y k t) / τ k = (J k * (s - σ t) + q k - w k t) / τ k := by
      have := (hτ k).ne'
      simp only [hw]
      field_simp
      ring
    have h3 : 0 ≤ (J k * (s - σ t) + q k - w k t) / τ k :=
      div_nonneg (by linarith) (hτ k).le
    linarith

/-- **L4 (the most that a delayed elastic strain can take back).** Part `k` of the delayed strain
is `z k`. It goes to `J k` times the stress with the time constant `τ k`, and at the start it is at
most `J k * S`. This holds if the bar has never had more stress than `S`. From then on the stress
`σ` does not rise. Then the delayed strain falls by at most `a t` for each unit by which the stress
is below `S`, where `a t` is the delayed strain for each unit of stress in a creep test. -/
theorem delayedStrain_ge {κ : Type*} [Fintype κ] {J τ : κ → ℝ} {z : κ → ℝ → ℝ} {σ : ℝ → ℝ}
    {S : ℝ} (hJ : ∀ k, 0 ≤ J k) (hτ : ∀ k, 0 < τ k) (hσ : AntitoneOn σ (Icc 0 T))
    (hz0 : ∀ k, z k 0 ≤ J k * S) (hzc : ∀ k, ContinuousOn (z k) (Icc 0 T))
    (hz : ∀ k, ∀ t ∈ Ico 0 T, HasDerivWithinAt (z k) ((J k * σ t - z k t) / τ k) (Ici t) t) :
    ∀ t ∈ Icc 0 T,
      -((∑ k, J k * (1 - Real.exp (-t / τ k))) * (S - σ t)) ≤ ∑ k, (z k t - z k 0) := by
  intro t ht
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  -- under a stress that is at `σ t` from the start on, the part would be at `w`, and it is above it
  set w : ℝ → ℝ := fun u => J k * σ t + (z k 0 - J k * σ t) * Real.exp (-u / τ k) with hw
  have hwd : ∀ u, HasDerivAt w ((J k * σ t - w u) / τ k) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => -u / τ k) (-1 / τ k) u :=
      (hasDerivAt_id u).neg.div_const _
    refine ((h1.exp.const_mul (z k 0 - J k * σ t)).const_add (J k * σ t)).congr_deriv ?_
    simp only [hw]
    ring
  have hwc : ContinuousOn w (Icc 0 t) := fun u _ => (hwd u).continuousAt.continuousWithinAt
  have h1 := le_of_nonincreasing_above (T := t) (M := 0) (h := fun u => w u - z k u)
    (hwc.sub ((hzc k).mono (Icc_subset_Icc_right ht.2)))
    (fun u hu => (hwd u).hasDerivWithinAt.sub (hz k u ⟨hu.1, hu.2.trans_le ht.2⟩))
    (by simp [hw]) (fun u hu hpos => ?_) t ⟨ht.1, le_rfl⟩
  · have h2 : Real.exp (-t / τ k) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (hτ k).le)
    have h3 := mul_le_mul_of_nonneg_left (hz0 k) (sub_nonneg.2 h2)
    simp only [hw] at h1
    linarith
  · have h2 : σ t ≤ σ u := hσ ⟨hu.1, hu.2.le.trans ht.2⟩ ht hu.2.le
    have h3 := mul_le_mul_of_nonneg_left h2 (hJ k)
    rw [← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hτ k).le

end Part7
