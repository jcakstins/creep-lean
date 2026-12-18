module

public import Mathlib

/-!
# A comparison principle for scalar ODEs

If `u` and `v` are continuous on `[a, b]`, have right derivatives `u'` and `v'` on `[a, b)`,
start ordered (`u a ≤ v a`), and `u` never rises faster than `v` *at any instant when `u` is
strictly above `v`*, then `u ≤ v` on the whole interval.

No Lipschitz condition is needed. This is what makes it fit creep relaxation: the relaxation
right-hand side `-(E/Z)·f(σ)` is non-increasing in `σ` for any monotone creep law, so the
crossing condition holds without assuming the creep law is Lipschitz.

`comparison_open` is the same statement with the derivative conditions required only on the
open interval `(a, b)`. It is needed when the right-hand side is singular at the start, as it
is for primary creep that is re-initiated at the start of a dwell (infinite initial rate).

Status: **proved** (no `sorry`). This is pure mathematics, not a modelling choice.
-/

@[expose] public section

open Set Filter Topology

namespace CreepLean

/-- **O1 (comparison principle).** Let `u` and `v` be continuous on `[a, b]` with right
derivatives `u'` and `v'` on `[a, b)`. If `u a ≤ v a`, and `u' t ≤ v' t` at every instant at
which `u` is strictly above `v`, then `u ≤ v` on the whole of `[a, b]`. No Lipschitz condition
is needed. -/
theorem comparison {u v u' v' : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu' : ∀ t ∈ Ico a b, HasDerivWithinAt u (u' t) (Ici t) t)
    (hv : ContinuousOn v (Icc a b)) (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (v' t) (Ici t) t)
    (h0 : u a ≤ v a) (hcross : ∀ t ∈ Ico a b, v t < u t → u' t ≤ v' t) :
    ∀ t ∈ Icc a b, u t ≤ v t := by
  intro t ht
  -- Step 1: for every ε > 0, `u ≤ v + ε·(1 + (s - a))` on `[a, b]` (strict fencing).
  have key : ∀ ε > 0, u t ≤ v t + ε * (1 + (t - a)) := by
    intro ε hε
    have hB : ContinuousOn (fun s => v s + ε * (1 + (s - a))) (Icc a b) :=
      hv.add (by fun_prop)
    have hB' : ∀ s ∈ Ico a b,
        HasDerivWithinAt (fun s => v s + ε * (1 + (s - a))) (v' s + ε) (Ici s) s := by
      intro s hs
      have hlin : HasDerivAt (fun s : ℝ => ε * (1 + (s - a))) ε s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_add 1 |>.const_mul ε
      exact (hv' s hs).add hlin.hasDerivWithinAt
    refine image_le_of_deriv_right_lt_deriv_boundary' hu hu' (by simp; linarith) hB hB' ?_ ht
    intro s hs hus
    have hpos : 0 < ε * (1 + (s - a)) := mul_pos hε (by linarith [hs.1])
    have hlt : v s < u s := by rw [hus]; linarith
    have := hcross s hs hlt
    linarith
  -- Step 2: let ε → 0.
  have hc : 0 < 1 + (t - a) := by linarith [ht.1]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := key (δ / (1 + (t - a))) (div_pos hδ hc)
  rwa [div_mul_cancel₀ δ hc.ne'] at this

/-- **O2 (comparison principle, open-interval form).** As `O1`, but the right derivatives and
the crossing condition are only required for `a < t < b`. Nothing is assumed about the
derivatives at the start `t = a` beyond continuity of `u` and `v` there. -/
theorem comparison_open {u v u' v' : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu' : ∀ t ∈ Ioo a b, HasDerivWithinAt u (u' t) (Ici t) t)
    (hv : ContinuousOn v (Icc a b)) (hv' : ∀ t ∈ Ioo a b, HasDerivWithinAt v (v' t) (Ici t) t)
    (h0 : u a ≤ v a) (hcross : ∀ t ∈ Ioo a b, v t < u t → u' t ≤ v' t) :
    ∀ t ∈ Icc a b, u t ≤ v t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · exact h0
  -- For every η > 0, `u ≤ v + η` just after `a` by continuity; apply `comparison` from there.
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hab : a ∈ Icc a b := ⟨le_rfl, hat.le.trans ht.2⟩
  have hcont : ContinuousWithinAt (fun s => u s - v s) (Icc a b) a := (hu.sub hv) a hab
  have hlt : u a - v a < η := (sub_nonpos.mpr h0).trans_lt hη
  have hev : ∀ᶠ s in 𝓝[Icc a b] a, u s - v s < η := hcont.eventually (Iio_mem_nhds hlt)
  have hsub : Ioo a t ⊆ Icc a b := fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have : (𝓝[Ioo a t] a).NeBot := left_nhdsWithin_Ioo_neBot hat
  obtain ⟨c, hcη, hc⟩ :=
    ((hev.filter_mono (nhdsWithin_mono a hsub)).and self_mem_nhdsWithin).exists
  have hc1 : a < c := hc.1
  have hc2 : c < t := hc.2
  exact comparison (a := c) (b := b) (u := u) (v := fun s => v s + η) (u' := u') (v' := v')
    (hu.mono (Icc_subset_Icc_left hc1.le))
    (fun s hs => hu' s ⟨hc1.trans_le hs.1, hs.2⟩)
    ((hv.mono (Icc_subset_Icc_left hc1.le)).add continuousOn_const)
    (fun s hs => (hv' s ⟨hc1.trans_le hs.1, hs.2⟩).add_const η)
    (by linarith)
    (fun s hs hlt => hcross s ⟨hc1.trans_le hs.1, hs.2⟩ (by linarith))
    t ⟨hc2.le, ht.2⟩

end CreepLean
