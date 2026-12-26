module

public import Part7.Comparison

/-!
# A continuous wall

The two runs of `A2`, for a structure with one displacement whose points fill a continuum: the
wall of a tube, the depth of a beam, the radius of a shaft. No mesh is involved.

| Part | Content |
|---|---|
| G | two runs bound every material at every point of a continuous body with one displacement |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part7

/-- **A function that cannot rise at its own record.** Let `g` be continuous on `[0, T]` and start
at or below zero. If its right derivative is not positive whenever `g` is positive and at least as
large as at every earlier instant, then `g` is never positive. -/
theorem nonpos_of_record_nonincreasing {g g' : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (g' t) (Ici t) t) (h0 : g 0 ≤ 0)
    (hrec : ∀ t ∈ Ico 0 T, 0 < g t → (∀ u ∈ Icc 0 t, g u ≤ g t) → g' t ≤ 0) :
    ∀ t ∈ Icc 0 T, g t ≤ 0 := by
  -- for every `δ > 0` the function stays below the rising fence `δ * (1 + t)`
  have key : ∀ δ > 0, ∀ t ∈ Icc 0 T, g t ≤ δ * (1 + t) := by
    intro δ hδ t ht
    let s : Set ℝ := {x | ∀ u ∈ Icc 0 x, g u ≤ δ * (1 + u)}
    have hT : 0 ≤ T := ht.1.trans ht.2
    have hclosed : IsClosed (s ∩ Icc 0 T) := by
      refine isClosed_of_closure_subset fun x hx => ?_
      have hxT : x ∈ Icc 0 T := closure_minimal inter_subset_right isClosed_Icc hx
      refine ⟨fun u hu => ?_, hxT⟩
      rcases hu.2.lt_or_eq with hlt | rfl
      · obtain ⟨y, hy, hys⟩ := mem_closure_iff_nhds.1 hx (Ioi u) (Ioi_mem_nhds hlt)
        exact hys.1 u ⟨hu.1, le_of_lt hy⟩
      · -- at the end point itself, by continuity
        have hcl : IsClosed {y | y ∈ Icc 0 T ∧ g y ≤ δ * (1 + y)} :=
          isClosed_Icc.isClosed_le hc (by fun_prop)
        have hsubset : s ∩ Icc 0 T ⊆ {y | y ∈ Icc 0 T ∧ g y ≤ δ * (1 + y)} :=
          fun y hy => ⟨hy.2, hy.1 y ⟨hy.2.1, le_rfl⟩⟩
        exact (closure_minimal hsubset hcl hx).2
    have hsub : Icc 0 T ⊆ s := by
      refine hclosed.Icc_subset_of_forall_exists_gt (fun u hu => ?_) ?_
      · have : u = 0 := le_antisymm hu.2 hu.1
        rw [this]
        linarith
      rintro x ⟨hxs, hx⟩ y hy
      have hev : ∀ᶠ z in 𝓝[>] x, g z < δ * (1 + z) := by
        rcases (hxs x ⟨hx.1, le_rfl⟩).lt_or_eq with hlt | heq
        · have h1 : ContinuousWithinAt (fun z => δ * (1 + z) - g z) (Ioc x T) x :=
            (((by fun_prop : Continuous fun z => δ * (1 + z)).continuousOn.sub hc)
              x ⟨hx.1, hx.2.le⟩).mono fun z hz => ⟨hx.1.trans hz.1.le, hz.2⟩
          have h2 := h1.eventually (Ioi_mem_nhds (sub_pos.2 hlt))
          rw [nhdsWithin_Ioc_eq_nhdsGT hx.2] at h2
          exact h2.mono fun z hz => sub_pos.1 hz
        · have hpos : 0 < g x := by
            rw [heq]
            exact mul_pos hδ (by linarith [hx.1])
          have hle := hrec x hx hpos fun u hu =>
            (hxs u hu).trans (by rw [heq]; nlinarith [hu.2])
          have hder : HasDerivWithinAt (fun z => δ * (1 + z) - g z) (δ - g' x) (Ioi x) x := by
            have h1 : HasDerivAt (fun z => δ * (1 + z)) δ x := by
              simpa using ((hasDerivAt_id x).const_add 1).const_mul δ
            exact (h1.hasDerivWithinAt.sub (hd x hx)).Ioi_of_Ici
          have hs := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hder
          filter_upwards [hs.eventually (Ioi_mem_nhds (by linarith : 0 < δ - g' x)),
            self_mem_nhdsWithin] with z hz hzx
          have h1 : 0 < slope (fun z => δ * (1 + z) - g z) x z := hz
          rw [slope_def_field, heq, sub_self, sub_zero] at h1
          have h2 := (div_pos_iff_of_pos_right (sub_pos.2 hzx)).1 h1
          linarith
      obtain ⟨u, hu, hsubu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
      have hm : x < min (min u y) T := lt_min (lt_min hu hy) hx.2
      refine ⟨(x + min (min u y) T) / 2, fun v hv => ?_, by linarith, ?_⟩
      · rcases le_or_gt v x with hvx | hvx
        · exact hxs v ⟨hv.1, hvx⟩
        · refine (hsubu ⟨hvx, ?_⟩ : g v < δ * (1 + v)).le
          have := (min_le_left (min u y) T).trans (min_le_left u y)
          linarith [hv.2]
      · have := (min_le_left (min u y) T).trans (min_le_right u y)
        linarith
    exact hsub ht t ⟨ht.1, le_rfl⟩
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : 0 < 1 + t := by linarith [ht.1]
  have := key (ε / (1 + t)) (div_pos hε h1) t ht
  rwa [div_mul_cancel₀ _ h1.ne', ← zero_add ε] at this

/-- **A continuous body with one displacement `w`.** The points `x` fill the body, with the measure
`μ`. Point `x` has modulus `E x`, weight `φ x` and strain `b x * w`; `Q` is the load that does work
on `w` and `m` a mismatch strain. It is `IsOneParameter` with an integral in place of the sum. -/
structure IsOneParameterBody {X : Type*} [MeasurableSpace X] (μ : Measure X) (E φ b : X → ℝ)
    (Q : ℝ → ℝ) (m : X → ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ) (σ c : X → ℝ → ℝ) : Prop where
  integrable : ∀ t ∈ Icc 0 T, Integrable (fun x => φ x * b x * σ x t) μ
  equil : ∀ t ∈ Icc 0 T, ∫ x, φ x * b x * σ x t ∂μ = Q t
  compat : ∀ x, ∀ t ∈ Icc 0 T, σ x t / E x + c x t + m x t = b x * w t

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : ℝ} {E φ b M : X → ℝ}
  {Q w w' : ℝ → ℝ} {m c c' r r' σ σ' : X → ℝ → ℝ}

/-- **G1 (two histories of a continuous body, compared).** Let `f` be creep laws that do not
decrease with stress. If the first history creeps no faster than `f` allows at its own stress, and
the second no slower, under the same load and mismatch strain, then at every point and instant the
first has no more creep strain, and no more displacement. `M` bounds the difference of the two
creep rates at each point and has a finite weighted integral. No mesh is involved. -/
theorem body_creepStrain_le {f : X → ℝ → ℝ → ℝ}
    (hE : ∀ x, 0 < E x) (hφ : ∀ x, 0 ≤ φ x) (hb : ∀ x, 0 ≤ b x)
    (hK : Integrable (fun x => φ x * b x ^ 2 * E x) μ)
    (hKpos : 0 < ∫ x, φ x * b x ^ 2 * E x ∂μ)
    (hf : ∀ x, ∀ t ∈ Ico 0 T, Monotone (f x t))
    (s : IsOneParameterBody μ E φ b Q m T w σ c) (s' : IsOneParameterBody μ E φ b Q m T w' σ' c')
    (h : IsHistory T c r) (h' : IsHistory T c' r')
    (hr : ∀ x, ∀ t ∈ Ico 0 T, r x t ≤ f x t (σ x t))
    (hr' : ∀ x, ∀ t ∈ Ico 0 T, f x t (σ' x t) ≤ r' x t)
    (hM : ∀ x, ∀ t ∈ Ico 0 T, |r x t - r' x t| ≤ M x)
    (hMi : Integrable (fun x => φ x * b x * E x * M x) μ) (h0 : ∀ x, c x 0 ≤ c' x 0) :
    (∀ x, ∀ t ∈ Icc 0 T, c x t ≤ c' x t) ∧ ∀ t ∈ Icc 0 T, w t ≤ w' t := by
  -- the lead in creep strain `d`, in displacement `D`, and the elastic law for both
  let d : X → ℝ → ℝ := fun x t => c x t - c' x t
  let D : ℝ → ℝ := fun t => w t - w' t
  set K := ∫ x, φ x * b x ^ 2 * E x ∂μ with hKdef
  have hstress : ∀ x, ∀ t ∈ Icc 0 T, σ x t - σ' x t = E x * (b x * D t - d x t) := by
    intro x t ht
    have e1 := s.compat x t ht
    have e2 := s'.compat x t ht
    have := (hE x).ne'
    have e3 : σ x t / E x - σ' x t / E x = b x * D t - d x t := by
      simp only [D, d]
      linear_combination e1 - e2
    rw [← e3]
    field_simp
  have hdd : ∀ x, ∀ t ∈ Ico 0 T, HasDerivWithinAt (d x) (r x t - r' x t) (Ici t) t :=
    fun x t ht => (h.rate x t ht).sub (h'.rate x t ht)
  have hdc : ∀ x, ContinuousOn (d x) (Icc 0 T) := fun x => (h.cont x).sub (h'.cont x)
  -- where the lead in creep strain is at least its share of `D`, it does not grow
  have hrate : ∀ x, ∀ t ∈ Ico 0 T, b x * D t ≤ d x t → r x t - r' x t ≤ 0 := by
    intro x t ht hle
    have h1 : σ x t ≤ σ' x t := by
      have := hstress x t (Ico_subset_Icc_self ht)
      have h2 : E x * (b x * D t - d x t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hE x).le (by linarith)
      linarith
    linarith [hr x t ht, hr' x t ht, hf x t ht h1]
  -- `K * D` is the weighted mean of the lead in creep strain
  have hint : ∀ t ∈ Icc 0 T, Integrable (fun x => φ x * b x * E x * d x t) μ := by
    intro t ht
    have h1 := ((hK.mul_const (D t)).sub ((s.integrable t ht).sub (s'.integrable t ht)))
    refine h1.congr (Eventually.of_forall fun x => ?_)
    have := hstress x t ht
    simp only [Pi.sub_apply]
    linear_combination (-(φ x * b x)) * this
  have hmean : ∀ t ∈ Icc 0 T, D t = (∫ x, φ x * b x * E x * d x t ∂μ) / K := by
    intro t ht
    rw [eq_div_iff hKpos.ne']
    have h1 : ∫ x, (φ x * b x * σ x t - φ x * b x * σ' x t) ∂μ = 0 := by
      rw [integral_sub (s.integrable t ht) (s'.integrable t ht), s.equil t ht, s'.equil t ht,
        sub_self]
    have h2 : ∫ x, (φ x * b x ^ 2 * E x * D t - φ x * b x * E x * d x t) ∂μ = 0 := by
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have := hstress x t ht
      simp only
      linear_combination (-(φ x * b x)) * this
    rw [integral_sub (hK.mul_const _) (hint t ht), integral_mul_const, sub_eq_zero] at h2
    rw [mul_comm]
    exact h2
  -- each difference is Lipschitz in time, with the constant `M x`
  have hlip : ∀ x, ∀ u ∈ Icc 0 T, ∀ t ∈ Icc u T, |d x t - d x u| ≤ M x * (t - u) := by
    intro x u hu t ht
    exact norm_image_sub_le_of_norm_deriv_right_le_segment
      ((hdc x).mono (Icc_subset_Icc_left hu.1)) (fun z hz => hdd x z ⟨hu.1.trans hz.1, hz.2⟩)
      (fun z hz => hM x z ⟨hu.1.trans hz.1, hz.2⟩) t ht
  have hw : ∀ x, 0 ≤ φ x * b x * E x := fun x => mul_nonneg (mul_nonneg (hφ x) (hb x)) (hE x).le
  have hDlip : ∀ u ∈ Icc 0 T, ∀ t ∈ Icc u T,
      |D t - D u| ≤ (∫ x, φ x * b x * E x * M x ∂μ) / K * (t - u) := by
    intro u hu t ht
    have ht' : t ∈ Icc 0 T := ⟨hu.1.trans ht.1, ht.2⟩
    rw [hmean t ht', hmean u hu, ← sub_div, ← integral_sub (hint t ht') (hint u hu), abs_div,
      abs_of_pos hKpos, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hKpos.le
    rw [← integral_mul_const, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hMi.mul_const (t - u)) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hw x), mul_assoc (φ x * b x * E x)]
    exact mul_le_mul_of_nonneg_left (hlip x u hu t ht) (hw x)
  have hDc : ContinuousOn D (Icc 0 T) := by
    set C := (∫ x, φ x * b x * E x * M x ∂μ) / K
    refine LipschitzOnWith.continuousOn (K := Real.toNNReal C) ?_
    refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
    have hC : ∀ p ∈ Icc 0 T, ∀ q ∈ Icc p T, |D q - D p| ≤ (Real.toNNReal C : ℝ) * (q - p) :=
      fun p hp q hq => (hDlip p hp q hq).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (sub_nonneg.2 hq.1))
    rcases le_total u t with hut | hut
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hut)]
      exact hC u hu t ⟨hut, ht.2⟩
    · rw [dist_comm, dist_comm t u, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hut)]
      exact hC t ht u ⟨hut, hu.2⟩
  have hDd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt D ((∫ x, φ x * b x * E x * (r x t - r' x t) ∂μ) / K) (Ici t) t := by
    intro t ht
    have htI := Ico_subset_Icc_self ht
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have hev : ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t T := Ioc_mem_nhdsGT ht.2
    have h1 : Tendsto (fun u => ∫ x, φ x * b x * E x * slope (d x) t u ∂μ) (𝓝[>] t)
        (𝓝 (∫ x, φ x * b x * E x * (r x t - r' x t) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => φ x * b x * E x * M x)
        (hev.mono fun u hu => ?_) (hev.mono fun u hu => Eventually.of_forall fun x => ?_) hMi
        (Eventually.of_forall fun x => ?_)
      · have hu' : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
        refine (((hint u hu').sub (hint t htI)).const_mul (u - t)⁻¹).aestronglyMeasurable.congr
          (Eventually.of_forall fun x => ?_)
        simp only [Pi.sub_apply, slope_def_field]
        ring
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
        refine mul_le_mul_of_nonneg_left ?_ (hw x)
        rw [slope_def_field, abs_div, abs_of_pos (sub_pos.2 hu.1), div_le_iff₀ (sub_pos.2 hu.1)]
        exact hlip x t htI u ⟨hu.1.le, hu.2⟩
      · exact ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
          (hdd x t ht).Ioi_of_Ici).const_mul _
    refine (h1.div_const K).congr' (hev.mono fun u hu => ?_)
    have hu' : u ∈ Icc 0 T := ⟨ht.1.trans hu.1.le, hu.2⟩
    rw [slope_def_field, hmean u hu', hmean t htI, ← sub_div,
      ← integral_sub (hint u hu') (hint t htI), div_right_comm]
    congr 1
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [slope_def_field]
    ring
  -- below a level that `b x * D` has not passed, no lead in creep strain passes it either
  have hlevel : ∀ x, ∀ t ∈ Icc 0 T, ∀ L, 0 ≤ L → (∀ u ∈ Icc 0 t, b x * D u ≤ L) → d x t ≤ L := by
    intro x t ht L hL hDL
    refine family_le_of_max_nonincreasing (ι := Unit) (h := fun _ => d x)
      (h' := fun _ t => r x t - r' x t) (a := 0) (b := t) (M := L)
      (fun _ => (hdc x).mono (Icc_subset_Icc_right ht.2))
      (fun _ u hu => hdd x u ⟨hu.1, hu.2.trans_le ht.2⟩) (fun _ => ?_)
      (fun u hu _ _ hgt => hrate x u ⟨hu.1, hu.2.trans_le ht.2⟩
        ((hDL u (Ico_subset_Icc_self hu)).trans hgt.le)) () t ⟨ht.1, le_rfl⟩
    have := h0 x
    simp only [d]
    linarith
  -- so the displacement cannot lead
  have hDneg : ∀ t ∈ Icc 0 T, D t ≤ 0 := by
    intro z hz
    refine nonpos_of_record_nonincreasing hDc hDd ?_ (fun t ht hpos hrec => ?_) z hz
    · rw [hmean 0 ⟨le_rfl, hz.1.trans hz.2⟩]
      refine div_nonpos_of_nonpos_of_nonneg (integral_nonpos fun x => ?_) hKpos.le
      have := h0 x
      exact mul_nonpos_of_nonneg_of_nonpos (hw x) (by simp only [d]; linarith)
    have htI := Ico_subset_Icc_self ht
    -- at a record of `D` every lead equals its share of `D`, almost everywhere
    have hle : ∀ x, d x t ≤ b x * D t := fun x =>
      hlevel x t htI _ (mul_nonneg (hb x) hpos.le)
        fun u hu => mul_le_mul_of_nonneg_left (hrec u hu) (hb x)
    have hzero : ∫ x, (φ x * b x ^ 2 * E x * D t - φ x * b x * E x * d x t) ∂μ = 0 := by
      rw [integral_sub (hK.mul_const _) (hint t htI), integral_mul_const, hmean t htI,
        mul_div_cancel₀ _ hKpos.ne', sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x => by
        have := mul_nonneg (hw x) (sub_nonneg.2 (hle x))
        simp only [Pi.zero_apply, Pi.sub_apply]
        linarith) ((hK.mul_const _).sub (hint t htI))).1 hzero
    refine div_nonpos_of_nonpos_of_nonneg (integral_nonpos_of_ae ?_) hKpos.le
    filter_upwards [hae] with x hx
    simp only [Pi.zero_apply, Pi.sub_apply] at hx ⊢
    rcases (hw x).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul]
    · refine mul_nonpos_of_nonneg_of_nonpos h1.le (hrate x t ht ?_)
      have h2 : φ x * b x * E x * (b x * D t - d x t) = 0 := by linarith
      linarith [(mul_eq_zero.1 h2).resolve_left h1.ne']
  refine ⟨fun x t ht => ?_, fun t ht => sub_nonpos.1 (hDneg t ht)⟩
  have := hlevel x t ht 0 le_rfl fun u hu =>
    mul_nonpos_of_nonneg_of_nonpos (hb x) (hDneg u ⟨hu.1, hu.2.trans ht.2⟩)
  simp only [d] at this
  linarith

/-- **G2 (two runs bound every material in a continuous body).** In a continuous body with one
displacement, let the creep rate at each point lie between a slow curve `lo` and a fast curve `hi`,
neither of which decreases with stress. The load and the mismatch strains may vary with time. Then
the creep strain at every point, and the displacement, lie between those of the slow run and the
fast run at every instant. -/
theorem body_mem_two_runs {lo hi : X → ℝ → ℝ → ℝ} {wLo wHi : ℝ → ℝ}
    {σLo σHi cLo cHi rLo rHi : X → ℝ → ℝ}
    (hE : ∀ x, 0 < E x) (hφ : ∀ x, 0 ≤ φ x) (hb : ∀ x, 0 ≤ b x)
    (hK : Integrable (fun x => φ x * b x ^ 2 * E x) μ)
    (hKpos : 0 < ∫ x, φ x * b x ^ 2 * E x ∂μ)
    (hlo : ∀ x, ∀ t ∈ Ico 0 T, Monotone (lo x t)) (hhi : ∀ x, ∀ t ∈ Ico 0 T, Monotone (hi x t))
    (s : IsOneParameterBody μ E φ b Q m T w σ c)
    (sL : IsOneParameterBody μ E φ b Q m T wLo σLo cLo)
    (sH : IsOneParameterBody μ E φ b Q m T wHi σHi cHi)
    (h : IsHistory T c r) (hL : IsHistory T cLo rLo) (hH : IsHistory T cHi rHi)
    (hband : ∀ x, ∀ t ∈ Ico 0 T, r x t ∈ Icc (lo x t (σ x t)) (hi x t (σ x t)))
    (hrL : ∀ x, ∀ t ∈ Ico 0 T, rLo x t = lo x t (σLo x t))
    (hrH : ∀ x, ∀ t ∈ Ico 0 T, rHi x t = hi x t (σHi x t))
    (hML : ∀ x, ∀ t ∈ Ico 0 T, |rLo x t - r x t| ≤ M x)
    (hMH : ∀ x, ∀ t ∈ Ico 0 T, |r x t - rHi x t| ≤ M x)
    (hMi : Integrable (fun x => φ x * b x * E x * M x) μ)
    (h0L : ∀ x, cLo x 0 = c x 0) (h0H : ∀ x, cHi x 0 = c x 0) :
    (∀ x, ∀ t ∈ Icc 0 T, c x t ∈ Icc (cLo x t) (cHi x t)) ∧
      ∀ t ∈ Icc 0 T, w t ∈ Icc (wLo t) (wHi t) := by
  have hlow := body_creepStrain_le hE hφ hb hK hKpos hlo sL s hL h
    (fun x t ht => (hrL x t ht).le) (fun x t ht => (hband x t ht).1) hML hMi fun x => (h0L x).le
  have hhigh := body_creepStrain_le hE hφ hb hK hKpos hhi s sH h hH
    (fun x t ht => (hband x t ht).2) (fun x t ht => (hrH x t ht).ge) hMH hMi fun x => (h0H x).ge
  exact ⟨fun x t ht => ⟨hlow.1 x t ht, hhigh.1 x t ht⟩,
    fun t ht => ⟨hlow.2 t ht, hhigh.2 t ht⟩⟩

end

end Part7
