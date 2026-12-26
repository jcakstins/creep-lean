module

public import Part7.Splitting

/-!
# Where two runs fail

If creep at one point unloads another, faster creep there protects the other point. A material
that creeps slowly at the first point then does more creep at the second than the run in which
everything creeps fast.

| Part | Content |
|---|---|
| D | two runs bound every material exactly when the structure splits as in `C1` |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

namespace Part7

section
variable {ι : Type*} [Fintype ι]

/-- A function whose right derivative is negative ends below where it starts. -/
theorem lt_of_deriv_right_neg {d d' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn d (Icc a b)) (hd : ∀ t ∈ Ico a b, HasDerivWithinAt d (d' t) (Ici t) t)
    (hneg : ∀ t ∈ Ico a b, d' t < 0) : d b < d a := by
  have hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc x b, d y ≤ d x := by
    intro x hx y hy
    exact image_le_of_deriv_right_le_deriv_boundary (B := fun _ => d x) (B' := fun _ => 0)
      (hc.mono (Icc_subset_Icc_left hx.1)) (fun t ht => hd t ⟨hx.1.trans ht.1, ht.2⟩) le_rfl
      continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
      (fun t ht => (hneg t ⟨hx.1.trans ht.1, ht.2⟩).le) hy
  have ha : a ∈ Ico a b := ⟨le_rfl, hab⟩
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1
    ((hd a ha).mono Ioi_subset_Ici_self)
  obtain ⟨t, hslope, ht⟩ :=
    ((hs.eventually_lt_const (hneg a ha)).and (Ioo_mem_nhdsGT hab)).exists
  have h1 : d t < d a := by
    rw [slope_def_field, div_lt_iff₀ (sub_pos.2 ht.1), zero_mul] at hslope
    linarith
  exact (hle t ⟨ht.1.le, ht.2.le⟩ b ⟨ht.2.le, le_rfl⟩).trans_lt h1

/-- **D1 (faster creep that unloads a point protects it).** Take two histories from the same
creep strain under the same load, with the same law `f`, increasing in stress, at point `i`. Let
their first creep rates differ at the one point `j`, in the sense that unloads `i`:
`G i j * (r' j 0 - r j 0) < 0`. Then just after loading the second history has less creep strain
at `i`. -/
theorem creepStrain_lt_of_unloads {G : ι → ι → ℝ} {a c c' r r' : ι → ℝ → ℝ} {f : ℝ → ℝ} {i j : ι}
    {T : ℝ} (hT : 0 < T) (h : IsHistory T c r) (h' : IsHistory T c' r')
    (h0 : ∀ k, c' k 0 = c k 0) (hf : StrictMono f)
    (hr : ∀ t ∈ Ico 0 T, r i t = f (stress G a c i t))
    (hr' : ∀ t ∈ Ico 0 T, r' i t = f (stress G a c' i t))
    (hk : ∀ k, k ≠ j → r' k 0 = r k 0) (hneg : G i j * (r' j 0 - r j 0) < 0) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, c' i t < c i t := by
  have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  -- the difference in stress at `i` starts at zero with a negative rate
  let D : ℝ → ℝ := fun t => ∑ k, G i k * (c' k t - c k t)
  have hD : ∀ t, stress G a c' i t - stress G a c i t = D t := by
    intro t
    simp only [D, stress]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hD0 : D 0 = 0 := by simp [D, h0]
  have hDd : HasDerivWithinAt D (G i j * (r' j 0 - r j 0)) (Ici 0) 0 := by
    have e : ∑ k, G i k * (r' k 0 - r k 0) = G i j * (r' j 0 - r j 0) := by
      refine Finset.sum_eq_single j (fun k _ hkj => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
      rw [hk k hkj, sub_self, mul_zero]
    rw [← e]
    exact HasDerivWithinAt.fun_sum fun k _ =>
      ((h'.rate k 0 h0T).sub (h.rate k 0 h0T)).const_mul _
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1
    (hDd.mono Ioi_subset_Ici_self)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hs.eventually_lt_const hneg)
  have hDneg : ∀ t ∈ Ioo 0 u, D t < 0 := by
    intro t ht
    have : slope D 0 t < 0 := hsub ht
    rw [slope_def_field, hD0, sub_zero, sub_zero, div_lt_iff₀ ht.1, zero_mul] at this
    exact this
  refine ⟨min u T, lt_min hu hT, fun t ht => ?_⟩
  have htu : t < u := ht.2.trans_le (min_le_left _ _)
  have htT : t < T := ht.2.trans_le (min_le_right _ _)
  have ht0 := ht.1
  have hrate : ∀ x ∈ Ioo 0 t, r' i x - r i x < 0 := by
    intro x hx
    have hxT : x ∈ Ico 0 T := ⟨hx.1.le, hx.2.trans htT⟩
    rw [hr x hxT, hr' x hxT, sub_neg]
    refine hf ?_
    have := hD x
    have := hDneg x ⟨hx.1, hx.2.trans htu⟩
    linarith
  have hcont : ContinuousOn (fun x => c' i x - c i x) (Icc 0 t) :=
    ((h'.cont i).sub (h.cont i)).mono (Icc_subset_Icc_right htT.le)
  have hder : ∀ x ∈ Ico 0 t,
      HasDerivWithinAt (fun x => c' i x - c i x) (r' i x - r i x) (Ici x) x := fun x hx =>
    (h'.rate i x ⟨hx.1, hx.2.trans htT⟩).sub (h.rate i x ⟨hx.1, hx.2.trans htT⟩)
  -- the difference in creep strain does not rise up to `t / 2`, and falls from there to `t`
  have h1 : c' i (t / 2) - c i (t / 2) ≤ 0 := by
    refine image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (B := fun _ => 0) (B' := fun _ => 0) hcont hder (by simp [h0]) continuousOn_const
      (fun x _ => hasDerivWithinAt_const _ _ _) (fun x hx => ?_) ⟨by linarith, by linarith⟩
    rcases hx.1.eq_or_lt with e | e
    · rw [← e, hr 0 h0T, hr' 0 h0T]
      have := hD 0
      rw [hD0, sub_eq_zero] at this
      rw [this, sub_self]
    · exact (hrate x ⟨e, hx.2⟩).le
  have h2 := lt_of_deriv_right_neg (d := fun x => c' i x - c i x) (a := t / 2) (b := t)
    (by linarith) (hcont.mono (Icc_subset_Icc_left (by linarith)))
    (fun x hx => hder x ⟨by linarith [hx.1], hx.2⟩)
    (fun x hx => hrate x ⟨by linarith [hx.1], hx.2⟩)
  linarith

/-- Creep laws that are continuously differentiable have a history, for some time, from any
constant load. -/
theorem exists_history (G : ι → ι → ℝ) (a κ : ι → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) :
    ∃ T > 0, ∃ c : ι → ℝ → ℝ, (∀ k, c k 0 = 0) ∧
      IsHistory T c fun k t => κ k * f (stress G (fun k _ => a k) c k t) := by
  let F : (ι → ℝ) → ι → ℝ := fun x k => κ k * f (a k + ∑ l, G k l * x l)
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_pi.2 fun k => contDiff_const.mul (hf.comp ?_)
    fun_prop
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    (hF.contDiffAt (x := 0)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hd : ∀ k, ∀ t ∈ Ioo (0 - ε) (0 + ε), HasDerivAt (fun t => α t k) (F (α t) k) t :=
    fun k t ht => hasDerivAt_pi.1 (hα t ht) k
  refine ⟨ε / 2, by positivity, fun k t => α t k, fun k => by simp [hα0], ⟨fun k => ?_, ?_⟩⟩
  · exact fun t ht =>
      (hd k t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  · exact fun k t ht => (hd k t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt

omit [Fintype ι] in
theorem IsHistory.mono {T T' : ℝ} {c r : ι → ℝ → ℝ} (h : IsHistory T c r) (hT : T' ≤ T) :
    IsHistory T' c r :=
  ⟨fun i => (h.cont i).mono (Icc_subset_Icc_right hT),
    fun i t ht => h.rate i t ⟨ht.1, ht.2.trans_le hT⟩⟩

/-- **D2 (a slower material that creeps more).** Let creep at `j` unload `i`, in the chosen
directions `si, sj = ±1`: `si * sj * G i j < 0`. Take any creep law `f`, increasing and smooth and
zero at zero stress, any factor `ρ > 1`, and any constant load that stresses `j` in its direction.
Compare two materials that follow `f` everywhere, except that the fast one creeps `ρ` times faster
at `j`. Then for some time after loading the *slow* one has more creep strain at `i`. -/
theorem exists_slow_above_fast [DecidableEq ι] {G : ι → ι → ℝ} {i j : ι} {si sj ρ : ℝ}
    {f : ℝ → ℝ} {a : ι → ℝ} (hsi : si = 1 ∨ si = -1) (hsj : sj = 1 ∨ sj = -1)
    (hG : si * sj * G i j < 0) (hij : i ≠ j) (hf : StrictMono f) (hf1 : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) (hρ : 1 < ρ) (ha : 0 < sj * a j) :
    ∃ T > 0, ∃ cS cF : ι → ℝ → ℝ, (∀ k, cS k 0 = 0) ∧ (∀ k, cF k 0 = 0) ∧
      IsHistory T cS (fun k t => f (stress G (fun k _ => a k) cS k t)) ∧
      IsHistory T cF (fun k t => (if k = j then ρ else 1) *
        f (stress G (fun k _ => a k) cF k t)) ∧
      (∀ t ∈ Ico 0 T, 0 < sj * stress G (fun k _ => a k) cS j t) ∧
      ∀ t ∈ Ioc 0 T, si * cF i t < si * cS i t := by
  obtain ⟨T₁, hT₁, cS, hS0, hS⟩ := exists_history G a (fun _ => 1) hf1
  obtain ⟨T₂, hT₂, cF, hF0, hF⟩ := exists_history G a (fun k => if k = j then ρ else 1) hf1
  simp only [one_mul] at hS
  set T := min T₁ T₂ with hTdef
  have hT : 0 < T := lt_min hT₁ hT₂
  have hS := hS.mono (min_le_left T₁ T₂)
  have hF := hF.mono (min_le_right T₁ T₂)
  have hst0 : ∀ c : ι → ℝ → ℝ, (∀ k, c k 0 = 0) → ∀ k, stress G (fun k _ => a k) c k 0 = a k :=
    fun c hc k => by simp [stress, hc]
  -- the first rates differ only at `j`, in the direction of `sj`
  have hfa : 0 < sj * f (a j) := by
    rcases hsj with e | e
    · rw [e, one_mul] at ha ⊢
      rw [← hf0]
      exact hf ha
    · rw [e] at ha ⊢
      have := hf (show a j < 0 by linarith)
      rw [hf0] at this
      linarith
  have hdiff : si * (G i j * (ρ * f (a j) - f (a j))) < 0 := by
    have hjj : sj * sj = 1 := by rcases hsj with e | e <;> rw [e] <;> norm_num
    have e : si * (G i j * (ρ * f (a j) - f (a j))) =
        si * sj * G i j * ((ρ - 1) * (sj * f (a j))) := by
      linear_combination (-(si * G i j * (ρ - 1) * f (a j))) * hjj
    rw [e]
    exact mul_neg_of_neg_of_pos hG (mul_pos (by linarith) hfa)
  obtain ⟨δ, hδ, hlt⟩ : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, si * cF i t < si * cS i t := by
    rcases hsi with e | e
    · obtain ⟨δ, hδ, h⟩ := creepStrain_lt_of_unloads (i := i) (j := j) hT hS hF
        (fun k => by rw [hS0, hF0]) hf (fun _ _ => rfl) (fun _ _ => by simp [hij])
        (fun k hk => by simp [hk, hst0 cS hS0, hst0 cF hF0])
        (by simpa [hst0 cS hS0, hst0 cF hF0, e] using hdiff)
      exact ⟨δ, hδ, fun t ht => by rw [e, one_mul, one_mul]; exact h t ht⟩
    · obtain ⟨δ, hδ, h⟩ := creepStrain_lt_of_unloads (i := i) (j := j) hT hF hS
        (fun k => by rw [hS0, hF0]) hf (fun _ _ => by simp [hij]) (fun _ _ => rfl)
        (fun k hk => by simp [hk, hst0 cS hS0, hst0 cF hF0]) (by
          simp only [hst0 cS hS0, hst0 cF hF0, ite_true]
          rw [e] at hdiff
          linarith)
      exact ⟨δ, hδ, fun t ht => by rw [e]; linarith [h t ht]⟩
  -- the stress at `j` keeps its direction for some time
  have hcont : ContinuousOn (fun t => sj * stress G (fun k _ => a k) cS j t) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.add
      (continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hS.cont k)))
  have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 < sj * stress G (fun k _ => a k) cS j t := by
    have h1 := hcont 0 ⟨le_rfl, hT.le⟩
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hT] at h1
    refine h1.eventually_const_lt ?_
    change 0 < sj * stress G (fun k _ => a k) cS j 0
    rwa [hst0 cS hS0]
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hu0 : (0 : ℝ) < u := hu
  refine ⟨min T (min (δ / 2) u), lt_min hT (lt_min (by linarith) hu0), cS, cF, hS0, hF0,
    hS.mono (min_le_left _ _), hF.mono (min_le_left _ _), fun t ht => ?_, fun t ht => ?_⟩
  · exact hsub ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  · refine hlt t ⟨ht.1, ?_⟩
    have := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith

/-- **Two runs bound every material** in a structure with the coupling `G`, the positive
direction at each point being `s i = ±1`. For every load history `a`, every slow curve `lo` and
fast curve `hi` that do not decrease with stress, and every material whose creep rate lies
between them at its own stress, the creep strain lies between those of the slow and the fast run.
Between means in the direction `s i`. -/
def TwoRunsBound (G : ι → ι → ℝ) (s : ι → ℝ) : Prop :=
  ∀ (T : ℝ) (a c cLo cHi r rLo rHi : ι → ℝ → ℝ) (lo hi : ι → ℝ → ℝ → ℝ),
    (∀ i, ∀ t ∈ Ico 0 T, Monotone (lo i t)) → (∀ i, ∀ t ∈ Ico 0 T, Monotone (hi i t)) →
    IsHistory T c r → IsHistory T cLo rLo → IsHistory T cHi rHi →
    (∀ i, c i 0 = 0) → (∀ i, cLo i 0 = 0) → (∀ i, cHi i 0 = 0) →
    (∀ i, ∀ t ∈ Ico 0 T, s i * r i t ∈
      Icc (s i * lo i t (stress G a c i t)) (s i * hi i t (stress G a c i t))) →
    (∀ i, ∀ t ∈ Ico 0 T, rLo i t = lo i t (stress G a cLo i t)) →
    (∀ i, ∀ t ∈ Ico 0 T, rHi i t = hi i t (stress G a cHi i t)) →
    ∀ i, ∀ t ∈ Icc 0 T, s i * c i t ∈ Icc (s i * cLo i t) (s i * cHi i t)

/-- The coupling of a structure with moduli `E` and redistribution matrix `R`: the stress is the
modulus times what the redistributed strain exceeds the creep strain by. -/
def couplingOf [DecidableEq ι] (E : ι → ℝ) (R : ι → ι → ℝ) (i j : ι) : ℝ :=
  E i * (R i j - if i = j then 1 else 0)

theorem div_le_div_iff_sign {s v x y : ℝ} (hs : s = 1 ∨ s = -1) (hv : 0 < s * v) :
    x / v ≤ y / v ↔ s * x ≤ s * y := by
  rcases hs with e | e
  · rw [e, one_mul] at hv
    rw [e, one_mul, one_mul, div_le_div_iff_of_pos_right hv]
  · rw [e] at hv
    rw [e, div_le_div_right_of_neg (by linarith)]
    constructor <;> intro h <;> linarith

variable [DecidableEq ι] {E W s : ι → ℝ} {R : ι → ι → ℝ}

/-- **D3 (the test).** Two runs bound every material exactly when, in the chosen directions, creep
at one point never unloads another. Only the elastic stiffness enters the test. -/
theorem twoRunsBound_iff (hE : ∀ i, 0 < E i) (hR : IsRedistribution W R)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    TwoRunsBound (couplingOf E R) s ↔ ∀ i j, i ≠ j → 0 ≤ s i * s j * R i j := by
  constructor
  · intro h i j hij
    by_contra hneg
    have hG : s i * s j * couplingOf E R i j < 0 := by
      have e : s i * s j * couplingOf E R i j = E i * (s i * s j * R i j) := by
        rw [couplingOf, ite_eq_right hij]
        ring
      rw [e]
      exact mul_neg_of_pos_of_neg (hE i) (not_le.1 hneg)
    have hjj : 0 < s j * s j := by rcases hs j with e | e <;> rw [e] <;> norm_num
    obtain ⟨T, hT, cS, cF, hS0, hF0, hS, hF, hdir, hlt⟩ :=
      exists_slow_above_fast (f := fun x => x) (a := fun _ => s j) (ρ := 2) (hs i) (hs j) hG hij
        (fun _ _ h => h) contDiff_id rfl (by norm_num) hjj
    have := h T (fun _ _ => s j) cS cS cF _ _ _ (fun _ _ x => x)
      (fun k _ x => (if k = j then 2 else 1) * x) (fun _ _ _ _ _ h => h)
      (fun k _ _ x y h => by dsimp only; split_ifs <;> linarith) hS hS hF hS0 hS0 hF0
      (fun k t ht => ⟨le_rfl, ?_⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl) i T ⟨hT.le, le_rfl⟩
    · exact absurd this.2 (not_le.2 (hlt T ⟨hT, le_rfl⟩))
    · split_ifs with hk
      · have := hdir t ht
        rw [hk]
        linarith
      · rw [one_mul]
  · intro hsR T a c cLo cHi r rLo rHi lo hi hlo hhi h hL hH h0 h0L h0H hband hrL hrH
    obtain ⟨g, b, hb, hg⟩ := splits_of_nonneg hR hs hsR
    have hss : ∀ i, 0 < s i * s i := fun i => by rcases hs i with e | e <;> rw [e] <;> norm_num
    -- the reference strain is the strain `b` of the group, or any strain where that is zero
    let v : ι → ℝ := fun i => if b i = 0 then s i else b i
    have hsv : ∀ i, 0 < s i * v i := by
      intro i
      by_cases h0 : b i = 0
      · simpa [v, h0] using hss i
      · have hsi : s i ≠ 0 := fun e => by simpa [e] using hss i
        simpa [v, h0] using lt_of_le_of_ne (hb i) (Ne.symm (mul_ne_zero hsi h0))
    have hv : ∀ i, v i ≠ 0 := fun i e => by simpa [e] using hsv i
    have hRv : ∀ i j, R i j * v j = R i j * b j := by
      intro i j
      by_cases h0 : b j = 0
      · have : R i j = 0 := by
          by_cases e : g i = g j
          · rw [(hg i j).1 e, h0, mul_zero, mul_zero]
          · exact (hg i j).2 e
        rw [this, zero_mul, zero_mul]
      · simp [v, h0]
    have hRb : ∀ i, ∑ j, R i j * b j = b i := by
      intro i
      by_cases h0 : b i = 0
      · rw [h0]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases e : g i = g j
        · rw [(hg i j).1 e, h0, zero_mul, zero_mul]
        · rw [(hg i j).2 e, zero_mul]
      · have e1 : (∑ j, R i j * b j) * (W i * b i) = b i * (W i * b i) := by
          rw [← (hg i i).1 rfl, ← hR.idem i i, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases e : g i = g k
          · rw [(hg k i).1 e.symm]
            ring
          · rw [(hg i k).2 e, zero_mul, zero_mul, zero_mul]
        exact mul_right_cancel₀ (mul_ne_zero (hR.pos i).ne' h0) e1
    have hG : ∀ i j, i ≠ j → 0 ≤ couplingOf E R i j * v j / v i := by
      intro i j hij
      rw [couplingOf, ite_eq_right hij, sub_zero, mul_assoc, hRv]
      by_cases e : g i = g j
      · by_cases h0 : b i = 0
        · rw [(hg i j).1 e, h0]
          simp
        · have e2 : E i * (R i j * b j) / v i = E i * (W j * b j ^ 2) := by
            have hvi : v i = b i := by simp [v, h0]
            rw [(hg i j).1 e, hvi]
            field_simp
          rw [e2]
          exact mul_nonneg (hE i).le (mul_nonneg (hR.pos j).le (sq_nonneg _))
      · rw [(hg i j).2 e]
        simp
    have hGv : ∀ i, (∑ j, couplingOf E R i j * v j) / v i ≤ 0 := by
      intro i
      have e : ∑ j, couplingOf E R i j * v j = E i * (b i - v i) := by
        have : ∀ j, couplingOf E R i j * v j =
            E i * (R i j * b j) - E i * (if i = j then v j else 0) := by
          intro j
          rw [← hRv i j, couplingOf]
          split_ifs <;> ring
        simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hRb, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
        ring
      rw [e]
      by_cases h0 : b i = 0
      · have hvi : v i = s i := by simp [v, h0]
        have hsi := hv i
        rw [hvi] at hsi ⊢
        rw [h0, zero_sub, mul_neg, neg_div, mul_div_assoc, div_self hsi, mul_one]
        linarith [hE i]
      · simp [v, h0]
    have hiff := fun i x y => div_le_div_iff_sign (x := x) (y := y) (hs i) (hsv i)
    intro i t ht
    refine ⟨(hiff i _ _).1 ?_, (hiff i _ _).1 ?_⟩
    · exact ratio_le (f := lo) (a := a) hv hG hGv hlo hL h
        (fun i t ht => by rw [hrL i t ht]) (fun i t ht => (hiff i _ _).2 (hband i t ht).1)
        (fun i => by rw [h0L, h0]) i t ht
    · exact ratio_le (f := hi) (a := a) hv hG hGv hhi h hH
        (fun i t ht => (hiff i _ _).2 (hband i t ht).2) (fun i t ht => by rw [hrH i t ht])
        (fun i => by rw [h0H, h0]) i t ht

/-- **D4 (two runs suffice only for structures with one displacement).** Positive directions can
be chosen so that two runs bound every material, whatever the load, exactly when the structure is
a set of independent structures with one displacement each. -/
theorem exists_twoRunsBound_iff_splits (hE : ∀ i, 0 < E i) (hR : IsRedistribution W R) :
    (∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ TwoRunsBound (couplingOf E R) s) ↔
      ∃ (g : ι → Set ι) (b : ι → ℝ),
        ∀ i j, (g i = g j → R i j = b i * (W j * b j)) ∧ (g i ≠ g j → R i j = 0) := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨g, b, -, hg⟩ := splits_of_nonneg hR hs ((twoRunsBound_iff hE hR hs).1 h)
    exact ⟨g, b, hg⟩
  · rintro ⟨g, b, hg⟩
    have hs : ∀ i, (if 0 ≤ b i then (1 : ℝ) else -1) = 1 ∨ (if 0 ≤ b i then (1 : ℝ) else -1) = -1 :=
      fun i => by split_ifs <;> simp
    refine ⟨fun i => if 0 ≤ b i then 1 else -1, hs, (twoRunsBound_iff hE hR hs).2 fun i j _ => ?_⟩
    have habs : ∀ i, (if 0 ≤ b i then (1 : ℝ) else -1) * b i = |b i| := by
      intro i
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [abs_of_neg (not_le.1 h0)]
        ring
    by_cases e : g i = g j
    · have e2 : (if 0 ≤ b i then (1 : ℝ) else -1) * (if 0 ≤ b j then (1 : ℝ) else -1) * R i j =
          |b i| * (W j * |b j|) := by
        rw [(hg i j).1 e, ← habs i, ← habs j]
        ring
      rw [e2]
      have := hR.pos j
      positivity
    · rw [(hg i j).2 e, mul_zero]

end

end Part7
