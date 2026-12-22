module

public import Part1.HardeningLimits

/-!
# Topic 1, Part G (continued) — primary and secondary creep in one law

The creep law of the numerical study is not separable. Its rate is the larger of a primary rate
that falls with creep strain and a secondary rate that does not:

    F σ e = max (A·σⁿ/e^m) (B·σ^k).

`G11` and `G11a` cover it: without primary load, creep rate and damage are non-decreasing in `Z`
when the primary exponent is at least the secondary one, `n ≥ k`.

The proof follows the reciprocal of the primary rate, `p = e^m·σ^(−n)/A`. On the way down the
larger-`Z` dwell can fall behind only if its own rate is below `1/p` of the other dwell, and then
`p` of the other dwell grows at least as fast as either reciprocal of its own.
-/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Part1

/-- The larger of a primary rate `A·σⁿ/e^m` and a secondary rate `B·σ^k`. -/
noncomputable def twoStageRate (A n m B k s e : ℝ) : ℝ :=
  max (norton A n s / e ^ m) (norton B k s)

/-- The reciprocal of the rate `A·sⁿ/e^m`. -/
noncomputable def slowness (A n m s e : ℝ) : ℝ := e ^ m * s ^ (-n) / A

theorem slowness_pos {A n m s e : ℝ} (hA : 0 < A) (hs : 0 < s) (he : 0 < e) :
    0 < slowness A n m s e :=
  div_pos (mul_pos (Real.rpow_pos_of_pos he m) (Real.rpow_pos_of_pos hs (-n))) hA

theorem twoStageRate_eq {A n m B k s e : ℝ} (hs : 0 < s) (he : 0 < e) :
    twoStageRate A n m B k s e = max (1 / slowness A n m s e) (1 / slowness B k 0 s e) := by
  unfold twoStageRate slowness
  have h1 := Real.rpow_pos_of_pos hs n
  have h2 := Real.rpow_pos_of_pos hs k
  have h3 := Real.rpow_pos_of_pos he m
  rw [norton_of_nonneg hs.le, norton_of_nonneg hs.le, Real.rpow_neg hs.le, Real.rpow_neg hs.le,
    Real.rpow_zero]
  congr 1 <;> field_simp

/-- The right derivative of the smaller of two functions. -/
theorem hasDerivWithinAt_min {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t) t) (hg : HasDerivWithinAt g g' (Ici t) t) :
    HasDerivWithinAt (fun x => min (f x) (g x))
      (if f t < g t then f' else if g t < f t then g' else min f' g') (Ici t) t := by
  have hcf := hf.continuousWithinAt
  have hcg := hg.continuousWithinAt
  split_ifs with h h'
  · refine hf.congr_of_eventuallyEq ?_ (min_eq_left h.le)
    filter_upwards [hcf.eventually_lt hcg h] with x hx
    exact min_eq_left hx.le
  · refine hg.congr_of_eventuallyEq ?_ (min_eq_right h'.le)
    filter_upwards [hcg.eventually_lt hcf h'] with x hx
    exact min_eq_right hx.le
  · have heq : f t = g t := le_antisymm (not_lt.mp h') (not_lt.mp h)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hf hg ⊢
    refine (hf.min hg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx1 : t < x := lt_of_le_of_ne hx.1 (Ne.symm hx.2)
    have hx0 : 0 ≤ (x - t)⁻¹ := (inv_pos.mpr (sub_pos.mpr hx1)).le
    simp only [slope_def_field, div_eq_inv_mul]
    rw [heq, min_self, ← mul_min_of_nonneg _ _ hx0, min_sub_sub_right]

/-- The right derivative of `slowness` along a dwell with the creep rate `r`. -/
theorem slowness_hasDerivWithinAt {A n m g σ₀ ε₀ r t : ℝ} {ε : ℝ → ℝ}
    (hd : HasDerivWithinAt ε r (Ici t) t) (hs : 0 < σ₀ - g * ε t) (he : 0 < ε₀ + ε t) :
    HasDerivWithinAt (fun t => slowness A n m (σ₀ - g * ε t) (ε₀ + ε t))
      (r * slowness A n m (σ₀ - g * ε t) (ε₀ + ε t) *
        (m / (ε₀ + ε t) + g * (n / (σ₀ - g * ε t)))) (Ici t) t := by
  have h1 := (hd.const_add ε₀).rpow_const (p := m) (Or.inl he.ne')
  have h2 := ((hd.const_mul g).const_sub σ₀).rpow_const (p := -n) (Or.inl hs.ne')
  refine ((h1.mul h2).div_const A).congr_deriv ?_
  unfold slowness
  rw [Real.rpow_sub_one he.ne', Real.rpow_sub_one hs.ne']
  field_simp

section

variable {E Z₁ Z₂ σ₀ ε₀ T A n m B k : ℝ} {ε₁ ε₂ : ℝ → ℝ}

/-- What `G0` to `G2` ask of the law, and that the stress stays positive. -/
theorem twoStage_basics (hε₀ : 0 ≤ ε₀) (hA : 0 < A) (hB : 0 < B) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : 0 ≤ m) :
    (∀ e, ε₀ < e → Monotone fun s => twoStageRate A n m B k s e) ∧
    (∀ e, ε₀ < e → twoStageRate A n m B k 0 e = 0) ∧
    (∀ s, 0 ≤ s → AntitoneOn (twoStageRate A n m B k s) (Ioi ε₀)) ∧
    ∀ {Z : ℝ} {ε : ℝ → ℝ}, 0 < E → 0 < Z → 0 < σ₀ →
      IsSHDwell E Z (twoStageRate A n m B k) σ₀ ε₀ T ε →
      ∀ t ∈ Icc 0 T, 0 < σ₀ - E / Z * ε t := by
  have hpA := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hpB := norton_properties (A := B) (n := k) hB.le (by linarith)
  have hem : ∀ e, ε₀ < e → 0 < e ^ m := fun e he => Real.rpow_pos_of_pos (hε₀.trans_lt he) m
  have hF : ∀ e, ε₀ < e → Monotone fun s => twoStageRate A n m B k s e := fun e he x y hxy =>
    max_le_max (div_le_div_of_nonneg_right (hpA.1 hxy) (hem e he).le) (hpB.1 hxy)
  have hF0 : ∀ e, ε₀ < e → twoStageRate A n m B k 0 e = 0 := fun e _ => by
    simp [twoStageRate, hpA.2.2, hpB.2.2]
  refine ⟨hF, hF0, ?_, ?_⟩
  · intro s hs x hx y hy hxy
    refine max_le_max (div_le_div_of_nonneg_left ?_ (hem x hx)
      (Real.rpow_le_rpow (hε₀.trans_lt hx).le hxy hm)) le_rfl
    rw [← hpA.2.2]
    exact hpA.1 hs
  · intro Z ε hE hZ hσ₀ h
    -- the rate is at most `L·s` over `e^m/(1 + e^m)`
    have hpow : ∀ q : ℝ, 1 ≤ q → ∀ s ∈ Icc 0 σ₀, s ^ q ≤ σ₀ ^ (q - 1) * s := by
      intro q hq s hs
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      · have h1 : s ^ q = s ^ (q - 1) * s := by
          rw [Real.rpow_sub_one h0.ne']
          field_simp
        rw [h1]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le hs.2 (by linarith)) h0.le
    have hσA := Real.rpow_pos_of_pos hσ₀ (n - 1)
    have hσB := Real.rpow_pos_of_pos hσ₀ (k - 1)
    refine sh_stress_pos_of_le (L := A * σ₀ ^ (n - 1) + B * σ₀ ^ (k - 1))
      (c := fun e => e ^ m / (1 + e ^ m)) hE hZ hσ₀ hF hF0 (by positivity) ?_ ?_ ?_ h
    · intro s hs e he
      have hy := hem e he
      have hA' := mul_le_mul_of_nonneg_left (hpow n (by linarith) s hs) hA.le
      have hB' := mul_le_mul_of_nonneg_left (hpow k hk s hs) hB.le
      have hs0 := hs.1
      unfold twoStageRate
      rw [norton_of_nonneg hs.1, norton_of_nonneg hs.1, div_div_eq_mul_div]
      have hP : 0 ≤ A * σ₀ ^ (n - 1) * s := by positivity
      have hQ : 0 ≤ B * σ₀ ^ (k - 1) * s := by positivity
      apply max_le
      · apply div_le_div_of_nonneg_right _ hy.le
        nlinarith [mul_nonneg hP hy.le, mul_nonneg hQ hy.le]
      · rw [le_div_iff₀ hy]
        nlinarith [mul_nonneg hP hy.le, mul_nonneg hQ hy.le,
          mul_le_mul_of_nonneg_right hB' hy.le]
    · intro x hx y hy hxy
      have hx0 := Real.rpow_nonneg (hε₀.trans hx) m
      have hxy' := Real.rpow_le_rpow (hε₀.trans hx) hxy hm
      simp only
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · intro e he
      have := hem e he
      positivity

/-- **G11 (primary and secondary creep: the creep rate).** Let the creep rate be the larger of
`A·σⁿ/e^m` and `B·σ^k` with `1 ≤ k ≤ n` and `m ≥ 0`. Without primary load the creep rate at every
instant after the start is non-decreasing in `Z`. -/
theorem sh_twoStage_rate_mono_Z (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hσ₀ : 0 < σ₀)
    (hε₀ : 0 ≤ ε₀) (hA : 0 < A) (hB : 0 < B) (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 0 ≤ m)
    (h₁ : IsSHDwell E Z₁ (twoStageRate A n m B k) σ₀ ε₀ T ε₁)
    (h₂ : IsSHDwell E Z₂ (twoStageRate A n m B k) σ₀ ε₀ T ε₂) :
    ∀ t ∈ Ioc 0 T, twoStageRate A n m B k (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t)
      ≤ twoStageRate A n m B k (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t) := by
  have hZ₂ := hZ₁.trans_le hZ
  have hg₁ : 0 < E / Z₁ := div_pos hE hZ₁
  have hg₂ : 0 < E / Z₂ := div_pos hE hZ₂
  have hgg : E / Z₂ ≤ E / Z₁ := div_le_div_of_nonneg_left hE.le hZ₁ hZ
  have hn : 1 ≤ n := hk.trans hkn
  obtain ⟨hF, hF0, hFe, hpos⟩ := twoStage_basics (E := E) (σ₀ := σ₀) (T := T) (ε₀ := ε₀)
    hε₀ hA hB hk hkn hm
  have hs₁ := hpos hE hZ₁ hσ₀ h₁
  have hs₂ := hpos hE hZ₂ hσ₀ h₂
  have hG1 := sh_strain_mono_Z hE hZ₁ hZ hσ₀.le hF hF0 hFe h₁ h₂
  have hG2 := sh_stress_mono_Z hE hZ₁ hZ hσ₀.le hF hF0 hFe h₁ h₂
  have hcont : ∀ {Z : ℝ} {ε : ℝ → ℝ} (A n m : ℝ), 0 ≤ m →
      IsSHDwell E Z (twoStageRate A n m B k) σ₀ ε₀ T ε ∨ ContinuousOn ε (Icc 0 T) →
      (∀ t ∈ Icc 0 T, 0 ≤ ε t) → (∀ t ∈ Icc 0 T, 0 < σ₀ - E / Z * ε t) →
      ContinuousOn (fun t => slowness A n m (σ₀ - E / Z * ε t) (ε₀ + ε t)) (Icc 0 T) := by
    intro Z ε A n m hm h _ hs
    have hε : ContinuousOn ε (Icc 0 T) := h.elim (fun h => h.cont) id
    unfold slowness
    exact (((continuousOn_const.add hε).rpow_const fun t _ => Or.inr hm).mul
      ((continuousOn_const.sub (continuousOn_const.mul hε)).rpow_const
        fun t ht => Or.inl (hs t ht).ne')).div_const A
  have he₁ : ∀ t ∈ Ioc 0 T, 0 < ε₀ + ε₁ t := fun t ht => by linarith [h₁.pos t ht]
  have he₂ : ∀ t ∈ Ioc 0 T, 0 < ε₀ + ε₂ t := fun t ht => by linarith [h₂.pos t ht]
  -- the smaller slowness of the second dwell stays below the primary slowness of the first
  have key := comparison_open
    (u := fun t => min (slowness A n m (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t))
      (slowness B k 0 (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t)))
    (v := fun t => slowness A n m (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t))
    ((hcont (Z := Z₂) A n m hm (Or.inr h₂.cont) h₂.nonneg hs₂).inf
      (hcont (Z := Z₂) B k 0 le_rfl (Or.inr h₂.cont) h₂.nonneg hs₂))
    (fun t ht => hasDerivWithinAt_min
      (slowness_hasDerivWithinAt (h₂.deriv t ht) (hs₂ t (Ioo_subset_Icc_self ht))
        (he₂ t (Ioo_subset_Ioc_self ht)))
      (slowness_hasDerivWithinAt (h₂.deriv t ht) (hs₂ t (Ioo_subset_Icc_self ht))
        (he₂ t (Ioo_subset_Ioc_self ht))))
    (hcont (Z := Z₁) A n m hm (Or.inr h₁.cont) h₁.nonneg hs₁)
    (fun t ht => slowness_hasDerivWithinAt (h₁.deriv t ht) (hs₁ t (Ioo_subset_Icc_self ht))
        (he₁ t (Ioo_subset_Ioc_self ht)))
    (by simp [h₁.init, h₂.init]) (by
      intro t ht _
      have ht1 := Ioo_subset_Icc_self ht
      have ht2 := Ioo_subset_Ioc_self ht
      have a1 := hs₁ t ht1
      have a2 := hs₂ t ht1
      have b1 := he₁ t ht2
      have b2 := he₂ t ht2
      have hs12 := hG2 t ht1
      have he12 : ε₀ + ε₁ t ≤ ε₀ + ε₂ t := by linarith [hG1 t ht1]
      have p1 := slowness_pos (n := n) (m := m) hA a1 b1
      have p2 := slowness_pos (n := n) (m := m) hA a2 b2
      have q2 := slowness_pos (n := k) (m := 0) hB a2 b2
      -- growth per slowness: the first dwell's is the largest
      have g1 : E / Z₂ * (n / (σ₀ - E / Z₂ * ε₂ t)) ≤ E / Z₁ * (n / (σ₀ - E / Z₁ * ε₁ t)) :=
        mul_le_mul hgg (div_le_div_of_nonneg_left (by linarith) a1 hs12) (by positivity) hg₁.le
      have g2 : m / (ε₀ + ε₂ t) ≤ m / (ε₀ + ε₁ t) := div_le_div_of_nonneg_left hm b1 he12
      have g3 : E / Z₂ * (k / (σ₀ - E / Z₂ * ε₂ t)) ≤ E / Z₂ * (n / (σ₀ - E / Z₂ * ε₂ t)) := by
        gcongr
      have g4 : 0 ≤ m / (ε₀ + ε₁ t) := div_nonneg hm b1.le
      have g5 : 0 ≤ E / Z₁ * (n / (σ₀ - E / Z₁ * ε₁ t)) := by positivity
      rw [twoStageRate_eq a1 b1, twoStageRate_eq a2 b2]
      set P₁ := slowness A n m (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t)
      set P₂ := slowness A n m (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t)
      set Q₁ := slowness B k 0 (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t)
      set Q₂ := slowness B k 0 (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t)
      set ℓ := m / (ε₀ + ε₁ t) + E / Z₁ * (n / (σ₀ - E / Z₁ * ε₁ t))
      have hv : ℓ ≤ max (1 / P₁) (1 / Q₁) * P₁ * ℓ := by
        have h1 : 1 ≤ max (1 / P₁) (1 / Q₁) * P₁ := by
          have := mul_le_mul_of_nonneg_right (le_max_left (1 / P₁) (1 / Q₁)) p1.le
          rwa [one_div_mul_cancel p1.ne'] at this
        nlinarith [add_nonneg g4 g5]
      refine le_trans ?_ hv
      have hP : P₂ ≤ Q₂ → max (1 / P₂) (1 / Q₂) * P₂ *
          (m / (ε₀ + ε₂ t) + E / Z₂ * (n / (σ₀ - E / Z₂ * ε₂ t))) ≤ ℓ := by
        intro h
        rw [max_eq_left (one_div_le_one_div_of_le p2 h), one_div_mul_cancel p2.ne', one_mul]
        exact add_le_add g2 g1
      split_ifs with h h'
      · exact hP h.le
      · rw [max_eq_right (one_div_le_one_div_of_le q2 h'.le), one_div_mul_cancel q2.ne', one_mul,
          zero_div, zero_add]
        linarith
      · exact (min_le_left _ _).trans (hP (not_lt.mp h')))
  intro t ht
  have ht1 := Ioc_subset_Icc_self ht
  have a1 := hs₁ t ht1
  have a2 := hs₂ t ht1
  have b1 := he₁ t ht
  have b2 := he₂ t ht
  have hs12 := hG2 t ht1
  have hk' := key t ht1
  have p2 := slowness_pos (n := n) (m := m) hA a2 b2
  have q2 := slowness_pos (n := k) (m := 0) hB a2 b2
  have hpB := norton_properties (A := B) (n := k) hB.le (by linarith)
  have hsec : norton B k (σ₀ - E / Z₁ * ε₁ t)
      ≤ twoStageRate A n m B k (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t) :=
    (hpB.1 hs12).trans (le_max_right _ _)
  refine max_le ?_ hsec
  have h1 : norton A n (σ₀ - E / Z₁ * ε₁ t) / (ε₀ + ε₁ t) ^ m
      = 1 / slowness A n m (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t) := by
    unfold slowness
    have := Real.rpow_pos_of_pos a1 n
    have := Real.rpow_pos_of_pos b1 m
    rw [norton_of_nonneg a1.le, Real.rpow_neg a1.le]
    field_simp
  rw [h1, twoStageRate_eq a2 b2]
  refine (one_div_le_one_div_of_le (lt_min p2 q2) hk').trans (le_of_eq ?_)
  rcases le_total (slowness A n m (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t))
    (slowness B k 0 (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t)) with h | h
  · rw [min_eq_left h, max_eq_left (one_div_le_one_div_of_le p2 h)]
  · rw [min_eq_right h, max_eq_right (one_div_le_one_div_of_le q2 h)]

/-- **G11a (primary and secondary creep: damage with shelves).** For the creep law of `G11` and
the ductility `C·ε̇^n₁·σ^(−m₁)` with `n₁ ≤ 1` and `m₁ ≥ 0`, clamped to `[εL, εU]`, the damage per
dwell without primary load is non-decreasing in `Z`. Primary creep restarted at the start of the
dwell is included. -/
theorem sh_twoStage_damage_mono_Z {C n₁ m₁ εL εU : ℝ} (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂)
    (hσ₀ : 0 < σ₀) (hε₀ : 0 ≤ ε₀) (hT : 0 ≤ T) (hA : 0 < A) (hB : 0 < B) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hm : 0 ≤ m) (hC : 0 < C) (hn₁ : n₁ ≤ 1) (hm₁ : 0 ≤ m₁) (hεL : 0 < εL)
    (hεU : 0 < εU)
    (h₁ : IsSHDwell E Z₁ (twoStageRate A n m B k) σ₀ ε₀ T ε₁)
    (h₂ : IsSHDwell E Z₂ (twoStageRate A n m B k) σ₀ ε₀ T ε₂) :
    ∫ t in (0 : ℝ)..T, twoStageRate A n m B k (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t) /
        smdeShelved C n₁ m₁ εL εU (twoStageRate A n m B k (σ₀ - E / Z₁ * ε₁ t) (ε₀ + ε₁ t))
          (σ₀ - E / Z₁ * ε₁ t)
      ≤ ∫ t in (0 : ℝ)..T, twoStageRate A n m B k (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t) /
        smdeShelved C n₁ m₁ εL εU (twoStageRate A n m B k (σ₀ - E / Z₂ * ε₂ t) (ε₀ + ε₂ t))
          (σ₀ - E / Z₂ * ε₂ t) := by
  have hZ₂ := hZ₁.trans_le hZ
  obtain ⟨hF, hF0, hFe, hpos⟩ := twoStage_basics (E := E) (σ₀ := σ₀) (T := T) (ε₀ := ε₀)
    hε₀ hA hB hk hkn hm
  have hrpos : ∀ {s e : ℝ}, 0 < s → 0 < e → 0 < twoStageRate A n m B k s e := fun hs he => by
    rw [twoStageRate_eq hs he]
    exact lt_max_of_lt_left (one_div_pos.mpr (slowness_pos hA hs he))
  have hint : ∀ {Z : ℝ} {ε : ℝ → ℝ}, 0 < Z → IsSHDwell E Z (twoStageRate A n m B k) σ₀ ε₀ T ε →
      IntervalIntegrable (fun t => twoStageRate A n m B k (σ₀ - E / Z * ε t) (ε₀ + ε t) /
        smdeShelved C n₁ m₁ εL εU (twoStageRate A n m B k (σ₀ - E / Z * ε t) (ε₀ + ε t))
          (σ₀ - E / Z * ε t)) volume 0 T := by
    intro Z ε hZ' h
    have hs := hpos hE hZ' hσ₀ h
    have hr : ∀ t ∈ Ioc 0 T, 0 < twoStageRate A n m B k (σ₀ - E / Z * ε t) (ε₀ + ε t) :=
      fun t ht => hrpos (hs t (Ioc_subset_Icc_self ht)) (by linarith [h.pos t ht])
    have hrint : IntegrableOn
        (fun t => twoStageRate A n m B k (σ₀ - E / Z * ε t) (ε₀ + ε t)) (Ioc 0 T) volume :=
      intervalIntegral.integrableOn_deriv_right_of_nonneg h.cont
        (fun x hx => (h.deriv x hx).mono Ioi_subset_Ici_self)
        (fun x hx => (hr x ⟨hx.1, hx.2.le⟩).le)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hσm : AEMeasurable (fun t => σ₀ - E / Z * ε t) (volume.restrict (Ioc 0 T)) :=
      ((continuousOn_const.sub (continuousOn_const.mul h.cont)).mono
        Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
    have hrm := hrint.aestronglyMeasurable.aemeasurable
    refine Integrable.mono' (hrint.div_const εL) ?_ ?_
    · refine (hrm.div ?_).aestronglyMeasurable
      unfold smdeShelved smde
      fun_prop
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      have hm' : εL ≤ smdeShelved C n₁ m₁ εL εU
          (twoStageRate A n m B k (σ₀ - E / Z * ε t) (ε₀ + ε t)) (σ₀ - E / Z * ε t) :=
        le_max_left _ _
      rw [Real.norm_of_nonneg (div_nonneg (hr t ht).le (hεL.le.trans hm'))]
      exact div_le_div_of_nonneg_left (hr t ht).le hεL hm'
  refine intervalIntegral.integral_mono_on_of_le_Ioo hT (hint hZ₁ h₁) (hint hZ₂ h₂) ?_
  intro t ht
  have ht1 := Ioo_subset_Icc_self ht
  have ht2 := Ioo_subset_Ioc_self ht
  have a1 := hpos hE hZ₁ hσ₀ h₁ t ht1
  have a2 := hpos hE hZ₂ hσ₀ h₂ t ht1
  have r1 := hrpos a1 (by linarith [h₁.pos t ht2] : 0 < ε₀ + ε₁ t)
  have r2 := hrpos a2 (by linarith [h₂.pos t ht2] : 0 < ε₀ + ε₂ t)
  have hr := sh_twoStage_rate_mono_Z hE hZ₁ hZ hσ₀ hε₀ hA hB hk hkn hm h₁ h₂ t ht2
  have hs := sh_stress_mono_Z hE hZ₁ hZ hσ₀.le hF hF0 hFe h₁ h₂ t ht1
  rw [div_smdeShelved_eq hC hεL hεU r1 a1, div_smdeShelved_eq hC hεL hεU r2 a2]
  have h3 := Real.rpow_le_rpow r1.le hr (by linarith : 0 ≤ 1 - n₁)
  have h4 := Real.rpow_le_rpow a1.le hs hm₁
  have h5 := mul_le_mul h3 h4 (Real.rpow_pos_of_pos a1 m₁).le
    (Real.rpow_nonneg r2.le (1 - n₁))
  gcongr

end

end Part1
