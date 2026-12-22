module

public import Part1.StrainHardening
public import Part1.Relaxation
public import Part1.Damage

/-!
# Topic 1, Part G (continued) — hardening: what holds without further assumptions, what fails

`G3`, `G5` and `G5b` ask that the stress stays positive and that the damage of each dwell is
finite. Here both are proved for the laws in use, so that the rule "a larger follow-up factor
gives more damage" needs neither assumption (`G6`, `G6a`). `G7` is an example of a hardening law
for which the rule fails.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part1

/-! ### The stress stays positive -/

/-- The stress stays positive for every hardening law `F` with a creep rate of at most
`L·σ/c(e)`, `c` non-decreasing. -/
theorem sh_stress_pos_of_le {E Z σ₀ ε₀ T L : ℝ} {F : ℝ → ℝ → ℝ} {c ε : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hFσ : ∀ e, ε₀ < e → Monotone fun s => F s e)
    (hF0 : ∀ e, ε₀ < e → F 0 e = 0) (hL : 0 ≤ L)
    (hFL : ∀ s ∈ Icc 0 σ₀, ∀ e, ε₀ < e → F s e ≤ L * s / c e)
    (hc : MonotoneOn c (Ici ε₀)) (hcpos : ∀ e, ε₀ < e → 0 < c e)
    (h : IsSHDwell E Z F σ₀ ε₀ T ε) :
    ∀ t ∈ Icc 0 T, 0 < σ₀ - E / Z * ε t := by
  have hEZ : 0 < E / Z := div_pos hE hZ
  have hnn := sh_stress_nonneg hE hZ hσ₀.le hFσ hF0 h
  have hσc : ContinuousOn (fun t => σ₀ - E / Z * ε t) (Icc 0 T) :=
    continuousOn_const.sub (continuousOn_const.mul h.cont)
  intro t ht
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, h.init]
    simpa using hσ₀
  have hT : 0 < T := h0.trans_le ht.2
  -- close to the start the stress is positive by continuity
  have hstart : ∀ᶠ s in 𝓝[Icc 0 T] (0 : ℝ), 0 < σ₀ - E / Z * ε s := by
    have := hσc 0 ⟨le_rfl, hT.le⟩
    exact this.eventually_const_lt (by simpa [h.init] using hσ₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hstart
  set t₁ := min (δ / 2) t with ht₁
  have ht₁0 : 0 < t₁ := lt_min (by linarith) h0
  have ht₁t : t₁ ≤ t := min_le_right _ _
  have ht₁T : t₁ ≤ T := ht₁t.trans ht.2
  have hs₁ : 0 < σ₀ - E / Z * ε t₁ := by
    apply hball
    refine ⟨?_, ht₁0.le, ht₁T⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁0]
    exact (min_le_left _ _).trans_lt (by linarith)
  -- after that it falls at most exponentially
  have hεpos : ∀ s ∈ Icc t₁ t, 0 < ε s := fun s hs =>
    h.pos s ⟨ht₁0.trans_le hs.1, hs.2.trans ht.2⟩
  have hrate : ∀ s ∈ Icc t₁ t, 0 ≤ F (σ₀ - E / Z * ε s) (ε₀ + ε s) := by
    intro s hs
    have he : ε₀ < ε₀ + ε s := by linarith [hεpos s hs]
    have := hFσ _ he (hnn s ⟨ht₁0.le.trans hs.1, hs.2.trans ht.2⟩)
    simp only at this
    rwa [hF0 _ he] at this
  have hεmono : ∀ s ∈ Icc t₁ t, ε t₁ ≤ ε s := by
    refine comparison (u := fun _ => ε t₁) (v := ε) (u' := fun _ => 0)
      (v' := fun s => F (σ₀ - E / Z * ε s) (ε₀ + ε s)) continuousOn_const
      (fun s _ => hasDerivWithinAt_const _ _ _)
      (h.cont.mono (Icc_subset_Icc ht₁0.le ht.2))
      (fun s hs => h.deriv s ⟨ht₁0.trans_le hs.1, hs.2.trans_le ht.2⟩) le_rfl
      (fun s hs _ => hrate s ⟨hs.1, hs.2.le⟩)
  have hc₁ : 0 < c (ε₀ + ε t₁) := hcpos _ (by linarith [hεpos t₁ ⟨le_rfl, ht₁t⟩])
  set κ := E / Z * (L / c (ε₀ + ε t₁)) with hκ
  have hexpd : ∀ s : ℝ, HasDerivAt
      (fun s => (σ₀ - E / Z * ε t₁) * Real.exp (-(κ * (s - t₁))))
      (-κ * ((σ₀ - E / Z * ε t₁) * Real.exp (-(κ * (s - t₁))))) s := by
    intro s
    have h1 : HasDerivAt (fun s => -(κ * (s - t₁))) (-κ) s := by
      have h2 : HasDerivAt (fun s => -κ * (s - t₁)) (-κ * 1) s :=
        ((hasDerivAt_id s).sub_const t₁).const_mul (-κ)
      simpa using h2
    refine (h1.exp.const_mul (σ₀ - E / Z * ε t₁)).congr_deriv ?_
    ring
  have hκ0 : 0 ≤ κ := by
    have := div_nonneg hL hc₁.le
    positivity
  have hcmp := comparison
    (u := fun s => (σ₀ - E / Z * ε t₁) * Real.exp (-(κ * (s - t₁))))
    (v := fun s => σ₀ - E / Z * ε s)
    (u' := fun s => -κ * ((σ₀ - E / Z * ε t₁) * Real.exp (-(κ * (s - t₁)))))
    (v' := fun s => -(E / Z * F (σ₀ - E / Z * ε s) (ε₀ + ε s))) (a := t₁) (b := t)
    (fun s _ => (hexpd s).continuousAt.continuousWithinAt)
    (fun s _ => (hexpd s).hasDerivWithinAt)
    (hσc.mono (Icc_subset_Icc ht₁0.le ht.2))
    (fun s hs => ((h.deriv s ⟨ht₁0.trans_le hs.1, hs.2.trans_le ht.2⟩).const_mul
      (E / Z)).const_sub σ₀)
    (by simp)
    (by
      intro s hs hlt
      have hsI : s ∈ Icc t₁ t := ⟨hs.1, hs.2.le⟩
      have hsT : s ∈ Icc 0 T := ⟨ht₁0.le.trans hs.1, hs.2.le.trans ht.2⟩
      have hσs := hnn s hsT
      have hσs0 : σ₀ - E / Z * ε s ≤ σ₀ := by
        have := mul_nonneg hEZ.le (h.nonneg s hsT)
        linarith
      have hcs : c (ε₀ + ε t₁) ≤ c (ε₀ + ε s) :=
        hc (by simp only [mem_Ici]; linarith [hεpos t₁ ⟨le_rfl, ht₁t⟩])
          (by simp only [mem_Ici]; linarith [hεpos s hsI]) (by linarith [hεmono s hsI])
      have h1 : F (σ₀ - E / Z * ε s) (ε₀ + ε s)
          ≤ L * (σ₀ - E / Z * ε s) / c (ε₀ + ε t₁) :=
        (hFL _ ⟨hσs, hσs0⟩ _ (by linarith [hεpos s hsI])).trans
          (div_le_div_of_nonneg_left (mul_nonneg hL hσs) hc₁ hcs)
      have h2 : E / Z * F (σ₀ - E / Z * ε s) (ε₀ + ε s) ≤ κ * (σ₀ - E / Z * ε s) := by
        refine (mul_le_mul_of_nonneg_left h1 hEZ.le).trans (le_of_eq ?_)
        rw [hκ]
        ring
      have h3 := mul_le_mul_of_nonneg_left hlt.le hκ0
      linarith)
  have := hcmp t ⟨ht₁t, le_rfl⟩
  exact (mul_pos hs₁ (Real.exp_pos _)).trans_le this

/-- **G0a (the stress stays positive).** Take a hardening law `a(σ)/c(e)` with `a(0) = 0`, `a`
non-decreasing and at most `L·σ` for stresses up to `σ₀`, and `c` non-decreasing. A dwell that
starts at a positive stress keeps a positive stress. -/
theorem sh_stress_pos {E Z σ₀ ε₀ T L : ℝ} {a c ε : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (ha : Monotone a) (ha0 : a 0 = 0)
    (haL : ∀ s ∈ Icc 0 σ₀, a s ≤ L * s)
    (hc : MonotoneOn c (Ici ε₀)) (hcpos : ∀ e, ε₀ < e → 0 < c e)
    (h : IsSHDwell E Z (fun s e => a s / c e) σ₀ ε₀ T ε) :
    ∀ t ∈ Icc 0 T, 0 < σ₀ - E / Z * ε t := by
  have hL : 0 ≤ L := by
    have h1 : 0 ≤ a σ₀ := by
      rw [← ha0]
      exact ha hσ₀.le
    exact nonneg_of_mul_nonneg_left (h1.trans (haL σ₀ ⟨hσ₀.le, le_rfl⟩)) hσ₀
  exact sh_stress_pos_of_le (F := fun s e => a s / c e) (c := c) hE hZ hσ₀
    (fun e he s s' hss => div_le_div_of_nonneg_right (ha hss) (hcpos e he).le)
    (fun e _ => by rw [ha0, zero_div]) hL
    (fun s hs e he => div_le_div_of_nonneg_right (haL s hs) (hcpos e he).le) hc hcpos h

/-! ### More damage with more follow-up, without assumptions on the dwells -/

/-- **G6 (separable hardening, no assumption on the dwells).** As `G5b`, with the two
assumptions on the dwells replaced by assumptions on the laws. If `a(σ) ≤ L·σ` up to the start
stress, the stress stays positive (`G0a`). If the damage rate `D` is continuous and at most
`K·(1 + ε̇)`, the damage of each dwell is finite, because its creep strain is. -/
theorem sh_damage_mono_Z_of_growth {E Z₁ Z₂ σ₀ ε₀ T L K : ℝ} {a a' c c' : ℝ → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    {D : ℝ → ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hσ₀ : 0 < σ₀) (hT : 0 ≤ T)
    (ha : Monotone a) (ha0 : a 0 = 0) (hapos : ∀ s, 0 < s → 0 < a s)
    (hda : ∀ s, HasDerivAt a (a' s) s)
    (halc : ∀ x y, 0 < x → x ≤ y → a' y * a x ≤ a' x * a y)
    (haL : ∀ s ∈ Icc 0 σ₀, a s ≤ L * s)
    (hc : MonotoneOn c (Ici ε₀)) (hcpos : ∀ e, ε₀ < e → 0 < c e)
    (hcc : ContinuousOn c (Ici ε₀)) (hdc : ∀ e, ε₀ < e → HasDerivAt c (c' e) e)
    (hclc : ∀ x y, ε₀ < x → x ≤ y → c' y * c x ≤ c' x * c y)
    (hD : ∀ r r' s s', 0 < r → r ≤ r' → 0 < s → s ≤ s' → D r s ≤ D r' s')
    (hDc : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Ioi 0 ×ˢ Ioi 0))
    (hDK : ∀ r s, 0 < r → 0 < s → s ≤ σ₀ → |D r s| ≤ K * (1 + r))
    (h₁ : IsSHDwell E Z₁ (fun s e => a s / c e) σ₀ ε₀ T ε₁)
    (h₂ : IsSHDwell E Z₂ (fun s e => a s / c e) σ₀ ε₀ T ε₂) :
    ∫ t in (0 : ℝ)..T, D (a (σ₀ - E / Z₁ * ε₁ t) / c (ε₀ + ε₁ t)) (σ₀ - E / Z₁ * ε₁ t)
      ≤ ∫ t in (0 : ℝ)..T, D (a (σ₀ - E / Z₂ * ε₂ t) / c (ε₀ + ε₂ t)) (σ₀ - E / Z₂ * ε₂ t) := by
  have hfin : ∀ {Z : ℝ} {ε : ℝ → ℝ}, 0 < Z → IsSHDwell E Z (fun s e => a s / c e) σ₀ ε₀ T ε →
      IntervalIntegrable
        (fun t => D (a (σ₀ - E / Z * ε t) / c (ε₀ + ε t)) (σ₀ - E / Z * ε t)) volume 0 T := by
    intro Z ε hZ' h
    have hpos := sh_stress_pos hE hZ' hσ₀ ha ha0 haL hc hcpos h
    have hσc : ContinuousOn (fun t => σ₀ - E / Z * ε t) (Icc 0 T) :=
      continuousOn_const.sub (continuousOn_const.mul h.cont)
    have hce : ∀ t ∈ Ioc 0 T, 0 < c (ε₀ + ε t) := fun t ht =>
      hcpos _ (by linarith [h.pos t ht])
    have hr0 : ∀ t ∈ Ioc 0 T, 0 < a (σ₀ - E / Z * ε t) / c (ε₀ + ε t) := fun t ht =>
      div_pos (hapos _ (hpos t (Ioc_subset_Icc_self ht))) (hce t ht)
    have hrc : ContinuousOn (fun t => a (σ₀ - E / Z * ε t) / c (ε₀ + ε t)) (Ioc 0 T) := by
      refine ContinuousOn.div ?_ ?_ fun t ht => (hce t ht).ne'
      · intro t ht
        exact ContinuousAt.comp_continuousWithinAt (f := fun t => σ₀ - E / Z * ε t)
          (hda _).continuousAt ((hσc.mono Ioc_subset_Icc_self) t ht)
      · exact hcc.comp ((continuousOn_const.add h.cont).mono Ioc_subset_Icc_self)
          (fun t ht => by simp only [mem_Ici]; linarith [h.pos t ht])
    -- the creep strain of the dwell is finite
    have hrint : IntegrableOn (fun t => a (σ₀ - E / Z * ε t) / c (ε₀ + ε t)) (Ioc 0 T) volume :=
      intervalIntegral.integrableOn_deriv_right_of_nonneg h.cont
        (fun x hx => (h.deriv x hx).mono Ioi_subset_Ici_self)
        (fun x hx => (hr0 x ⟨hx.1, hx.2.le⟩).le)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hbound : IntegrableOn (fun t => K * (1 + a (σ₀ - E / Z * ε t) / c (ε₀ + ε t)))
        (Ioc 0 T) volume :=
      (((integrableOn_const (by simp)).add hrint).const_mul K)
    refine Integrable.mono' hbound ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact hDc.comp (hrc.prodMk (hσc.mono Ioc_subset_Icc_self))
        (fun t ht => ⟨hr0 t ht, hpos t (Ioc_subset_Icc_self ht)⟩)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      have ht' := Ioc_subset_Icc_self ht
      have := mul_nonneg (div_pos hE hZ').le (h.nonneg t ht')
      exact hDK _ _ (hr0 t ht) (hpos t ht') (by linarith)
  exact sh_damage_mono_Z hE hZ₁ hZ hσ₀ hT ha ha0 hapos hda halc hc hcpos hcc hdc hclc hD h₁ h₂
    (sh_stress_pos hE hZ₁ hσ₀ ha ha0 haL hc hcpos h₁) (hfin hZ₁ h₁) (hfin (hZ₁.trans_le hZ) h₂)

/-- The derivative of the Norton creep law, on the whole real line. -/
theorem norton_hasDerivAt {A n : ℝ} (hn : 1 < n) (s : ℝ) :
    HasDerivAt (norton A n) (A * (n * |s| ^ (n - 1))) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 : HasDerivAt (fun x : ℝ => -(A * (-x) ^ n)) (A * (n * |s| ^ (n - 1))) s := by
      have h2 := ((Real.hasDerivAt_rpow_const (x := -s) (p := n) (Or.inl (by linarith))).comp s
        (hasDerivAt_neg s)).const_mul A |>.neg
      refine h2.congr_deriv ?_
      rw [abs_of_neg hs]
      ring
    apply h1.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hs] with x hx
    unfold norton
    exact ite_eq_right (not_le.mpr hx)
  · -- at zero stress both one-sided derivatives are zero
    have hz : A * (n * |(0 : ℝ)| ^ (n - 1)) = 0 := by
      rw [abs_zero, Real.zero_rpow (by linarith)]
      ring
    rw [hz]
    have hr : HasDerivAt (fun x : ℝ => A * |x| ^ n) 0 0 := by
      have h1 : HasDerivAt (fun x : ℝ => |x| ^ n) 0 0 := by
        rw [hasDerivAt_iff_isLittleO]
        have h2 : (fun x : ℝ => |x| ^ n) =o[𝓝 0] fun x => x := by
          have h3 : Tendsto (fun x : ℝ => |x| ^ (n - 1)) (𝓝 0) (𝓝 0) := by
            have : ContinuousAt (fun x : ℝ => |x| ^ (n - 1)) 0 :=
              (continuous_abs.continuousAt).rpow_const (Or.inr (by linarith))
            simpa [Real.zero_rpow (by linarith : n - 1 ≠ 0)] using this.tendsto
          have h4 := ((Asymptotics.isLittleO_one_iff ℝ).mpr h3).mul_isBigO
            (Asymptotics.isBigO_refl (fun x : ℝ => |x|) (𝓝 0))
          have h5 : (fun x : ℝ => |x| ^ (n - 1) * |x|) = fun x => |x| ^ n := by
            funext x
            rcases eq_or_ne x 0 with rfl | hx
            · simp [Real.zero_rpow (by linarith : n ≠ 0)]
            · nth_rewrite 2 [← Real.rpow_one |x|]
              rw [← Real.rpow_add (abs_pos.mpr hx)]
              ring_nf
          rw [h5] at h4
          refine h4.trans_isBigO (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_))
          simp
        simpa [Real.zero_rpow (by linarith : n ≠ 0)] using h2
      simpa using h1.const_mul A
    have h0 : norton A n 0 = 0 := by
      rw [norton_of_nonneg le_rfl, Real.zero_rpow (by linarith), mul_zero]
    rw [hasDerivAt_iff_isLittleO] at hr ⊢
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans_isLittleO hr
    have hzero : A * |(0 : ℝ)| ^ n = 0 := by
      rw [abs_zero, Real.zero_rpow (by linarith), mul_zero]
    simp only [h0, hzero, sub_zero, smul_zero, one_mul]
    unfold norton
    split_ifs with hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (not_le.mp hx), norm_neg]
  · have h1 : HasDerivAt (fun x : ℝ => A * x ^ n) (A * (n * |s| ^ (n - 1))) s := by
      rw [abs_of_pos hs]
      exact (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul A
    apply h1.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with x hx
    exact norton_of_nonneg hx.le

/-- The damage rate `ε̇/ε_f` of a ductility `C·ε̇^n₁·σ^(−m₁)` with constant shelves. -/
theorem div_smdeShelved_eq {C n₁ m₁ εL εU r s : ℝ} (hC : 0 < C) (hεL : 0 < εL) (hεU : 0 < εU)
    (hr : 0 < r) (hs : 0 < s) :
    r / smdeShelved C n₁ m₁ εL εU r s
      = min (r / εL) (max (r / εU) (r ^ (1 - n₁) * s ^ m₁ / C)) := by
  have h1 := Real.rpow_pos_of_pos hr n₁
  have h2 := Real.rpow_pos_of_pos hs (-m₁)
  have hP : 0 < smde C n₁ m₁ r s := by
    unfold smde
    positivity
  unfold smdeShelved
  rw [div_max_eq hr.le hεL (lt_min hεU hP), div_min_eq hr.le hεU hP]
  congr 2
  unfold smde
  rw [Real.rpow_sub hr, Real.rpow_one, Real.rpow_neg hs.le]
  have h3 := Real.rpow_pos_of_pos hs m₁
  field_simp

/-- **G6a (power laws and the ductility with shelves).** For a creep rate `A·σⁿ/e^m` with
`n > 1` and `m ≥ 0`, and the ductility `C·ε̇^n₁·σ^(−m₁)` with `n₁ ≤ 1` and `m₁ ≥ 0`, clamped to
`[εL, εU]`, the damage per dwell is non-decreasing in the follow-up factor. Primary creep
restarted at the start of the dwell (`ε₀ = 0`) is included. No assumption is made on the
dwells. -/
theorem sh_powerLaw_damage_mono_Z {E Z₁ Z₂ σ₀ ε₀ T A n m C n₁ m₁ εL εU : ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hσ₀ : 0 < σ₀) (hε₀ : 0 ≤ ε₀) (hT : 0 ≤ T)
    (hA : 0 < A) (hn : 1 < n) (hm : 0 ≤ m) (hC : 0 < C) (hn₁ : n₁ ≤ 1)
    (hm₁ : 0 ≤ m₁) (hεL : 0 < εL) (hεU : 0 < εU)
    (h₁ : IsSHDwell E Z₁ (fun s e => norton A n s / e ^ m) σ₀ ε₀ T ε₁)
    (h₂ : IsSHDwell E Z₂ (fun s e => norton A n s / e ^ m) σ₀ ε₀ T ε₂) :
    ∫ t in (0 : ℝ)..T,
        norton A n (σ₀ - E / Z₁ * ε₁ t) / (ε₀ + ε₁ t) ^ m /
          smdeShelved C n₁ m₁ εL εU (norton A n (σ₀ - E / Z₁ * ε₁ t) / (ε₀ + ε₁ t) ^ m)
            (σ₀ - E / Z₁ * ε₁ t)
      ≤ ∫ t in (0 : ℝ)..T,
        norton A n (σ₀ - E / Z₂ * ε₂ t) / (ε₀ + ε₂ t) ^ m /
          smdeShelved C n₁ m₁ εL εU (norton A n (σ₀ - E / Z₂ * ε₂ t) / (ε₀ + ε₂ t) ^ m)
            (σ₀ - E / Z₂ * ε₂ t) := by
  have hprop := norton_properties (A := A) (n := n) hA.le (by linarith)
  have hn' : 0 < n - 1 := by linarith
  refine sh_damage_mono_Z_of_growth (a := norton A n) (c := fun e => e ^ m)
    (a' := fun s => A * (n * |s| ^ (n - 1))) (c' := fun e => m * e ^ (m - 1))
    (D := fun r s => r / smdeShelved C n₁ m₁ εL εU r s) (L := A * σ₀ ^ (n - 1)) (K := 1 / εL)
    hE hZ₁ hZ hσ₀ hT hprop.1 hprop.2.2 ?_ (norton_hasDerivAt hn) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    h₁ h₂
  · intro s hs
    rw [norton_of_nonneg hs.le]
    exact mul_pos hA (Real.rpow_pos_of_pos hs n)
  · -- the stress function is log-concave
    intro x y hx hxy
    have hy := hx.trans_le hxy
    rw [norton_of_nonneg hx.le, norton_of_nonneg hy.le, abs_of_pos hx, abs_of_pos hy,
      Real.rpow_sub_one hx.ne', Real.rpow_sub_one hy.ne']
    have h1 := Real.rpow_pos_of_pos hx n
    have h2 := Real.rpow_pos_of_pos hy n
    have h3 : A * (n * (y ^ n / y)) * (A * x ^ n) = A * A * n * (x ^ n * y ^ n) * (1 / y) := by ring
    have h4 : A * (n * (x ^ n / x)) * (A * y ^ n) = A * A * n * (x ^ n * y ^ n) * (1 / x) := by ring
    rw [h3, h4]
    have hn0 : 0 < n := by linarith
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hx hxy) (by positivity)
  · intro s hs
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, hprop.2.2, mul_zero]
    · rw [norton_of_nonneg h0.le]
      have h1 : s ^ n = s ^ (n - 1) * s := by
        rw [Real.rpow_sub_one h0.ne']
        field_simp
      rw [h1, mul_assoc]
      have h2 : s ^ (n - 1) ≤ σ₀ ^ (n - 1) := Real.rpow_le_rpow h0.le hs.2 hn'.le
      gcongr
  · intro x hx y hy hxy
    exact Real.rpow_le_rpow (hε₀.trans hx) hxy hm
  · exact fun e he => Real.rpow_pos_of_pos (hε₀.trans_lt he) m
  · exact continuousOn_id.rpow_const fun _ _ => Or.inr hm
  · exact fun e he => Real.hasDerivAt_rpow_const (Or.inl (hε₀.trans_lt he).ne')
  · intro x y hx hxy
    have hx0 := hε₀.trans_lt hx
    have hy0 := hx0.trans_le hxy
    rw [Real.rpow_sub_one hx0.ne', Real.rpow_sub_one hy0.ne']
    have h1 := Real.rpow_pos_of_pos hx0 m
    have h2 := Real.rpow_pos_of_pos hy0 m
    have h3 : m * (y ^ m / y) * x ^ m = m * (x ^ m * y ^ m) * (1 / y) := by ring
    have h4 : m * (x ^ m / x) * y ^ m = m * (x ^ m * y ^ m) * (1 / x) := by ring
    rw [h3, h4]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hx0 hxy) (by positivity)
  · -- the damage rate rises with the creep rate and with the stress
    intro r r' s s' hr hrr hs hss
    have hr' := hr.trans_le hrr
    have hs' := hs.trans_le hss
    rw [div_smdeShelved_eq hC hεL hεU hr hs, div_smdeShelved_eq hC hεL hεU hr' hs']
    have h1 : r ^ (1 - n₁) ≤ r' ^ (1 - n₁) := Real.rpow_le_rpow hr.le hrr (by linarith)
    have h2 : s ^ m₁ ≤ s' ^ m₁ := Real.rpow_le_rpow hs.le hss hm₁
    have h3 := Real.rpow_pos_of_pos hr (1 - n₁)
    have h4 := Real.rpow_pos_of_pos hs m₁
    have h5 : r ^ (1 - n₁) * s ^ m₁ ≤ r' ^ (1 - n₁) * s' ^ m₁ :=
      mul_le_mul h1 h2 h4.le (h3.le.trans h1)
    gcongr
  · -- it is continuous
    have heq : EqOn (fun q : ℝ × ℝ => min (q.1 / εL) (max (q.1 / εU)
        (q.1 ^ (1 - n₁) * q.2 ^ m₁ / C))) (fun q => q.1 / smdeShelved C n₁ m₁ εL εU q.1 q.2)
        (Ioi 0 ×ˢ Ioi 0) := fun q hq =>
      (div_smdeShelved_eq hC hεL hεU hq.1 hq.2).symm
    refine ContinuousOn.congr ?_ heq.symm
    have h1 : ContinuousOn (fun q : ℝ × ℝ => q.1 ^ (1 - n₁)) (Ioi 0 ×ˢ Ioi 0) :=
      continuousOn_fst.rpow_const fun q hq => Or.inl (ne_of_gt hq.1)
    have h2 : ContinuousOn (fun q : ℝ × ℝ => q.2 ^ m₁) (Ioi 0 ×ˢ Ioi 0) :=
      continuousOn_snd.rpow_const fun q hq => Or.inl (ne_of_gt hq.2)
    exact (continuousOn_fst.div_const _).inf
      ((continuousOn_fst.div_const _).sup ((h1.mul h2).div_const _))
  · -- and at most the creep rate over the lower shelf
    intro r s hr hs _
    have hm' : εL ≤ smdeShelved C n₁ m₁ εL εU r s := le_max_left _ _
    have h0 : 0 < smdeShelved C n₁ m₁ εL εU r s := hεL.trans_le hm'
    rw [abs_of_pos (div_pos hr h0)]
    calc r / smdeShelved C n₁ m₁ εL εU r s ≤ r / εL := div_le_div_of_nonneg_left hr.le hεL hm'
      _ ≤ 1 / εL * (1 + r) := by
          rw [div_eq_mul_one_div, mul_comm]
          gcongr
          linarith

/-! ### A hardening law for which more follow-up gives less damage -/

/-- The creep rate of the counterexample: 1 above the stress `4/5`, `1/2` at lower positive
stress, and no creep once the creep strain has reached `1/2`. -/
noncomputable def steppedRate (s e : ℝ) : ℝ :=
  if e < 1 / 2 then (if 4 / 5 < s then 1 else if 0 < s then 1 / 2 else 0) else 0

/-- The creep strain of a dwell that creeps at the rate 1 up to the time `p`, then at the rate
`1/2` until the strain is `1/2`. -/
noncomputable def steppedStrain (p t : ℝ) : ℝ := min (min t (p / 2 + t / 2)) (1 / 2)

theorem steppedStrain_fast {p t : ℝ} (hp2 : p < 1 / 2) (ht : t ≤ p) : steppedStrain p t = t := by
  have h1 : min t (p / 2 + t / 2) = t := min_eq_left (by linarith)
  unfold steppedStrain
  rw [h1]
  exact min_eq_left (by linarith)

theorem steppedStrain_slow {p t : ℝ} (ht : p ≤ t) (ht' : t ≤ 1 - p) :
    steppedStrain p t = p / 2 + t / 2 := by
  have h1 : min t (p / 2 + t / 2) = p / 2 + t / 2 := min_eq_right (by linarith)
  unfold steppedStrain
  rw [h1]
  exact min_eq_left (by linarith)

theorem steppedStrain_end {p t : ℝ} (hp2 : p < 1 / 2) (ht : 1 - p ≤ t) :
    steppedStrain p t = 1 / 2 :=
  min_eq_right (le_min (by linarith) (by linarith))

/-- `steppedStrain` is a dwell for `steppedRate` when the stress crosses `4/5` at the time `p`.
`g` is the ratio `E/Z`. -/
theorem steppedStrain_isSHDwell {Z p : ℝ} (hp : 0 < p) (hp2 : p < 1 / 2)
    (hcross : 1 - 1 / Z * p = 4 / 5) (hg : 0 < 1 / Z) (hg1 : 1 / Z ≤ 1) :
    IsSHDwell 1 Z steppedRate 1 0 1 (steppedStrain p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact steppedStrain_fast hp2 hp.le
  · unfold steppedStrain
    fun_prop
  · intro t ht
    unfold steppedStrain
    exact lt_min (lt_min ht.1 (by linarith [ht.1])) (by norm_num)
  · intro t ht
    rcases lt_or_ge t p with h | h
    · -- the fast part
      have hval : steppedStrain p t = t := steppedStrain_fast hp2 h.le
      have hrate : steppedRate (1 - 1 / Z * steppedStrain p t) (0 + steppedStrain p t) = 1 := by
        unfold steppedRate
        rw [hval, ite_eq_left (by linarith), ite_eq_left]
        have := mul_lt_mul_of_pos_left h hg
        linarith
      rw [hrate]
      apply (hasDerivWithinAt_id t _).congr_of_eventuallyEq _ (by simpa using hval)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx
      exact steppedStrain_fast hp2 (le_of_lt hx)
    · rcases lt_or_ge t (1 - p) with h' | h'
      · -- the slow part
        have hval : steppedStrain p t = p / 2 + t / 2 := steppedStrain_slow h h'.le
        have hrate : steppedRate (1 - 1 / Z * steppedStrain p t) (0 + steppedStrain p t)
            = 1 / 2 := by
          unfold steppedRate
          have hge : p ≤ p / 2 + t / 2 := by linarith
          have h1 := mul_le_mul_of_nonneg_left hge hg.le
          have h2 : 1 / Z * (p / 2 + t / 2) ≤ 1 * (p / 2 + t / 2) :=
            mul_le_mul_of_nonneg_right hg1 (by linarith)
          rw [hval, ite_eq_left (by linarith), ite_eq_right (by linarith),
            ite_eq_left (by linarith)]
        rw [hrate]
        have hd : HasDerivWithinAt (fun x : ℝ => p / 2 + x / 2) (1 / 2) (Ici t) t := by
          simpa using ((hasDerivWithinAt_id t (Ici t)).div_const 2).const_add (p / 2)
        apply hd.congr_of_eventuallyEq _ hval
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h'), self_mem_nhdsWithin]
          with x hx hx'
        exact steppedStrain_slow (h.trans hx') (le_of_lt hx)
      · -- creep has stopped
        have hval : ∀ x, t ≤ x → steppedStrain p x = 1 / 2 := fun x hx =>
          steppedStrain_end hp2 (h'.trans hx)
        have hrate : steppedRate (1 - 1 / Z * steppedStrain p t) (0 + steppedStrain p t) = 0 := by
          unfold steppedRate
          rw [hval t le_rfl, ite_eq_right (by norm_num)]
        rw [hrate]
        apply (hasDerivWithinAt_const t (Ici t) (1 / 2 : ℝ)).congr_of_eventuallyEq _ (hval t le_rfl)
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact hval x hx

/-- The damage rate of the counterexample is `1/2` whenever the material creeps, so the damage
is half the time for which it creeps. -/
theorem stepped_damage {g q : ℝ} {ε : ℝ → ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hlow : ∀ t ∈ Ioo 0 q, 0 + ε t < 1 / 2 ∧ 0 < 1 - g * ε t)
    (hhigh : ∀ t ∈ Ioo q 1, 1 / 2 ≤ 0 + ε t) :
    ∫ t in (0 : ℝ)..1, steppedRate (1 - g * ε t) (0 + ε t)
        / max 1 (2 * steppedRate (1 - g * ε t) (0 + ε t)) = q / 2 := by
  set f : ℝ → ℝ := fun t => steppedRate (1 - g * ε t) (0 + ε t)
        / max 1 (2 * steppedRate (1 - g * ε t) (0 + ε t)) with hf
  have h1 : ∀ t ∈ Ioo 0 q, f t = 1 / 2 := by
    intro t ht
    obtain ⟨ha, hb⟩ := hlow t ht
    simp only [hf, steppedRate]
    rw [ite_eq_left ha]
    split_ifs <;> norm_num
  have h2 : ∀ t ∈ Ioo q 1, f t = 0 := by
    intro t ht
    simp only [hf, steppedRate]
    rw [ite_eq_right (not_lt.mpr (hhigh t ht)), zero_div]
  have ae1 : ∀ᵐ t ∂volume, t ∈ uIoc 0 q → (1 / 2 : ℝ) = f t := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton q)] with t htq ht
    rw [uIoc_of_le hq] at ht
    exact (h1 t ⟨ht.1, lt_of_le_of_ne ht.2 htq⟩).symm
  have ae2 : ∀ᵐ t ∂volume, t ∈ uIoc q 1 → (0 : ℝ) = f t := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht
    rw [uIoc_of_le hq1] at ht
    exact (h2 t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).symm
  have i1 : IntervalIntegrable f volume 0 q :=
    (intervalIntegrable_const (c := (1 / 2 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr ae1)
  have i2 : IntervalIntegrable f volume q 1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr ae2)
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_congr_ae ae1, ← intervalIntegral.integral_congr_ae ae2]
  simp
  ring

/-- **G7 (a hardening law for which more follow-up gives less damage).** `steppedRate` does not
fall with stress, is zero at zero stress and does not rise with creep strain. The ductility
`max(1, 2·ε̇)` rises with the creep rate. With `E = σ₀ = T = 1` the damage of the dwell is
`2/5` for `Z = 1`, `3/10` for `Z = 2` and `1/4` without relaxation (`E/Z = 0`). So `G5` does not
extend to every hardening law. -/
theorem sh_damage_not_mono_Z :
    (∀ e, Monotone fun s => steppedRate s e) ∧ (∀ e, steppedRate 0 e = 0) ∧
      (∀ s, Antitone (steppedRate s)) ∧
      (∃ ε, IsSHDwell 1 1 steppedRate 1 0 1 ε ∧
        ∫ t in (0 : ℝ)..1, steppedRate (1 - 1 / 1 * ε t) (0 + ε t)
          / max 1 (2 * steppedRate (1 - 1 / 1 * ε t) (0 + ε t)) = 2 / 5) ∧
      (∃ ε, IsSHDwell 1 2 steppedRate 1 0 1 ε ∧
        ∫ t in (0 : ℝ)..1, steppedRate (1 - 1 / 2 * ε t) (0 + ε t)
          / max 1 (2 * steppedRate (1 - 1 / 2 * ε t) (0 + ε t)) = 3 / 10) ∧
      ∃ ε, IsSHDwell 0 1 steppedRate 1 0 1 ε ∧
        ∫ t in (0 : ℝ)..1, steppedRate (1 - 0 / 1 * ε t) (0 + ε t)
          / max 1 (2 * steppedRate (1 - 0 / 1 * ε t) (0 + ε t)) = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e s s' hs
    simp only [steppedRate]
    split_ifs <;> linarith
  · intro e
    simp only [steppedRate]
    split_ifs <;> linarith
  · intro s e e' he
    simp only [steppedRate]
    split_ifs <;> linarith
  · refine ⟨steppedStrain (1 / 5), steppedStrain_isSHDwell (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [stepped_damage (q := 4 / 5) (by norm_num) (by norm_num)]
    · norm_num
    · intro t ht
      have h1 : steppedStrain (1 / 5) t < 1 / 2 := by
        unfold steppedStrain
        exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith [ht.2]))
      constructor <;> linarith
    · intro t ht
      unfold steppedStrain
      rw [min_eq_right (le_min (by linarith [ht.1]) (by linarith [ht.1]))]
      norm_num
  · refine ⟨steppedStrain (2 / 5), steppedStrain_isSHDwell (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [stepped_damage (q := 3 / 5) (by norm_num) (by norm_num)]
    · norm_num
    · intro t ht
      have h1 : steppedStrain (2 / 5) t < 1 / 2 := by
        unfold steppedStrain
        exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith [ht.2]))
      constructor <;> linarith
    · intro t ht
      unfold steppedStrain
      rw [min_eq_right (le_min (by linarith [ht.1]) (by linarith [ht.1]))]
      norm_num
  · refine ⟨fun t => min t (1 / 2),
      ⟨by norm_num, by fun_prop, fun t ht => lt_min ht.1 (by norm_num), ?_⟩, ?_⟩
    · intro t ht
      rcases lt_or_ge t (1 / 2) with h | h
      · have hrate : steppedRate (1 - 0 / 1 * min t (1 / 2)) (0 + min t (1 / 2)) = 1 := by
          unfold steppedRate
          rw [min_eq_left h.le, ite_eq_left (by linarith), ite_eq_left (by norm_num)]
        rw [hrate]
        apply (hasDerivWithinAt_id t _).congr_of_eventuallyEq _ (min_eq_left (b := 1 / 2) h.le)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx
        exact min_eq_left (le_of_lt hx)
      · have hrate : steppedRate (1 - 0 / 1 * min t (1 / 2)) (0 + min t (1 / 2)) = 0 := by
          unfold steppedRate
          rw [min_eq_right h, ite_eq_right (by norm_num)]
        rw [hrate]
        apply (hasDerivWithinAt_const t (Ici t) (1 / 2 : ℝ)).congr_of_eventuallyEq _
          (min_eq_right h)
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact min_eq_right (h.trans hx)
    · rw [stepped_damage (q := 1 / 2) (by norm_num) (by norm_num)]
      · norm_num
      · intro t ht
        rw [min_eq_left ht.2.le]
        constructor <;> linarith [ht.2]
      · intro t ht
        rw [min_eq_right ht.1.le]
        norm_num

end Part1
