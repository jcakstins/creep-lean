module

public import Part1.Constraint
public import Part1.ScatterBand

/-!
# Topic 1, Part H (continued) — the critical constraint

`H2` gives a constraint beyond which the damage of a dwell rises with every increase of the creep
coefficient, and without constraint (`F4`) it does not. `H6` says what happens in between: there
is one critical constraint, which depends on the exponents alone. Its value is a matter of
computation.

The proof writes the slope of the master curve as the difference of two terms. One is free of
the constraint. The other is `n₁` times `K(x, a) = ∫ₓ¹ s^(q−1)·exp(−a·(1/x − 1/s)) ds`, which
falls as the constraint `a` grows.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part1

/-- The part of the slope of the constrained master curve that depends on the constraint. -/
noncomputable def constraintKernel (n n₁ m₁ x a : ℝ) : ℝ :=
  ∫ s in x..1, s ^ (m₁ - n * n₁) * Real.exp (-(a * (1 / x - 1 / s)))

theorem constraintKernel_integrand_continuousOn (n n₁ m₁ a : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun s : ℝ => s ^ (m₁ - n * n₁) * Real.exp (-(a * (1 / x - 1 / s))))
      (Icc x 1) := by
  have hne : ∀ s ∈ Icc x 1, s ≠ 0 := fun s hs => (hx.trans_le hs.1).ne'
  refine (continuousOn_id.rpow_const fun s hs => Or.inl (hne s hs)).mul ?_
  exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id hne))).neg

/-- The kernel falls as the constraint grows. -/
theorem constraintKernel_antitone (n n₁ m₁ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Antitone (constraintKernel n n₁ m₁ x) := by
  intro a b hab
  have hi : ∀ a, IntervalIntegrable
      (fun s : ℝ => s ^ (m₁ - n * n₁) * Real.exp (-(a * (1 / x - 1 / s)))) volume x 1 := by
    intro a
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.2.le]
    exact constraintKernel_integrand_continuousOn n n₁ m₁ a hx.1
  apply intervalIntegral.integral_mono_on hx.2.le (hi b) (hi a)
  intro s hs
  have hs0 : 0 < s := hx.1.trans_le hs.1
  have h1 : 0 ≤ 1 / x - 1 / s := by
    have := one_div_le_one_div_of_le hx.1 hs.1
    linarith
  have h2 := mul_le_mul_of_nonneg_right hab h1
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (Real.rpow_pos_of_pos hs0 _).le

/-- The kernel is continuous in the constraint. -/
theorem constraintKernel_continuous (n n₁ m₁ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Continuous (constraintKernel n n₁ m₁ x) := by
  -- extend the integrand from `[x, 1]` by its end value, so that it is continuous everywhere
  have h : ∀ a, constraintKernel n n₁ m₁ x a
      = ∫ s in x..1, (max x s) ^ (m₁ - n * n₁) * Real.exp (-(a * (1 / x - 1 / max x s))) := by
    intro a
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hx.2.le] at hs
    simp only [max_eq_right hs.1]
  rw [show constraintKernel n n₁ m₁ x = _ from funext h]
  have hpos : ∀ q : ℝ × ℝ, max x q.2 ≠ 0 := fun q => (hx.1.trans_le (le_max_left _ _)).ne'
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have h1 : Continuous fun q : ℝ × ℝ => max x q.2 := by fun_prop
  refine (h1.rpow_const fun q => Or.inl (hpos q)).mul ?_
  have h2 : Continuous fun q : ℝ × ℝ => 1 / max x q.2 := continuous_const.div h1 hpos
  fun_prop

/-- The constrained master curve in terms of the kernel. -/
theorem masterCurveConstrained_integral_eq (n n₁ m₁ a x : ℝ) :
    ∫ s in x..1, s ^ (m₁ - n * n₁) * Real.exp (a * (1 / s - 1))
      = Real.exp (a * (1 / x - 1)) * constraintKernel n n₁ m₁ x a := by
  unfold constraintKernel
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- The slope of the constrained master curve: a positive factor times the difference of a term
that rises with the kernel and a term free of the constraint. -/
theorem masterCurveConstrained_hasDerivAt {n n₁ m₁ a x : ℝ} (hn : 1 < n)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (masterCurveConstrained n n₁ m₁ a)
      (((x ^ (1 - n) - 1) / (n - 1)) ^ (-n₁ - 1) * x ^ (-n) * Real.exp (a * (1 / x - 1)) *
        (n₁ * constraintKernel n n₁ m₁ x a
          - (x ^ (1 - n) - 1) / (n - 1) * x ^ n * x ^ (m₁ - n * n₁))) x := by
  have hn' : 0 < n - 1 := by linarith
  have hX : 0 < (x ^ (1 - n) - 1) / (n - 1) := by
    have := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx.1 hx.2 (by linarith : 1 - n < 0)
    exact div_pos (by linarith) hn'
  have h1 : HasDerivAt (fun x : ℝ => (x ^ (1 - n) - 1) / (n - 1)) (-x ^ (-n)) x := by
    have h := ((Real.hasDerivAt_rpow_const (p := 1 - n) (Or.inl hx.1.ne')).sub_const 1).div_const
      (n - 1)
    refine h.congr_deriv ?_
    rw [show 1 - n - 1 = -n by ring, show 1 - n = -(n - 1) by ring]
    field_simp
  have h2 := h1.rpow_const (p := -n₁) (Or.inl hX.ne')
  have hcont : ContinuousOn (fun s : ℝ => s ^ (m₁ - n * n₁) * Real.exp (a * (1 / s - 1)))
      (Ioi 0) := by
    have hne : ∀ s ∈ Ioi (0 : ℝ), s ≠ 0 := fun s hs => ne_of_gt hs
    refine (continuousOn_id.rpow_const fun s hs => Or.inl (hne s hs)).mul ?_
    exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((continuousOn_const.div continuousOn_id hne).sub continuousOn_const))
  have h3 : HasDerivAt (fun x : ℝ => ∫ s in x..1, s ^ (m₁ - n * n₁) * Real.exp (a * (1 / s - 1)))
      (-(x ^ (m₁ - n * n₁) * Real.exp (a * (1 / x - 1)))) x := by
    refine intervalIntegral.integral_hasDerivAt_left ?_
      ⟨Ioi 0, Ioi_mem_nhds hx.1, hcont.aestronglyMeasurable measurableSet_Ioi⟩
      ((hcont x hx.1).continuousAt (Ioi_mem_nhds hx.1))
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.2.le]
    exact hcont.mono fun s hs => hx.1.trans_le hs.1
  have h4 := h2.mul h3
  have h5 : HasDerivAt (masterCurveConstrained n n₁ m₁ a) _ x := h4
  refine h5.congr_deriv ?_
  rw [masterCurveConstrained_integral_eq]
  have h6 : ((x ^ (1 - n) - 1) / (n - 1)) ^ (-n₁)
      = ((x ^ (1 - n) - 1) / (n - 1)) ^ (-n₁ - 1) * ((x ^ (1 - n) - 1) / (n - 1)) := by
    rw [Real.rpow_sub_one hX.ne', div_mul_cancel₀ _ hX.ne']
  have h7 : x ^ (-n) * x ^ n = 1 := by
    rw [← Real.rpow_add hx.1, neg_add_cancel, Real.rpow_zero]
  rw [h6]
  set X := (x ^ (1 - n) - 1) / (n - 1)
  set W := X ^ (-n₁ - 1)
  set e := Real.exp (a * (1 / x - 1))
  calc -x ^ (-n) * -n₁ * W * (e * constraintKernel n n₁ m₁ x a)
        + W * X * -(x ^ (m₁ - n * n₁) * e)
      = W * e * (n₁ * constraintKernel n n₁ m₁ x a * x ^ (-n)
          - X * x ^ (m₁ - n * n₁) * 1) := by ring
    _ = _ := by
        rw [← h7]
        ring

/-- The constrained master curve does not rise with the relaxation ratio exactly when the kernel
stays below the term free of the constraint. -/
theorem masterCurveConstrained_antitone_iff {n n₁ m₁ a : ℝ} (hn : 1 < n) :
    AntitoneOn (masterCurveConstrained n n₁ m₁ a) (Ioo 0 1) ↔
      ∀ x ∈ Ioo (0 : ℝ) 1, n₁ * constraintKernel n n₁ m₁ x a
        ≤ (x ^ (1 - n) - 1) / (n - 1) * x ^ n * x ^ (m₁ - n * n₁) := by
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < ((x ^ (1 - n) - 1) / (n - 1)) ^ (-n₁ - 1) * x ^ (-n)
      * Real.exp (a * (1 / x - 1)) := by
    intro x hx
    have hX : 0 < (x ^ (1 - n) - 1) / (n - 1) := by
      have := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx.1 hx.2 (by linarith : 1 - n < 0)
      exact div_pos (by linarith) (by linarith)
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hX _) (Real.rpow_pos_of_pos hx.1 _))
      (Real.exp_pos _)
  constructor
  · intro hanti x hx
    have hd := masterCurveConstrained_hasDerivAt (n₁ := n₁) (m₁ := m₁) (a := a) hn hx
    have hle : deriv (masterCurveConstrained n n₁ m₁ a) x ≤ 0 := by
      have := hanti.derivWithin_nonpos (x := x)
      rwa [derivWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)] at this
    rw [hd.deriv] at hle
    have := nonpos_of_mul_nonpos_right hle (hpos x hx)
    linarith
  · intro h
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    · exact fun x hx => (masterCurveConstrained_hasDerivAt hn hx).continuousAt.continuousWithinAt
    · rw [interior_Ioo]
      exact fun x hx => (masterCurveConstrained_hasDerivAt hn
        hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro x hx
      rw [(masterCurveConstrained_hasDerivAt hn hx).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (hpos x hx).le (by linarith [h x hx])

/-- The damage of a dwell under constraint does not fall as the creep coefficient grows exactly
when the constrained master curve does not rise with the relaxation ratio. -/
theorem damage_mono_iff_masterCurve_antitone {E n Z σ₀ T C n₁ m₁ a : ℝ} (hE : 0 < E) (hn : 1 < n)
    (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T) (hC : 0 < C) :
    MonotoneOn (fun A => nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ (a * σ₀)) (Ioi 0) ↔
      AntitoneOn (masterCurveConstrained n n₁ m₁ a) (Ioo 0 1) := by
  have hn' : 0 < n - 1 := by linarith
  have href : 0 < dwellRefDamageConstrained E Z σ₀ T C n₁ m₁ (a * σ₀) := by
    unfold dwellRefDamageConstrained smdeConstrained smde
    positivity
  have hval : ∀ A, 0 < A → nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ (a * σ₀)
      = dwellRefDamageConstrained E Z σ₀ T C n₁ m₁ (a * σ₀)
        * masterCurveConstrained n n₁ m₁ a (nortonRelax E A n Z σ₀ T / σ₀) := by
    intro A hA
    rw [nortonConstrainedDamage_eq_masterCurve hE hA hn hZ hσ₀ hT hC, mul_div_cancel_right₀ _
      hσ₀.ne']
  have hanti := nortonRelax_strictAnti_A (T := T) hE hn hZ hσ₀ hT
  have hratio : ∀ A, 0 < A → nortonRelax E A n Z σ₀ T / σ₀ ∈ Ioo (0 : ℝ) 1 := by
    intro A hA
    refine ⟨div_pos (nortonRelax_pos hE hA hn hZ hσ₀ hT.le) hσ₀, ?_⟩
    rw [div_lt_one hσ₀]
    have hσp := Real.rpow_pos_of_pos hσ₀ (1 - n)
    have h1 : σ₀ ^ (1 - n) < σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * T := by
      have : 0 < (n - 1) * (E * A / Z) * T := by positivity
      linarith
    have h2 := Real.rpow_lt_rpow_of_neg hσp h1
      (div_neg_of_pos_of_neg one_pos (by linarith) : 1 / (1 - n) < 0)
    have h3 : (σ₀ ^ (1 - n)) ^ (1 / (1 - n)) = σ₀ := by
      rw [← Real.rpow_mul hσ₀.le, mul_one_div_cancel (by linarith), Real.rpow_one]
    rw [h3] at h2
    exact h2
  -- every ratio is reached by some creep coefficient
  have hreach : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ A, 0 < A ∧ nortonRelax E A n Z σ₀ T / σ₀ = x := by
    intro x hx
    have hy : 1 < x ^ (1 - n) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx.1 hx.2 (by linarith)
    have hσp : 0 < σ₀ ^ (1 - n) := Real.rpow_pos_of_pos hσ₀ _
    refine ⟨(x ^ (1 - n) - 1) * σ₀ ^ (1 - n) * Z / ((n - 1) * E * T), ?_, ?_⟩
    · have : 0 < x ^ (1 - n) - 1 := by linarith
      positivity
    · have h1 : σ₀ ^ (1 - n) + (n - 1) *
            (E * ((x ^ (1 - n) - 1) * σ₀ ^ (1 - n) * Z / ((n - 1) * E * T)) / Z) * T
          = (x * σ₀) ^ (1 - n) := by
        rw [Real.mul_rpow hx.1.le hσ₀.le]
        field_simp
        ring
      unfold nortonRelax
      rw [h1, ← Real.rpow_mul (mul_pos hx.1 hσ₀).le, mul_one_div_cancel (by linarith),
        Real.rpow_one, mul_div_cancel_right₀ _ hσ₀.ne']
  constructor
  · intro hmono x hx y hy hxy
    obtain ⟨A, hA, hAx⟩ := hreach x hx
    obtain ⟨B, hB, hBy⟩ := hreach y hy
    have hle : B ≤ A := by
      by_contra hlt
      have h1 := hanti (show A ∈ Ioi 0 from hA) (show B ∈ Ioi 0 from hB) (not_le.mp hlt)
      have h2 := div_lt_div_of_pos_right h1 hσ₀
      simp only at h2
      rw [hAx, hBy] at h2
      linarith
    have h := hmono (show B ∈ Ioi 0 from hB) (show A ∈ Ioi 0 from hA) hle
    simp only at h
    rw [hval B hB, hval A hA, hAx, hBy] at h
    exact le_of_mul_le_mul_left h href
  · intro hcurve A hA B hB hAB
    simp only
    rw [hval A hA, hval B hB]
    apply mul_le_mul_of_nonneg_left _ href.le
    exact hcurve (hratio B hB) (hratio A hA)
      (div_le_div_of_nonneg_right (hanti.antitoneOn hA hB hAB) hσ₀.le)

/-- **H6 (the critical constraint).** For `0 < n₁ < 1` and `m₁ ≥ 0` there is a critical
constraint `a_c`, with `0 < a_c ≤ 1 + m₁ − n₁`, that depends on the exponents alone. The damage
per dwell never falls as the creep coefficient grows exactly when the constraint `a = c/σ₀` is at
least `a_c`. Below it, some faster creep law gives less damage than a slower one. -/
theorem critical_constraint {n n₁ m₁ : ℝ} (hn : 1 < n) (hn₁ : 0 < n₁) (hn₁1 : n₁ < 1)
    (hm₁ : 0 ≤ m₁) :
    ∃ ac ∈ Ioc (0 : ℝ) (1 + m₁ - n₁), ∀ E Z σ₀ T C a : ℝ,
      0 < E → 0 < Z → 0 < σ₀ → 0 < T → 0 < C → 0 ≤ a →
        (MonotoneOn (fun A => nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ (a * σ₀)) (Ioi 0) ↔
          ac ≤ a) := by
  set S : Set ℝ := {a | 0 ≤ a ∧ ∀ x ∈ Ioo (0 : ℝ) 1, n₁ * constraintKernel n n₁ m₁ x a
        ≤ (x ^ (1 - n) - 1) / (n - 1) * x ^ n * x ^ (m₁ - n * n₁)} with hS
  have hiff : ∀ E Z σ₀ T C a : ℝ, 0 < E → 0 < Z → 0 < σ₀ → 0 < T → 0 < C → 0 ≤ a →
      (MonotoneOn (fun A => nortonConstrainedDamage E A n Z σ₀ T C n₁ m₁ (a * σ₀)) (Ioi 0) ↔
        a ∈ S) := by
    intro E Z σ₀ T C a hE hZ hσ₀ hT hC ha
    rw [damage_mono_iff_masterCurve_antitone hE hn hZ hσ₀ hT hC,
      masterCurveConstrained_antitone_iff hn]
    exact ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩
  have hone : (0 : ℝ) < 1 := one_pos
  -- the value of `H2` is in the set, and no constraint is not
  have htop : 1 + m₁ - n₁ ∈ S := by
    rw [← hiff 1 1 1 1 1 _ hone hone hone hone hone (by linarith)]
    exact (nortonConstrainedDamage_strictMono_A hone hn hone hone hone hone hn₁1
      (by linarith) (by linarith)).monotoneOn
  have hzero : (0 : ℝ) ∉ S := by
    rw [← hiff 1 1 1 1 1 0 hone hone hone hone hone le_rfl]
    intro hmono
    obtain ⟨Astar, hAs, -, hanti⟩ := nortonSmdeDamage_unimodal_A (n := n) (n₁ := n₁) (m₁ := m₁)
      hone hn hone hone hone hone hn₁ hn₁1 hm₁
    have heq : ∀ A, nortonConstrainedDamage 1 A n 1 1 1 1 n₁ m₁ (0 * 1)
        = nortonSmdeDamage 1 A n 1 1 1 1 n₁ m₁ := by
      intro A
      simp [nortonConstrainedDamage, nortonSmdeDamage, dwellDamage, damageRate, smdeConstrained]
    have hlt : Astar < Astar + 1 := by linarith
    have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hlt.le) hlt
    have h2 := hmono (show Astar ∈ Ioi 0 from hAs) (show Astar + 1 ∈ Ioi 0 from hAs.trans hlt)
      hlt.le
    simp only [heq] at h1 h2
    linarith
  have hclosed : IsClosed S := by
    have : S = Ici 0 ∩ ⋂ x ∈ Ioo (0 : ℝ) 1, {a | n₁ * constraintKernel n n₁ m₁ x a
        ≤ (x ^ (1 - n) - 1) / (n - 1) * x ^ n * x ^ (m₁ - n * n₁)} := by
      ext a
      simp [hS]
    rw [this]
    exact isClosed_Ici.inter (isClosed_biInter fun x hx =>
      isClosed_le (continuous_const.mul (constraintKernel_continuous n n₁ m₁ hx)) continuous_const)
  have hbdd : BddBelow S := ⟨0, fun a ha => ha.1⟩
  have hmem : sInf S ∈ S := hclosed.csInf_mem ⟨_, htop⟩ hbdd
  refine ⟨sInf S, ⟨lt_of_le_of_ne hmem.1 fun h => hzero (h ▸ hmem), csInf_le hbdd htop⟩, ?_⟩
  intro E Z σ₀ T C a hE hZ hσ₀ hT hC ha
  rw [hiff E Z σ₀ T C a hE hZ hσ₀ hT hC ha]
  refine ⟨fun h => csInf_le hbdd h, fun h => ⟨ha, fun x hx => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (constraintKernel_antitone n n₁ m₁ hx h) hn₁.le).trans
    (hmem.2 x hx)

end Part1
