module

public import Part1.Defs
public import Part1.Comparison

/-!
# Topic 1, Parts A–C — the relaxation equation and the follow-up factor `Z`

* Part A — basic facts about a dwell: uniqueness, bounds, the creep-strain relation, the
  Norton closed form.
* Part B — monotonicity. `B0` is the master lemma: lower follow-up, a faster creep law and a
  lower start-of-dwell stress each give a lower stress history. `B1`–`B4` are the consequences
  for a constant follow-up factor.
* Part C — a follow-up factor that varies during the dwell.

Everything here is proved (no `sorry`). The only tool is the comparison principle in
`Comparison.lean`.
-/

@[expose] public section

open Set Filter Topology

namespace Part1

/-! ## Part A — basic facts about a dwell -/

/-- A dwell history restricted to a shorter dwell is a dwell history. -/
theorem IsDwell.mono {E σ₀ T T' : ℝ} {Z f σ : ℝ → ℝ} (h : IsDwell E Z f σ₀ T σ) (hT : T' ≤ T) :
    IsDwell E Z f σ₀ T' σ :=
  ⟨h.init, h.cont.mono (Icc_subset_Icc_right hT), fun t ht => h.deriv t ⟨ht.1, ht.2.trans_le hT⟩⟩

/-- **A1 (uniqueness).** With a monotone creep law, a dwell has at most one stress history.
No Lipschitz condition is needed: relaxation is dissipative. -/
theorem dwell_unique {E σ₀ T : ℝ} {Z f σ σ' : ℝ → ℝ}
    (hE : 0 < E) (hZ : ∀ t ∈ Ico 0 T, 0 < Z t) (hf : Monotone f)
    (h : IsDwell E Z f σ₀ T σ) (h' : IsDwell E Z f σ₀ T σ') :
    EqOn σ σ' (Icc 0 T) := by
  have key : ∀ {u v : ℝ → ℝ}, IsDwell E Z f σ₀ T u → IsDwell E Z f σ₀ T v →
      ∀ t ∈ Icc 0 T, u t ≤ v t := by
    intro u v hu hv
    refine comparison hu.cont hu.deriv hv.cont hv.deriv (by rw [hu.init, hv.init]) ?_
    intro t ht hlt
    have h1 : f (v t) ≤ f (u t) := hf hlt.le
    have h2 : 0 ≤ E / Z t := (div_pos hE (hZ t ht)).le
    have := mul_le_mul_of_nonneg_left h1 h2
    linarith
  intro t ht
  exact le_antisymm (key h h' t ht) (key h' h t ht)

/-- **A2b (bounds, general form).** If the creep law vanishes at a stress `σeq` (zero for an
ordinary creep law, the primary-load stress in the model with primary load) and the dwell
starts at or above it, the stress stays in `[σeq, σ₀]` and never increases. -/
theorem dwell_bounds_of_eq {E σeq σ₀ T : ℝ} {Z f σ : ℝ → ℝ}
    (hE : 0 < E) (hZ : ∀ t ∈ Ico 0 T, 0 < Z t) (hf : Monotone f) (hfeq : f σeq = 0)
    (hσ₀ : σeq ≤ σ₀) (h : IsDwell E Z f σ₀ T σ) :
    (∀ t ∈ Icc 0 T, σeq ≤ σ t ∧ σ t ≤ σ₀) ∧ AntitoneOn σ (Icc 0 T) := by
  -- lower bound: compare with the constant (equilibrium) solution σeq
  have hlow : ∀ t ∈ Icc 0 T, σeq ≤ σ t := by
    refine comparison (u := fun _ => σeq) (u' := fun _ => 0) continuousOn_const
      (fun t _ => hasDerivWithinAt_const _ _ _) h.cont h.deriv (by simp [h.init, hσ₀]) ?_
    intro t ht hlt
    have h1 : f (σ t) ≤ 0 := hfeq ▸ hf hlt.le
    have h2 : 0 ≤ E / Z t := (div_pos hE (hZ t ht)).le
    have := mul_le_mul_of_nonneg_left h1 h2
    linarith
  -- monotone decrease: on [s, T] compare σ with the constant σ s
  have hanti : AntitoneOn σ (Icc 0 T) := by
    intro s hs t ht hst
    refine comparison (a := s) (b := T) (u := σ) (v := fun _ => σ s)
      (u' := fun r => -(E / Z r) * f (σ r)) (v' := fun _ => 0)
      (h.cont.mono (Icc_subset_Icc_left hs.1))
      (fun r hr => h.deriv r ⟨hs.1.trans hr.1, hr.2⟩)
      continuousOn_const (fun r _ => hasDerivWithinAt_const _ _ _) le_rfl ?_ t ⟨hst, ht.2⟩
    intro r hr _
    have hr' : r ∈ Ico 0 T := ⟨hs.1.trans hr.1, hr.2⟩
    have h1 : 0 ≤ f (σ r) := hfeq ▸ hf (hlow r (Ico_subset_Icc_self hr'))
    have h2 : 0 ≤ E / Z r := (div_pos hE (hZ r hr')).le
    have := mul_nonneg h2 h1
    linarith
  refine ⟨fun t ht => ⟨hlow t ht, ?_⟩, hanti⟩
  have := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  rwa [h.init] at this

/-- **A2 (bounds).** Starting from `σ₀ ≥ 0`, the stress stays in `[0, σ₀]` and never increases
during the dwell. -/
theorem dwell_bounds {E σ₀ T : ℝ} {Z f σ : ℝ → ℝ}
    (hE : 0 < E) (hZ : ∀ t ∈ Ico 0 T, 0 < Z t) (hf : Monotone f) (hf0 : f 0 = 0)
    (hσ₀ : 0 ≤ σ₀) (h : IsDwell E Z f σ₀ T σ) :
    (∀ t ∈ Icc 0 T, 0 ≤ σ t ∧ σ t ≤ σ₀) ∧ AntitoneOn σ (Icc 0 T) :=
  dwell_bounds_of_eq hE hZ hf hf0 hσ₀ h

/-- **A3 (the R5 creep-strain relation).** Under constant follow-up, the creep strain
accumulated by time `t` is `Z·(σ₀ − σ(t))/E`. -/
theorem creepStrain_eq {E Z σ₀ T : ℝ} {f σ : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hf : Continuous f) (h : IsDwell E (fun _ => Z) f σ₀ T σ) :
    ∀ t ∈ Icc 0 T, creepStrain f σ t = Z / E * (σ₀ - σ t) := by
  intro t ht
  have hcont : ContinuousOn σ (Icc 0 t) := h.cont.mono (Icc_subset_Icc_right ht.2)
  have hfc : ContinuousOn (fun s => f (σ s)) (Icc 0 t) := hf.comp_continuousOn hcont
  have hderiv : ∀ x ∈ Ioo 0 t, HasDerivWithinAt σ (-(E / Z) * f (σ x)) (Ioi x) x := fun x hx =>
    (h.deriv x ⟨hx.1.le, hx.2.trans_le ht.2⟩).mono Ioi_subset_Ici_self
  have hint : IntervalIntegrable (fun x => -(E / Z) * f (σ x)) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_const.mul hfc
  -- fundamental theorem of calculus for σ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hderiv hint
  rw [intervalIntegral.integral_const_mul, h.init] at hftc
  unfold creepStrain
  have h1 : E / Z * ∫ s in (0 : ℝ)..t, f (σ s) = σ₀ - σ t := by linarith
  calc ∫ s in (0 : ℝ)..t, f (σ s) = Z / E * (E / Z * ∫ s in (0 : ℝ)..t, f (σ s)) := by
        field_simp
    _ = Z / E * (σ₀ - σ t) := by rw [h1]

/-- For non-negative stress the Norton law is the plain power law. -/
theorem norton_of_nonneg {A n s : ℝ} (hs : 0 ≤ s) : norton A n s = A * s ^ n := by
  unfold norton; simp [hs]

/-- The closed-form Norton relaxation stays strictly positive. -/
theorem nortonRelax_pos {E A n Z σ₀ t : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z)
    (hσ₀ : 0 < σ₀) (ht : 0 ≤ t) : 0 < nortonRelax E A n Z σ₀ t := by
  unfold nortonRelax
  apply Real.rpow_pos_of_pos
  have h1 : 0 < σ₀ ^ (1 - n) := Real.rpow_pos_of_pos hσ₀ _
  have h2 : 0 ≤ (n - 1) * (E * A / Z) * t :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hn.le) (by positivity)) ht
  linarith

/-- **A4 (Norton closed form).** `nortonRelax` solves the dwell equation for Norton creep with
`n > 1`, starting from a positive stress. -/
theorem nortonRelax_isDwell {E A n Z σ₀ T : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) :
    IsDwell E (fun _ => Z) (norton A n) σ₀ T (nortonRelax E A n Z σ₀) := by
  have hn1 : (1 - n) ≠ 0 := by linarith
  have hc : 0 < (n - 1) * (E * A / Z) := mul_pos (by linarith) (div_pos (mul_pos hE hA) hZ)
  have hB : ∀ t, 0 ≤ t → 0 < σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * t := fun t ht => by
    have h1 : 0 < σ₀ ^ (1 - n) := Real.rpow_pos_of_pos hσ₀ _
    have := mul_nonneg hc.le ht
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- initial value
    unfold nortonRelax
    rw [mul_zero, add_zero, ← Real.rpow_mul hσ₀.le, mul_one_div_cancel hn1, Real.rpow_one]
  · -- continuity
    intro t ht
    unfold nortonRelax
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.rpow_const ?_ (Or.inl (hB t ht.1).ne')
    fun_prop
  · -- the ODE
    intro t ht
    have hBt := hB t ht.1
    have hlin : HasDerivAt (fun t : ℝ => σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * t)
        ((n - 1) * (E * A / Z)) t := by
      simpa using ((hasDerivAt_id t).const_mul ((n - 1) * (E * A / Z))).const_add (σ₀ ^ (1 - n))
    have hd := hlin.rpow_const (p := 1 / (1 - n)) (Or.inl hBt.ne')
    have hval : (n - 1) * (E * A / Z) * (1 / (1 - n)) *
        (σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * t) ^ (1 / (1 - n) - 1)
        = -(E / Z) * norton A n (nortonRelax E A n Z σ₀ t) := by
      have hpos : 0 ≤ nortonRelax E A n Z σ₀ t := Real.rpow_nonneg hBt.le _
      rw [norton_of_nonneg hpos]
      unfold nortonRelax
      rw [← Real.rpow_mul hBt.le]
      have hexp : 1 / (1 - n) - 1 = 1 / (1 - n) * n := by field_simp; ring
      rw [hexp]
      have hcoef : (n - 1) * (E * A / Z) * (1 / (1 - n)) = -(E / Z) * A := by
        field_simp
        ring
      rw [hcoef]
      ring
    rw [← hval]
    exact hd.hasDerivWithinAt

/-- **A5 (Norton satisfies the general hypotheses).** It is monotone, continuous and zero at
zero stress, which is what Parts A–C and E ask of a creep law. -/
theorem norton_properties {A n : ℝ} (hA : 0 ≤ A) (hn : 0 < n) :
    Monotone (norton A n) ∧ Continuous (norton A n) ∧ norton A n 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    unfold norton
    split_ifs with hx hy hy
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hn.le) hA
    · exact absurd (hx.trans hxy) hy
    · have hx' : x < 0 := not_le.mp hx
      have h1 : 0 ≤ A * (-x) ^ n := mul_nonneg hA (Real.rpow_nonneg (by linarith) _)
      have h2 : 0 ≤ A * y ^ n := mul_nonneg hA (Real.rpow_nonneg hy _)
      linarith
    · have hy' : y < 0 := not_le.mp hy
      have := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ -y) (by linarith : -y ≤ -x) hn.le) hA
      linarith
  · unfold norton
    refine Continuous.if_le ?_ ?_ continuous_const continuous_id ?_
    · exact continuous_const.mul (Real.continuous_rpow_const hn.le)
    · exact (continuous_const.mul ((Real.continuous_rpow_const hn.le).comp continuous_neg)).neg
    · intro x hx
      have hx0 : x = 0 := hx.symm
      subst hx0
      simp [Real.zero_rpow hn.ne']
  · simp [norton, Real.zero_rpow hn.ne']

/-- **A6 (Norton is strictly increasing)** when `A > 0`. Statement `D3` needs a strictly
increasing creep law. -/
theorem norton_strictMono {A n : ℝ} (hA : 0 < A) (hn : 0 < n) : StrictMono (norton A n) := by
  intro x y hxy
  unfold norton
  split_ifs with hx hy hy
  · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hn) hA
  · exact absurd (hx.trans hxy.le) hy
  · have hx' : x < 0 := not_le.mp hx
    have h1 : 0 < A * (-x) ^ n := mul_pos hA (Real.rpow_pos_of_pos (by linarith) _)
    have h2 : 0 ≤ A * y ^ n := mul_nonneg hA.le (Real.rpow_nonneg hy _)
    linarith
  · have hy' : y < 0 := not_le.mp hy
    have := mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (by linarith : (0 : ℝ) ≤ -y) (by linarith : -y < -x) hn) hA
    linarith

/-! ## Part B — monotonicity -/

/-- **B0 (master lemma).** Compare two dwells. If dwell 1 has the lower follow-up factor at
every instant, the lower start-of-dwell stress, and a creep law that is at least as fast as
that of dwell 2 along dwell 2's stress history, then its stress is lower at every instant.

`σeq` is a stress at which creep law 1 vanishes (zero for an ordinary law, the primary-load
stress for the model with primary load). Law 2 needs no hypothesis of its own. -/
theorem dwell_mono {E σeq σ₀₁ σ₀₂ T : ℝ} {Z₁ Z₂ f₁ f₂ σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : ∀ t ∈ Ico 0 T, 0 < Z₁ t) (hZ : ∀ t ∈ Ico 0 T, Z₁ t ≤ Z₂ t)
    (hf₁ : Monotone f₁) (hfeq : f₁ σeq = 0) (hσeq : σeq ≤ σ₀₁) (hσ₀ : σ₀₁ ≤ σ₀₂)
    (hle : ∀ t ∈ Ico 0 T, f₂ (σ₂ t) ≤ f₁ (σ₂ t))
    (h₁ : IsDwell E Z₁ f₁ σ₀₁ T σ₁) (h₂ : IsDwell E Z₂ f₂ σ₀₂ T σ₂) :
    ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t := by
  have hb₁ := (dwell_bounds_of_eq hE hZ₁ hf₁ hfeq hσeq h₁).1
  refine comparison h₁.cont h₁.deriv h₂.cont h₂.deriv (by rw [h₁.init, h₂.init]; exact hσ₀) ?_
  intro t ht hlt
  -- at an instant where σ₂ < σ₁, dwell 1 relaxes at least as fast as dwell 2
  have hfσ : f₂ (σ₂ t) ≤ f₁ (σ₁ t) := (hle t ht).trans (hf₁ hlt.le)
  have hfpos : 0 ≤ f₁ (σ₁ t) := hfeq ▸ hf₁ (hb₁ t (Ico_subset_Icc_self ht)).1
  have hZ₁t : 0 < Z₁ t := hZ₁ t ht
  have hdiv : E / Z₂ t ≤ E / Z₁ t := div_le_div_of_nonneg_left hE.le hZ₁t (hZ t ht)
  have hpos : 0 ≤ E / Z₂ t := (div_pos hE (hZ₁t.trans_le (hZ t ht))).le
  have key : E / Z₂ t * f₂ (σ₂ t) ≤ E / Z₁ t * f₁ (σ₁ t) :=
    calc E / Z₂ t * f₂ (σ₂ t) ≤ E / Z₂ t * f₁ (σ₁ t) := mul_le_mul_of_nonneg_left hfσ hpos
      _ ≤ E / Z₁ t * f₁ (σ₁ t) := mul_le_mul_of_nonneg_right hdiv hfpos
  linarith

/-- A stress-monotone quantity evaluated along a non-increasing stress history is integrable
in time. No continuity of the quantity is needed. -/
theorem intervalIntegrable_comp_of_antitoneOn {a b T c d : ℝ} {h σ : ℝ → ℝ}
    (hh : MonotoneOn h (Icc a b)) (hσ : AntitoneOn σ (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, σ t ∈ Icc a b) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ T) :
    IntervalIntegrable (fun t => h (σ t)) MeasureTheory.volume c d := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hcd]
  intro s hs t ht hst
  have hs' : s ∈ Icc 0 T := ⟨hc.trans hs.1, hs.2.trans hd⟩
  have ht' : t ∈ Icc 0 T := ⟨hc.trans ht.1, ht.2.trans hd⟩
  exact hh (hm t ht') (hm s hs') (hσ hs' ht' hst)

/-- If one non-increasing stress history lies below another, every stress-monotone quantity
integrates to less along it. -/
theorem integral_comp_mono {a b T : ℝ} {h σ₁ σ₂ : ℝ → ℝ} (hT : 0 ≤ T)
    (hh : MonotoneOn h (Icc a b))
    (hσ₁ : AntitoneOn σ₁ (Icc 0 T)) (hσ₂ : AntitoneOn σ₂ (Icc 0 T))
    (hm₁ : ∀ t ∈ Icc 0 T, σ₁ t ∈ Icc a b) (hm₂ : ∀ t ∈ Icc 0 T, σ₂ t ∈ Icc a b)
    (hle : ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t) :
    ∫ t in (0 : ℝ)..T, h (σ₁ t) ≤ ∫ t in (0 : ℝ)..T, h (σ₂ t) := by
  refine intervalIntegral.integral_mono_on hT
    (intervalIntegrable_comp_of_antitoneOn hh hσ₁ hm₁ le_rfl hT le_rfl)
    (intervalIntegrable_comp_of_antitoneOn hh hσ₂ hm₂ le_rfl hT le_rfl) ?_
  intro t ht
  exact hh (hm₁ t ht) (hm₂ t ht) (hle t ht)

/-- **B1 (stress is monotone in Z).** More elastic follow-up means the stress is at least as
high at every instant of the dwell. -/
theorem stress_mono_Z {E Z₁ Z₂ σ₀ T : ℝ} {f σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hf : Monotone f) (hf0 : f 0 = 0)
    (hσ₀ : 0 ≤ σ₀)
    (h₁ : IsDwell E (fun _ => Z₁) f σ₀ T σ₁) (h₂ : IsDwell E (fun _ => Z₂) f σ₀ T σ₂) :
    ∀ t ∈ Icc 0 T, σ₁ t ≤ σ₂ t :=
  dwell_mono hE (fun _ _ => hZ₁) (fun _ _ => hZ) hf hf0 hσ₀ le_rfl (fun _ _ => le_rfl) h₁ h₂

/-- **B2 (any stress-monotone rate integrates to more).** If `h` (a creep rate, a damage rate,
…) is non-decreasing in stress, its integral over the dwell is non-decreasing in `Z`. -/
theorem integral_mono_Z {E Z₁ Z₂ σ₀ T : ℝ} {f h σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hf : Monotone f) (hf0 : f 0 = 0)
    (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T) (hh : MonotoneOn h (Icc 0 σ₀))
    (h₁ : IsDwell E (fun _ => Z₁) f σ₀ T σ₁) (h₂ : IsDwell E (fun _ => Z₂) f σ₀ T σ₂) :
    ∫ t in (0 : ℝ)..T, h (σ₁ t) ≤ ∫ t in (0 : ℝ)..T, h (σ₂ t) := by
  obtain ⟨hb₁, ha₁⟩ := dwell_bounds hE (fun _ _ => hZ₁) hf hf0 hσ₀ h₁
  obtain ⟨hb₂, ha₂⟩ := dwell_bounds hE (fun _ _ => hZ₁.trans_le hZ) hf hf0 hσ₀ h₂
  exact integral_comp_mono hT hh ha₁ ha₂ hb₁ hb₂ (stress_mono_Z hE hZ₁ hZ hf hf0 hσ₀ h₁ h₂)

/-- **B3 (creep strain per dwell is monotone in Z).** -/
theorem creepStrain_mono_Z {E Z₁ Z₂ σ₀ T : ℝ} {f σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hf : Monotone f) (hf0 : f 0 = 0)
    (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T)
    (h₁ : IsDwell E (fun _ => Z₁) f σ₀ T σ₁) (h₂ : IsDwell E (fun _ => Z₂) f σ₀ T σ₂) :
    creepStrain f σ₁ T ≤ creepStrain f σ₂ T :=
  integral_mono_Z hE hZ₁ hZ hf hf0 hσ₀ hT (hf.monotoneOn _) h₁ h₂

/-- **B4 (damage per dwell is monotone in Z)**, for any ductility law whose damage rate
`ε̇/ε_f` is non-decreasing in stress. Part E (`E4`, `E5`, `E8`) gives the exact SMDE
condition. -/
theorem dwellDamage_mono_Z {E Z₁ Z₂ σ₀ T : ℝ} {f σ₁ σ₂ : ℝ → ℝ} {εf : ℝ → ℝ → ℝ}
    (hE : 0 < E) (hZ₁ : 0 < Z₁) (hZ : Z₁ ≤ Z₂) (hf : Monotone f) (hf0 : f 0 = 0)
    (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T)
    (hg : MonotoneOn (damageRate εf f) (Icc 0 σ₀))
    (h₁ : IsDwell E (fun _ => Z₁) f σ₀ T σ₁) (h₂ : IsDwell E (fun _ => Z₂) f σ₀ T σ₂) :
    dwellDamage εf f σ₁ T ≤ dwellDamage εf f σ₂ T :=
  integral_mono_Z hE hZ₁ hZ hf hf0 hσ₀ hT hg h₁ h₂

/-! ## Part C — time-varying follow-up `Z(t)` -/

/-- **C1 (sandwich).** If the follow-up factor varies in time but stays in `[Zlo, Zhi]`, the
stress lies between the constant-`Zlo` and constant-`Zhi` histories at every instant. -/
theorem stress_sandwich {E Zlo Zhi σ₀ T : ℝ} {Z f σ σlo σhi : ℝ → ℝ}
    (hE : 0 < E) (hZlo : 0 < Zlo) (hZ : ∀ t ∈ Ico 0 T, Zlo ≤ Z t ∧ Z t ≤ Zhi)
    (hf : Monotone f) (hf0 : f 0 = 0) (hσ₀ : 0 ≤ σ₀)
    (h : IsDwell E Z f σ₀ T σ) (hlo : IsDwell E (fun _ => Zlo) f σ₀ T σlo)
    (hhi : IsDwell E (fun _ => Zhi) f σ₀ T σhi) :
    ∀ t ∈ Icc 0 T, σlo t ≤ σ t ∧ σ t ≤ σhi t := by
  have hZpos : ∀ t ∈ Ico 0 T, 0 < Z t := fun t ht => hZlo.trans_le (hZ t ht).1
  have lower := dwell_mono hE (fun _ _ => hZlo) (fun t ht => (hZ t ht).1) hf hf0 hσ₀ le_rfl
    (fun _ _ => le_rfl) hlo h
  have upper := dwell_mono hE hZpos (fun t ht => (hZ t ht).2) hf hf0 hσ₀ le_rfl
    (fun _ _ => le_rfl) h hhi
  exact fun t ht => ⟨lower t ht, upper t ht⟩

/-- **C2 (a constant upper-bound Z is conservative).** Creep strain, damage and any other
stress-monotone integral for the time-varying case are bounded by the constant-`Zhi` case
(and bounded below by the constant-`Zlo` case). -/
theorem integral_sandwich {E Zlo Zhi σ₀ T : ℝ} {Z f h σ σlo σhi : ℝ → ℝ}
    (hE : 0 < E) (hZlo : 0 < Zlo) (hZ : ∀ t ∈ Ico 0 T, Zlo ≤ Z t ∧ Z t ≤ Zhi)
    (hf : Monotone f) (hf0 : f 0 = 0) (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T)
    (hh : MonotoneOn h (Icc 0 σ₀))
    (h' : IsDwell E Z f σ₀ T σ) (hlo : IsDwell E (fun _ => Zlo) f σ₀ T σlo)
    (hhi : IsDwell E (fun _ => Zhi) f σ₀ T σhi) :
    (∫ t in (0 : ℝ)..T, h (σlo t)) ≤ (∫ t in (0 : ℝ)..T, h (σ t)) ∧
      (∫ t in (0 : ℝ)..T, h (σ t)) ≤ (∫ t in (0 : ℝ)..T, h (σhi t)) := by
  rcases hT.eq_or_lt with hT0 | hTpos
  · subst hT0; simp
  have hZhi : 0 < Zhi := hZlo.trans_le ((hZ 0 ⟨le_rfl, hTpos⟩).1.trans (hZ 0 ⟨le_rfl, hTpos⟩).2)
  have hZpos : ∀ t ∈ Ico 0 T, 0 < Z t := fun t ht => hZlo.trans_le (hZ t ht).1
  obtain ⟨hb, ha⟩ := dwell_bounds hE hZpos hf hf0 hσ₀ h'
  obtain ⟨hblo, halo⟩ := dwell_bounds hE (fun _ _ => hZlo) hf hf0 hσ₀ hlo
  obtain ⟨hbhi, hahi⟩ := dwell_bounds hE (fun _ _ => hZhi) hf hf0 hσ₀ hhi
  have hs := stress_sandwich hE hZlo hZ hf hf0 hσ₀ h' hlo hhi
  exact ⟨integral_comp_mono hT hh halo ha hblo hb (fun t ht => (hs t ht).1),
    integral_comp_mono hT hh ha hahi hb hbhi (fun t ht => (hs t ht).2)⟩

/-- **B5 (neglecting relaxation is an upper bound).** Whatever the follow-up factor does during
the dwell, the integral of a stress-monotone rate `h` is at most `T·h(σ₀)`, its value for a
stress that does not relax. -/
theorem integral_le_no_relaxation {E σ₀ T : ℝ} {Z f h σ : ℝ → ℝ}
    (hE : 0 < E) (hZ : ∀ t ∈ Ico 0 T, 0 < Z t) (hf : Monotone f) (hf0 : f 0 = 0)
    (hσ₀ : 0 ≤ σ₀) (hT : 0 ≤ T) (hh : MonotoneOn h (Icc 0 σ₀)) (h' : IsDwell E Z f σ₀ T σ) :
    ∫ t in (0 : ℝ)..T, h (σ t) ≤ T * h σ₀ := by
  obtain ⟨hb, ha⟩ := dwell_bounds hE hZ hf hf0 hσ₀ h'
  have := intervalIntegral.integral_mono_on hT
    (intervalIntegrable_comp_of_antitoneOn hh ha hb le_rfl hT le_rfl)
    (intervalIntegrable_const (c := h σ₀))
    (fun t ht => hh (hb t ht) ⟨hσ₀, le_rfl⟩ (hb t ht).2)
  simpa using this

end Part1
