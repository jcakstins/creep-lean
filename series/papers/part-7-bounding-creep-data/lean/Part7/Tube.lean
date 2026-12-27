module

public import Part7.Continuum

/-!
# A thick tube under pressure

A long tube with the inner radius `a` and the outer radius `b` holds the pressure `p`. The material
does not change volume, the tube does not grow longer, and strains are small. These three facts
leave it one displacement, so two runs bound every material at every radius. The stress that
matters is the hoop stress less the radial stress.

| Part | Content |
|---|---|
| H | from the equations of the tube to two runs, and the steady state for a power law |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part7

/-- **A long thick tube under internal pressure `p`**, incompressible and in plane strain. At
radius `r`, `u` is the radial displacement, `σr` and `σθ` are the radial and the hoop stress and
`c` is the hoop creep strain. The radial strain is `du/dr` and the hoop strain is `u / r`. The
elastic hoop strain `3 / (4 E) * (σθ - σr)` is Hooke's law at Poisson's ratio 1/2 with the axial
stress halfway between the other two, which `H3` proves. -/
structure IsTube (a b E : ℝ) (p : ℝ → ℝ) (T : ℝ) (u σr σθ c : ℝ → ℝ → ℝ) : Prop where
  incompressible : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc a b,
    HasDerivWithinAt (fun r => u r t) (-(u r t / r)) (Icc a b) r
  equil : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc a b,
    HasDerivWithinAt (fun r => σr r t) ((σθ r t - σr r t) / r) (Icc a b) r
  inner : ∀ t ∈ Icc 0 T, σr a t = -p t
  outer : ∀ t ∈ Icc 0 T, σr b t = 0
  hoop : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc a b, u r t / r = 3 / (4 * E) * (σθ r t - σr r t) + c r t
  integrable : ∀ t ∈ Icc 0 T,
    IntervalIntegrable (fun r => (σθ r t - σr r t) / r) volume a b

section
variable {a b E T : ℝ} {p : ℝ → ℝ} {u σr σθ c : ℝ → ℝ → ℝ}

/-- **H1 (the strain of a tube has one shape).** The hoop strain falls with the square of the
radius: at radius `r` it is `(a / r) ^ 2` times that at the bore. So the bore strain follows from
the outside diameter that a test measures. -/
theorem IsTube.hoopStrain_eq (ha : 0 < a) (h : IsTube a b E p T u σr σθ c) {t : ℝ}
    (ht : t ∈ Icc 0 T) {r : ℝ} (hr : r ∈ Icc a b) :
    u r t / r = u a t / a * (a / r) ^ 2 := by
  have hpos : ∀ x ∈ Icc a b, 0 < x := fun x hx => ha.trans_le hx.1
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun r => r * u r t) 0 (Icc a b) x := by
    intro x hx
    refine ((hasDerivWithinAt_id x _).mul (h.incompressible t ht x hx)).congr_deriv ?_
    have := (hpos x hx).ne'
    simp only [id]
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) r hr
  have h1 := (hpos r hr).ne'
  have h2 := ha.ne'
  field_simp
  linear_combination hconst

/-- **H2 (the load of a tube).** Equilibrium of a tube is one equation: the pressure is the
integral of the hoop stress less the radial stress, over the radius. -/
theorem IsTube.pressure_eq (hab : a ≤ b) (h : IsTube a b E p T u σr σθ c) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∫ r in a..b, (σθ r t - σr r t) / r = p t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun x hx => (h.equil t ht x hx).continuousWithinAt)
    (fun x hx => ((h.equil t ht x (Ioo_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem (Ioo_subset_Ico_self hx))).Ioi_of_Ici) (h.integrable t ht),
    h.inner t ht, h.outer t ht]
  ring

/-- **H7 (closed ends).** With the axial stress halfway between the other two, the axial force in
the wall is the pressure times the area of the bore, whatever the material. This is the pull on
closed ends. So a tube with closed ends does not grow longer, and the assumption of no axial strain
holds for it. -/
theorem IsTube.axial_force (ha : 0 < a) (hab : a ≤ b) (h : IsTube a b E p T u σr σθ c) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    ∫ r in a..b, (σr r t + σθ r t) / 2 * (2 * Real.pi * r) = p t * (Real.pi * a ^ 2) := by
  have hpos : ∀ x ∈ Icc a b, 0 < x := fun x hx => ha.trans_le hx.1
  have hσ : ContinuousOn (fun r => σr r t) (Icc a b) :=
    fun x hx => (h.equil t ht x hx).continuousWithinAt
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun r => Real.pi * (r ^ 2 * σr r t))
      ((σr x t + σθ x t) / 2 * (2 * Real.pi * x)) (Icc a b) x := by
    intro x hx
    refine ((((hasDerivWithinAt_id x _).pow 2).mul (h.equil t ht x hx)).const_mul
      Real.pi).congr_deriv ?_
    have := (hpos x hx).ne'
    simp only [Pi.pow_apply, id]
    field_simp
    ring
  have hint : IntervalIntegrable (fun r => (σr r t + σθ r t) / 2 * (2 * Real.pi * r))
      volume a b := by
    have h1 : IntervalIntegrable (fun r => 2 * Real.pi * r * σr r t) volume a b :=
      ((continuousOn_const.mul continuousOn_id).mul
        (by rwa [uIcc_of_le hab])).intervalIntegrable
    have h2 := (h.integrable t ht).continuousOn_mul
      (g := fun r => Real.pi * r ^ 2) (by fun_prop)
    refine (h1.add h2).congr fun r hr => ?_
    rw [uIoc_of_le hab] at hr
    have := (hpos r (Ioc_subset_Icc_self hr)).ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => ((hd x (Ioo_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem (Ioo_subset_Ico_self hx))).Ioi_of_Ici) hint,
    h.inner t ht, h.outer t ht]
  ring

end

/-! ## The flow rule in plane strain -/

/-- **H3 (no axial creep).** Let `d` be the axial stress less the mean of the other two. In plane
strain at Poisson's ratio 1/2 the axial strain `d / E + cz` is zero, and an isotropic flow rule
gives the axial creep rate `g * d` with `g` not negative. Then the axial creep strain stays zero
and the axial stress stays halfway between the other two. -/
theorem axial_creep_zero {E T : ℝ} {g d cz : ℝ → ℝ} (hE : 0 < E) (hg : ∀ t ∈ Ico 0 T, 0 ≤ g t)
    (hstrain : ∀ t ∈ Icc 0 T, d t / E + cz t = 0) (hc : ContinuousOn cz (Icc 0 T))
    (hrate : ∀ t ∈ Ico 0 T, HasDerivWithinAt cz (g t * d t) (Ici t) t) (h0 : cz 0 = 0) :
    ∀ t ∈ Icc 0 T, cz t = 0 ∧ d t = 0 := by
  have hd : ∀ t ∈ Icc 0 T, d t = -(E * cz t) := by
    intro t ht
    have := hstrain t ht
    field_simp at this
    linarith
  -- neither `cz` nor `-cz` can grow while it is positive
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ t ∈ Icc 0 T, s * cz t ≤ 0 := by
    intro s hs
    have hsq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine family_le_of_max_nonincreasing (ι := Unit) (h := fun _ t => s * cz t)
      (h' := fun _ t => s * (g t * d t)) (M := 0) (fun _ => continuousOn_const.mul hc)
      (fun _ t ht => (hrate t ht).const_mul s) (fun _ => by simp [h0]) (fun t ht _ _ hpos => ?_) ()
    rw [hd t (Ico_subset_Icc_self ht)]
    have := mul_nonneg (mul_nonneg (hg t ht) hE.le) hpos.le
    linarith
  intro t ht
  have h1 : cz t = 0 := by linarith [key 1 (Or.inl rfl) t ht, key (-1) (Or.inr rfl) t ht]
  exact ⟨h1, by rw [hd t ht, h1]; ring⟩

/-- The equivalent stress of von Mises for three principal stresses. -/
noncomputable def vonMises (σr σθ σz : ℝ) : ℝ :=
  √(((σr - σθ) ^ 2 + (σθ - σz) ^ 2 + (σz - σr) ^ 2) / 2)

/-- The hoop creep rate of the isotropic flow rule, for the uniaxial creep curve `f`: 3/2 times
`f q / q` times the deviator of the hoop stress, `q` the equivalent stress. -/
noncomputable def hoopFlow (f : ℝ → ℝ) (σr σθ σz : ℝ) : ℝ :=
  3 / 2 * (f (vonMises σr σθ σz) / vonMises σr σθ σz) * (σθ - (σr + σθ + σz) / 3)

/-- The hoop creep rate of a tube as a function of `s`, the hoop stress less the radial stress. -/
noncomputable def tubeCurve (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  3 / 4 * (f (√3 / 2 * |s|) / (√3 / 2 * |s|)) * s

theorem tubeCurve_of_nonneg {f : ℝ → ℝ} (h0 : f 0 = 0) {s : ℝ} (hs : 0 ≤ s) :
    tubeCurve f s = √3 / 2 * f (√3 / 2 * s) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [tubeCurve, h0]
  · have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have : √3 ≠ 0 := by positivity
    rw [tubeCurve, abs_of_pos hs]
    field_simp
    linear_combination (-4 * f (√3 * s / 2)) * h3

theorem tubeCurve_neg (f : ℝ → ℝ) (s : ℝ) : tubeCurve f (-s) = -tubeCurve f s := by
  simp [tubeCurve]

/-- **H4 (a uniaxial creep curve gives a curve for the tube).** With the axial stress halfway
between the radial and the hoop stress, the equivalent stress is `√3 / 2` times their difference,
and the hoop creep rate depends on that difference only. If the uniaxial creep rate is zero at zero
stress and does not decrease with stress, neither does the hoop creep rate. -/
theorem tube_flow {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : MonotoneOn f (Ici 0)) :
    (∀ σr σθ, vonMises σr σθ ((σr + σθ) / 2) = √3 / 2 * |σθ - σr|) ∧
      (∀ σr σθ, hoopFlow f σr σθ ((σr + σθ) / 2) = tubeCurve f (σθ - σr)) ∧
      Monotone (tubeCurve f) := by
  have hq : ∀ σr σθ, vonMises σr σθ ((σr + σθ) / 2) = √3 / 2 * |σθ - σr| := by
    intro σr σθ
    have e : ((σr - σθ) ^ 2 + (σθ - (σr + σθ) / 2) ^ 2 + ((σr + σθ) / 2 - σr) ^ 2) / 2 =
        (√3 / 2 * |σθ - σr|) ^ 2 := by
      rw [mul_pow, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [vonMises, e, Real.sqrt_sq (by positivity)]
  have h3 : 0 < √3 := by positivity
  have hnn : ∀ s, 0 ≤ s → 0 ≤ tubeCurve f s := by
    intro s hs
    rw [tubeCurve_of_nonneg h0 hs]
    have : f 0 ≤ f (√3 / 2 * s) := hf self_mem_Ici (mem_Ici.2 (by positivity)) (by positivity)
    rw [h0] at this
    positivity
  have hpos : ∀ s s', 0 ≤ s → s ≤ s' → tubeCurve f s ≤ tubeCurve f s' := by
    intro s s' hs hss
    have hs' := hs.trans hss
    rw [tubeCurve_of_nonneg h0 hs, tubeCurve_of_nonneg h0 hs']
    have : f (√3 / 2 * s) ≤ f (√3 / 2 * s') :=
      hf (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) (by gcongr)
    gcongr
  refine ⟨hq, fun σr σθ => ?_, fun s s' hss => ?_⟩
  · rw [hoopFlow, tubeCurve, hq]
    ring
  · rcases le_total 0 s with hs | hs
    · exact hpos s s' hs hss
    · rcases le_total 0 s' with hs' | hs'
      · have h1 := hnn (-s) (by linarith)
        rw [tubeCurve_neg] at h1
        linarith [hnn s' hs']
      · have h1 := hpos (-s') (-s) (by linarith) (by linarith)
        rw [tubeCurve_neg, tubeCurve_neg] at h1
        linarith

/-! ## Two runs -/

section
variable {a b E T : ℝ} {p : ℝ → ℝ} {u σr σθ c : ℝ → ℝ → ℝ}

/-- A tube is a continuous body with one displacement. -/
theorem IsTube.isOneParameterBody (ha : 0 < a) (hab : a ≤ b) (hE : 0 < E)
    (h : IsTube a b E p T u σr σθ c) :
    IsOneParameterBody (X := Icc a b) (Measure.comap Subtype.val volume)
      (fun _ => 4 * E / 3) (fun x => x) (fun x => 1 / (x : ℝ) ^ 2) p (fun _ _ => 0) T
      (fun t => a * u a t) (fun x t => σθ x t - σr x t) (fun x t => c x t) := by
  have hpos : ∀ x : Icc a b, 0 < (x : ℝ) := fun x => ha.trans_le x.property.1
  have e : ∀ t, ∀ x : Icc a b, (x : ℝ) * (1 / (x : ℝ) ^ 2) * (σθ x t - σr x t) =
      (σθ x t - σr x t) / x := by
    intro t x
    have := (hpos x).ne'
    field_simp
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun x t ht => ?_⟩
  · simp only [e]
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 (h.integrable t ht)
    rw [IntegrableOn, ← map_comap_subtypeVal measurableSet_Icc] at h1
    exact (MeasurableEmbedding.subtypeVal measurableSet_Icc).integrable_map_iff.1 h1
  · simp only [e]
    rw [integral_subtype_comap measurableSet_Icc (fun r => (σθ r t - σr r t) / r),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, h.pressure_eq hab ht]
  · have h1 := h.hoop t ht x x.property
    have h2 := h.hoopStrain_eq ha ht x.property
    have h3 := (hpos x).ne'
    have h4 := ha.ne'
    have h5 : a * u a t * (1 / (x : ℝ) ^ 2) = u a t / a * (a / x) ^ 2 := by
      field_simp
    have h6 : (σθ x t - σr x t) / (4 * E / 3) = 3 / (4 * E) * (σθ x t - σr x t) := by
      field_simp
    change (σθ x t - σr x t) / (4 * E / 3) + c x t + 0 = 1 / (x : ℝ) ^ 2 * (a * u a t)
    rw [h6, add_zero, mul_comm (1 / (x : ℝ) ^ 2), h5, ← h2, h1]

/-- **H5 (two runs bound every material in a tube).** Let the hoop creep rate at each radius lie
between a slow curve `lo` and a fast curve `hi` of the hoop stress less the radial stress, neither
of which decreases. The pressure may vary with time, and creep rates are bounded by `M`. Then the
hoop creep strain and the total hoop strain at every radius lie between those of the slow run and
the fast run at every instant. -/
theorem tube_mem_two_runs {lo hi : ℝ → ℝ → ℝ → ℝ} {M : ℝ}
    {r rLo rHi uLo uHi σrLo σrHi σθLo σθHi cLo cHi : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hE : 0 < E)
    (hlo : ∀ x ∈ Icc a b, ∀ t ∈ Ico 0 T, Monotone (lo x t))
    (hhi : ∀ x ∈ Icc a b, ∀ t ∈ Ico 0 T, Monotone (hi x t))
    (s : IsTube a b E p T u σr σθ c) (sL : IsTube a b E p T uLo σrLo σθLo cLo)
    (sH : IsTube a b E p T uHi σrHi σθHi cHi)
    (h : IsHistory T (fun x : Icc a b => c x) (fun x => r x))
    (hL : IsHistory T (fun x : Icc a b => cLo x) (fun x => rLo x))
    (hH : IsHistory T (fun x : Icc a b => cHi x) (fun x => rHi x))
    (hband : ∀ x ∈ Icc a b, ∀ t ∈ Ico 0 T,
      r x t ∈ Icc (lo x t (σθ x t - σr x t)) (hi x t (σθ x t - σr x t)))
    (hrL : ∀ x ∈ Icc a b, ∀ t ∈ Ico 0 T, rLo x t = lo x t (σθLo x t - σrLo x t))
    (hrH : ∀ x ∈ Icc a b, ∀ t ∈ Ico 0 T, rHi x t = hi x t (σθHi x t - σrHi x t))
    (hM : ∀ x ∈ Icc a b, ∀ t ∈ Ico 0 T, |r x t| ≤ M ∧ |rLo x t| ≤ M ∧ |rHi x t| ≤ M)
    (h0L : ∀ x ∈ Icc a b, cLo x 0 = c x 0) (h0H : ∀ x ∈ Icc a b, cHi x 0 = c x 0) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 T,
      c x t ∈ Icc (cLo x t) (cHi x t) ∧ u x t / x ∈ Icc (uLo x t / x) (uHi x t / x) := by
  have hpos : ∀ x : Icc a b, 0 < (x : ℝ) := fun x => ha.trans_le x.property.1
  -- a continuous function on the wall has a finite integral
  have hint : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      Integrable (fun x : Icc a b => g x) (Measure.comap Subtype.val volume) := by
    intro g hg
    have h1 := hg.integrableOn_Icc (μ := volume)
    rw [IntegrableOn, ← map_comap_subtypeVal measurableSet_Icc] at h1
    exact (MeasurableEmbedding.subtypeVal measurableSet_Icc).integrable_map_iff.1 h1
  have hne : ∀ x ∈ Icc a b, x ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (hpos ⟨x, hx⟩).ne'
  have hcont : ContinuousOn (fun x : ℝ => x * (1 / x ^ 2) ^ 2 * (4 * E / 3)) (Icc a b) := by
    fun_prop (disch := assumption)
  have hcont' : ContinuousOn (fun x : ℝ => x * (1 / x ^ 2) * (4 * E / 3) * (2 * M)) (Icc a b) := by
    fun_prop (disch := assumption)
  have hK : 0 < ∫ x : Icc a b, (x : ℝ) * (1 / (x : ℝ) ^ 2) ^ 2 * (4 * E / 3)
      ∂(Measure.comap Subtype.val volume) := by
    rw [integral_subtype_comap measurableSet_Icc fun x : ℝ => x * (1 / x ^ 2) ^ 2 * (4 * E / 3),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.intervalIntegrable_of_Icc hab.le) (fun x hx => ?_) hab
    have := ha.trans hx.1
    positivity
  have key := body_mem_two_runs (M := fun _ => 2 * M) (lo := fun x : Icc a b => lo x)
    (hi := fun x : Icc a b => hi x) (fun _ => by positivity) (fun x => (hpos x).le)
    (fun x => by positivity) (hint _ hcont) hK (fun x => hlo x x.property)
    (fun x => hhi x x.property)
    (s.isOneParameterBody ha hab.le hE) (sL.isOneParameterBody ha hab.le hE)
    (sH.isOneParameterBody ha hab.le hE) h hL hH (fun x => hband x x.property)
    (fun x => hrL x x.property) (fun x => hrH x x.property)
    (fun x t ht => by
      have := hM x x.property t ht
      exact (abs_sub _ _).trans (by linarith))
    (fun x t ht => by
      have := hM x x.property t ht
      exact (abs_sub _ _).trans (by linarith))
    (hint _ hcont') (fun x => h0L x x.property) (fun x => h0H x x.property)
  intro x hx t ht
  refine ⟨key.1 ⟨x, hx⟩ t ht, ?_⟩
  have hw := key.2 t ht
  rw [s.hoopStrain_eq ha ht hx, sL.hoopStrain_eq ha ht hx, sH.hoopStrain_eq ha ht hx]
  have h1 : 0 ≤ (a / x) ^ 2 := sq_nonneg _
  constructor
  · gcongr
    exact le_of_mul_le_mul_left hw.1 ha
  · gcongr
    exact le_of_mul_le_mul_left hw.2 ha

end

/-! ## The steady state for a power law -/

/-- The hoop stress less the radial stress at radius `r`, in the steady state of a tube whose creep
rate is a power `n` of the stress. -/
noncomputable def steadyTube (a b p n r : ℝ) : ℝ :=
  2 * p / n * r ^ (-(2 / n)) / (a ^ (-(2 / n)) - b ^ (-(2 / n)))

/-- **H6 (the steady tube for a power law).** Let the uniaxial creep rate be `A * σ ^ n`. The stress
`steadyTube` balances the pressure, and its hoop creep rate falls with the square of the radius, as
`H1` requires, so it does not change with time. The equivalent stress at the bore is
`√3 / n * p * β ^ (2 / n) / (β ^ (2 / n) - 1)` with `β = b / a`: the formula with which creep tests
of tubes are reduced. -/
theorem steady_tube {a b p n A : ℝ} (ha : 0 < a) (hab : a < b) (hp : 0 < p) (hn : 0 < n) :
    (∫ r in a..b, steadyTube a b p n r / r = p) ∧
      (∀ r ∈ Icc a b, √3 / 2 * (A * (√3 / 2 * steadyTube a b p n r) ^ n) =
        √3 / 2 * (A * (√3 / 2 * steadyTube a b p n a) ^ n) * (a / r) ^ 2) ∧
      √3 / 2 * steadyTube a b p n a =
        √3 / n * p * (b / a) ^ (2 / n) / ((b / a) ^ (2 / n) - 1) := by
  have hb := ha.trans hab
  have hm : 0 < 2 / n := by positivity
  have hD : 0 < a ^ (-(2 / n)) - b ^ (-(2 / n)) :=
    sub_pos.2 (Real.rpow_lt_rpow_of_neg ha hab (by linarith))
  refine ⟨?_, fun r hr => ?_, ?_⟩
  · have e : ∀ r ∈ uIcc a b, steadyTube a b p n r / r =
        2 * p / n / (a ^ (-(2 / n)) - b ^ (-(2 / n))) * r ^ (-(2 / n) - 1) := by
      intro r hr
      rw [uIcc_of_le hab.le] at hr
      have hr0 := ha.trans_le hr.1
      rw [Real.rpow_sub_one hr0.ne', steadyTube]
      ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, by
        rw [uIcc_of_le hab.le]
        exact fun h => absurd h.1 (not_le.2 ha)⟩)]
    have h1 : -(2 / n) - 1 + 1 = -(2 / n) := by ring
    rw [h1]
    have := hD.ne'
    field_simp
    ring
  · have hr0 := ha.trans_le hr.1
    have h1 : steadyTube a b p n r = steadyTube a b p n a * (a / r) ^ (2 / n) := by
      rw [Real.div_rpow ha.le hr0.le, steadyTube, steadyTube, Real.rpow_neg hr0.le,
        Real.rpow_neg ha.le (2 / n)]
      have := (Real.rpow_pos_of_pos ha (2 / n)).ne'
      field_simp
    have h2 : 0 ≤ √3 / 2 * steadyTube a b p n a := by
      have := Real.rpow_pos_of_pos ha (-(2 / n))
      rw [steadyTube]
      positivity
    have h3 : ((a / r) ^ (2 / n)) ^ n = (a / r) ^ 2 := by
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hn.ne']
      exact Real.rpow_two _
    rw [h1, ← mul_assoc (√3 / 2) (steadyTube a b p n a), Real.mul_rpow h2 (by positivity), h3]
    ring
  · have h1 := Real.rpow_pos_of_pos ha (2 / n)
    have h2 := Real.rpow_pos_of_pos hb (2 / n)
    have h3 : a ^ (2 / n) < b ^ (2 / n) := Real.rpow_lt_rpow ha.le hab hm
    rw [steadyTube, Real.div_rpow hb.le ha.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
    have h4 : b ^ (2 / n) - a ^ (2 / n) ≠ 0 := (sub_pos.2 h3).ne'
    have h5 : (a ^ (2 / n))⁻¹ - (b ^ (2 / n))⁻¹ = (b ^ (2 / n) - a ^ (2 / n)) /
        (a ^ (2 / n) * b ^ (2 / n)) := by field_simp
    have h6 : b ^ (2 / n) / a ^ (2 / n) - 1 = (b ^ (2 / n) - a ^ (2 / n)) / a ^ (2 / n) := by
      field_simp
    rw [h5, h6]
    field_simp

end Part7
