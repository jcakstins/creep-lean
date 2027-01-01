module

public import Mathlib

/-!
# An exact balance for the stress exponent of dislocation creep

`README.md` beside this file says in words what is proved here, what is assumed and what is not
known.

* `IsHistory.zoom`: a history made smaller and faster is a history at a higher stress.
* `trade`: Theorem 1, a higher stress does the same as longer lengths and lower strengths.
* `natural`: Theorem 2, the stress exponent `m + 2`.
* `structure_pays`: Theorem 3, what a measured exponent says about lengths and strengths.
* `sum_rule`: Theorem 4, the same for the exponents.
* `edges_covariant`: velocities and slip scale for straight edge dislocations in an elastic crystal.
* `friction_power`: glide against friction has `m = 1`.
* `thermal_power`, `thermal_climb`: glide by thermal activation has `m = 0`, if the drag of climb is
  listed as a strength.
* `Wall`: a case in which everything is known, to which Theorem 4 is applied.
-/
open MeasureTheory Set Filter Topology
@[expose] public noncomputable section
namespace CreepExponent

/-- What is given in a creep test: the stress, the side of the periodic cell, and all fixed lengths
and fixed strengths (stresses) of the material that the motion or the rules depend on. -/
structure Setting (ι κ : Type*) where
  stress : ℝ
  cell : ℝ
  length : ι → ℝ
  strength : κ → ℝ

/-- All stresses `c` times as high and all lengths `c` times as short. -/
def Setting.zoom {ι κ : Type*} (S : Setting ι κ) (c : ℝ) : Setting ι κ :=
  ⟨c * S.stress, S.cell / c, fun i => S.length i / c, fun k => c * S.strength k⟩

/-- Which dislocations there are, where they are, and numbers without a unit (random numbers that are
not yet used, for example). A dislocation is a label. Its Burgers vector belongs to the label. `E` may
have more coordinates than the place, for example the distance travelled. -/
abbrev State (E Ω : Type*) := Finset ℕ × (ℕ → E) × Ω

variable {E Ω ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace Ω]

/-- The same picture, `c` times as small. -/
def shrink (c : ℝ) (s : State E Ω) : State E Ω := (s.1, fun i => c⁻¹ • s.2.1 i, s.2.2)

/-- How dislocations move and what can happen to them. -/
structure Law (E Ω ι κ : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [MeasurableSpace Ω] where
  /-- The velocity of each dislocation, which may depend on all others. -/
  velocity : Setting ι κ → State E Ω → ℕ → E
  /-- `event S a b`: the state `a` may turn into the state `b` at once (creation, annihilation). -/
  event : Setting ι κ → State E Ω → State E Ω → Prop
  /-- The states in which the motion goes on without an event. -/
  calm : Setting ι κ → State E Ω → Prop
  /-- The probability of the states at the start. -/
  start : Setting ι κ → Measure (State E Ω)
  /-- The strain times the area of the cell, for a unit of displacement of each dislocation. -/
  share : ℕ → E →L[ℝ] ℝ
  /-- The strain times the area of the cell that an event `a`, `b` makes by itself. Two dislocations
  that appear at a distance have slipped the plane between them. -/
  slip : Setting ι κ → State E Ω → State E Ω → ℝ
  prob : ∀ S, IsProbabilityMeasure (start S)

/-- The law has no length and no stress of its own beyond those in the `Setting`, and the speed goes with
the power `m` of the stress. -/
structure Law.Covariant (A : Law E Ω ι κ) (m : ℝ) : Prop where
  velocity : ∀ c > 0, ∀ S s i, A.velocity (S.zoom c) (shrink c s) i = c ^ m • A.velocity S s i
  event : ∀ c > 0, ∀ S a b, A.event S a b → A.event (S.zoom c) (shrink c a) (shrink c b)
  calm : ∀ c > 0, ∀ S s, A.calm S s → A.calm (S.zoom c) (shrink c s)
  start : ∀ c > 0, ∀ S, A.start (S.zoom c) = (A.start S).map (shrink c)
  slip : ∀ c > 0, ∀ S a b, A.slip (S.zoom c) (shrink c a) (shrink c b) = c⁻¹ * A.slip S a b

/-- The plastic strain rate from the motion: the sum over all dislocations, divided by the area of the
cell. -/
def strainRate (A : Law E Ω ι κ) (S : Setting ι κ) (x : ℝ → State E Ω) (t : ℝ) : ℝ :=
  (∑ i ∈ (x t).1, A.share i (A.velocity S (x t) i)) / S.cell ^ 2

/-- The plastic strain from the motion and from the events at the times `J`. `y` has the states just
before the events. -/
def strain (A : Law E Ω ι κ) (S : Setting ι κ) (J : Set ℝ) (y x : ℝ → State E Ω) (t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, strainRate A S x s) +
    ∑ᶠ s ∈ J ∩ Icc 0 t, A.slip S (y s) (x s) / S.cell ^ 2

/-- `x` follows the law from time zero on, with events at the times `J` and nowhere else. `y` has the
states just before the events. -/
structure IsHistory (A : Law E Ω ι κ) (S : Setting ι κ) (J : Set ℝ) (y x : ℝ → State E Ω) :
    Prop where
  finite : ∀ T, (J ∩ Icc 0 T).Finite
  positive : ∀ t ∈ J, 0 < t
  calm : ∀ t, 0 ≤ t → t ∉ J → A.calm S (x t)
  motion : ∀ t, 0 < t → t ∉ J → (∀ᶠ s in 𝓝 t, (x s).1 = (x t).1 ∧ (x s).2.2 = (x t).2.2) ∧
    ∀ i ∈ (x t).1, HasDerivAt (fun s => (x s).2.1 i) (A.velocity S (x t) i) t
  right : ∀ t, 0 ≤ t → (∀ᶠ s in 𝓝[>] t, (x s).1 = (x t).1 ∧ (x s).2.2 = (x t).2.2) ∧
    ∀ i ∈ (x t).1, Tendsto (fun s => (x s).2.1 i) (𝓝[>] t) (𝓝 ((x t).2.1 i))
  jump : ∀ t ∈ J, A.event S (y t) (x t) ∧
    (∀ᶠ s in 𝓝[<] t, (x s).1 = (y t).1 ∧ (x s).2.2 = (y t).2.2) ∧
    ∀ i ∈ (y t).1, Tendsto (fun s => (x s).2.1 i) (𝓝[<] t) (𝓝 ((y t).2.1 i))
  integrable : ∀ T, 0 ≤ T → IntervalIntegrable (strainRate A S x) volume 0 T

/-- `r` is the creep rate of the cell: from almost every start a history exists, and in every history
the strain divided by the time tends to `r`. -/
def CreepRate (A : Law E Ω ι κ) (S : Setting ι κ) (r : ℝ) : Prop :=
  ∀ᵐ s ∂A.start S, (∃ J y x, IsHistory A S J y x ∧ x 0 = s) ∧
    ∀ J y x, IsHistory A S J y x → x 0 = s → Tendsto (fun t => strain A S J y x t / t) atTop (𝓝 r)

/-- `r` is the creep rate of the material: the limit for large cells. -/
def BulkRate (A : Law E Ω ι κ) (σ : ℝ) (l : ι → ℝ) (p : κ → ℝ) (r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ᶠ L in atTop, CreepRate A ⟨σ, L, l, p⟩ (f L)) ∧ Tendsto f atTop (𝓝 r)

/-! ### The zoom -/

theorem Setting.zoom_inv (S : Setting ι κ) {c : ℝ} (hc : 0 < c) : (S.zoom c).zoom c⁻¹ = S := by
  cases S
  simp only [Setting.zoom, Setting.mk.injEq]
  refine ⟨by field_simp, by field_simp, by ext; field_simp, by ext; field_simp⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
theorem shrink_inv {c : ℝ} (hc : 0 < c) (s : State E Ω) : shrink c⁻¹ (shrink c s) = s := by
  obtain ⟨a, b, w⟩ := s
  simp [shrink, smul_smul, hc.ne']

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
theorem shrink_inv' {c : ℝ} (hc : 0 < c) (s : State E Ω) : shrink c (shrink c⁻¹ s) = s := by
  simpa using shrink_inv (inv_pos.2 hc) s

theorem measurable_shrink (c : ℝ) :
    Measurable (shrink c : State E Ω → State E Ω) := by
  refine measurable_fst.prodMk (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
  refine Measurable.of_eval fun i => ?_
  exact ((continuous_const_smul c⁻¹).measurable).comp
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))

/-- The zoomed history: `c` times as small and `c ^ (m + 1)` times as fast. -/
def quick (c a : ℝ) (x : ℝ → State E Ω) (t : ℝ) : State E Ω := shrink c (x (a * t))

omit [BorelSpace E] in
theorem strainRate_quick {A : Law E Ω ι κ} {m c : ℝ} (hA : A.Covariant m) (hc : 0 < c)
    (S : Setting ι κ) (a : ℝ) (x : ℝ → State E Ω) (t : ℝ) :
    strainRate A (S.zoom c) (quick c a x) t = c ^ (m + 2) * strainRate A S x (a * t) := by
  have h2 : c ^ (m + 2) = c ^ m * c ^ 2 := by
    rw [Real.rpow_add hc]; norm_num
  simp only [strainRate, quick, hA.velocity c hc, map_smul, smul_eq_mul, ← Finset.mul_sum]
  simp only [shrink, Setting.zoom, h2, div_pow]
  rcases eq_or_ne S.cell 0 with h | h
  · simp [h]
  · field_simp

omit [BorelSpace E] in
theorem strain_quick {A : Law E Ω ι κ} {m c : ℝ} (hA : A.Covariant m) (hc : 0 < c)
    (S : Setting ι κ) (J : Set ℝ) (y x : ℝ → State E Ω) (t : ℝ) :
    strain A (S.zoom c) {t | c ^ (m + 1) * t ∈ J} (quick c (c ^ (m + 1)) y)
      (quick c (c ^ (m + 1)) x) t = c * strain A S J y x (c ^ (m + 1) * t) := by
  have ha : 0 < c ^ (m + 1) := Real.rpow_pos_of_pos hc _
  have h2 : c ^ (m + 2) = c * c ^ (m + 1) := by
    rw [show m + 2 = 1 + (m + 1) by ring, Real.rpow_add hc, Real.rpow_one]
  have motion : ∫ s in (0 : ℝ)..t, strainRate A (S.zoom c) (quick c (c ^ (m + 1)) x) s
      = c * ∫ s in (0 : ℝ)..c ^ (m + 1) * t, strainRate A S x s := by
    simp only [strainRate_quick hA hc, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun s => strainRate A S x s) ha.ne', smul_eq_mul,
      mul_zero, h2]
    field_simp
  have events : ∑ᶠ s ∈ {t | c ^ (m + 1) * t ∈ J} ∩ Icc 0 t,
      A.slip (S.zoom c) (quick c (c ^ (m + 1)) y s) (quick c (c ^ (m + 1)) x s) /
        (S.zoom c).cell ^ 2
      = ∑ᶠ s ∈ J ∩ Icc 0 (c ^ (m + 1) * t), c * (A.slip S (y s) (x s) / S.cell ^ 2) := by
    refine finsum_mem_eq_of_bijOn (fun s => c ^ (m + 1) * s) ⟨?_, ?_, ?_⟩ fun s _ => ?_
    · exact fun s hs => ⟨hs.1, mul_nonneg ha.le hs.2.1, mul_le_mul_of_nonneg_left hs.2.2 ha.le⟩
    · exact (mul_right_injective₀ ha.ne').injOn
    · refine fun s hs => ⟨(c ^ (m + 1))⁻¹ * s, ⟨?_, ?_, ?_⟩, ?_⟩
      · simpa [mul_inv_cancel_left₀ ha.ne'] using hs.1
      · exact mul_nonneg (inv_pos.2 ha).le hs.2.1
      · rw [inv_mul_le_iff₀ ha]; exact hs.2.2
      · simp [mul_inv_cancel_left₀ ha.ne']
    · simp only [quick, hA.slip c hc]
      simp only [Setting.zoom, div_pow]
      rcases eq_or_ne S.cell 0 with h | h
      · simp [h]
      · have := hc.ne'
        field_simp
  rw [strain, strain, motion, events, mul_add, ← smul_eq_mul (a := c) (b := finsum _),
    smul_finsum]
  congr 1
  refine finsum_congr fun s => ?_
  rw [smul_finsum]
  simp

omit [BorelSpace E] in
/-- **The picture stays the same.** A history at one stress, made `c` times as small and
`c ^ (m + 1)` times as fast, is a history at `c` times the stress. -/
theorem IsHistory.zoom {A : Law E Ω ι κ} {m c : ℝ} (hA : A.Covariant m) (hc : 0 < c)
    {S : Setting ι κ} {J : Set ℝ} {y x : ℝ → State E Ω} (h : IsHistory A S J y x) :
    IsHistory A (S.zoom c) {t | c ^ (m + 1) * t ∈ J} (quick c (c ^ (m + 1)) y)
      (quick c (c ^ (m + 1)) x) := by
  set a := c ^ (m + 1) with ha'
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have cont : Continuous fun t : ℝ => a * t := continuous_const.mul continuous_id
  have toR : ∀ t, Tendsto (fun s : ℝ => a * s) (𝓝[>] t) (𝓝[>] (a * t)) := fun t =>
    tendsto_nhdsWithin_iff.2 ⟨(cont.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_lt_mul_of_pos_left hs ha⟩
  have toL : ∀ t, Tendsto (fun s : ℝ => a * s) (𝓝[<] t) (𝓝[<] (a * t)) := fun t =>
    tendsto_nhdsWithin_iff.2 ⟨(cont.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_lt_mul_of_pos_left hs ha⟩
  refine ⟨fun T => ?_, fun t ht => ?_, fun t ht hJ => ?_, fun t ht hJ => ⟨?_, fun i hi => ?_⟩,
    fun t ht => ⟨?_, fun i hi => ?_⟩, fun t ht => ?_, fun T hT => ?_⟩
  · refine Finite.of_finite_image (f := fun t => a * t) ((h.finite (a * T)).subset ?_)
      (mul_right_injective₀ ha.ne').injOn
    rintro _ ⟨t, ⟨htJ, h0, hT⟩, rfl⟩
    exact ⟨htJ, by positivity, mul_le_mul_of_nonneg_left hT ha.le⟩
  · exact (mul_pos_iff_of_pos_left ha).1 (h.positive _ ht)
  · exact hA.calm c hc _ _ (h.calm _ (by positivity) hJ)
  · exact (cont.tendsto t).eventually (h.motion _ (by positivity) hJ).1
  · have h1 := (h.motion _ (by positivity) hJ).2 i hi
    have h2 : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    have h3 := (h1.scomp t h2).const_smul c⁻¹
    have e : c⁻¹ • a • A.velocity S (x (a * t)) i
        = A.velocity (S.zoom c) (quick c a x t) i := by
      rw [quick, hA.velocity c hc, smul_smul, ha', Real.rpow_add hc, Real.rpow_one]
      congr 1; field_simp
    rw [← e]; exact h3
  · exact (toR t).eventually (h.right _ (by positivity)).1
  · exact (((h.right _ (by positivity)).2 i hi).comp (toR t)).const_smul c⁻¹
  · obtain ⟨hb, h1, h2⟩ := h.jump _ ht
    exact ⟨hA.event c hc _ _ _ hb, (toL t).eventually h1,
      fun i hi => ((h2 i hi).comp (toL t)).const_smul c⁻¹⟩
  · have h1 := (h.integrable (a * T) (by positivity)).comp_mul_left (c := a)
    simp only [zero_div, mul_div_cancel_left₀ T ha.ne'] at h1
    exact (h1.const_mul (c ^ (m + 2))).congr (by
      intro t _; exact (strainRate_quick hA hc S a x t).symm)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
theorem quick_inv {c : ℝ} (hc : 0 < c) (m : ℝ) (x : ℝ → State E Ω) :
    quick c (c ^ (m + 1)) (quick c⁻¹ (c⁻¹ ^ (m + 1)) x) = x := by
  funext t
  have : c⁻¹ ^ (m + 1) * (c ^ (m + 1) * t) = t := by
    rw [Real.inv_rpow hc.le]; field_simp [(Real.rpow_pos_of_pos hc (m + 1)).ne']
  simp [quick, this, shrink_inv' hc]

/-- The creep rate of a cell that is `c` times as small at `c` times the stress. -/
theorem CreepRate.zoom {A : Law E Ω ι κ} {m c r : ℝ} (hA : A.Covariant m) (hc : 0 < c)
    {S : Setting ι κ} (h : CreepRate A S r) : CreepRate A (S.zoom c) (c ^ (m + 2) * r) := by
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  have ha : 0 < c ^ (m + 1) := Real.rpow_pos_of_pos hc _
  rw [CreepRate, hA.start c hc]
  have emb : MeasurableEmbedding (shrink c : State E Ω → State E Ω) :=
    MeasurableEquiv.measurableEmbedding ⟨⟨shrink c, shrink c⁻¹, shrink_inv hc, shrink_inv' hc⟩,
      measurable_shrink c, measurable_shrink c⁻¹⟩
  rw [emb.ae_map_iff]
  filter_upwards [h] with s ⟨⟨J, w, x, hx, h0⟩, hall⟩
  refine ⟨⟨_, _, _, hx.zoom hA hc, by simp [quick, h0]⟩, fun K w' y hy hy0 => ?_⟩
  have hz := hy.zoom hA hc'
  rw [S.zoom_inv hc] at hz
  have hlim := hall _ _ _ hz (by simp [quick, hy0, shrink_inv hc])
  set z := quick c⁻¹ (c⁻¹ ^ (m + 1)) y
  set v := quick c⁻¹ (c⁻¹ ^ (m + 1)) w'
  set I := {t | c⁻¹ ^ (m + 1) * t ∈ K}
  have hyz : y = quick c (c ^ (m + 1)) z := (quick_inv hc m y).symm
  have hwv : w' = quick c (c ^ (m + 1)) v := (quick_inv hc m w').symm
  have hKI : K = {t | c ^ (m + 1) * t ∈ I} := by
    ext t
    have : c⁻¹ ^ (m + 1) * (c ^ (m + 1) * t) = t := by
      rw [Real.inv_rpow hc.le]; field_simp
    simp [I, this]
  have h1 : Tendsto (fun t : ℝ => c ^ (m + 1) * t) atTop atTop := tendsto_id.const_mul_atTop ha
  refine ((hlim.comp h1).const_mul (c ^ (m + 2))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h2 : c ^ (m + 2) = c * c ^ (m + 1) := by
    rw [show m + 2 = 1 + (m + 1) by ring, Real.rpow_add hc, Real.rpow_one]
  rw [hyz, hwv, hKI, strain_quick hA hc, h2]
  simp only [Function.comp]
  field_simp

omit [BorelSpace E] in
theorem CreepRate.unique {A : Law E Ω ι κ} {S : Setting ι κ} {r r' : ℝ} (h : CreepRate A S r)
    (h' : CreepRate A S r') : r = r' := by
  have := A.prob S
  obtain ⟨s, ⟨⟨J, y, x, hx, h0⟩, h1⟩, _, h2⟩ := (h.and h').exists
  exact tendsto_nhds_unique (h1 J y x hx h0) (h2 J y x hx h0)

omit [BorelSpace E] in
theorem BulkRate.unique {A : Law E Ω ι κ} {σ r r' : ℝ} {l : ι → ℝ} {p : κ → ℝ}
    (h : BulkRate A σ l p r) (h' : BulkRate A σ l p r') : r = r' := by
  obtain ⟨f, hf, hr⟩ := h
  obtain ⟨g, hg, hr'⟩ := h'
  refine tendsto_nhds_unique hr (hr'.congr' ?_)
  filter_upwards [hf, hg] with L h1 h2 using h2.unique h1

theorem BulkRate.zoom {A : Law E Ω ι κ} {m c σ r : ℝ} {l : ι → ℝ} {p : κ → ℝ}
    (hA : A.Covariant m) (hc : 0 < c) (h : BulkRate A σ l p r) :
    BulkRate A (c * σ) (fun i => l i / c) (fun k => c * p k) (c ^ (m + 2) * r) := by
  obtain ⟨f, hf, hr⟩ := h
  have h1 : Tendsto (fun L : ℝ => c * L) atTop atTop := tendsto_id.const_mul_atTop hc
  refine ⟨fun L => c ^ (m + 2) * f (c * L), ?_, (hr.comp h1).const_mul _⟩
  filter_upwards [h1.eventually hf] with L hL
  have := hL.zoom hA hc
  simpa [Setting.zoom, mul_div_cancel_left₀ L hc.ne'] using this

/-! ### The results -/

/-- **Theorem 1.** `c` times the stress does the same as lengths `c` times as long and strengths `c`
times as low, apart from the factor `c ^ (m + 2)`. -/
theorem trade {A : Law E Ω ι κ} {m c σ r r' : ℝ} {l : ι → ℝ} {p : κ → ℝ} (hA : A.Covariant m)
    (hc : 0 < c) (h : BulkRate A (c * σ) l p r)
    (h' : BulkRate A σ (fun i => c * l i) (fun k => p k / c) r') : r = c ^ (m + 2) * r' := by
  refine h.unique ?_
  have := h'.zoom hA hc
  simpa [mul_div_cancel_left₀ _ hc.ne', mul_div_cancel₀ _ hc.ne'] using this

/-- **Theorem 2.** Without fixed lengths and strengths the stress exponent is `m + 2`. It is enough
that the creep rate does not depend on them. -/
theorem natural {A : Law E Ω ι κ} {m : ℝ} (hA : A.Covariant m) {R : ℝ → ℝ}
    (h : ∀ σ > 0, ∀ l : ι → ℝ, ∀ p : κ → ℝ, (∀ i, 0 < l i) → (∀ k, 0 < p k) →
      BulkRate A σ l p (R σ)) {σ : ℝ} (hσ : 0 < σ) : R σ = R 1 * σ ^ (m + 2) := by
  have h1 := h σ hσ (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
  have h2 := h 1 one_pos (fun _ => σ * 1) (fun _ => 1 / σ) (fun _ => by positivity)
    (fun _ => by positivity)
  rw [← mul_one σ] at h1
  have := trade hA hσ h1 h2
  rw [mul_one] at this
  rw [this, mul_comm]

/-- **Theorem 3.** If `c` times the stress makes creep `c ^ n` times as fast, then lengths `c` times as
long and strengths `c` times as low make it `c ^ (n - (m + 2))` times as fast at the same stress. -/
theorem structure_pays {A : Law E Ω ι κ} {m n c σ r r' : ℝ} {l : ι → ℝ} {p : κ → ℝ}
    (hA : A.Covariant m) (hc : 0 < c) (h : BulkRate A (c * σ) l p (c ^ n * r))
    (h' : BulkRate A σ (fun i => c * l i) (fun k => p k / c) r') :
    r' = c ^ (n - (m + 2)) * r := by
  have := trade hA hc h h'
  have hp := Real.rpow_pos_of_pos hc (m + 2)
  rw [Real.rpow_sub hc, div_mul_eq_mul_div, this]
  field_simp

/-- The logarithm of the creep rate as a function of the logarithms of the stress, the lengths and the
strengths. Its partial derivatives are the exponents that a creep test measures. -/
def logRate (R : ℝ → (ι → ℝ) → (κ → ℝ) → ℝ) (z : ℝ × (ι → ℝ) × (κ → ℝ)) : ℝ :=
  Real.log (R (Real.exp z.1) (fun i => Real.exp (z.2.1 i)) fun k => Real.exp (z.2.2 k))

/-- **Theorem 4, the sum rule.** The stress exponent, plus the exponents of all strengths, minus the
exponents of all lengths, is `m + 2`. The creep rate has to exist and to be positive near `z` only. -/
theorem sum_rule [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A : Law E Ω ι κ}
    {m : ℝ} (hA : A.Covariant m) {R : ℝ → (ι → ℝ) → (κ → ℝ) → ℝ}
    {z : ℝ × (ι → ℝ) × (κ → ℝ)}
    (h : ∀ᶠ y : ℝ × (ι → ℝ) × (κ → ℝ) in 𝓝 z,
      BulkRate A (Real.exp y.1) (fun i => Real.exp (y.2.1 i)) (fun k => Real.exp (y.2.2 k))
        (R (Real.exp y.1) (fun i => Real.exp (y.2.1 i)) fun k => Real.exp (y.2.2 k)) ∧
      0 < R (Real.exp y.1) (fun i => Real.exp (y.2.1 i)) fun k => Real.exp (y.2.2 k))
    {D : ℝ × (ι → ℝ) × (κ → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt (logRate R) D z) :
    D (1, 0, 0) + ∑ k, D (0, 0, Pi.single k 1) - ∑ i, D (0, Pi.single i 1, 0) = m + 2 := by
  let w : ℝ × (ι → ℝ) × (κ → ℝ) := (1, fun _ => -1, fun _ => 1)
  have hc0 : Tendsto (fun s : ℝ => z + s • w) (𝓝 0) (𝓝 z) := by
    have : Continuous (fun s : ℝ => z + s • w) := by fun_prop
    simpa using this.tendsto 0
  have along : ∀ᶠ s : ℝ in 𝓝 0, logRate R (z + s • w) = logRate R z + (m + 2) * s := by
    filter_upwards [hc0.eventually h] with s h1
    have hs := Real.exp_pos s
    have h0 := h.self_of_nhds
    have h2 := h0.1.zoom hA hs
    have e : R (Real.exp (z + s • w).1) (fun i => Real.exp ((z + s • w).2.1 i))
        (fun k => Real.exp ((z + s • w).2.2 k)) = Real.exp s ^ (m + 2) *
        R (Real.exp z.1) (fun i => Real.exp (z.2.1 i)) fun k => Real.exp (z.2.2 k) := by
      refine h1.1.unique ?_
      convert h2 using 1
      · simp [w, Real.exp_add, mul_comm]
      · funext i; simp [w, ← sub_eq_add_neg, Real.exp_sub]
      · funext k; simp [w, Real.exp_add, mul_comm]
    rw [logRate, e, Real.log_mul (Real.rpow_pos_of_pos hs _).ne' h0.2.ne', Real.log_rpow hs,
      Real.log_exp, logRate]
    ring
  have hline : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hD' : HasFDerivAt (logRate R) D (z + (0 : ℝ) • w) := by simpa using hD
  have d1 := hD'.comp_hasDerivAt (0 : ℝ) hline
  have d2 : HasDerivAt (fun s : ℝ => logRate R (z + s • w)) (m + 2) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (m + 2)).const_add (logRate R z)
    simp only [mul_one, id] at this
    exact this.congr_of_eventuallyEq along
  have hw : w = (1, 0, 0) + ∑ k, ((0, 0, Pi.single k 1) : ℝ × (ι → ℝ) × (κ → ℝ))
      - ∑ i, ((0, Pi.single i 1, 0) : ℝ × (ι → ℝ) × (κ → ℝ)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [w, Prod.fst_sum]
    · funext j; simp [w, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · funext j; simp [w, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [← map_sum, ← map_sum, ← map_add, ← map_sub, ← hw]
  exact d1.unique d2

/-! ### Straight edge dislocations in an elastic crystal -/

/-- The force that an edge dislocation at the origin exerts on one of the same sign at `r`, along the
glide plane and in the climb direction. The unit is `μ b² / (2π(1 - ν))` per length. -/
def push (r : ℝ × ℝ) : ℝ × ℝ :=
  (r.1 * (r.1 ^ 2 - r.2 ^ 2) / (r.1 ^ 2 + r.2 ^ 2) ^ 2,
    r.2 * (3 * r.1 ^ 2 + r.2 ^ 2) / (r.1 ^ 2 + r.2 ^ 2) ^ 2)

theorem push_smul {c : ℝ} (hc : 0 < c) (r : ℝ × ℝ) : push (c⁻¹ • r) = c • push r := by
  obtain ⟨x, y⟩ := r
  rcases eq_or_ne (x ^ 2 + y ^ 2) 0 with h | h
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [push, hx, hy]
  · have h' : (c⁻¹ * x) ^ 2 + (c⁻¹ * y) ^ 2 ≠ 0 := by
      rw [mul_pow, mul_pow, ← mul_add]; positivity
    simp only [push, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    constructor <;> · rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
                      field_simp

theorem push_neg (r : ℝ × ℝ) : push (-r) = -push r := by
  simp only [push, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg, neg_sq, neg_mul, neg_div]

/-- The copies of the periodic cell, `N` in each direction. -/
def copies (N : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-N : ℤ) N ×ˢ Finset.Icc (-N : ℤ) N

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]

/-- The force on dislocation `i` from the applied stress and from all dislocations and their copies.
`b` is the Burgers vector, `B` is `μ b² / (2π(1 - ν))` and `sign` is `1` or `-1`. A dislocation does not
act on itself: `push 0 = 0`. The first part of the state of a dislocation is its place. -/
def force (b B : ℝ) (sign : ℕ → ℝ) (N : ℕ) (S : Setting ι κ) (s : State ((ℝ × ℝ) × F) Ω) (i : ℕ) :
    ℝ × ℝ :=
  (sign i * b * S.stress, 0) + (sign i * B) • ∑ j ∈ s.1, ∑ k ∈ copies N,
    sign j • push ((s.2.1 i).1 - (s.2.1 j).1 - S.cell • ((k.1 : ℝ), (k.2 : ℝ)))

omit [MeasurableSpace Ω] [MeasurableSpace F] in
/-- The elastic forces have no length of their own. -/
theorem force_zoom (b B : ℝ) (sign : ℕ → ℝ) (N : ℕ) {c : ℝ} (hc : 0 < c) (S : Setting ι κ)
    (s : State ((ℝ × ℝ) × F) Ω) (i : ℕ) :
    force b B sign N (S.zoom c) (shrink c s) i = c • force b B sign N S s i := by
  have h : ∀ j, ∀ k : ℤ × ℤ, ((shrink c s).2.1 i).1 - ((shrink c s).2.1 j).1
      - (S.zoom c).cell • ((k.1 : ℝ), (k.2 : ℝ))
      = c⁻¹ • ((s.2.1 i).1 - (s.2.1 j).1 - S.cell • ((k.1 : ℝ), (k.2 : ℝ))) := by
    intro j k
    simp only [shrink, Setting.zoom, smul_sub, smul_smul, Prod.smul_fst]
    congr 2; field_simp
  simp only [force, h, push_smul hc, smul_add, smul_comm _ c, ← Finset.smul_sum]
  congr 1
  simp [Setting.zoom]; ring

/-- A speed law. The velocity may depend on the setting, on the whole state and on the force. -/
abbrev Speed (F Ω ι κ : Type*) :=
  Setting ι κ → State ((ℝ × ℝ) × F) Ω → ℕ → ℝ × ℝ → (ℝ × ℝ) × F

/-- The speed goes with the power `m` of the force, if lengths and strengths change with it. -/
def Speed.Power (V : Speed F Ω ι κ) (m : ℝ) : Prop :=
  ∀ c > 0, ∀ S s i f, V (S.zoom c) (shrink c s) i (c • f) = c ^ m • V S s i f

/-- The dipole moment of the cell: the sum of sign times place along the glide planes. -/
def moment (sign : ℕ → ℝ) (s : State ((ℝ × ℝ) × F) Ω) : ℝ := ∑ i ∈ s.1, sign i * (s.2.1 i).1.1

omit [MeasurableSpace Ω] [MeasurableSpace F] in
theorem moment_shrink (sign : ℕ → ℝ) (c : ℝ) (s : State ((ℝ × ℝ) × F) Ω) :
    moment sign (shrink c s) = c⁻¹ * moment sign s := by
  simp only [moment, shrink, Prod.smul_fst, smul_eq_mul, mul_left_comm _ c⁻¹, ← Finset.mul_sum]

/-- Edge dislocations with the speed law `V` and with any events. The slip of an event is `b` times the
change of the dipole moment, with the cell added as often as `turns` says. This is needed because the
places here go on beyond the cell: two dislocations that vanish together can be some cells apart, and
one of them meets a copy of the other. Without it all slip would cancel out in time. -/
def edges (b B : ℝ) (sign : ℕ → ℝ) (N : ℕ) (V : Speed F Ω ι κ)
    (event : Setting ι κ → State ((ℝ × ℝ) × F) Ω → State ((ℝ × ℝ) × F) Ω → Prop)
    (calm : Setting ι κ → State ((ℝ × ℝ) × F) Ω → Prop)
    (start : Setting ι κ → Measure (State ((ℝ × ℝ) × F) Ω))
    (turns : Setting ι κ → State ((ℝ × ℝ) × F) Ω → State ((ℝ × ℝ) × F) Ω → ℤ)
    (prob : ∀ S, IsProbabilityMeasure (start S)) : Law ((ℝ × ℝ) × F) Ω ι κ where
  velocity S s i := V S s i (force b B sign N S s i)
  event := event
  calm := calm
  start := start
  share i := (sign i * b) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) F)
  slip S x y := b * (moment sign y - moment sign x + turns S x y * S.cell)
  prob := prob

/-- **The conditions hold for elastic edge dislocations** whose speed goes with the power `m` of the
force, if the rules for events and start have no length and no stress beyond the list. -/
theorem edges_covariant {b B : ℝ} {sign : ℕ → ℝ} {N : ℕ} {V : Speed F Ω ι κ} {m : ℝ}
    (hV : V.Power m)
    {event : Setting ι κ → State ((ℝ × ℝ) × F) Ω → State ((ℝ × ℝ) × F) Ω → Prop}
    {calm : Setting ι κ → State ((ℝ × ℝ) × F) Ω → Prop}
    {start : Setting ι κ → Measure (State ((ℝ × ℝ) × F) Ω)}
    {turns : Setting ι κ → State ((ℝ × ℝ) × F) Ω → State ((ℝ × ℝ) × F) Ω → ℤ}
    {prob : ∀ S, IsProbabilityMeasure (start S)}
    (he : ∀ c > 0, ∀ S a b, event S a b → event (S.zoom c) (shrink c a) (shrink c b))
    (hq : ∀ c > 0, ∀ S s, calm S s → calm (S.zoom c) (shrink c s))
    (hs : ∀ c > 0, ∀ S, start (S.zoom c) = (start S).map (shrink c))
    (ht : ∀ c > 0, ∀ S x y, turns (S.zoom c) (shrink c x) (shrink c y) = turns S x y) :
    (edges b B sign N V event calm start turns prob).Covariant m :=
  ⟨fun c hc S s i => by simp only [edges, force_zoom b B sign N hc, hV c hc], he, hq, hs,
    fun c hc S x y => by
      simp only [edges, moment_shrink, ht c hc]
      rw [show (S.zoom c).cell = S.cell / c from rfl]
      ring⟩

/-- The speed law of the simulation. Glide starts at the friction stress `strength ()` and is then
proportional to the rest of the force. Climb is proportional to the force. The further coordinate is
the distance that the dislocation has glided. -/
def friction (b M C : ℝ) : Speed ℝ Ω ι Unit := fun S _ _ f =>
  ((M * (max (|f.1| - b * S.strength ()) 0 * (f.1 / |f.1|)), C * f.2),
    |M * (max (|f.1| - b * S.strength ()) 0 * (f.1 / |f.1|))|)

omit [MeasurableSpace Ω] in
/-- With friction in the list, `m` is one. -/
theorem friction_power (b M C : ℝ) : (friction b M C : Speed ℝ Ω ι Unit).Power 1 := by
  intro c hc S s i f
  have h1 : c * f.1 / |c * f.1| = f.1 / |f.1| := by
    rw [abs_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']
  have h2 : max (|c * f.1| - b * (c * S.strength ())) 0 = c * max (|f.1| - b * S.strength ()) 0 := by
    rw [mul_max_of_nonneg _ _ hc.le, abs_mul, abs_of_pos hc]; congr 1 <;> ring
  have h3 : M * (max (|c * f.1| - b * (c * S.strength ())) 0 * (c * f.1 / |c * f.1|))
      = c * (M * (max (|f.1| - b * S.strength ()) 0 * (f.1 / |f.1|))) := by rw [h1, h2]; ring
  have h4 : C * (c * f.2) = c * (C * f.2) := by ring
  have h5 : ∀ x, |c * x| = c * |x| := fun x => by rw [abs_mul, abs_of_pos hc]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simpa [friction, Setting.zoom] using h3
  · simpa [friction, Setting.zoom] using h4
  · simpa only [friction, Setting.zoom, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.rpow_one,
      h5] using (congrArg abs h3).trans (h5 _)

/-- Glide by thermal activation and climb by drag. Glide has a fixed speed `v` times the hyperbolic sine
of the stress over the strength `0`, which is `kT` divided by the activation volume. Climb has the
mobility `v / (b * strength 1)`, so the drag of climb is listed as a strength. -/
def thermal (b v : ℝ) : Speed ℝ Ω ι (Fin 2) := fun S _ _ f =>
  ((v * Real.sinh (f.1 / (b * S.strength 0)), v * (f.2 / (b * S.strength 1))),
    |v * Real.sinh (f.1 / (b * S.strength 0))|)

omit [MeasurableSpace Ω] in
/-- Then `m` is zero, not one. -/
theorem thermal_power (b v : ℝ) : (thermal b v : Speed ℝ Ω ι (Fin 2)).Power 0 := by
  intro c hc S s i f
  have h : ∀ x y, c * x / (b * (c * y)) = x / (b * y) := fun x y => by
    rw [show b * (c * y) = c * (b * y) by ring, mul_div_mul_left _ _ hc.ne']
  simp only [thermal, Setting.zoom, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h, Real.rpow_zero,
    one_smul]

/-- With a fixed mobility `C` of climb that is not listed, `m` is zero only if there is no climb. -/
theorem thermal_climb {b v C : ℝ} (h : Speed.Power (F := ℝ) (Ω := Unit) (ι := Unit) (κ := Unit)
    (fun S _ _ f => ((v * Real.sinh (f.1 / (b * S.strength ())), C * f.2), 0)) 0) : C = 0 := by
  have := h 2 two_pos ⟨0, 0, fun _ => 0, fun _ => 0⟩ (∅, fun _ => 0, ()) 0 (0, 1)
  simp [Setting.zoom] at this
  linarith

/-! ### A case in which everything is known

A wall of edge dislocations of one sign, one above the other, glides. The forces between them have no
component along the glide planes. The number of dislocations at the start is set by the stress and by one
fixed length. There are no events. -/
namespace Wall

/-- The number of dislocations in the cell. -/
def count (a p : ℝ) (S : Setting Unit Empty) : ℕ :=
  ⌊(S.stress * S.cell / a) ^ 2 * (S.stress * S.length () / a) ^ p⌋₊

/-- The wall after gliding the distance `d`. -/
def wall (a p : ℝ) (S : Setting Unit Empty) (d : ℝ) : State ((ℝ × ℝ) × ℝ) Unit :=
  (Finset.range (count a p S), fun k => ((d, k * (S.cell / count a p S)), |d|), ())

/-- Glide in proportion to the force, and no climb. -/
def glide (M : ℝ) : Speed ℝ Unit Unit Empty := fun _ _ _ f => ((M * f.1, 0), |M * f.1|)

def law (b B M a p : ℝ) (N : ℕ) : Law ((ℝ × ℝ) × ℝ) Unit Unit Empty :=
  edges b B (fun _ => 1) N (glide M) (fun _ _ _ => False) (fun _ _ => True)
    (fun S => Measure.dirac (wall a p S 0)) (fun _ _ _ => 0) fun _ => inferInstance

theorem count_zoom (a p : ℝ) {c : ℝ} (hc : 0 < c) (S : Setting Unit Empty) :
    count a p (S.zoom c) = count a p S := by
  have h : ∀ y, c * S.stress * (y / c) = S.stress * y := fun y => by field_simp
  simp only [count, Setting.zoom, h]

theorem covariant (b B M a p : ℝ) (N : ℕ) : (law b B M a p N).Covariant 1 := by
  refine edges_covariant (fun c hc S s i f => ?_) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun c hc S => ?_) fun _ _ _ _ _ => rfl
  · have h : M * (c * f.1) = c * (M * f.1) := by ring
    simp [glide, h, abs_mul c, abs_of_pos hc]
  · refine Eq.trans ?_ (Measure.map_dirac' (measurable_shrink c) _).symm
    refine congrArg Measure.dirac ?_
    simp only [wall, shrink, count_zoom a p hc]
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
    simp [Setting.zoom]; ring

/-- The dislocations push each other, but not their sum. -/
theorem inner_zero (A : Finset ℕ) (x : ℕ → ℝ × ℝ) (L : ℝ) (N : ℕ) :
    ∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ copies N, push (x i - x j - L • ((k.1 : ℝ), (k.2 : ℝ))) = 0 := by
  have h : ∀ i j, ∑ k ∈ copies N, push (x i - x j - L • ((k.1 : ℝ), (k.2 : ℝ)))
      = -∑ k ∈ copies N, push (x j - x i - L • ((k.1 : ℝ), (k.2 : ℝ))) := by
    intro i j
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ (by simp) (by simp) fun k _ => ?_
    · intro k hk; simp only [copies, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg,
        Prod.snd_neg] at hk ⊢; omega
    · intro k hk; simp only [copies, Finset.mem_product, Finset.mem_Icc, Prod.fst_neg,
        Prod.snd_neg] at hk ⊢; omega
    · rw [← push_neg]; congr 1
      ext <;> simp <;> ring
  set T := ∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ copies N, push (x i - x j - L • ((k.1 : ℝ), (k.2 : ℝ))) with hT
  have h2 : T = -T := by
    conv_lhs => rw [hT, Finset.sum_comm]
    rw [hT, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h j i
  exact self_eq_neg.1 h2

theorem rate_eq (b B M a p : ℝ) (N : ℕ) (S : Setting Unit Empty) (x : ℝ → State ((ℝ × ℝ) × ℝ) Unit)
    (t : ℝ) : strainRate (law b B M a p N) S x t
      = (x t).1.card * (M * b ^ 2 * S.stress) / S.cell ^ 2 := by
  have hs : ∀ v : (ℝ × ℝ) × ℝ, ((1 * b) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) v = b * v.1.1 := fun v => by simp
  have h := congrArg Prod.fst (inner_zero (x t).1 (fun i => ((x t).2.1 i).1) S.cell N)
  simp only [Prod.fst_sum, Prod.fst_zero] at h
  simp only [strainRate, law, edges, force, glide, hs]
  congr 1
  simp only [one_mul, one_smul, smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.fst_sum, mul_add, Finset.sum_add_distrib,
    ← Finset.mul_sum, h, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The forces along the glide planes cancel in the wall. -/
theorem glide_zero (y L : ℝ) (N : ℕ) :
    ∑ k ∈ copies N, (push ((0, y) - L • ((k.1 : ℝ), (k.2 : ℝ)))).1 = 0 := by
  have h : ∑ k ∈ copies N, (push ((0, y) - L • ((k.1 : ℝ), (k.2 : ℝ)))).1
      = -∑ k ∈ copies N, (push ((0, y) - L • ((k.1 : ℝ), (k.2 : ℝ)))).1 := by
    conv_rhs => rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun k => (-k.1, k.2)) (fun k => (-k.1, k.2)) ?_ ?_ (by simp) (by simp)
      fun k _ => ?_
    · intro k hk; simp only [copies, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [copies, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
    · simp [push]; ring
  exact self_eq_neg.1 h

theorem exists_history (b B M a p : ℝ) (N : ℕ) (S : Setting Unit Empty)
    (y : ℝ → State ((ℝ × ℝ) × ℝ) Unit) :
    IsHistory (law b B M a p N) S ∅ y fun t => wall a p S (M * (b * S.stress) * t) := by
  refine ⟨by simp, by simp, fun _ _ _ => trivial, fun t ht _ => ⟨by simp [wall], fun i _ => ?_⟩,
    fun t _ => ⟨by simp [wall], fun i _ => ?_⟩, by simp, fun T _ => ?_⟩
  · have hv : (law b B M a p N).velocity S (wall a p S (M * (b * S.stress) * t)) i
        = ((M * (b * S.stress), 0), |M * (b * S.stress)|) := by
      simp only [law, edges, glide, force, wall, one_mul, one_smul, Prod.fst_add, Prod.smul_fst,
        Prod.fst_sum, Prod.mk_sub_mk, sub_self, glide_zero, Finset.sum_const_zero, smul_zero,
        add_zero]
    have h1 : HasDerivAt (fun s : ℝ => M * (b * S.stress) * s) (M * (b * S.stress)) t := by
      simpa using (hasDerivAt_id t).const_mul (M * (b * S.stress))
    have h2 : HasDerivAt (fun s : ℝ => |M * (b * S.stress) * s|) |M * (b * S.stress)| t := by
      have h3 : HasDerivAt (fun s : ℝ => |M * (b * S.stress)| * s) |M * (b * S.stress)| t := by
        simpa using (hasDerivAt_id t).const_mul |M * (b * S.stress)|
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [abs_mul _ s, abs_of_pos hs]
    rw [hv]
    exact (h1.prodMk (hasDerivAt_const t _)).prodMk h2
  · exact (by fun_prop : Continuous fun s : ℝ => (((M * (b * S.stress) * s,
      i * (S.cell / count a p S)), |M * (b * S.stress) * s|) : (ℝ × ℝ) × ℝ)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  · generalize hx : (fun t : ℝ => wall a p S (M * (b * S.stress) * t)) = x
    have h : strainRate (law b B M a p N) S x = fun _ =>
        (Finset.range (count a p S)).card * (M * b ^ 2 * S.stress) / S.cell ^ 2 := by
      funext t; rw [rate_eq, ← hx]; rfl
    rw [h]; exact intervalIntegrable_const

theorem creepRate (b B M a p : ℝ) (N : ℕ) (S : Setting Unit Empty) :
    CreepRate (law b B M a p N) S
      (count a p S * (M * b ^ 2 * S.stress) / S.cell ^ 2) := by
  have : (law b B M a p N).start S = Measure.dirac (wall a p S 0) := rfl
  rw [CreepRate, this, ae_dirac_eq, eventually_pure]
  refine ⟨⟨∅, fun _ => wall a p S 0, _, exists_history b B M a p N S _, by simp⟩,
    fun J y x hx h0 => ?_⟩
  have hJ : J = ∅ := eq_empty_of_forall_notMem fun t ht => (hx.jump t ht).1
  subst hJ
  let _ : TopologicalSpace (Finset ℕ) := ⊥
  have _ : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
  have hcont : ContinuousOn (fun t => (x t).1) (Ici 0) := by
    intro t ht
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    rcases (mem_Ici.1 ht).eq_or_lt with h | h
    · subst h
      rw [← insert_Ioi, nhdsWithin_insert, eventually_sup, eventually_pure]
      exact ⟨rfl, (hx.right 0 le_rfl).1.mono fun _ h => h.1⟩
    · exact nhdsWithin_le_nhds ((hx.motion t h (by simp)).1.mono fun _ h => h.1)
  have hcard : ∀ t, 0 ≤ t → (x t).1.card = count a p S := by
    intro t ht
    have : (x t).1 = (x 0).1 := isPreconnected_Ici.constant hcont ht self_mem_Ici
    rw [this, h0]; simp [wall]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have : strain (law b B M a p N) S ∅ y x t
      = ∫ _ in (0 : ℝ)..t, count a p S * (M * b ^ 2 * S.stress) / S.cell ^ 2 := by
    rw [strain, empty_inter, finsum_mem_empty, add_zero]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.le] at hs
    simp only [rate_eq, hcard s hs.1]
  rw [this, intervalIntegral.integral_const]
  simp; field_simp

/-- The creep rate of the wall: stress exponent `3 + p`, exponent of the length `p`. -/
theorem bulkRate {b B M a p σ : ℝ} (N : ℕ) {l : Unit → ℝ} (q : Empty → ℝ) (ha : 0 < a) (hσ : 0 < σ)
    (hl : 0 < l ()) : BulkRate (law b B M a p N) σ l q
      (M * b ^ 2 / a ^ 2 * σ ^ 3 * (σ * l () / a) ^ p) := by
  refine ⟨_, Eventually.of_forall fun L => creepRate b B M a p N ⟨σ, L, l, q⟩, ?_⟩
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (σ / a) ^ 2 * (σ * l () / a) ^ p)
    (by positivity)).comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  have h2 := h1.mul_const (M * b ^ 2 * σ)
  convert h2 using 2 with L
  · simp only [count, Function.comp]
    rw [show (σ * L / a) ^ 2 * (σ * l () / a) ^ p = (σ / a) ^ 2 * (σ * l () / a) ^ p * L ^ 2 by ring]
    ring
  · ring

/-- Theorem 4, applied to a wall whose number of dislocations is made such that the stress exponent is
10.18. The exponent of the length is then 7.18, and their difference is 3. -/
theorem Example.sum_rule_applied : ∃ D : ℝ × (Unit → ℝ) × (Empty → ℝ) →L[ℝ] ℝ,
    D (1, 0, 0) = 10.18 ∧ D (0, Pi.single () 1, 0) = 7.18 ∧
    D (1, 0, 0) + ∑ k, D (0, 0, Pi.single k 1) - ∑ i, D (0, Pi.single i 1, 0) = 1 + 2 := by
  let R : ℝ → (Unit → ℝ) → (Empty → ℝ) → ℝ := fun σ l _ =>
    1 * 1 ^ 2 / 1 ^ 2 * σ ^ 3 * (σ * l () / 1) ^ (7.18 : ℝ)
  let D : ℝ × (Unit → ℝ) × (Empty → ℝ) →L[ℝ] ℝ := (10.18 : ℝ) • ContinuousLinearMap.fst ℝ ℝ _ +
    (7.18 : ℝ) • (ContinuousLinearMap.proj ()).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
  have hR : logRate R = D := by
    funext z
    have e : Real.exp z.1 * Real.exp (z.2.1 ()) = Real.exp (z.1 + z.2.1 ()) :=
      (Real.exp_add _ _).symm
    simp only [logRate, R, D, one_pow, mul_one, div_one, one_mul, e]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow (by positivity),
      Real.log_exp, Real.log_exp]
    simp; ring
  refine ⟨D, by simp [D], by simp [D], sum_rule (covariant 1 1 1 1 7.18 3) (R := R) (z := 0)
    (Eventually.of_forall fun y => ⟨bulkRate 3 _ one_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩)
    (hR ▸ D.hasFDerivAt)⟩
  positivity

/-- `bulkRate` with all constants 1 and the exponent 2 of the length, for which the creep rate is `σ³ (σ l)²`. -/
theorem Example.rate {σ l : ℝ} (q : Empty → ℝ) (hσ : 0 < σ) (hl : 0 < l) :
    BulkRate (law 1 1 1 1 2 3) σ (fun _ => l) q (σ ^ 3 * (σ * l) ^ 2) := by
  have h := bulkRate (b := 1) (B := 1) (M := 1) (a := 1) (p := 2) 3 (l := fun _ => l) q one_pos hσ hl
  simpa using h

/-- Theorem 1, applied to the wall with the creep rate `σ³ (σ l)²`. With the length 5 and the stress 2 the creep rate is 800.
With the length 10 and the stress 1 it is 100. The factor between them is `2 ^ 3`. -/
theorem Example.trade_applied : (800 : ℝ) = 2 ^ (1 + 2 : ℝ) * 100 :=
  trade (covariant 1 1 1 1 2 3) (σ := 1) (l := fun _ => 5) (p := Empty.elim) two_pos
    (by have h := Example.rate (σ := 2 * 1) (l := 5) Empty.elim (by norm_num) (by norm_num); norm_num at h ⊢; exact h)
    (by have h := Example.rate (σ := 1) (l := 2 * 5) (fun k => Empty.elim k / 2) one_pos (by norm_num); norm_num at h ⊢; exact h)

/-- Theorem 2, applied to a wall with the mobility 2, whose number of dislocations is set by the stress alone. The creep rate
is `2 σ³` for every fixed length. -/
theorem Example.natural_applied : (∀ σ > 0, ∀ l : Unit → ℝ, ∀ q : Empty → ℝ, (∀ i, 0 < l i) → (∀ k, 0 < q k) →
      BulkRate (law 1 1 2 1 0 3) σ l q (2 * σ ^ 3)) ∧
    ∀ σ > (0 : ℝ), 2 * σ ^ 3 = 2 * 1 ^ 3 * σ ^ (1 + 2 : ℝ) := by
  have h : ∀ σ > 0, ∀ l : Unit → ℝ, ∀ q : Empty → ℝ, (∀ i, 0 < l i) → (∀ k, 0 < q k) →
      BulkRate (law 1 1 2 1 0 3) σ l q (2 * σ ^ 3) := fun σ hσ l q hl _ => by
    simpa using bulkRate (b := 1) (B := 1) (M := 2) (a := 1) (p := 0) 3 q one_pos hσ (hl ())
  exact ⟨h, fun σ hσ => natural (covariant 1 1 2 1 0 3) (R := fun σ => 2 * σ ^ 3) h hσ⟩

/-- Theorem 3, applied to the wall of `Example.trade_applied`: with the length 5 the creep rate is 25 at the stress 1, and 32
times as large at the stress 2. The measured exponent is 5. The length 10 then makes the creep rate `2 ^ (5 - 3) = 4` times as
large. -/
theorem Example.structure_pays_applied : (100 : ℝ) = 2 ^ (5 - (1 + 2) : ℝ) * 25 :=
  structure_pays (covariant 1 1 1 1 2 3) (n := 5) (σ := 1) (l := fun _ => 5) (p := Empty.elim) two_pos
    (by
      have h := Example.rate (σ := 2 * 1) (l := 5) Empty.elim (by norm_num) (by norm_num)
      rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; norm_num at h ⊢; exact h)
    (by have h := Example.rate (σ := 1) (l := 2 * 5) (fun k => Empty.elim k / 2) one_pos (by norm_num); norm_num at h ⊢; exact h)

end Wall
end CreepExponent
