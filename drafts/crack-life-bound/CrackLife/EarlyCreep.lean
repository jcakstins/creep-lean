module

public import CrackLife.Growth

/-!
# Growth of cracks in early creep

Soon after loading, cracks grow faster than in steady creep. If the growth law has a factor `g` that
depends on the time only, the same cracks grow by the law of steady creep in the time `∫ g`.

* `clock`, `change`, `clock_int`: the changed time `∫ g`, and integrals over it.
* `Cracks`, `Early`: cracks without a growth law, and with the factor `g` on the growth law.
* `Early.slow`, `Early.slow_area`: the same cracks in the changed time.
* `Early.life`: Theorem 5, which is Theorem 2 with `∫ g` in place of the time.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLife

/-! ## The changed time -/

/-- The factor `g` between the times `0` and `T`, and `1` outside. -/
def factor (T : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := (Ioc 0 T).piecewise g 1

/-- The changed time: `∫ g` from `0` to `t`. -/
def clock (T : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, factor T g s

section Clock
variable {T : ℝ} {g : ℝ → ℝ} (gi : IntegrableOn g (Ioc 0 T))

theorem factor_eq {t : ℝ} (ht : t ∈ Ioc 0 T) : factor T g t = g t := piecewise_eq_of_mem _ _ _ ht

theorem factor_out {t : ℝ} (ht : t ∉ Ioc 0 T) : factor T g t = 1 := piecewise_eq_of_notMem _ _ _ ht

/-- The factor is positive at every time. -/
theorem factor_pos (gp : ∀ t ∈ Ioc 0 T, 0 < g t) (t : ℝ) : 0 < factor T g t := by
  by_cases h : t ∈ Ioc 0 T
  · rw [factor_eq h]
    exact gp t h
  · rw [factor_out h]
    exact one_pos

theorem factor_meas (gm : Measurable g) : Measurable (factor T g) :=
  gm.piecewise measurableSet_Ioc measurable_one

include gi

/-- The factor can be integrated over every interval. -/
theorem factor_int (a b : ℝ) : IntervalIntegrable (factor T g) volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.congr_fun_ae (f := (Ioc 0 T).indicator g + (Ioc 0 T)ᶜ.indicator 1) ?_
    (Filter.Eventually.of_forall fun t => by
      by_cases h : t ∈ Ioc 0 T
      · simp only [Pi.add_apply]
        rw [indicator_of_mem h, indicator_of_notMem (by simpa using h), factor_eq h, add_zero]
      · simp only [Pi.add_apply]
        rw [indicator_of_notMem h, indicator_of_mem (by simpa using h), factor_out h]
        simp)
  exact ((gi.integrable_indicator measurableSet_Ioc).integrableOn).add
    ((integrableOn_const (by simp)).indicator measurableSet_Ioc.compl)

/-- The changed time between two times. -/
theorem clock_sub (a b : ℝ) : clock T g b - clock T g a = ∫ t in a..b, factor T g t :=
  intervalIntegral.integral_interval_sub_left (factor_int gi _ _) (factor_int gi _ _)

omit gi in
theorem clock_zero : clock T g 0 = 0 := intervalIntegral.integral_same

omit gi in
theorem clock_end (hT : 0 ≤ T) : clock T g T = ∫ t in (0 : ℝ)..T, g t := by
  unfold clock
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => factor_eq ht

omit gi in
theorem clock_nonneg (gp : ∀ t ∈ Ioc 0 T, 0 < g t) (hT : 0 ≤ T) : 0 ≤ clock T g T :=
  intervalIntegral.integral_nonneg hT fun t _ => (factor_pos gp t).le

/-- The changed time rises with the time. -/
theorem clock_strict (gp : ∀ t ∈ Ioc 0 T, 0 < g t) : StrictMono (clock T g) := fun a b hab => by
  have := intervalIntegral.intervalIntegral_pos_of_pos (factor_int gi a b) (factor_pos gp) hab
  linarith [clock_sub gi a b]

theorem clock_cont : Continuous (clock T g) :=
  intervalIntegral.continuous_primitive (factor_int gi) 0

/-- The changed time takes every value: before time `0` and after time `T` it runs as the time. -/
theorem clock_surj : Function.Surjective (clock T g) := by
  refine (clock_cont gi).surjective ?_ ?_
  · have h : (fun t => clock T g T + (t - T)) =ᶠ[Filter.atTop] clock T g := by
      filter_upwards [Filter.eventually_ge_atTop T] with t ht
      have e : ∫ s in T..t, factor T g s = ∫ _ in T..t, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
        rw [uIoc_of_le ht] at hs
        exact factor_out fun h => absurd h.2 (not_le.2 hs.1)
      have := clock_sub gi T t
      rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
      linarith
    refine Filter.Tendsto.congr' h (Filter.tendsto_atTop_add_const_left _ _ ?_)
    exact Filter.tendsto_atTop_add_const_right _ (-T) Filter.tendsto_id
  · have h : id =ᶠ[Filter.atBot] clock T g := by
      filter_upwards [Filter.eventually_le_atBot 0] with t ht
      have e : ∫ s in t..0, factor T g s = ∫ _ in t..0, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
        rw [uIoc_of_le ht] at hs
        exact factor_out fun h => absurd h.1 (not_lt.2 hs.2)
      have := clock_sub gi t 0
      rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one, clock_zero] at this
      simp only [id]
      linarith
    exact Filter.Tendsto.congr' h Filter.tendsto_id

/-- The changed time as a change of variable. -/
def change (gp : ∀ t ∈ Ioc 0 T, 0 < g t) : ℝ ≃o ℝ :=
  (clock_strict gi gp).orderIsoOfSurjective _ (clock_surj gi)

/-- An integral over the changed time as one over the time. -/
theorem clock_int (gm : Measurable g) (gp : ∀ t ∈ Ioc 0 T, 0 < g t) (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc 0 (clock T g T))) :
    IntegrableOn (fun t => g t * f (clock T g t)) (Ioc 0 T) ∧
      ∫ t in (0 : ℝ)..T, g t * f (clock T g t) = ∫ t in (0 : ℝ)..clock T g T, f t := by
  set c := (change gi gp).toHomeomorph.toMeasurableEquiv with hc
  have m := clock_strict gi gp
  have pre (a b : ℝ) : c ⁻¹' Ioc (clock T g a) (clock T g b) = Ioc a b := by
    ext t
    exact and_congr m.lt_iff_lt m.le_iff_le
  have pre0 := pre 0 T
  rw [clock_zero] at pre0
  have dm : Measurable fun t => (factor T g t).toNNReal := (factor_meas gm).real_toNNReal
  have push : (volume.withDensity fun t => ((factor T g t).toNNReal : ENNReal)).map c = volume := by
    refine (Measure.ext_of_Ioc volume _ fun a b hab => ?_).symm
    obtain ⟨a, rfl⟩ := clock_surj gi a
    obtain ⟨b, rfl⟩ := clock_surj gi b
    rw [c.map_apply, pre, withDensity_apply _ measurableSet_Ioc, Real.volume_Ioc, clock_sub gi,
      intervalIntegral.integral_of_le (m.lt_iff_lt.1 hab).le,
      ofReal_integral_eq_lintegral_ofReal ((factor_int gi a b).1)
        (Filter.Eventually.of_forall fun t => (factor_pos gp t).le)]
    rfl
  have same : EqOn (fun t => (factor T g t).toNNReal • f (c t)) (fun t => g t * f (clock T g t))
      (Ioc 0 T) := fun t ht => by
    simp only [NNReal.smul_def, smul_eq_mul]
    rw [Real.coe_toNNReal _ (factor_pos gp _).le, factor_eq ht]
    rfl
  have h0 := clock_nonneg gp hT
  constructor
  · rw [← push, c.measurableEmbedding.integrableOn_map_iff, pre0, IntegrableOn,
      restrict_withDensity measurableSet_Ioc,
      integrable_withDensity_iff_integrable_smul dm] at hf
    exact IntegrableOn.congr_fun hf same measurableSet_Ioc
  · rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le h0]
    nth_rw 2 [← push]
    rw [c.measurableEmbedding.setIntegral_map, pre0,
      setIntegral_withDensity_eq_setIntegral_smul dm _ measurableSet_Ioc]
    exact (setIntegral_congr_fun measurableSet_Ioc same).symm

end Clock

/-! ## Cracks that grow faster than in steady creep -/

/-- Cracks that grow from time `0` to time `T`, without a growth law. `C` is the `C*` that the body
with its present cracks has in steady creep, and `Ω` the creep power that it has there. -/
structure Cracks (X : Type*) [MeasurableSpace X] (S T : ℝ) where
  /-- time × length of front -/
  ν : Measure (ℝ × X)
  /-- `C*` of steady creep at a time and a point of a front -/
  C : ℝ × X → ℝ
  /-- speed of the front there -/
  v : ℝ × X → ℝ
  /-- complementary creep power of the whole body in steady creep -/
  Ω : ℝ → ℝ
  /-- `C*` is not negative -/
  C_nonneg : ∀ z, 0 ≤ C z
  /-- cracks do not heal -/
  v_nonneg : ∀ z, 0 ≤ v z
  /-- all fronts together are longer than `S` at almost no time -/
  length_le : ∀ s, MeasurableSet s → s ⊆ Ioc 0 T → ν (s ×ˢ univ) ≤ ENNReal.ofReal S * volume s
  /-- the grown area is finite -/
  v_int : IntegrableOn v (Ioc 0 T ×ˢ univ) ν
  /-- what the fronts release is finite -/
  power_int : IntegrableOn (fun z => C z * v z) (Ioc 0 T ×ˢ univ) ν
  /-- the creep power rises at least by what the fronts release: `C*` times new area -/
  balance : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∫ z in Ioc a b ×ˢ univ, C z * v z ∂ν ≤ Ω b - Ω a

/-- Area by which the cracks have grown at time `t`. -/
def Cracks.area {X : Type*} [MeasurableSpace X] {S T : ℝ} (e : Cracks X S T) (t : ℝ) : ℝ :=
  ∫ z in Ioc 0 t ×ˢ univ, e.v z ∂e.ν

/-- Cracks that grow faster than in steady creep: the growth law has a factor `g` that depends on
the time. -/
structure Early (X : Type*) [MeasurableSpace X] (D q S T : ℝ) (g : ℝ → ℝ) extends Cracks X S T where
  /-- the growth law of early creep, or any slower growth -/
  law : ∀ z, z.1 ∈ Ioc 0 T → v z ≤ D * (g z.1 * C z ^ q)

namespace Early
variable {X : Type*} [MeasurableSpace X] {D q S T : ℝ} {g : ℝ → ℝ}

section Slow
variable (e : Early X D q S T g) (hD : 0 ≤ D) (gm : Measurable g)
  (gi : IntegrableOn g (Ioc 0 T)) (gp : ∀ t ∈ Ioc 0 T, 0 < g t)

/-- The change of time, at every point of the fronts. -/
def move : ℝ × X ≃ᵐ ℝ × X :=
  (change gi gp).toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl X)

theorem move_apply (z : ℝ × X) : move (X := X) gi gp z = (clock T g z.1, z.2) := rfl

/-- The points of the fronts between two changed times are those between the two times. -/
theorem move_pre (a b : ℝ) : move (X := X) gi gp ⁻¹' (Ioc (clock T g a) (clock T g b) ×ˢ univ)
    = Ioc a b ×ˢ univ := by
  have m := clock_strict gi gp
  ext z
  simp only [mem_preimage, move_apply, mem_prod, mem_Ioc, mem_univ, and_true, m.lt_iff_lt,
    m.le_iff_le]

/-- time × length of front, in the changed time -/
def slowν : Measure (ℝ × X) :=
  (e.ν.withDensity fun z => ENNReal.ofReal (factor T g z.1)).map (move gi gp)

/-- The density of `slowν`, in the form that the integration lemmas ask for. -/
theorem slowν_eq : e.slowν gi gp
    = (e.ν.withDensity fun z => ((factor T g z.1).toNNReal : ENNReal)).map (move gi gp) := rfl

include gm in
theorem dens : Measurable fun z : ℝ × X => (factor T g z.1).toNNReal :=
  ((factor_meas gm).comp measurable_fst).real_toNNReal

include gm in
/-- An integral over the fronts in the changed time as one over the fronts in the time. -/
theorem slow_int {f : ℝ × X → ℝ} {F : ℝ × X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (h : ∀ z, z.1 ∈ Ioc 0 T → g z.1 * F (move gi gp z) = f z) :
    ∫ z in Ioc (clock T g a) (clock T g b) ×ˢ univ, F z ∂(e.slowν gi gp)
      = ∫ z in Ioc a b ×ˢ univ, f z ∂e.ν := by
  have ms : MeasurableSet (Ioc a b ×ˢ (univ : Set X)) := measurableSet_Ioc.prod MeasurableSet.univ
  rw [slowν_eq, (move gi gp).measurableEmbedding.setIntegral_map, move_pre,
    setIntegral_withDensity_eq_setIntegral_smul (dens gm) _ ms]
  refine setIntegral_congr_fun ms fun z hz => ?_
  have hz' : z.1 ∈ Ioc 0 T := ⟨ha.trans_lt hz.1.1, hz.1.2.trans hb⟩
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (factor_pos gp _).le, factor_eq hz', h z hz']

include gm in
/-- A function of the fronts can be integrated in the changed time if it can be in the time. -/
theorem slow_integrable {f : ℝ × X → ℝ} {F : ℝ × X → ℝ}
    (h : ∀ z, z.1 ∈ Ioc 0 T → g z.1 * F (move gi gp z) = f z)
    (hf : IntegrableOn f (Ioc 0 T ×ˢ univ) e.ν) :
    IntegrableOn F (Ioc 0 (clock T g T) ×ˢ univ) (e.slowν gi gp) := by
  have ms : MeasurableSet (Ioc 0 T ×ˢ (univ : Set X)) := measurableSet_Ioc.prod MeasurableSet.univ
  rw [← clock_zero (T := T) (g := g), slowν_eq,
    (move gi gp).measurableEmbedding.integrableOn_map_iff, move_pre, IntegrableOn,
    restrict_withDensity ms, integrable_withDensity_iff_integrable_smul (dens gm)]
  refine IntegrableOn.congr_fun hf (fun z hz => ?_) ms
  simp only [NNReal.smul_def, smul_eq_mul, Function.comp]
  rw [Real.coe_toNNReal _ (factor_pos gp _).le, factor_eq hz.1, h z hz.1]

include gm in
/-- In the changed time the fronts together are never longer than `S`. -/
theorem slow_length (hS : 0 ≤ S) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    e.slowν gi gp (Ioc (clock T g a) (clock T g b) ×ˢ univ)
      ≤ ENNReal.ofReal (S * (clock T g b - clock T g a)) := by
  have ms : MeasurableSet (Ioc a b ×ˢ (univ : Set X)) := measurableSet_Ioc.prod MeasurableSet.univ
  have gm' : Measurable fun t => ENNReal.ofReal (factor T g t) := (factor_meas gm).ennreal_ofReal
  have le : (e.ν.restrict (Ioc a b ×ˢ univ)).map Prod.fst
      ≤ ENNReal.ofReal S • volume.restrict (Ioc a b) := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    convert e.length_le (s ∩ Ioc a b) (hs.inter measurableSet_Ioc)
      (inter_subset_right.trans (Ioc_subset_Ioc ha hb)) using 2
    ext z
    simp
  rw [slowν, (move gi gp).map_apply, move_pre, withDensity_apply _ ms,
    ← lintegral_map (f := fun t => ENNReal.ofReal (factor T g t)) gm' measurable_fst]
  refine (lintegral_mono' le le_rfl).trans ?_
  rw [lintegral_smul_measure, clock_sub gi, intervalIntegral.integral_of_le hab,
    ENNReal.ofReal_mul hS, ofReal_integral_eq_lintegral_ofReal ((factor_int gi a b).1)
      (Filter.Eventually.of_forall fun t => (factor_pos gp t).le)]
  rfl

/-- **Early creep is a change of time.** In the time `∫ g` the same cracks grow by the law of steady
creep. -/
def slow (hS : 0 ≤ S) : Growth X D q S (clock T g T) where
  ν := e.slowν gi gp
  C := fun z => e.C ((move gi gp).symm z)
  v := fun z => (Ioc 0 T ×ˢ univ).indicator (fun y => e.v y / g y.1) ((move gi gp).symm z)
  Ω := fun s => e.Ω ((change gi gp).symm s)
  C_nonneg := fun z => e.C_nonneg _
  v_nonneg := fun z => indicator_nonneg (fun y (hy : y ∈ Ioc 0 T ×ˢ univ) =>
    div_nonneg (e.v_nonneg y) (gp _ hy.1).le) _
  law := fun z => by
    set y := (move gi gp).symm z
    by_cases h : y ∈ Ioc 0 T ×ˢ (univ : Set X)
    · rw [indicator_of_mem h, div_le_iff₀ (gp _ h.1)]
      exact (e.law y h.1).trans_eq (by ring)
    · rw [indicator_of_notMem h]
      exact mul_nonneg hD (Real.rpow_nonneg (e.C_nonneg y) q)
  length_le := fun a b ha hab hb => by
    obtain ⟨a, rfl⟩ := clock_surj gi a
    obtain ⟨b, rfl⟩ := clock_surj gi b
    have m := clock_strict gi gp
    rw [← clock_zero (T := T) (g := g), m.le_iff_le] at ha
    exact e.slow_length gm gi gp hS ha (m.le_iff_le.1 hab) (m.le_iff_le.1 hb)
  v_int := e.slow_integrable gm gi gp (fun z hz => by
    rw [MeasurableEquiv.symm_apply_apply, indicator_of_mem (mk_mem_prod hz trivial)]
    exact mul_div_cancel₀ _ (gp _ hz).ne') e.v_int
  power_int := e.slow_integrable gm gi gp (fun z hz => by
    rw [MeasurableEquiv.symm_apply_apply, indicator_of_mem (mk_mem_prod hz trivial)]
    have := (gp _ hz).ne'
    field_simp) e.power_int
  balance := fun a b ha hab hb => by
    obtain ⟨a, rfl⟩ := clock_surj gi a
    obtain ⟨b, rfl⟩ := clock_surj gi b
    have m := clock_strict gi gp
    rw [← clock_zero (T := T) (g := g), m.le_iff_le] at ha
    rw [e.slow_int gm gi gp (f := fun z => e.C z * e.v z) ha (m.le_iff_le.1 hb) (fun z hz => by
      rw [MeasurableEquiv.symm_apply_apply, indicator_of_mem (mk_mem_prod hz trivial)]
      have := (gp _ hz).ne'
      field_simp)]
    have hs : ∀ t, (change gi gp).symm (clock T g t) = t := (change gi gp).symm_apply_apply
    rw [hs, hs]
    exact e.balance a b ha (m.le_iff_le.1 hab) (m.le_iff_le.1 hb)

/-- The cracks have grown by the same area in both times. -/
theorem slow_area (hS : 0 ≤ S) {t : ℝ} (ht : t ≤ T) :
    (e.slow hD gm gi gp hS).area (clock T g t) = e.area t := by
  have h := e.slow_int gm gi gp (f := e.v)
    (F := (e.slow hD gm gi gp hS).v) le_rfl ht fun z hz => by
      change g z.1 * (Ioc 0 T ×ˢ univ).indicator (fun y => e.v y / g y.1)
        ((move gi gp).symm (move gi gp z)) = _
      rw [MeasurableEquiv.symm_apply_apply, indicator_of_mem (mk_mem_prod hz trivial)]
      exact mul_div_cancel₀ _ (gp _ hz).ne'
  rwa [clock_zero] at h

end Slow

/-- **Theorem 5 (early creep).** Theorem 2 with `∫ g` in place of the time. -/
theorem life (e : Early X D q S T g) (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (gm : Measurable g) (gi : IntegrableOn g (Ioc 0 T)) (gp : ∀ t ∈ Ioc 0 T, 0 < g t)
    (k : ℕ) (α U p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ e.area T)
    (U0 : U 0 ≤ e.Ω 0) (hU : ∀ i < k, ∀ t ∈ Icc 0 T, e.area t = α (i + 1) → e.Ω t ≤ U (i + 1))
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (slope : ∀ i < k, p i * (α (i + 1) - α i) = U (i + 1) - U i) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * ∫ t in (0 : ℝ)..T, g t := by
  have m := clock_strict gi gp
  have hs : ∀ t, (change gi gp).symm (clock T g t) = t := (change gi gp).symm_apply_apply
  rw [← clock_end hT]
  refine (e.slow hD.le gm gi gp hS).life hD hq hS (clock_nonneg gp hT) k α U p α0 αm
    (reached.trans_eq (e.slow_area hD.le gm gi gp hS le_rfl).symm) ?_ ?_ hp pm slope
  · change U 0 ≤ e.Ω ((change gi gp).symm 0)
    rw [← clock_zero (T := T) (g := g), hs]
    exact U0
  · intro i hi s hs' ha
    obtain ⟨t, rfl⟩ := clock_surj gi s
    rw [← clock_zero (T := T) (g := g)] at hs'
    have ht : t ∈ Icc 0 T := ⟨m.le_iff_le.1 hs'.1, m.le_iff_le.1 hs'.2⟩
    rw [e.slow_area hD.le gm gi gp hS ht.2] at ha
    change e.Ω ((change gi gp).symm (clock T g t)) ≤ _
    rw [hs]
    exact hU i hi t ht ha

end Early

end CrackLife
