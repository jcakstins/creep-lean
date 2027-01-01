module

public import Mathlib

/-!
# Growth of cracks and rise of the creep power

Cracks grow by a power law of `C*`, and the creep power of the body rises at least by what their
fronts release. The grown area, the time and the creep power are then related.

* `young_core`, `point_bound`: the inequality at one point of a front.
* `Growth`: growing cracks. `Growth.area` is the grown area.
* `Growth.one_step`: Theorem 1, the grown area against the time and the rise of the creep power.
* `Growth.steps`, `Growth.life`: Theorem 2, the same in steps of the time and of the grown area.
* `steady`, `steady_sharp`: a front at constant `C*`, for which Theorem 1 is an equality.
* `Growth.scale`, `sum_scale`: a factor on the creep power.
-/

open MeasureTheory Set

@[expose] public noncomputable section

namespace CrackLife

/-! ## One point of a front -/

/-- The inequality behind everything: `x^q (1 + q - q x) ≤ 1`. -/
theorem young_core {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    (1 + q) * x ^ q ≤ 1 + q * x ^ (1 + q) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := q / (1 + q)) (w₂ := 1 / (1 + q))
    (p₁ := x ^ (1 + q)) (p₂ := 1) (by positivity) (by positivity) (by positivity) (by norm_num)
    (by field_simp; ring)
  rw [← Real.rpow_mul hx, Real.one_rpow, mul_one,
    show (1 + q) * (q / (1 + q)) = q by field_simp] at h
  calc (1 + q) * x ^ q
      ≤ (1 + q) * (q / (1 + q) * x ^ (1 + q) + 1 / (1 + q) * 1) := by gcongr
    _ = 1 + q * x ^ (1 + q) := by
        field_simp
        ring

/-- One point of a crack front. `v` is its speed, `c` its `C*`, and `p` any positive number. -/
theorem point_bound {q D p v c : ℝ} (hq : 0 < q) (hD : 0 < D) (hp : 0 < p) (hc : 0 ≤ c)
    (hv : 0 ≤ v) (law : v ≤ D * c ^ q) :
    (1 + q) * p ^ (-q) * v - q * p ^ (-(1 + q)) * (c * v) ≤ D := by
  have hpq : 0 < p ^ q := Real.rpow_pos_of_pos hp q
  have e1 : p ^ (-q) = (p ^ q)⁻¹ := Real.rpow_neg hp.le q
  have e2 : p ^ (-(1 + q)) = (p ^ q)⁻¹ * p⁻¹ := by
    rw [Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one, mul_inv, mul_comm]
  have key : (1 + q) * p ^ (-q) * v - q * p ^ (-(1 + q)) * (c * v)
      = (p ^ q)⁻¹ * (1 + q - q * (c / p)) * v := by
    rw [e1, e2]
    field_simp
  rw [key]
  rcases le_or_gt (1 + q - q * (c / p)) 0 with h | h
  · have : (p ^ q)⁻¹ * (1 + q - q * (c / p)) * v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) hv
    linarith
  · have hy := young_core hq (x := c / p) (by positivity)
    rw [Real.rpow_one_add' (by positivity) (by positivity)] at hy
    calc (p ^ q)⁻¹ * (1 + q - q * (c / p)) * v
        ≤ (p ^ q)⁻¹ * (1 + q - q * (c / p)) * (D * c ^ q) := by gcongr
      _ = D * ((c / p) ^ q * (1 + q - q * (c / p))) := by
          rw [Real.div_rpow hc hp.le]
          field_simp
      _ ≤ D * 1 := by
          gcongr
          linarith
      _ = D := mul_one D

/-! ## Growing cracks -/

/-- Cracks that grow from time `0` to time `T`. `X` labels the points of all crack fronts, and
`ν` measures time × front length, so that fronts may lengthen, join, vanish and appear. -/
structure Growth (X : Type*) [MeasurableSpace X] (D q S T : ℝ) where
  /-- time × length of front -/
  ν : Measure (ℝ × X)
  /-- `C*` at a time and a point of a front -/
  C : ℝ × X → ℝ
  /-- speed of the front there -/
  v : ℝ × X → ℝ
  /-- complementary creep power of the whole body -/
  Ω : ℝ → ℝ
  /-- `C*` is not negative -/
  C_nonneg : ∀ z, 0 ≤ C z
  /-- cracks do not heal -/
  v_nonneg : ∀ z, 0 ≤ v z
  /-- the growth law, or any slower growth -/
  law : ∀ z, v z ≤ D * C z ^ q
  /-- all fronts together are never longer than `S` -/
  length_le : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ν (Ioc a b ×ˢ univ) ≤ ENNReal.ofReal (S * (b - a))
  /-- the grown area is finite -/
  v_int : IntegrableOn v (Ioc 0 T ×ˢ univ) ν
  /-- what the fronts release is finite -/
  power_int : IntegrableOn (fun z => C z * v z) (Ioc 0 T ×ˢ univ) ν
  /-- the creep power rises at least by what the fronts release: `C*` times new area -/
  balance : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∫ z in Ioc a b ×ˢ univ, C z * v z ∂ν ≤ Ω b - Ω a

variable {X : Type*} [MeasurableSpace X] {D q S T : ℝ}

/-- Area by which the cracks have grown at time `t`. -/
def Growth.area (g : Growth X D q S T) (t : ℝ) : ℝ := ∫ z in Ioc 0 t ×ˢ univ, g.v z ∂g.ν

/-- The area grown between two times. -/
theorem Growth.area_sub (g : Growth X D q S T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    g.area b - g.area a = ∫ z in Ioc a b ×ˢ univ, g.v z ∂g.ν := by
  have hu : Ioc 0 b ×ˢ (univ : Set X) = Ioc 0 a ×ˢ univ ∪ Ioc a b ×ˢ univ := by
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc ha hab]
  have hd : Disjoint (Ioc 0 a ×ˢ (univ : Set X)) (Ioc a b ×ˢ univ) := by
    rw [Set.disjoint_prod]
    left
    exact Set.disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2.1)
  have h1 := g.v_int.mono_set (prod_mono (Ioc_subset_Ioc_right (hab.trans hb)) (subset_refl univ))
  have h2 := g.v_int.mono_set (prod_mono (Ioc_subset_Ioc ha hb) (subset_refl (univ : Set X)))
  unfold Growth.area
  rw [hu, setIntegral_union hd (measurableSet_Ioc.prod MeasurableSet.univ) h1 h2]
  ring

/-- Growth between two times, against the rise of the creep power, for any positive `p`. -/
theorem Growth.interval (g : Growth X D q S T) (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) {a b p : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    (1 + q) * p ^ (-q) * (g.area b - g.area a) - q * p ^ (-(1 + q)) * (g.Ω b - g.Ω a)
      ≤ D * S * (b - a) := by
  set R : Set (ℝ × X) := Ioc a b ×ˢ univ
  have hsub : R ⊆ Ioc 0 T ×ˢ univ := prod_mono (Ioc_subset_Ioc ha hb) (subset_refl _)
  have iv := g.v_int.mono_set hsub
  have ic := g.power_int.mono_set hsub
  have hfin : g.ν R < ⊤ := (g.length_le a b ha hab hb).trans_lt ENNReal.ofReal_lt_top
  have hr : g.ν.real R ≤ S * (b - a) := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hS (by linarith)) (g.length_le a b ha hab hb)
  have hm : MeasurableSet R := measurableSet_Ioc.prod MeasurableSet.univ
  have h1 : ∫ z in R, ((1 + q) * p ^ (-q) * g.v z - q * p ^ (-(1 + q)) * (g.C z * g.v z)) ∂g.ν
      ≤ ∫ _ in R, D ∂g.ν := by
    refine setIntegral_mono_on ((iv.const_mul _).sub (ic.const_mul _))
      (integrableOn_const hfin.ne) hm fun z _ => ?_
    exact point_bound hq hD hp (g.C_nonneg z) (g.v_nonneg z) (g.law z)
  rw [integral_sub (iv.const_mul _) (ic.const_mul _), integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul, ← g.area_sub ha hab hb] at h1
  have h2 := mul_le_mul_of_nonneg_left (g.balance a b ha hab hb)
    (by positivity : 0 ≤ q * p ^ (-(1 + q)))
  nlinarith [mul_le_mul_of_nonneg_right hr hD.le]

theorem Growth.area_zero (g : Growth X D q S T) : g.area 0 = 0 := by simp [Growth.area]

/-- The grown area never falls. -/
theorem Growth.area_mono (g : Growth X D q S T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    g.area a ≤ g.area b := by
  have := g.area_sub ha hab hb
  have h : 0 ≤ ∫ z in Ioc a b ×ˢ univ, g.v z ∂g.ν := integral_nonneg fun z => g.v_nonneg z
  linarith

/-- The creep power never falls. -/
theorem Growth.power_mono (g : Growth X D q S T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) : g.Ω a ≤ g.Ω b := by
  have h : 0 ≤ ∫ z in Ioc a b ×ˢ univ, g.C z * g.v z ∂g.ν :=
    integral_nonneg fun z => mul_nonneg (g.C_nonneg z) (g.v_nonneg z)
  linarith [g.balance a b ha hab hb]

/-- **Theorem 1.** The area grown in the time `T`, to the power `1 + q`, is at most
`D S T` times the rise of the creep power to the power `q`. -/
theorem Growth.one_step (g : Growth X D q S T) (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S)
    (hT : 0 ≤ T) : g.area T ^ (1 + q) ≤ D * S * T * (g.Ω T - g.Ω 0) ^ q := by
  have hE : 0 ≤ g.Ω T - g.Ω 0 := by linarith [g.power_mono le_rfl hT le_rfl]
  have hα : 0 ≤ g.area T := by
    have := g.area_mono le_rfl hT le_rfl
    rwa [g.area_zero] at this
  have hDS : 0 ≤ D * S * T := by positivity
  have key := fun (p : ℝ) (hp : 0 < p) => g.interval hD hq hS hp le_rfl hT le_rfl
  simp only [g.area_zero, sub_zero] at key
  rcases hα.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by positivity)]
    positivity
  rcases hE.eq_or_lt with hE0 | hE0
  · exfalso
    have hr : 0 < g.area T / (D * S * T + 1) := by positivity
    have h := key ((g.area T / (D * S * T + 1)) ^ (1 / q)) (by positivity)
    rw [← hE0, mul_zero, sub_zero, ← Real.rpow_mul hr.le,
      show 1 / q * -q = -1 by field_simp, Real.rpow_neg_one, inv_div] at h
    have : (1 + q) * ((D * S * T + 1) / g.area T) * g.area T = (1 + q) * (D * S * T + 1) := by
      field_simp
    rw [this] at h
    nlinarith
  · set α := g.area T
    set E := g.Ω T - g.Ω 0
    have hp : 0 < E / α := by positivity
    have h := key (E / α) hp
    have e : (E / α) ^ (-(1 + q)) * E = (E / α) ^ (-q) * α := by
      rw [show -(1 + q) = -q - 1 by ring, Real.rpow_sub_one hp.ne']
      field_simp
    have h' : (E / α) ^ (-q) * α ≤ D * S * T := by nlinarith
    rw [Real.rpow_neg hp.le, Real.div_rpow hE hα, inv_div] at h'
    have hEq : 0 < E ^ q := by positivity
    calc α ^ (1 + q) = α ^ q / E ^ q * α * E ^ q := by
          rw [Real.rpow_add h0, Real.rpow_one]
          field_simp
      _ ≤ _ := by gcongr

/-! ## Many steps -/

/-- **Summation by parts.** `w` are the factors and `η` the errors. -/
theorem abel (w η : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), w i * (η (i + 1) - η i)
      = w m * η (m + 1) - w 0 * η 0 + ∑ i ∈ Finset.range m, (w i - w (i + 1)) * η (i + 1) := by
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- **Theorem 2 (steps).** `t i` are times, `U i` is an upper bound of the creep power at `t i` for
`i ≥ 1` and a lower bound at the start, and `p i` is the slope of `U` against the grown area in step
`i`. If the slopes do not fall, the time is at least the sum of `area grown / (D S (p i)^q)`. -/
theorem Growth.steps (g : Growth X D q S T) (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S)
    (k : ℕ) (t U p : ℕ → ℝ) (t0 : t 0 = 0) (tm : ∀ i < k, t i ≤ t (i + 1)) (tT : t k ≤ T)
    (U0 : U 0 ≤ g.Ω 0) (hU : ∀ i < k, g.Ω (t (i + 1)) ≤ U (i + 1))
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (slope : ∀ i < k, p i * (g.area (t (i + 1)) - g.area (t i)) = U (i + 1) - U i) :
    ∑ i ∈ Finset.range k, (g.area (t (i + 1)) - g.area (t i)) * p i ^ (-q) ≤ D * S * t k := by
  have mono : MonotoneOn t (Iic k) :=
    monotoneOn_of_le_succ ordConnected_Iic fun i _ _ hi => tm i hi
  have tn : ∀ i ≤ k, 0 ≤ t i := fun i hi => t0 ▸ mono (Nat.zero_le k) hi (Nat.zero_le i)
  -- the errors `η` of the estimates, summed by parts
  set w : ℕ → ℝ := fun i => p i ^ (-(1 + q)) with hw
  set η : ℕ → ℝ := fun i => g.Ω (t i) - U i with hη
  have w0 : ∀ i < k, 0 ≤ w i := fun i hi => Real.rpow_nonneg (hp i hi).le _
  have late : ∀ i < k, η (i + 1) ≤ 0 := fun i hi => sub_nonpos.2 (hU i hi)
  have errors : ∑ i ∈ Finset.range k, w i * (η (i + 1) - η i) ≤ 0 := by
    rcases k with _ | m
    · simp
    have start : 0 ≤ w 0 * η 0 :=
      mul_nonneg (w0 0 (by omega)) (by simpa only [hη, t0, sub_nonneg] using U0)
    have middle : ∑ i ∈ Finset.range m, (w i - w (i + 1)) * η (i + 1) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      have fall : w (i + 1) ≤ w i :=
        Real.rpow_le_rpow_of_nonpos (hp i (by omega)) (pm i (by omega)) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 fall) (late i (by omega))
    have last := mul_nonpos_of_nonneg_of_nonpos (w0 m (by omega)) (late m (by omega))
    rw [abel]
    linarith
  have each : ∀ i ∈ Finset.range k, (g.area (t (i + 1)) - g.area (t i)) * p i ^ (-q)
      ≤ D * S * (t (i + 1) - t i) + q * (w i * (η (i + 1) - η i)) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have h := g.interval hD hq hS (hp i hi) (tn i hi.le) (tm i hi)
      ((mono (mem_Iic.2 hi) (mem_Iic.2 le_rfl) hi).trans tT)
    have e : w i * (U (i + 1) - U i) = p i ^ (-q) * (g.area (t (i + 1)) - g.area (t i)) := by
      have := (hp i hi).ne'
      rw [← slope i hi, hw]
      simp only
      rw [show -(1 + q) = -q - 1 by ring, Real.rpow_sub_one this]
      field_simp
    simp only [hη]
    linear_combination h + q * e
  calc ∑ i ∈ Finset.range k, (g.area (t (i + 1)) - g.area (t i)) * p i ^ (-q)
      ≤ ∑ i ∈ Finset.range k, (D * S * (t (i + 1) - t i) + q * (w i * (η (i + 1) - η i))) :=
        Finset.sum_le_sum each
    _ = D * S * t k + q * ∑ i ∈ Finset.range k, w i * (η (i + 1) - η i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub, t0,
          sub_zero]
    _ ≤ D * S * t k := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hq.le errors)

/-- The grown area is continuous in time: a front of finite length has no area. -/
theorem Growth.area_continuousOn (g : Growth X D q S T) : ContinuousOn g.area (Icc 0 T) := by
  intro s hs
  set R : Set (ℝ × X) := Ioc 0 T ×ˢ univ with hR
  have hRm : MeasurableSet R := measurableSet_Ioc.prod MeasurableSet.univ
  have eqa : ∀ t ∈ Icc 0 T, g.area t
      = ∫ z in R, (Ioc 0 t ×ˢ (univ : Set X)).indicator g.v z ∂g.ν := by
    intro t ht
    rw [integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ), Measure.restrict_restrict
      (measurableSet_Ioc.prod MeasurableSet.univ), hR, prod_inter_prod, univ_inter,
      Ioc_inter_Ioc, sup_idem, min_eq_left ht.2]
    rfl
  have null : ∀ᵐ z ∂(g.ν.restrict R), z.1 ≠ s := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rcases hs.1.eq_or_lt with h0 | h0
    · change (g.ν.restrict R) (Prod.fst ⁻¹' {s}) = 0
      rw [Measure.restrict_apply (measurable_fst (measurableSet_singleton s))]
      convert measure_empty (μ := g.ν)
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hR, mem_prod, mem_Ioc,
        mem_empty_iff_false, iff_false]
      rintro ⟨h, h', _⟩
      linarith [h'.1]
    · refine le_antisymm ?_ zero_le
      have b : ∀ e ∈ Ioc 0 s, (g.ν.restrict R) {z | z.1 = s} ≤ ENNReal.ofReal (S * e) := by
        intro e he
        have := g.length_le (s - e) s (by linarith [he.2]) (by linarith [he.1]) hs.2
        rw [sub_sub_cancel] at this
        refine (Measure.restrict_apply_le _ _).trans ((measure_mono ?_).trans this)
        intro z hz
        have hz : z.1 = s := hz
        exact ⟨⟨by linarith [he.1], hz.le⟩, trivial⟩
      have lim : Filter.Tendsto (fun e : ℝ => ENNReal.ofReal (S * e)) (nhdsWithin 0 (Ioi 0))
          (nhds 0) := by
        have : Filter.Tendsto (fun e : ℝ => ENNReal.ofReal (S * e)) (nhds 0)
            (nhds (ENNReal.ofReal (S * 0))) :=
          (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
        rw [mul_zero, ENNReal.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto lim (Filter.eventually_of_mem (Ioc_mem_nhdsGT h0) b)
  have main : ContinuousWithinAt (fun t => ∫ z in R, (Ioc 0 t ×ˢ (univ : Set X)).indicator g.v z
      ∂g.ν) (Icc 0 T) s := by
    refine continuousWithinAt_of_dominated (bound := fun z => ‖g.v z‖) ?_ ?_ g.v_int.norm ?_
    · exact Filter.Eventually.of_forall fun t =>
        g.v_int.aestronglyMeasurable.indicator (measurableSet_Ioc.prod MeasurableSet.univ)
    · exact Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun z =>
        norm_indicator_le_norm_self _ _
    · filter_upwards [null] with z hz
      apply ContinuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne hz with h | h
      · refine (continuousAt_const (y := (Ioc 0 s ×ˢ (univ : Set X)).indicator g.v z)).congr ?_
        filter_upwards [lt_mem_nhds h] with t ht
        simp [indicator, mem_prod, h.le, ht.le]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [gt_mem_nhds h] with t ht
        simp [indicator, mem_prod, not_le.2 ht]
  exact main.congr eqa (eqa s hs)

/-- **Theorem 2, by areas.** `α 0 = 0 < α 1 < … < α k` are grown areas, `U i` bounds the creep power
from above whenever the grown area is `α i` (`i ≥ 1`), and `U 0` bounds it from below at the start.
If the slopes `p i` of `U` do not fall and the cracks have grown by `α k` within `T`, then
`T ≥ Σ (α (i+1) - α i) / (D S (p i)^q)`. -/
theorem Growth.life (g : Growth X D q S T) (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (k : ℕ) (α U p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (U0 : U 0 ≤ g.Ω 0) (hU : ∀ i < k, ∀ t ∈ Icc 0 T, g.area t = α (i + 1) → g.Ω t ≤ U (i + 1))
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (slope : ∀ i < k, p i * (α (i + 1) - α i) = U (i + 1) - U i) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have ex : ∀ i ≤ k, ∃ t ∈ Icc 0 T, g.area t = α i := fun i hi =>
    intermediate_value_Icc hT g.area_continuousOn
      ⟨(g.area_zero.trans α0.symm).trans_le (αm.monotone (Nat.zero_le i)),
        (αm.monotone hi).trans reached⟩
  choose! t ht hA using ex
  let s : ℕ → ℝ := fun i => if i = 0 then 0 else t i
  have hs : ∀ i ≤ k, s i ∈ Icc 0 T ∧ g.area (s i) = α i := by
    intro i hi
    by_cases h : i = 0
    · subst h
      simp [s, g.area_zero, α0, hT]
    · simp only [s, h, ite_false]
      exact ⟨ht i hi, hA i hi⟩
  have hm : ∀ i < k, s i ≤ s (i + 1) := by
    intro i hi
    by_contra h
    have := g.area_mono (hs (i + 1) hi).1.1 (not_le.1 h).le (hs i hi.le).1.2
    rw [(hs _ hi).2, (hs _ hi.le).2] at this
    exact absurd (αm (Nat.lt_succ_self i)) (not_lt.2 this)
  have h := g.steps hD hq hS k s U p rfl hm (hs k le_rfl).1.2 U0
    (fun i hi => hU i hi _ (hs _ hi).1 (hs _ hi).2) hp pm
    (fun i hi => by rw [(hs _ hi).2, (hs _ hi.le).2]; exact slope i hi)
  have e : ∑ i ∈ Finset.range k, (g.area (s (i + 1)) - g.area (s i)) * p i ^ (-q)
      = ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.1 hi
      rw [(hs _ this).2, (hs _ this.le).2]
  rw [e] at h
  exact h.trans (by have := (hs k le_rfl).1.2; gcongr)

/-! ## A front at constant `C*` -/

/-- Growth at one constant `C*`, which is `c`, on a front of constant length `S`. -/
def steady (D q S T c : ℝ) (hD : 0 ≤ D) (hS : 0 ≤ S) (hc : 0 < c) : Growth Unit D q S T where
  ν := (ENNReal.ofReal S • volume).prod (Measure.dirac ())
  C := fun _ => c
  v := fun _ => D * c ^ q
  Ω := fun t => S * (c * (D * c ^ q)) * t
  C_nonneg := fun _ => hc.le
  v_nonneg := fun _ => by positivity
  law := fun _ => le_rfl
  length_le := fun a b _ _ _ => by
    rw [Measure.prod_prod, smul_apply, Real.volume_Ioc, smul_eq_mul,
      ← ENNReal.ofReal_mul hS]
    simp
  v_int := integrableOn_const (by
    rw [Measure.prod_prod, smul_apply, Real.volume_Ioc]
    simpa using ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  power_int := integrableOn_const (by
    rw [Measure.prod_prod, smul_apply, Real.volume_Ioc]
    simpa using ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  balance := fun a b _ hab _ => by
    rw [setIntegral_const, Measure.real, Measure.prod_prod, smul_apply, Real.volume_Ioc]
    simp only [measure_univ, mul_one, smul_eq_mul, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal (by linarith)]
    exact le_of_eq (by ring)

/-- The grown area of this front rises in proportion to the time. -/
theorem steady_area {D q S T c : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    (steady D q S T c hD hS hc).area t = S * (D * c ^ q) * t := by
  change ∫ z in Ioc 0 t ×ˢ univ, D * c ^ q
    ∂((ENNReal.ofReal S • volume).prod (Measure.dirac ())) = _
  rw [setIntegral_const, Measure.real, Measure.prod_prod, smul_apply, Real.volume_Ioc]
  simp only [measure_univ, mul_one, smul_eq_mul, ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal (by linarith), sub_zero]
  ring

/-- **The bound is the best possible**: at constant `C*`, Theorem 1 is an equality. -/
theorem steady_sharp {D q S T c : ℝ} (hD : 0 < D) (hS : 0 < S) (hT : 0 < T) (hc : 0 < c) :
    let g := steady D q S T c hD.le hS.le hc
    g.area T ^ (1 + q) = D * S * T * (g.Ω T - g.Ω 0) ^ q := by
  intro g
  have ha : g.area T = S * (D * c ^ q) * T := steady_area hD.le hS.le hc hT.le
  have hw : g.Ω T - g.Ω 0 = S * (D * c ^ q) * T * c := by
    change S * (c * (D * c ^ q)) * T - S * (c * (D * c ^ q)) * 0 = _
    ring
  have hx : 0 < S * (D * c ^ q) * T := by positivity
  rw [ha, hw, Real.mul_rpow hx.le hc.le, Real.rpow_add hx, Real.rpow_one]
  ring

/-! ## A factor on the creep power -/

/-- A factor `c` on the creep power, with the same growth of the cracks. The constant of the growth
law becomes `D c^(-q)`. -/
def Growth.scale (g : Growth X D q S T) {c : ℝ} (hc : 0 < c) :
    Growth X (D * c ^ (-q)) q S T where
  ν := g.ν
  C := fun z => c * g.C z
  v := g.v
  Ω := fun t => c * g.Ω t
  C_nonneg := fun z => mul_nonneg hc.le (g.C_nonneg z)
  v_nonneg := g.v_nonneg
  law := fun z => (g.law z).trans (le_of_eq (by
    have := (Real.rpow_pos_of_pos hc q).ne'
    rw [Real.mul_rpow hc.le (g.C_nonneg z), Real.rpow_neg hc.le]
    field_simp))
  length_le := g.length_le
  v_int := g.v_int
  power_int := by simpa only [mul_assoc, IntegrableOn] using g.power_int.const_mul c
  balance := fun a b h1 h2 h3 => by
    have := mul_le_mul_of_nonneg_left (g.balance a b h1 h2 h3) hc.le
    simp only [mul_assoc]
    rw [integral_const_mul]
    linarith

/-- A factor `r` on all slopes `p i` is a factor `r ^ (-q)` on the sum of Theorem 2. -/
theorem sum_scale {r q : ℝ} (hr : 0 < r) (k : ℕ) (δ p : ℕ → ℝ) (hp : ∀ i < k, 0 ≤ p i) :
    ∑ i ∈ Finset.range k, δ i * (r * p i) ^ (-q)
      = r ^ (-q) * ∑ i ∈ Finset.range k, δ i * p i ^ (-q) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Real.mul_rpow hr.le (hp i (Finset.mem_range.1 hi))]
  ring

end CrackLife
