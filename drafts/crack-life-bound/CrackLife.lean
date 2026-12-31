import Mathlib

/-!
# A guaranteed life for cracks in a creeping body

`README.md` beside this file says in words what is proved here, what is assumed and what is not known.

* `Growth.one_step`: Theorem 1, the grown area against the time and the rise of the creep power.
* `Growth.life`: Theorem 2, the same in steps.
* `creepPower_mono`, `creepPower_bar_le`, `le_creepPower_bar`, `creepPower_bundle`: Theorem 3, the
  creep power of a cracked body and of a bar with cracks in one cross-section.
* `bar_life`: Theorem 4, the guaranteed life of that bar.
* `steady_sharp`: Theorem 1 cannot be improved.
* `Wires`: an example with numbers, to which Theorem 4 is applied.
-/
open MeasureTheory Set
noncomputable section
namespace CrackLife

/-- The inequality behind everything: `x^q (1 + q - q x) ≤ 1`. -/
theorem young_core {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) : (1 + q) * x ^ q ≤ 1 + q * x ^ (1 + q) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := q / (1 + q)) (w₂ := 1 / (1 + q))
    (p₁ := x ^ (1 + q)) (p₂ := 1) (by positivity) (by positivity) (by positivity) (by norm_num)
    (by field_simp; ring)
  rw [← Real.rpow_mul hx, Real.one_rpow, mul_one,
    show (1 + q) * (q / (1 + q)) = q by field_simp] at h
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 + q)
  calc _ ≤ _ := this
    _ = _ := by field_simp; ring

/-- One point of a crack front. `v` is its speed, `c` its `C*`, and `p` any positive number. -/
theorem point_bound {q D p v c : ℝ} (hq : 0 < q) (hD : 0 < D) (hp : 0 < p) (hc : 0 ≤ c)
    (hv : 0 ≤ v) (law : v ≤ D * c ^ q) :
    (1 + q) * p ^ (-q) * v - q * p ^ (-(1 + q)) * (c * v) ≤ D := by
  have hpq : 0 < p ^ q := Real.rpow_pos_of_pos hp q
  have e1 : p ^ (-q) = (p ^ q)⁻¹ := Real.rpow_neg hp.le q
  have e2 : p ^ (-(1 + q)) = (p ^ q)⁻¹ * p⁻¹ := by
    rw [Real.rpow_neg hp.le, Real.rpow_add hp, Real.rpow_one, mul_inv, mul_comm]
  have key : (1 + q) * p ^ (-q) * v - q * p ^ (-(1 + q)) * (c * v)
      = (p ^ q)⁻¹ * (1 + q - q * (c / p)) * v := by rw [e1, e2]; field_simp
  rw [key]
  rcases le_or_gt (1 + q - q * (c / p)) 0 with h | h
  · have : (p ^ q)⁻¹ * (1 + q - q * (c / p)) * v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) hv
    linarith
  · have hy := young_core hq (x := c / p) (by positivity)
    have hs : (c / p) ^ (1 + q) = (c / p) * (c / p) ^ q := by
      rcases hc.eq_or_lt with h0 | h0
      · rw [← h0, zero_div, Real.zero_rpow (by positivity), zero_mul]
      · rw [Real.rpow_add (by positivity), Real.rpow_one]
    rw [hs] at hy
    calc (p ^ q)⁻¹ * (1 + q - q * (c / p)) * v
        ≤ (p ^ q)⁻¹ * (1 + q - q * (c / p)) * (D * c ^ q) := by gcongr
      _ = D * ((c / p) ^ q * (1 + q - q * (c / p))) := by
          rw [Real.div_rpow hc hp.le]; field_simp
      _ ≤ D * 1 := by gcongr; linarith
      _ = D := mul_one D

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
  C_nonneg : ∀ z, 0 ≤ C z
  v_nonneg : ∀ z, 0 ≤ v z
  /-- the growth law, or any slower growth -/
  law : ∀ z, v z ≤ D * C z ^ q
  /-- all fronts together are never longer than `S` -/
  length_le : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ν (Ioc a b ×ˢ univ) ≤ ENNReal.ofReal (S * (b - a))
  v_int : IntegrableOn v (Ioc 0 T ×ˢ univ) ν
  power_int : IntegrableOn (fun z => C z * v z) (Ioc 0 T ×ˢ univ) ν
  /-- the creep power rises at least by what the fronts release: `C*` times new area -/
  balance : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∫ z in Ioc a b ×ˢ univ, C z * v z ∂ν ≤ Ω b - Ω a

variable {X : Type*} [MeasurableSpace X] {D q S T : ℝ}

/-- Area by which the cracks have grown at time `t`. -/
def Growth.area (g : Growth X D q S T) (t : ℝ) : ℝ := ∫ z in Ioc 0 t ×ˢ univ, g.v z ∂g.ν

theorem Growth.area_sub (g : Growth X D q S T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    g.area b - g.area a = ∫ z in Ioc a b ×ˢ univ, g.v z ∂g.ν := by
  have hu : Ioc 0 b ×ˢ (univ : Set X) = Ioc 0 a ×ˢ univ ∪ Ioc a b ×ˢ univ := by
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc ha hab]
  have hd : Disjoint (Ioc 0 a ×ˢ (univ : Set X)) (Ioc a b ×ˢ univ) := by
    rw [Set.disjoint_prod]; left
    exact Set.disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2.1)
  have h1 := g.v_int.mono_set (prod_mono (Ioc_subset_Ioc_right (hab.trans hb)) (subset_refl univ))
  have h2 := g.v_int.mono_set (prod_mono (Ioc_subset_Ioc ha hb) (subset_refl (univ : Set X)))
  unfold Growth.area
  rw [hu, setIntegral_union hd (measurableSet_Ioc.prod MeasurableSet.univ) h1 h2]; ring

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

theorem Growth.area_mono (g : Growth X D q S T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    g.area a ≤ g.area b := by
  have := g.area_sub ha hab hb
  have h : 0 ≤ ∫ z in Ioc a b ×ˢ univ, g.v z ∂g.ν := integral_nonneg fun z => g.v_nonneg z
  linarith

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
    have := g.area_mono le_rfl hT le_rfl; rwa [g.area_zero] at this
  have hDS : 0 ≤ D * S * T := by positivity
  have key := fun (p : ℝ) (hp : 0 < p) => g.interval hD hq hS hp le_rfl hT le_rfl
  simp only [g.area_zero, sub_zero] at key
  rcases hα.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (by positivity)]; positivity
  rcases hE.eq_or_lt with hE0 | hE0
  · exfalso
    have hr : 0 < g.area T / (D * S * T + 1) := by positivity
    have h := key ((g.area T / (D * S * T + 1)) ^ (1 / q)) (by positivity)
    rw [← hE0, mul_zero, sub_zero, ← Real.rpow_mul hr.le,
      show 1 / q * -q = -1 by field_simp, Real.rpow_neg_one, inv_div] at h
    have : (1 + q) * ((D * S * T + 1) / g.area T) * g.area T = (1 + q) * (D * S * T + 1) := by
      field_simp
    rw [this] at h; nlinarith
  · set α := g.area T
    set E := g.Ω T - g.Ω 0
    have hp : 0 < E / α := by positivity
    have h := key (E / α) hp
    have e : (E / α) ^ (-(1 + q)) * E = (E / α) ^ (-q) * α := by
      rw [show -(1 + q) = -q - 1 by ring, Real.rpow_sub_one hp.ne']; field_simp
    have h' : (E / α) ^ (-q) * α ≤ D * S * T := by nlinarith
    rw [Real.rpow_neg hp.le, Real.div_rpow hE hα, inv_div] at h'
    have hEq : 0 < E ^ q := by positivity
    calc α ^ (1 + q) = α ^ q / E ^ q * α * E ^ q := by
          rw [Real.rpow_add h0, Real.rpow_one]; field_simp
      _ ≤ _ := by gcongr

/-- **Theorem 2 (steps).** `t i` are times, `U i` is an upper bound of the creep power at `t i` for
`i ≥ 1` and a lower bound at the start, and `p i` is the slope of `U` against the grown area in step
`i`. If the slopes do not fall, the time is at least the sum of `area grown / (D S (p i)^q)`. -/
theorem Growth.steps (g : Growth X D q S T) (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S)
    (k : ℕ) (t U p : ℕ → ℝ) (t0 : t 0 = 0) (tm : ∀ i < k, t i ≤ t (i + 1)) (tT : t k ≤ T)
    (U0 : U 0 ≤ g.Ω 0) (hU : ∀ i < k, g.Ω (t (i + 1)) ≤ U (i + 1))
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (slope : ∀ i < k, p i * (g.area (t (i + 1)) - g.area (t i)) = U (i + 1) - U i) :
    ∑ i ∈ Finset.range k, (g.area (t (i + 1)) - g.area (t i)) * p i ^ (-q) ≤ D * S * t k := by
  have tn : ∀ i ≤ k, 0 ≤ t i := by
    intro i; induction i with
    | zero => intro _; exact t0.ge
    | succ i ih => intro h; exact (ih (by omega)).trans (tm i (by omega))
  have tk : ∀ j i, i + j = k → t i ≤ t k := by
    intro j; induction j with
    | zero => intro i h; rw [← h, add_zero]
    | succ j ih => intro i h; exact (tm i (by omega)).trans (ih (i + 1) (by omega))
  -- summation by parts
  have abel : ∀ m, m + 1 ≤ k → ∑ i ∈ Finset.range (m + 1), p i ^ (-(1 + q)) *
      ((g.Ω (t (i + 1)) - g.Ω (t i)) - (U (i + 1) - U i))
      ≤ p m ^ (-(1 + q)) * (g.Ω (t (m + 1)) - U (m + 1)) := by
    intro m; induction m with
    | zero =>
      intro h
      have : 0 ≤ p 0 ^ (-(1 + q)) := (Real.rpow_pos_of_pos (hp 0 (by omega)) _).le
      simp only [zero_add, Finset.sum_range_one, t0]
      nlinarith
    | succ m ih =>
      intro h
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 : p (m + 1) ^ (-(1 + q)) ≤ p m ^ (-(1 + q)) :=
        Real.rpow_le_rpow_of_nonpos (hp m (by omega)) (pm m (by omega)) (by linarith)
      have h3 := hU m (by omega)
      nlinarith
  have sumt : ∑ i ∈ Finset.range k, D * S * (t (i + 1) - t i) = D * S * t k := by
    rw [← Finset.mul_sum, Finset.sum_range_sub, t0, sub_zero]
  rw [← sumt]
  have each : ∀ i ∈ Finset.range k, (g.area (t (i + 1)) - g.area (t i)) * p i ^ (-q)
      ≤ D * S * (t (i + 1) - t i) + q * (p i ^ (-(1 + q)) *
        ((g.Ω (t (i + 1)) - g.Ω (t i)) - (U (i + 1) - U i))) := by
    intro i hi
    have hik := Finset.mem_range.1 hi
    have h := g.interval hD hq hS (hp i hik) (tn i (by omega)) (tm i hik)
      ((tk (k - (i + 1)) (i + 1) (by omega)).trans tT)
    have e : p i ^ (-(1 + q)) * (U (i + 1) - U i)
        = p i ^ (-q) * (g.area (t (i + 1)) - g.area (t i)) := by
      rw [← slope i hik, show -(1 + q) = -q - 1 by ring, Real.rpow_sub_one (hp i hik).ne']
      field_simp [(hp i hik).ne']
    nlinarith
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum (f := fun i => p i ^ (-(1 + q)) *
    ((g.Ω (t (i + 1)) - g.Ω (t i)) - (U (i + 1) - U i)))]
  rcases k with _ | m
  · simp
  · have h1 := abel m le_rfl
    have h2 : p m ^ (-(1 + q)) * (g.Ω (t (m + 1)) - U (m + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos (hp m (by omega)) _).le
        (by linarith [hU m (by omega)])
    nlinarith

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
      ext z; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hR, mem_prod, mem_Ioc, mem_empty_iff_false,
        iff_false]
      rintro ⟨h, h', _⟩; linarith [h'.1]
    · refine le_antisymm ?_ zero_le
      have b : ∀ e ∈ Ioc 0 s, (g.ν.restrict R) {z | z.1 = s} ≤ ENNReal.ofReal (S * e) := by
        intro e he
        have := g.length_le (s - e) s (by linarith [he.2]) (by linarith [he.1]) hs.2
        rw [sub_sub_cancel] at this
        refine (Measure.restrict_apply_le _ _).trans ((measure_mono ?_).trans this)
        intro z hz; exact ⟨⟨by rw [show z.1 = s from hz]; linarith [he.1], le_of_eq hz⟩, trivial⟩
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
      ⟨by rw [g.area_zero, ← α0]; exact αm.monotone (Nat.zero_le i),
        (αm.monotone hi).trans reached⟩
  choose! t ht hA using ex
  let s : ℕ → ℝ := fun i => if i = 0 then 0 else t i
  have hs : ∀ i ≤ k, s i ∈ Icc 0 T ∧ g.area (s i) = α i := by
    intro i hi; by_cases h : i = 0
    · subst h; simp [s, g.area_zero, α0, hT]
    · simp only [s, h, ite_false]; exact ⟨ht i hi, hA i hi⟩
  have hm : ∀ i < k, s i ≤ s (i + 1) := by
    intro i hi; by_contra h
    have := g.area_mono (hs (i + 1) hi).1.1 (not_le.1 h).le (hs i hi.le).1.2
    rw [(hs _ hi).2, (hs _ hi.le).2] at this
    exact absurd (αm (Nat.lt_succ_self i)) (not_lt.2 this)
  have h := g.steps hD hq hS k s U p rfl hm (hs k le_rfl).1.2 U0
    (fun i hi => hU i hi _ (hs _ hi).1 (hs _ hi).2) hp pm
    (fun i hi => by rw [(hs _ hi).2, (hs _ hi.le).2]; exact slope i hi)
  have e : ∑ i ∈ Finset.range k, (g.area (s (i + 1)) - g.area (s i)) * p i ^ (-q)
      = ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.1 hi; rw [(hs _ this).2, (hs _ this.le).2]
  rw [e] at h
  exact h.trans (by have := (hs k le_rfl).1.2; gcongr)


/-! ## The creep power of a cracked body -/

/-- A virtual motion of a body: its strain-rate field, and the power that the loads do in it. -/
structure Motion (B E : Type*) where
  rate : B → E
  load : ℝ

section Body
variable {B E : Type*} [MeasurableSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A stress field is in equilibrium with the loads if its power is that of the loads in every
motion that the cracked body can make. -/
def Balances (vol : Measure B) (K : Set (Motion B E)) (σ : B → E) : Prop :=
  ∀ m ∈ K, Integrable (fun x => inner ℝ (σ x) (m.rate x)) vol ∧
    ∫ x, inner ℝ (σ x) (m.rate x) ∂vol = m.load

/-- The values of `∫ w(σ)` over all stress fields in equilibrium. -/
def powers (vol : Measure B) (w : E → ℝ) (K : Set (Motion B E)) : Set ℝ :=
  {e | ∃ σ, Balances vol K σ ∧ Integrable (fun x => w (σ x)) vol ∧ e = ∫ x, w (σ x) ∂vol}

/-- The complementary creep power in steady creep: the least of these values. -/
def creepPower (vol : Measure B) (w : E → ℝ) (K : Set (Motion B E)) : ℝ := sInf (powers vol w K)

variable {vol : Measure B} {w : E → ℝ} {K K' : Set (Motion B E)}

theorem powers_bddBelow (hw : ∀ s, 0 ≤ w s) : BddBelow (powers vol w K) :=
  ⟨0, by rintro e ⟨σ, _, _, rfl⟩; exact integral_nonneg fun x => hw _⟩

/-- Every stress field in equilibrium gives an upper bound. -/
theorem creepPower_le (hw : ∀ s, 0 ≤ w s) {σ : B → E} (h : Balances vol K σ)
    (hi : Integrable (fun x => w (σ x)) vol) : creepPower vol w K ≤ ∫ x, w (σ x) ∂vol :=
  csInf_le (powers_bddBelow hw) ⟨σ, h, hi, rfl⟩

/-- A crack, a longer crack or cracks that join allow more motions, and never lower the power. -/
theorem creepPower_mono (hw : ∀ s, 0 ≤ w s) (h : K ⊆ K') (hne : (powers vol w K').Nonempty) :
    creepPower vol w K ≤ creepPower vol w K' :=
  csInf_le_csInf (powers_bddBelow hw) hne
    fun _ ⟨σ, hb, hi, he⟩ => ⟨σ, fun m hm => hb m (h hm), hi, he⟩

/-- Every motion gives a lower bound. `d` is a dissipation function that goes with `w`. -/
theorem le_creepPower {d : E → ℝ} {m : Motion B E} (hm : m ∈ K)
    (hd : ∀ x s, inner ℝ s (m.rate x) ≤ w s + d (m.rate x))
    (hdi : Integrable (fun x => d (m.rate x)) vol) (hne : (powers vol w K).Nonempty) :
    m.load - ∫ x, d (m.rate x) ∂vol ≤ creepPower vol w K := by
  refine le_csInf hne ?_
  rintro e ⟨σ, hb, hi, rfl⟩
  obtain ⟨h1, h2⟩ := hb m hm
  rw [← h2, sub_le_iff_le_add, ← integral_add hi hdi]
  exact integral_mono h1 (hi.add hdi) fun x => hd x (σ x)

end Body

/-! ## Power-law creep -/

/-- Stresses and strain rates in three dimensions. -/
abbrev Tensor := EuclideanSpace ℝ (Fin 3 × Fin 3)

def trace (s : Tensor) : ℝ := s (0, 0) + s (1, 1) + s (2, 2)

/-- The deviator. -/
def dev (s : Tensor) : Tensor := WithLp.toLp 2 fun i => s i - if i.1 = i.2 then trace s / 3 else 0

/-- The equivalent stress of von Mises. -/
def mises (s : Tensor) : ℝ := √(3 / 2) * ‖dev s‖

/-- Complementary creep power per volume in Norton creep, `rate = A (stress)^n`. -/
def norton (A n : ℝ) (s : Tensor) : ℝ := A * mises s ^ (n + 1) / (n + 1)

/-- Uniaxial tension along the third axis. -/
def tension (s : ℝ) : Tensor := WithLp.toLp 2 fun i => if i = (2, 2) then s else 0

/-- Uniaxial stretching at constant volume. -/
def stretch (e : ℝ) : Tensor :=
  WithLp.toLp 2 fun i => if i = (2, 2) then e else if i = (0, 0) ∨ i = (1, 1) then -(e / 2) else 0

theorem mises_nonneg (s : Tensor) : 0 ≤ mises s := by unfold mises; positivity

theorem norton_nonneg {A n : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n) (s : Tensor) : 0 ≤ norton A n s := by
  have := mises_nonneg s; unfold norton; positivity

theorem mises_tension {s : ℝ} (hs : 0 ≤ s) : mises (tension s) = s := by
  have h : ‖dev (tension s)‖ = √(2 / 3 * s ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, dev, tension, trace]; ring
  rw [mises, h, ← Real.sqrt_mul (by norm_num), show 3 / 2 * (2 / 3 * s ^ 2) = s ^ 2 by ring,
    Real.sqrt_sq hs]

theorem inner_tension (s : ℝ) (e : Tensor) : inner ℝ (tension s) e = s * e (2, 2) := by
  simp [PiLp.inner_apply, tension]; ring

theorem inner_stretch_le (s : Tensor) {e : ℝ} (he : 0 ≤ e) :
    inner ℝ s (stretch e) ≤ mises s * e := by
  have h1 : inner ℝ s (stretch e) = inner ℝ (dev s) (stretch e) := by
    simp [PiLp.inner_apply, dev, stretch, trace, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
  have h2 : ‖stretch e‖ = √(3 / 2) * e := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq he, ← Real.sqrt_mul (by norm_num),
      Real.sqrt_sq he]
    congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, stretch]; ring
  rw [h1]
  calc _ ≤ ‖dev s‖ * ‖stretch e‖ := real_inner_le_norm _ _
    _ = _ := by rw [h2, mises]; ring

/-- `σ : ε ≤ w(σ) + (n/(n+1)) s₀ e` for a stretching at the rate `e = A s₀^n`. -/
theorem norton_young {A n s₀ : ℝ} (hA : 0 < A) (hn : 0 < n) (hs : 0 ≤ s₀) (s : Tensor) :
    inner ℝ s (stretch (A * s₀ ^ n)) ≤ norton A n s + n / (n + 1) * (A * s₀ ^ (n + 1)) := by
  refine (inner_stretch_le s (by positivity)).trans ?_
  have hm := mises_nonneg s
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (n + 1)) (w₂ := n / (n + 1))
    (p₁ := mises s ^ (n + 1)) (p₂ := s₀ ^ (n + 1)) (by positivity) (by positivity)
    (by positivity) (by positivity) (by field_simp; ring)
  rw [← Real.rpow_mul hm, ← Real.rpow_mul hs, show (n + 1) * (1 / (n + 1)) = 1 by field_simp,
    show (n + 1) * (n / (n + 1)) = n by field_simp, Real.rpow_one] at h
  have := mul_le_mul_of_nonneg_left h hA.le
  calc _ = A * (mises s * s₀ ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by unfold norton; ring

/-! ## A bar with cracks in one cross-section -/

section Bar
variable {Y : Type*} [MeasurableSpace Y] (F : Measure Y) [IsFiniteMeasure F] (H P : ℝ)

/-- A bar of any cross-section `Y`, with the area measure `F`, from `-H` to `H`. -/
abbrev bar : Measure (Y × ℝ) := F.prod (volume.restrict (Ioc (-H) H))

/-- A motion of the bar with the cracks `Z` in its mid section, under the load `P` at ends that stay
plane and parallel: `u` is the axial velocity, smooth along each line that does not meet a crack, and
the ends part at the rate `δ`. -/
def IsAxial (Z : Set Y) (m : Motion (Y × ℝ) Tensor) : Prop :=
  ∃ (u : Y × ℝ → ℝ) (δ : ℝ), m.load = P * δ ∧
    Integrable (fun x => m.rate x (2, 2)) (bar F H) ∧
    ∀ y ∉ Z, u (y, H) - u (y, -H) = δ ∧
      (∀ z ∈ Icc (-H) H, HasDerivWithinAt (fun z => u (y, z)) (m.rate (y, z) (2, 2)) (Icc (-H) H) z) ∧
      IntervalIntegrable (fun z => m.rate (y, z) (2, 2)) volume (-H) H

/-- The stress of a bar in which only the lines that meet no crack carry load. -/
def strips (Z : Set Y) (x : Y × ℝ) : Tensor := by
  classical exact if x.1 ∈ Z then 0 else tension (P / F.real Zᶜ)

variable {F H P}

theorem strips_balances (hH : 0 < H) {Z : Set Y} (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ)
    {K : Set (Motion (Y × ℝ) Tensor)} (hK : ∀ m ∈ K, IsAxial F H P Z m) :
    Balances (bar F H) K (strips F P Z) := by
  classical
  intro m hm
  obtain ⟨u, δ, hl, hi, hu⟩ := hK m hm
  set c := P / F.real Zᶜ with hc
  have e : (fun x : Y × ℝ => inner ℝ (strips F P Z x) (m.rate x))
      = (Zᶜ ×ˢ (univ : Set ℝ)).indicator (fun x => c * m.rate x (2, 2)) := by
    funext x
    by_cases h : x.1 ∈ Z
    · simp [strips, h, indicator]
    · simp [strips, h, indicator, inner_tension, hc]
  have hS : MeasurableSet (Zᶜ ×ˢ (univ : Set ℝ)) := hZ.compl.prod MeasurableSet.univ
  have hind : Integrable ((Zᶜ ×ˢ (univ : Set ℝ)).indicator (fun x => c * m.rate x (2, 2)))
      (bar F H) := (hi.const_mul c).indicator hS
  refine ⟨e ▸ hind, ?_⟩
  rw [e, integral_prod _ hind, hl]
  have inn : ∀ y, ∫ z in Ioc (-H) H, (Zᶜ ×ˢ (univ : Set ℝ)).indicator
      (fun x => c * m.rate x (2, 2)) (y, z) = Zᶜ.indicator (fun _ => c * δ) y := by
    intro y
    by_cases h : y ∈ Z
    · simp [indicator, h]
    · obtain ⟨h1, h2, h3⟩ := hu y h
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -H ≤ H)
        (f := fun z => u (y, z)) (f' := fun z => m.rate (y, z) (2, 2))
        (fun z hz => (h2 z hz).continuousWithinAt)
        (fun z hz => (h2 z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)) h3
      rw [intervalIntegral.integral_of_le (by linarith), h1] at this
      simp [indicator, h, integral_const_mul, this]
  simp_rw [inn]
  rw [integral_indicator hZ.compl, setIntegral_const, smul_eq_mul, hc]
  field_simp

/-- **Theorem 3a.** Whatever the number, the shapes and the places of the cracks in the section, the
creep power is at most that of a stress that is uniform over the uncracked area. -/
theorem creepPower_bar_le {A n : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hK : ∀ m ∈ K, IsAxial F H P Z m) :
    creepPower (bar F H) (norton A n) K
      ≤ 2 * H * F.real Zᶜ * (A * (P / F.real Zᶜ) ^ (n + 1) / (n + 1)) := by
  classical
  set k := A * (P / F.real Zᶜ) ^ (n + 1) / (n + 1) with hk
  have e : (fun x : Y × ℝ => norton A n (strips F P Z x))
      = (Zᶜ ×ˢ (univ : Set ℝ)).indicator (fun _ => k) := by
    funext x
    by_cases h : x.1 ∈ Z
    · have : mises (0 : Tensor) = 0 := by
        have := mises_tension (le_refl (0 : ℝ))
        rwa [show tension 0 = 0 by ext i; simp [tension]] at this
      simp [strips, h, indicator, norton, this, Real.zero_rpow (by linarith : n + 1 ≠ 0)]
    · simp [strips, h, indicator, norton, mises_tension (div_nonneg hP hF.le), hk]
  have hS : MeasurableSet (Zᶜ ×ˢ (univ : Set ℝ)) := hZ.compl.prod MeasurableSet.univ
  have h := creepPower_le (norton_nonneg hA hn) (strips_balances hH hZ hF hK)
    (e ▸ (integrable_const k).indicator hS)
  refine h.trans (le_of_eq ?_)
  rw [e, integral_indicator hS, setIntegral_const, smul_eq_mul, Measure.real, bar,
    Measure.prod_prod, ENNReal.toReal_mul]
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [ENNReal.toReal_ofReal (by linarith), Measure.real]; ring

/-- **Theorem 3b.** The creep power is at least that of the bar without cracks, if the bar can stretch
uniformly. -/
theorem le_creepPower_bar {A n : ℝ} (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 ≤ P)
    (hF : 0 < F.real univ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hm : (⟨fun _ => stretch (A * (P / F.real univ) ^ n), P * (2 * H * (A * (P / F.real univ) ^ n))⟩ :
      Motion (Y × ℝ) Tensor) ∈ K) (hne : (powers (bar F H) (norton A n) K).Nonempty) :
    2 * H * F.real univ * (A * (P / F.real univ) ^ (n + 1) / (n + 1))
      ≤ creepPower (bar F H) (norton A n) K := by
  set s := P / F.real univ with hs
  have hs0 : 0 ≤ s := by positivity
  have h := le_creepPower (d := fun _ => n / (n + 1) * (A * s ^ (n + 1))) hm
    (fun _ σ => norton_young hA hn hs0 σ) (integrable_const _) hne
  refine le_trans (le_of_eq ?_) h
  have hv : (bar F H).real univ = 2 * H * F.real univ := by
    rw [Measure.real, bar, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith), Measure.real]; ring
  have hp : P = s * F.real univ := by rw [hs]; field_simp
  have hpow : s ^ (n + 1) = s ^ n * s := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [Real.rpow_add h0, Real.rpow_one]
  rw [integral_const, hv, smul_eq_mul, hpow]
  simp only
  rw [show P * (2 * H * (A * s ^ n)) = s * F.real univ * (2 * H * (A * s ^ n)) by rw [← hp]]
  field_simp; ring

end Bar

section Bar
variable {Y : Type*} [MeasurableSpace Y] {F : Measure Y} [IsFiniteMeasure F] {H P A n : ℝ}

/-- The bound of Theorem 3a as a function of the uncracked area `a`. -/
def barPower (H P A n a : ℝ) : ℝ := 2 * H * a * (A * (P / a) ^ (n + 1) / (n + 1))

theorem barPower_anti (hA : 0 ≤ A) (hn : 0 ≤ n) (hH : 0 ≤ H) (hP : 0 ≤ P) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : barPower H P A n b ≤ barPower H P A n a := by
  have hb := ha.trans_le hab
  have e : ∀ c, 0 < c → barPower H P A n c = 2 * H * A / (n + 1) * (P * (P / c) ^ n) := by
    intro c hc
    have : (P / c) ^ (n + 1) = (P / c) ^ n * (P / c) := by
      rcases (div_nonneg hP hc.le).eq_or_lt with h | h
      · rw [← h, mul_zero, Real.zero_rpow (by linarith)]
      · rw [Real.rpow_add h, Real.rpow_one]
    unfold barPower; rw [this]; field_simp
  rw [e a ha, e b hb]
  gcongr

theorem powers_bar_nonempty (hH : 0 < H) (hn : 0 ≤ n) {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ) {K : Set (Motion (Y × ℝ) Tensor)}
    (hK : ∀ m ∈ K, IsAxial F H P Z m) : (powers (bar F H) (norton A n) K).Nonempty := by
  classical
  refine ⟨_, strips F P Z, strips_balances hH hZ hF hK, ?_, rfl⟩
  have e : (fun x : Y × ℝ => norton A n (strips F P Z x))
      = (Zᶜ ×ˢ (univ : Set ℝ)).indicator (fun _ => norton A n (tension (P / F.real Zᶜ))) := by
    funext x
    by_cases h : x.1 ∈ Z
    · have : mises (0 : Tensor) = 0 := by
        have := mises_tension (le_refl (0 : ℝ))
        rwa [show tension 0 = 0 by ext i; simp [tension]] at this
      simp [strips, h, indicator, norton, this, Real.zero_rpow (by linarith : n + 1 ≠ 0)]
    · simp [strips, h, indicator]
  rw [e]
  exact (integrable_const _).indicator (hZ.compl.prod MeasurableSet.univ)

/-- **Theorem 4.** A bar of section `F univ` under the constant load `P`, with any number of cracks of
any shape in one cross-section. Their area is at most `a₀` at the start, and all of its increase is
growth of the fronts. If the cracks grow by `α k` in the time `T`, then
`T ≥ Σ (α (i+1) - α i) / (D S (p i)^q)`, where the `p i` follow from the load, the size of the bar
and the creep law alone. -/
theorem bar_life {X : Type*} [MeasurableSpace X] {D q S T a₀ : ℝ} (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 < A) (hn : 0 < n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (K : ℝ → Set (Motion (Y × ℝ) Tensor))
    (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (hK : ∀ t ∈ Icc 0 T, ∀ m ∈ K t, IsAxial F H P (Z t) m)
    (hstretch : (⟨fun _ => stretch (A * (P / F.real univ) ^ n),
      P * (2 * H * (A * (P / F.real univ) ^ n))⟩ : Motion (Y × ℝ) Tensor) ∈ K 0)
    (hΩ : ∀ t ∈ Icc 0 T, g.Ω t = creepPower (bar F H) (norton A n) (K t))
    (harea : ∀ t ∈ Icc 0 T, F.real (Z t) ≤ a₀ + g.area t)
    (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (room : ∀ i ≤ k, 0 < F.real univ - a₀ - α i)
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (first : 0 < k → p 0 * (α 1 - α 0)
      = barPower H P A n (F.real univ - a₀ - α 1) - barPower H P A n (F.real univ))
    (slope : ∀ i, i + 1 < k → p (i + 1) * (α (i + 2) - α (i + 1))
      = barPower H P A n (F.real univ - a₀ - α (i + 2))
        - barPower H P A n (F.real univ - a₀ - α (i + 1))) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have left : ∀ t ∈ Icc 0 T, F.real univ - a₀ - g.area t ≤ F.real (Z t)ᶜ := by
    intro t ht
    rw [measureReal_compl (hZ t ht)]; linarith [harea t ht]
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have l0 : 0 < F.real (Z 0)ᶜ := by
    have := left 0 z0; rw [g.area_zero] at this
    have := room 0 (Nat.zero_le k); rw [α0] at this; linarith
  have hF : 0 < F.real univ := l0.trans_le (measureReal_mono (subset_univ _))
  refine g.life hD hq hS hT k α
    (fun i => if i = 0 then barPower H P A n (F.real univ)
      else barPower H P A n (F.real univ - a₀ - α i)) p α0 αm reached ?_ ?_ hp pm ?_
  · simp only [ite_true]
    rw [hΩ 0 z0]
    exact le_creepPower_bar hA hn hH hP hF hstretch
      (powers_bar_nonempty hH hn.le (hZ 0 z0) l0 (hK 0 z0))
  · intro i hi t ht hat
    have hr := room (i + 1) hi
    have hl := left t ht
    rw [hat] at hl
    simp only [Nat.succ_ne_zero, ite_false]
    rw [hΩ t ht]
    exact (creepPower_bar_le hA.le hn.le hH hP (hZ t ht) (hr.trans_le hl) (hK t ht)).trans
      (barPower_anti hA.le hn.le hH.le hP hr hl)
  · intro i hi
    rcases i with _ | i
    · simpa using first hi
    · simpa using slope i hi

/-- **Theorem 3c.** For a bundle of wires, of which the cracks cut some, the bound of Theorem 3a is the
creep power itself. -/
theorem creepPower_bundle (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y}
    (hZ : MeasurableSet Z) (hF : 0 < F.real Zᶜ) :
    creepPower (bar F H) (norton A n) {m | IsAxial F H P Z m} = barPower H P A n (F.real Zᶜ) := by
  classical
  refine le_antisymm (creepPower_bar_le hA.le hn.le hH hP hZ hF fun m h => h) ?_
  set s := P / F.real Zᶜ with hs
  have hs0 : 0 ≤ s := div_nonneg hP hF.le
  set e := A * s ^ n with he
  let r : Y × ℝ → Tensor := (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => stretch e
  have hS : MeasurableSet (Zᶜ ×ˢ (univ : Set ℝ)) := hZ.compl.prod MeasurableSet.univ
  have hm : (⟨r, P * (2 * H * e)⟩ : Motion (Y × ℝ) Tensor) ∈ {m | IsAxial F H P Z m} := by
    refine ⟨fun x => e * x.2, 2 * H * e, rfl, ?_, fun y hy => ⟨by ring, fun z _ => ?_, ?_⟩⟩
    · have : (fun x => r x (2, 2)) = (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => e := by
        funext x; by_cases h : x.1 ∈ Z <;> simp [r, indicator, h, stretch]
      simp only [this]; exact (integrable_const e).indicator hS
    · have : r (y, z) (2, 2) = e := by simp [r, hy, stretch]
      simp only [this]
      simpa using ((hasDerivAt_id z).const_mul e).hasDerivWithinAt
    · have : (fun z => r (y, z) (2, 2)) = fun _ => e := by
        funext z; simp [r, hy, stretch]
      simp only [this]; exact intervalIntegrable_const
  let d : Tensor → ℝ := fun t => if t = 0 then 0 else n / (n + 1) * (A * s ^ (n + 1))
  have hdr : (fun x => d (r x)) = (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => d (stretch e) := by
    funext x; by_cases h : x.1 ∈ Z <;> simp [r, indicator, h, d]
  have hle : d (stretch e) ≤ n / (n + 1) * (A * s ^ (n + 1)) := by
    simp only [d]; split_ifs
    · positivity
    · exact le_rfl
  have h := le_creepPower (vol := bar F H) (w := norton A n) (d := d) hm (fun x σ => by
      by_cases h : x.1 ∈ Z
      · simpa [r, indicator, h, d] using norton_nonneg hA.le hn.le σ
      · have h1 : r x = stretch e := by simp [r, h]
        simp only [h1, d]
        split_ifs with h2
        · rw [h2, inner_zero_right, add_zero]; exact norton_nonneg hA.le hn.le σ
        · exact norton_young hA hn hs0 σ)
    (by simp only [hdr]; exact (integrable_const _).indicator hS)
    (powers_bar_nonempty hH hn.le hZ hF fun m h => h)
  refine le_trans ?_ h
  have hv : (bar F H).real (Zᶜ ×ˢ (univ : Set ℝ)) = 2 * H * F.real Zᶜ := by
    rw [Measure.real, bar, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith), Measure.real]; ring
  simp only [hdr]
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, hv]
  have hpow : s ^ (n + 1) = s ^ n * s := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [Real.rpow_add h0, Real.rpow_one]
  have hPs : P = s * F.real Zᶜ := by rw [hs]; field_simp
  have : 2 * H * F.real Zᶜ * d (stretch e)
      ≤ 2 * H * F.real Zᶜ * (n / (n + 1) * (A * s ^ (n + 1))) := by gcongr
  refine le_trans (le_of_eq ?_) (sub_le_sub_left this _)
  unfold barPower
  rw [← hs, hpow, show P * (2 * H * e) = s * F.real Zᶜ * (2 * H * e) by rw [← hPs], he]
  field_simp; ring

end Bar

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
      ← ENNReal.ofReal_mul hS]; simp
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

/-- **The bound is the best possible**: at constant `C*`, Theorem 1 is an equality. -/
theorem steady_sharp {D q S T c : ℝ} (hD : 0 < D) (hS : 0 < S) (hT : 0 < T) (hc : 0 < c) :
    let g := steady D q S T c hD.le hS.le hc
    g.area T ^ (1 + q) = D * S * T * (g.Ω T - g.Ω 0) ^ q := by
  intro g
  have ha : g.area T = S * T * (D * c ^ q) := by
    change ∫ z in Ioc 0 T ×ˢ univ, D * c ^ q ∂((ENNReal.ofReal S • volume).prod (Measure.dirac ())) = _
    rw [setIntegral_const, Measure.real, Measure.prod_prod, smul_apply, Real.volume_Ioc]
    simp only [measure_univ, mul_one, smul_eq_mul, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal hS.le, ENNReal.toReal_ofReal (by linarith), sub_zero]
  have hw : g.Ω T - g.Ω 0 = S * T * (D * c ^ q) * c := by
    change S * (c * (D * c ^ q)) * T - S * (c * (D * c ^ q)) * 0 = _; ring
  have hx : 0 < S * T * (D * c ^ q) := by positivity
  rw [ha, hw, Real.mul_rpow hx.le hc.le, Real.rpow_add hx, Real.rpow_one]; ring


/-! ## An example with numbers: a bundle of wires that are cut one after the other -/

namespace Wires

/-- The uncut share of the section at time `t`. -/
def rest (t : ℝ) : ℝ := 9 / 10 - t / 2

theorem rest_pos {t : ℝ} (h : t ≤ 4 / 5) : 0 < rest t := by unfold rest; linarith

theorem power_eq {a : ℝ} (ha : 0 < a) : barPower (1 / 2) 1 1 3 a = 1 / (4 * a ^ 3) := by
  unfold barPower
  rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]; push_cast; field_simp

/-- `C*` of the front, for `0 ≤ t ≤ 4/5`. -/
def release (t : ℝ) : ℝ := max 1 (3 / (4 * rest t ^ 4))

theorem release_eq {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 4 / 5) : release t = 3 / (4 * rest t ^ 4) := by
  have hr := rest_pos h
  have h1 : rest t ≤ 9 / 10 := by unfold rest; linarith
  refine max_eq_right ?_
  rw [le_div_iff₀ (by positivity)]
  have := pow_le_pow_left₀ hr.le h1 4
  norm_num at this ⊢; linarith

theorem deriv_power {t : ℝ} (h : t ≤ 4 / 5) :
    HasDerivAt (fun t => 1 / (4 * rest t ^ 3)) (3 / (4 * rest t ^ 4) * (1 / 2)) t := by
  have hr := (rest_pos h).ne'
  have h1 : HasDerivAt rest (-(1 / 2)) t := by
    exact ((hasDerivAt_id' t).div_const 2).const_sub (9 / 10)
  have h2 := ((h1.pow 3).const_mul 4).inv (mul_ne_zero four_ne_zero (pow_ne_zero 3 hr))
  simp only [one_div]
  convert h2 using 1
  simp only [Pi.pow_apply]
  push_cast
  field_simp

theorem rest_cont : Continuous rest := by unfold rest; fun_prop

theorem cont : ContinuousOn (fun t => release t * (1 / 2)) (Icc 0 (4 / 5)) := by
  have : ContinuousOn (fun t => 3 / (4 * rest t ^ 4) * (1 / 2)) (Icc 0 (4 / 5)) := by
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const
      (continuous_const.mul (rest_cont.pow 4)).continuousOn fun t ht => ?_) continuousOn_const
    exact mul_ne_zero four_ne_zero (pow_ne_zero 4 (rest_pos ht.2).ne')
  exact this.congr fun t ht => by simp only [release_eq ht.1 ht.2]

/-- One front of length 1 that moves at the speed 1/2, below the law `v = C*^0.85`. -/
def growth : Growth Unit 1 (17 / 20) 1 (4 / 5) where
  ν := (volume : Measure ℝ).prod (Measure.dirac ())
  C := fun z => release z.1
  v := fun _ => 1 / 2
  Ω := fun t => 1 / (4 * rest t ^ 3)
  C_nonneg := fun z => zero_le_one.trans (le_max_left _ _)
  v_nonneg := fun _ => by norm_num
  law := fun z => by
    have : 1 ≤ release z.1 ^ (17 / 20 : ℝ) := Real.one_le_rpow (le_max_left _ _) (by norm_num)
    linarith
  length_le := fun a b _ _ _ => by simp
  v_int := integrableOn_const (by simp)
  power_int := by
    have h : IntegrableOn (fun t => release t * (1 / 2)) (Ioc 0 (4 / 5)) :=
      (cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact h.comp_fst _
  balance := fun a b ha hab hb => by
    rw [← Measure.prod_restrict]
    have e := integral_fun_fst (μ := volume.restrict (Ioc a b))
      (ν := (Measure.dirac ()).restrict univ) (fun t => release t * (1 / 2))
    rw [e]
    simp only [Measure.restrict_univ, probReal_univ, one_smul]
    rw [← intervalIntegral.integral_of_le hab]
    have sub : uIcc a b ⊆ Icc 0 (4 / 5) := by
      rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb
    refine le_of_eq (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => 1 / (4 * rest t ^ 3)) (fun t ht => ?_)
      ((cont.mono sub).intervalIntegrable))
    rw [release_eq (sub ht).1 (sub ht).2]
    exact deriv_power (sub ht).2

theorem area_eq {t : ℝ} (h0 : 0 ≤ t) : growth.area t = t / 2 := by
  change ∫ z in Ioc 0 t ×ˢ univ, (1 / 2 : ℝ) ∂((volume : Measure ℝ).prod (Measure.dirac ())) = _
  rw [setIntegral_const, Measure.real, Measure.prod_prod]
  simp [h0]; ring

/-- The section: a line of length 1. The cut part at time `t` is `0 < y ≤ 1/10 + t/2`. -/
abbrev F : Measure ℝ := volume.restrict (Ioc 0 1)
def cut (t : ℝ) : Set ℝ := Iic (1 / 10 + t / 2)

theorem F_univ : F.real univ = 1 := by simp [F, Measure.real]

theorem F_cut {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 4 / 5) : F.real (cut t) = 1 / 10 + t / 2 := by
  rw [Measure.real, F, cut, Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    min_eq_right (by linarith), Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring

theorem F_rest {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 4 / 5) : F.real (cut t)ᶜ = rest t := by
  rw [measureReal_compl (by unfold cut; exact measurableSet_Iic), F_univ, F_cut h0 h]
  unfold rest; ring

/-- Theorem 4 applied: two steps of 1/5, from a cut share of 1/10 to 1/2. -/
example : ∑ i ∈ Finset.range 2, ((i + 1 : ℕ) / 5 - (i : ℕ) / 5 : ℝ)
    * (if i = 0 then 5 * (1 / (4 * (7 / 10) ^ 3) - 1 / 4) else
        5 * (1 / (4 * (1 / 2) ^ 3) - 1 / (4 * (7 / 10) ^ 3)) : ℝ) ^ (-(17 / 20 : ℝ))
      ≤ 1 * 1 * (4 / 5) := by
  refine bar_life (F := F) (H := 1 / 2) (P := 1) (A := 1) (n := 3) (a₀ := 1 / 10) growth one_pos
    (by norm_num) zero_le_one (by norm_num) one_pos (by norm_num) (by norm_num) zero_le_one cut
    (fun t => {m | IsAxial F (1 / 2) 1 (cut t) m}) (fun t _ => measurableSet_Iic)
    (fun t _ m hm => hm) ?_ ?_ ?_ 2 (fun i => (i : ℝ) / 5) _ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x => x.2, 1, ?_, ?_, fun y _ => ⟨by norm_num, fun z _ => ?_, ?_⟩⟩
    · rw [F_univ]; norm_num
    · exact integrable_const _
    · convert (hasDerivAt_id' z).hasDerivWithinAt using 1; simp [stretch]
    · exact intervalIntegrable_const
  · intro t ht
    have h := F_rest ht.1 ht.2
    have hr := rest_pos ht.2
    rw [creepPower_bundle one_pos (by norm_num) (by norm_num) zero_le_one
      (by unfold cut; exact measurableSet_Iic) (by rw [h]; exact hr), h, power_eq hr]
    rfl
  · intro t ht; rw [F_cut ht.1 ht.2, area_eq ht.1]
  · intro a b h; change (a : ℝ) / 5 < b / 5; gcongr
  · rw [area_eq (by norm_num)]; norm_num
  · intro i hi
    have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
    rw [F_univ]; linarith
  · intro i hi; interval_cases i <;> norm_num
  · intro i hi
    have : i = 0 := by omega
    subst this; norm_num
  · intro _
    rw [F_univ, power_eq (by norm_num), power_eq (by norm_num)]; norm_num
  · intro i hi
    have : i = 0 := by omega
    subst this
    rw [F_univ, power_eq (by norm_num), power_eq (by norm_num)]; norm_num

end Wires

end CrackLife
