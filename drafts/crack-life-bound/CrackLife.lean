module

public import Mathlib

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
* `Early.life`: Theorem 5, Theorem 2 for a growth law that is faster at the start.
* `Transient.life`: Theorem 6, the same for the formula of R5 for `C(t)`.
* `Transient.sharp`: Theorem 6 cannot be improved. It is applied there.
* `walled_life`, `partly_walled_life`: Theorem 4 for a bar whose contraction is hindered in one direction,
  fully or in part. `walled_life_free`: the estimates for free contraction are safe if it is hindered fully. All are applied to
  the wires.
-/
open MeasureTheory Set
@[expose] public noncomputable section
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
theorem Example.bar_life_applied : ∑ i ∈ Finset.range 2, ((i + 1 : ℕ) / 5 - (i : ℕ) / 5 : ℝ)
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

/-- The bundle with the share 1/10 of its section cut, and with the share 1/2 cut. In the second case more wires are free to
part, and the creep power is not lower. It is `1 / (4 · 0.9 ^ 3) = 0.34` in the first case and 2 in the second. -/
theorem Example.creepPower_mono_applied :
    creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut 0) m} ≤
      creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut (4 / 5)) m} ∧
    creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut 0) m} = 1 / (4 * 0.9 ^ 3) ∧
    creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut (4 / 5)) m} = 2 := by
  have h (t : ℝ) (h0 : 0 ≤ t) (h : t ≤ 4 / 5) :
      creepPower (bar F (1 / 2)) (norton 1 3) {m | IsAxial F (1 / 2) 1 (cut t) m} = 1 / (4 * rest t ^ 3) := by
    have hr := rest_pos h
    have hF := F_rest h0 h
    rw [creepPower_bundle one_pos three_pos (by norm_num) zero_le_one (by unfold cut; exact measurableSet_Iic)
      (by rw [hF]; exact hr), hF, power_eq hr]
  refine ⟨creepPower_mono (norton_nonneg zero_le_one zero_le_three) (fun m hm => ?_) ?_, ?_, ?_⟩
  · obtain ⟨u, δ, h1, h2, h3⟩ := hm
    exact ⟨u, δ, h1, h2, fun y hy => h3 y fun hc =>
      hy ((mem_Iic.1 hc).trans (by norm_num : (1 / 10 + 0 / 2 : ℝ) ≤ 1 / 10 + 4 / 5 / 2))⟩
  · exact powers_bar_nonempty (by norm_num) zero_le_three (by unfold cut; exact measurableSet_Iic)
      (by rw [F_rest (by norm_num) le_rfl]; exact rest_pos le_rfl) fun m hm => hm
  · rw [h 0 le_rfl (by norm_num), rest]; norm_num
  · rw [h (4 / 5) (by norm_num) le_rfl, rest]; norm_num

end Wires


/-! ## Early creep -/

/-- The factor `g` between the times `0` and `T`, and `1` outside. -/
def factor (T : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := (Ioc 0 T).piecewise g 1

/-- The changed time: `∫ g` from `0` to `t`. -/
def clock (T : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, factor T g s

section Clock
variable {T : ℝ} {g : ℝ → ℝ} (gi : IntegrableOn g (Ioc 0 T))

theorem factor_eq {t : ℝ} (ht : t ∈ Ioc 0 T) : factor T g t = g t := piecewise_eq_of_mem _ _ _ ht

theorem factor_out {t : ℝ} (ht : t ∉ Ioc 0 T) : factor T g t = 1 := piecewise_eq_of_notMem _ _ _ ht

theorem factor_pos (gp : ∀ t ∈ Ioc 0 T, 0 < g t) (t : ℝ) : 0 < factor T g t := by
  by_cases h : t ∈ Ioc 0 T
  · rw [factor_eq h]; exact gp t h
  · rw [factor_out h]; exact one_pos

theorem factor_meas (gm : Measurable g) : Measurable (factor T g) :=
  gm.piecewise measurableSet_Ioc measurable_one

include gi

theorem factor_int (a b : ℝ) : IntervalIntegrable (factor T g) volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.congr_fun_ae (f := (Ioc 0 T).indicator g + (Ioc 0 T)ᶜ.indicator 1) ?_
    (Filter.Eventually.of_forall fun t => by
      by_cases h : t ∈ Ioc 0 T
      · simp only [Pi.add_apply]
        rw [indicator_of_mem h, indicator_of_notMem (by simpa using h), factor_eq h, add_zero]
      · simp only [Pi.add_apply]
        rw [indicator_of_notMem h, indicator_of_mem (by simpa using h), factor_out h]; simp)
  exact ((gi.integrable_indicator measurableSet_Ioc).integrableOn).add
    ((integrableOn_const (by simp)).indicator measurableSet_Ioc.compl)

theorem clock_sub (a b : ℝ) : clock T g b - clock T g a = ∫ t in a..b, factor T g t :=
  intervalIntegral.integral_interval_sub_left (factor_int gi _ _) (factor_int gi _ _)

omit gi in
theorem clock_zero : clock T g 0 = 0 := intervalIntegral.integral_same

omit gi in
theorem clock_end (hT : 0 ≤ T) : clock T g T = ∫ t in (0 : ℝ)..T, g t := by
  unfold clock
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => factor_eq ht

theorem clock_strict (gp : ∀ t ∈ Ioc 0 T, 0 < g t) : StrictMono (clock T g) := fun a b hab => by
  have := intervalIntegral.intervalIntegral_pos_of_pos (factor_int gi a b) (factor_pos gp) hab
  linarith [clock_sub gi a b]

theorem clock_cont : Continuous (clock T g) :=
  intervalIntegral.continuous_primitive (factor_int gi) 0

theorem clock_surj : Function.Surjective (clock T g) := by
  refine (clock_cont gi).surjective ?_ ?_
  · have h : (fun t => clock T g T + (t - T)) =ᶠ[Filter.atTop] clock T g := by
      filter_upwards [Filter.eventually_ge_atTop T] with t ht
      have e : ∫ s in T..t, factor T g s = ∫ _ in T..t, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
        rw [uIoc_of_le ht] at hs
        exact factor_out fun h => absurd h.2 (not_le.2 hs.1)
      have := clock_sub gi T t
      rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this; linarith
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
      simp only [id]; linarith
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
    ext t; exact and_congr m.lt_iff_lt m.le_iff_le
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
    rw [Real.coe_toNNReal _ (factor_pos gp _).le, factor_eq ht]; rfl
  have h0 : 0 ≤ clock T g T := by rw [← clock_zero (T := T) (g := g)]; exact m.monotone hT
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
  C_nonneg : ∀ z, 0 ≤ C z
  v_nonneg : ∀ z, 0 ≤ v z
  /-- all fronts together are longer than `S` at almost no time -/
  length_le : ∀ s, MeasurableSet s → s ⊆ Ioc 0 T → ν (s ×ˢ univ) ≤ ENNReal.ofReal S * volume s
  v_int : IntegrableOn v (Ioc 0 T ×ˢ univ) ν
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

theorem move_pre (a b : ℝ) : move (X := X) gi gp ⁻¹' (Ioc (clock T g a) (clock T g b) ×ˢ univ)
    = Ioc a b ×ˢ univ := by
  have m := clock_strict gi gp
  ext z
  simp only [mem_preimage, move_apply, mem_prod, mem_Ioc, mem_univ, and_true, m.lt_iff_lt,
    m.le_iff_le]

/-- time × length of front, in the changed time -/
def slowν : Measure (ℝ × X) :=
  (e.ν.withDensity fun z => ENNReal.ofReal (factor T g z.1)).map (move gi gp)

include gm in
theorem dens : Measurable fun z : ℝ × X => (factor T g z.1).toNNReal :=
  ((factor_meas gm).comp measurable_fst).real_toNNReal

include gm in
theorem slow_int {f : ℝ × X → ℝ} {F : ℝ × X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (h : ∀ z, z.1 ∈ Ioc 0 T → g z.1 * F (move gi gp z) = f z) :
    ∫ z in Ioc (clock T g a) (clock T g b) ×ˢ univ, F z ∂(e.slowν gi gp)
      = ∫ z in Ioc a b ×ˢ univ, f z ∂e.ν := by
  have ms : MeasurableSet (Ioc a b ×ˢ (univ : Set X)) := measurableSet_Ioc.prod MeasurableSet.univ
  rw [slowν, (move gi gp).measurableEmbedding.setIntegral_map, move_pre,
    show (fun z : ℝ × X => ENNReal.ofReal (factor T g z.1))
      = fun z => ((factor T g z.1).toNNReal : ENNReal) from rfl,
    setIntegral_withDensity_eq_setIntegral_smul (dens gm) _ ms]
  refine setIntegral_congr_fun ms fun z hz => ?_
  have hz' : z.1 ∈ Ioc 0 T := ⟨ha.trans_lt hz.1.1, hz.1.2.trans hb⟩
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (factor_pos gp _).le, factor_eq hz', h z hz']

include gm in
theorem slow_integrable {f : ℝ × X → ℝ} {F : ℝ × X → ℝ}
    (h : ∀ z, z.1 ∈ Ioc 0 T → g z.1 * F (move gi gp z) = f z)
    (hf : IntegrableOn f (Ioc 0 T ×ˢ univ) e.ν) :
    IntegrableOn F (Ioc 0 (clock T g T) ×ˢ univ) (e.slowν gi gp) := by
  have ms : MeasurableSet (Ioc 0 T ×ˢ (univ : Set X)) := measurableSet_Ioc.prod MeasurableSet.univ
  rw [← clock_zero (T := T) (g := g), slowν,
    (move gi gp).measurableEmbedding.integrableOn_map_iff, move_pre, IntegrableOn,
    restrict_withDensity ms,
    show (fun z : ℝ × X => ENNReal.ofReal (factor T g z.1))
      = fun z => ((factor T g z.1).toNNReal : ENNReal) from rfl,
    integrable_withDensity_iff_integrable_smul (dens gm)]
  refine IntegrableOn.congr_fun hf (fun z hz => ?_) ms
  simp only [NNReal.smul_def, smul_eq_mul, Function.comp]
  rw [Real.coe_toNNReal _ (factor_pos gp _).le, factor_eq hz.1, h z hz.1]

include gm in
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
    ext z; simp
  rw [slowν, (move gi gp).map_apply, move_pre, withDensity_apply _ ms,
    ← lintegral_map (f := fun t => ENNReal.ofReal (factor T g t)) gm' measurable_fst]
  refine (lintegral_mono' le le_rfl).trans ?_
  rw [lintegral_smul_measure, clock_sub gi, intervalIntegral.integral_of_le hab, ENNReal.ofReal_mul hS,
    ofReal_integral_eq_lintegral_ofReal ((factor_int gi a b).1)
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
    have := (gp _ hz).ne'; field_simp) e.power_int
  balance := fun a b ha hab hb => by
    obtain ⟨a, rfl⟩ := clock_surj gi a
    obtain ⟨b, rfl⟩ := clock_surj gi b
    have m := clock_strict gi gp
    rw [← clock_zero (T := T) (g := g), m.le_iff_le] at ha
    rw [e.slow_int gm gi gp (f := fun z => e.C z * e.v z) ha (m.le_iff_le.1 hb) (fun z hz => by
      rw [MeasurableEquiv.symm_apply_apply, indicator_of_mem (mk_mem_prod hz trivial)]
      have := (gp _ hz).ne'; field_simp)]
    have hs : ∀ t, (change gi gp).symm (clock T g t) = t := (change gi gp).symm_apply_apply
    rw [hs, hs]
    exact e.balance a b ha (m.le_iff_le.1 hab) (m.le_iff_le.1 hb)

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
  have h0 : 0 ≤ clock T g T := by rw [← clock_zero (T := T) (g := g)]; exact m.monotone hT
  rw [← clock_end hT]
  refine (e.slow hD.le gm gi gp hS).life hD hq hS h0 k α U p α0 αm
    (by rw [e.slow_area hD.le gm gi gp hS le_rfl]; exact reached) ?_ ?_ hp pm slope
  · change U 0 ≤ e.Ω ((change gi gp).symm 0)
    rw [← clock_zero (T := T) (g := g), hs]; exact U0
  · intro i hi s hs' ha
    obtain ⟨t, rfl⟩ := clock_surj gi s
    rw [← clock_zero (T := T) (g := g)] at hs'
    have ht : t ∈ Icc 0 T := ⟨m.le_iff_le.1 hs'.1, m.le_iff_le.1 hs'.2⟩
    rw [e.slow_area hD.le gm gi gp hS ht.2] at ha
    change e.Ω ((change gi gp).symm (clock T g t)) ≤ _
    rw [hs]; exact hU i hi t ht ha

end Early

/-! ### The growth law of R5 for early creep -/

/-- `C(t)/C*` when the creep strain is `r` times the elastic strain, at the reference stress. The
exponent `m` is `1/(1-q)` in R5, and one more than the creep exponent in other sources. -/
def tip (m r : ℝ) : ℝ := (1 + r) ^ m / ((1 + r) ^ m - 1)

/-- The time in which steady creep would give as much growth as early creep gives in the time `t`. -/
def longer (m τ t : ℝ) : ℝ := ((τ + t) ^ m - τ ^ m) ^ (1 / m)

/-- The least time with early creep, when the least time in steady creep is `s`. -/
def least (m τ s : ℝ) : ℝ := (τ ^ m + s ^ m) ^ (1 / m) - τ

section Tip
variable {m τ : ℝ} (hm : 1 < m)
include hm

theorem gap_pos {r : ℝ} (hr : 0 < r) : 0 < (1 + r) ^ m - 1 := by
  linarith [Real.one_lt_rpow (by linarith : 1 < 1 + r) (by linarith : 0 < m)]

theorem one_le_tip {r : ℝ} (hr : 0 < r) : 1 ≤ tip m r := by
  rw [tip, one_le_div (gap_pos hm hr)]; linarith

/-- More creep strain and a larger exponent both lower `C(t)`. -/
theorem tip_anti {k r s : ℝ} (hk : m ≤ k) (hr : 0 < r) (h : r ≤ s) : tip k s ≤ tip m r := by
  have h1 := gap_pos hm hr
  have h2 := gap_pos (hm.trans_le hk) (hr.trans_le h)
  have h3 : (1 + r) ^ m ≤ (1 + s) ^ k :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hk).trans (by gcongr; linarith)
  rw [tip, tip, div_le_div_iff₀ h2 h1]; nlinarith

variable (hτ : 0 < τ)
include hτ

theorem late_pos {t : ℝ} (ht : 0 < t) : 0 < (τ + t) ^ m - τ ^ m := by
  linarith [Real.rpow_lt_rpow hτ.le (by linarith : τ < τ + t) (by linarith : 0 < m)]

omit hm in
theorem tip_eq {t : ℝ} (ht : 0 < t) :
    tip m (t / τ) = (τ + t) ^ m / ((τ + t) ^ m - τ ^ m) := by
  have e : 1 + t / τ = (τ + t) / τ := by field_simp
  have h := Real.rpow_pos_of_pos hτ m
  rw [tip, e, Real.div_rpow (by linarith) hτ.le, div_sub_one h.ne', div_div_div_cancel_right₀ h.ne']

theorem longer_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (longer m τ) (tip m (t / τ) ^ (1 - 1 / m)) t := by
  have h := late_pos hm hτ ht
  have hs : 0 < τ + t := by linarith
  have hm0 : m ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => (τ + t) ^ m - τ ^ m) (m * (τ + t) ^ (m - 1)) t := by
    have := (((hasDerivAt_id' t).const_add τ).rpow_const (p := m) (Or.inl hs.ne')).sub_const
      (τ ^ m)
    convert this using 1; ring
  refine (h1.rpow_const (p := 1 / m) (Or.inl h.ne')).congr_deriv ?_
  rw [tip_eq hτ ht, Real.div_rpow (by positivity) h.le, ← Real.rpow_mul hs.le,
    show m * (1 - 1 / m) = m - 1 by field_simp,
    show 1 / m - 1 = -(1 - 1 / m) by ring, Real.rpow_neg h.le]
  field_simp

theorem longer_cont : ContinuousOn (longer m τ) (Ici 0) := by
  refine ContinuousOn.rpow_const (ContinuousOn.sub (ContinuousOn.rpow_const (by fun_prop)
    fun t ht => Or.inl ?_) continuousOn_const) fun t ht => Or.inr (by positivity)
  have : (0 : ℝ) ≤ t := ht
  linarith

omit hτ in
theorem longer_zero : longer m τ 0 = 0 := by
  rw [longer, add_zero, sub_self, Real.zero_rpow (by positivity)]

theorem least_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s ≤ longer m τ t) : least m τ s ≤ t := by
  have hm0 : 0 < m := by linarith
  have h0 : 0 ≤ (τ + t) ^ m - τ ^ m := by
    linarith [Real.rpow_le_rpow hτ.le (by linarith : τ ≤ τ + t) hm0.le]
  have h1 : s ^ m ≤ (τ + t) ^ m - τ ^ m := by
    have := Real.rpow_le_rpow hs h hm0.le
    rwa [longer, ← Real.rpow_mul h0, one_div_mul_cancel hm0.ne', Real.rpow_one] at this
  have h2 : (τ ^ m + s ^ m) ^ (1 / m) ≤ ((τ + t) ^ m) ^ (1 / m) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hm0.ne', Real.rpow_one] at h2
  rw [least]; linarith

/-- Early creep costs at most the redistribution time. -/
theorem sub_le_least {s : ℝ} (hs : 0 ≤ s) : s - τ ≤ least m τ s := by
  have hm0 : 0 < m := by linarith
  have h : (s ^ m) ^ (1 / m) ≤ (τ ^ m + s ^ m) ^ (1 / m) :=
    Real.rpow_le_rpow (by positivity) (by linarith [Real.rpow_pos_of_pos hτ m]) (by positivity)
  rw [← Real.rpow_mul hs, mul_one_div_cancel hm0.ne', Real.rpow_one] at h
  rw [least]; linarith

end Tip

/-- The factor on the growth law. `h` is the creep rate over the rate of secondary creep, at the
same stress, and `H` its integral from time `0`. `h` need not be continuous. -/
def r5 (q τ : ℝ) (h H : ℝ → ℝ) (t : ℝ) : ℝ := h t * tip (1 / (1 - q)) (H t / τ) ^ q

/-- Cracks that grow by the law of R5 from the time of loading. -/
structure Transient (X : Type*) [MeasurableSpace X] (D q S T m τ : ℝ) (h H : ℝ → ℝ) extends
    Cracks X S T where
  /-- creep strain over elastic strain, both at the reference stress for the point of the front -/
  r : ℝ × X → ℝ
  /-- `τ` is at least the redistribution time everywhere on the fronts -/
  ratio : ∀ z, z.1 ∈ Ioc 0 T → H z.1 / τ ≤ r z
  /-- the growth law, with `C(t) = h C* (1+r)^m / ((1+r)^m - 1)`, or any slower growth -/
  law : ∀ z, z.1 ∈ Ioc 0 T → v z ≤ D * (h z.1 * tip m (r z) * C z) ^ q

namespace Transient
variable {X : Type*} [MeasurableSpace X] {D q S T m τ : ℝ} {h H : ℝ → ℝ}

theorem big (hq : 0 < q) (q1 : q < 1) : 1 < 1 / (1 - q) := by
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem r5_pos (hq : 0 < q) (q1 : q < 1) (hτ : 0 < τ) (h1 : ∀ t ∈ Ioc 0 T, 1 ≤ h t)
    (H0 : ∀ t ∈ Ioc 0 T, 0 < H t) : ∀ t ∈ Ioc 0 T, 0 < r5 q τ h H t := fun t ht =>
  mul_pos (zero_lt_one.trans_le (h1 t ht)) (Real.rpow_pos_of_pos
    (zero_lt_one.trans_le (one_le_tip (big hq q1) (div_pos (H0 t ht) hτ))) _)

/-- The law of R5 is one with a factor that depends only on the time. -/
def early (e : Transient X D q S T m τ h H) (hD : 0 ≤ D) (hq : 0 < q) (q1 : q < 1)
    (qm : 1 / (1 - q) ≤ m) (hτ : 0 < τ) (h1 : ∀ t ∈ Ioc 0 T, 1 ≤ h t)
    (H0 : ∀ t ∈ Ioc 0 T, 0 < H t) : Early X D q S T (r5 q τ h H) where
  toCracks := e.toCracks
  law := fun z hz => by
    have a := h1 _ hz
    have b := div_pos (H0 _ hz) hτ
    have d := one_le_tip ((big hq q1).trans_le qm) (b.trans_le (e.ratio z hz))
    refine (e.law z hz).trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [Real.mul_rpow (by positivity) (e.C_nonneg z), Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (e.C_nonneg z) q)
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact (Real.rpow_le_rpow_of_exponent_le a q1.le).trans_eq (Real.rpow_one _)
    · exact Real.rpow_le_rpow (by positivity) (tip_anti (big hq q1) qm b (e.ratio z hz)) hq.le

/-- Without primary creep. -/
theorem tip_int (hq : 0 < q) (q1 : q < 1) (hT : 0 ≤ T) (hτ : 0 < τ) :
    IntegrableOn (fun t => tip (1 / (1 - q)) (t / τ) ^ q) (Ioc 0 T) ∧
      ∫ t in (0 : ℝ)..T, tip (1 / (1 - q)) (t / τ) ^ q = longer (1 / (1 - q)) τ T := by
  have hm := big hq q1
  have hc : ContinuousOn (longer (1 / (1 - q)) τ) (Icc 0 T) :=
    (longer_cont hm hτ).mono Icc_subset_Ici_self
  have hd : ∀ t ∈ Ioo 0 T,
      HasDerivAt (longer (1 / (1 - q)) τ) (tip (1 / (1 - q)) (t / τ) ^ q) t := fun t ht => by
    simpa only [one_div_one_div, sub_sub_cancel] using longer_deriv hm hτ ht.1
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun t ht =>
    Real.rpow_nonneg (zero_le_one.trans (one_le_tip hm (div_pos ht.1 hτ))) _
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hi), longer_zero hm, sub_zero]

theorem r5_int (hq : 0 < q) (q1 : q < 1) (hτ : 0 < τ) (hT : 0 ≤ T) (hm : Measurable h)
    (hi : IntegrableOn h (Ioc 0 T)) (h1 : ∀ t ∈ Ioc 0 T, 1 ≤ h t)
    (HI : ∀ t ∈ Icc 0 T, H t = ∫ s in (0 : ℝ)..t, h s) :
    IntegrableOn (r5 q τ h H) (Ioc 0 T) ∧
      ∫ t in (0 : ℝ)..T, r5 q τ h H t = longer (1 / (1 - q)) τ (H T) := by
  have hp : ∀ t ∈ Ioc 0 T, 0 < h t := fun t ht => zero_lt_one.trans_le (h1 t ht)
  have e : ∀ t ∈ Icc 0 T, H t = clock T h t := fun t ht => by
    rw [HI t ht, clock, intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
      (factor_eq ⟨hs.1, hs.2.trans ht.2⟩).symm
  have same : EqOn (fun t => h t * tip (1 / (1 - q)) (clock T h t / τ) ^ q) (r5 q τ h H)
      (Ioc 0 T) := fun t ht => by
    simp only [r5]; rw [e t (Ioc_subset_Icc_self ht)]
  have h0 : 0 ≤ clock T h T := by
    rw [← clock_zero (T := T) (g := h)]; exact (clock_strict hi hp).monotone hT
  have f := tip_int hq q1 h0 hτ
  have k := clock_int hi hm hp hT f.1
  refine ⟨k.1.congr_fun same measurableSet_Ioc, ?_⟩
  rw [e T ⟨hT, le_rfl⟩, ← f.2, ← k.2, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  exact (setIntegral_congr_fun measurableSet_Ioc same).symm

/-- **Theorem 6 (early creep by the law of R5).** `s` is the least time of Theorem 2, for steady
creep from the start. With early creep the cracks need a time `T` with `H T ≥ least (1/(1-q)) τ s`,
and so with `H T ≥ s - τ`. Without primary creep, `H T = T`. -/
theorem life (e : Transient X D q S T m τ h H) (hD : 0 < D) (hq : 0 < q) (q1 : q < 1)
    (qm : 1 / (1 - q) ≤ m) (hS : 0 < S) (hT : 0 ≤ T) (hτ : 0 < τ) (hm : Measurable h)
    (hi : IntegrableOn h (Ioc 0 T)) (h1 : ∀ t ∈ Ioc 0 T, 1 ≤ h t) (Hm : Measurable H)
    (HI : ∀ t ∈ Icc 0 T, H t = ∫ s in (0 : ℝ)..t, h s)
    (k : ℕ) (α U p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ e.area T)
    (U0 : U 0 ≤ e.Ω 0) (hU : ∀ i < k, ∀ t ∈ Icc 0 T, e.area t = α (i + 1) → e.Ω t ≤ U (i + 1))
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (slope : ∀ i < k, p i * (α (i + 1) - α i) = U (i + 1) - U i) :
    let s := (∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q)) / (D * S)
    least (1 / (1 - q)) τ s ≤ H T ∧ s - τ ≤ least (1 / (1 - q)) τ s := by
  intro s
  have low : ∀ t ∈ Icc 0 T, t ≤ H t := fun t ht => by
    have i : IntervalIntegrable h volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hi.mono_set (Ioc_subset_Ioc_right ht.2))
    have := intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      (intervalIntegrable_const (c := (1 : ℝ))) i fun s hs => h1 s ⟨hs.1, hs.2.le.trans ht.2⟩
    rw [HI t ht]; simpa using this
  have H0 : ∀ t ∈ Ioc 0 T, 0 < H t := fun t ht => ht.1.trans_le (low t (Ioc_subset_Icc_self ht))
  have HT : 0 ≤ H T := hT.trans (low T ⟨hT, le_rfl⟩)
  obtain ⟨gi, ge⟩ := r5_int hq q1 hτ hT hm hi h1 HI
  have gm : Measurable (r5 q τ h H) := by unfold r5 tip; fun_prop
  have b := (e.early hD.le hq q1 qm hτ h1 H0).life hD hq hS.le hT gm gi (r5_pos hq q1 hτ h1 H0)
    k α U p α0 αm reached U0 hU hp pm slope
  rw [ge] at b
  have s0 : 0 ≤ s := div_nonneg (Finset.sum_nonneg fun i hi => by
    have hi := Finset.mem_range.1 hi
    exact mul_nonneg (by linarith [αm (Nat.lt_succ_self i)]) (Real.rpow_nonneg (hp i hi).le _))
    (by positivity)
  exact ⟨least_le (big hq q1) hτ s0 HT (by rw [div_le_iff₀ (by positivity)]; linarith),
    sub_le_least (big hq q1) hτ s0⟩

/-! ### The bound of Theorem 6 is reached -/

theorem flat_int (hq : 0 < q) (q1 : q < 1) (hT : 0 ≤ T) (hτ : 0 < τ) :
    IntegrableOn (r5 q τ (fun _ => 1) id) (Ioc 0 T) ∧
      ∫ t in (0 : ℝ)..T, r5 q τ (fun _ => 1) id t = longer (1 / (1 - q)) τ T := by
  have h : r5 q τ (fun _ => 1) id = fun t => tip (1 / (1 - q)) (t / τ) ^ q :=
    funext fun t => one_mul _
  rw [h]; exact tip_int hq q1 hT hτ

/-- time × length of one front of the constant length `S` -/
abbrev line (S : ℝ) : Measure (ℝ × Unit) := (ENNReal.ofReal S • volume).prod (Measure.dirac ())

theorem line_int {S : ℝ} (hS : 0 ≤ S) (f : ℝ → ℝ) (a b : ℝ) :
    ∫ z in Ioc a b ×ˢ univ, f z.1 ∂(line S) = S * ∫ t in Ioc a b, f t := by
  rw [← Measure.prod_restrict, integral_fun_fst (μ := (ENNReal.ofReal S • volume).restrict (Ioc a b))
    (ν := (Measure.dirac ()).restrict univ) f, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal hS]
  simp

theorem line_integrable {S : ℝ} {f : ℝ → ℝ} {T : ℝ} (hf : IntegrableOn f (Ioc 0 T)) :
    IntegrableOn (fun z : ℝ × Unit => f z.1) (Ioc 0 T ×ˢ univ) (line S) := by
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine Integrable.comp_fst (f := f) ?_ _
  rw [Measure.restrict_smul]
  exact Integrable.smul_measure hf ENNReal.ofReal_ne_top

/-- One front of the length `S` at one `C*`, which is `c`, that grows by the law of R5. -/
def flat (D S T q τ c : ℝ) (hD : 0 ≤ D) (hS : 0 ≤ S) (hT : 0 ≤ T) (hq : 0 < q) (q1 : q < 1)
    (hτ : 0 < τ) (hc : 0 < c) : Transient Unit D q S T (1 / (1 - q)) τ (fun _ => 1) id where
  ν := line S
  C := fun _ => c
  v := fun z => (Ioc 0 T).indicator (fun t => D * c ^ q * r5 q τ (fun _ => 1) id t) z.1
  Ω := fun t => S * (c * (D * c ^ q * longer (1 / (1 - q)) τ t))
  C_nonneg := fun _ => hc.le
  v_nonneg := fun z => indicator_nonneg (fun t ht => mul_nonneg (by positivity)
    (r5_pos hq q1 hτ (fun _ _ => le_rfl) (fun _ h => h.1) t ht).le) _
  length_le := fun s _ _ => by rw [Measure.prod_prod]; simp
  v_int := line_integrable (((flat_int hq q1 hT hτ).1.const_mul _).indicator measurableSet_Ioc)
  power_int := line_integrable
    ((((flat_int hq q1 hT hτ).1.const_mul _).indicator measurableSet_Ioc).const_mul c)
  balance := fun a b ha hab hb => by
    have i := (flat_int hq q1 hT hτ).1
    rw [line_int hS (fun t => c * (Ioc 0 T).indicator
        (fun t => D * c ^ q * r5 q τ (fun _ => 1) id t) t), integral_const_mul,
      setIntegral_indicator measurableSet_Ioc, inter_eq_left.2 (Ioc_subset_Ioc ha hb),
      integral_const_mul, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_interval_sub_left (a := 0)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).2
          (i.mono_set (Ioc_subset_Ioc_right hb)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2
          (i.mono_set (Ioc_subset_Ioc_right (hab.trans hb)))),
      (flat_int hq q1 (ha.trans hab) hτ).2, (flat_int hq q1 ha hτ).2]
    exact le_of_eq (by ring)
  r := fun z => z.1 / τ
  ratio := fun _ _ => le_rfl
  law := fun z hz => by
    rw [indicator_of_mem hz, Real.mul_rpow _ hc.le, r5, one_mul, one_mul, id]
    · exact le_of_eq (by ring)
    · rw [one_mul]; exact zero_le_one.trans (one_le_tip (big hq q1) (div_pos hz.1 hτ))

theorem flat_area {D S c : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) (hT : 0 ≤ T) (hq : 0 < q) (q1 : q < 1)
    (hτ : 0 < τ) (hc : 0 < c) : (flat D S T q τ c hD hS hT hq q1 hτ hc).area T
      = S * (D * c ^ q * longer (1 / (1 - q)) τ T) := by
  have h := line_int hS ((Ioc 0 T).indicator
    fun t => D * c ^ q * r5 q τ (fun _ => 1) id t) 0 T
  rw [setIntegral_indicator measurableSet_Ioc, inter_self, integral_const_mul,
    ← intervalIntegral.integral_of_le hT, (flat_int hq q1 hT hτ).2] at h
  exact h

/-- **Theorem 6 cannot be improved**: it is applied here in one step to a front at a constant `C*`
that grows by the law of R5, and gives exactly the time `T` that the front has needed. -/
theorem sharp {D S c : ℝ} (hD : 0 < D) (hS : 0 < S) (hT : 0 < T) (hq : 0 < q) (q1 : q < 1)
    (hτ : 0 < τ) (hc : 0 < c) :
    let e := flat D S T q τ c hD.le hS.le hT.le hq q1 hτ hc
    let s := e.area T * c ^ (-q) / (D * S)
    least (1 / (1 - q)) τ s ≤ T ∧ least (1 / (1 - q)) τ s = T := by
  intro e s
  have hm := big hq q1
  have hL : 0 < longer (1 / (1 - q)) τ T := Real.rpow_pos_of_pos (late_pos hm hτ hT) _
  have hA : 0 < e.area T := by rw [flat_area]; positivity
  constructor
  · have h := (e.life hD hq q1 le_rfl hS hT.le hτ measurable_const (integrableOn_const (by simp))
      (fun _ _ => le_rfl) measurable_id (fun t _ => by simp) 1
      (fun i => i * e.area T) (fun i => c * (i * e.area T)) (fun _ => c) (by simp)
      (fun a b h => mul_lt_mul_of_pos_right (by exact_mod_cast h) hA) (by simp) ?_ ?_
      (fun _ _ => hc) (fun _ _ => le_rfl) (fun i _ => by ring)).1
    · simpa [s] using h
    · change _ ≤ S * (c * (D * c ^ q * longer (1 / (1 - q)) τ 0))
      rw [longer_zero hm]; simp
    · intro i hi t ht ha
      obtain rfl : i = 0 := by omega
      have : longer (1 / (1 - q)) τ t ≤ longer (1 / (1 - q)) τ T := by
        have h1 := ht.1; have h2 := ht.2
        have h0 : (0 : ℝ) < 1 / (1 - q) := by linarith
        have h3 := Real.rpow_le_rpow hτ.le (show τ ≤ τ + t by linarith) h0.le
        have h4 : (τ + t) ^ (1 / (1 - q)) ≤ (τ + T) ^ (1 / (1 - q)) := by gcongr
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      change S * (c * (D * c ^ q * longer (1 / (1 - q)) τ t)) ≤ c * ((0 + 1 : ℕ) * e.area T)
      rw [flat_area]
      have h2 : 0 ≤ S * c * D * c ^ q := by positivity
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left this h2]
  · have hs : s = longer (1 / (1 - q)) τ T := by
      simp only [s, e]
      rw [flat_area, Real.rpow_neg hc.le]
      have := (Real.rpow_pos_of_pos hc q).ne'
      field_simp
    have h1 : 1 / (1 - q) ≠ 0 := by linarith
    rw [hs, least, longer, ← Real.rpow_mul (late_pos hm hτ hT).le, one_div_mul_cancel h1,
      Real.rpow_one, add_sub_cancel, ← Real.rpow_mul (by linarith), mul_one_div_cancel h1,
      Real.rpow_one, add_sub_cancel_left]

/-- With numbers: `q = 1/2`, a redistribution time of 3 and a least time of 4 in steady creep leave a
least time of 2. The simpler bound is 4 - 3 = 1. -/
theorem Example.least_value : least (1 / (1 - 1 / 2)) 3 4 = 2 := by
  rw [least, show (1 : ℝ) / (1 - 1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
    show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul]
  <;> norm_num

end Transient

/-! ### Theorems 5 and 6 with numbers: primary creep whose rate has no bound at the start -/

/-- Primary creep: the creep rate over the rate of secondary creep at the time `t > 0`. It has no bound near the time of
loading. For `t ≤ 0` its value is 1. -/
def Example.fast (t : ℝ) : ℝ := 1 + 1 / √t

/-- The integral of `Example.fast` from the time 0 to the time `t ≥ 0`. -/
def Example.fastStrain (t : ℝ) : ℝ := t + 2 * √t

theorem Example.fast_pos (t : ℝ) : 0 < Example.fast t := by unfold Example.fast; positivity

theorem Example.fast_measurable : Measurable Example.fast := by unfold Example.fast; fun_prop

theorem Example.fast_int {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntegrableOn Example.fast (Ioc a b) ∧
    ∫ t in Ioc a b, Example.fast t = Example.fastStrain b - Example.fastStrain a := by
  have hc : ContinuousOn Example.fastStrain (Icc a b) := by unfold Example.fastStrain; fun_prop
  have hd : ∀ t ∈ Ioo a b, HasDerivAt Example.fastStrain (Example.fast t) t := fun t ht => by
    have h0 : 0 < t := ha.trans_lt ht.1
    refine ((hasDerivAt_id' t).add ((Real.hasDerivAt_sqrt h0.ne').const_mul 2)).congr_deriv ?_
    unfold Example.fast; field_simp
  have i := intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun t _ => (Example.fast_pos t).le
  refine ⟨i, ?_⟩
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 i)

/-- One front of the length 1 with `C* = 1`, whose speed is `k` times `Example.fast`. -/
def Example.front (k T : ℝ) (hk : 0 ≤ k) (hT : 0 ≤ T) : Cracks Unit 1 T where
  ν := Transient.line 1
  C := fun _ => 1
  v := fun z => k * Example.fast z.1
  Ω := fun t => k * Example.fastStrain t
  C_nonneg := fun _ => zero_le_one
  v_nonneg := fun z => mul_nonneg hk (Example.fast_pos z.1).le
  length_le := fun s _ _ => by rw [Measure.prod_prod]; simp
  v_int := Transient.line_integrable ((Example.fast_int le_rfl hT).1.const_mul k)
  power_int := by
    simp only [one_mul]; exact Transient.line_integrable ((Example.fast_int le_rfl hT).1.const_mul k)
  balance := fun a b ha hab _ => by
    simp only [one_mul]
    rw [Transient.line_int zero_le_one (fun t => k * Example.fast t), integral_const_mul, (Example.fast_int ha hab).2]
    exact le_of_eq (by ring)

theorem Example.front_area {k T t : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) (ht : 0 ≤ t) :
    (Example.front k T hk hT).area t = k * Example.fastStrain t := by
  change ∫ z in Ioc 0 t ×ˢ univ, k * Example.fast z.1 ∂(Transient.line 1) = _
  rw [Transient.line_int zero_le_one (fun t => k * Example.fast t), integral_const_mul, (Example.fast_int le_rfl ht).2]
  simp [Example.fastStrain]

namespace Early

/-- A front of the length 1 with `C* = 1` and the growth constant `D = 1`, which grows `1 + 1 / √t` times as fast as in steady
creep. In the time 4 it grows by 8, in two steps of 4, and the integral of the factor is also 8: the bound is reached. In steady
creep the time would be 8. -/
theorem Example.life_applied :
    ∑ i ∈ Finset.range 2, (((i + 1 : ℕ) : ℝ) * 4 - (i : ℕ) * 4) * 1 ^ (-(17 / 20) : ℝ) ≤ 1 * 1 * ∫ t in (0 : ℝ)..4, (1 + 1 / √t) ∧
      ∫ t in (0 : ℝ)..4, (1 + 1 / √t) = 8 := by
  have s4 : Example.fastStrain 4 = 8 := by
    rw [Example.fastStrain, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  let e : Early Unit 1 (17 / 20) 1 4 Example.fast :=
    { Example.front 1 4 zero_le_one zero_le_four with law := fun z _ => by simp [Example.front] }
  have ar : ∀ t, 0 ≤ t → e.area t = 1 * Example.fastStrain t := fun t ht => Example.front_area zero_le_one zero_le_four ht
  refine ⟨?_, ?_⟩
  · refine e.life one_pos (by norm_num) zero_le_one zero_le_four Example.fast_measurable (Example.fast_int le_rfl zero_le_four).1
      (fun t _ => Example.fast_pos t) 2 (fun i => (i : ℝ) * 4) (fun i => (i : ℝ) * 4) (fun _ => 1) (by simp) ?_ ?_ ?_ ?_
      (fun _ _ => one_pos) (fun _ _ => le_rfl) (fun i _ => by ring)
    · intro a b h; exact mul_lt_mul_of_pos_right (by exact_mod_cast h) four_pos
    · rw [ar 4 zero_le_four, s4]; norm_num
    · change _ ≤ 1 * Example.fastStrain 0
      simp [Example.fastStrain]
    · intro i _ t ht ha
      rw [ar t ht.1] at ha
      exact ha.le
  · rw [intervalIntegral.integral_of_le zero_le_four]
    refine (Example.fast_int le_rfl zero_le_four).2.trans ?_
    rw [s4]; simp [Example.fastStrain]

end Early

namespace Transient

/-- The law of R5 with `q = 1/2`, `D = 1` and the redistribution time 3, for a front of the length 1 with `C* = 1`. Primary
creep has the factor `h = 1 + 1 / √t`. The speed of the front is `4/5 h`, which the law allows. In the time 9/4 the front
grows by more than 4, and steady creep needs the time 4 for a growth of 4. The integral of `h` is at least 2 by the theorem. Its
value is 21/4. -/
theorem Example.life_applied : least (1 / (1 - 1 / 2)) 3 4 ≤ 9 / 4 + 2 * √(9 / 4) ∧ 4 - 3 ≤ least (1 / (1 - 1 / 2)) 3 4 := by
  have sq : √(9 / 4 : ℝ) = 3 / 2 := by rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have law : ∀ t ∈ Ioc (0 : ℝ) (9 / 4), 4 / 5 * Example.fast t
      ≤ 1 * (Example.fast t * tip 2 (Example.fastStrain t / 3) * 1) ^ (1 / 2 : ℝ) := fun t ht => by
    have h0 := Example.fast_pos t
    rw [one_mul, mul_one, ← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 < u ∧ t = u ^ 2 := ⟨√t, Real.sqrt_pos.2 ht.1, (Real.sq_sqrt ht.1.le).symm⟩
    have gap : (1 + (u ^ 2 + 2 * u) / 3) ^ 2 - 1 = u * (u + 2) * (u ^ 2 + 2 * u + 6) / 9 := by ring
    rw [Example.fastStrain, tip, Example.fast, Real.sqrt_sq hu.le, Real.rpow_two, gap, ← sub_nonneg]
    have e : (1 + 1 / u) * ((1 + (u ^ 2 + 2 * u) / 3) ^ 2 / (u * (u + 2) * (u ^ 2 + 2 * u + 6) / 9)) - (4 / 5 * (1 + 1 / u)) ^ 2
        = (1 + u) * (u ^ 3 * (9 * u + 20) + 26 * (u - 1) ^ 2 + 7) / (25 * (u ^ 2 * (u + 2) * (u ^ 2 + 2 * u + 6))) := by
      field_simp; ring
    rw [e]; positivity
  let e : Transient Unit 1 (1 / 2) 1 (9 / 4) 2 3 Example.fast Example.fastStrain :=
    { Example.front (4 / 5) (9 / 4) (by norm_num) (by norm_num) with
      r := fun z => Example.fastStrain z.1 / 3
      ratio := fun _ _ => le_rfl
      law := fun z hz => law z.1 hz }
  have ar : ∀ t, 0 ≤ t → e.area t = 4 / 5 * Example.fastStrain t := fun t ht =>
    Example.front_area (by norm_num) (by norm_num) ht
  have h := e.life one_pos (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) three_pos Example.fast_measurable
    (Example.fast_int le_rfl (by norm_num)).1 (fun t _ => le_add_of_nonneg_right (by positivity))
    (by unfold Example.fastStrain; fun_prop) (fun t ht => ?_) 2 (fun i => (i : ℝ) * 2) (fun i => (i : ℝ) * 2) (fun _ => 1)
    (by simp) (fun a b h => mul_lt_mul_of_pos_right (by exact_mod_cast h) two_pos) ?_ ?_ ?_ (fun _ _ => one_pos)
    (fun _ _ => le_rfl) (fun i _ => by ring)
  · norm_num [Finset.sum_range_succ, Example.fastStrain] at h ⊢
    exact h
  · rw [intervalIntegral.integral_of_le ht.1, (Example.fast_int le_rfl ht.1).2]; simp [Example.fastStrain]
  · rw [ar _ (by norm_num), Example.fastStrain, sq]; norm_num
  · change _ ≤ 4 / 5 * Example.fastStrain 0
    simp [Example.fastStrain]
  · intro i _ t ht ha
    rw [ar t ht.1] at ha
    exact ha.le

end Transient

/-! ## A bar whose lateral contraction is hindered in one direction

The second axis is the one along which no strain is possible. The bar is free to contract along the first axis. -/

section Hindered
variable {Y : Type*} [MeasurableSpace Y] {F : Measure Y} [IsFiniteMeasure F] {H P A n : ℝ}

/-- The factor of hindered contraction on the constant `A` of the creep law. -/
def wallFactor (n : ℝ) : ℝ := (√3 / 2) ^ (n + 1)

theorem wallFactor_pos (n : ℝ) : 0 < wallFactor n := Real.rpow_pos_of_pos (by positivity) _

/-- Uniform stretching at the rate `e` without strain along the second axis. -/
def squeeze (e : ℝ) : Tensor :=
  WithLp.toLp 2 fun i => if i = (2, 2) then e else if i = (0, 0) then -e else 0

/-- Tension `s` along the third axis with the stress `s/2` along the second one. -/
def walled (s : ℝ) : Tensor :=
  WithLp.toLp 2 fun i => if i = (2, 2) then s else if i = (1, 1) then s / 2 else 0

theorem mises_walled {s : ℝ} (hs : 0 ≤ s) : mises (walled s) = √3 / 2 * s := by
  have h : ‖dev (walled s)‖ = √(1 / 2 * s ^ 2) := by
    rw [EuclideanSpace.norm_eq]; congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, dev, walled, trace]; ring
  rw [mises, h, ← Real.sqrt_mul (by norm_num), show 3 / 2 * (1 / 2 * s ^ 2) = 3 * (s / 2) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring

/-- No stress does more power in the motion `squeeze e` than `2/√3 e` times its equivalent stress. -/
theorem inner_squeeze_le (s : Tensor) {e : ℝ} (he : 0 ≤ e) :
    inner ℝ s (squeeze e) ≤ mises s * (2 / √3 * e) := by
  have h1 : inner ℝ s (squeeze e) = inner ℝ (dev s) (squeeze e) := by
    simp only [PiLp.inner_apply, dev, trace]
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, squeeze]; ring
  have h2 : ‖squeeze e‖ = √2 * e := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq he, ← Real.sqrt_mul (by norm_num)]
    congr 1
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, squeeze, Real.sqrt_sq he]; ring
  have h3 : √(3 / 2) * (2 / √3) = √2 := by
    rw [Real.sqrt_div (by norm_num)]
    have a : √3 ≠ 0 := by positivity
    have b : √2 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [h1]
  calc _ ≤ ‖dev s‖ * ‖squeeze e‖ := real_inner_le_norm _ _
    _ = ‖dev s‖ * (√(3 / 2) * (2 / √3) * e) := by rw [h2, h3]
    _ = _ := by rw [mises]; ring

/-- Young's inequality for the motion `squeeze`. -/
theorem squeeze_young {b : ℝ} (hA : 0 < A) (hn : 0 < n) (hb : 0 ≤ b) (s : Tensor) :
    inner ℝ s (squeeze (√3 / 2 * (A * b ^ n))) ≤ norton A n s + n / (n + 1) * (A * b ^ (n + 1)) := by
  refine (inner_squeeze_le s (by positivity)).trans ?_
  have hm := mises_nonneg s
  have a : √3 ≠ 0 := by positivity
  have w := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (n + 1)) (w₂ := n / (n + 1))
    (p₁ := mises s ^ (n + 1)) (p₂ := b ^ (n + 1)) (by positivity) (by positivity)
    (by positivity) (by positivity) (by field_simp; ring)
  rw [← Real.rpow_mul hm, ← Real.rpow_mul hb, show (n + 1) * (1 / (n + 1)) = 1 by field_simp,
    show (n + 1) * (n / (n + 1)) = n by field_simp, Real.rpow_one] at w
  calc mises s * (2 / √3 * (√3 / 2 * (A * b ^ n))) = A * (mises s * b ^ n) := by field_simp
    _ ≤ A * (1 / (n + 1) * mises s ^ (n + 1) + n / (n + 1) * b ^ (n + 1)) := mul_le_mul_of_nonneg_left w hA.le
    _ = _ := by unfold norton; ring

/-- The stretching rate of the lines that meet no crack, if the lines share the load equally and their contraction is
hindered. -/
def wallRate (F : Measure Y) (P A n : ℝ) (Z : Set Y) : ℝ := √3 / 2 * (A * (√3 / 2 * (P / F.real Zᶜ)) ^ n)

/-- Motion in which only the lines that meet no crack are stretched. -/
def wallMotion (F : Measure Y) (H P A n : ℝ) (Z : Set Y) : Motion (Y × ℝ) Tensor :=
  ⟨(Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => squeeze (wallRate F P A n Z), P * (2 * H * wallRate F P A n Z)⟩

/-- **Hindered contraction, lower estimate.** If the lines outside `Z` can be stretched uniformly without strain along the
second axis while the others stay at rest, the creep power is at least the estimate for the area outside `Z`. For `Z = ∅` this
is the uniform stretching of the whole bar. -/
theorem le_creepPower_walled (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y} (hZ : MeasurableSet Z)
    (hF : 0 < F.real Zᶜ) {K : Set (Motion (Y × ℝ) Tensor)} (hm : wallMotion F H P A n Z ∈ K)
    (hne : (powers (bar F H) (norton A n) K).Nonempty) :
    barPower H P (wallFactor n * A) n (F.real Zᶜ) ≤ creepPower (bar F H) (norton A n) K := by
  classical
  set s := P / F.real Zᶜ with hs
  have hs0 : 0 ≤ s := by positivity
  have c0 : 0 < √3 / 2 := by positivity
  set b := √3 / 2 * s with hb
  have hb0 : 0 ≤ b := by positivity
  set e := √3 / 2 * (A * b ^ n) with he
  have hS : MeasurableSet (Zᶜ ×ˢ (univ : Set ℝ)) := hZ.compl.prod MeasurableSet.univ
  let r : Y × ℝ → Tensor := (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => squeeze e
  let d : Tensor → ℝ := fun t => if t = 0 then 0 else n / (n + 1) * (A * b ^ (n + 1))
  have hdr : (fun x => d (r x)) = (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => d (squeeze e) := by
    funext x; by_cases h : x.1 ∈ Z <;> simp [r, indicator, h, d]
  have hle : d (squeeze e) ≤ n / (n + 1) * (A * b ^ (n + 1)) := by
    simp only [d]; split_ifs
    · positivity
    · exact le_rfl
  have h := le_creepPower (vol := bar F H) (w := norton A n) (d := d) hm (fun x σ => by
      by_cases h : x.1 ∈ Z
      · simpa [wallMotion, indicator, h, d] using norton_nonneg hA.le hn.le σ
      · have h1 : (wallMotion F H P A n Z).rate x = squeeze e := by simp [wallMotion, wallRate, h, he, hb, hs]
        simp only [h1, d]
        split_ifs with h2
        · rw [h2, inner_zero_right, add_zero]; exact norton_nonneg hA.le hn.le σ
        · exact squeeze_young hA hn hb0 σ)
    (by change Integrable (fun x => d (r x)) _; rw [hdr]; exact (integrable_const _).indicator hS) hne
  refine le_trans ?_ h
  have hv : (bar F H).real (Zᶜ ×ˢ (univ : Set ℝ)) = 2 * H * F.real Zᶜ := by
    rw [Measure.real, bar, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith), Measure.real]; ring
  change _ ≤ P * (2 * H * e) - ∫ x, d (r x) ∂bar F H
  rw [hdr, integral_indicator hS, setIntegral_const, smul_eq_mul, hv]
  have hpow : b ^ (n + 1) = b ^ n * b := by
    rcases hb0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
    · rw [Real.rpow_add h0, Real.rpow_one]
  have hp : P = s * F.real Zᶜ := by rw [hs]; field_simp
  have e1 : wallFactor n * s ^ (n + 1) = b ^ (n + 1) := by rw [hb, Real.mul_rpow c0.le hs0, wallFactor]
  have : 2 * H * F.real Zᶜ * d (squeeze e) ≤ 2 * H * F.real Zᶜ * (n / (n + 1) * (A * b ^ (n + 1))) := by gcongr
  refine le_trans (le_of_eq ?_) (sub_le_sub_left this _)
  unfold barPower
  rw [← hs]
  calc _ = 2 * H * F.real Zᶜ * (A * (wallFactor n * s ^ (n + 1)) / (n + 1)) := by ring
    _ = 2 * H * F.real Zᶜ * (A * (b ^ n * b) / (n + 1)) := by rw [e1, hpow]
    _ = s * F.real Zᶜ * (2 * H * (√3 / 2 * (A * b ^ n))) - 2 * H * F.real Zᶜ * (n / (n + 1) * (A * (b ^ n * b))) := by
        have : b = √3 / 2 * s := hb
        generalize b ^ n = X
        rw [this]; field_simp; ring
    _ = _ := by rw [← hp, hpow]

/-- The stress field `strips` with half of the axial stress along the second axis. -/
def wallStrips (F : Measure Y) (P : ℝ) (Z : Set Y) (x : Y × ℝ) : Tensor := by
  classical exact if x.1 ∈ Z then 0 else walled (P / F.real Zᶜ)

/-- **Hindered contraction, upper estimate.** With any cracks the creep power is at most `(√3/2)^(n+1)` times the estimate of
Theorem 3a. -/
theorem creepPower_walled_le (hA : 0 ≤ A) (hn : 0 ≤ n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y} (hZ : MeasurableSet Z)
    (hF : 0 < F.real Zᶜ) {K : Set (Motion (Y × ℝ) Tensor)} (hK : ∀ m ∈ K, IsAxial F H P Z m ∧ ∀ x, m.rate x (1, 1) = 0) :
    creepPower (bar F H) (norton A n) K ≤ barPower H P (wallFactor n * A) n (F.real Zᶜ) ∧
      (powers (bar F H) (norton A n) K).Nonempty := by
  classical
  have b : Balances (bar F H) K (wallStrips F P Z) := by
    intro m hm
    have e : (fun x => inner ℝ (wallStrips F P Z x) (m.rate x)) = fun x => inner ℝ (strips F P Z x) (m.rate x) := by
      funext x
      by_cases h : x.1 ∈ Z
      · simp [wallStrips, strips, h]
      · have := (hK m hm).2 x
        simp [wallStrips, strips, h, tension, PiLp.inner_apply, walled, Fintype.sum_prod_type, Fin.sum_univ_three, this]
    rw [e]
    exact strips_balances hH hZ hF (fun m hm => (hK m hm).1) m hm
  set s := P / F.real Zᶜ with hs
  have hs0 : 0 ≤ s := by positivity
  set k := wallFactor n * A * s ^ (n + 1) / (n + 1) with hk
  have e : (fun x : Y × ℝ => norton A n (wallStrips F P Z x)) = (Zᶜ ×ˢ (univ : Set ℝ)).indicator (fun _ => k) := by
    funext x
    by_cases h : x.1 ∈ Z
    · have : mises (0 : Tensor) = 0 := by
        have := mises_tension (le_refl (0 : ℝ))
        rwa [show tension 0 = 0 by ext i; simp [tension]] at this
      simp [wallStrips, h, indicator, norton, this, Real.zero_rpow (by linarith : n + 1 ≠ 0)]
    · simp only [wallStrips, h, ite_false, indicator, mem_prod, mem_compl_iff, mem_univ, not_false_eq_true, and_true, ite_true]
      rw [norton, mises_walled hs0, Real.mul_rpow (by positivity) hs0, hk, wallFactor]; ring
  have hS : MeasurableSet (Zᶜ ×ˢ (univ : Set ℝ)) := hZ.compl.prod MeasurableSet.univ
  have hi : Integrable (fun x => norton A n (wallStrips F P Z x)) (bar F H) := e ▸ (integrable_const k).indicator hS
  refine ⟨(creepPower_le (norton_nonneg hA hn) b hi).trans (le_of_eq ?_), _, _, b, hi, rfl⟩
  rw [e, integral_indicator hS, setIntegral_const, smul_eq_mul, Measure.real, bar, Measure.prod_prod, ENNReal.toReal_mul]
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [ENNReal.toReal_ofReal (by linarith), barPower, ← hs, hk, Measure.real]; ring

/-- For a bundle of wires whose contraction is hindered, and of which the cracks cut some, both estimates are the creep power
itself. -/
theorem creepPower_walled_bundle (hA : 0 < A) (hn : 0 < n) (hH : 0 < H) (hP : 0 ≤ P) {Z : Set Y} (hZ : MeasurableSet Z)
    (hF : 0 < F.real Zᶜ) :
    creepPower (bar F H) (norton A n) {m | IsAxial F H P Z m ∧ ∀ x, m.rate x (1, 1) = 0}
      = barPower H P (wallFactor n * A) n (F.real Zᶜ) := by
  classical
  obtain ⟨up, ne⟩ := creepPower_walled_le (K := {m | IsAxial F H P Z m ∧ ∀ x, m.rate x (1, 1) = 0}) hA.le hn.le hH hP hZ hF fun m h => h
  refine le_antisymm up (le_creepPower_walled hA hn hH hP hZ hF ⟨?_, fun x => ?_⟩ ne)
  · set e := wallRate F P A n Z with he
    have hS : MeasurableSet (Zᶜ ×ˢ (univ : Set ℝ)) := hZ.compl.prod MeasurableSet.univ
    refine ⟨fun x => e * x.2, 2 * H * e, rfl, ?_, fun y hy => ⟨by ring, fun z _ => ?_, ?_⟩⟩
    · have : (fun x => (wallMotion F H P A n Z).rate x (2, 2)) = (Zᶜ ×ˢ (univ : Set ℝ)).indicator fun _ => e := by
        funext x; by_cases h : x.1 ∈ Z <;> simp [wallMotion, indicator, h, squeeze, he]
      rw [this]; exact (integrable_const e).indicator hS
    · have : (wallMotion F H P A n Z).rate (y, z) (2, 2) = e := by simp [wallMotion, hy, squeeze, he]
      rw [this]
      simpa using ((hasDerivAt_id z).const_mul e).hasDerivWithinAt
    · have : (fun z => (wallMotion F H P A n Z).rate (y, z) (2, 2)) = fun _ => e := by
        funext z; simp [wallMotion, hy, squeeze, he]
      rw [this]; exact intervalIntegrable_const
  · by_cases h : x.1 ∈ Z <;> simp [wallMotion, indicator, h, squeeze]

/-- Theorem 2 for a bar whose creep power is estimated with the constant `A₀` at the start and with `A₁` later. -/
theorem life_of_estimates {X : Type*} [MeasurableSpace X] {D q S T a₀ A₀ A₁ : ℝ} (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 ≤ A₁) (hn : 0 ≤ n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (low : 0 < F.real (Z 0)ᶜ → barPower H P A₀ n (F.real univ) ≤ g.Ω 0)
    (high : ∀ t ∈ Icc 0 T, 0 < F.real (Z t)ᶜ → g.Ω t ≤ barPower H P A₁ n (F.real (Z t)ᶜ))
    (harea : ∀ t ∈ Icc 0 T, F.real (Z t) ≤ a₀ + g.area t)
    (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (room : ∀ i ≤ k, 0 < F.real univ - a₀ - α i)
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (first : 0 < k → p 0 * (α 1 - α 0) = barPower H P A₁ n (F.real univ - a₀ - α 1) - barPower H P A₀ n (F.real univ))
    (slope : ∀ i, i + 1 < k → p (i + 1) * (α (i + 2) - α (i + 1))
      = barPower H P A₁ n (F.real univ - a₀ - α (i + 2)) - barPower H P A₁ n (F.real univ - a₀ - α (i + 1))) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have left : ∀ t ∈ Icc 0 T, F.real univ - a₀ - g.area t ≤ F.real (Z t)ᶜ := by
    intro t ht
    rw [measureReal_compl (hZ t ht)]; linarith [harea t ht]
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine g.life hD hq hS hT k α
    (fun i => if i = 0 then barPower H P A₀ n (F.real univ) else barPower H P A₁ n (F.real univ - a₀ - α i)) p α0 αm reached
    ?_ ?_ hp pm ?_
  · have := left 0 z0; rw [g.area_zero] at this
    have := room 0 (Nat.zero_le k); rw [α0] at this
    simpa using low (by linarith)
  · intro i hi t ht hat
    have hr := room (i + 1) hi
    have hl := left t ht
    rw [hat] at hl
    simpa using (high t ht (hr.trans_le hl)).trans (barPower_anti hA hn hH.le hP hr hl)
  · intro i hi
    rcases i with _ | i
    · simpa using first hi
    · simpa using slope i hi

/-- **Theorem 4 with hindered contraction.** No motion has a strain along the second axis, and the uniform stretching without
this strain is possible. Then Theorem 4 holds if the constant `A` of the creep law is multiplied by `(√3/2)^(n+1)` in all
estimates. -/
theorem walled_life {X : Type*} [MeasurableSpace X] {D q S T a₀ : ℝ} (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 < A) (hn : 0 < n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (K : ℝ → Set (Motion (Y × ℝ) Tensor))
    (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (hK : ∀ t ∈ Icc 0 T, ∀ m ∈ K t, IsAxial F H P (Z t) m ∧ ∀ x, m.rate x (1, 1) = 0)
    (hstretch : wallMotion F H P A n ∅ ∈ K 0)
    (hΩ : ∀ t ∈ Icc 0 T, g.Ω t = creepPower (bar F H) (norton A n) (K t))
    (harea : ∀ t ∈ Icc 0 T, F.real (Z t) ≤ a₀ + g.area t)
    (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (room : ∀ i ≤ k, 0 < F.real univ - a₀ - α i)
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (first : 0 < k → p 0 * (α 1 - α 0)
      = barPower H P (wallFactor n * A) n (F.real univ - a₀ - α 1) - barPower H P (wallFactor n * A) n (F.real univ))
    (slope : ∀ i, i + 1 < k → p (i + 1) * (α (i + 2) - α (i + 1))
      = barPower H P (wallFactor n * A) n (F.real univ - a₀ - α (i + 2))
        - barPower H P (wallFactor n * A) n (F.real univ - a₀ - α (i + 1))) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine life_of_estimates g hD hq hS hT (mul_pos (wallFactor_pos n) hA).le hn.le hH hP Z hZ (fun h => ?_) (fun t ht h => ?_)
    harea k α p α0 αm reached room hp pm first slope
  · have low := le_creepPower_walled hA hn hH hP MeasurableSet.empty
      (by rw [compl_empty]; exact h.trans_le (measureReal_mono (subset_univ _))) hstretch
      (creepPower_walled_le hA.le hn.le hH hP (hZ 0 z0) h (hK 0 z0)).2
    rwa [compl_empty, ← hΩ 0 z0] at low
  · rw [hΩ t ht]; exact (creepPower_walled_le hA.le hn.le hH hP (hZ t ht) h (hK t ht)).1

/-- **Theorem 4 with contraction that is hindered in part.** Motions may have a strain along the second axis. The uniform
stretching without this strain is possible. Then Theorem 4 holds if the estimate at the start is multiplied by
`(√3/2)^(n+1)`. -/
theorem partly_walled_life {X : Type*} [MeasurableSpace X] {D q S T a₀ : ℝ} (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 < A) (hn : 0 < n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (K : ℝ → Set (Motion (Y × ℝ) Tensor))
    (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (hK : ∀ t ∈ Icc 0 T, ∀ m ∈ K t, IsAxial F H P (Z t) m)
    (hstretch : wallMotion F H P A n ∅ ∈ K 0)
    (hΩ : ∀ t ∈ Icc 0 T, g.Ω t = creepPower (bar F H) (norton A n) (K t))
    (harea : ∀ t ∈ Icc 0 T, F.real (Z t) ≤ a₀ + g.area t)
    (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (room : ∀ i ≤ k, 0 < F.real univ - a₀ - α i)
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (first : 0 < k → p 0 * (α 1 - α 0)
      = barPower H P A n (F.real univ - a₀ - α 1) - barPower H P (wallFactor n * A) n (F.real univ))
    (slope : ∀ i, i + 1 < k → p (i + 1) * (α (i + 2) - α (i + 1))
      = barPower H P A n (F.real univ - a₀ - α (i + 2)) - barPower H P A n (F.real univ - a₀ - α (i + 1))) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have z0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine life_of_estimates g hD hq hS hT hA.le hn.le hH hP Z hZ (fun h => ?_) (fun t ht h => ?_)
    harea k α p α0 αm reached room hp pm first slope
  · have low := le_creepPower_walled hA hn hH hP MeasurableSet.empty
      (by rw [compl_empty]; exact h.trans_le (measureReal_mono (subset_univ _))) hstretch
      (powers_bar_nonempty hH hn.le (hZ 0 z0) h (hK 0 z0))
    rwa [compl_empty, ← hΩ 0 z0] at low
  · rw [hΩ t ht]; exact creepPower_bar_le hA.le hn.le hH hP (hZ t ht) h (hK t ht)

/-- **Gain of the least time.** The factor `c = (√3/2)^(n+1)` on all estimates multiplies the sum by `c^(-q)`. -/
theorem wall_gain {q : ℝ} (k : ℕ) (δ p : ℕ → ℝ) (hp : ∀ i < k, 0 ≤ p i) :
    ∑ i ∈ Finset.range k, δ i * (wallFactor n * p i) ^ (-q)
      = wallFactor n ^ (-q) * ∑ i ∈ Finset.range k, δ i * p i ^ (-q) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Real.mul_rpow (wallFactor_pos n).le (hp i (Finset.mem_range.1 hi))]; ring

/-- The factor of hindered contraction is at most 1. -/
theorem wallFactor_le_one (hn : 0 ≤ n) : wallFactor n ≤ 1 :=
  Real.rpow_le_one (by positivity) (by rw [div_le_one (by norm_num), Real.sqrt_le_left (by norm_num)]; norm_num) (by linarith)

/-- **Theorem 4 with the estimates for free contraction is on the safe side if no motion has a strain along the second axis.** The
conditions are those of `walled_life`, and the estimates are those of Theorem 4 without the factor. The factor `c ≤ 1` is missing in
all slopes, which only makes the sum shorter. -/
theorem walled_life_free {X : Type*} [MeasurableSpace X] {D q S T a₀ : ℝ} (g : Growth X D q S T)
    (hD : 0 < D) (hq : 0 < q) (hS : 0 ≤ S) (hT : 0 ≤ T) (hA : 0 < A) (hn : 0 < n) (hH : 0 < H)
    (hP : 0 ≤ P) (Z : ℝ → Set Y) (K : ℝ → Set (Motion (Y × ℝ) Tensor))
    (hZ : ∀ t ∈ Icc 0 T, MeasurableSet (Z t))
    (hK : ∀ t ∈ Icc 0 T, ∀ m ∈ K t, IsAxial F H P (Z t) m ∧ ∀ x, m.rate x (1, 1) = 0)
    (hstretch : wallMotion F H P A n ∅ ∈ K 0)
    (hΩ : ∀ t ∈ Icc 0 T, g.Ω t = creepPower (bar F H) (norton A n) (K t))
    (harea : ∀ t ∈ Icc 0 T, F.real (Z t) ≤ a₀ + g.area t)
    (k : ℕ) (α p : ℕ → ℝ) (α0 : α 0 = 0) (αm : StrictMono α) (reached : α k ≤ g.area T)
    (room : ∀ i ≤ k, 0 < F.real univ - a₀ - α i)
    (hp : ∀ i < k, 0 < p i) (pm : ∀ i, i + 1 < k → p i ≤ p (i + 1))
    (first : 0 < k → p 0 * (α 1 - α 0)
      = barPower H P A n (F.real univ - a₀ - α 1) - barPower H P A n (F.real univ))
    (slope : ∀ i, i + 1 < k → p (i + 1) * (α (i + 2) - α (i + 1))
      = barPower H P A n (F.real univ - a₀ - α (i + 2)) - barPower H P A n (F.real univ - a₀ - α (i + 1))) :
    ∑ i ∈ Finset.range k, (α (i + 1) - α i) * p i ^ (-q) ≤ D * S * T := by
  have c := wallFactor_pos n
  have b : ∀ a, barPower H P (wallFactor n * A) n a = wallFactor n * barPower H P A n a := fun a => by
    unfold barPower; ring
  have h := walled_life g hD hq hS hT hA hn hH hP Z K hZ hK hstretch hΩ harea k α (fun i => wallFactor n * p i) α0 αm reached room
    (fun i hi => mul_pos c (hp i hi)) (fun i hi => mul_le_mul_of_nonneg_left (pm i hi) c.le)
    (fun h => by rw [b, b, ← mul_sub, ← first h]; ring) (fun i hi => by rw [b, b, ← mul_sub, ← slope i hi]; ring)
  rw [wall_gain k (fun i => α (i + 1) - α i) p fun i hi => (hp i hi).le] at h
  refine le_trans (le_mul_of_one_le_left (Finset.sum_nonneg fun i hi => ?_) ?_) h
  · exact mul_nonneg (sub_nonneg.2 (αm (Nat.lt_succ_self i)).le) (Real.rpow_nonneg (hp i (Finset.mem_range.1 hi)).le _)
  · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos c (wallFactor_le_one hn.le) (by linarith)

/-- For `n = 3` the factor is 9/16. -/
theorem wallFactor_three : wallFactor 3 = 9 / 16 := by
  rw [wallFactor, show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
    show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num

/-- A factor `c` on the creep power, with the same growth of the cracks. The constant of the growth law becomes `D c^(-q)`. -/
def Growth.scale {X : Type*} [MeasurableSpace X] {D q S T : ℝ} (g : Growth X D q S T) {c : ℝ} (hc : 0 < c) :
    Growth X (D * c ^ (-q)) q S T where
  ν := g.ν
  C := fun z => c * g.C z
  v := g.v
  Ω := fun t => c * g.Ω t
  C_nonneg := fun z => mul_nonneg hc.le (g.C_nonneg z)
  v_nonneg := g.v_nonneg
  law := fun z => (g.law z).trans (le_of_eq (by
    have := (Real.rpow_pos_of_pos hc q).ne'
    rw [Real.mul_rpow hc.le (g.C_nonneg z), Real.rpow_neg hc.le]; field_simp))
  length_le := g.length_le
  v_int := g.v_int
  power_int := by simpa only [mul_assoc, IntegrableOn] using g.power_int.const_mul c
  balance := fun a b h1 h2 h3 => by
    have := mul_le_mul_of_nonneg_left (g.balance a b h1 h2 h3) hc.le
    simp only [mul_assoc]
    rw [integral_const_mul]; linarith

end Hindered

namespace Wires

/-- The uniform stretching without strain along the second axis, for any cut wires. -/
theorem wall_axial (Z : Set ℝ) : IsAxial F (1 / 2) 1 Z (wallMotion F (1 / 2) 1 1 3 ∅) := by
  refine ⟨fun x => wallRate F 1 1 3 ∅ * x.2, wallRate F 1 1 3 ∅, ?_, ?_, fun y _ => ⟨by ring, fun z _ => ?_, ?_⟩⟩
  · simp [wallMotion]
  · simp only [wallMotion, compl_empty, univ_prod_univ, indicator_univ]; exact integrable_const _
  · simpa [wallMotion, squeeze] using ((hasDerivAt_id z).const_mul (wallRate F 1 1 3 ∅)).hasDerivWithinAt
  · simp only [wallMotion, compl_empty, univ_prod_univ, indicator_univ]; exact intervalIntegrable_const

theorem wall_power (a : ℝ) (ha : 0 < a) : barPower (1 / 2) 1 (wallFactor 3 * 1) 3 a = 9 / 16 * (1 / (4 * a ^ 3)) := by
  rw [← power_eq ha, wallFactor_three]; unfold barPower; ring

/-- `walled_life` applied to the wires of the example above, now with hindered contraction and `n = 3`: two steps of 1/5, from a
cut share of 1/10 to 1/2. The creep power is 9/16 of the one with free contraction. -/
theorem Example.walled_life_applied : ∑ i ∈ Finset.range 2, ((i + 1 : ℕ) / 5 - (i : ℕ) / 5 : ℝ)
    * (9 / 16 * if i = 0 then 5 * (1 / (4 * (7 / 10) ^ 3) - 1 / 4) else
        5 * (1 / (4 * (1 / 2) ^ 3) - 1 / (4 * (7 / 10) ^ 3)) : ℝ) ^ (-(17 / 20 : ℝ))
      ≤ 1 * (9 / 16) ^ (-(17 / 20 : ℝ)) * 1 * (4 / 5) := by
  have c : (0 : ℝ) < 9 / 16 := by norm_num
  refine walled_life (F := F) (H := 1 / 2) (P := 1) (A := 1) (n := 3) (a₀ := 1 / 10) (growth.scale c) (by positivity)
    (by norm_num) zero_le_one (by norm_num) one_pos (by norm_num) (by norm_num) zero_le_one cut
    (fun t => {m | IsAxial F (1 / 2) 1 (cut t) m ∧ ∀ x, m.rate x (1, 1) = 0}) (fun t _ => measurableSet_Iic)
    (fun t _ m hm => hm) ?_ ?_ ?_ 2 (fun i => (i : ℝ) / 5) _ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨wall_axial _, fun x => by simp [wallMotion, squeeze]⟩
  · intro t ht
    have h := F_rest ht.1 ht.2
    have hr := rest_pos ht.2
    rw [creepPower_walled_bundle one_pos (by norm_num) (by norm_num) zero_le_one
      (by unfold cut; exact measurableSet_Iic) (by rw [h]; exact hr), h, wall_power _ hr]
    rfl
  · intro t ht; rw [F_cut ht.1 ht.2]; exact le_of_eq (by rw [← area_eq ht.1]; rfl)
  · intro a b h; change (a : ℝ) / 5 < b / 5; gcongr
  · change _ ≤ growth.area (4 / 5); rw [area_eq (by norm_num)]; norm_num
  · intro i hi
    have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
    rw [F_univ]; linarith
  · intro i hi; interval_cases i <;> norm_num
  · intro i hi
    have : i = 0 := by omega
    subst this; norm_num
  · intro _
    rw [F_univ, wall_power _ (by norm_num), wall_power _ (by norm_num)]; norm_num
  · intro i hi
    have : i = 0 := by omega
    subst this
    rw [F_univ, wall_power _ (by norm_num), wall_power _ (by norm_num)]; norm_num

/-- `walled_life_free` applied to the same wires with hindered contraction. -/
theorem Example.walled_life_free_applied : ∑ i ∈ Finset.range 2, ((i + 1 : ℕ) / 5 - (i : ℕ) / 5 : ℝ)
    * (if i = 0 then 5 * (1 / (4 * (7 / 10) ^ 3) - 1 / 4) else
        5 * (1 / (4 * (1 / 2) ^ 3) - 1 / (4 * (7 / 10) ^ 3)) : ℝ) ^ (-(17 / 20 : ℝ))
      ≤ 1 * (9 / 16) ^ (-(17 / 20 : ℝ)) * 1 * (4 / 5) := by
  have c : (0 : ℝ) < 9 / 16 := by norm_num
  refine walled_life_free (F := F) (H := 1 / 2) (P := 1) (A := 1) (n := 3) (a₀ := 1 / 10) (growth.scale c) (by positivity)
    (by norm_num) zero_le_one (by norm_num) one_pos (by norm_num) (by norm_num) zero_le_one cut
    (fun t => {m | IsAxial F (1 / 2) 1 (cut t) m ∧ ∀ x, m.rate x (1, 1) = 0}) (fun t _ => measurableSet_Iic)
    (fun t _ m hm => hm) ?_ ?_ ?_ 2 (fun i => (i : ℝ) / 5) _ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨wall_axial _, fun x => by simp [wallMotion, squeeze]⟩
  · intro t ht
    have h := F_rest ht.1 ht.2
    have hr := rest_pos ht.2
    rw [creepPower_walled_bundle one_pos (by norm_num) (by norm_num) zero_le_one
      (by unfold cut; exact measurableSet_Iic) (by rw [h]; exact hr), h, wall_power _ hr]
    rfl
  · intro t ht; rw [F_cut ht.1 ht.2]; exact le_of_eq (by rw [← area_eq ht.1]; rfl)
  · intro a b h; change (a : ℝ) / 5 < b / 5; gcongr
  · change _ ≤ growth.area (4 / 5); rw [area_eq (by norm_num)]; norm_num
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

/-- `partly_walled_life` applied to the same wires with free contraction, for which the smaller estimate at the start is also
true. -/
theorem Example.partly_walled_life_applied : ∑ i ∈ Finset.range 2, ((i + 1 : ℕ) / 5 - (i : ℕ) / 5 : ℝ)
    * (if i = 0 then 5 * (1 / (4 * (7 / 10) ^ 3) - 9 / 64) else
        5 * (1 / (4 * (1 / 2) ^ 3) - 1 / (4 * (7 / 10) ^ 3)) : ℝ) ^ (-(17 / 20 : ℝ))
      ≤ 1 * 1 * (4 / 5) := by
  refine partly_walled_life (F := F) (H := 1 / 2) (P := 1) (A := 1) (n := 3) (a₀ := 1 / 10) growth one_pos
    (by norm_num) zero_le_one (by norm_num) one_pos (by norm_num) (by norm_num) zero_le_one cut
    (fun t => {m | IsAxial F (1 / 2) 1 (cut t) m}) (fun t _ => measurableSet_Iic)
    (fun t _ m hm => hm) (wall_axial _) ?_ ?_ 2 (fun i => (i : ℝ) / 5) _ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    rw [F_univ, wall_power _ (by norm_num), power_eq (by norm_num)]; norm_num
  · intro i hi
    have : i = 0 := by omega
    subst this
    rw [F_univ, power_eq (by norm_num), power_eq (by norm_num)]; norm_num

end Wires

end CrackLife
