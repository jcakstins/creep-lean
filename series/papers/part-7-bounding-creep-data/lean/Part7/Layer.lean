module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# When a layer matters

A wall under tension has a layer on one face that takes the share `φ` of its area. The layer creeps
more slowly than the metal below. Stresses are in units of the mean stress, creep rates in units of
the rate of the metal at that stress, and the depth `z` runs from the face of the layer, 0, to the
other face, 1.

| Part | Content |
|---|---|
| O | what a layer of a given share does to the creep of the wall, straight or free to bend |

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped Interval

namespace Part7

/-- **O1 (a wall that stays straight).** Metal and layer have one creep rate. At the same stress the
layer creeps `s` times more slowly than the metal, and both follow a power law with the exponent
`n`. If the two stresses `x` and `y` balance a mean stress of 1, the metal creeps at the rate `(1 +
φ (s ^ (1 / n) - 1)) ^ (-n)`. A layer that creeps more slowly always protects a straight wall. -/
theorem layer_straight {φ s n x y : ℝ} (hs : 0 < s) (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    (hbal : (1 - φ) * x + φ * y = 1) (hrate : x ^ n = y ^ n / s) :
    x ^ n = (1 + φ * (s ^ (1 / n) - 1)) ^ (-n) := by
  have h1 : y = s ^ (1 / n) * x := by
    have h2 : y ^ n = (s ^ (1 / n) * x) ^ n := by
      rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) hx.le, ← Real.rpow_mul hs.le,
        one_div_mul_cancel hn.ne', Real.rpow_one, hrate]
      field_simp
    exact (Real.rpow_left_inj hy.le (mul_nonneg (Real.rpow_nonneg hs.le _) hx.le) hn.ne').1 h2
  have h3 : (1 + φ * (s ^ (1 / n) - 1)) * x = 1 := by
    rw [h1] at hbal
    linear_combination hbal
  have h4 : 0 < 1 + φ * (s ^ (1 / n) - 1) := pos_of_mul_pos_left (by rw [h3]; exact one_pos) hx.le
  rw [Real.rpow_neg h4.le, ← Real.inv_rpow h4.le, eq_inv_of_mul_eq_one_right h3]

/-- The amplification `n (s ^ (1 / n) - 1)` of `O1` and `O3` is at least `log s`, and tends to it
for a large exponent: it hardly depends on the exponent. -/
theorem log_le_amplification {s n : ℝ} (hs : 0 < s) (hn : 0 < n) :
    Real.log s ≤ n * (s ^ (1 / n) - 1) := by
  have h1 := Real.add_one_le_exp (Real.log s * (1 / n))
  rw [← Real.rpow_def_of_pos hs] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hn.le
  have h3 : n * (Real.log s * (1 / n)) = Real.log s := by field_simp
  linarith

/-- **O2 (no layer protects a wall that is free to bend).** The wall is under a tension of the mean
stress 1 without a moment. Whatever the layer is, as long as it is in tension, and whatever the
metal is and however it creeps: somewhere in the metal the stress is at least
`(1 - 2 φ) / (1 - φ) ^ 2`, which falls short of 1 only by `(φ / (1 - φ)) ^ 2`. This is balance
alone: about the line where the layer ends the layer cannot help. -/
theorem layer_bending {φ top : ℝ} {σ : ℝ → ℝ} (hφ : 0 ≤ φ) (hφ1 : φ < 1)
    (hσ : IntervalIntegrable σ volume 0 1) (hforce : ∫ z in 0..1, σ z = 1)
    (hmoment : ∫ z in 0..1, z * σ z = 1 / 2) (hlayer : ∀ z ∈ Icc 0 φ, 0 ≤ σ z)
    (hmetal : ∀ z ∈ Icc φ 1, σ z ≤ top) : (1 - 2 * φ) / (1 - φ) ^ 2 ≤ top := by
  have hzσ : IntervalIntegrable (fun z => (z - φ) * σ z) volume 0 1 :=
    hσ.continuousOn_mul (by fun_prop)
  have h1 : ∫ z in 0..1, (z - φ) * σ z = 1 / 2 - φ := by
    have h2 : IntervalIntegrable (fun z => z * σ z) volume 0 1 :=
      hσ.continuousOn_mul (by fun_prop)
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub h2 (hσ.const_mul φ), intervalIntegral.integral_const_mul,
      hforce, hmoment, mul_one]
  have hsub1 : IntervalIntegrable (fun z => (z - φ) * σ z) volume 0 φ :=
    hzσ.mono_set (by rw [uIcc_of_le hφ, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hφ1.le)
  have hsub2 : IntervalIntegrable (fun z => (z - φ) * σ z) volume φ 1 :=
    hzσ.mono_set (by rw [uIcc_of_le hφ1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hφ)
  have h3 : ∫ z in 0..φ, (z - φ) * σ z ≤ 0 := by
    have h4 := intervalIntegral.integral_nonneg (f := fun z => -((z - φ) * σ z)) (μ := volume) hφ
      fun z hz => by nlinarith [hlayer z hz, hz.2]
    rw [intervalIntegral.integral_neg] at h4
    linarith
  have h5 : ∫ z in φ..1, (z - φ) * σ z ≤ (1 - φ) ^ 2 / 2 * top := by
    have h6 := intervalIntegral.integral_mono_on (g := fun z => (z - φ) * top) hφ1.le hsub2
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun z hz => mul_le_mul_of_nonneg_left (hmetal z hz) (by linarith [hz.1])
    have h7 : ∫ z in φ..1, (z - φ) * top = (1 - φ) ^ 2 / 2 * top := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_right (fun z => z) φ, integral_id]
      ring
    linarith
  have h8 := intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2
  rw [div_le_iff₀ (pow_pos (by linarith) 2)]
  linarith

section first_order

variable {f g w α κ : ℝ → ℝ} {p m α' κ' : ℝ}

/-- How the metal's share of a balance changes when the straight line of strain rates `α + κ z`
moves away from the uniform rate 1. -/
theorem hasDerivAt_wall (hw : Continuous w) (hw1 : ∀ z ∈ Icc (0 : ℝ) 1, |w z| ≤ 1)
    (hf : HasStrictDerivAt f p 1) (hα : HasStrictDerivAt α α' 0) (hκ : HasStrictDerivAt κ κ' 0)
    (hα0 : α 0 = 1) (hκ0 : κ 0 = 0) :
    HasDerivAt (fun t => ∫ z in 0..1, w z * f (α t + κ t * z))
      (∫ z in 0..1, w z * (p * (α' + κ' * z))) 0 := by
  obtain ⟨Kf, S, hS, hfS⟩ := hf.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨Kα, A, hA, hαA⟩ := hα.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨Kκ, K, hK, hκK⟩ := hκ.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨d, hd, hdS⟩ := Metric.mem_nhds_iff.1 hS
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |α t - 1| < d / 2 ∧ |κ t| < d / 2 := by
    have h1 := hα.hasDerivAt.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hd))
    have h2 := hκ.hasDerivAt.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hd))
    filter_upwards [h1, h2] with t h3 h4
    rw [Real.dist_eq, hα0] at h3
    rw [Real.dist_eq, hκ0, sub_zero] at h4
    exact ⟨h3, h4⟩
  have hin : ∀ t, |α t - 1| < d / 2 ∧ |κ t| < d / 2 → ∀ z ∈ Icc (0 : ℝ) 1,
      α t + κ t * z ∈ S := by
    intro t ht z hz
    refine hdS ?_
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |κ t * z| ≤ |κ t| := by
      rw [abs_mul, abs_of_nonneg hz.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hz.2
    calc |α t + κ t * z - 1| = |(α t - 1) + κ t * z| := by ring_nf
      _ ≤ |α t - 1| + |κ t * z| := abs_add_le _ _
      _ < d := by linarith [ht.1, ht.2]
  have hcont : ∀ t, |α t - 1| < d / 2 ∧ |κ t| < d / 2 →
      ContinuousOn (fun z => w z * f (α t + κ t * z)) (Icc 0 1) := fun t ht =>
    hw.continuousOn.mul (hfS.continuousOn.comp (by fun_prop) (hin t ht))
  have hsub : ∀ z, z ∈ Ι (0 : ℝ) 1 → z ∈ Icc (0 : ℝ) 1 := fun z hz => by
    rw [uIoc_of_le zero_le_one] at hz
    exact Ioc_subset_Icc_self hz
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun t z => w z * f (α t + κ t * z)) (bound := fun _ => Kf * (Kα + Kκ))
    (Filter.inter_mem hnear (Filter.inter_mem hA hK)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hnear] with t ht
    exact ((hcont t ht).mono fun z hz => hsub z hz).aestronglyMeasurable measurableSet_uIoc
  · exact ((hcont 0 hnear.self_of_nhds).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · refine Eventually.of_forall fun z hz => LipschitzOnWith.of_dist_le_mul fun t ht t' ht' => ?_
    have hzI := hsub z hz
    have h1 := hfS.dist_le_mul _ (hin t ht.1 z hzI) _ (hin t' ht'.1 z hzI)
    have h2 := hαA.dist_le_mul _ ht.2.1 _ ht'.2.1
    have h3 := hκK.dist_le_mul _ ht.2.2 _ ht'.2.2
    simp only [Real.dist_eq] at h1 h2 h3 ⊢
    have h4 : |α t + κ t * z - (α t' + κ t' * z)| ≤ |α t - α t'| + |κ t - κ t'| := by
      calc _ = |(α t - α t') + (κ t - κ t') * z| := by ring_nf
        _ ≤ |α t - α t'| + |(κ t - κ t') * z| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg hzI.1]
          linarith [mul_le_of_le_one_right (abs_nonneg (κ t - κ t')) hzI.2]
    have h5 : ((Real.nnabs (Kf * (Kα + Kκ)) : NNReal) : ℝ) = Kf * (Kα + Kκ) := by
      rw [Real.coe_nnabs, abs_of_nonneg (by positivity)]
    rw [h5, ← mul_sub, abs_mul]
    calc |w z| * |f (α t + κ t * z) - f (α t' + κ t' * z)|
        ≤ 1 * (Kf * |α t + κ t * z - (α t' + κ t' * z)|) :=
          mul_le_mul (hw1 z hzI) h1 (abs_nonneg _) zero_le_one
      _ ≤ 1 * (Kf * (Kα * |t - t'| + Kκ * |t - t'|)) := by
          gcongr
          exact h4.trans (add_le_add h2 h3)
      _ = _ := by ring
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun z _ => ?_
    have h1 : HasDerivAt f p (α 0 + κ 0 * z) := by simpa [hα0, hκ0] using hf.hasDerivAt
    exact (h1.comp 0 (hα.hasDerivAt.add (hκ.hasDerivAt.mul_const z))).const_mul (w z)

/-- How the layer's share of a balance grows with its depth. -/
theorem hasDerivWithinAt_layer {h : ℝ → ℝ} (hw : Continuous w)
    (hh : ∀ᶠ x in 𝓝 (1 : ℝ), ContinuousAt h x) (hα : ContinuousAt α 0) (hκ : ContinuousAt κ 0)
    (hα0 : α 0 = 1) (hκ0 : κ 0 = 0) :
    HasDerivWithinAt (fun t => ∫ z in 0..t, w z * h (α t + κ t * z)) (w 0 * h 1) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have h1 : Tendsto (fun q : ℝ × ℝ => α q.1 + κ q.1 * q.2) (𝓝 (0, 0)) (𝓝 1) := by
    have h2 : ContinuousAt (fun q : ℝ × ℝ => α q.1 + κ q.1 * q.2) (0, 0) :=
      (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℝ), (0 : ℝ))) hα continuousAt_fst).add
        ((ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℝ), (0 : ℝ))) hκ continuousAt_fst).mul
          continuousAt_snd)
    simpa [ContinuousAt, hα0, hκ0] using h2
  have h3 : Tendsto (fun q : ℝ × ℝ => w q.2 * h (α q.1 + κ q.1 * q.2)) (𝓝 (0, 0))
      (𝓝 (w 0 * h 1)) :=
    ((hw.tendsto 0).comp (continuousAt_snd (p := ((0 : ℝ), (0 : ℝ))))).mul
      (hh.self_of_nhds.tendsto.comp h1)
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((h1.eventually hh).and (h3.eventually (Metric.closedBall_mem_nhds _ hε)))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hd)] with t ht htd
  have ht0 : (0 : ℝ) ≤ t := ht
  have hq : ∀ z ∈ Icc 0 t, ((t, z) : ℝ × ℝ) ∈ Metric.ball ((0, 0) : ℝ × ℝ) d := fun z hz => by
    rw [Metric.mem_ball, Prod.dist_eq] at *
    simp only [Real.dist_eq, sub_zero] at *
    rw [abs_of_nonneg ht0] at htd ⊢
    rw [abs_of_nonneg hz.1]
    exact max_lt htd (hz.2.trans_lt htd)
  have hcont : ContinuousOn (fun z => w z * h (α t + κ t * z)) (uIcc 0 t) := by
    rw [uIcc_of_le ht0]
    refine hw.continuousOn.mul fun z hz => ?_
    exact ((hball _ (hq z hz)).1.comp (f := fun z => α t + κ t * z)
      (by fun_prop)).continuousWithinAt
  have h4 : (∫ z in 0..t, w z * h (α t + κ t * z)) - t * (w 0 * h 1) =
      ∫ z in 0..t, (w z * h (α t + κ t * z) - w 0 * h 1) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ε)
    (f := fun z => w z * h (α t + κ t * z) - w 0 * h 1) fun z hz => by
      rw [uIoc_of_le ht0] at hz
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        (hball _ (hq z (Ioc_subset_Icc_self hz))).2
  simpa [h4] using h5

/-- **O3 (when a layer matters).** The wall is free to bend, in steady creep: its creep rate is the
straight line `α + κ z`. The metal carries the stress `f x` at the creep rate `x`, with the slope `p
= 1 / n` at the rate 1, and the layer the stress `g x`, with `g 1 = m`. For a power law `m` is `s ^
(1 / n)`. As functions of the share `φ` of the layer the rates start as follows: the far face
creeps faster by `2 n (m - 1) φ` and the face of the layer more slowly by `4 n (m - 1) φ`. In a
straight wall the metal creeps more slowly by `n (m - 1) φ` (`O1`). -/
theorem layer_first_order (hp : 0 < p) (hf1 : f 1 = 1) (hf : HasStrictDerivAt f p 1)
    (hfc : ∀ᶠ x in 𝓝 (1 : ℝ), ContinuousAt f x) (hgc : ∀ᶠ x in 𝓝 (1 : ℝ), ContinuousAt g x)
    (hg1 : g 1 = m) (hα : HasStrictDerivAt α α' 0) (hκ : HasStrictDerivAt κ κ' 0)
    (hα0 : α 0 = 1) (hκ0 : κ 0 = 0)
    (hforce : ∀ᶠ φ in 𝓝[≥] (0 : ℝ), (∫ z in 0..1, f (α φ + κ φ * z)) +
      ∫ z in 0..φ, (g (α φ + κ φ * z) - f (α φ + κ φ * z)) = 1)
    (hmoment : ∀ᶠ φ in 𝓝[≥] (0 : ℝ), (∫ z in 0..1, z * f (α φ + κ φ * z)) +
      ∫ z in 0..φ, z * (g (α φ + κ φ * z) - f (α φ + κ φ * z)) = 1 / 2) :
    α' + κ' = 2 * (m - 1) / p ∧ α' = -4 * (m - 1) / p := by
  have hdiff : ∀ᶠ x in 𝓝 (1 : ℝ), ContinuousAt (fun x => g x - f x) x := by
    filter_upwards [hfc, hgc] with x h1 h2 using h2.sub h1
  have key : ∀ {w : ℝ → ℝ} {b : ℝ}, Continuous w → (∀ z ∈ Icc (0 : ℝ) 1, |w z| ≤ 1) →
      (∀ᶠ φ in 𝓝[≥] (0 : ℝ), (∫ z in 0..1, w z * f (α φ + κ φ * z)) +
        ∫ z in 0..φ, w z * (g (α φ + κ φ * z) - f (α φ + κ φ * z)) = b) →
      (∫ z in 0..1, w z * (p * (α' + κ' * z))) + w 0 * (m - 1) = 0 := by
    intro w b hw hw1 hb
    have h1 := (hasDerivAt_wall hw hw1 hf hα hκ hα0 hκ0).hasDerivWithinAt (s := Ici 0) |>.add
      (hasDerivWithinAt_layer (h := fun x => g x - f x) hw hdiff hα.hasDerivAt.continuousAt
        hκ.hasDerivAt.continuousAt hα0 hκ0)
    have h2 := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) b).congr_of_eventuallyEq hb
      (hb.self_of_nhdsWithin self_mem_Ici)
    have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
    simpa [hg1, hf1] using h3
  have h1 := key (w := fun _ => 1) continuous_const (by simp) (by simpa using hforce)
  have h2 := key (w := fun z => z) continuous_id
    (fun z hz => by rw [abs_of_nonneg hz.1]; exact hz.2) hmoment
  have h3 : ∫ z in (0 : ℝ)..1, 1 * (p * (α' + κ' * z)) = p * (α' + κ' / 2) := by
    have : ∀ z : ℝ, 1 * (p * (α' + κ' * z)) = p * α' + p * κ' * z := fun z => by ring
    simp only [this]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  have h4 : ∫ z in (0 : ℝ)..1, z * (p * (α' + κ' * z)) = p * (α' / 2 + κ' / 3) := by
    have : ∀ z : ℝ, z * (p * (α' + κ' * z)) = p * α' * z + p * κ' * z ^ 2 := fun z => by ring
    simp only [this]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
    ring
  rw [h3] at h1
  rw [h4] at h2
  constructor
  · rw [eq_div_iff hp.ne']
    linear_combination (-2) * h1 + 6 * h2
  · rw [eq_div_iff hp.ne']
    linear_combination 4 * h1 - 6 * h2

/-- **O4 (the same for a power law).** The metal follows a power law with the exponent `n`, and the
layer creeps `s` times more slowly at the same stress. To the first order in its share `φ` the far
face then creeps faster by `2 n (s ^ (1 / n) - 1) φ`, and the face of the layer more slowly by twice
that. -/
theorem layer_first_order_powerLaw {n s : ℝ} (hn : 0 < n)
    (hα : HasStrictDerivAt α α' 0) (hκ : HasStrictDerivAt κ κ' 0) (hα0 : α 0 = 1) (hκ0 : κ 0 = 0)
    (hforce : ∀ᶠ φ in 𝓝[≥] (0 : ℝ), (∫ z in 0..1, (α φ + κ φ * z) ^ (1 / n)) +
      ∫ z in 0..φ, (s ^ (1 / n) * (α φ + κ φ * z) ^ (1 / n) - (α φ + κ φ * z) ^ (1 / n)) = 1)
    (hmoment : ∀ᶠ φ in 𝓝[≥] (0 : ℝ), (∫ z in 0..1, z * (α φ + κ φ * z) ^ (1 / n)) +
      ∫ z in 0..φ, z * (s ^ (1 / n) * (α φ + κ φ * z) ^ (1 / n) - (α φ + κ φ * z) ^ (1 / n)) =
        1 / 2) :
    α' + κ' = 2 * (n * (s ^ (1 / n) - 1)) ∧ α' = -4 * (n * (s ^ (1 / n) - 1)) := by
  have hc : ∀ᶠ x in 𝓝 (1 : ℝ), ContinuousAt (fun x : ℝ => x ^ (1 / n)) x := by
    filter_upwards [eventually_ne_nhds one_ne_zero] with x hx
    exact Real.continuousAt_rpow_const x _ (Or.inl hx)
  have hf : HasStrictDerivAt (fun x : ℝ => x ^ (1 / n)) (1 / n) 1 := by
    simpa using Real.hasStrictDerivAt_rpow_const (p := 1 / n) (Or.inl one_ne_zero)
  have h := layer_first_order (f := fun x => x ^ (1 / n)) (g := fun x => s ^ (1 / n) * x ^ (1 / n))
    (m := s ^ (1 / n)) (one_div_pos.2 hn) (Real.one_rpow _) hf hc
    (hc.mono fun x hx => continuousAt_const.mul hx) (by simp) hα hκ hα0 hκ0 hforce hmoment
  constructor
  · rw [h.1]
    field_simp
  · rw [h.2]
    field_simp

end first_order

end Part7
