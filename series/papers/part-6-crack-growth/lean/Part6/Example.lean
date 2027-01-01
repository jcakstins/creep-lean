module

public import Part6.Growth
public import Part6.Dwell
public import Part6.Layer
public import Part6.Fracture

/-!
# Cracks that meet the conditions of the theorems

A theorem whose conditions contradict each other says nothing. Here the theorems of this part are
applied to cracks, dwells and walls that are written out in full, so their conditions can be met
together. The growth exponent is 1/2, which keeps the numbers simple.

* `layered`: a layer with 5 % ductility down to the depth 1, on a bulk with 20 %. The growth
  function has a step. The crack starts at 1/2.
* `shallow`: a single crack in uniform material, whose growth function rises as the root of the
  depth.
* `relaxing`: a dwell of the length 3 whose stress falls as `1/(1 + t)`.
* `cubic`: a dwell of the length 3/2 with Norton creep of the exponent 3.
* A crack of depth 1 under a graded layer, and a wall.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set MeasureTheory intervalIntegral

namespace Part6.Example

theorem half_pow_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hx]

/-- A crack whose depth is the function `D` of the growth load `Λ`. -/
theorem crack {g D Λ p : ℝ → ℝ} {q T : ℝ} (hDc : Continuous D)
    (hD : ∀ x, 0 ≤ x → HasDerivWithinAt D (g (D x)) (Ici x) x) (h0 : Λ 0 = 0) (hΛc : Continuous Λ)
    (hm : MonotoneOn Λ (Ici 0)) (hΛ : ∀ t, 0 < t → HasDerivAt Λ (p t ^ q) t) :
    IsGrowth g p q (D 0) T fun t => D (Λ t) where
  init := by simp only [h0]
  cont := (hDc.comp hΛc).continuousOn
  deriv t ht := by
    have h1 : 0 ≤ Λ t := h0 ▸ hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht.1.le) ht.1.le
    exact (hD (Λ t) h1).comp t (hΛ t ht.1).hasDerivWithinAt fun s hs =>
      hm (mem_Ici.2 ht.1.le) (mem_Ici.2 (ht.1.le.trans hs)) hs

/-! ## Two histories: a creep power that rises, and a steady one -/

/-- A creep power that rises as the square of the time. Its growth load is `t²`. -/
noncomputable def rising (t : ℝ) : ℝ := (2 * t) ^ 2

theorem rising_load {t : ℝ} (ht : 0 ≤ t) : growthLoad rising (1 / 2) t = t ^ 2 := by
  have : ∀ s ∈ uIcc 0 t, rising s ^ (1 / 2 : ℝ) = 2 * s := fun s hs => by
    rw [uIcc_of_le ht] at hs
    exact half_pow_sq (by linarith [hs.1])
  rw [growthLoad, integral_congr this, intervalIntegral.integral_const_mul, integral_id]
  ring

theorem rising_integrable (T : ℝ) :
    IntervalIntegrable (fun s => rising s ^ (1 / 2 : ℝ)) volume 0 T := by
  apply Continuous.intervalIntegrable
  unfold rising
  exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by norm_num)

theorem rising_nonneg (t : ℝ) : 0 ≤ rising t := sq_nonneg _

theorem crack_rising {g D : ℝ → ℝ} {T : ℝ} (hDc : Continuous D)
    (hD : ∀ x, 0 ≤ x → HasDerivWithinAt D (g (D x)) (Ici x) x) :
    IsGrowth g rising (1 / 2) (D 0) T fun t => D (t ^ 2) :=
  crack hDc hD (by norm_num) (by fun_prop)
    (fun x hx y _ hxy => by have := mem_Ici.1 hx; gcongr) fun t ht => by
      rw [rising, half_pow_sq (by linarith)]
      simpa using hasDerivAt_pow 2 t

theorem steady_load (t : ℝ) : growthLoad (fun _ => 1) (1 / 2) t = t := by
  simp [growthLoad]

theorem crack_steady {g D : ℝ → ℝ} {T : ℝ} (hDc : Continuous D)
    (hD : ∀ x, 0 ≤ x → HasDerivWithinAt D (g (D x)) (Ici x) x) :
    IsGrowth g (fun _ => 1) (1 / 2) (D 0) T D :=
  crack hDc hD (Λ := id) rfl continuous_id (fun _ _ _ _ h => h) fun t _ => by
    simpa using hasDerivAt_id t

/-! ## A layer on more ductile material -/

/-- The ductility: 5 % down to the depth 1, and 20 % beyond. -/
noncomputable def ductility (x : ℝ) : ℝ := if x < 1 then 1 / 20 else 1 / 5

/-- The growth function of the layer and the bulk: 2 down to the depth 1, and 1/2 beyond. -/
noncomputable def layered : ℝ → ℝ := growthFunction (1 / 10) (1 / 2) (fun _ => 1) ductility

theorem layered_eq : layered = fun x => if x < 1 then 2 else 1 / 2 := by
  funext x
  unfold layered growthFunction ductility
  split_ifs <;> norm_num

theorem layered_profile : IsGrowthProfile layered (1 / 2) 5 := by
  rw [layered_eq]
  exact .step (g₁ := fun _ => 2) (g₂ := fun _ => 1 / 2) (by norm_num) (by norm_num)
    continuousOn_const continuousOn_const (by norm_num) (by norm_num)

/-- The depth of a crack from 1/2, against the growth load. It crosses the layer at 1/4. -/
noncomputable def curve (x : ℝ) : ℝ := if x ≤ 1 / 4 then 1 / 2 + 2 * x else 7 / 8 + x / 2

theorem curve_continuous : Continuous curve := by
  unfold curve
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    fun x hx => by rw [hx]; norm_num

theorem curve_deriv {x : ℝ} (_ : 0 ≤ x) :
    HasDerivWithinAt curve (layered (curve x)) (Ici x) x := by
  rw [layered_eq]
  rcases lt_or_ge x (1 / 4) with h | h
  · have hc : curve x < 1 := by unfold curve; rw [ite_eq_left h.le]; linarith
    have hd : HasDerivAt (fun y : ℝ => 1 / 2 + 2 * y) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).const_add (1 / 2)
    simp only [hc, ite_true]
    refine (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Iio_mem_nhds h] with y hy
    exact ite_eq_left (le_of_lt hy)
  · have e : ∀ y ∈ Ici x, curve y = 7 / 8 + y / 2 := fun y hy => by
      unfold curve
      split_ifs with h1
      · have : y = 1 / 4 := le_antisymm h1 (h.trans hy)
        rw [this]; norm_num
      · rfl
    have hc : ¬ curve x < 1 := by rw [e x (mem_Ici.2 le_rfl)]; linarith
    have hd : HasDerivAt (fun y : ℝ => 7 / 8 + y / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).div_const 2).const_add (7 / 8)
    simp only [hc, ite_false]
    exact hd.hasDerivWithinAt.congr e (e x (mem_Ici.2 le_rfl))

theorem curve_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (33 / 4)) : curve x ∈ Icc (1 / 2) 5 := by
  obtain ⟨h1, h2⟩ := hx
  unfold curve
  split_ifs <;> constructor <;> linarith

theorem curve_start : curve 0 = 1 / 2 := by norm_num [curve]

/-- **The crack under the rising creep power.** It has the depth 1/2 at the start, crosses the edge
of the layer at the time 1/2, and has the depth 2 at the time 3/2. -/
theorem crack_layered : IsGrowth layered rising (1 / 2) (1 / 2) (3 / 2) fun t => curve (t ^ 2) :=
  curve_start ▸ crack_rising curve_continuous fun _ => curve_deriv

/-- **The crack under the steady creep power.** -/
theorem crack_layered_steady : IsGrowth layered (fun _ => 1) (1 / 2) (1 / 2) (33 / 4) curve :=
  curve_start ▸ crack_steady curve_continuous fun _ => curve_deriv

theorem sq_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 2)) : t ^ 2 ∈ Icc (0 : ℝ) (33 / 4) :=
  ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩

/-- `G0` at the depth 2: the creep power 36 gives the growth rate 3. -/
theorem rate_at_two : 1 / 10 * ((4 : ℝ) * 9 * 1) ^ (1 / 2 : ℝ) / ductility 2 = 3 := by
  have h := growth_law_separates (D := 1 / 10) (q := 1 / 2) (σ := 4) (r := 9) (R := fun _ => 1)
    (εf := ductility) (a := 2) (by norm_num) (by norm_num) zero_le_one
  have h36 : ((4 : ℝ) * 9) ^ (1 / 2 : ℝ) = 6 := by
    rw [show (4 : ℝ) * 9 = 6 ^ 2 by norm_num, half_pow_sq (by norm_num)]
  rw [h, h36, show growthFunction (1 / 10) (1 / 2) (fun _ => 1) ductility = layered from rfl,
    layered_eq]
  norm_num

/-- `G1`: the resistance of the layer and the bulk from 1/2 to 2 is the growth load 9/4. -/
theorem resistance_to_two : resistance layered (1 / 2) 2 = 9 / 4 := by
  have h := resistance_eq_growthLoad layered_profile (fun t _ => rising_nonneg t)
    (rising_integrable _) crack_layered (fun t ht => curve_mem (sq_mem ht))
    (show (3 / 2 : ℝ) ∈ Icc 0 (3 / 2) by norm_num)
  rw [rising_load (by norm_num), show curve ((3 / 2) ^ 2) = 2 by norm_num [curve]] at h
  linarith

theorem resistance_to_five : resistance layered (1 / 2) 5 = 33 / 4 := by
  have h := resistance_eq_growthLoad layered_profile (fun _ _ => zero_le_one)
    (by simp) crack_layered_steady (fun t ht => curve_mem ht)
    (show (33 / 4 : ℝ) ∈ Icc 0 (33 / 4) by norm_num)
  rwa [steady_load, show curve (33 / 4) = 5 by norm_num [curve]] at h

/-- `G2`: the crack under the rising creep power at the time `t₁`, and the one under the steady
creep power at the time `t₂`. -/
theorem same_material {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc (0 : ℝ) (3 / 2)) (h₂ : t₂ ∈ Icc (0 : ℝ) (33 / 4)) :
    curve (t₁ ^ 2) ≤ curve t₂ ↔ t₁ ^ 2 ≤ t₂ := by
  have h := depth_le_iff_growthLoad_le layered_profile (fun t _ => rising_nonneg t)
    (fun _ _ => zero_le_one) (rising_integrable _) (by simp) crack_layered crack_layered_steady
    (fun t ht => curve_mem (sq_mem ht)) (fun t ht => curve_mem ht) h₁ h₂
  rwa [rising_load h₁.1, steady_load] at h

/-- `G2a`: the depth as a function of the growth load is the curve. -/
theorem depthAt_layered {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (33 / 4)) :
    depthAt layered (1 / 2) 5 x = curve x := by
  have h := depth_eq_depthAt layered_profile (fun _ _ => zero_le_one) (by simp)
    crack_layered_steady (fun t ht => curve_mem ht) hx
  rw [steady_load] at h
  exact h.symm

/-- `G2b`: the creep power jumps from 1 to 4 at the time 1. The crack grows from 1/2 to 19/8 in the
time 2. -/
theorem crack_with_jump : ∃ a,
    IsGrowth layered (fun s => if s < 1 then 1 else 4) (1 / 2) (1 / 2) 2 a ∧ a 2 = 19 / 8 := by
  have e : (fun s : ℝ => (if s < 1 then (1 : ℝ) else 4) ^ (1 / 2 : ℝ))
      = fun s => if s < 1 then 1 else 2 := by
    funext s
    split_ifs
    · norm_num
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, half_pow_sq (by norm_num)]
  have i1 : IntervalIntegrable (fun s : ℝ => if s < 1 then (1 : ℝ) else 2) volume 0 1 := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).congr_ae ?_
    have : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae this, ae_restrict_mem measurableSet_uIoc] with x hx hxm
    rw [uIoc_of_le zero_le_one] at hxm
    simp [lt_of_le_of_ne hxm.2 hx]
  have i2 : IntervalIntegrable (fun s : ℝ => if s < 1 then (1 : ℝ) else 2) volume 1 2 := by
    refine (intervalIntegrable_const (c := (2 : ℝ))).congr fun x hx => ?_
    rw [uIoc_of_le one_le_two] at hx
    simp [not_lt.2 hx.1.le]
  have v1 : ∫ s in (0 : ℝ)..1, (if s < 1 then (1 : ℝ) else 2) = 1 := by
    have : ∫ s in (0 : ℝ)..1, (if s < 1 then (1 : ℝ) else 2) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine integral_congr_ae ?_
      have : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with x hx hxm
      rw [uIoc_of_le zero_le_one] at hxm
      simp [lt_of_le_of_ne hxm.2 hx]
    rw [this]; simp
  have v2 : ∫ s in (1 : ℝ)..2, (if s < 1 then (1 : ℝ) else 2) = 2 := by
    have : ∫ s in (1 : ℝ)..2, (if s < 1 then (1 : ℝ) else 2) = ∫ _ in (1 : ℝ)..2, (2 : ℝ) := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le one_le_two] at hx
      simp [not_lt.2 hx.1]
    rw [this]; norm_num
  have hload : growthLoad (fun s => if s < 1 then 1 else 4) (1 / 2) 2 = 3 := by
    rw [growthLoad, e, ← integral_add_adjacent_intervals i1 i2, v1, v2]
    norm_num
  refine ⟨_, isGrowth_depthAt layered_profile (by norm_num) (fun t _ => ?_) ?_ (fun t ht => ?_)
    zero_le_two ?_, ?_⟩
  · split_ifs <;> norm_num
  · rw [e]; exact i1.trans i2
  · rw [e]
    rcases lt_or_ge t 1 with h | h
    · refine (continuousAt_const (y := (1 : ℝ))).continuousWithinAt.congr_of_eventuallyEq ?_
        (by simp [h])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with y hy
      simp [mem_Iio.1 hy]
    · refine (continuousWithinAt_const (b := (2 : ℝ))).congr (fun y hy => ?_)
        (by simp [not_lt.2 h])
      simp [not_lt.2 (h.trans (mem_Ici.1 hy))]
  · rw [hload, resistance_to_five]; norm_num
  · simp only [hload]
    rw [depthAt_layered (by norm_num)]
    norm_num [curve]

theorem line_deriv (x : ℝ) : HasDerivWithinAt (fun y : ℝ => 1 / 2 + 2 * y) 2 (Ici x) x := by
  simpa using (((hasDerivAt_id x).const_mul 2).const_add (1 / 2)).hasDerivWithinAt

/-- The crack in a material that is as brittle as the layer at every depth. -/
theorem crack_brittle {T : ℝ} :
    IsGrowth (fun _ => 2) rising (1 / 2) (1 / 2) T fun t => 1 / 2 + 2 * t ^ 2 := by
  have := crack_rising (g := fun _ => 2) (T := T) (D := fun y : ℝ => 1 / 2 + 2 * y) (by fun_prop)
    fun x _ => line_deriv x
  simpa using this

theorem brittle_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 2)) :
    1 / 2 + 2 * t ^ 2 ∈ Icc (1 / 2 : ℝ) 5 :=
  ⟨by nlinarith [sq_nonneg t], by nlinarith [ht.1, ht.2]⟩

/-- `G3`: the crack is never deeper than in material that is as brittle as the layer throughout. -/
theorem below_brittle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 2)) : curve (t ^ 2) ≤ 1 / 2 + 2 * t ^ 2 :=
  depth_mono_material layered_profile
    (.of_continuousOn (by norm_num) continuousOn_const (by norm_num))
    (fun x _ => by rw [layered_eq]; simp only; split_ifs <;> norm_num) (rising_integrable _)
    (rising_integrable _) (fun t _ => rising_nonneg t) (fun t _ => rising_nonneg t) crack_layered
    crack_brittle (fun t ht => curve_mem (sq_mem ht)) (fun t ht => brittle_mem ht) ht ht le_rfl

/-- `G5`: the growth function has a step downwards, and the depth curves down. -/
theorem layered_concave : ConcaveOn ℝ (Icc 0 (33 / 4)) curve := by
  have h := depth_concaveOn_growthLoad layered_profile (a₀ := 1 / 2) (by norm_num)
    (by
      rw [layered_eq]
      intro x _ y _ hxy
      simp only
      split_ifs <;> linarith)
  rw [resistance_to_five] at h
  exact h.congr fun x hx => depthAt_layered hx

/-- `G6`: the growth function is at least 1/2, so the crack is past the depth 3/2 once the growth
load is above 2, as it is at the time 3/2. -/
theorem passes_the_layer : 3 / 2 < curve ((3 / 2) ^ 2) :=
  depth_passes layered_profile (rising_integrable _) (fun t _ => rising_nonneg t) crack_layered
    (fun t ht => curve_mem (sq_mem ht)) (b := 3 / 2) (m := 1 / 2) (by norm_num)
    (fun x _ => by rw [layered_eq]; simp only; split_ifs <;> norm_num) (by norm_num)
    (by rw [rising_load (by norm_num)]; norm_num)

/-- `G9` and `G9a`: 5 % over the depth 1/2 and 20 % over the depth 1 count as 15 % throughout. -/
theorem mean_ductility :
    meanDuctility (1 / 2) (fun _ => 1) ductility (1 / 2) 2 = 3 / 20 ∧
      resistance (growthFunction (1 / 10) (1 / 2) (fun _ => 1) fun _ => 3 / 20) (1 / 2) 2
        = 9 / 4 := by
  have hint : IntervalIntegrable (fun s => ductility s * ((1 : ℝ) ^ (1 / 2 : ℝ))⁻¹) volume
      (1 / 2) 2 := by
    have h := (layered_profile.integrable (x := 1 / 2) (y := 2) (by norm_num)
      (by norm_num)).const_mul (1 / 10)
    refine h.congr fun x _ => ?_
    simp only [layered_eq, ductility]
    split_ifs <;> norm_num
  have h := resistance_meanDuctility (q := 1 / 2) (R := fun _ => 1) (εf := ductility) (D := 1 / 10)
    (lo := 1 / 20) (hi := 1 / 5) (show (1 / 2 : ℝ) < 2 by norm_num) (fun _ _ => one_pos) (by simp)
    hint (fun s _ => by unfold ductility; split_ifs <;> norm_num)
    (fun s _ => by unfold ductility; split_ifs <;> norm_num)
  have h2 := resistance_to_two
  rw [layered, h.1, resistance_ductility] at h2
  simp only [Real.one_rpow, inv_one, mul_one, intervalIntegral.integral_const, smul_eq_mul] at h2
  have hm : meanDuctility (1 / 2) (fun _ => 1) ductility (1 / 2) 2 = 3 / 20 := by
    norm_num at h2 ⊢
    linarith
  refine ⟨hm, ?_⟩
  rw [← hm, ← h.1]
  exact resistance_to_two

/-! ## A single crack in uniform material -/

/-- The growth function `2·√x`. The driving length is four times the depth. -/
noncomputable def shallow : ℝ → ℝ := fun x => 2 * x ^ (1 / 2 : ℝ)

theorem shallow_curve {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y : ℝ => (1 + y) ^ 2) (shallow ((1 + x) ^ 2)) (Ici x) x := by
  unfold shallow
  rw [half_pow_sq (by linarith)]
  have := ((hasDerivAt_id x).const_add 1).pow 2
  exact (this.congr_deriv (by simp)).hasDerivWithinAt

/-- **The crack under the rising creep power** grows as `(1 + t²)²`. -/
theorem crack_shallow {T : ℝ} : IsGrowth shallow rising (1 / 2) 1 T fun t => (1 + t ^ 2) ^ 2 := by
  have := crack_rising (g := shallow) (T := T) (D := fun y : ℝ => (1 + y) ^ 2) (by fun_prop)
    fun x hx => shallow_curve hx
  simpa using this

theorem crack_shallow_steady {T : ℝ} :
    IsGrowth shallow (fun _ => 1) (1 / 2) 1 T fun t => (1 + t) ^ 2 := by
  have := crack_steady (g := shallow) (T := T) (D := fun y : ℝ => (1 + y) ^ 2) (by fun_prop)
    fun x hx => shallow_curve hx
  simpa using this

theorem shallow_profile : IsGrowthProfile shallow 1 16 := by
  refine .of_continuousOn (by norm_num) ?_ fun x hx => ?_
  · unfold shallow
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (one_pos.trans_le hx.1).ne')
  · have : 0 < x := one_pos.trans_le hx.1
    unfold shallow
    positivity

theorem shallow_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) : (1 + t) ^ 2 ∈ Icc (1 : ℝ) 16 :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩

theorem shallow_resistance {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    resistance shallow 1 ((1 + t) ^ 2) = t := by
  have h := resistance_eq_growthLoad shallow_profile (fun _ _ => zero_le_one) (by simp)
    crack_shallow_steady (fun t ht => shallow_mem ht) ht
  rwa [steady_load] at h

/-- `G4`: the depth of a single crack curves up. -/
theorem shallow_convex : ConvexOn ℝ (Icc 0 3) fun x : ℝ => (1 + x) ^ 2 := by
  have h := depth_convexOn_growthLoad shallow_profile (a₀ := 1) (by norm_num) (by
    intro x hx y _ hxy
    have : 0 ≤ x := zero_le_one.trans hx.1
    unfold shallow
    gcongr)
  rw [show (16 : ℝ) = (1 + 3) ^ 2 by norm_num, shallow_resistance (by norm_num)] at h
  refine h.congr fun x hx => ?_
  have := depth_eq_depthAt shallow_profile (fun _ _ => zero_le_one) (by simp)
    crack_shallow_steady (fun t ht => shallow_mem ht) hx
  rw [steady_load] at this
  norm_num at this ⊢
  exact this.symm

/-- `L1` for the crack under the rising creep power, up to the time 1, when its depth is 4. -/
theorem shallow_law {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 + t ^ 2) ^ 2) ^ (1 - 1 / 2 : ℝ) = 1 ^ (1 - 1 / 2 : ℝ) + (1 - 1 / 2) * 2 * t ^ 2 := by
  have h := shallow_depth (q := 1 / 2) (c := 2) (u := 16) (by norm_num) two_pos one_pos
    (fun s _ => rising_nonneg s) (rising_integrable _) crack_shallow
    (fun _ hs => shallow_mem ⟨sq_nonneg _, by nlinarith [hs.1, hs.2]⟩) ht
  rwa [rising_load ht.1] at h

/-- `L2` for the crack in the brittle material, whose growth function is 2. -/
theorem straight_law {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 2)) :
    1 / 2 + 2 * t ^ 2 = 1 / 2 + 2 * growthLoad rising (1 / 2) t :=
  crowded_depth two_pos (fun t _ => rising_nonneg t) (rising_integrable _) crack_brittle
    (fun _ hs => brittle_mem hs) ht

/-- `L5`: the stress is 100, the creep rate 1/100 and the ductility 1/20. When the crack has grown
from 1 to 4, at the time 1, the creep strain is a fifth of the ductility. -/
theorem used_at_four : (1 / 100 : ℝ) ^ (1 - 1 / 2 : ℝ) / (1 / 10 * 100 ^ (1 / 2 : ℝ))
    * ∫ x in (1 : ℝ)..4, (x ^ (1 / 2 : ℝ))⁻¹ = 1 / 5 := by
  have hg : growthFunction (1 / 10) (1 / 2) (fun x => x) (fun _ => 1 / 20) = shallow := by
    funext x
    unfold growthFunction shallow
    ring
  have h := used_ductility_at_depth (R := fun x => x) (D := 1 / 10) (q := 1 / 2) (σ := 100)
    (r := 1 / 100) (εf := 1 / 20) (a₀ := 1) (b := 4) (l := 1) (u := 16) (T := 1) (t := 1)
    (a := fun t => (1 + t) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    continuousOn_id (fun x hx => one_pos.trans_le hx.1)
    (by rw [hg, show (100 : ℝ) * (1 / 100) = 1 by norm_num]; exact crack_shallow_steady)
    (fun t ht => shallow_mem ⟨ht.1, ht.2.trans (by norm_num)⟩) (by norm_num) (by norm_num)
  rw [← h]
  norm_num

/-- `F7b`: a crack that grows from 1 over 4 to 9 spends half of its life beyond 4. The ratio of the
logarithms is 0.37. -/
theorem life_beyond_four : Real.log (9 / 4) / Real.log (9 / 1) ≤ 1 / 2 := by
  have hp : IsGrowthProfile shallow 1 9 := by
    refine .of_continuousOn (by norm_num) ?_ fun x hx =>
      shallow_profile.pos x ⟨hx.1, hx.2.trans (by norm_num)⟩
    unfold shallow
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (one_pos.trans_le hx.1).ne')
  have h := share_of_life_ge (a₀ := 1) (a₁ := 4) (a₂ := 9) one_pos (by norm_num) (by norm_num) hp
    (fun x hx y hy hxy => by
      have px : 0 < x := one_pos.trans_le hx.1
      have py : 0 < y := one_pos.trans_le hy.1
      have e : ∀ z : ℝ, 0 < z → shallow z / z = 2 * z ^ (-(1 / 2) : ℝ) := fun z hz => by
        unfold shallow
        rw [mul_div_assoc, ← Real.rpow_sub_one hz.ne']
        norm_num
      simp only [e x px, e y py]
      have := Real.rpow_le_rpow_of_nonpos px hxy (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
      linarith)
  have r1 : resistance shallow 1 9 = 2 := by
    have := shallow_resistance (t := 2) (by norm_num)
    norm_num at this
    exact this
  have r2 : resistance shallow 1 4 = 1 := by
    have := shallow_resistance (t := 1) (by norm_num)
    norm_num at this
    exact this
  have r3 : resistance shallow 1 9 = resistance shallow 1 4 + resistance shallow 4 9 :=
    (integral_add_adjacent_intervals (hp.integrable (by norm_num) (by norm_num))
      (hp.integrable (by norm_num) (by norm_num))).symm
  rw [r1, show resistance shallow 4 9 = 1 by linarith] at h
  exact h

/-! ## Other growth functions -/

/-- `F7`: the growth function `x²` rises faster than the depth, as for a crack that is deep against
the wall. Of the life from 1 over 2 to 4 a third lies beyond 2. The share of the length is 2/3. The
ratio of the logarithms is 1/2, so it is not a lower limit here. -/
theorem deep_life : (1 / 3 : ℝ) ≤ (4 - 2) / (4 - 1) ∧
    1 / 3 < Real.log (4 / 2) / Real.log (4 / 1) := by
  have hp : IsGrowthProfile (fun x => x ^ 2) 1 4 := .of_continuousOn (by norm_num) (by fun_prop)
    fun x hx => pow_pos (one_pos.trans_le hx.1) 2
  have r : ∀ x y : ℝ, 0 < x → x ≤ y → resistance (fun x => x ^ 2) x y = 1 / x - 1 / y := by
    intro x y hx hxy
    unfold resistance
    have : ∀ s ∈ uIcc x y, HasDerivAt (fun s => -s⁻¹) ((s ^ 2)⁻¹) s := fun s hs => by
      rw [uIcc_of_le hxy] at hs
      exact (hasDerivAt_inv (hx.trans_le hs.1).ne').fun_neg.congr_deriv (neg_neg _)
    rw [integral_eq_sub_of_hasDerivAt this]
    · ring
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hxy]
      exact (continuousOn_id.pow 2).inv₀ fun s hs => (pow_pos (hx.trans_le hs.1) 2).ne'
  constructor
  · have h := share_of_life_le (a₀ := 1) (a₁ := 2) (a₂ := 4) (by norm_num) (by norm_num) hp
      fun x hx y _ hxy => by
        have : 0 ≤ x := zero_le_one.trans hx.1
        gcongr
    rw [r 2 4 (by norm_num) (by norm_num), r 1 4 (by norm_num) (by norm_num)] at h
    norm_num at h ⊢
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [show (4 / 1 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, show (4 / 2 : ℝ) = 2 by norm_num,
      lt_div_iff₀ (by positivity)]
    push_cast
    linarith

/-- The creep power of primary creep, `1/(4·t)`. It is infinite at the start, and its growth load
is `√t`. -/
noncomputable def primary (t : ℝ) : ℝ := (4 * t)⁻¹

theorem primary_pow {t : ℝ} (ht : 0 ≤ t) :
    primary t ^ (1 / 2 : ℝ) = 1 / 2 * t ^ (-(1 / 2) : ℝ) := by
  unfold primary
  rw [Real.inv_rpow (by linarith), Real.mul_rpow (by norm_num) ht, Real.rpow_neg ht,
    show (4 : ℝ) = 2 ^ 2 by norm_num, half_pow_sq (by norm_num)]
  ring

theorem primary_load {t : ℝ} (ht : 0 ≤ t) : growthLoad primary (1 / 2) t = t ^ (1 / 2 : ℝ) := by
  have : ∀ s ∈ uIcc 0 t, primary s ^ (1 / 2 : ℝ) = 1 / 2 * s ^ (-(1 / 2) : ℝ) := fun s hs => by
    rw [uIcc_of_le ht] at hs
    exact primary_pow hs.1
  rw [growthLoad, integral_congr this, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-- `G7`: the growth function `2 − x` falls to zero at the depth 2. In primary creep the crack grows
from 1 as `2 − exp(−√t)`, which is the bound itself, and never reaches 2. -/
theorem never_at_two {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 9) :
    2 - Real.exp (-t ^ (1 / 2 : ℝ))
      ≤ 2 - (2 - 1) * Real.exp (-(1 * growthLoad primary (1 / 2) t)) := by
  have hroot : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun s : ℝ => s ^ (1 / 2 : ℝ)) (primary s ^ (1 / 2 : ℝ)) s := fun s hs => by
    rw [primary_pow hs.le]
    refine (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).congr_deriv ?_
    norm_num
  have hcrack := crack (g := fun x => 2 - x) (D := fun y : ℝ => 2 - Real.exp (-y))
    (Λ := fun s : ℝ => s ^ (1 / 2 : ℝ)) (p := primary) (q := 1 / 2) (T := 9) (by fun_prop)
    (fun x _ => by
      have := ((hasDerivAt_neg x).exp).const_sub 2
      exact (this.congr_deriv (by ring)).hasDerivWithinAt)
    (Real.zero_rpow (by norm_num)) (Real.continuous_rpow_const (by norm_num))
    (fun x hx y _ hxy => Real.rpow_le_rpow hx hxy (by norm_num)) hroot
  have hint : IntervalIntegrable (fun s => primary s ^ (1 / 2 : ℝ)) volume 0 9 := by
    refine ((intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num)).const_mul (1 / 2)).congr
      fun s hs => ?_
    rw [uIoc_of_le (by norm_num)] at hs
    exact (primary_pow hs.1.le).symm
  simp only [neg_zero, Real.exp_zero, show (2 : ℝ) - 1 = 1 by norm_num] at hcrack
  exact depth_arrests (b := 2) zero_le_one (by norm_num) (fun x _ => by linarith)
    (fun s hs => inv_nonneg.2 (by linarith [hs.1])) hint hcrack t ht

/-- `G8`: the driving lengths `x` and 4 differ by at most the factor 4 between the depths 1 and 4.
The growth loads 2 and 3/2 differ by less than the factor 2. -/
theorem error_of_four :
    (3 / 2 : ℝ) / 4 ^ (1 / 2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) * (3 / 2) := by
  have hg : growthFunction 1 (1 / 2) (fun x => x) (fun _ => 1) = fun x => x ^ (1 / 2 : ℝ) := by
    funext x; simp [growthFunction]
  have hg' : growthFunction 1 (1 / 2) (fun _ => 4) (fun _ => 1) = fun _ => 2 := by
    funext x
    rw [growthFunction, show (4 : ℝ) = 2 ^ 2 by norm_num, half_pow_sq (by norm_num)]
    norm_num
  have h := resistance_within (R := fun x => x) (R' := fun _ => 4) (εf := fun _ => 1) (D := 1)
    (q := 1 / 2) (c := 4) (show (1 : ℝ) ≤ 4 by norm_num) one_pos (by norm_num) (by norm_num)
    (by
      rw [hg]
      refine .of_continuousOn (by norm_num)
        (continuousOn_id.rpow_const fun x hx => Or.inl (one_pos.trans_le hx.1).ne') fun x hx => ?_
      exact Real.rpow_pos_of_pos (one_pos.trans_le hx.1) _)
    (by rw [hg']; exact .of_continuousOn (by norm_num) continuousOn_const (by norm_num))
    (fun _ _ => one_pos) (fun x hx => one_pos.trans_le hx.1) (fun _ _ => by norm_num)
    (fun x hx => by linarith [hx.2]) (fun x hx => by linarith [hx.1])
  have r1 : resistance (fun x => x ^ (1 / 2 : ℝ)) 1 4 = 2 := by
    have h1 : ∀ s ∈ uIcc (1 : ℝ) 4, (s ^ (1 / 2 : ℝ))⁻¹ = s ^ (-(1 / 2) : ℝ) := fun s hs => by
      rw [uIcc_of_le (by norm_num)] at hs
      rw [Real.rpow_neg (zero_le_one.trans hs.1)]
    unfold resistance
    rw [integral_congr h1, integral_rpow (Or.inl (by norm_num)), Real.one_rpow,
      show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num,
      half_pow_sq (by norm_num)]
    norm_num
  have r2 : resistance (fun _ => 2) 1 4 = 3 / 2 := by
    unfold resistance
    norm_num
  rwa [hg, hg', r1, r2] at h

/-- `G10`: the ductility at the tip rises with time as `1 + t` and is never below 1. The crack grows
as `log (1 + t)`, and is no deeper than the one in material of the ductility 1. -/
theorem ductility_in_time {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) : 1 + Real.log (1 + t) ≤ 1 + t := by
  have hg : growthFunction 1 (1 / 2) (fun _ => 1) (fun _ => 1) = fun _ => 1 := by
    funext x; simp [growthFunction]
  have hb : IsGrowth (growthFunction 1 (1 / 2) (fun _ => 1) fun _ => 1) (fun _ => 1) (1 / 2) 1 3
      fun t => 1 + t := by
    have := crack_steady (g := fun _ => 1) (T := 3) (D := fun y : ℝ => 1 + y) (by fun_prop)
      fun x _ => ((hasDerivAt_id x).const_add 1).hasDerivWithinAt
    rw [hg]
    simpa using this
  have pos : ∀ t ∈ Icc (0 : ℝ) 3, 0 < 1 + t := fun t ht => by linarith [ht.1]
  refine depth_le_of_ductility_ge (l := 1) (u := 4) (D := 1) (R := fun _ => 1) (e := fun _ => 1)
    (ε := fun t => 1 + t) (p := fun _ => 1) (q := 1 / 2) (a := fun t => 1 + Real.log (1 + t))
    zero_le_one (fun _ _ => zero_le_one) (fun _ _ => one_pos)
    (by rw [hg]; exact .of_continuousOn (by norm_num) continuousOn_const (by norm_num))
    (fun _ _ => zero_le_one) (by simp) (by simp) ?_ (fun s hs => ?_) (fun s hs => ?_)
    (fun s hs => ?_) hb (fun s hs => ?_) ht
  · exact continuousOn_const.add ((continuousOn_const.add continuousOn_id).log fun s hs =>
      (pos s hs).ne')
  · have h1 := pos s ⟨hs.1.le, hs.2.le⟩
    have := (((hasDerivAt_id s).const_add 1).log h1.ne').const_add 1
    exact (this.congr_deriv (by simp)).hasDerivWithinAt
  · linarith [hs.1]
  · have h1 := Real.log_nonneg (show 1 ≤ 1 + s by linarith [hs.1])
    have h2 := Real.log_le_sub_one_of_pos (pos s hs)
    exact ⟨by linarith, by linarith [hs.2]⟩
  · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-! ## A dwell -/

/-- The stress of the dwell, `1/(1 + t)`. -/
noncomputable def relaxing (t : ℝ) : ℝ := (1 + t)⁻¹

/-- Its creep rate, `σ²/4`, for the modulus 12 and the follow-up factor 3. -/
noncomputable def creeping (t : ℝ) : ℝ := relaxing t ^ 2 / 4

theorem relaxing_pos {t : ℝ} (ht : 0 ≤ t) : 0 < relaxing t := inv_pos.2 (by linarith)

theorem relaxing_continuousOn : ContinuousOn relaxing (Icc 0 3) :=
  (continuousOn_const.add continuousOn_id).inv₀ fun t ht => by
    have : 0 < 1 + t := by linarith [ht.1]
    exact this.ne'

theorem creeping_integrable : IntervalIntegrable creeping volume 0 3 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num)]
  exact (relaxing_continuousOn.pow 2).div_const 4

/-- The stress falls as the follow-up factor and the creep rate say. -/
theorem relaxing_rate {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt relaxing (-(12 / 3) * creeping t) (Ici t) t := by
  have h1 : 1 + t ≠ 0 := by linarith
  have := ((hasDerivAt_id t).const_add 1).inv h1
  refine (this.congr_deriv ?_).hasDerivWithinAt
  unfold creeping relaxing
  simp only [id]
  field_simp
  norm_num

theorem power_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ relaxing t * creeping t :=
  mul_nonneg (relaxing_pos ht).le (div_nonneg (sq_nonneg _) (by norm_num))

theorem power_root {t : ℝ} (ht : 0 ≤ t) :
    (relaxing t * creeping t) ^ (1 / 2 : ℝ) = 1 / 2 * (1 + t) ^ (-(3 / 2) : ℝ) := by
  have h1 : 0 < 1 + t := by linarith
  have e : relaxing t * creeping t = (1 / 2) ^ 2 * (1 + t) ^ (-3 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1.le, Real.rpow_natCast]
    unfold creeping relaxing
    field_simp
    norm_num
  rw [e, Real.mul_rpow (by positivity) (by positivity), half_pow_sq (by norm_num),
    ← Real.rpow_mul h1.le]
  norm_num

/-- The growth load of the dwell is 1/2. -/
theorem dwell_load :
    growthLoad (fun t => relaxing t * creeping t) (1 / 2) 3 = 1 / 2 := by
  have : ∀ s ∈ uIcc (0 : ℝ) 3, (relaxing s * creeping s) ^ (1 / 2 : ℝ)
      = 1 / 2 * (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) (1 + s) := fun s hs => by
    rw [uIcc_of_le (by norm_num)] at hs
    exact power_root hs.1
  rw [growthLoad, integral_congr this, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) 1,
    integral_rpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le (by norm_num)]
      exact fun h => absurd h.1 (by norm_num)⟩)]
  have h4 : (1 + 3 : ℝ) ^ (-(3 / 2) + 1 : ℝ) = 1 / 2 := by
    rw [show (-(3 / 2) + 1 : ℝ) = -(1 / 2) by norm_num, show (1 + 3 : ℝ) = 2 ^ 2 by norm_num,
      Real.rpow_neg (by norm_num), half_pow_sq (by norm_num)]
    norm_num
  rw [h4]
  norm_num

/-- `W2`: the creep work of the dwell. -/
theorem dwell_work : ∫ t in (0 : ℝ)..3, relaxing t * creeping t = 15 / 128 := by
  rw [relaxation_work (E := 12) (Z := 3) (by norm_num) (by norm_num) (by norm_num)
    relaxing_continuousOn creeping_integrable fun t ht => relaxing_rate ht.1.le]
  norm_num [relaxing]

/-- `W1`: the growth load 1/2 against its bound from the creep work, 0.59. -/
theorem dwell_below_work : (1 / 2 : ℝ) ≤ (15 / 128) ^ (1 / 2 : ℝ) * 3 ^ (1 - 1 / 2 : ℝ) := by
  have h := growthLoad_le_work (p := fun t => relaxing t * creeping t) (q := 1 / 2) (T := 3)
    (by norm_num) (by norm_num) (by norm_num) (fun t ht => power_nonneg ht.1)
    (creeping_integrable.continuousOn_mul (by
      rw [uIcc_of_le (by norm_num)]; exact relaxing_continuousOn))
  rwa [dwell_load, dwell_work] at h

/-- `W3`: the growth load 1/2 against its bound for any creep law, 0.61. -/
theorem dwell_below_any_law : (1 / 2 : ℝ) ≤ (1 / 8) ^ (1 / 2 : ℝ) * 3 ^ (1 - 1 / 2 : ℝ) := by
  have h := dwell_growthLoad_le (E := 12) (Z := 3) (T := 3) (q := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) relaxing_continuousOn
    creeping_integrable (fun t ht => (relaxing_pos ht.1).le)
    (fun t _ => div_nonneg (sq_nonneg _) (by norm_num)) fun t ht => relaxing_rate ht.1.le
  rw [dwell_load] at h
  norm_num [relaxing] at h ⊢
  exact h

/-- `W4` and `W5`: the same dwell with the transient of an elastic start, for the creep exponent 2,
a driving length of 4 in steady creep and an elastic one of 1. -/
theorem dwell_with_transient :
    ∫ t in (0 : ℝ)..3, (4 * (relaxing t * creeping t) + 1 / 36 / t) ^ (1 / 2 : ℝ)
      ≤ (1 / 12) ^ (1 / 2 : ℝ) * 3 ^ (1 / 2 : ℝ) * (6 ^ (1 / 2 : ℝ) + 2 / 3 ^ (1 / 2 : ℝ)) := by
  have h := dwell_growthLoad_with_transient_le (E := 12) (Z := 3) (T := 3) (q := 1 / 2) (n := 2)
    (R := 4) (R₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) relaxing_continuousOn creeping_integrable
    (fun t ht => (relaxing_pos ht.1).le) (fun t _ => div_nonneg (sq_nonneg _) (by norm_num))
    fun t ht => relaxing_rate ht.1.le
  have e : relaxing 0 = 1 := by norm_num [relaxing]
  rw [e] at h
  norm_num at h ⊢
  convert h using 2
  ring

/-- The stress of a dwell with the creep rate `σ³`, from the stress 1. -/
noncomputable def cubic : ℝ → ℝ := Part1.nortonRelax 1 1 3 1 1

theorem cubic_dwell : Part1.IsDwell 1 (fun _ => 1) (Part1.norton 1 3) 1 (3 / 2) cubic :=
  Part1.nortonRelax_isDwell one_pos one_pos (by norm_num) one_pos one_pos

theorem cubic_end : cubic (3 / 2) = 1 / 2 := by
  unfold cubic Part1.nortonRelax
  rw [Real.one_rpow, show (1 + (3 - 1) * (1 * 1 / 1) * (3 / 2) : ℝ) = 2 ^ 2 by norm_num,
    show (1 / (1 - 3) : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
    half_pow_sq (by norm_num)]
  norm_num

/-- `W8`: the stress falls to one half, and with the growth exponent 3/4 the growth load is 1/2. -/
theorem cubic_load :
    growthLoad (fun t => cubic t * Part1.norton 1 3 (cubic t)) (3 / 4) (3 / 2) = 1 / 2 := by
  rw [norton_growthLoad_eq one_pos one_pos (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) cubic_dwell, cubic_end]
  have h1 : (1 / 2 / 1 : ℝ) ^ (1 - 3 : ℝ) = 4 := by
    rw [show (1 - 3 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have h2 : (3 / 2 : ℝ) ^ (1 - 3 / 4 : ℝ) * (2 / 3) ^ (1 - 3 / 4 : ℝ) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [h1, show ((3 - 1) / (4 - 1) : ℝ) = 2 / 3 by norm_num,
    show ((3 + 1) * (3 / 4) - 3 + 1 : ℝ) = 1 by norm_num, Real.rpow_one,
    show (1 * 1 ^ 2 / 1 : ℝ) = 1 by norm_num, Real.one_rpow]
  linear_combination (1 / 2 : ℝ) * h2

/-- `W8a`: with the growth exponent 1/2 the last factor is a logarithm. The growth load is
`(ln 2)·(2/3)^(1/2)·(3/2)^(1/2) = ln 2`. -/
theorem cubic_load_log :
    growthLoad (fun t => cubic t * Part1.norton 1 3 (cubic t)) (1 / 2) (3 / 2) = Real.log 2 := by
  rw [norton_growthLoad_eq_log one_pos one_pos (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) cubic_dwell, cubic_end]
  have h1 : (1 / 2 / 1 : ℝ) ^ (1 - 3 : ℝ) = 4 := by
    rw [show (1 - 3 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have h2 : (3 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ) * (2 / 3) ^ (1 - 1 / 2 : ℝ) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [h1, show ((3 - 1) / (4 - 1) : ℝ) = 2 / 3 by norm_num,
    show (1 / 2 / 1 : ℝ) = 2⁻¹ by norm_num, Real.log_inv,
    show (1 * 1 ^ 2 / 1 : ℝ) = 1 by norm_num, Real.one_rpow]
  linear_combination Real.log 2 * h2

/-- `W7`: no dwell of this length from this stress has a greater growth load than the one that
relaxes to the worst ratio, so the greatest value is at least 1/2. -/
theorem cubic_below_worst : ∃ xstar ∈ Ioo (0 : ℝ) 1,
    1 / 2 ≤ (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * Part1.masterCurve 3 (1 / 4) (3 / 4) xstar := by
  obtain ⟨x, hx, h⟩ := norton_growthLoad_le_worst (n := 3) (q := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  have h1 := (h 1 1 1 (3 / 2) 1 cubic one_pos one_pos one_pos (by norm_num) one_pos
    cubic_dwell).1
  rw [cubic_load] at h1
  refine ⟨x, hx, ?_⟩
  norm_num at h1 ⊢
  exact h1

/-! ## Fracture -/

/-- `F12`: the weight `2·x` of a crack of depth 1 passes its mean once. The extra stress `1 − x` of
a graded layer has the stress intensity factor 1/3. -/
theorem graded_layer : (∫ x in (0 : ℝ)..1, 2 * x * (1 - x)) = 1 / 3 ∧ ∃ c ∈ Icc (0 : ℝ) 1,
    (∀ x ∈ Ioo 0 c, 2 * x ≤ (∫ y in (0 : ℝ)..1, 2 * y) / 1) ∧
      ∀ x ∈ Ioo c 1, (∫ y in (0 : ℝ)..1, 2 * y) / 1 ≤ 2 * x := by
  constructor
  · have : ∀ x : ℝ, 2 * x * (1 - x) = 2 * x - 2 * x ^ 2 := fun x => by ring
    simp only [this]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  · exact rising_weight_crosses_mean (w := fun x => 2 * x) _ one_pos
      fun x _ y _ hxy => by simp only; linarith

theorem weight_mean : ∫ x in (0 : ℝ)..1, 2 * x = 1 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num

theorem extra_force : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_id]
  norm_num

theorem uniform_factor : (∫ x in (0 : ℝ)..1, 2 * x) * 1 = 1 / √Real.pi * 1 * √(Real.pi * 1) := by
  have := Real.sqrt_pos.2 Real.pi_pos
  rw [weight_mean, mul_one Real.pi]
  field_simp

/-- `F1` and `F2`: the stress 1 with the extra stress `1 − x` has the stress intensity factor 4/3.
The bound with the greater depth gives 3/2. -/
theorem extra_depth_bound : (1 : ℝ) + 1 * (1 / 3) ≤ 3 / 2 := by
  obtain ⟨h1, c, hc, hlow, hhigh⟩ := graded_layer
  have h := layer_as_extra_depth (w := fun x => 2 * x) (s := fun x => 1 - x) (a := 1) (σ := 1)
    (V := 1) (Y := 1 / √Real.pi) (δ := 1 / 2) one_pos hc one_pos zero_le_one
    (by apply Continuous.intervalIntegrable; fun_prop)
    (fun x _ y _ hxy => by simp only; linarith) (fun x hx => by linarith [hx.2])
    (by apply Continuous.intervalIntegrable; fun_prop) hlow hhigh uniform_factor
    (by rw [extra_force]; norm_num)
  have hπ := Real.sqrt_pos.2 Real.pi_pos
  rw [weight_mean, h1, show Real.pi * ((1 + 1 / 2) ^ 2 / 1) = Real.pi * (3 / 2) ^ 2 by ring,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by norm_num)] at h
  have e : 1 / √Real.pi * 1 * (√Real.pi * (3 / 2)) = 3 / 2 := by field_simp
  rw [e] at h
  linarith

/-- `F4`: the same crack in a wall of the thickness 2, with the toughness 1 and the assessment curve
`2 − x`. The yield stress falls from 2 to 1 through the ligament. The point found with the bulk lies
on the curve, at 3/2. The point of the graded wall lies below it. -/
theorem assessment : (1 + 1 * (1 / 3)) / 1 ≤ 2 - 1 / 2 / (3 / 2 : ℝ) := by
  obtain ⟨h1, c, hc, hlow, hhigh⟩ := graded_layer
  have hπ := Real.sqrt_pos.2 Real.pi_pos
  have hSy : ∫ x in (1 : ℝ)..2, (3 - x) = 3 / 2 := by
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_id]
    norm_num
  have h := bulk_assessment_safe (w := fun x => 2 * x) (s := fun x => 1 - x) (Sy := fun x => 3 - x)
    (f := fun x => 2 - x) (a := 1) (T := 2) (σ := 1) (σy := 1) (V := 1) (Y := 1 / √Real.pi)
    (δ := 1 / 2) (P := 1 / 2) (Kmat := 1) one_pos one_lt_two hc one_pos one_pos zero_le_one
    (by norm_num) one_pos (by apply Continuous.intervalIntegrable; fun_prop)
    (fun x _ y _ hxy => by simp only; linarith) (fun x hx => by linarith [hx.2])
    (by apply Continuous.intervalIntegrable; fun_prop) hlow hhigh uniform_factor
    (by rw [extra_force]; norm_num) (by apply Continuous.intervalIntegrable; fun_prop)
    (fun x hx => by linarith [hx.2]) (fun x _ y _ hxy => by simp only; linarith) (by
      rw [show Real.pi * ((1 + 1 / 2) ^ 2 / 1) = Real.pi * (3 / 2) ^ 2 by ring,
        Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by norm_num)]
      have e : 1 / √Real.pi * 1 * (√Real.pi * (3 / 2)) = 3 / 2 := by field_simp
      rw [e]
      norm_num)
  rwa [weight_mean, h1, hSy, mul_one] at h

/-- `F5`: a crack of depth 1/4 runs through a layer that has no toughness, and stops at its edge. -/
theorem run_stops : sInf {x : ℝ | 1 / 4 ≤ x ∧ 3 / 2 * √x < if x < 1 then 0 else 2} = 1 := by
  refine le_antisymm (run_stops_by_edge (K := fun x => √x) (Ka := fun x => if x < 1 then 0 else 2)
    (by norm_num) (by norm_num)) ?_
  refine le_csInf ⟨1, by norm_num, by norm_num⟩ fun x hx => ?_
  by_contra hlt
  have h := hx.2
  rw [ite_eq_left (not_le.1 hlt)] at h
  linarith [Real.sqrt_nonneg x]

/-- `F9`: a wall of the thickness 2 with the factor, the proof stress and the toughness 1 and the
curve `2 − x`. The limit is `27/(4·π) = 2.15`, so no crack fractures before its ligament yields. -/
theorem thin_wall {a σ : ℝ} (ha : 0 ≤ a) (ha2 : a < 2) (hσ : 0 ≤ σ) (h : σ ≤ 1 * (1 - a / 2)) :
    1 * σ * √(Real.pi * a) / 1 ≤ 2 - σ / (1 * (1 - a / 2)) := by
  refine (collapse_first_iff (Y := 1) (σy := 1) (Kmat := 1) (T := 2) (f := fun x => 2 - x) one_pos
    one_pos one_pos two_pos (by norm_num) (fun x hx => by linarith [hx.2])).2 ?_ a σ ha ha2 hσ h
  have := Real.pi_lt_d2
  rw [show (2 - 1 : ℝ) * 1 / (1 * 1) = 1 by norm_num, one_pow, mul_one,
    le_div_iff₀ (by positivity)]
  linarith

/-- `F10` and `F11`: with a toughness of 15 kJ/m², no crack up to 0.8 of the wall fractures before
its ligament yields in a tube of Type 316H with a wall of 28 mm. In a wall of 29 mm there is one. -/
theorem tube_walls : (∀ x ∈ Icc (0 : ℝ) 0.8, ∀ σ, 0 ≤ σ → σ ≤ 189 * (1 - x) →
      tubeFactor x * σ * √(Real.pi * (x * (28 / 1000))) / √(146000 * (15 / 1000) / (1 - 0.3 ^ 2))
        ≤ optionCurve 0.6 (σ / (189 * (1 - x)))) ∧
    ∃ x ∈ Icc (0 : ℝ) 0.8, ∃ σ, 0 ≤ σ ∧ σ ≤ 189 * (1 - x) ∧
      optionCurve 0.6 (σ / (189 * (1 - x))) <
        tubeFactor x * σ * √(Real.pi * (x * (29 / 1000)))
          / √(146000 * (15 / 1000) / (1 - 0.3 ^ 2)) := by
  obtain ⟨k, h1, h2, h⟩ := tube_wall_limit
  refine ⟨(h 15 28 (by norm_num) (by norm_num)).2 (by linarith), ?_⟩
  have hn := mt (h 15 29 (by norm_num) (by norm_num)).1 (by linarith)
  push Not at hn
  exact hn

/-- `F13a`: a tube with the mean radius 3, the wall 1/2, the modulus 1 and Poisson's ratio 1/2. The
deflection `exp(−x)·(cos x − sin x)` has the slope −2 and the curvature 2 at the crack, so the
length is 1. -/
theorem round_turn : (2 : ℝ) = 2 * (√(3 * (1 / 2)) / (3 * (1 - (1 / 2) ^ 2)) ^ (1 / 4 : ℝ)) := by
  have he : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := fun x => by
    simpa using (hasDerivAt_neg x).exp
  have hc := Real.hasDerivAt_cos
  have hs := Real.hasDerivAt_sin
  have hexp : Filter.Tendsto (fun x => Real.exp (-x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim : ∀ A B : ℝ, Filter.Tendsto
      (fun x => Real.exp (-x) * (A * Real.cos x + B * Real.sin x)) Filter.atTop (nhds 0) :=
    fun A B => by
      have hb : ∀ x, |A * Real.cos x + B * Real.sin x| ≤ |A| + |B| := fun x => by
        have h1 := mul_le_of_le_one_right (abs_nonneg A) (Real.abs_cos_le_one x)
        have h2 := mul_le_of_le_one_right (abs_nonneg B) (Real.abs_sin_le_one x)
        have h3 := abs_add_le (A * Real.cos x) (B * Real.sin x)
        rw [abs_mul, abs_mul] at h3
        linarith
      exact hexp.zero_mul_isBoundedUnder_le (Filter.isBoundedUnder_of ⟨_, hb⟩)
  have hd : ∀ A B x : ℝ, HasDerivAt (fun x => Real.exp (-x) * (A * Real.cos x + B * Real.sin x))
      (Real.exp (-x) * ((B - A) * Real.cos x + (-A - B) * Real.sin x)) x := fun A B x =>
    ((he x).mul (((hc x).const_mul A).add ((hs x).const_mul B))).congr_deriv
      (by simp only [Pi.add_apply]; ring)
  have hcont : ∀ A B : ℝ, Continuous fun x => Real.exp (-x) * (A * Real.cos x + B * Real.sin x) :=
    fun A B => by fun_prop
  have h := ring_crack_length_tube (r := 3) (T := 1 / 2) (E := 1) (ν := 1 / 2)
    (w := fun x => Real.exp (-x) * (1 * Real.cos x + -1 * Real.sin x))
    (w₁ := fun x => Real.exp (-x) * ((-1 - 1) * Real.cos x + (-1 - -1) * Real.sin x))
    (w₂ := fun x => Real.exp (-x) * ((-1 - -1 - (-1 - 1)) * Real.cos x
      + (-(-1 - 1) - (-1 - -1)) * Real.sin x))
    (w₃ := fun x => Real.exp (-x) * ((-(-1 - 1) - (-1 - -1) - (-1 - -1 - (-1 - 1))) * Real.cos x
      + (-(-1 - -1 - (-1 - 1)) - (-(-1 - 1) - (-1 - -1))) * Real.sin x))
    (w₄ := _) (by norm_num) (by norm_num) one_pos (by norm_num) (fun x _ => hd _ _ x)
    (fun x _ => hd _ _ x) (fun x _ => hd _ _ x) (fun x _ => hd _ _ x) (hcont _ _).continuousOn
    (hcont _ _).continuousOn (hcont _ _).continuousOn (hcont _ _).continuousOn
    (fun x _ => by ring) (hlim _ _) (hlim _ _) (hlim _ _) (hlim _ _) (by norm_num)
  norm_num at h ⊢
  linarith

/-- `F14` and `F14a`: a ring of the radius 10 and the stiffness 2, with the moment 3 at the crack.
The hoop force gives −2, and half of the ring turns by `5·π`. -/
theorem ring_turn : ∫ θ in (0 : ℝ)..Real.pi, (3 + -2 * (1 - Real.cos θ)) / 2 * 10
    = 5 * Real.pi := by
  rw [length_crack_ring_tube]
  · ring
  · have e : ∀ θ : ℝ, (3 + -2 * (1 - Real.cos θ)) * (1 - Real.cos θ)
        = 1 + Real.cos θ - 2 * Real.cos θ ^ 2 := fun θ => by ring
    simp only [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_cos, integral_cos_sq]
    simp
    ring

end Part6.Example
