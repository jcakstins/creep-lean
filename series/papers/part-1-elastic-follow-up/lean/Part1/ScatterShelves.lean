module

public import Part1.ScatterBand

/-!
# Topic 1, Part F (continued) — the sensitivity to the creep rate with shelves

`F1` gives the derivative of the damage per dwell with respect to the creep coefficient for a
ductility without shelves. With constant shelves the derivative has the same form, with the
damage accumulated between the shelves in place of the whole damage (`F18`; `F18a` for Norton creep
and `F18b` for strain hardening).

`F6a` and `F6b` say why: multiplying a creep law by a factor `k` only makes the same history run
`k` times faster, also with a primary load and with strain hardening. The damage of the faster
law is then an integral along one fixed history.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part1

/-! ### One history for every creep rate -/

/-- **F6a (the same stress history on a faster clock).** Let `φ` be monotone. The dwell for the
creep law `k₁·φ` is the dwell for `k₂·φ`, `k₁ ≤ k₂`, read at the time `k₁·t/k₂`. `φ = f` is a
dwell without primary load and `φ = f − f(σss)` one with it. -/
theorem scaled_law_history {E Z σ₀ T k₁ k₂ : ℝ} {φ σ₁ σ₂ : ℝ → ℝ}
    (hE : 0 < E) (hZ : 0 < Z) (hφ : Monotone φ) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (h₁ : IsDwell E (fun _ => Z) (fun s => k₁ * φ s) σ₀ T σ₁)
    (h₂ : IsDwell E (fun _ => Z) (fun s => k₂ * φ s) σ₀ T σ₂) :
    ∀ t ∈ Icc 0 T, σ₁ t = σ₂ (k₁ * t / k₂) := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hk
  set c := k₁ / k₂ with hc
  have hc0 : 0 < c := div_pos hk₁ hk₂
  have hc1 : c ≤ 1 := (div_le_one hk₂).mpr hk
  have hck : c * k₂ = k₁ := by rw [hc]; field_simp
  have hφ₁ : Monotone fun s => k₁ * φ s := fun _ _ hab =>
    mul_le_mul_of_nonneg_left (hφ hab) hk₁.le
  have hmaps : ∀ t ∈ Icc 0 T, c * t ∈ Icc 0 T := fun t ht =>
    ⟨mul_nonneg hc0.le ht.1, (mul_le_of_le_one_left ht.1 hc1).trans ht.2⟩
  have hτ : IsDwell E (fun _ => Z) (fun s => k₁ * φ s) σ₀ T (fun t => σ₂ (c * t)) := by
    refine ⟨by simp [h₂.init], ?_, ?_⟩
    · exact h₂.cont.comp (f := fun t : ℝ => c * t)
        (continuous_const.mul continuous_id).continuousOn hmaps
    · intro t ht
      have hct : c * t ∈ Ico 0 T :=
        ⟨mul_nonneg hc0.le ht.1, lt_of_le_of_lt (mul_le_of_le_one_left ht.1 hc1) ht.2⟩
      have hin : HasDerivWithinAt (fun t : ℝ => c * t) c (Ici t) t := by
        simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
      have hmap : MapsTo (fun t : ℝ => c * t) (Ici t) (Ici (c * t)) := fun s hs =>
        mul_le_mul_of_nonneg_left hs hc0.le
      refine ((h₂.deriv (c * t) hct).comp t hin hmap).congr_deriv ?_
      rw [← hck]
      ring
  intro t ht
  rw [dwell_unique hE (fun _ _ => hZ) hφ₁ h₁ hτ ht]
  change σ₂ (c * t) = _
  rw [hc, div_mul_eq_mul_div]

/-- **F6b (the same with strain hardening).** If `ε` is the creep strain of a strain-hardening
dwell of length `k·T` for the law `F`, then `ε(k·t)` is that of a dwell of length `T` for the
law `k·F`. -/
theorem sh_scaled_law_history {E Z σ₀ ε₀ T k : ℝ} {F : ℝ → ℝ → ℝ} {ε : ℝ → ℝ} (hk : 0 < k)
    (h : IsSHDwell E Z F σ₀ ε₀ (k * T) ε) :
    IsSHDwell E Z (fun s e => k * F s e) σ₀ ε₀ T (fun t => ε (k * t)) := by
  refine ⟨by simp [h.init], ?_, ?_, ?_⟩
  · exact h.cont.comp (f := fun t : ℝ => k * t) (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨mul_nonneg hk.le ht.1, mul_le_mul_of_nonneg_left ht.2 hk.le⟩)
  · exact fun t ht => h.pos _ ⟨mul_pos hk ht.1, mul_le_mul_of_nonneg_left ht.2 hk.le⟩
  · intro t ht
    have hin : HasDerivWithinAt (fun t : ℝ => k * t) k (Ici t) t := by
      simpa using ((hasDerivAt_id t).const_mul k).hasDerivWithinAt
    have hmap : MapsTo (fun t : ℝ => k * t) (Ici t) (Ici (k * t)) := fun s hs =>
      mul_le_mul_of_nonneg_left hs hk.le
    refine ((h.deriv (k * t) ⟨mul_pos hk ht.1, mul_lt_mul_of_pos_left ht.2 hk⟩).comp
      t hin hmap).congr_deriv ?_
    ring

/-! ### The derivative of a clamped ductility -/

/-- A positive number clamped to `[εL, εU]`, written with logarithms. -/
theorem clamp_eq_exp {εL εU P : ℝ} (hεL : 0 < εL) (hεU : 0 < εU) (hP : 0 < P) :
    max εL (min εU P) = Real.exp (max (Real.log εL) (min (Real.log εU) (Real.log P))) := by
  rw [Real.exp_monotone.map_max, Real.exp_monotone.map_min, Real.exp_log hεL, Real.exp_log hεU,
    Real.exp_log hP]

/-- The reciprocal of the clamped ductility `P·k^m` changes with `k` at most at the rate
`|m|/(εL·a)` for `k ≥ a`, whatever `P` is. -/
theorem inv_clamp_lipschitz {εL εU P m a k k' : ℝ} (hεL : 0 < εL) (hεU : 0 < εU) (hP : 0 < P)
    (ha : 0 < a) (hk : a ≤ k) (hk' : a ≤ k') :
    |1 / max εL (min εU (P * k ^ m)) - 1 / max εL (min εU (P * k' ^ m))|
      ≤ |m| / (εL * a) * |k - k'| := by
  have hk0 : 0 < k := ha.trans_le hk
  have hk0' : 0 < k' := ha.trans_le hk'
  have hlog : ∀ x : ℝ, 0 < x → Real.log (P * x ^ m) = Real.log P + m * Real.log x := fun x hx => by
    rw [Real.log_mul hP.ne' (Real.rpow_pos_of_pos hx m).ne', Real.log_rpow hx]
  rw [clamp_eq_exp hεL hεU (mul_pos hP (Real.rpow_pos_of_pos hk0 m)),
    clamp_eq_exp hεL hεU (mul_pos hP (Real.rpow_pos_of_pos hk0' m)), hlog k hk0, hlog k' hk0',
    one_div, one_div, ← Real.exp_neg, ← Real.exp_neg]
  set g : ℝ → ℝ := fun x => max (Real.log εL) (min (Real.log εU) x) with hg
  have hgL : ∀ x, Real.log εL ≤ g x := fun x => le_max_left _ _
  have hg1 : ∀ x y, |g x - g y| ≤ |x - y| := by
    intro x y
    have h1 := abs_max_sub_max_le_max (Real.log εL) (min (Real.log εU) x) (Real.log εL)
      (min (Real.log εU) y)
    have h2 := abs_min_sub_min_le_max (Real.log εU) x (Real.log εU) y
    rw [sub_self, abs_zero] at h1 h2
    exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))
  -- the exponential of a number at most `−log εL` changes at most at the rate `1/εL`
  have hexp : ∀ x y : ℝ, x ≤ -Real.log εL → y ≤ -Real.log εL →
      |Real.exp x - Real.exp y| ≤ 1 / εL * |x - y| := by
    intro x y hx hy
    have hb : ∀ z ∈ Iic (-Real.log εL), ‖Real.exp z‖ ≤ 1 / εL := by
      intro z hz
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z), one_div]
      calc Real.exp z ≤ Real.exp (-Real.log εL) := Real.exp_le_exp.mpr hz
        _ = εL⁻¹ := by rw [Real.exp_neg, Real.exp_log hεL]
    have := (convex_Iic (-Real.log εL)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp) (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt) hb
      (show y ∈ Iic _ from hy) (show x ∈ Iic _ from hx)
    simpa [Real.norm_eq_abs] using this
  have hlogk : |Real.log k - Real.log k'| ≤ 1 / a * |k - k'| := by
    have hb : ∀ z ∈ Ici a, ‖z⁻¹‖ ≤ 1 / a := by
      intro z hz
      have hz0 : 0 < z := ha.trans_le hz
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz0), one_div]
      exact inv_anti₀ ha hz
    have := (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.log) (f' := fun z => z⁻¹)
      (fun z hz => (Real.hasDerivAt_log (ha.trans_le hz).ne').hasDerivWithinAt) hb
      (show k' ∈ Ici a from hk') (show k ∈ Ici a from hk)
    simpa [Real.norm_eq_abs] using this
  have h1 := hexp (-g (Real.log P + m * Real.log k)) (-g (Real.log P + m * Real.log k'))
    (neg_le_neg (hgL _)) (neg_le_neg (hgL _))
  have h2 : |-g (Real.log P + m * Real.log k) - -g (Real.log P + m * Real.log k')|
      ≤ |m| * (1 / a * |k - k'|) := by
    rw [show -g (Real.log P + m * Real.log k) - -g (Real.log P + m * Real.log k')
      = -(g (Real.log P + m * Real.log k) - g (Real.log P + m * Real.log k')) by ring, abs_neg]
    refine (hg1 _ _).trans ?_
    rw [show Real.log P + m * Real.log k - (Real.log P + m * Real.log k')
      = m * (Real.log k - Real.log k') by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left hlogk (abs_nonneg m)
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- The derivative of the reciprocal of the clamped ductility `P·k^m`: between the shelves
`−m/k` times the reciprocal, and zero on a shelf. -/
theorem inv_clamp_hasDerivAt {εL εU P m k : ℝ} (hP : 0 < P) (hk : 0 < k)
    (hLU : εL < εU) (hL : P * k ^ m ≠ εL) (hU : P * k ^ m ≠ εU) :
    HasDerivAt (fun k => 1 / max εL (min εU (P * k ^ m)))
      (-(m / k) * (if εL < P * k ^ m ∧ P * k ^ m < εU
        then 1 / max εL (min εU (P * k ^ m)) else 0)) k := by
  have hd : HasDerivAt (fun k => P * k ^ m) (P * (m * k ^ (m - 1))) k :=
    (Real.hasDerivAt_rpow_const (Or.inl hk.ne')).const_mul P
  have hcont : ContinuousAt (fun k => P * k ^ m) k := hd.continuousAt
  have hP' : 0 < P * k ^ m := mul_pos hP (Real.rpow_pos_of_pos hk m)
  rcases lt_or_gt_of_ne hL with h | h
  · -- on the lower shelf
    rw [ite_eq_right (fun hh => absurd hh.1 (not_lt.mpr h.le)), mul_zero]
    apply (hasDerivAt_const k (1 / εL)).congr_of_eventuallyEq
    filter_upwards [hcont.eventually_lt_const h] with x hx
    rw [max_eq_left ((min_le_right _ _).trans hx.le)]
  · rcases lt_or_gt_of_ne hU with h' | h'
    · -- between the shelves
      rw [ite_eq_left ⟨h, h'⟩, min_eq_right h'.le, max_eq_right h.le]
      have hd' : HasDerivAt (fun k => 1 / (P * k ^ m)) (-(m / k) * (1 / (P * k ^ m))) k := by
        have := hd.inv hP'.ne'
        simp only [one_div]
        refine this.congr_deriv ?_
        have hkm : 0 < k ^ m := Real.rpow_pos_of_pos hk m
        rw [Real.rpow_sub_one hk.ne']
        field_simp
      apply hd'.congr_of_eventuallyEq
      filter_upwards [hcont.eventually_const_lt h, hcont.eventually_lt_const h'] with x hx hx'
      rw [min_eq_right hx'.le, max_eq_right hx.le]
    · -- on the upper shelf
      rw [ite_eq_right (fun hh => absurd hh.2 (not_lt.mpr h'.le)), mul_zero]
      apply (hasDerivAt_const k (1 / εU)).congr_of_eventuallyEq
      filter_upwards [hcont.eventually_const_lt h'] with x hx
      rw [min_eq_left hx.le, max_eq_right hLU.le]

/-! ### The sensitivity with shelves -/

/-- The SMDE ductility at a creep rate multiplied by `k`. -/
theorem smde_scaled {C n₁ m₁ k r s : ℝ} (hk : 0 < k) (hr : 0 ≤ r) :
    smde C n₁ m₁ (k * r) s = smde C n₁ m₁ r s * k ^ n₁ := by
  unfold smde
  rw [Real.mul_rpow hk.le hr]
  ring


/-- A function integrable over `(0, U]` is integrable between any two points of `[0, U]`. -/
theorem intervalIntegrable_of_Ioc {g : ℝ → ℝ} {U a b : ℝ} (hg : IntegrableOn g (Ioc 0 U) volume)
    (ha : 0 ≤ a) (haU : a ≤ U) (hb : 0 ≤ b) (hbU : b ≤ U) : IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  refine hg.mono_set ?_
  intro u hu
  rw [uIoc, mem_Ioc] at hu
  exact ⟨(le_min ha hb).trans_lt hu.1, hu.2.trans (max_le haU hbU)⟩

/-- An integral over the short range from `k·T` to `κ·T` of an integrand that depends on `κ` as
well: its derivative at `κ = k` is `T` times the integrand at the end. The dependence of the
integrand on `κ` changes it at second order only. -/
theorem moving_end_hasDerivAt {G : ℝ → ℝ → ℝ} {r : ℝ → ℝ} {T U k K : ℝ} (hT : 0 < T)
    (hk : 0 < k) (hU : k * T < U) (hr : ContinuousOn r (Ioc 0 U))
    (hrint : IntegrableOn r (Ioc 0 U) volume) (hGcont : ∀ κ, ContinuousOn (G κ) (Ioc 0 U))
    (hGint : ∀ κ, IntegrableOn (G κ) (Ioc 0 U) volume) (hK : 0 ≤ K)
    (hlip : ∀ u ∈ Ioc 0 U, ∀ x, k / 2 ≤ x → ∀ y, k / 2 ≤ y →
      |G x u - G y u| ≤ K * r u * |x - y|) :
    HasDerivAt (fun κ => ∫ u in (k * T)..(κ * T), G κ u) (T * G k (k * T)) k := by
  have hkT : 0 < k * T := mul_pos hk hT
  have hUn : ∀ᶠ κ in 𝓝 k, κ * T < U :=
    ((continuous_id.mul continuous_const).tendsto k).eventually_lt_const hU
  have hpn : ∀ᶠ κ in 𝓝 k, k / 2 < κ := lt_mem_nhds (by linarith)
  have hnear : Ioc 0 U ∈ 𝓝 (k * T) := mem_of_superset (Ioo_mem_nhds hkT hU) Ioo_subset_Ioc_self
  have hmT : k * T ∈ Ioc 0 U := ⟨hkT, hU.le⟩
  -- at the fixed factor `k` this is the fundamental theorem of calculus
  have h1 : HasDerivAt (fun κ => ∫ u in (k * T)..(κ * T), G k u) (T * G k (k * T)) k := by
    have hF := intervalIntegral.integral_hasDerivAt_right (a := k * T) (b := k * T) (by simp)
      ⟨Ioc 0 U, hnear, (hGcont k).aestronglyMeasurable measurableSet_Ioc⟩
      ((hGcont k _ hmT).continuousAt hnear)
    have hin : HasDerivAt (fun κ : ℝ => κ * T) T k := by
      simpa using (hasDerivAt_id k).mul_const T
    have := HasDerivAt.comp k (h₂ := fun b => ∫ u in (k * T)..b, G k u) (h := fun κ => κ * T)
      hF hin
    refine this.congr_deriv ?_
    ring
  -- the change of the integrand over the short range is of second order
  have h2 : HasDerivAt (fun κ => ∫ u in (k * T)..(κ * T), (G κ u - G k u)) 0 k := by
    rw [hasDerivAt_iff_isLittleO]
    have hz : Tendsto (fun κ => ∫ u in (k * T)..(κ * T), r u) (𝓝 k) (𝓝 0) := by
      have hF := (intervalIntegral.integral_hasDerivAt_right (a := k * T) (b := k * T) (by simp)
        ⟨Ioc 0 U, hnear, hr.aestronglyMeasurable measurableSet_Ioc⟩
        ((hr _ hmT).continuousAt hnear)).continuousAt
      have hin : Tendsto (fun κ : ℝ => κ * T) (𝓝 k) (𝓝 (k * T)) :=
        (continuous_id.mul continuous_const).tendsto k
      have := hF.tendsto.comp hin
      simpa [Function.comp_def] using this
    have hbig : (fun κ => ∫ u in (k * T)..(κ * T), (G κ u - G k u))
        =O[𝓝 k] fun κ => (∫ u in (k * T)..(κ * T), r u) * (κ - k) := by
      refine Asymptotics.IsBigO.of_bound K ?_
      filter_upwards [hUn, hpn] with κ hκU hκ
      have hκT : 0 < κ * T := mul_pos (by linarith) hT
      have hmemu : ∀ u ∈ uIoc (k * T) (κ * T), u ∈ Ioc 0 U := by
        intro u hu
        rw [uIoc, mem_Ioc] at hu
        exact ⟨(lt_min hkT hκT).trans hu.1, hu.2.trans (max_le hU.le hκU.le)⟩
      have hb := intervalIntegral.norm_integral_le_abs_of_norm_le
        (f := fun u => G κ u - G k u) (g := fun u => K * |κ - k| * r u)
        (μ := volume) (a := k * T) (b := κ * T)
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu => by
          rw [Real.norm_eq_abs]
          refine (hlip u (hmemu u hu) κ hκ.le k (by linarith)).trans (le_of_eq ?_)
          ring))
        ((intervalIntegrable_of_Ioc hrint hkT.le hU.le hκT.le hκU.le).const_mul _)
      refine hb.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, abs_mul, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ K * |κ - k|)]
      ring
    have hsmall : (fun κ => (∫ u in (k * T)..(κ * T), r u) * (κ - k)) =o[𝓝 k] fun κ => κ - k := by
      have := (Asymptotics.isLittleO_one_iff ℝ).mpr hz
      simpa using this.mul_isBigO (Asymptotics.isBigO_refl (fun κ => κ - k) (𝓝 k))
    have := hbig.trans_isLittleO hsmall
    simpa using this
  have h3 := h1.add h2
  rw [add_zero] at h3
  apply h3.congr_of_eventuallyEq
  filter_upwards [hUn, hpn] with κ hκU hκ
  have hκT : 0 ≤ κ * T := (mul_pos (by linarith) hT).le
  have hi : ∀ x, IntervalIntegrable (G x) volume (k * T) (κ * T) := fun x =>
    intervalIntegrable_of_Ioc (hGint x) hkT.le hU.le hκT hκU.le
  simp only [Pi.add_apply]
  rw [← intervalIntegral.integral_add (hi k) ((hi κ).sub (hi k))]
  apply intervalIntegral.integral_congr
  intro u _
  simp only
  ring

/-- **F18 (sensitivity to the creep rate with constant shelves).** Let `r(u)` and `S(u)` be the
creep rate and the stress of any dwell on the creep clock `u`, positive and continuous after the
start, with a finite creep strain. For a creep law multiplied by `k` the dwell is `S(k·t)` with
the creep rate `k·r(k·t)` (`F6a`, `F6b`). Its damage `d(k)` satisfies

    k · dd/dk = T·(damage rate at the end) − n₁·(damage accumulated between the shelves),

provided the ductility sits exactly at the edge of a shelf only for a set of instants of measure
zero. The creep rate may be infinite at the start, as when primary creep is restarted. -/
theorem shelved_damage_hasDerivAt_rate {C n₁ m₁ εL εU T U k : ℝ} {r S : ℝ → ℝ}
    (hC : 0 < C) (hεL : 0 < εL) (hLU : εL < εU) (hT : 0 < T) (hk : 0 < k) (hU : k * T < U)
    (hr : ContinuousOn r (Ioc 0 U)) (hr0 : ∀ u ∈ Ioc 0 U, 0 < r u)
    (hS : ContinuousOn S (Ioc 0 U)) (hS0 : ∀ u ∈ Ioc 0 U, 0 < S u)
    (hint : IntervalIntegrable r volume 0 U)
    (hedge : volume {u ∈ Ioc 0 U | smde C n₁ m₁ (k * r u) (S u) = εL ∨
      smde C n₁ m₁ (k * r u) (S u) = εU} = 0) :
    HasDerivAt
      (fun k => ∫ t in (0 : ℝ)..T,
        k * r (k * t) / smdeShelved C n₁ m₁ εL εU (k * r (k * t)) (S (k * t)))
      ((T * (k * r (k * T) / smdeShelved C n₁ m₁ εL εU (k * r (k * T)) (S (k * T)))
        - n₁ * ∫ t in (0 : ℝ)..T,
          if εL < smde C n₁ m₁ (k * r (k * t)) (S (k * t)) ∧
              smde C n₁ m₁ (k * r (k * t)) (S (k * t)) < εU
          then k * r (k * t) / smdeShelved C n₁ m₁ εL εU (k * r (k * t)) (S (k * t))
          else 0) / k) k := by
  have hεU : 0 < εU := hεL.trans hLU
  have hU0 : 0 < U := (mul_pos hk hT).trans hU
  have hkT : 0 < k * T := mul_pos hk hT
  -- the ductility on the clock, at factor one
  set P : ℝ → ℝ := fun u => smde C n₁ m₁ (r u) (S u) with hPdef
  have hPpos : ∀ u ∈ Ioc 0 U, 0 < P u := by
    intro u hu
    have h1 := Real.rpow_pos_of_pos (hr0 u hu) n₁
    have h2 := Real.rpow_pos_of_pos (hS0 u hu) (-m₁)
    simp only [hPdef, smde]
    positivity
  have hPcont : ContinuousOn P (Ioc 0 U) := by
    simp only [hPdef, smde]
    exact (continuousOn_const.mul (hr.rpow_const fun u hu => Or.inl (hr0 u hu).ne')).mul
      (hS.rpow_const fun u hu => Or.inl (hS0 u hu).ne')
  -- the integrand on the clock
  set G : ℝ → ℝ → ℝ := fun κ u => r u * (1 / max εL (min εU (P u * κ ^ n₁))) with hGdef
  have hsh : ∀ κ, 0 < κ → ∀ u ∈ Ioc 0 U,
      r u / smdeShelved C n₁ m₁ εL εU (κ * r u) (S u) = G κ u := by
    intro κ hκ u hu
    simp only [hGdef, hPdef, smdeShelved]
    rw [smde_scaled hκ (hr0 u hu).le, div_eq_mul_one_div]
  have hGcont : ∀ κ, ContinuousOn (G κ) (Ioc 0 U) := by
    intro κ
    refine hr.mul (continuousOn_const.div ?_ ?_)
    · exact continuousOn_const.sup (continuousOn_const.inf (hPcont.mul continuousOn_const))
    · exact fun u _ => (lt_of_lt_of_le hεL (le_max_left _ _)).ne'
  have hGle : ∀ κ, ∀ u ∈ Ioc 0 U, ‖G κ u‖ ≤ ‖1 / εL * r u‖ := by
    intro κ u hu
    have hm : εL ≤ max εL (min εU (P u * κ ^ n₁)) := le_max_left _ _
    have h0 : 0 < max εL (min εU (P u * κ ^ n₁)) := hεL.trans_le hm
    have hr' := hr0 u hu
    rw [Real.norm_of_nonneg (by simp only [hGdef]; positivity), Real.norm_of_nonneg (by positivity),
      mul_comm (1 / εL)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hεL hm) hr'.le
  have hrint : IntegrableOn r (Ioc 0 U) volume := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hU0.le] at hint
  have hGint : ∀ κ, IntegrableOn (G κ) (Ioc 0 U) volume := by
    intro κ
    refine Integrable.mono (hrint.const_mul (1 / εL))
      ((hGcont κ).aestronglyMeasurable measurableSet_Ioc) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (hGle κ))
  have hGii : ∀ κ a b, 0 ≤ a → a ≤ U → 0 ≤ b → b ≤ U → IntervalIntegrable (G κ) volume a b :=
    fun κ _ _ => intervalIntegrable_of_Ioc (hGint κ)
  -- the change of variable from time to clock
  have hsub : ∀ κ, 0 < κ → κ * T ≤ U → ∀ (H : ℝ → ℝ → ℝ),
      (∀ u ∈ Ioc 0 U, H κ u = G κ u ∨ True) →
      ∫ t in (0 : ℝ)..T, κ * H κ (κ * t) = ∫ u in (0 : ℝ)..(κ * T), H κ u := by
    intro κ hκ _ H _
    rw [intervalIntegral.integral_const_mul]
    simp
  have hclock : ∀ κ, 0 < κ → κ * T ≤ U →
      ∫ t in (0 : ℝ)..T, κ * r (κ * t) / smdeShelved C n₁ m₁ εL εU (κ * r (κ * t)) (S (κ * t))
        = ∫ u in (0 : ℝ)..(κ * T), G κ u := by
    intro κ hκ hκU
    rw [← hsub κ hκ hκU G (fun _ _ => Or.inr trivial)]
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hT.le] at ht
    have hu : κ * t ∈ Ioc 0 U :=
      ⟨mul_pos hκ ht.1, (mul_le_mul_of_nonneg_left ht.2 hκ.le).trans hκU⟩
    rw [← hsh κ hκ _ hu, mul_div_assoc]
  -- the fixed part: differentiate under the integral sign
  set B : ℝ → ℝ := fun u => if εL < P u * k ^ n₁ ∧ P u * k ^ n₁ < εU then G k u else 0 with hBdef
  have hball : Metric.ball k (k / 2) ∈ 𝓝 k := Metric.ball_mem_nhds k (by linarith)
  have hhalf : ∀ x ∈ Metric.ball k (k / 2), k / 2 ≤ x := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    linarith [hx.1]
  have hlip : ∀ u ∈ Ioc 0 U, ∀ x, k / 2 ≤ x → ∀ y, k / 2 ≤ y →
      |G x u - G y u| ≤ |n₁| / (εL * (k / 2)) * r u * |x - y| := by
    intro u hu x hx y hy
    have h := inv_clamp_lipschitz (m := n₁) hεL hεU (hPpos u hu) (by linarith : 0 < k / 2) hx hy
    simp only [hGdef]
    rw [← mul_sub, abs_mul, abs_of_pos (hr0 u hu)]
    calc r u * _ ≤ r u * (|n₁| / (εL * (k / 2)) * |x - y|) :=
          mul_le_mul_of_nonneg_left h (hr0 u hu).le
      _ = _ := by ring
  have hedge' : ∀ᵐ u ∂(volume.restrict (Ioc 0 (k * T))),
      P u * k ^ n₁ ≠ εL ∧ P u * k ^ n₁ ≠ εU := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    refine measure_mono_null ?_ hedge
    intro u hu
    simp only [mem_ofPred_eq, Classical.not_imp, not_and_or, not_not, ne_eq] at hu
    have hu' : u ∈ Ioc 0 U := ⟨hu.1.1, hu.1.2.trans hU.le⟩
    refine ⟨hu', ?_⟩
    rw [smde_scaled hk (hr0 u hu').le]
    exact hu.2
  have hfixed : HasDerivAt (fun κ => ∫ u in (0 : ℝ)..(k * T), G κ u)
      (∫ u in (0 : ℝ)..(k * T), -(n₁ / k) * B u) k := by
    have hmem : ∀ᵐ u ∂(volume.restrict (Ioc 0 (k * T))), u ∈ Ioc 0 U :=
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ⟨hu.1, hu.2.trans hU.le⟩
    have hsubset : Ioc 0 (k * T) ⊆ Ioc 0 U := Ioc_subset_Ioc_right hU.le
    have hBmeas : AEStronglyMeasurable (fun u => -(n₁ / k) * B u)
        (volume.restrict (Ioc 0 (k * T))) := by
      have hPm : AEMeasurable (fun u => P u * k ^ n₁) (volume.restrict (Ioc 0 (k * T))) :=
        (((hPcont.mul continuousOn_const).mono hsubset).aestronglyMeasurable
          measurableSet_Ioc).aemeasurable
      have hset : NullMeasurableSet {u | εL < P u * k ^ n₁ ∧ P u * k ^ n₁ < εU}
          (volume.restrict (Ioc 0 (k * T))) :=
        (nullMeasurableSet_lt aemeasurable_const hPm).inter
          (nullMeasurableSet_lt hPm aemeasurable_const)
      have hGm : AEStronglyMeasurable (G k) (volume.restrict (Ioc 0 (k * T))) :=
        ((hGcont k).mono hsubset).aestronglyMeasurable measurableSet_Ioc
      have := (hGm.indicator₀ hset).const_mul (-(n₁ / k))
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp only [hBdef, indicator, mem_ofPred_eq]
      split_ifs <;> rfl
    have key := (hasDerivAt_integral_of_dominated_loc_of_lip
      (μ := volume.restrict (Ioc 0 (k * T))) (F := G) (x₀ := k) (s := Metric.ball k (k / 2))
      (bound := fun u => |n₁| / (εL * (k / 2)) * r u) (F' := fun u => -(n₁ / k) * B u) hball
      (Eventually.of_forall fun κ =>
        ((hGcont κ).mono hsubset).aestronglyMeasurable measurableSet_Ioc)
      ((hGint k).mono_set hsubset) hBmeas
      (hmem.mono fun u hu => by
        rw [lipschitzOnWith_iff_norm_sub_le]
        intro x hx y hy
        have hc : 0 ≤ |n₁| / (εL * (k / 2)) * r u := by
          have := hr0 u hu
          positivity
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.coe_nnabs, abs_of_nonneg hc]
        exact hlip u hu x (hhalf x hx) y (hhalf y hy))
      ((hrint.mono_set hsubset).const_mul _)
      ((hmem.and hedge').mono fun u hu => by
        have h := (inv_clamp_hasDerivAt (m := n₁) (hPpos u hu.1) hk hLU hu.2.1 hu.2.2).const_mul
          (r u)
        refine h.congr_deriv ?_
        simp only [hBdef, hGdef]
        split_ifs <;> ring)).2
    simpa only [intervalIntegral.integral_of_le hkT.le] using key
  -- the moving end of the range
  have hend : HasDerivAt (fun κ => ∫ u in (k * T)..(κ * T), G κ u) (T * G k (k * T)) k :=
    moving_end_hasDerivAt hT hk hU hr hrint hGcont hGint (by positivity) hlip
  -- together
  have hsum := hfixed.add hend
  have hUn : ∀ᶠ κ in 𝓝 k, κ * T < U :=
    ((continuous_id.mul continuous_const).tendsto k).eventually_lt_const hU
  have heq : (fun κ => ∫ t in (0 : ℝ)..T,
      κ * r (κ * t) / smdeShelved C n₁ m₁ εL εU (κ * r (κ * t)) (S (κ * t)))
      =ᶠ[𝓝 k] (fun κ => ∫ u in (0 : ℝ)..(k * T), G κ u)
        + fun κ => ∫ u in (k * T)..(κ * T), G κ u := by
    filter_upwards [hUn, lt_mem_nhds hk] with κ hκU hκ
    have hκT : 0 ≤ κ * T := (mul_pos hκ hT).le
    simp only [Pi.add_apply]
    rw [hclock κ hκ hκU.le, intervalIntegral.integral_add_adjacent_intervals
      (hGii κ _ _ le_rfl hU0.le hkT.le hU.le) (hGii κ _ _ hkT.le hU.le hκT hκU.le)]
  refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
  have hmemT : k * T ∈ Ioc 0 U := ⟨hkT, hU.le⟩
  have hbetween : ∫ t in (0 : ℝ)..T, (if εL < smde C n₁ m₁ (k * r (k * t)) (S (k * t)) ∧
        smde C n₁ m₁ (k * r (k * t)) (S (k * t)) < εU
      then k * r (k * t) / smdeShelved C n₁ m₁ εL εU (k * r (k * t)) (S (k * t)) else 0)
      = ∫ u in (0 : ℝ)..(k * T), B u := by
    rw [← hsub k hk hU.le (fun _ u => B u) (fun _ _ => Or.inr trivial)]
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le hT.le] at ht
    have hu : k * t ∈ Ioc 0 U :=
      ⟨mul_pos hk ht.1, (mul_le_mul_of_nonneg_left ht.2 hk.le).trans hU.le⟩
    simp only [hBdef]
    rw [← hsh k hk _ hu, smde_scaled hk (hr0 _ hu).le]
    split_ifs
    · rw [mul_div_assoc]
    · ring
  rw [hbetween, mul_div_assoc k, hsh k hk _ hmemT, intervalIntegral.integral_const_mul]
  field_simp
  ring

/-- **F18b (strain hardening).** `F18` for a creep law `F(σ, e)` with strain hardening. `σ` and `ε`
are the stress and the creep strain of a dwell of length `U`, with or without a primary load, and
`ε₀` is the creep strain carried in. The creep rate `r(u) = F(σ(u), ε₀ + ε(u))` then has all the
properties that `F18` asks for, also when it is infinite at the start. What is left to assume is
that the ductility sits at the edge of a shelf only for a set of instants of measure zero. -/
theorem sh_shelved_damage_hasDerivAt_rate {C n₁ m₁ εL εU ε₀ T U k : ℝ} {F : ℝ → ℝ → ℝ}
    {σ ε : ℝ → ℝ} (hC : 0 < C) (hεL : 0 < εL) (hLU : εL < εU) (hT : 0 < T) (hk : 0 < k)
    (hU : k * T < U) (hF : ∀ s e, 0 < s → ε₀ < e → 0 < F s e)
    (hFc : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Ioi 0 ×ˢ Ioi ε₀))
    (hσ : ContinuousOn σ (Icc 0 U)) (hσ0 : ∀ u ∈ Ioc 0 U, 0 < σ u)
    (hε : ContinuousOn ε (Icc 0 U)) (hε0 : ∀ u ∈ Ioc 0 U, 0 < ε u)
    (hd : ∀ u ∈ Ioo 0 U, HasDerivWithinAt ε (F (σ u) (ε₀ + ε u)) (Ici u) u)
    (hedge : volume {u ∈ Ioc 0 U | smde C n₁ m₁ (k * F (σ u) (ε₀ + ε u)) (σ u) = εL ∨
      smde C n₁ m₁ (k * F (σ u) (ε₀ + ε u)) (σ u) = εU} = 0) :
    HasDerivAt
      (fun k => ∫ t in (0 : ℝ)..T, k * F (σ (k * t)) (ε₀ + ε (k * t)) /
        smdeShelved C n₁ m₁ εL εU (k * F (σ (k * t)) (ε₀ + ε (k * t))) (σ (k * t)))
      ((T * (k * F (σ (k * T)) (ε₀ + ε (k * T)) /
          smdeShelved C n₁ m₁ εL εU (k * F (σ (k * T)) (ε₀ + ε (k * T))) (σ (k * T)))
        - n₁ * ∫ t in (0 : ℝ)..T,
          if εL < smde C n₁ m₁ (k * F (σ (k * t)) (ε₀ + ε (k * t))) (σ (k * t)) ∧
              smde C n₁ m₁ (k * F (σ (k * t)) (ε₀ + ε (k * t))) (σ (k * t)) < εU
          then k * F (σ (k * t)) (ε₀ + ε (k * t)) /
            smdeShelved C n₁ m₁ εL εU (k * F (σ (k * t)) (ε₀ + ε (k * t))) (σ (k * t))
          else 0) / k) k := by
  have hU0 : 0 < U := (mul_pos hk hT).trans hU
  have hr0 : ∀ u ∈ Ioc 0 U, 0 < F (σ u) (ε₀ + ε u) := fun u hu =>
    hF _ _ (hσ0 u hu) (by linarith [hε0 u hu])
  have hr : ContinuousOn (fun u => F (σ u) (ε₀ + ε u)) (Ioc 0 U) :=
    hFc.comp ((hσ.mono Ioc_subset_Icc_self).prodMk
      (continuousOn_const.add (hε.mono Ioc_subset_Icc_self)))
      fun u hu => ⟨hσ0 u hu, show ε₀ < ε₀ + ε u by linarith [hε0 u hu]⟩
  have hint : IntervalIntegrable (fun u => F (σ u) (ε₀ + ε u)) volume 0 U := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hU0.le]
    exact intervalIntegral.integrableOn_deriv_right_of_nonneg hε
      (fun u hu => (hd u hu).mono Ioi_subset_Ici_self)
      fun u hu => (hr0 u (Ioo_subset_Ioc_self hu)).le
  exact shelved_damage_hasDerivAt_rate hC hεL hLU hT hk hU hr hr0 (hσ.mono Ioc_subset_Icc_self)
    hσ0 hint hedge

/-- The relaxation on the creep clock takes every stress at most once. -/
theorem relaxClock_injOn {E n Z σ₀ : ℝ} (hE : 0 < E) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) :
    InjOn (relaxClock E n Z σ₀) (Ici 0) := by
  intro u hu v hv huv
  have hbu := clock_base_pos hE hn hZ hσ₀ (u := u) hu
  have hbv := clock_base_pos hE hn hZ hσ₀ (u := v) hv
  have hexp : 1 / (1 - n) ≠ 0 := (div_neg_of_pos_of_neg one_pos (by linarith)).ne
  have h := (Real.rpow_left_inj hbu.le hbv.le hexp).mp huv
  have hk : (n - 1) * (E / Z) ≠ 0 := by
    have h1 : 0 < n - 1 := by linarith
    positivity
  exact mul_left_cancel₀ hk (by linarith)

/-- **F18a (Norton creep).** For Norton creep and constant shelves the derivative of the damage
per dwell with respect to the creep coefficient is that of `F1`, with the damage accumulated
between the shelves in place of the damage: on a shelf a faster creep rate does not raise the
ductility. `n·n₁ ≠ m₁` says that the ductility changes as the stress relaxes. -/
theorem nortonSmdeShelvedDamage_hasDerivAt_A {E A n Z σ₀ T C n₁ m₁ εL εU : ℝ}
    (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hZ : 0 < Z) (hσ₀ : 0 < σ₀) (hT : 0 < T)
    (hC : 0 < C) (hεL : 0 < εL) (hLU : εL < εU) (hne : n * n₁ ≠ m₁) :
    HasDerivAt
      (fun A' => dwellDamage (smdeShelved C n₁ m₁ εL εU) (norton A' n)
        (nortonRelax E A' n Z σ₀) T)
      ((T * damageRate (smdeShelved C n₁ m₁ εL εU) (norton A n) (nortonRelax E A n Z σ₀ T)
        - n₁ * ∫ t in (0 : ℝ)..T,
          if εL < smde C n₁ m₁ (norton A n (nortonRelax E A n Z σ₀ t)) (nortonRelax E A n Z σ₀ t) ∧
              smde C n₁ m₁ (norton A n (nortonRelax E A n Z σ₀ t)) (nortonRelax E A n Z σ₀ t) < εU
          then damageRate (smdeShelved C n₁ m₁ εL εU) (norton A n) (nortonRelax E A n Z σ₀ t)
          else 0) / A) A := by
  set S := relaxClock E n Z σ₀ with hSdef
  have hU0 : 0 < A * T + 1 := by positivity
  have hSpos : ∀ u ∈ Ici (0 : ℝ), 0 < S u := fun u hu => relaxClock_pos hE hn hZ hσ₀ hu
  have hScont : ContinuousOn S (Ici 0) := by
    intro u hu
    have hb := clock_base_pos hE hn hZ hσ₀ (u := u) hu
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.rpow_const (by fun_prop) (Or.inl hb.ne')
  have hsub : Ioc 0 (A * T + 1) ⊆ Ici (0 : ℝ) := fun u hu => hu.1.le
  have hrc : ContinuousOn (fun u => S u ^ n) (Ici 0) :=
    hScont.rpow_const fun u hu => Or.inl (hSpos u hu).ne'
  have hsm : ∀ a s : ℝ, 0 < a → 0 < s →
      smde C n₁ m₁ (a * s ^ n) s = C * a ^ n₁ * s ^ (n * n₁ - m₁) := by
    intro a s ha hs
    unfold smde
    rw [Real.mul_rpow ha.le (Real.rpow_pos_of_pos hs n).le, ← Real.rpow_mul hs.le,
      show n * n₁ - m₁ = n * n₁ + -m₁ by ring, Real.rpow_add hs]
    ring
  -- each shelf edge is met at one instant at most
  have hone : ∀ e : ℝ,
      {u ∈ Ioc 0 (A * T + 1) | smde C n₁ m₁ (A * S u ^ n) (S u) = e}.Subsingleton := by
    intro e u hu v hv
    have hu0 := hsub hu.1
    have hv0 := hsub hv.1
    have h := hu.2.trans hv.2.symm
    rw [hsm A _ hA (hSpos u hu0), hsm A _ hA (hSpos v hv0)] at h
    have hc : C * A ^ n₁ ≠ 0 := (mul_pos hC (Real.rpow_pos_of_pos hA _)).ne'
    exact relaxClock_injOn hE hn hZ hσ₀ hu0 hv0
      ((Real.rpow_left_inj (hSpos u hu0).le (hSpos v hv0).le (sub_ne_zero.mpr hne)).mp
        (mul_left_cancel₀ hc h))
  have hedge : volume {u ∈ Ioc 0 (A * T + 1) | smde C n₁ m₁ (A * S u ^ n) (S u) = εL ∨
      smde C n₁ m₁ (A * S u ^ n) (S u) = εU} = 0 := by
    refine measure_mono_null (t := {u ∈ Ioc 0 (A * T + 1) | smde C n₁ m₁ (A * S u ^ n) (S u) = εL}
      ∪ {u ∈ Ioc 0 (A * T + 1) | smde C n₁ m₁ (A * S u ^ n) (S u) = εU}) ?_ ?_
    · rintro u ⟨hu, h | h⟩
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
    · exact measure_union_null ((hone εL).measure_zero _) ((hone εU).measure_zero _)
  have key := shelved_damage_hasDerivAt_rate (n₁ := n₁) (m₁ := m₁) (r := fun u => S u ^ n) (S := S)
    hC hεL hLU hT hA (show A * T < A * T + 1 by linarith) (hrc.mono hsub)
    (fun u hu => Real.rpow_pos_of_pos (hSpos u (hsub hu)) n) (hScont.mono hsub)
    (fun u hu => hSpos u (hsub hu))
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hU0.le]
      exact hrc.mono fun u hu => hu.1) hedge
  have hN : ∀ a t : ℝ, 0 < a → 0 ≤ t →
      norton a n (nortonRelax E a n Z σ₀ t) = a * S (a * t) ^ n := by
    intro a t ha ht
    rw [nortonRelax_eq_clock, norton_of_nonneg (hSpos (a * t) (mul_nonneg ha.le ht)).le]
  refine (key.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hA] with a ha
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hT.le] at ht
    simp only [damageRate]
    rw [hN a t ha ht.1, nortonRelax_eq_clock]
  · have hI : ∀ t ∈ uIcc 0 T, (if εL < smde C n₁ m₁ (A * S (A * t) ^ n) (S (A * t)) ∧
          smde C n₁ m₁ (A * S (A * t) ^ n) (S (A * t)) < εU
        then A * S (A * t) ^ n / smdeShelved C n₁ m₁ εL εU (A * S (A * t) ^ n) (S (A * t)) else 0)
        = if εL < smde C n₁ m₁ (norton A n (nortonRelax E A n Z σ₀ t)) (nortonRelax E A n Z σ₀ t) ∧
            smde C n₁ m₁ (norton A n (nortonRelax E A n Z σ₀ t)) (nortonRelax E A n Z σ₀ t) < εU
          then damageRate (smdeShelved C n₁ m₁ εL εU) (norton A n) (nortonRelax E A n Z σ₀ t)
          else 0 := by
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      simp only [damageRate]
      rw [hN A t hA ht.1, nortonRelax_eq_clock]
    simp only [damageRate] at hI ⊢
    rw [intervalIntegral.integral_congr hI, hN A T hA hT.le, nortonRelax_eq_clock]

end Part1
