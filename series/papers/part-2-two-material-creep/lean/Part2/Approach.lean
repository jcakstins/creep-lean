module

public import Part2.TwoBar

/-!
# Two bars, continued: the approach to the steady state, the allowance, and no load

| Part | Content |
|---|---|
| R | the comparison principle of Part 1, restated because every proof rests on it |
| S | the allowance `Z·(σ₂(0) − s*)/E₂`: a bound for both bars, and what it does to a time |
| N | Norton creep: strengths, the time constant of the redistribution, damage without load |
| L | the factor by which a layer lowers the creep rate, and the allowance of a thin layer |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Part2

open Part1

/-- **R0 (comparison principle).** Statement `O1` of Part 1. Let `u` and `v` be continuous on
`[a, b]` with right derivatives on `[a, b)`. If `u(a) ≤ v(a)`, and `u' ≤ v'` at every instant at
which `u > v`, then `u ≤ v` on `[a, b]`. -/
theorem comparison_principle {u v u' v' : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu' : ∀ t ∈ Ico a b, HasDerivWithinAt u (u' t) (Ici t) t)
    (hv : ContinuousOn v (Icc a b)) (hv' : ∀ t ∈ Ico a b, HasDerivWithinAt v (v' t) (Ici t) t)
    (h0 : u a ≤ v a) (hcross : ∀ t ∈ Ico a b, v t < u t → u' t ≤ v' t) :
    ∀ t ∈ Icc a b, u t ≤ v t :=
  comparison hu hu' hv hv' h0 hcross

/-! ## Part S — the allowance -/

section

variable {E₁ E₂ φ₁ φ₂ P m T sstar : ℝ} {f₁ f₂ σ₁ σ₂ c₁ c₂ : ℝ → ℝ}

/-- **S2a (one allowance for both bars).** Under the conditions of `S2` neither creep strain is
further from the steady-state line than `a* = Z·(σ₂(0) − s*)/E₂`, at any instant. -/
theorem twoBar_allowance (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : sstar ≤ startStress E₁ E₂ φ₁ φ₂ P m)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂) :
    ∀ t ∈ Icc 0 T,
      |c₁ t - f₂ sstar * t| ≤
          followUp E₁ E₂ φ₁ φ₂ / E₂ * (startStress E₁ E₂ φ₁ φ₂ P m - sstar) ∧
        |c₂ t - f₂ sstar * t| ≤
          followUp E₁ E₂ φ₁ φ₂ / E₂ * (startStress E₁ E₂ φ₁ φ₂ P m - sstar) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨h1, h2, h3, h4⟩ :=
    twoBar_creepStrain_bounds hE₁ hE₂ hφ₁ hφ₂ hf₁ hf₂ hss hstart h t ht
  have hb := (twoBar_bounds hE₁ hE₂ hφ₁ hφ₂ hT hf₁ hf₂ hss hstart h).1 t ht
  have hZ : 0 < followUp E₁ E₂ φ₁ φ₂ / E₂ := div_pos (followUp_pos hE₁ hE₂ hφ₁ hφ₂) hE₂
  have hle := mul_le_mul_of_nonneg_left
    (sub_le_sub_left hb.1 (startStress E₁ E₂ φ₁ φ₂ P m)) hZ.le
  have hge := mul_nonneg hZ.le (sub_nonneg.mpr hstart)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **S2b (what the allowance does to a time).** Under the conditions of `S2` let the bar that
sheds stress reach the creep strain `e > 0` at the instant `t`. The steady-state calculation gives
the time `e/ε̇*`. The true time is not longer, and it is at least `1 − a*/e` of that time. `S2c` is
the same for the bar that gains stress. -/
theorem twoBar_time_to_strain (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (hss : redistLaw φ₁ φ₂ f₁ f₂ P sstar = 0) (hstart : sstar ≤ startStress E₁ E₂ φ₁ φ₂ P m)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ f₁ f₂ P m T σ₁ σ₂ c₁ c₂)
    {t e : ℝ} (ht : t ∈ Icc 0 T) (he : 0 < e) (hreach : c₂ t = e) :
    1 - followUp E₁ E₂ φ₁ φ₂ / E₂ * (startStress E₁ E₂ φ₁ φ₂ P m - sstar) / e ≤
        t / (e / f₂ sstar) ∧
      t / (e / f₂ sstar) ≤ 1 := by
  have h1 := (twoBar_creepStrain_bounds hE₁ hE₂ hφ₁ hφ₂ hf₁ hf₂ hss hstart h t ht).1
  have h2 := (abs_le.mp (twoBar_allowance hE₁ hE₂ hφ₁ hφ₂ hf₁ hf₂ hss hstart h t ht).2).2
  rw [hreach] at h1 h2
  rw [div_div_eq_mul_div, le_div_iff₀ he, div_le_one he, sub_mul, div_mul_cancel₀ _ he.ne']
  constructor <;> linarith

end

/-! ## Part N — Norton creep, continued -/

/-- `A^(−1/n)`, the creep strength of a bar: the stress at which it creeps at unit rate. -/
theorem strength_ratio {A₁ A₂ n : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    A₂ ^ (-(1 / n)) / A₁ ^ (-(1 / n)) = (A₁ / A₂) ^ (1 / n) := by
  rw [← Real.div_rpow hA₂.le hA₁.le, Real.rpow_neg (div_pos hA₂ hA₁).le,
    ← Real.inv_rpow (div_pos hA₂ hA₁).le, inv_div]

/-- **N6 (steady state in creep strengths).** With the creep strengths `κᵢ = Aᵢ^(−1/n)` and their
ratio `ρ = κ₂/κ₁`, the steady state of `N1` is `s₁ = P/(φ₁ + φ₂·ρ)` and `s₂ = ρ·s₁`. -/
theorem nortonSteady_strength {φ₁ φ₂ A₁ A₂ n P : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂)
    (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    partnerStress φ₁ φ₂ P (nortonSteady φ₁ φ₂ A₁ A₂ n P) =
        P / (φ₁ + φ₂ * (A₂ ^ (-(1 / n)) / A₁ ^ (-(1 / n)))) ∧
      nortonSteady φ₁ φ₂ A₁ A₂ n P = A₂ ^ (-(1 / n)) / A₁ ^ (-(1 / n)) *
        partnerStress φ₁ φ₂ P (nortonSteady φ₁ φ₂ A₁ A₂ n P) := by
  have hinv : (A₂ / A₁) ^ (1 / n) = ((A₁ / A₂) ^ (1 / n))⁻¹ := by
    rw [← Real.inv_rpow (div_pos hA₁ hA₂).le, inv_div]
  have hρ : 0 < (A₁ / A₂) ^ (1 / n) := Real.rpow_pos_of_pos (div_pos hA₁ hA₂) _
  rw [strength_ratio hA₁ hA₂, nortonSteady_partner hφ₁ hφ₂ hA₁ hA₂]
  refine ⟨rfl, ?_⟩
  unfold nortonSteady
  rw [hinv]
  field_simp

/-- **Rate of decay of a relaxation.** Let `σ' = −k·F(σ)` for all time, with `F` non-decreasing,
`F s = 0` and slope `F' > 0` at `s`, and let `σ` fall from above `s` towards `s`. Then
`−ln(σ(t) − s)/t → k·F'`: the distance to `s` falls as `e^(−k·F'·t)`. -/
theorem decay_rate {F σ : ℝ → ℝ} {k F' s : ℝ} (hk : 0 < k) (hF' : 0 < F') (hF : Monotone F)
    (hFs : F s = 0) (hd : HasDerivAt F F' s) (h0 : s < σ 0) (hge : ∀ t, 0 ≤ t → s ≤ σ t)
    (hle : ∀ t, 0 ≤ t → σ t ≤ σ 0) (hlim : Tendsto σ atTop (𝓝 s))
    (hc : ∀ T, ContinuousOn σ (Icc 0 T))
    (hσ : ∀ t, 0 ≤ t → HasDerivWithinAt σ (-k * F (σ t)) (Ici t) t) :
    Tendsto (fun t => -Real.log (σ t - s) / t) atTop (𝓝 (k * F')) := by
  -- near `s` the law lies between two lines
  have hslope : ∀ η > 0, ∃ δ > 0, ∀ x, s ≤ x → x ≤ s + δ →
      (F' - η) * (x - s) ≤ F x ∧ F x ≤ (F' + η) * (x - s) := by
    intro η hη
    have h1 := hasDerivAt_iff_isLittleO.mp hd
    have h2 := h1.def hη
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.mp h2
    refine ⟨δ / 2, by positivity, fun x hx hxδ => ?_⟩
    have h4 := h3 (y := x) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rw [hFs, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hx), abs_le] at h4
    constructor <;> nlinarith [h4.1, h4.2]
  -- exponential bounds from any instant on
  have hexp : ∀ (C K a t : ℝ), HasDerivAt (fun t => s + C * Real.exp (-(k * K) * (t - a)))
      (-k * (K * (C * Real.exp (-(k * K) * (t - a))))) t := by
    intro C K a t
    have h1 : HasDerivAt (fun t => -(k * K) * (t - a)) (-(k * K)) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul (-(k * K))
    exact ((h1.exp.const_mul C).const_add s).congr_deriv (by ring)
  have lower : ∀ K, 0 ≤ K → ∀ a, 0 ≤ a → (∀ t, a ≤ t → F (σ t) ≤ K * (σ t - s)) → ∀ t, a ≤ t →
      s + (σ a - s) * Real.exp (-(k * K) * (t - a)) ≤ σ t := by
    intro K hK a ha hb t hat
    refine comparison (a := a) (b := t)
      (fun x _ => (hexp (σ a - s) K a x).continuousAt.continuousWithinAt)
      (fun x _ => (hexp (σ a - s) K a x).hasDerivWithinAt)
      ((hc t).mono (Icc_subset_Icc_left ha)) (fun x hx => hσ x (ha.trans hx.1)) (by simp) ?_
      t ⟨hat, le_rfl⟩
    intro x hx hlt
    have h1 := hb x hx.1
    have h2 : K * (σ x - s) ≤ K * ((σ a - s) * Real.exp (-(k * K) * (x - a))) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hk.le]
  have upper : ∀ K, 0 ≤ K → ∀ a, 0 ≤ a → (∀ t, a ≤ t → K * (σ t - s) ≤ F (σ t)) → ∀ t, a ≤ t →
      σ t ≤ s + (σ a - s) * Real.exp (-(k * K) * (t - a)) := by
    intro K hK a ha hb t hat
    refine comparison (a := a) (b := t) ((hc t).mono (Icc_subset_Icc_left ha))
      (fun x hx => hσ x (ha.trans hx.1))
      (fun x _ => (hexp (σ a - s) K a x).continuousAt.continuousWithinAt)
      (fun x _ => (hexp (σ a - s) K a x).hasDerivWithinAt) (by simp) ?_ t ⟨hat, le_rfl⟩
    intro x hx hlt
    have h1 := hb x hx.1
    have h2 : K * ((σ a - s) * Real.exp (-(k * K) * (x - a))) ≤ K * (σ x - s) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) hk.le]
  -- `σ` never reaches `s`
  have hpos : ∀ t, 0 ≤ t → 0 < σ t - s := by
    intro t ht
    obtain ⟨δ, hδ, hl⟩ := hslope 1 one_pos
    have hF0 : 0 ≤ F (σ 0) := by
      have := hF h0.le
      rwa [hFs] at this
    set K := F' + 1 + F (σ 0) / δ with hK
    have hq : 0 ≤ F (σ 0) / δ := by positivity
    have h1 := lower K (by positivity) 0 le_rfl (fun x hx => ?_) t ht
    · have := mul_pos (sub_pos.mpr h0) (Real.exp_pos (-(k * K) * (t - 0)))
      linarith
    · have hx0 := sub_nonneg.mpr (hge x hx)
      rcases le_total (σ x) (s + δ) with h2 | h2
      · have := (hl _ (hge x hx) h2).2
        have := mul_nonneg hq hx0
        rw [hK]
        nlinarith
      · have h3 : F (σ x) ≤ F (σ 0) := hF (hle x hx)
        have h4 : F (σ 0) ≤ F (σ 0) / δ * (σ x - s) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left (by linarith) hF0
        have := mul_nonneg (by linarith : 0 ≤ F' + 1) hx0
        rw [hK]
        nlinarith
  have hline : ∀ C D : ℝ, Tendsto (fun t : ℝ => (C + D * t) / t) atTop (𝓝 D) := by
    intro C D
    have h1 : Tendsto (fun t : ℝ => C / t + D) atTop (𝓝 (0 + D)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add_const D
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    field_simp
  have hlog : ∀ K a t, 0 < σ a - s →
      -Real.log ((σ a - s) * Real.exp (-(k * K) * (t - a))) =
        (-Real.log (σ a - s) - k * K * a) + k * K * t := by
    intro K a t ha
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  -- from some instant on, `σ` is within `δ` of `s`
  have hlate : ∀ δ > 0, ∃ a, 0 ≤ a ∧ ∀ t, a ≤ t → σ t ≤ s + δ := by
    intro δ hδ
    obtain ⟨a, ha⟩ := eventually_atTop.mp
      (hlim.eventually (Iic_mem_nhds (lt_add_of_pos_right s hδ)))
    exact ⟨max a 0, le_max_right _ _, fun t ht => ha t ((le_max_left _ _).trans ht)⟩
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · set η := min (F' / 2) ((F' - b / k) / 2) with hη
    have hbk : b / k < F' := by rw [div_lt_iff₀ hk]; linarith
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ F' / 2 := min_le_left _ _
    have hη2 : η ≤ (F' - b / k) / 2 := min_le_right _ _
    obtain ⟨δ, hδ, hl⟩ := hslope η hη0
    obtain ⟨a, ha0, ha⟩ := hlate δ hδ
    have hlt : b < k * (F' - η) := by
      have : b / k < F' - η := by linarith
      rw [div_lt_iff₀ hk] at this
      linarith
    filter_upwards [(hline (-Real.log (σ a - s) - k * (F' - η) * a) (k * (F' - η))).eventually
      (lt_mem_nhds hlt), eventually_ge_atTop a, eventually_gt_atTop 0] with t h1 h2 h3
    refine h1.trans_le ?_
    rw [← hlog _ _ _ (hpos a ha0)]
    refine div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (hpos t h3.le) ?_)) h3.le
    have := upper (F' - η) (by linarith) a ha0
      (fun x hx => (hl _ (hge x (ha0.trans hx)) (ha x hx)).1) t h2
    linarith
  · set η := (b / k - F') / 2 with hη
    have hbk : F' < b / k := by rw [lt_div_iff₀ hk]; linarith
    have hη0 : 0 < η := by rw [hη]; linarith
    obtain ⟨δ, hδ, hl⟩ := hslope η hη0
    obtain ⟨a, ha0, ha⟩ := hlate δ hδ
    have hlt : k * (F' + η) < b := by
      have : F' + η < b / k := by rw [hη]; linarith
      rw [lt_div_iff₀ hk] at this
      linarith
    filter_upwards [(hline (-Real.log (σ a - s) - k * (F' + η) * a) (k * (F' + η))).eventually
      (gt_mem_nhds hlt), eventually_ge_atTop a, eventually_gt_atTop 0] with t h1 h2 h3
    refine lt_of_le_of_lt ?_ h1
    rw [← hlog _ _ _ (hpos a ha0)]
    refine div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log
      (mul_pos (hpos a ha0) (Real.exp_pos _)) ?_)) h3.le
    have := lower (F' + η) (by linarith) a ha0
      (fun x hx => (hl _ (hge x (ha0.trans hx)) (ha x hx)).2) t h2
    linarith

/-- **Time constant of the redistribution** for Norton creep with the steady stresses `s₁`, `s₂`
and the steady rate `r`: `r·τ = (φ₁/E₂ + φ₂/E₁)·s₁·s₂/(n·P)`. -/
noncomputable def timeConstant (E₁ E₂ φ₁ φ₂ n P s₁ s₂ r : ℝ) : ℝ :=
  (φ₁ / E₂ + φ₂ / E₁) * s₁ * s₂ / (n * P * r)

/-- **N7 (slope of the redistribution law).** At the steady state `s₁`, `s₂` of Norton creep with
a common exponent, where both bars creep at the rate `r`, the redistribution law has the slope
`n·r·P/(φ₁·s₁·s₂)`. -/
theorem redistLaw_norton_slope {φ₁ φ₂ A₁ A₂ n P s₁ s₂ r : ℝ} (hφ₁ : 0 < φ₁) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (hpart : partnerStress φ₁ φ₂ P s₂ = s₁) (hr₁ : norton A₁ n s₁ = r)
    (hr₂ : norton A₂ n s₂ = r) :
    HasDerivAt (redistLaw φ₁ φ₂ (norton A₁ n) (norton A₂ n) P) (n * r * P / (φ₁ * s₁ * s₂))
      s₂ := by
  have hnorton : ∀ A s, 0 < s → HasDerivAt (norton A n) (n * norton A n s / s) s := by
    intro A s hs
    have h1 : HasDerivAt (fun x => A * x ^ n) (A * (n * s ^ (n - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul A
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hs] with x hx
      exact norton_of_nonneg hx.le
    · rw [norton_of_nonneg hs.le, Real.rpow_sub_one hs.ne']
      ring
  have hp : HasDerivAt (partnerStress φ₁ φ₂ P) (-(φ₂ / φ₁)) s₂ := by
    have h1 := (((hasDerivAt_id s₂).const_mul φ₂).const_sub P).div_const φ₁
    exact h1.congr_deriv (by ring)
  have h1 := hnorton A₁ s₁ hs₁
  rw [← hpart] at h1
  have h2 := (hnorton A₂ s₂ hs₂).sub (h1.comp s₂ hp)
  refine h2.congr_deriv ?_
  have hP : P = φ₁ * s₁ + φ₂ * s₂ := by
    rw [← hpart]
    unfold partnerStress
    field_simp
    ring
  rw [hpart, hr₁, hr₂, hP]
  field_simp
  ring

/-- **N8 (time constant).** Let both bars creep by Norton's law with one exponent under a tensile
load, for all time, and let bar 2 start above its steady-state stress `s₂`. Then
`−ln(σ₂(t) − s₂)/t → 1/τ`, that is, the stress approaches the steady state as `e^(−t/τ)`, with

    ε̇*·τ = (φ₁/E₂ + φ₂/E₁)·s₁·s₂/(n·P).

`N8a` is the same for a start on either side. -/
theorem twoBar_norton_timeConstant {E₁ E₂ φ₁ φ₂ A₁ A₂ n P m : ℝ} {σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hn : 0 < n) (hP : 0 < P)
    (hstart : nortonSteady φ₁ φ₂ A₁ A₂ n P < startStress E₁ E₂ φ₁ φ₂ P m)
    (h : ∀ T, IsTwoBar E₁ E₂ φ₁ φ₂ (norton A₁ n) (norton A₂ n) P m T σ₁ σ₂ c₁ c₂) :
    Tendsto (fun t => -Real.log (σ₂ t - nortonSteady φ₁ φ₂ A₁ A₂ n P) / t) atTop
      (𝓝 (1 / timeConstant E₁ E₂ φ₁ φ₂ n P
        (partnerStress φ₁ φ₂ P (nortonSteady φ₁ φ₂ A₁ A₂ n P)) (nortonSteady φ₁ φ₂ A₁ A₂ n P)
        (norton A₂ n (nortonSteady φ₁ φ₂ A₁ A₂ n P)))) := by
  have hm₁ := (norton_properties hA₁.le hn).1
  have hm₂ := (norton_properties hA₂.le hn).1
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  have hss := nortonSteady_isSteady hφ₁ hφ₂ hA₁ hA₂ hn hP.le
  have hs₂ : 0 < nortonSteady φ₁ φ₂ A₁ A₂ n P := by
    unfold nortonSteady
    have := Real.rpow_pos_of_pos (div_pos hA₂ hA₁) (1 / n)
    positivity
  have hs₁ : 0 < partnerStress φ₁ φ₂ P (nortonSteady φ₁ φ₂ A₁ A₂ n P) := by
    rw [nortonSteady_partner hφ₁ hφ₂ hA₁ hA₂]
    have := Real.rpow_pos_of_pos (div_pos hA₁ hA₂) (1 / n)
    positivity
  have hstrict : StrictMono (norton A₂ n) := norton_strictMono hA₂ hn
  have hlim := twoBar_tendsto hE₁ hE₂ hφ₁ hφ₂ hm₁ hstrict hss hstart.le h
  set s₂ := nortonSteady φ₁ φ₂ A₁ A₂ n P
  set s₁ := partnerStress φ₁ φ₂ P s₂ with hs₁def
  have hr : 0 < norton A₂ n s₂ := by
    rw [norton_of_nonneg hs₂.le]
    exact mul_pos hA₂ (Real.rpow_pos_of_pos hs₂ n)
  have hr₁ : norton A₁ n s₁ = norton A₂ n s₂ := by
    unfold redistLaw at hss
    linarith
  have hslope := redistLaw_norton_slope (A₁ := A₁) (A₂ := A₂) (n := n) hφ₁ hs₁ hs₂ rfl hr₁ rfl
  have hdw := fun T (hT : 0 ≤ T) => twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT (h T)
  have hbd := fun T (hT : 0 ≤ T) =>
    (twoBar_bounds hE₁ hE₂ hφ₁ hφ₂ hT hm₁ hm₂ hss hstart.le (h T)).1
  have h0 : σ₂ 0 = startStress E₁ E₂ φ₁ φ₂ P m := (hdw 0 le_rfl).init
  have key := decay_rate (div_pos hE₂ hZ) (by positivity)
    (redistLaw_monotone (P := P) hφ₁ hφ₂ hm₁ hm₂) hss hslope (h0 ▸ hstart)
    (fun t ht => (hbd t ht t ⟨ht, le_rfl⟩).1)
    (fun t ht => h0 ▸ (hbd t ht t ⟨ht, le_rfl⟩).2) hlim
    (fun T => by
      rcases le_or_gt 0 T with hT | hT
      · exact (hdw T hT).cont
      · rw [Icc_eq_empty (not_le.mpr hT)]
        exact continuousOn_empty _)
    (fun t ht => (hdw (t + 1) (by linarith)).deriv t ⟨ht, by linarith⟩)
  convert key using 2
  unfold timeConstant followUp
  field_simp

/-- **N8a (time constant, a start on either side).** As `N8`, for any start that is not the steady
state: `−ln|σ₂(t) − s₂|/t → 1/τ`. When bar 2 starts below, bar 1 starts above its own steady
state, and `τ` is symmetric in the two bars. -/
theorem twoBar_norton_timeConstant_abs {E₁ E₂ φ₁ φ₂ A₁ A₂ n P m : ℝ} {σ₁ σ₂ c₁ c₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (hn : 0 < n) (hP : 0 < P)
    (hstart : nortonSteady φ₁ φ₂ A₁ A₂ n P ≠ startStress E₁ E₂ φ₁ φ₂ P m)
    (h : ∀ T, IsTwoBar E₁ E₂ φ₁ φ₂ (norton A₁ n) (norton A₂ n) P m T σ₁ σ₂ c₁ c₂) :
    Tendsto (fun t => -Real.log |σ₂ t - nortonSteady φ₁ φ₂ A₁ A₂ n P| / t) atTop
      (𝓝 (1 / timeConstant E₁ E₂ φ₁ φ₂ n P
        (partnerStress φ₁ φ₂ P (nortonSteady φ₁ φ₂ A₁ A₂ n P)) (nortonSteady φ₁ φ₂ A₁ A₂ n P)
        (norton A₂ n (nortonSteady φ₁ φ₂ A₁ A₂ n P)))) := by
  simp_rw [Real.log_abs]
  rcases lt_or_gt_of_ne hstart with hlt | hgt
  · exact twoBar_norton_timeConstant hE₁ hE₂ hφ₁ hφ₂ hA₁ hA₂ hn hP hlt h
  set s₂ := nortonSteady φ₁ φ₂ A₁ A₂ n P with hs₂
  set s₁ := partnerStress φ₁ φ₂ P s₂ with hs₁
  -- the same structure with the labels exchanged
  have hswap₁ : nortonSteady φ₂ φ₁ A₂ A₁ n P = s₁ := by
    rw [hs₁, hs₂, nortonSteady_partner hφ₁ hφ₂ hA₁ hA₂]
    unfold nortonSteady
    ring
  have hswap₂ : partnerStress φ₂ φ₁ P s₁ = s₂ := by
    rw [hs₁]
    unfold partnerStress
    field_simp
    ring
  have hrate : norton A₁ n s₁ = norton A₂ n s₂ := by
    have := nortonSteady_isSteady hφ₁ hφ₂ hA₁ hA₂ hn hP.le
    unfold redistLaw at this
    linarith
  have hstress : ∀ t, 0 ≤ t → σ₁ t - s₁ = -(φ₂ / φ₁) * (σ₂ t - s₂) := by
    intro t ht
    rw [(h t).stress₁ hφ₁ t ⟨ht, le_rfl⟩, hs₁]
    unfold partnerStress
    field_simp
    ring
  have h0₂ : σ₂ 0 = startStress E₁ E₂ φ₁ φ₂ P m :=
    (twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ le_rfl (h 0)).init
  have h0₁ : σ₁ 0 = startStress E₂ E₁ φ₂ φ₁ P (-m) :=
    (twoBar_isDwell hE₂ hE₁ hφ₂ hφ₁ le_rfl (h 0).symm).init
  have hstart' : nortonSteady φ₂ φ₁ A₂ A₁ n P < startStress E₂ E₁ φ₂ φ₁ P (-m) := by
    rw [hswap₁, ← h0₁, ← sub_pos, hstress 0 le_rfl, h0₂]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos hφ₂ hφ₁)) (sub_neg.mpr hgt)
  have key := twoBar_norton_timeConstant hE₂ hE₁ hφ₂ hφ₁ hA₂ hA₁ hn hP hstart' fun T => (h T).symm
  rw [hswap₁, hswap₂, hrate] at key
  have hsymm : timeConstant E₂ E₁ φ₂ φ₁ n P s₂ s₁ (norton A₂ n s₂) =
      timeConstant E₁ E₂ φ₁ φ₂ n P s₁ s₂ (norton A₂ n s₂) := by
    unfold timeConstant
    ring
  rw [hsymm] at key
  -- the two logarithms differ by a constant at most
  have hdiff : Tendsto (fun t => -Real.log (σ₂ t - s₂) / t - -Real.log (σ₁ t - s₁) / t) atTop
      (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ => |Real.log (φ₂ / φ₁)| / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg ht.le]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [hstress t ht.le]
    rcases eq_or_ne (σ₂ t - s₂) 0 with hz | hz
    · simp [hz]
    · rw [neg_mul, Real.log_neg_eq_log, Real.log_mul (div_pos hφ₂ hφ₁).ne' hz]
      ring_nf
      rfl
  have := hdiff.add key
  simpa using this

/-- **N8b (time constant of a thin layer).** Let the share `x` of bar 2 tend to zero, with the
share `1 − x` for the bulk, and let the steady-state stress of bar 2 be `ρ` times that of the
bulk. Then the steady creep strain `ε̇*·τ` of one time constant tends to `ρ·P/(n·E₂)`: one `n`-th
of the elastic strain of the layer at its steady-state stress `ρ·P`. -/
theorem thin_layer_timeConstant {E₁ E₂ P ρ n r : ℝ} (hP : P ≠ 0) (hr : r ≠ 0) :
    Tendsto (fun x => r * timeConstant E₁ E₂ (1 - x) x n P (P / (1 - x + x * ρ))
      (ρ * (P / (1 - x + x * ρ))) r) (𝓝 0) (𝓝 (ρ * P / (n * E₂))) := by
  have hc : ContinuousAt (fun x => ((1 - x) / E₂ + x / E₁) * (P / (1 - x + x * ρ)) *
      (ρ * (P / (1 - x + x * ρ))) / (n * P)) 0 := by
    have hd : ContinuousAt (fun x : ℝ => P / (1 - x + x * ρ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    fun_prop
  have h := hc.tendsto
  have h1 : ((1 - 0) / E₂ + 0 / E₁) * (P / (1 - 0 + 0 * ρ)) * (ρ * (P / (1 - 0 + 0 * ρ))) /
      (n * P) = ρ * P / (n * E₂) := by
    rcases eq_or_ne E₂ 0 with h2 | h2
    · simp [h2]
    rcases eq_or_ne n 0 with h3 | h3
    · simp [h3]
    field_simp
    ring
  rw [h1] at h
  refine h.congr fun x => ?_
  unfold timeConstant
  field_simp

/-- **N9 (no load: the damage of bar 2 falls as the partner creeps faster).** Under the
conditions of `N5` let the exponents satisfy `n·(1 − n₁) + m₁ > 0`, so that the damage rate rises
with stress. Of two structures that differ only in the creep coefficient of bar 1, the one with
the larger coefficient has the smaller damage in bar 2: its stress in bar 2 is the lower one at
every instant after the start. -/
theorem twoBar_zero_load_damage_strictAnti {E₁ E₂ φ₁ φ₂ A₁ B₁ A₂ n m T C n₁ m₁ : ℝ}
    {σ₁ σ₂ c₁ c₂ τ₁ τ₂ d₁ d₂ : ℝ → ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hA₁ : 0 ≤ A₁) (hAB : A₁ < B₁)
    (hA₂ : 0 < A₂) (hn : 1 < n) (hC : 0 < C) (hp : 0 < n * (1 - n₁) + m₁) (hT : 0 < T)
    (hstart : 0 < startStress E₁ E₂ φ₁ φ₂ 0 m)
    (h : IsTwoBar E₁ E₂ φ₁ φ₂ (norton A₁ n) (norton A₂ n) 0 m T σ₁ σ₂ c₁ c₂)
    (h' : IsTwoBar E₁ E₂ φ₁ φ₂ (norton B₁ n) (norton A₂ n) 0 m T τ₁ τ₂ d₁ d₂) :
    dwellDamage (smde C n₁ m₁) (norton A₂ n) τ₂ T <
      dwellDamage (smde C n₁ m₁) (norton A₂ n) σ₂ T := by
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  have hw : 0 < (φ₂ / φ₁) ^ n := Real.rpow_pos_of_pos (div_pos hφ₂ hφ₁) n
  have hB₁ : 0 ≤ B₁ := hA₁.trans hAB.le
  have hAe : 0 < A₂ + A₁ * (φ₂ / φ₁) ^ n := by positivity
  have hBe : 0 < A₂ + B₁ * (φ₂ / φ₁) ^ n := by positivity
  have hlt : A₂ + A₁ * (φ₂ / φ₁) ^ n < A₂ + B₁ * (φ₂ / φ₁) ^ n := by nlinarith
  have eσ := twoBar_zero_load_eq_nortonRelax hE₁ hE₂ hφ₁ hφ₂ hA₁ hA₂ hn hstart h
  have eτ := twoBar_zero_load_eq_nortonRelax hE₁ hE₂ hφ₁ hφ₂ hB₁ hA₂ hn hstart h'
  have pσ : ∀ t ∈ Icc 0 T, 0 < σ₂ t := fun t ht => by
    rw [eσ ht]
    exact nortonRelax_pos hE₂ hAe hn hZ hstart ht.1
  have pτ : ∀ t ∈ Icc 0 T, 0 < τ₂ t := fun t ht => by
    rw [eτ ht]
    exact nortonRelax_pos hE₂ hBe hn hZ hstart ht.1
  have hord : ∀ t ∈ Ioc 0 T, τ₂ t < σ₂ t := fun t ht => by
    rw [eσ (Ioc_subset_Icc_self ht), eτ (Ioc_subset_Icc_self ht)]
    exact nortonRelax_strictAnti_A hE₂ hn hZ hstart ht.1 hAe hBe hlt
  have hcoef : 0 < A₂ / (C * A₂ ^ n₁) :=
    div_pos hA₂ (mul_pos hC (Real.rpow_pos_of_pos hA₂ _))
  have hcσ := (twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT.le h).cont
  have hcτ := (twoBar_isDwell hE₁ hE₂ hφ₁ hφ₂ hT.le h').cont
  have hcont : ∀ {s : ℝ → ℝ}, ContinuousOn s (Icc 0 T) → (∀ t ∈ Icc 0 T, 0 < s t) →
      ContinuousOn (fun t => damageRate (smde C n₁ m₁) (norton A₂ n) (s t)) (Icc 0 T) := by
    intro s hs hpos
    refine ((hs.rpow_const (p := n * (1 - n₁) + m₁) fun t ht => Or.inl (hpos t ht).ne').const_mul
      (A₂ / (C * A₂ ^ n₁))).congr fun t ht => ?_
    exact damageRate_smde_norton hA₂ hC (hpos t ht)
  have hrate : ∀ t ∈ Ioc 0 T, damageRate (smde C n₁ m₁) (norton A₂ n) (τ₂ t) <
      damageRate (smde C n₁ m₁) (norton A₂ n) (σ₂ t) := by
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    rw [damageRate_smde_norton hA₂ hC (pσ t ht'), damageRate_smde_norton hA₂ hC (pτ t ht')]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (pτ t ht').le (hord t ht) hp) hcoef
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
    (hcont hcτ pτ) (hcont hcσ pσ) (fun t ht => (hrate t ht).le)
    ⟨T, ⟨hT.le, le_rfl⟩, hrate T ⟨hT, le_rfl⟩⟩

/-! ## Part L — a layer on a bulk -/

/-- **L1 (reduction of the creep rate by a layer).** Under a mean stress `P`, bar 1 alone creeps
`(φ₁ + φ₂·ρ)ⁿ` times as fast as the two bars in the steady state of `N1`, with `ρ = κ₂/κ₁`. `L1b`
says when the two bars are the slower. -/
theorem layer_rate_reduction {φ₁ φ₂ A₁ A₂ n P : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hA₁ : 0 < A₁)
    (hA₂ : 0 < A₂) (hn : 0 < n) (hP : 0 ≤ P) :
    norton A₁ n P = (φ₁ + φ₂ * (A₂ ^ (-(1 / n)) / A₁ ^ (-(1 / n)))) ^ n *
      norton A₂ n (nortonSteady φ₁ φ₂ A₁ A₂ n P) := by
  have hss := nortonSteady_isSteady hφ₁ hφ₂ hA₁ hA₂ hn hP
  have hρ : 0 < A₂ ^ (-(1 / n)) / A₁ ^ (-(1 / n)) :=
    div_pos (Real.rpow_pos_of_pos hA₂ _) (Real.rpow_pos_of_pos hA₁ _)
  have h1 : norton A₂ n (nortonSteady φ₁ φ₂ A₁ A₂ n P) =
      norton A₁ n (P / (φ₁ + φ₂ * (A₂ ^ (-(1 / n)) / A₁ ^ (-(1 / n))))) := by
    rw [← (nortonSteady_strength (n := n) (P := P) hφ₁ hφ₂ hA₁ hA₂).1]
    unfold redistLaw at hss
    linarith
  set w := φ₁ + φ₂ * (A₂ ^ (-(1 / n)) / A₁ ^ (-(1 / n)))
  have hw : 0 < w := by positivity
  rw [h1, norton_of_nonneg hP, norton_of_nonneg (div_nonneg hP hw.le), Real.div_rpow hP hw.le]
  have := Real.rpow_pos_of_pos hw n
  field_simp

/-- **L1a (strength ratio from a measured reduction of the creep rate).** A layer with the share `x`
that lowers the steady creep rate by the factor `R` of `L1` has the strength ratio
`ρ = 1 + (R^(1/n) − 1)/x`. -/
theorem strength_ratio_of_reduction {x ρ n R : ℝ} (hx : 0 < x) (hw : 0 < 1 - x + x * ρ)
    (hn : 0 < n) (hR : R = (1 - x + x * ρ) ^ n) : ρ - 1 = (R ^ (1 / n) - 1) / x := by
  rw [hR, ← Real.rpow_mul hw.le, mul_one_div_cancel hn.ne', Real.rpow_one]
  field_simp
  ring

/-- **L1b (a stronger layer lowers the creep rate).** With shares that add up to 1 the factor of
`L1` is above 1 exactly when the layer is the stronger in creep, `ρ > 1`. -/
theorem one_lt_reduction_iff {φ₁ φ₂ ρ n : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hφ : φ₁ + φ₂ = 1)
    (hρ : 0 < ρ) (hn : 0 < n) : 1 < (φ₁ + φ₂ * ρ) ^ n ↔ 1 < ρ := by
  have hw : φ₁ + φ₂ * ρ = 1 + φ₂ * (ρ - 1) := by linear_combination hφ
  rw [Real.one_lt_rpow_iff_of_pos (by positivity), hw, lt_add_iff_pos_right,
    mul_pos_iff_of_pos_left hφ₂, sub_pos]
  simp [hn, hn.not_gt]

/-- **L2 (allowance of a layer).** Let the layer (bar 2) carry `τ` times the stress of the bulk at
the start of the dwell and `ρ` times that stress in the steady state, with `φ₁ + φ₂·τ > 0`: a layer
that starts in tension, or in a compression that leaves the bulk in tension under a tensile load. By
equilibrium its stresses are `τ·P/(φ₁ + φ₂·τ)` and `ρ·P/(φ₁ + φ₂·ρ)`, and the allowance of `S2a` is

    a* = Z·P·φ₁·(τ − ρ)/(E₂·(φ₁ + φ₂·τ)·(φ₁ + φ₂·ρ)).

`L2a` gives its sign. -/
theorem layer_allowance {E₁ E₂ φ₁ φ₂ P τ ρ b₀ b l₀ l : ℝ} (hE₂ : 0 < E₂)
    (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hτ : 0 < φ₁ + φ₂ * τ) (hρ : 0 < ρ)
    (h₀ : φ₁ * b₀ + φ₂ * l₀ = P) (hl₀ : l₀ = τ * b₀)
    (hs : φ₁ * b + φ₂ * l = P) (hl : l = ρ * b) :
    b₀ = P / (φ₁ + φ₂ * τ) ∧ b = P / (φ₁ + φ₂ * ρ) ∧
      followUp E₁ E₂ φ₁ φ₂ / E₂ * (l₀ - l) = followUp E₁ E₂ φ₁ φ₂ * P * φ₁ * (τ - ρ) /
        (E₂ * (φ₁ + φ₂ * τ) * (φ₁ + φ₂ * ρ)) := by
  have hb₀ : b₀ = P / (φ₁ + φ₂ * τ) := by
    rw [eq_div_iff (by positivity), ← h₀, hl₀]
    ring
  have hb : b = P / (φ₁ + φ₂ * ρ) := by
    rw [eq_div_iff (by positivity), ← hs, hl]
    ring
  refine ⟨hb₀, hb, ?_⟩
  have h1 : followUp E₁ E₂ φ₁ φ₂ * P * φ₁ * (τ - ρ) =
      followUp E₁ E₂ φ₁ φ₂ * P * (τ * (φ₁ + φ₂ * ρ) - ρ * (φ₁ + φ₂ * τ)) := by ring
  have h2 : 0 < φ₁ + φ₂ * ρ := by positivity
  rw [hl₀, hl, hb₀, hb, h1]
  generalize φ₁ + φ₂ * τ = v at hτ
  generalize φ₁ + φ₂ * ρ = w at h2
  field_simp

/-- **L2a (sign of the allowance).** Under a tensile load the allowance of `L2` is positive exactly
when `ρ < τ`: the layer starts above its steady-state stress and sheds stress. -/
theorem layer_allowance_pos_iff {E₁ E₂ φ₁ φ₂ P τ ρ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) (hτ : 0 < φ₁ + φ₂ * τ) (hρ : 0 < ρ) (hP : 0 < P) :
    0 < followUp E₁ E₂ φ₁ φ₂ * P * φ₁ * (τ - ρ) / (E₂ * (φ₁ + φ₂ * τ) * (φ₁ + φ₂ * ρ)) ↔ ρ < τ := by
  have hZ := followUp_pos hE₁ hE₂ hφ₁ hφ₂
  rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- **L3 (allowance of a thin layer).** As the share `x` of the layer tends to zero, with the
share `1 − x` for the bulk, the allowance of `L2` tends to `P·(τ − ρ)/E₂`. -/
theorem thin_layer_allowance {E₁ E₂ P τ ρ : ℝ} (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    Tendsto (fun x => followUp E₁ E₂ (1 - x) x * P * (1 - x) * (τ - ρ) /
      (E₂ * (1 - x + x * τ) * (1 - x + x * ρ))) (𝓝 0) (𝓝 (P * (τ - ρ) / E₂)) := by
  have hc : ContinuousAt (fun x => followUp E₁ E₂ (1 - x) x * P * (1 - x) * (τ - ρ) /
      (E₂ * (1 - x + x * τ) * (1 - x + x * ρ))) 0 := by
    unfold followUp
    refine ContinuousAt.div ?_ (by fun_prop) (by simp [hE₂.ne'])
    refine ((ContinuousAt.mul (ContinuousAt.add continuousAt_const
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp [hE₁.ne']))) continuousAt_const).mul
      (by fun_prop)).mul continuousAt_const
  have := hc.tendsto
  simpa [followUp] using this

end Part2
