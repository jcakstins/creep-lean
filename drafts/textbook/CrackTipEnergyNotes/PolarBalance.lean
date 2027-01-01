module

public import CrackTipEnergy.Flux
public import CrackTipEnergy.ForceFunction

/-!
# The balance of a vector field between two circles

The plane is cut along the line `y = 0`, which holds the crack and the line ahead of the tip. The
divergence theorem is applied in polar coordinates to the two halves of the ring, cut off by a small
angle at the line (`cut_rectangle`), and the angle goes to zero. If nothing enters through the faces
of the crack and the field does not jump ahead of the tip, the difference of the fluxes through the
two circles is the integral of the divergence over the ring (`polar_balance`).

`disc_balance` has the same for a field given on a disc, with a divergence that is not negative. The
energy balances in anti-plane shear and in the plane are two cases of it.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory GrowingCrack

namespace CrackTipNotes

/-- A point of the plane in polar coordinates. -/
noncomputable def pol (r θ : ℝ) : ℝ × ℝ := (r * cos θ, r * sin θ)

/-- The flux of a vector field `(V, W)` through the circle of radius `r`. -/
noncomputable def circleFlux (V W : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (-π)..π, (V (pol r θ) * cos θ + W (pol r θ) * sin θ) * r

/-- What a vector field `(V, W)` carries over the ray with the angle `θ`, per unit length of the ray
at the distance `r`. -/
noncomputable def rayFlux (V W : ℝ × ℝ → ℝ) (r θ : ℝ) : ℝ :=
  W (pol r θ) * cos θ - V (pol r θ) * sin θ

theorem pol_sq (r θ : ℝ) : (pol r θ).1 ^ 2 + (pol r θ).2 ^ 2 = r ^ 2 := by
  simp only [pol]
  linear_combination r ^ 2 * sin_sq_add_cos_sq θ

theorem pol_deriv (r θ : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => pol q.1 q.2)
      ((cos θ • ContinuousLinearMap.fst ℝ ℝ ℝ - (r * sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (sin θ • ContinuousLinearMap.fst ℝ ℝ ℝ + (r * cos θ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (r, θ) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) :=
    hasFDerivAt_snd
  refine HasFDerivAt.prodMk ((h1.mul h2.cos).congr_fderiv ?_) ((h1.mul h2.sin).congr_fderiv ?_)
  · ext <;> simp
  · ext <;> simp

/-- Divergence in polar coordinates. -/
theorem polar_divergence {V W : ℝ × ℝ → ℝ} {V' W' : ℝ × ℝ →L[ℝ] ℝ} {r θ : ℝ}
    (hV : HasFDerivAt V V' (pol r θ)) (hW : HasFDerivAt W W' (pol r θ)) :
    ∃ P' Q' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun q : ℝ × ℝ =>
        (V (pol q.1 q.2) * cos q.2 + W (pol q.1 q.2) * sin q.2) * q.1) P' (r, θ) ∧
      HasFDerivAt (fun q : ℝ × ℝ =>
        W (pol q.1 q.2) * cos q.2 - V (pol q.1 q.2) * sin q.2) Q' (r, θ) ∧
      P' (1, 0) + Q' (0, 1) = r * (V' (1, 0) + W' (0, 1)) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, θ) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, θ) :=
    hasFDerivAt_snd
  have cV := HasFDerivAt.comp (f := fun q : ℝ × ℝ => pol q.1 q.2) (r, θ) hV (pol_deriv r θ)
  have cW := HasFDerivAt.comp (f := fun q : ℝ × ℝ => pol q.1 q.2) (r, θ) hW (pol_deriv r θ)
  refine ⟨_, _, ((cV.mul h2.cos).add (cW.mul h2.sin)).mul h1,
    (cW.mul h2.cos).sub (cV.mul h2.sin), ?_⟩
  simp [linear_eq V' (cos θ, sin θ), linear_eq W' (cos θ, sin θ),
    linear_eq V' (-(r * sin θ), r * cos θ), linear_eq W' (-(r * sin θ), r * cos θ)]
  linear_combination (r * V' (1, 0) + r * W' (0, 1)) * sin_sq_add_cos_sq θ

/-! ### the cut along the line -/

/-- The divergence theorem on a rectangle whose lower and upper edge are cut off by `h`. -/
theorem cut_rectangle {P Q E : ℝ × ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hd : ∀ q : ℝ × ℝ, q.1 ∈ Icc a b → q.2 ∈ Ioo α β → ∃ P' Q' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt P P' q ∧ HasFDerivAt Q Q' q ∧ P' (1, 0) + Q' (0, 1) = E q)
    (hE : IntegrableOn E (Icc a b ×ˢ Icc α β)) {h : ℝ} (h0 : 0 < h) (h1 : α + h ≤ β - h) :
    ∫ q in Icc a b ×ˢ Icc (α + h) (β - h), E q
      = (∫ r in a..b, (Q (r, β - h) - Q (r, α + h)))
        + ((∫ θ in (α + h)..(β - h), P (b, θ)) - ∫ θ in (α + h)..(β - h), P (a, θ)) := by
  classical
  choose! P' Q' hP hQ hPQ using hd
  have hin : ∀ q ∈ Icc a b ×ˢ Icc (α + h) (β - h), q.1 ∈ Icc a b ∧ q.2 ∈ Ioo α β :=
    fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hopen : ∀ q ∈ Ioo a b ×ˢ Ioo (α + h) (β - h), q.1 ∈ Icc a b ∧ q.2 ∈ Ioo α β :=
    fun q hq => hin q ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  have hprod : Icc ((a, α + h) : ℝ × ℝ) (b, β - h) = Icc a b ×ˢ Icc (α + h) (β - h) :=
    (Icc_prod_Icc _ _ _ _).symm
  have hm : MeasurableSet (Icc a b ×ˢ Icc (α + h) (β - h)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hcongr : EqOn (fun q => P' q (1, 0) + Q' q (0, 1)) E (Icc a b ×ˢ Icc (α + h) (β - h)) :=
    fun q hq => hPQ q (hin q hq).1 (hin q hq).2
  have hE' : IntegrableOn E (Icc a b ×ˢ Icc (α + h) (β - h)) :=
    hE.mono_set (Set.prod_mono le_rfl (Icc_subset_Icc (by linarith) (by linarith)))
  have hc : ∀ y ∈ Ioo α β, ContinuousOn (fun r => Q (r, y)) (Icc a b) := fun y hy r hr =>
    (continuousAt_line (hQ (r, y) hr hy).continuousAt).continuousWithinAt
  have := integral_divergence_prod_Icc_of_hasFDerivAt_of_le P Q P' Q' (a, α + h) (b, β - h)
    ⟨hab, h1⟩
    (fun q hq => have := hin q (hprod ▸ hq)
      (hP q this.1 this.2).continuousAt.continuousWithinAt)
    (fun q hq => have := hin q (hprod ▸ hq)
      (hQ q this.1 this.2).continuousAt.continuousWithinAt)
    (fun q hq => hP q (hopen q hq).1 (hopen q hq).2)
    (fun q hq => hQ q (hopen q hq).1 (hopen q hq).2)
    (by rw [hprod]; exact hE'.congr_fun hcongr.symm hm)
  rw [hprod, setIntegral_congr_fun hm hcongr] at this
  rw [this, intervalIntegral.integral_sub]
  · ring
  · exact (uIcc_of_le hab ▸ hc _ ⟨by linarith, by linarith⟩).intervalIntegrable
  · exact (uIcc_of_le hab ▸ hc _ ⟨by linarith, by linarith⟩).intervalIntegrable

theorem cut_limit {E : ℝ × ℝ → ℝ} {a b α β : ℝ} (hE : IntegrableOn E (Icc a b ×ˢ Icc α β)) :
    Tendsto (fun h => ∫ q in Icc a b ×ˢ Icc (α + h) (β - h), E q) (𝓝[>] 0)
      (𝓝 (∫ q in Icc a b ×ˢ Icc α β, E q)) := by
  have hS : MeasurableSet (Icc a b ×ˢ Icc α β) := measurableSet_Icc.prod measurableSet_Icc
  have hSh : ∀ h : ℝ, MeasurableSet (Icc a b ×ˢ Icc (α + h) (β - h)) := fun h =>
    measurableSet_Icc.prod measurableSet_Icc
  have hsub : ∀ h > 0, Icc a b ×ˢ Icc (α + h) (β - h) ⊆ Icc a b ×ˢ Icc α β := fun h h0 =>
    Set.prod_mono le_rfl (Icc_subset_Icc (by linarith) (by linarith))
  simp only [← integral_indicator hS, ← integral_indicator (hSh _)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q => ‖(Icc a b ×ˢ Icc α β).indicator E q‖) ?_ ?_ (hE.integrable_indicator hS).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with h h0
    exact ((hE.mono_set (hsub h h0)).integrable_indicator (hSh h)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with h h0
    exact Eventually.of_forall fun q => norm_indicator_le_of_subset (hsub h h0) E q
  · have n1 : ∀ y : ℝ, ∀ᵐ q : ℝ × ℝ, q.2 ≠ y := fun y =>
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume y)
    filter_upwards [n1 α, n1 β] with q hα hβ
    refine tendsto_const_nhds.congr' ?_
    by_cases hq : q ∈ Icc a b ×ˢ Icc α β
    · have l1 : 0 < q.2 - α := sub_pos.2 (lt_of_le_of_ne hq.2.1 (Ne.symm hα))
      have l2 : 0 < β - q.2 := sub_pos.2 (lt_of_le_of_ne hq.2.2 hβ)
      filter_upwards [Ioo_mem_nhdsGT (lt_min l1 l2)] with h hh
      have m1 := (lt_min_iff.1 hh.2).1
      have m2 := (lt_min_iff.1 hh.2).2
      rw [indicator_of_mem hq, indicator_of_mem]
      exact ⟨hq.1, by linarith, by linarith⟩
    · filter_upwards [self_mem_nhdsWithin] with h h0
      rw [indicator_of_notMem hq, indicator_of_notMem fun h2 => hq (hsub h h0 h2)]

theorem cut_line {f : ℝ → ℝ} {α β : ℝ} (hf : IntervalIntegrable f volume α β) (hαβ : α < β) :
    Tendsto (fun h => ∫ θ in (α + h)..(β - h), f θ) (𝓝[>] 0) (𝓝 (∫ θ in α..β, f θ)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (β - α) := Ioo_mem_nhdsGT (by linarith)
  have edge : ∀ g : ℝ → ℝ, Continuous g → (∀ h ∈ Ioo 0 (β - α), g h ∈ uIcc α β) →
      Tendsto g (𝓝[>] 0) (𝓝[uIcc α β] (g 0)) := fun g hg hm =>
    tendsto_nhdsWithin_iff.2 ⟨(hg.tendsto 0).mono_left nhdsWithin_le_nhds, hev.mono hm⟩
  have t1 := edge (fun h => β - h) (by fun_prop) fun h hh => by
    rw [uIcc_of_le hαβ.le]
    exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have t2 := edge (fun h => α + h) (by fun_prop) fun h hh => by
    rw [uIcc_of_le hαβ.le]
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  simp only [sub_zero, add_zero] at t1 t2
  have := ((hc β right_mem_uIcc).tendsto.comp t1).sub ((hc α left_mem_uIcc).tendsto.comp t2)
  rw [intervalIntegral.integral_same, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [hev] with h hh
  have s : ∀ x ∈ Icc α β, IntervalIntegrable f volume α x := fun x hx =>
    hf.mono_set (by rw [uIcc_of_le hx.1, uIcc_of_le hαβ.le]; exact Icc_subset_Icc le_rfl hx.2)
  exact intervalIntegral.integral_interval_sub_left (s _ ⟨by linarith [hh.2], by linarith [hh.1]⟩)
    (s _ ⟨by linarith [hh.1], by linarith [hh.2]⟩)

/-! ### what crosses the faces and the line ahead -/

/-- The rays at a small angle `t` from the line `y = 0` are not in the line. -/
theorem sin_near_line {t : ℝ} (ht : t ∈ Ioo 0 π) :
    sin t ≠ 0 ∧ sin (-t) ≠ 0 ∧ sin (π - t) ≠ 0 ∧ sin (-π + t) ≠ 0 := by
  have h := (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
  refine ⟨h, by rwa [sin_neg, neg_ne_zero], by rwa [sin_pi_sub], ?_⟩
  rwa [show -π + t = -(π - t) by ring, sin_neg, sin_pi_sub, neg_ne_zero]

theorem abs_turn_le {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) (θ : ℝ) :
    |a * cos θ + b * sin θ| ≤ 2 * C := by
  have h1 : |a * cos θ| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg a) (abs_cos_le_one θ)).trans ha
  have h2 : |b * sin θ| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg b) (abs_sin_le_one θ)).trans hb
  linarith [abs_add_le (a * cos θ) (b * sin θ)]

theorem abs_rayFlux_le {V W : ℝ × ℝ → ℝ} {C r θ : ℝ} (hV : |V (pol r θ)| ≤ C)
    (hW : |W (pol r θ)| ≤ C) : |rayFlux V W r θ| ≤ 2 * C := by
  have := abs_turn_le hW (by rwa [abs_neg] : |-V (pol r θ)| ≤ C) θ
  rwa [neg_mul, ← sub_eq_add_neg] at this

/-- **Nothing crosses the line in the limit.** The field is bounded, its component `W` vanishes at
both faces and does not jump ahead of the tip. Then the flux over the two rays at the faces and the
two rays ahead of the tip adds up to zero when the rays approach the line. -/
theorem rays_tendsto {V W : ℝ × ℝ → ℝ} {r C : ℝ} (hV : ∀ θ, sin θ ≠ 0 → |V (pol r θ)| ≤ C)
    (up : Tendsto (fun h => W (pol r (π - h))) (𝓝[>] 0) (𝓝 0))
    (low : Tendsto (fun h => W (pol r (-π + h))) (𝓝[>] 0) (𝓝 0))
    (ahead : Tendsto (fun h => W (pol r h) - W (pol r (-h))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => (rayFlux V W r (π - h) - rayFlux V W r h)
      + (rayFlux V W r (-h) - rayFlux V W r (-π + h))) (𝓝[>] 0) (𝓝 0) := by
  have tc : Tendsto (fun h : ℝ => cos h) (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have ts : Tendsto (fun h : ℝ => 4 * C * |sin h|) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => 4 * C * |sin h| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have main := ((up.neg.mul tc).sub (ahead.mul tc)).add (low.mul tc)
  have rest : Tendsto (fun h => -(V (pol r (π - h)) * sin h) + V (pol r h) * sin h
      + V (pol r (-h)) * sin h - V (pol r (-π + h)) * sin h) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ts
    filter_upwards [Ioo_mem_nhdsGT pi_pos] with h hh
    obtain ⟨n1, n2, n3, n4⟩ := sin_near_line hh
    have e : ∀ θ, sin θ ≠ 0 → |V (pol r θ) * sin h| ≤ C * |sin h| := fun θ hs => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hV θ hs) (abs_nonneg _)
    have k1 := abs_le.1 (e _ n1)
    have k2 := abs_le.1 (e _ n2)
    have k3 := abs_le.1 (e _ n3)
    have k4 := abs_le.1 (e _ n4)
    rw [norm_eq_abs, abs_le]
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
  have total := main.add rest
  simp only [neg_zero, zero_mul, sub_zero, add_zero] at total
  refine total.congr fun h => ?_
  simp only [rayFlux]
  rw [show -π + h = -(π - h) by ring, cos_neg, sin_neg, cos_neg, sin_neg, cos_pi_sub, sin_pi_sub]
  ring

/-- **Balance of a vector field between two circles**, in the plane cut along `y = 0`. The field
`(V, W)` is differentiable off the line and bounded in the ring, its divergence is `D`, its
component `W` vanishes at both faces `θ = ±π` and does not jump over the line ahead, `θ = 0`, along
every circle. Then the difference of the fluxes is the integral of the divergence over the ring. -/
theorem polar_balance {V W D : ℝ × ℝ → ℝ} {V' W' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {r₁ r₂ C : ℝ}
    (h0 : 0 < r₁) (h12 : r₁ ≤ r₂)
    (hV : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → HasFDerivAt V (V' (pol r θ)) (pol r θ))
    (hW : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → HasFDerivAt W (W' (pol r θ)) (pol r θ))
    (hD : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 →
      V' (pol r θ) (1, 0) + W' (pol r θ) (0, 1) = D (pol r θ))
    (hVb : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |V (pol r θ)| ≤ C)
    (hWb : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |W (pol r θ)| ≤ C)
    (hDi : IntegrableOn (fun q : ℝ × ℝ => q.1 * D (pol q.1 q.2)) (Icc r₁ r₂ ×ˢ Icc (-π) π))
    (up : ∀ r ∈ Icc r₁ r₂, Tendsto (fun h => W (pol r (π - h))) (𝓝[>] 0) (𝓝 0))
    (low : ∀ r ∈ Icc r₁ r₂, Tendsto (fun h => W (pol r (-π + h))) (𝓝[>] 0) (𝓝 0))
    (ahead : ∀ r ∈ Icc r₁ r₂, Tendsto (fun h => W (pol r h) - W (pol r (-h))) (𝓝[>] 0) (𝓝 0)) :
    circleFlux V W r₂ - circleFlux V W r₁ =
      ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * D (pol q.1 q.2) := by
  have hπ := pi_pos
  set P : ℝ × ℝ → ℝ := fun q =>
    (V (pol q.1 q.2) * cos q.2 + W (pol q.1 q.2) * sin q.2) * q.1 with hP
  set Q : ℝ × ℝ → ℝ := fun q => rayFlux V W q.1 q.2 with hQ
  set E : ℝ × ℝ → ℝ := fun q => q.1 * D (pol q.1 q.2) with hE
  have sp : ∀ θ ∈ Ioo 0 π, sin θ ≠ 0 := fun θ hθ => (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have sm : ∀ θ ∈ Ioo (-π) 0, sin θ ≠ 0 := fun θ hθ => (sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1).ne
  have hd : ∀ q : ℝ × ℝ, q.1 ∈ Icc r₁ r₂ → sin q.2 ≠ 0 → ∃ P' Q' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt P P' q ∧ HasFDerivAt Q Q' q ∧ P' (1, 0) + Q' (0, 1) = E q := by
    rintro ⟨r, θ⟩ hr hs
    obtain ⟨P', Q', a1, a2, a3⟩ := polar_divergence (hV r hr θ hs) (hW r hr θ hs)
    exact ⟨P', Q', a1, a2, by rw [a3, hD r hr θ hs]⟩
  have hPi : ∀ r ∈ Icc r₁ r₂, ∀ α β : ℝ, α < β → (∀ θ ∈ Ioo α β, sin θ ≠ 0) →
      IntervalIntegrable (fun θ => P (r, θ)) volume α β := by
    intro r hr α β hαβ hs
    have r0 : 0 < r := h0.trans_le hr.1
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hαβ.le]
    have hc : ContinuousOn (fun θ => P (r, θ)) (Ioo α β) := fun θ hθ => by
      obtain ⟨P', _, a1, -⟩ := hd (r, θ) hr (hs θ hθ)
      exact (ContinuousAt.comp (f := fun t : ℝ => (r, t)) a1.continuousAt
        (by fun_prop)).continuousWithinAt
    refine (integrableOn_const (C := 2 * C * r) (by simp)).mono'
      (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun θ hθ => ?_)
    rw [norm_eq_abs, abs_mul, abs_of_pos r0]
    exact mul_le_mul_of_nonneg_right
      (abs_turn_le (hVb r hr θ (hs θ hθ)) (hWb r hr θ (hs θ hθ)) θ) r0.le
  have hQc : ∀ θ, sin θ ≠ 0 → ContinuousOn (fun r => Q (r, θ)) (Icc r₁ r₂) := fun θ hs r hr => by
    obtain ⟨_, Q', -, a2, -⟩ := hd (r, θ) hr hs
    exact (continuousAt_line a2.continuousAt).continuousWithinAt
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (π / 2) := Ioo_mem_nhdsGT (by linarith)
  -- what crosses the line
  have hJ : Tendsto (fun h => ∫ r in r₁..r₂,
      ((Q (r, π - h) - Q (r, h)) + (Q (r, -h) - Q (r, -π + h))))
      (𝓝[>] 0) (𝓝 (∫ _ in r₁..r₂, (0 : ℝ))) := by
    have hcU : ∀ θ, sin θ ≠ 0 → ContinuousOn (fun r => Q (r, θ)) (uIoc r₁ r₂) := fun θ hs =>
      (hQc θ hs).mono (uIoc_of_le h12 ▸ Ioc_subset_Icc_self)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 8 * C) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [small] with h hh
      obtain ⟨n1, n2, n3, n4⟩ := sin_near_line ⟨hh.1, by linarith [hh.2]⟩
      exact (((hcU _ n3).sub (hcU _ n1)).add
        ((hcU _ n2).sub (hcU _ n4))).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [small] with h hh
      obtain ⟨n1, n2, n3, n4⟩ := sin_near_line ⟨hh.1, by linarith [hh.2]⟩
      refine Eventually.of_forall fun r hr => ?_
      have hr' := Ioc_subset_Icc_self (uIoc_of_le h12 ▸ hr)
      have b : ∀ θ, sin θ ≠ 0 → |Q (r, θ)| ≤ 2 * C := fun θ hs =>
        abs_rayFlux_le (hVb r hr' θ hs) (hWb r hr' θ hs)
      rw [norm_eq_abs]
      linarith [abs_add_le (Q (r, π - h) - Q (r, h)) (Q (r, -h) - Q (r, -π + h)),
        abs_sub (Q (r, π - h)) (Q (r, h)), abs_sub (Q (r, -h)) (Q (r, -π + h)),
        b _ n1, b _ n2, b _ n3, b _ n4]
    · refine Eventually.of_forall fun r hr => ?_
      have hr' := Ioc_subset_Icc_self (uIoc_of_le h12 ▸ hr)
      exact rays_tendsto (hVb r hr') (up r hr') (low r hr') (ahead r hr')
  rw [intervalIntegral.integral_zero] at hJ
  -- the two halves of the ring
  have sub1 : IntegrableOn E (Icc r₁ r₂ ×ˢ Icc 0 π) :=
    hDi.mono_set (Set.prod_mono le_rfl (Icc_subset_Icc (by linarith) le_rfl))
  have sub2 : IntegrableOn E (Icc r₁ r₂ ×ˢ Icc (-π) 0) :=
    hDi.mono_set (Set.prod_mono le_rfl (Icc_subset_Icc le_rfl hπ.le))
  have m1 : r₁ ∈ Icc r₁ r₂ := ⟨le_rfl, h12⟩
  have m2 : r₂ ∈ Icc r₁ r₂ := ⟨h12, le_rfl⟩
  have l1 := (cut_limit sub1).add (cut_limit sub2)
  have l2 := hJ.add (((cut_line (hPi r₂ m2 0 π hπ sp) hπ).sub
    (cut_line (hPi r₁ m1 0 π hπ sp) hπ)).add
    ((cut_line (hPi r₂ m2 (-π) 0 (by linarith) sm) (by linarith)).sub
      (cut_line (hPi r₁ m1 (-π) 0 (by linarith) sm) (by linarith))))
  have eq := tendsto_nhds_unique (l1.congr' (by
    filter_upwards [small] with h hh
    obtain ⟨n1, n2, n3, n4⟩ := sin_near_line ⟨hh.1, by linarith [hh.2]⟩
    have i : ∀ θ, sin θ ≠ 0 → IntervalIntegrable (fun r => Q (r, θ)) volume r₁ r₂ := fun θ hs =>
      (uIcc_of_le h12 ▸ hQc θ hs : ContinuousOn _ (uIcc r₁ r₂)).intervalIntegrable
    rw [cut_rectangle h12 (fun q h1 h2 => hd q h1 (sp _ h2)) sub1 hh.1 (by linarith [hh.2]),
      cut_rectangle h12 (fun q h1 h2 => hd q h1 (sm _ h2)) sub2 hh.1 (by linarith [hh.2]),
      intervalIntegral.integral_add ((i _ n3).sub (i _ n1)) ((i _ n2).sub (i _ n4))]
    simp only [zero_add, zero_sub]
    ring)) l2
  have join : ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, E q =
      (∫ q in Icc r₁ r₂ ×ˢ Icc 0 π, E q) + ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) 0, E q := by
    rw [← Icc_union_Icc_eq_Icc (by linarith : -π ≤ 0) hπ.le, prod_union,
      setIntegral_union₀ ?_ ?_ sub2 sub1, add_comm]
    · rw [AEDisjoint, prod_inter_prod, inter_self, Measure.volume_eq_prod, Measure.prod_prod,
        Icc_inter_Icc_eq_singleton (by linarith) hπ.le]
      simp
    · exact (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  have c2 := fun r (hr : r ∈ Icc r₁ r₂) => intervalIntegral.integral_add_adjacent_intervals
    (hPi r hr (-π) 0 (by linarith) sm) (hPi r hr 0 π hπ sp)
  have f : ∀ r, circleFlux V W r = ∫ θ in (-π)..π, P (r, θ) := fun _ => rfl
  rw [join, eq, f, f, ← c2 r₂ m2, ← c2 r₁ m1]
  ring

/-- A bounded function that is continuous off the line `y = 0` is integrable over the ring. -/
theorem ring_integrable {D : ℝ × ℝ → ℝ} {r₁ r₂ C : ℝ} (h0 : 0 < r₁)
    (hc : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → ContinuousAt D (pol r θ))
    (hb : ∀ r ∈ Icc r₁ r₂, ∀ θ, sin θ ≠ 0 → |D (pol r θ)| ≤ C) :
    IntegrableOn (fun q : ℝ × ℝ => q.1 * D (pol q.1 q.2)) (Icc r₁ r₂ ×ˢ Icc (-π) π) := by
  set S : Set (ℝ × ℝ) := Icc r₁ r₂ ×ˢ Icc (-π) π with hS
  set U : Set (ℝ × ℝ) := {q | sin q.2 ≠ 0} with hU
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hUo : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  have hUae : ∀ᵐ q : ℝ × ℝ, q ∈ U := Measure.quasiMeasurePreserving_snd.ae ae_sin_ne_zero
  have hcont : ContinuousOn (fun q : ℝ × ℝ => q.1 * D (pol q.1 q.2)) (S ∩ U) := fun q hq => by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => pol q.1 q.2) q := (pol_deriv q.1 q.2).continuousAt
    exact (continuousAt_fst.mul (ContinuousAt.comp (f := fun q : ℝ × ℝ => pol q.1 q.2)
      (hc q.1 hq.1.1 q.2 hq.2) h1)).continuousWithinAt
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => q.1 * D (pol q.1 q.2)) (volume.restrict S) := by
    have := hcont.aestronglyMeasurable (μ := volume) (hSm.inter hUo.measurableSet)
    rwa [Measure.restrict_congr_set (show (S ∩ U : Set (ℝ × ℝ)) =ᵐ[volume] S from by
      filter_upwards [hUae] with q hq
      exact ⟨fun h => h.1, fun h => ⟨h, hq⟩⟩)] at this
  have hfin : volume S ≠ ⊤ := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  refine (integrableOn_const (C := r₂ * C) hfin).mono' hm ?_
  refine (ae_restrict_iff' hSm).2 ?_
  filter_upwards [hUae] with q hq hqS
  have h1 := hb q.1 hqS.1 q.2 hq
  have h2 : 0 < q.1 := h0.trans_le hqS.1.1
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos h2]
  exact mul_le_mul hqS.1.2 h1 (abs_nonneg _) (by linarith [hqS.1.2])

/-! ### the balance in a disc -/

/-- A point of a ring in the disc, off the line `y = 0`. -/
theorem pol_mem {r₁ R r θ : ℝ} (h0 : 0 < r₁) (hr : r ∈ Ico r₁ R) (hs : sin θ ≠ 0) :
    (pol r θ).2 ≠ 0 ∧ r₁ ^ 2 ≤ (pol r θ).1 ^ 2 + (pol r θ).2 ^ 2 ∧
    (pol r θ).1 ^ 2 + (pol r θ).2 ^ 2 < R ^ 2 := by
  have r0 : 0 < r := h0.trans_le hr.1
  rw [pol_sq]
  exact ⟨mul_ne_zero r0.ne' hs, pow_le_pow_left₀ h0.le hr.1 2,
    pow_lt_pow_left₀ hr.2 r0.le two_ne_zero⟩

/-- **Balance in a disc.** In the disc of radius `R`, off the line `y = 0`, the vector field
`(V, W)` has the divergence `D`, which is continuous and not negative. Outside the circle of radius
`r₁` all three are bounded. Along every circle `W` vanishes at the faces of the crack and does not
jump ahead of the tip. Then the flux grows with the radius by the integral of `D`. -/
theorem disc_balance {V W D : ℝ × ℝ → ℝ} {R r₁ r₂ C : ℝ} (h0 : 0 < r₁) (h12 : r₁ ≤ r₂)
    (h2 : r₂ < R)
    (hd : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → ∃ V' W' : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt V V' p ∧ HasFDerivAt W W' p ∧ V' (1, 0) + W' (0, 1) = D p)
    (hc : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → ContinuousAt D p)
    (hD : ∀ p, 0 ≤ D p)
    (hb : ∀ p : ℝ × ℝ, p.2 ≠ 0 → r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
      |V p| ≤ C ∧ |W p| ≤ C ∧ |D p| ≤ C)
    (faces : ∀ r ∈ Ico r₁ R, Tendsto (fun h => W (pol r (π - h))) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => W (pol r (-π + h))) (𝓝[>] 0) (𝓝 0))
    (ahead : ∀ r ∈ Ico r₁ R, Tendsto (fun h => W (pol r h) - W (pol r (-h))) (𝓝[>] 0) (𝓝 0)) :
    circleFlux V W r₂ - circleFlux V W r₁ =
      ∫ q in Icc r₁ r₂ ×ˢ Icc (-π) π, q.1 * D (pol q.1 q.2) ∧
    circleFlux V W r₁ ≤ circleFlux V W r₂ := by
  have mem : ∀ r ∈ Icc r₁ r₂, r ∈ Ico r₁ R := fun r hr => ⟨hr.1, hr.2.trans_lt h2⟩
  have reg := fun r (hr : r ∈ Icc r₁ r₂) θ (hs : sin θ ≠ 0) => pol_mem h0 (mem r hr) hs
  have bd := fun r hr θ hs => hb _ (reg r hr θ hs).1 (reg r hr θ hs).2.1 (reg r hr θ hs).2.2
  have hd' : ∀ p : ℝ × ℝ, p.2 ≠ 0 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
      HasFDerivAt V (fderiv ℝ V p) p ∧ HasFDerivAt W (fderiv ℝ W p) p ∧
      fderiv ℝ V p (1, 0) + fderiv ℝ W p (0, 1) = D p := by
    intro p hp hpR
    obtain ⟨V', W', k1, k2, k3⟩ := hd p hp hpR
    rw [k1.fderiv, k2.fderiv]
    exact ⟨k1, k2, k3⟩
  have dv := fun r hr θ hs => hd' _ (reg r hr θ hs).1 (reg r hr θ hs).2.2
  have bal := polar_balance h0 h12 (fun r hr θ hs => (dv r hr θ hs).1)
    (fun r hr θ hs => (dv r hr θ hs).2.1) (fun r hr θ hs => (dv r hr θ hs).2.2)
    (fun r hr θ hs => (bd r hr θ hs).1) (fun r hr θ hs => (bd r hr θ hs).2.1)
    (ring_integrable h0 (fun r hr θ hs => hc _ (reg r hr θ hs).1 (reg r hr θ hs).2.2)
      fun r hr θ hs => (bd r hr θ hs).2.2)
    (fun r hr => (faces r (mem r hr)).1) (fun r hr => (faces r (mem r hr)).2)
    (fun r hr => ahead r (mem r hr))
  refine ⟨bal, sub_nonneg.1 (bal ▸ ?_)⟩
  exact setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun q hq =>
    mul_nonneg (h0.le.trans hq.1.1) (hD _)

/-- A bound that holds off the line `y = 0` holds on the four rays near the line. -/
theorem near_line {g : ℝ × ℝ → ℝ} {C r₁ R r : ℝ} (h0 : 0 < r₁) (hr : r ∈ Ico r₁ R)
    (hg : ∀ p : ℝ × ℝ, p.2 ≠ 0 → r₁ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < R ^ 2 →
      |g p| ≤ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (|g (pol r t)| ≤ C ∧ |g (pol r (-t))| ≤ C) ∧
      |g (pol r (π - t))| ≤ C ∧ |g (pol r (-π + t))| ≤ C := by
  have b : ∀ θ, sin θ ≠ 0 → |g (pol r θ)| ≤ C := fun θ hs =>
    have := pol_mem h0 hr hs
    hg _ this.1 this.2.1 this.2.2
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  obtain ⟨n1, n2, n3, n4⟩ := sin_near_line ht
  exact ⟨⟨b _ n1, b _ n2⟩, b _ n3, b _ n4⟩

/-- The jump of a product of two bounded quantities that do not jump. -/
theorem jump_mul {a b a' b' : ℝ → ℝ} {C : ℝ} (ha : ∀ᶠ h in 𝓝[>] (0 : ℝ), |a' h| ≤ C)
    (hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), |b h| ≤ C) (h1 : Tendsto (fun h => a h - a' h) (𝓝[>] 0) (𝓝 0))
    (h2 : Tendsto (fun h => b h - b' h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => a h * b h - a' h * b' h) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun h => |a h - a' h| * C + C * |b h - b' h|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.abs.mul_const C).add (h2.abs.const_mul C)
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [ha, hb] with h ha hb
  rw [show a h * b h - a' h * b' h = (a h - a' h) * b h + a' h * (b h - b' h) by ring, norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  gcongr

theorem face_mul {a b : ℝ → ℝ} {C : ℝ} (hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), |b h| ≤ C)
    (h1 : Tendsto a (𝓝[>] 0) (𝓝 0)) : Tendsto (fun h => a h * b h) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun h => |a h| * C) (𝓝[>] 0) (𝓝 0) := by simpa using h1.abs.mul_const C
  refine squeeze_zero_norm' ?_ hs
  filter_upwards [hb] with h hb
  rw [norm_mul, norm_eq_abs, norm_eq_abs]
  gcongr

end CrackTipNotes
