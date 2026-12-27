module

public import Part4.Cylinder

/-!
# The steady state of a graded tube from its full equations

`Cylinder.lean` takes the stress `c·κ(r)·r^(−2/n)` as given. Here the equations themselves are
the hypothesis (`IsSteadyTube`): equilibrium, the Levy-Mises flow rule with Norton's law, no
axial creep, and the two pressures. The creep strength `κ` is positive and may vary through the
wall in any way for which the integral `W` exists. The equations may fail on a countable set of
radii, so `κ` may jump at the interfaces of rings. In the comments `σe` is the von Mises stress.

* The hoop creep rate follows `(b/r)²` and the equivalent rate is `2/√3` times it (`C2a`). So the
  hoop strain of the surface tells when a depth has used up its ductility (`C2b`).
* The stresses and the creep rate are those of `C5` (`C5a`), and such a state exists (`C5b`). The
  stronger part of the wall carries the greater reduced stress (`C5c`).
* The axial force is that of closed ends (`C1a`).
`Rings.lean` draws the consequences for rings, for a layer and for the damage of the surface.

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set MeasureTheory

open Part1 Part2 Part3

namespace Part4

/-- The creep rate in the direction of the principal stress `s`: the Levy-Mises rule with
Norton's law, `(3/2)·(σe/κ)ⁿ·(s − σm)/σe` with `σe` the von Mises stress and `σm` the mean of the
three stresses. -/
noncomputable def flowRate (κ n σr σt σz s : ℝ) : ℝ :=
  3 / 2 * (vonMises σr σt σz / κ) ^ n / vonMises σr σt σz * (s - (σr + σt + σz) / 3)

/-- `IsSteadyTube a b n P κ D σr σt σz v` : the steady state of a tube with the inner pressure `P`
and none outside. `v` is the radial velocity. The derivatives exist outside the set `D` of
interfaces. The axial creep rate is zero. -/
structure IsSteadyTube (a b n P : ℝ) (κ : ℝ → ℝ) (D : Set ℝ) (σr σt σz v : ℝ → ℝ) : Prop where
  cont_stress : ContinuousOn σr (Icc a b)
  cont_velocity : ContinuousOn v (Icc a b)
  equil : ∀ r ∈ Ioo a b \ D, HasDerivAt σr ((σt r - σr r) / r) r
  inner : σr a = -P
  outer : σr b = 0
  radial : ∀ r ∈ Ioo a b \ D, HasDerivAt v (flowRate (κ r) n (σr r) (σt r) (σz r) (σr r)) r
  hoop : ∀ r ∈ Icc a b, v r / r = flowRate (κ r) n (σr r) (σt r) (σz r) (σt r)
  axial : ∀ r ∈ Icc a b, flowRate (κ r) n (σr r) (σt r) (σz r) (σz r) = 0

/-- The integral through which the wall enters. -/
noncomputable def wallStrength (a b n : ℝ) (κ : ℝ → ℝ) : ℝ :=
  ∫ s in a..b, κ s * s ^ (-(2 / n) - 1)

/-! ### The flow rule at one point -/

theorem flowRate_sum (κ n σr σt σz : ℝ) :
    flowRate κ n σr σt σz σr + flowRate κ n σr σt σz σt + flowRate κ n σr σt σz σz = 0 := by
  unfold flowRate
  ring

theorem vonMises_neg (σr σt σz : ℝ) : vonMises (-σr) (-σt) (-σz) = vonMises σr σt σz := by
  unfold vonMises
  congr 1
  ring

theorem flowRate_neg (κ n σr σt σz s : ℝ) :
    flowRate κ n (-σr) (-σt) (-σz) (-s) = -flowRate κ n σr σt σz s := by
  unfold flowRate
  rw [vonMises_neg]
  ring

/-- With no axial creep and a hoop rate `h > 0` the axial stress is the mean of the other two and
the von Mises stress is `κ·(2h/√3)^(1/n)`. -/
theorem stress_of_hoop_rate {κ n σr σt σz h : ℝ} (hκ : 0 < κ) (hn : 0 < n) (hh : 0 < h)
    (hoop : flowRate κ n σr σt σz σt = h) (axial : flowRate κ n σr σt σz σz = 0) :
    σz = (σr + σt) / 2 ∧ σr < σt ∧ vonMises σr σt σz = κ * (2 * h / √3) ^ (1 / n) ∧
      σt - σr = 2 / √3 * (κ * (2 * h / √3) ^ (1 / n)) := by
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √(3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hv0 : 0 ≤ vonMises σr σt σz := Real.sqrt_nonneg _
  have hv : 0 < vonMises σr σt σz := by
    refine hv0.lt_of_ne fun h0 => ?_
    rw [flowRate, ← h0, div_zero, zero_mul] at hoop
    exact hh.ne hoop
  have hx : 0 < (vonMises σr σt σz / κ) ^ n := Real.rpow_pos_of_pos (div_pos hv hκ) _
  have hlam : 0 < 3 / 2 * (vonMises σr σt σz / κ) ^ n / vonMises σr σt σz := by positivity
  have hz : σz = (σr + σt) / 2 := by
    have := (mul_eq_zero.mp axial).resolve_left hlam.ne'
    linarith
  have hlt : σr < σt := by
    have h1 : 0 < σt - (σr + σt + σz) / 3 := by
      refine pos_of_mul_pos_right ?_ hlam.le
      rw [flowRate] at hoop
      exact hoop ▸ hh
    linarith
  have hmises : vonMises σr σt σz = √3 / 2 * (σt - σr) := by
    rw [hz]
    exact vonMises_planeStrain hlt.le
  have hrate : (vonMises σr σt σz / κ) ^ n = 2 * h / √3 := by
    rw [flowRate] at hoop
    have h1 : σt - (σr + σt + σz) / 3 = vonMises σr σt σz / √3 := by
      rw [hmises, hz]
      field_simp
      ring
    rw [h1] at hoop
    rw [← hoop]
    field_simp
    linarith [hsq, sq (√(3 : ℝ))]
  have hval : vonMises σr σt σz = κ * (2 * h / √3) ^ (1 / n) := by
    rw [← hrate, ← Real.rpow_mul (div_pos hv hκ).le, mul_one_div, div_self hn.ne', Real.rpow_one]
    field_simp
  refine ⟨hz, hlt, hval, ?_⟩
  rw [← hval, hmises]
  field_simp

/-- The equivalent creep rate of the flow rule, `√(2/3·Σ ε̇ᵢ²)`, is Norton's law at the von Mises
stress. -/
theorem equivalent_rate_planeStrain {er et : ℝ} (h : er = -et) (het : 0 ≤ et) :
    √(2 / 3 * (er ^ 2 + et ^ 2 + 0 ^ 2)) = 2 / √3 * et := by
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [h, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  field_simp
  rw [hsq]
  ring

/-! ### The whole wall -/

section

variable {a b n P : ℝ} {κ σr σt σz v : ℝ → ℝ} {D : Set ℝ}

theorem rpow_split {r k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) :
    (2 * (k / r ^ 2) / √3) ^ (1 / n) = (2 * k / √3) ^ (1 / n) * r ^ (-(2 / n)) := by
  have h1 : 2 * (k / r ^ 2) / √3 = 2 * k / √3 * r ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hr.le, Real.rpow_two]
    ring
  rw [h1, Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_mul hr.le]
  congr 2
  ring

/-- `r·v(r)` is the same at every radius. -/
theorem IsSteadyTube.velocity (ha : 0 < a) (hD : D.Countable)
    (h : IsSteadyTube a b n P κ D σr σt σz v) : ∀ r ∈ Icc a b, r * v r = b * v b := by
  intro r hr
  have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc_left hr.1
  have hd : ∀ x ∈ Ioo r b \ D, HasDerivAt (fun x => x * v x) 0 x := by
    intro x hx
    have hx' : x ∈ Ioo a b \ D := ⟨⟨hr.1.trans_lt hx.1.1, hx.1.2⟩, hx.2⟩
    have hx0 : 0 < x := ha.trans hx'.1.1
    have hv : v x = x * flowRate (κ x) n (σr x) (σt x) (σz x) (σt x) := by
      rw [← h.hoop x (Ioo_subset_Icc_self hx'.1)]
      field_simp
    refine ((hasDerivAt_id x).mul (h.radial x hx')).congr_deriv ?_
    have hs := flowRate_sum (κ x) n (σr x) (σt x) (σz x)
    rw [h.axial x (Ioo_subset_Icc_self hx'.1), add_zero] at hs
    simp only [id]
    rw [one_mul, hv, ← mul_add, add_comm, hs, mul_zero]
  have := integral_eq_of_hasDerivAt_off_countable_of_le (fun x => x * v x) (fun _ => 0) hr.2 hD
    (continuousOn_id.mul (h.cont_velocity.mono hsub)) hd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at this
  linarith

/-- The velocity of the outer surface is outward. -/
theorem IsSteadyTube.velocity_pos (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) : 0 < b * v b := by
  have hvel := h.velocity ha hD
  have hhoop : ∀ r ∈ Icc a b, flowRate (κ r) n (σr r) (σt r) (σz r) (σt r) = b * v b / r ^ 2 := by
    intro r hr
    have hr0 : 0 < r := ha.trans_le hr.1
    rw [← h.hoop r hr, ← hvel r hr]
    field_simp
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  by_contra hneg
  rw [not_lt] at hneg
  have hend := h.outer
  have hstart := h.inner
  rcases hneg.lt_or_eq with hlt | heq
  · -- an inward velocity gives a radial stress that falls outwards
    set c := (2 * (-(b * v b)) / √3) ^ (1 / n) with hc
    have hc0 : 0 < c := Real.rpow_pos_of_pos (by have := neg_pos.mpr hlt; positivity) _
    have hdiff : ∀ r ∈ Icc a b, σt r - σr r = -(2 / √3 * c * (κ r * r ^ (-(2 / n)))) := by
      intro r hr
      have hr0 : 0 < r := ha.trans_le hr.1
      have h1 := (stress_of_hoop_rate (h := -(b * v b) / r ^ 2) (hκ r hr) hn
        (div_pos (neg_pos.mpr hlt) (by positivity))
        (by rw [flowRate_neg (κ r) n (σr r) (σt r) (σz r) (σt r), hhoop r hr, neg_div])
        (by rw [flowRate_neg (κ r) n (σr r) (σt r) (σz r) (σz r), h.axial r hr, neg_zero])).2.2.2
      rw [rpow_split hr0 (neg_nonneg.mpr hneg), ← hc] at h1
      linear_combination -h1
    have hI := integral_eq_of_hasDerivAt_off_countable_of_le σr
      (fun s => -(2 / √3 * c) * (κ s * s ^ (-(2 / n) - 1))) hab.le hD h.cont_stress
      (fun r hr => (h.equil r hr).congr_deriv (by
        have hr0 : 0 < r := ha.trans hr.1.1
        rw [hdiff r (Ioo_subset_Icc_self hr.1), Real.rpow_sub_one hr0.ne']
        ring)) (hint.const_mul _)
    rw [intervalIntegral.integral_const_mul, hend, hstart] at hI
    have hW : 0 ≤ ∫ s in a..b, κ s * s ^ (-(2 / n) - 1) :=
      intervalIntegral.integral_nonneg hab.le fun s hs =>
        mul_nonneg (hκ s hs).le (Real.rpow_nonneg (ha.le.trans hs.1) _)
    have : 0 ≤ 2 / √3 * c * ∫ s in a..b, κ s * s ^ (-(2 / n) - 1) := by positivity
    linarith
  · -- no velocity means no stress differences
    have hdiff : ∀ r ∈ Icc a b, σt r - σr r = 0 := by
      intro r hr
      have h1 := hhoop r hr
      rw [heq, zero_div] at h1
      have h2 := h.axial r hr
      rcases eq_or_ne (vonMises (σr r) (σt r) (σz r)) 0 with h0 | h0
      · have hs := (Real.sqrt_eq_zero (by positivity)).mp h0
        nlinarith [sq_nonneg (σr r - σt r), sq_nonneg (σt r - σz r), sq_nonneg (σz r - σr r)]
      · have hpos : 0 < vonMises (σr r) (σt r) (σz r) := (Real.sqrt_nonneg _).lt_of_ne' h0
        have hlam : 3 / 2 * (vonMises (σr r) (σt r) (σz r) / κ r) ^ n /
            vonMises (σr r) (σt r) (σz r) ≠ 0 := by
          have := Real.rpow_pos_of_pos (div_pos hpos (hκ r hr)) n
          positivity
        have e1 := (mul_eq_zero.mp h1).resolve_left hlam
        have e2 := (mul_eq_zero.mp h2).resolve_left hlam
        linarith
    have hI := integral_eq_of_hasDerivAt_off_countable_of_le σr (fun _ => 0) hab.le hD
      h.cont_stress (fun r hr => (h.equil r hr).congr_deriv (by
        rw [hdiff r (Ioo_subset_Icc_self hr.1), zero_div])) intervalIntegrable_const
    rw [intervalIntegral.integral_zero, hend, hstart] at hI
    linarith

/-- The wall integral is positive. -/
theorem wallStrength_pos (ha : 0 < a) (hab : a < b) (hκ : ∀ r ∈ Icc a b, 0 < κ r)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b) :
    0 < wallStrength a b n κ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun s hs => mul_pos (hκ s (Ioo_subset_Icc_self hs))
      (Real.rpow_pos_of_pos (ha.trans hs.1) _)) hab

/-- **C5a (the steady state of a graded wall from the full equations).** Every steady state of the
tube has `σz = (σr + σt)/2`, `σt > σr`, the von Mises stress

    σe(r) = (√3/2)·P·κ(r)·r^(−2/n)/W,    W = ∫ₐᵇ κ(s)·s^(−1−2/n) ds,

the equivalent creep rate `(σe/κ)ⁿ = [√3·P/(2W)]ⁿ/r²`, and at every radius the radial stress
`σr(r) = −P + (P/W)·∫ₐʳ κ(s)·s^(−1−2/n) ds`. -/
theorem IsSteadyTube.solution (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) :
    ∀ r ∈ Icc a b, σz r = (σr r + σt r) / 2 ∧ σr r < σt r ∧
      vonMises (σr r) (σt r) (σz r) =
        √3 / 2 * P * (κ r * r ^ (-(2 / n))) / wallStrength a b n κ ∧
      (vonMises (σr r) (σt r) (σz r) / κ r) ^ n =
        (√3 * P / (2 * wallStrength a b n κ)) ^ n / r ^ 2 ∧
      σr r = -P + P / wallStrength a b n κ * ∫ s in a..r, κ s * s ^ (-(2 / n) - 1) := by
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hvel := h.velocity ha hD
  have hk := h.velocity_pos ha hab hn hP hκ hD hint
  have hW := wallStrength_pos ha hab hκ hint
  set c := (2 * (b * v b) / √3) ^ (1 / n) with hc
  have hpoint : ∀ r ∈ Icc a b, σz r = (σr r + σt r) / 2 ∧ σr r < σt r ∧
      vonMises (σr r) (σt r) (σz r) = c * (κ r * r ^ (-(2 / n))) ∧
      σt r - σr r = 2 / √3 * c * (κ r * r ^ (-(2 / n))) := by
    intro r hr
    have hr0 : 0 < r := ha.trans_le hr.1
    obtain ⟨h1, h2, h4, h5⟩ := stress_of_hoop_rate (h := b * v b / r ^ 2) (hκ r hr) hn
      (div_pos hk (by positivity)) (by
        rw [← h.hoop r hr, ← hvel r hr]
        field_simp) (h.axial r hr)
    rw [rpow_split hr0 hk.le, ← hc] at h4 h5
    exact ⟨h1, h2, by rw [h4]; ring, by rw [h5]; ring⟩
  have hradial : ∀ r ∈ Icc a b,
      ∫ s in a..r, 2 / √3 * c * (κ s * s ^ (-(2 / n) - 1)) = σr r - σr a := by
    intro r hr
    refine integral_eq_of_hasDerivAt_off_countable_of_le σr _ hr.1 hD
      (h.cont_stress.mono (Icc_subset_Icc_right hr.2)) (fun x hx => ?_)
      ((hint.mono_set (by
        rw [uIcc_of_le hr.1, uIcc_of_le hab.le]
        exact Icc_subset_Icc_right hr.2)).const_mul _)
    have hx' : x ∈ Ioo a b \ D := ⟨⟨hx.1.1, hx.1.2.trans_le hr.2⟩, hx.2⟩
    refine (h.equil x hx').congr_deriv ?_
    rw [(hpoint x (Ioo_subset_Icc_self hx'.1)).2.2.2, Real.rpow_sub_one (ha.trans hx.1.1).ne']
    ring
  have hcP : c = √3 / 2 * P / wallStrength a b n κ := by
    have := hradial b ⟨hab.le, le_rfl⟩
    rw [intervalIntegral.integral_const_mul, h.outer, h.inner] at this
    rw [eq_div_iff hW.ne']
    unfold wallStrength
    field_simp at this ⊢
    linarith
  intro r hr
  have hr0 : 0 < r := ha.trans_le hr.1
  obtain ⟨h1, h2, h4, -⟩ := hpoint r hr
  refine ⟨h1, h2, by rw [h4, hcP]; ring, ?_, ?_⟩
  · have e1 : c * (κ r * r ^ (-(2 / n))) / κ r = c * r ^ (-(2 / n)) := by
      have := (hκ r hr).ne'
      field_simp
    have e2 : c = √3 * P / (2 * wallStrength a b n κ) := by
      rw [hcP]
      field_simp
    have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
    rw [h4, e1, Real.mul_rpow hc0 (Real.rpow_pos_of_pos hr0 _).le, ← Real.rpow_mul hr0.le,
      show -(2 / n) * n = -2 by field_simp, Real.rpow_neg hr0.le, Real.rpow_two, ← e2]
    rfl
  · have := hradial r hr
    rw [intervalIntegral.integral_const_mul, h.inner] at this
    have e2 : 2 / √3 * c = P / wallStrength a b n κ := by
      rw [hcP]
      field_simp
    rw [e2] at this
    linarith

/-- **C2a (the creep rate at every depth from the surface).** In the steady state the hoop creep
rate at radius `r` is `(b/r)²` times that of the outer surface, the radial rate is its negative,
and the equivalent creep rate `√(2/3·Σ ε̇ᵢ²)` is `2/√3` times it. It equals Norton's law at the
von Mises stress. -/
theorem IsSteadyTube.rate_from_surface (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) :
    ∀ r ∈ Icc a b, v r / r = (b / r) ^ 2 * (v b / b) ∧
      flowRate (κ r) n (σr r) (σt r) (σz r) (σr r) = -(v r / r) ∧
      √(2 / 3 * (flowRate (κ r) n (σr r) (σt r) (σz r) (σr r) ^ 2 + (v r / r) ^ 2 + 0 ^ 2)) =
        2 / √3 * (b / r) ^ 2 * (v b / b) ∧
      (vonMises (σr r) (σt r) (σz r) / κ r) ^ n = 2 / √3 * (b / r) ^ 2 * (v b / b) := by
  intro r hr
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hr0 : 0 < r := ha.trans_le hr.1
  have hb0 : 0 < b := ha.trans hab
  have hk := h.velocity_pos ha hab hn hP hκ hD hint
  have e1 : v r / r = (b / r) ^ 2 * (v b / b) := by
    have := h.velocity ha hD r hr
    field_simp
    linarith
  have e2 : flowRate (κ r) n (σr r) (σt r) (σz r) (σr r) = -(v r / r) := by
    have hs := flowRate_sum (κ r) n (σr r) (σt r) (σz r)
    rw [h.axial r hr, ← h.hoop r hr] at hs
    linarith
  have hpos : 0 < v r / r := by
    rw [e1]
    have : 0 < v b := pos_of_mul_pos_right hk hb0.le
    positivity
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [equivalent_rate_planeStrain e2 hpos.le, e1]
    ring
  · have h4 := (stress_of_hoop_rate (hκ r hr) hn hpos (h.hoop r hr).symm (h.axial r hr)).2.2.1
    have e3 : κ r * (2 * (v r / r) / √3) ^ (1 / n) / κ r = (2 * (v r / r) / √3) ^ (1 / n) := by
      have := (hκ r hr).ne'
      field_simp
    rw [h4, e3, ← Real.rpow_mul (by positivity), one_div_mul_cancel hn.ne', Real.rpow_one, e1]
    ring

/-- **C2b (the strain of the surface when a depth is damaged).** The tube has been in its steady
state for the time `t`. The creep damage at the depth `x` under the outer surface is the integral of
the equivalent creep rate over the multiaxial ductility `F·d`: the uniaxial ductility `d` of that
depth times a factor `F`. When this damage is one, the hoop creep strain of the outer surface is

    ε_θ(b) = (√3/2)·((b − x)/b)²·F·d. -/
theorem IsSteadyTube.surface_strain_of_damage (ha : 0 < a) (hab : a < b) (hn : 0 < n)
    (hP : 0 < P) (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) {x t F d : ℝ} (hx : 0 ≤ x) (hxa : x ≤ b - a)
    (hdamage : ∫ _ in 0..t, (vonMises (σr (b - x)) (σt (b - x)) (σz (b - x)) / κ (b - x)) ^ n /
      (F * d) = 1) :
    ∫ _ in 0..t, v b / b = √3 / 2 * ((b - x) / b) ^ 2 * (F * d) := by
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hr0 : 0 < b - x := by linarith
  have hb0 : 0 < b := ha.trans hab
  rw [(h.rate_from_surface ha hab hn hP hκ hD hint (b - x) ⟨by linarith, by linarith⟩).2.2.2,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hdamage
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hFd : F * d ≠ 0 := fun h0 => by simp [h0] at hdamage
  field_simp at hdamage ⊢
  rw [div_eq_iff hFd] at hdamage
  linarith

/-- **C1a (closed ends in the steady state).** In the steady state of `IsSteadyTube` the axial
stress is the mean of the other two at every radius, and the axial force over `π`, `∫ 2·r·σz dr`,
is `a²·P`: that of the pressure on the end caps. -/
theorem IsSteadyTube.axial_force (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) :
    (∀ r ∈ Icc a b, σz r = (σr r + σt r) / 2) ∧ ∫ r in a..b, 2 * r * σz r = a ^ 2 * P := by
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsol := h.solution ha hab hn hP hκ hD hint
  have hW := wallStrength_pos ha hab hκ hint
  have hv : ∀ r ∈ Icc a b, 0 < vonMises (σr r) (σt r) (σz r) := by
    intro r hr
    have hr0 : 0 < r := ha.trans_le hr.1
    have hk := hκ r hr
    rw [(hsol r hr).2.2.1]
    positivity
  have hσt : IntervalIntegrable σt volume a b := by
    have i1 : IntervalIntegrable σr volume a b :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab.le]; exact h.cont_stress)
    have i2 : IntervalIntegrable
        (fun r => P / wallStrength a b n κ * (κ r * r ^ (-(2 / n) - 1) * r)) volume a b :=
      (hint.mul_continuousOn continuousOn_id).const_mul _
    refine (i1.add i2).congr ?_
    intro r hr
    rw [uIoc_of_le hab.le] at hr
    have hr' := Ioc_subset_Icc_self hr
    have hr0 : 0 < r := ha.trans_le hr'.1
    obtain ⟨h1, h2, h4, -, -⟩ := hsol r hr'
    rw [h1, vonMises_planeStrain h2.le] at h4
    simp only
    rw [Real.rpow_sub_one hr0.ne']
    field_simp at h4 ⊢
    linarith
  obtain ⟨hz, hF⟩ := cylinder_axial_force
    (q := fun r => 3 / 2 * (vonMises (σr r) (σt r) (σz r) / κ r) ^ n /
      vonMises (σr r) (σt r) (σz r)) ha hab.le hD
    (fun r hr => by
      have := hv r hr
      have := Real.rpow_pos_of_pos (div_pos this (hκ r hr)) n
      positivity)
    h.axial h.cont_stress hσt h.equil
  exact ⟨hz, by rw [hF, h.outer, h.inner]; ring⟩

/-- **C5c (the stronger part carries the greater reduced stress).** In the steady state the reduced
stress `σe·r^(2/n)` at two radii is in the order of the creep strengths there. The von Mises stress
itself falls with the radius, so it need not be. -/
theorem IsSteadyTube.reduced_stress_lt_iff (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hD : D.Countable)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b)
    (h : IsSteadyTube a b n P κ D σr σt σz v) {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) :
    vonMises (σr r) (σt r) (σz r) * r ^ (2 / n) < vonMises (σr s) (σt s) (σz s) * s ^ (2 / n) ↔
      κ r < κ s := by
  have hW := wallStrength_pos ha hab hκ hint
  have key : ∀ x ∈ Icc a b, vonMises (σr x) (σt x) (σz x) * x ^ (2 / n) =
      √3 / 2 * P / wallStrength a b n κ * κ x := by
    intro x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have := Real.rpow_pos_of_pos hx0 (2 / n)
    rw [(h.solution ha hab hn hP hκ hD hint x hx).2.2.1, Real.rpow_neg hx0.le]
    field_simp
  rw [key r hr, key s hs]
  exact mul_lt_mul_iff_right₀ (by positivity)

/-- **C5b (the steady state exists).** For every positive creep strength that is continuous outside
a countable set of interfaces, and for which `W` exists, the stresses of `C5a` satisfy all the
equations of `IsSteadyTube`, with the velocity `v = (√3/2)·[√3·P/(2W)]ⁿ/r`. -/
theorem exists_isSteadyTube (ha : 0 < a) (hab : a < b) (hn : 0 < n) (hP : 0 < P)
    (hκ : ∀ r ∈ Icc a b, 0 < κ r) (hcont : ∀ r ∈ Ioo a b \ D, ContinuousAt κ r)
    (hmeas : StronglyMeasurable κ)
    (hint : IntervalIntegrable (fun s => κ s * s ^ (-(2 / n) - 1)) volume a b) :
    ∃ σr σt σz v : ℝ → ℝ, IsSteadyTube a b n P κ D σr σt σz v := by
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hW := wallStrength_pos ha hab hκ hint
  set W := wallStrength a b n κ with hWdef
  set c := √3 * P / (2 * W) with hc
  have hc0 : 0 < c := by positivity
  set I : ℝ → ℝ := fun r => ∫ s in a..r, κ s * s ^ (-(2 / n) - 1) with hI
  set sr : ℝ → ℝ := fun r => -P + P / W * I r with hsr
  set st : ℝ → ℝ := fun r => sr r + 2 / √3 * (c * (κ r * r ^ (-(2 / n)))) with hst
  set sz : ℝ → ℝ := fun r => (sr r + st r) / 2 with hsz
  have hmis : ∀ r ∈ Icc a b, vonMises (sr r) (st r) (sz r) = c * (κ r * r ^ (-(2 / n))) := by
    intro r hr
    have hr0 : 0 < r := ha.trans_le hr.1
    have hp : 0 ≤ 2 / √3 * (c * (κ r * r ^ (-(2 / n)))) := by
      have := hκ r hr
      positivity
    rw [hsz, vonMises_planeStrain (by simp only [hst]; linarith)]
    simp only [hst]
    field_simp
    ring
  have hflow : ∀ r ∈ Icc a b, ∀ s,
      flowRate (κ r) n (sr r) (st r) (sz r) s = 3 / 2 * (c ^ n / r ^ 2) /
        (c * (κ r * r ^ (-(2 / n)))) * (s - (sr r + st r + sz r) / 3) := by
    intro r hr s
    have hr0 : 0 < r := ha.trans_le hr.1
    have e1 : c * (κ r * r ^ (-(2 / n))) / κ r = c * r ^ (-(2 / n)) := by
      have := (hκ r hr).ne'
      field_simp
    rw [flowRate, hmis r hr, e1, Real.mul_rpow hc0.le (Real.rpow_pos_of_pos hr0 _).le,
      ← Real.rpow_mul hr0.le, show -(2 / n) * n = -2 by field_simp, Real.rpow_neg hr0.le,
      Real.rpow_two]
    rfl
  have hhoop : ∀ r ∈ Icc a b,
      flowRate (κ r) n (sr r) (st r) (sz r) (st r) = √3 / 2 * c ^ n / r / r := by
    intro r hr
    have hr0 : 0 < r := ha.trans_le hr.1
    have hp : c * (κ r * r ^ (-(2 / n))) ≠ 0 := by
      have := hκ r hr
      positivity
    rw [hflow r hr]
    have : st r - (sr r + st r + sz r) / 3 = 1 / √3 * (c * (κ r * r ^ (-(2 / n)))) := by
      simp only [hsz, hst]
      field_simp
      ring
    have hk := (hκ r hr).ne'
    rw [this]
    field_simp
    rw [hsq]
  have haxial : ∀ r ∈ Icc a b, flowRate (κ r) n (sr r) (st r) (sz r) (sz r) = 0 := by
    intro r hr
    rw [hflow r hr, show sz r - (sr r + st r + sz r) / 3 = 0 by simp only [hsz]; ring, mul_zero]
  have hIc : ContinuousOn I (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rwa [uIcc_of_le hab.le] at this
  refine ⟨sr, st, sz, fun r => √3 / 2 * c ^ n / r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haxial⟩
  · exact continuousOn_const.add (continuousOn_const.mul hIc)
  · exact continuousOn_const.div continuousOn_id fun r hr => (ha.trans_le hr.1).ne'
  · intro r hr
    have hr0 : 0 < r := ha.trans hr.1.1
    have hca : ContinuousAt (fun s => κ s * s ^ (-(2 / n) - 1)) r :=
      (hcont r hr).mul (Real.continuousAt_rpow_const _ _ (Or.inl hr0.ne'))
    have hd : HasDerivAt I (κ r * r ^ (-(2 / n) - 1)) r :=
      intervalIntegral.integral_hasDerivAt_right
        (hint.mono_set (by
          rw [uIcc_of_le hr.1.1.le, uIcc_of_le hab.le]
          exact Icc_subset_Icc_right hr.1.2.le))
        ((hmeas.mul (by fun_prop : Measurable fun s : ℝ =>
          s ^ (-(2 / n) - 1)).stronglyMeasurable).stronglyMeasurableAtFilter) hca
    refine ((hd.const_mul (P / W)).const_add (-P)).congr_deriv ?_
    simp only [hst]
    rw [Real.rpow_sub_one hr0.ne', hc]
    field_simp
    ring
  · simp [hsr, hI]
  · have : I b = W := rfl
    simp only [hsr, this]
    field_simp
    ring
  · intro r hr
    have hr' := Ioo_subset_Icc_self hr.1
    have hr0 : 0 < r := ha.trans hr.1.1
    have hs := flowRate_sum (κ r) n (sr r) (st r) (sz r)
    rw [haxial r hr', hhoop r hr'] at hs
    refine (((hasDerivAt_inv hr0.ne').const_mul (√3 / 2 * c ^ n)).congr_deriv
      ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv])
    have : flowRate (κ r) n (sr r) (st r) (sz r) (sr r) = -(√3 / 2 * c ^ n / r / r) := by linarith
    rw [this]
    field_simp
  · intro r hr
    exact (hhoop r hr).symm

end

end Part4
