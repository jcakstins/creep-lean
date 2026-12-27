module

public import Part3

/-!
# A pressurised cylinder whose creep strength varies through the wall

A long cylinder with closed ends, inner radius `a` and outer radius `b`, under pressure. The
stresses are radial `σr`, hoop `σt` and axial; equilibrium is `r·σr' = σt − σr`. Creep is
incompressible and follows the von Mises stress `σe`, with Norton's law of one exponent `n`
and a creep strength `κ(r)` (the stress for unit creep rate) that may vary through the wall:
a carburised layer on the bulk.

* With no axial creep the axial stress is the mean of the other two, and the axial force is
  then that of the pressures on closed ends, for any creep law and any grading (`C1`).
* The hoop strain at any radius follows from the hoop strain of the outer surface, to within
  an elastic strain (`C2`). In the steady state the creep strain rate at radius `r` is
  `(b/r)²` times that of the surface, whatever the wall is made of.
* The triaxiality and the largest principal stress over the von Mises stress depend on the
  ratio `σr/σe` alone (`C3`), so Spindler's multiaxial ductility factor at a surface with no
  pressure on it is one number, the same with or without a layer, and it is no lower where the
  radial stress is compressive (`C4`).
* In the steady state `σe = c·κ(r)·r^(−2/n)`, and the pressure difference fixes `c` through the
  integral of `κ(r)·r^(−1−2/n)` over the wall (`C5`). A uniform ring enters through
  `κ·(n/2)(a^(−2/n) − b^(−2/n))` (`C6`): the wall is a set of bars in parallel in the reduced
  stress `σe·r^(2/n)`, and statements `G1` to `G4` and `D5` apply to it with these shares.
* In a layer whose strength does not fall towards a free outer surface, the radial stress is
  no higher than in a uniform ring of the local strength, so the triaxiality is no higher
  than in a wall without a layer (`C7`).

| Part | Content |
|---|---|
| C | a pressurised cylinder with a graded wall |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set

open Part1 Part2 Part3

namespace Part4

/-! ## Part C — a pressurised cylinder with a graded wall -/

/-- **C1 (no axial creep means closed ends, for any creep law and any grading).** Creep follows the
von Mises stress: the creep rate in a principal direction is `q(r)` times the deviatoric stress. The
multiplier `q` is that of any creep law, and it may vary through the wall in any way, but it is not
zero. If there is no axial creep, the axial stress is the mean of the radial and hoop stresses at
every radius, and with equilibrium the axial force over `π` is

    ∫ₐᵇ 2r·σz dr = b²·σr(b) − a²·σr(a),

the force of the pressures on the end caps. The hoop stress may jump at a countable set `D` of
interfaces. -/
theorem cylinder_axial_force {a b : ℝ} {D : Set ℝ} {q σr σt σz : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hD : D.Countable) (hq : ∀ r ∈ Icc a b, q r ≠ 0)
    (haxial : ∀ r ∈ Icc a b, q r * (σz r - (σr r + σt r + σz r) / 3) = 0)
    (hσr : ContinuousOn σr (Icc a b)) (hσt : IntervalIntegrable σt MeasureTheory.volume a b)
    (hequil : ∀ r ∈ Ioo a b \ D, HasDerivAt σr ((σt r - σr r) / r) r) :
    (∀ r ∈ Icc a b, σz r = (σr r + σt r) / 2) ∧
      ∫ r in a..b, 2 * r * σz r = b ^ 2 * σr b - a ^ 2 * σr a := by
  have hz : ∀ r ∈ Icc a b, σz r = (σr r + σt r) / 2 := fun r hr => by
    have := (mul_eq_zero.mp (haxial r hr)).resolve_left (hq r hr)
    linarith
  refine ⟨hz, ?_⟩
  have hσr' : IntervalIntegrable σr MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  have hint : IntervalIntegrable (fun r => (σr r + σt r) * r) MeasureTheory.volume a b :=
    (hσr'.add hσt).mul_continuousOn continuousOn_id
  have hval : ∫ r in a..b, 2 * r * σz r = ∫ r in a..b, (σr r + σt r) * r :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le hab] at hr
      simp only [hz r hr]
      ring
  rw [hval]
  refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun r => r ^ 2 * σr r) _ hab
    hD ((continuousOn_pow 2).mul hσr) (fun r hr => ?_) hint
  have hr0 : 0 < r := ha.trans hr.1.1
  refine ((hasDerivAt_pow 2 r).mul (hequil r hr)).congr_deriv ?_
  field_simp
  ring

/-- **C2 (the strain at any radius, from the strain of the outer surface).** Let `u` be the
radial displacement, so that the hoop strain is `u/r` and the radial strain `u'`. If their sum
stays within `M` of zero through the wall, then

    |b·u(b) − r·u(r)| ≤ M·(b² − r²)/2.

Creep is incompressible, so with a fixed axial strain the sum is an elastic strain. With
`M = 0`, the steady state, `r·u(r) = b·u(b)`: the hoop strain at radius `r` is `(b/r)²` times
the hoop strain of the outer surface, whatever the wall is made of. Applied to rates, a
measurement of the diameter records the creep strain rate at every depth. -/
theorem cylinder_strain_from_surface {a b M : ℝ} {u du : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hderiv : ∀ r ∈ Icc a b, HasDerivAt u (du r) r)
    (hvol : ∀ r ∈ Icc a b, |du r + u r / r| ≤ M) :
    ∀ r ∈ Icc a b, |b * u b - r * u r| ≤ M * (b ^ 2 - r ^ 2) / 2 := by
  have hpos : ∀ r ∈ Icc a b, 0 < r := fun r hr => ha.trans_le hr.1
  have hu : ContinuousOn u (Icc a b) := fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
  -- the two comparison functions `r·u ∓ M·r²/2`
  have key : ∀ s : ℝ, ∀ r ∈ Icc a b,
      HasDerivAt (fun r => r * u r + s * r ^ 2 / 2) (r * (du r + u r / r + s)) r := by
    intro s r hr
    have h1 : HasDerivAt (fun r : ℝ => r * u r) (1 * u r + r * du r) r :=
      (hasDerivAt_id r).mul (hderiv r hr)
    have h2 : HasDerivAt (fun r : ℝ => s * r ^ 2 / 2) (s * (2 * r) / 2) r := by
      have h3 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      exact (h3.const_mul s).div_const 2
    convert h1.add h2 using 1
    have := (hpos r hr).ne'
    field_simp
    ring
  have hcont : ∀ s : ℝ, ContinuousOn (fun r => r * u r + s * r ^ 2 / 2) (Icc a b) := fun s r hr =>
    (key s r hr).continuousAt.continuousWithinAt
  have hint : interior (Icc a b) ⊆ Icc a b := interior_subset
  have hanti : AntitoneOn (fun r => r * u r + -M * r ^ 2 / 2) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) (hcont (-M))
    · exact fun r hr => (key (-M) r (hint hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(key (-M) r (hint hr)).deriv]
      have := (abs_le.mp (hvol r (hint hr))).2
      exact mul_nonpos_of_nonneg_of_nonpos (hpos r (hint hr)).le (by linarith)
  have hmono : MonotoneOn (fun r => r * u r + M * r ^ 2 / 2) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (hcont M)
    · exact fun r hr => (key M r (hint hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(key M r (hint hr)).deriv]
      have := (abs_le.mp (hvol r (hint hr))).1
      exact mul_nonneg (hpos r (hint hr)).le (by linarith)
  intro r hr
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have h1 := hanti hr hb hr.2
  have h2 := hmono hr hb hr.2
  simp only at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- The von Mises stress when the axial stress is the mean of the other two. -/
theorem vonMises_planeStrain {σr σt : ℝ} (h : σr ≤ σt) :
    vonMises σr σt ((σr + σt) / 2) = Real.sqrt 3 / 2 * (σt - σr) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ((σr - σt) ^ 2 + (σt - (σr + σt) / 2) ^ 2 + ((σr + σt) / 2 - σr) ^ 2) / 2 =
      (Real.sqrt 3 / 2 * (σt - σr)) ^ 2 := by
    rw [mul_pow, div_pow, h3]
    ring
  unfold vonMises
  rw [hsq, Real.sqrt_sq (mul_nonneg (by positivity) (sub_nonneg.mpr h))]

/-- **C3 (triaxiality and principal stress in the wall).** With the axial stress the mean of
the radial and hoop stresses and `σr < σt`, the von Mises stress is `σe = (√3/2)(σt − σr)`, and

    σm/σe = 1/√3 + σr/σe,        σt/σe = 2/√3 + σr/σe.

The stress state at a point of the wall, as far as a multiaxial ductility rule sees it, is
fixed by the one ratio `σr/σe`. -/
theorem cylinder_triaxiality {σr σt : ℝ} (h : σr < σt) :
    vonMises σr σt ((σr + σt) / 2) = Real.sqrt 3 / 2 * (σt - σr) ∧
      (σr + σt + (σr + σt) / 2) / 3 / vonMises σr σt ((σr + σt) / 2) =
        1 / Real.sqrt 3 + σr / vonMises σr σt ((σr + σt) / 2) ∧
      σt / vonMises σr σt ((σr + σt) / 2) =
        2 / Real.sqrt 3 + σr / vonMises σr σt ((σr + σt) / 2) := by
  have hv := vonMises_planeStrain h.le
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : 0 < σt - σr := sub_pos.mpr h
  refine ⟨hv, ?_, ?_⟩
  · rw [hv]
    field_simp
    nlinarith [h3']
  · rw [hv]
    field_simp
    nlinarith [h3']

/-- **C4 (the multiaxial ductility factor in the wall, and at a free surface).** With the
stress state of `C3`, hoop stress `σr + (2/√3)σe` and mean stress `σr + σe/√3`, Spindler's
factor is

    exp( −(2/√3 − 1)·p − ((√3 − 1)/2)·q − (p + 3q/2)·σr/σe ).

At a surface with no pressure on it `σr = 0` and the factor is one number, fixed by `p` and
`q`: it does not depend on the wall thickness, the creep exponent, or the presence or the
strength of a layer. Where the radial stress is compressive, the factor is at least that number if
`p + 3q/2 ≥ 0`. `C4b` shows that this holds at every radius when the pressure is inside. -/
theorem spindler_cylinder {p q σr σe : ℝ} (hσe : 0 < σe) :
    spindler p q (σr + 2 / Real.sqrt 3 * σe) (σr + σe / Real.sqrt 3) σe =
        Real.exp (-(2 / Real.sqrt 3 - 1) * p - (Real.sqrt 3 - 1) / 2 * q -
          (p + 3 * q / 2) * (σr / σe)) ∧
      (0 ≤ p + 3 * q / 2 → σr ≤ 0 →
        Real.exp (-(2 / Real.sqrt 3 - 1) * p - (Real.sqrt 3 - 1) / 2 * q) ≤
          spindler p q (σr + 2 / Real.sqrt 3 * σe) (σr + σe / Real.sqrt 3) σe) := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfirst : spindler p q (σr + 2 / Real.sqrt 3 * σe) (σr + σe / Real.sqrt 3) σe =
      Real.exp (-(2 / Real.sqrt 3 - 1) * p - (Real.sqrt 3 - 1) / 2 * q -
        (p + 3 * q / 2) * (σr / σe)) := by
    unfold spindler
    congr 1
    field_simp
    linear_combination (q * σe) * h3'
  refine ⟨hfirst, fun hpq hσr => ?_⟩
  rw [hfirst]
  apply Real.exp_le_exp.mpr
  have : (p + 3 * q / 2) * (σr / σe) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hpq (div_nonpos_of_nonpos_of_nonneg hσr hσe.le)
  linarith

/-- **C5 (the steady state of a graded wall).** Let the von Mises stress be
`σe(r) = c·κ(r)·r^(−2/n)`, which is what Norton creep of strength `κ(r)` needs to give the
creep rate `cⁿ/r²` that `C2` requires, and let the radial stress obey equilibrium,
`σr' = (2/√3)·σe/r`. Then for every radius

    σr(r) − σr(a) = (2/√3)·c·∫ₐʳ κ(s)·s^(−2/n − 1) ds,

and, with `W` that integral over the whole wall and `W ≠ 0`,

    σe(r) = (√3/2)·(σr(b) − σr(a))·κ(r)·r^(−2/n) / W.

`σr(b) − σr(a)` is the internal less the external pressure. The wall enters the stress at any
point only through `W` and the local strength. -/
theorem cylinder_steady_state {a b n c : ℝ} {κ σr σe : ℝ → ℝ} (ha : 0 < a)
    (hκ : ContinuousOn κ (Icc a b))
    (hσe : ∀ r ∈ Icc a b, σe r = c * κ r * r ^ (-(2 / n)))
    (hderiv : ∀ r ∈ Icc a b, HasDerivAt σr (2 / Real.sqrt 3 * σe r / r) r) :
    (∀ r ∈ Icc a b,
        σr r - σr a = 2 / Real.sqrt 3 * c * ∫ s in a..r, κ s * s ^ (-(2 / n) - 1)) ∧
      ((∫ s in a..b, κ s * s ^ (-(2 / n) - 1)) ≠ 0 → ∀ r ∈ Icc a b,
        σe r = Real.sqrt 3 / 2 * (σr b - σr a) * (κ r * r ^ (-(2 / n))) /
          ∫ s in a..b, κ s * s ^ (-(2 / n) - 1)) := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdrop : ∀ r ∈ Icc a b,
      σr r - σr a = 2 / Real.sqrt 3 * c * ∫ s in a..r, κ s * s ^ (-(2 / n) - 1) := by
    intro r hr
    have hsub : Icc a r ⊆ Icc a b := Icc_subset_Icc le_rfl hr.2
    have hd : ∀ s ∈ uIcc a r,
        HasDerivAt σr (2 / Real.sqrt 3 * c * (κ s * s ^ (-(2 / n) - 1))) s := by
      intro s hs
      rw [uIcc_of_le hr.1] at hs
      have hspos : 0 < s := ha.trans_le hs.1
      convert hderiv s (hsub hs) using 1
      rw [hσe s (hsub hs), Real.rpow_sub_one hspos.ne']
      field_simp
    have hcont : ContinuousOn (fun s => κ s * s ^ (-(2 / n) - 1)) (uIcc a r) := by
      rw [uIcc_of_le hr.1]
      refine (hκ.mono hsub).mul (continuousOn_id.rpow_const fun s hs => Or.inl ?_)
      exact (ha.trans_le hs.1).ne'
    have hint : IntervalIntegrable (fun s => 2 / Real.sqrt 3 * c * (κ s * s ^ (-(2 / n) - 1)))
        MeasureTheory.volume a r :=
      (continuousOn_const.mul hcont).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  refine ⟨hdrop, fun hW r hr => ?_⟩
  have hb : b ∈ Icc a b := ⟨hr.1.trans hr.2, le_rfl⟩
  have hc := hdrop b hb
  rw [hσe r hr, hc]
  field_simp

/-- **C6 (a uniform ring, and the wall as bars in parallel).** Over a ring from `a` to `b`
the integral of `C5` with `κ = 1` is

    ∫ₐᵇ s^(−2/n − 1) ds = (n/2)·(a^(−2/n) − b^(−2/n)).

A wall of uniform rings with strengths `κⱼ` therefore has `W = Σ wⱼκⱼ` with these shares
`wⱼ`, and each ring carries the reduced stress `σe·r^(2/n) = c·κⱼ`: the steady state of bars
in parallel (`M4`), to which `G1` to `G4` and `D5` apply as they stand. In a thin wall the
shares tend to the thicknesses of the rings over the radius. -/
theorem ring_weight {a b n : ℝ} (ha : 0 < a) (hab : a ≤ b) (hn : 0 < n) :
    ∫ s in a..b, s ^ (-(2 / n) - 1) = n / 2 * (a ^ (-(2 / n)) - b ^ (-(2 / n))) := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => (not_le.mpr ha) h.1
  have hne : -(2 / n) - 1 ≠ -1 := by
    have : 0 < 2 / n := by positivity
    linarith
  rw [integral_rpow (Or.inr ⟨hne, h0⟩)]
  have h1 : -(2 / n) - 1 + 1 = -(2 / n) := by ring
  rw [h1]
  field_simp
  ring

/-- **C7 (a graded layer at a free surface does not raise the triaxiality).** Under the
conditions of `C5` with `c ≥ 0`, let the outer surface be free, `σr(b) = 0`, and let the
strength not fall towards it from the radius `r`: `κ(r) ≤ κ(s)` for `s` between `r` and `b`.
Then

    σr(r) ≤ −(n/√3)·c·κ(r)·(r^(−2/n) − b^(−2/n)),

the radial stress of a uniform ring of the local strength. Divided by `σe(r)`, the ratio that
fixes the triaxiality in `C3` is at most `−(n/√3)(1 − (r/b)^(2/n))`, its value in a wall with
no layer at all: a layer that hardens towards the surface lowers the triaxiality within
itself, and at the surface changes nothing. -/
theorem graded_layer_radial_le {a b n c r : ℝ} {κ σr σe : ℝ → ℝ} (ha : 0 < a) (hn : 0 < n)
    (hc : 0 ≤ c) (hκ : ContinuousOn κ (Icc a b))
    (hσe : ∀ r ∈ Icc a b, σe r = c * κ r * r ^ (-(2 / n)))
    (hderiv : ∀ r ∈ Icc a b, HasDerivAt σr (2 / Real.sqrt 3 * σe r / r) r)
    (hr : r ∈ Icc a b) (hfree : σr b = 0) (hup : ∀ s ∈ Icc r b, κ r ≤ κ s) :
    σr r ≤ -(n / Real.sqrt 3) * (c * κ r) * (r ^ (-(2 / n)) - b ^ (-(2 / n))) := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrpos : 0 < r := ha.trans_le hr.1
  have hsub : Icc r b ⊆ Icc a b := Icc_subset_Icc hr.1 le_rfl
  have hb : b ∈ Icc r b := ⟨hr.2, le_rfl⟩
  have hdrop := (cylinder_steady_state (n := n) (c := c) hrpos (hκ.mono hsub)
    (fun s hs => hσe s (hsub hs)) (fun s hs => hderiv s (hsub hs))).1 b hb
  have hpow : ContinuousOn (fun s : ℝ => s ^ (-(2 / n) - 1)) (Icc r b) :=
    continuousOn_id.rpow_const fun s hs => Or.inl (hrpos.trans_le hs.1).ne'
  have hmono : ∫ s in r..b, κ r * s ^ (-(2 / n) - 1) ≤ ∫ s in r..b, κ s * s ^ (-(2 / n) - 1) := by
    apply intervalIntegral.integral_mono_on hr.2
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2]
      exact continuousOn_const.mul hpow
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hr.2]
      exact (hκ.mono hsub).mul hpow
    · intro s hs
      exact mul_le_mul_of_nonneg_right (hup s hs)
        (Real.rpow_nonneg (hrpos.trans_le hs.1).le _)
  rw [intervalIntegral.integral_const_mul, ring_weight hrpos hr.2 hn] at hmono
  rw [hfree] at hdrop
  have hfac : 0 ≤ 2 / Real.sqrt 3 * c := by positivity
  have := mul_le_mul_of_nonneg_left hmono hfac
  have hgoal : -(n / Real.sqrt 3) * (c * κ r) * (r ^ (-(2 / n)) - b ^ (-(2 / n))) =
      -(2 / Real.sqrt 3 * c * (κ r * (n / 2 * (r ^ (-(2 / n)) - b ^ (-(2 / n)))))) := by
    field_simp
  rw [hgoal]
  linarith

end Part4
