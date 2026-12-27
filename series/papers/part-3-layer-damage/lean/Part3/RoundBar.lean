module

public import Part3.Multiaxial

/-!
# Radial and hoop stress in a round test bar with a layer

A solid round bar of radius `b` in tension, whose creep strength varies with depth: a
carburised layer on the bulk. Bars in parallel (Part II and `Damage.lean`)
give each slice an axial stress only. In a round bar the slices also hold each other in the
radial and hoop directions, so a slice that contracts sideways more than its neighbour sets up
radial stress `σr` and hoop stress `σt`; equilibrium is `r·σr' = σt − σr`.

* With one axial strain rate over the section and no change of volume, every point has the
  same sideways contraction, half the axial rate (`T1`).
* The flow rule then gives `σr = σt`, equilibrium makes both constant, and a free surface makes
  both zero: when the strain rates are creep rates alone, as in the steady state, every slice
  is in uniaxial tension, whatever the grading (`T2`). Its triaxiality is one third and
  Spindler's ductility factor is one (`T3`). `T5` puts `T1` and `T2` together for the full
  equations, and `T6` checks that the uniaxial state solves them.
* Before the steady state the slices differ in inelastic strain. Let that strain have come with a
  sideways contraction of half, as in uniaxial flow, while elastic strain contracts by Poisson's
  ratio `ν`. The hoop stress of a thin layer on a core in uniaxial tension is then
  `−(1 − 2ν)/(2 − ν)` times the axial stress it carries above the core (`T4`): compressive when
  the layer carries more. Once the layer creeps under a hoop stress its contraction is no longer
  half, and `T4` no longer holds.

| Part | Content |
|---|---|
| T | a round test bar with a graded layer |

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set

open Part1 Part2

namespace Part3

/-! ## Part T — a round test bar with a graded layer -/

/-- A continuous function whose derivative is zero except on a countable set is constant. -/
theorem eq_of_deriv_zero_off_countable {f : ℝ → ℝ} {a b : ℝ} {J : Set ℝ} (hJ : J.Countable)
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hd : ∀ r ∈ Ioo a b \ J, HasDerivAt f 0 r) :
    f b = f a := by
  have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ => 0) hab hJ hf hd
    (by simp)
  rw [intervalIntegral.integral_zero] at h
  linarith

/-- **T1 (one sideways contraction).** Let `u` be the radial displacement rate in a solid bar
of radius `b`, continuous up to the axis, and let the axial strain rate `e` be the same at
every radius. If there is no change of volume, `u' + u/r + e = 0`, except at the radii `J` where the
material jumps (countably many), then

    u(r) = −e·r/2,    so    u'(r) = u(r)/r = −e/2:

the radial and hoop strain rates are both half the axial rate with the sign changed, at every such
radius, whatever the bar is made of. -/
theorem bar_sideways_contraction {b e : ℝ} {u du : ℝ → ℝ} {J : Set ℝ} (hJ : J.Countable)
    (hcont : ContinuousOn u (Icc 0 b))
    (hderiv : ∀ r ∈ Ioo 0 b \ J, HasDerivAt u (du r) r)
    (hvol : ∀ r ∈ Ioo 0 b \ J, du r + u r / r + e = 0) :
    (∀ r ∈ Ioc 0 b, u r = -e * r / 2) ∧
      ∀ r ∈ Ioo 0 b \ J, du r = -e / 2 ∧ u r / r = -e / 2 := by
  -- `g(r) = r·u(r) + e·r²/2` has zero derivative inside and is continuous up to both ends
  have key : ∀ r ∈ Ioo 0 b \ J, HasDerivAt (fun r => r * u r + e * r ^ 2 / 2) 0 r := by
    intro r hr
    rw [show (0 : ℝ) = r * (du r + u r / r + e) by rw [hvol r hr, mul_zero]]
    have h1 : HasDerivAt (fun r : ℝ => r * u r) (1 * u r + r * du r) r :=
      (hasDerivAt_id r).mul (hderiv r hr)
    have h2 : HasDerivAt (fun r : ℝ => e * r ^ 2 / 2) (e * (2 * r) / 2) r := by
      have h3 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      exact (h3.const_mul e).div_const 2
    convert h1.add h2 using 1
    have := hr.1.1.ne'
    field_simp
    ring
  have hg : ContinuousOn (fun r => r * u r + e * r ^ 2 / 2) (Icc 0 b) :=
    (continuousOn_id.mul hcont).add (by fun_prop)
  have hu : ∀ r ∈ Ioc 0 b, u r = -e * r / 2 := by
    intro r hr
    have h1 := eq_of_deriv_zero_off_countable hJ hr.1.le (hg.mono (Icc_subset_Icc_right hr.2))
      fun s hs => key s ⟨⟨hs.1.1, hs.1.2.trans_le hr.2⟩, hs.2⟩
    have h3 : r * (u r + e * r / 2) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h hr.1.ne'
    · linarith
  refine ⟨hu, fun r hr => ?_⟩
  have h1 := hu r ⟨hr.1.1, hr.1.2.le⟩
  have h2 : u r / r = -e / 2 := by
    rw [h1]
    have := hr.1.1.ne'
    field_simp
  exact ⟨by linarith [hvol r hr], h2⟩

/-- **T2 (the steady state of a round bar is uniaxial).** Let the radial stress obey
equilibrium: it is continuous, `r·σr' = σt − σr` except at the radii `J` where the material jumps
(countably many), and there is no load on the surface, `σr(b) = 0`. Let the radial and
hoop creep rates `er`, `et` follow the flow rule, `er − et = λ·(σr − σt)` with `λ > 0` (for
the Levy-Mises rule `λ` is three halves of the equivalent creep rate over the von Mises
stress), and let them be equal, which is what `T1` gives when the strain rates are creep rates
alone. Then the radial stress is zero at every radius, and the hoop stress at every radius but
those of `J`. Every slice is in uniaxial tension, for any variation of the creep law with depth,
jumps included. -/
theorem bar_steady_uniaxial {b : ℝ} {σr σt dσr lam er et : ℝ → ℝ} {J : Set ℝ} (hJ : J.Countable)
    (hcont : ContinuousOn σr (Ioc 0 b))
    (hderiv : ∀ r ∈ Ioo 0 b \ J, HasDerivAt σr (dσr r) r)
    (heq : ∀ r ∈ Ioo 0 b \ J, r * dσr r = σt r - σr r)
    (hlam : ∀ r ∈ Ioc 0 b \ J, 0 < lam r)
    (hflow : ∀ r ∈ Ioc 0 b \ J, er r - et r = lam r * (σr r - σt r))
    (hrates : ∀ r ∈ Ioc 0 b \ J, er r = et r)
    (hfree : σr b = 0) :
    (∀ r ∈ Ioc 0 b, σr r = 0) ∧ ∀ r ∈ Ioc 0 b \ J, σt r = 0 := by
  have hsame : ∀ r ∈ Ioc 0 b \ J, σr r = σt r := by
    intro r hr
    have h1 : lam r * (σr r - σt r) = 0 := by rw [← hflow r hr, hrates r hr, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (hlam r hr).ne'
    · linarith
  have hflat : ∀ r ∈ Ioo 0 b \ J, HasDerivAt σr 0 r := by
    intro r hr
    have h1 : r * dσr r = 0 := by
      rw [heq r hr, hsame r ⟨Ioo_subset_Ioc_self hr.1, hr.2⟩, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hr.1.1.ne'
    · exact h ▸ hderiv r hr
  have hzero : ∀ r ∈ Ioc 0 b, σr r = 0 := by
    intro r hr
    rw [← hfree]
    exact (eq_of_deriv_zero_off_countable hJ hr.2
      (hcont.mono fun s hs => ⟨hr.1.trans_le hs.1, hs.2⟩)
      fun s hs => hflat s ⟨⟨hr.1.trans hs.1.1, hs.1.2⟩, hs.2⟩).symm
  exact ⟨hzero, fun r hr => by rw [← hsame r hr, hzero r hr.1]⟩

/-- **T3 (uniaxial tension, as a ductility rule sees it).** With no radial or hoop stress and
an axial stress `σ > 0`, the von Mises stress is `σ`, the triaxiality is one third, and
Spindler's factor is one for any constants: the multiaxial ductility is the uniaxial one. -/
theorem uniaxial_state {p q σ : ℝ} (hσ : 0 < σ) :
    vonMises 0 0 σ = σ ∧ (0 + 0 + σ) / 3 / vonMises 0 0 σ = 1 / 3 ∧
      spindler p q σ ((0 + 0 + σ) / 3) (vonMises 0 0 σ) = 1 := by
  have hvm : vonMises 0 0 σ = σ := by
    unfold vonMises
    have : (((0 : ℝ) - 0) ^ 2 + (0 - σ) ^ 2 + (σ - 0) ^ 2) / 2 = σ ^ 2 := by ring
    rw [this, Real.sqrt_sq hσ.le]
  refine ⟨hvm, ?_, ?_⟩
  · rw [hvm]
    field_simp
    ring
  · rw [hvm]
    unfold spindler
    have : p * (1 - σ / σ) + q * (1 / 2 - 3 * ((0 + 0 + σ) / 3) / (2 * σ)) = 0 := by
      field_simp
      ring
    rw [this, Real.exp_zero]

/-- **T4 (hoop stress in a thin layer after uniaxial flow).** A thin layer on a core in
uniaxial tension `σB`. Both have modulus `E` and Poisson's ratio `ν`; the core has an axial
inelastic strain `eB` and the layer `eL`, each with a sideways contraction of half, as strain
from uniaxial flow has. The layer
is too thin to load the core sideways, so its radial stress is zero and it takes the axial
and hoop strain of the core:

    (σz − ν·σt)/E + eL = σB/E + eB,        (σt − ν·σz)/E − eL/2 = −ν·σB/E − eB/2.

Then

    σt = −(1 − 2ν)/(2 − ν) · (σz − σB),      σz − σB = (1 − ν/2)/(1 − ν²) · E·(eB − eL).

A layer that carries more axial stress than the core is in hoop compression, by 0.235 of the
difference for `ν = 0.3`, and not at all for `ν = 1/2`. -/
theorem thin_layer_hoop {E ν σz σt σB eL eB : ℝ} (hE : 0 < E) (hν : -1 < ν) (hν' : ν < 1)
    (haxial : (σz - ν * σt) / E + eL = σB / E + eB)
    (hhoop : (σt - ν * σz) / E - eL / 2 = -ν * σB / E - eB / 2) :
    σt = -(1 - 2 * ν) / (2 - ν) * (σz - σB) ∧
      σz - σB = (1 - ν / 2) / (1 - ν ^ 2) * (E * (eB - eL)) := by
  have h1 : σz - ν * σt + E * eL = σB + E * eB := by
    have := haxial
    field_simp at this
    linarith
  have h2 : σt - ν * σz - E * eL / 2 = -ν * σB - E * eB / 2 := by
    have := hhoop
    field_simp at this
    linarith
  have h2ν : (2 : ℝ) - ν ≠ 0 := by linarith
  have h1ν : (1 : ℝ) - ν ^ 2 ≠ 0 := by nlinarith
  constructor
  · field_simp
    linear_combination h1 + 2 * h2
  · have h3 : (σz - σB) * (1 - ν ^ 2) = (1 - ν / 2) * (E * (eB - eL)) := by
      linear_combination h1 + ν * h2
    rw [div_mul_eq_mul_div, eq_div_iff h1ν]
    exact h3

/-- **T5 (the steady state of a round bar is uniaxial, from the full equations).** A solid bar of
radius `b` creeps steadily at the axial rate `e`. At the radius `r` the creep rates follow the
Levy-Mises rule with the factor `lam r > 0`, that is `lam·(σ − σm)` for each principal stress
with the mean stress `σm = (σr + σt + σz)/3`. The radial and hoop rates come from the radial
velocity `u`, as `u'` and `u/r`, and the axial rate is `e` at every radius. With equilibrium and
an unloaded surface the radial and hoop stresses are zero. The creep law may jump at countably many
radii `J`, as at the edge of a layer: there only the velocity and the radial stress have to be
continuous. The equality of the radial and hoop rates that `T2` assumes is a consequence. -/
theorem bar_steady_uniaxial_full {b e : ℝ} {σr σt σz dσr lam u : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.Countable) (hcont : ContinuousOn σr (Ioc 0 b))
    (hσ : ∀ r ∈ Ioo 0 b \ J, HasDerivAt σr (dσr r) r)
    (heq : ∀ r ∈ Ioo 0 b \ J, r * dσr r = σt r - σr r) (hfree : σr b = 0)
    (hlam : ∀ r ∈ Ioc 0 b \ J, 0 < lam r) (hu : ContinuousOn u (Icc 0 b))
    (hradial : ∀ r ∈ Ioo 0 b \ J,
      HasDerivAt u (lam r * (σr r - (σr r + σt r + σz r) / 3)) r)
    (hhoop : ∀ r ∈ Ioc 0 b \ J, u r / r = lam r * (σt r - (σr r + σt r + σz r) / 3))
    (haxial : ∀ r ∈ Ioc 0 b \ J, e = lam r * (σz r - (σr r + σt r + σz r) / 3)) :
    (∀ r ∈ Ioc 0 b, σr r = 0) ∧ ∀ r ∈ Ioc 0 b \ J, σt r = 0 := by
  have hvol : ∀ r ∈ Ioc 0 b \ J,
      lam r * (σr r - (σr r + σt r + σz r) / 3) + u r / r + e = 0 := by
    intro r hr
    rw [hhoop r hr, haxial r hr]
    ring
  have hT1 := (bar_sideways_contraction hJ hu hradial
    fun r hr => hvol r ⟨Ioo_subset_Ioc_self hr.1, hr.2⟩).1
  refine bar_steady_uniaxial hJ hcont hσ heq hlam
    (er := fun r => lam r * (σr r - (σr r + σt r + σz r) / 3))
    (et := fun r => lam r * (σt r - (σr r + σt r + σz r) / 3)) (fun r _ => by ring)
    (fun r hr => ?_) hfree
  have h1 := hvol r hr
  have h2 : u r / r = -e / 2 := by
    rw [hT1 r hr.1]
    have := hr.1.1.ne'
    field_simp
  rw [← hhoop r hr]
  linarith

/-- **T6 (the uniaxial state is a steady state).** Conversely, at the radius `r` let `s > 0` be the
uniaxial stress at which the material there creeps at the rate `e`. The state `σr = σt = 0`,
`σz = s` obeys equilibrium. Its von Mises stress is `s`, and with the Levy-Mises factor
`3·e/(2·s)` its radial, hoop and axial creep rates are `−e/2`, `−e/2` and `e`: those of the
velocity `u = −e·r/2`. -/
theorem uniaxial_is_steady {e r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    vonMises 0 0 s = s ∧
      3 * e / (2 * s) * (0 - (0 + 0 + s) / 3) = -e / 2 ∧ (-e * r / 2) / r = -e / 2 ∧
      HasDerivAt (fun x : ℝ => -e * x / 2) (-e / 2) r ∧
      3 * e / (2 * s) * (s - (0 + 0 + s) / 3) = e := by
  refine ⟨(uniaxial_state (p := 0) (q := 0) hs).1, ?_, ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
  · simpa using ((hasDerivAt_id r).const_mul (-e)).div_const 2
  · field_simp
    ring

end Part3
