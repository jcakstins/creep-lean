module

public import CrackTipEnergy.Envelope
public import CrackTipEnergy.MaterialLine
public import CrackTipEnergy.Flux
public import CrackTipEnergy.ElasticField
public import CrackTipEnergy.Lines
public import CrackTipEnergy.Divergence
public import CrackTipEnergy.ForceFunction
public import CrackTipEnergy.PlaneProblem
public import CrackTipEnergy.CutOff
public import CrackTipEnergy.Ring
public import CrackTipEnergy.Rotation
public import CrackTipEnergy.MeanFlux
public import CrackTipEnergy.PlaneFlux
public import CrackTipEnergy.Example

/-!
# Energy that reaches the tip of a crack growing in a creeping solid (DRAFT)

Steady growth at the speed `v`, no inertia. A point `(x, y)` is seen from the tip, the crack lies on
`y = 0, x < 0` and grows towards positive `x`. The solid is elastic and creeps by a power law with
the exponent `n`.

**Anti-plane shear.** The plane is `ℂ`. A stress `(τ_xz, τ_yz)` or a strain `(γ_xz, γ_yz)` is one
complex number, `τ_xz + i·τ_yz`. The strain is `τ/μ + c`, with the shear modulus `μ` and the creep
strain `c`, and creep follows `ċ = A·|τ|^(n-1)·τ`.

* `energyFlux_tendsto_zero` (T1): if `n ≥ 3` and the stress has an envelope of finite dissipation,
  no energy reaches the tip.
* `energyFlux_tendsto_K` (T2): for `1 < n < 3` the same conditions admit a tip that takes up
  `K²/(2μ)`, so `n ≥ 3` cannot be left out of T1.

Equilibrium and compatibility are not needed for T1 and are not assumed. T2 therefore does not say
that its field is the solution for a real crack.

**Loading in the plane**, the opening mode and any mixture with in-plane shear. The conditions are
in `IsPlaneCrack` and `IsPlaneEnvelope`.

* `meanFlux_tendsto_zero` (T3a): if `n ≥ 3`, the mean of the energy flux over the circles between
  `r/2` and `r` vanishes with `r`.
* `planeFlux_limit_eq_zero` (T3b): so if the flux has a limit at the tip, the limit is zero.
* `planeFlux_tendsto_zero` (T3c): if the flux does not increase towards the tip, it vanishes there.

The flux contains `∂u_y/∂x` and with it the rotation, which the strains do not bound. Vertical
equilibrium and faces without normal traction give a force function (`exists_force`). With it the
rotation is part of a divergence (`hasFDerivAt_jacobian`), whose integral is zero
(`integral_rotPart`).

The files:

* `CrackTipEnergy.Envelope`: the conditions of T1, and the bound of the stress.
* `CrackTipEnergy.MaterialLine`: the creep strain along a line of material.
* `CrackTipEnergy.Flux`: the energy flux in anti-plane shear, and T1.
* `CrackTipEnergy.ElasticField`: the elastic field with the creep strain that it leaves behind, and
  T2.
* `CrackTipEnergy.Lines`: functions of the plane on the lines parallel to the axes.
* `CrackTipEnergy.Divergence`, `CrackTipEnergy.ForceFunction`: a divergence without net sum, and the
  force function.
* `CrackTipEnergy.PlaneProblem`: the fields and the conditions of T3.
* `CrackTipEnergy.CutOff`, `CrackTipEnergy.Ring`, `CrackTipEnergy.Rotation`: the weight, the flux in
  a ring, and the part of it with the rotation.
* `CrackTipEnergy.MeanFlux`, `CrackTipEnergy.PlaneFlux`: the mean flux at a small radius, and T3.
* `CrackTipEnergy.Example`: fields that meet the conditions of the theorems.

Status: every statement is **proved** (no `sorry`).
-/
