module

public import Mathlib

/-!
# Topic 1 — model definitions  (AUDIT THIS FILE)

A theorem is only as meaningful as the definitions it uses. Every modelling choice for Topic 1
is in this file. `docs/topic1-review.md` records how each choice was checked against public
descriptions of R5 Volume 2/3 (R5 itself is not public), and what could not be checked.

## Physical setting

One point of a component during a creep dwell (hold period) of length `T`. At the start of the
dwell the stress is `σ₀`. Creep strain accumulates at rate `ε̇ = f(σ)` and the stress relaxes
with elastic follow-up factor `Z`:

    dσ/dt = −(E / Z) · (f(σ) − f(σref)).

`σref` is the stress sustained by the primary (load-controlled) loading. Public descriptions of
R5 use the rupture reference stress for it.

* No primary load, `σref = 0` (`IsDwell`): the classical `dσ/dt = −(E/Z)·f(σ)`. The creep
  strain over the dwell is `Z·(σ₀ − σ)/E`.
* With primary load (`IsFloorDwell`): the stress cannot relax below `σref`, and the creep
  strain is the forward creep `f(σref)·t` plus `Z·(σ₀ − σ)/E`.

`Z = 1` is pure relaxation; `Z → ∞` is constant stress. With a strain-hardening creep law the
creep rate also depends on the accumulated creep strain (`IsSHDwell`).

Damage is ductility exhaustion, `d_c = ∫ ε̇ / ε_f(ε̇, σ) dt`, with `ε̇` the instantaneous
creep strain rate. `Z` does not appear in the integrand.

## Conventions

* `E` is the modulus in the relaxation equation. For a multiaxial stress state R5 works with
  the von Mises equivalent stress and creep strain and uses `Ē = 3E/(2(1+ν))`; read `E` as
  `Ē`, and `σ`, `ε` as the equivalent quantities.
* R5's ductility uses the maximum principal stress and a multiaxial factor that multiplies
  the whole expression. When the stress state relaxes proportionally (all components in a
  fixed ratio) the maximum principal stress is a fixed multiple of the equivalent stress and
  the factor is a constant. Both are then part of the constants `C`, `εL` and `C₂` below.
* Units are any consistent set (e.g. MPa, h). Nothing here assumes SI.
* Real exponents use Mathlib's `x ^ y` for real `y` (`Real.rpow`). It behaves as expected for
  `x > 0`. For `x ≤ 0` it follows conventions (`0 ^ y = 0` for `y ≠ 0`), and division by zero
  gives zero. The theorems only rely on positive stresses and ductilities, and say so through
  their hypotheses.
* An ODE solution is stated in *right-derivative* form plus continuity on `[0, T]`. This is
  the standard Mathlib form for forward-in-time results, and any classical C¹ solution
  satisfies it.
-/

@[expose] public section

open Set

namespace CreepLean

/-! ## Creep laws -/

/-- **Norton (power-law) creep rate** `ε̇ = A·σⁿ` for `σ ≥ 0`. It is extended to compressive
stress as an odd function, `ε̇ = −A·|σ|ⁿ`, so the law is monotone on the whole real line.
(`A * σ ^ n` alone would not be: Lean's real power of a negative number is not odd.) -/
noncomputable def norton (A n σ : ℝ) : ℝ :=
  if 0 ≤ σ then A * σ ^ n else -(A * (-σ) ^ n)

/-- **Closed-form Norton relaxation** under constant elastic follow-up `Z`:

    σ(t) = (σ₀^(1−n) + (n−1)·(E·A/Z)·t)^(1/(1−n)).

It is the solution only for `n > 1`, `σ₀ > 0` and `t ≥ 0`; statement `A4` says so. Outside
that range the formula is not meaningful and no theorem uses it. -/
noncomputable def nortonRelax (E A n Z σ₀ t : ℝ) : ℝ :=
  (σ₀ ^ (1 - n) + (n - 1) * (E * A / Z) * t) ^ (1 / (1 - n))

/-- **Norton relaxation on the "creep clock"** `u = A·t`. The relaxed stress depends on the
creep coefficient `A` and the time `t` only through their product:
`nortonRelax E A n Z σ₀ t = relaxClock E n Z σ₀ (A·t)` (statement `F0`). -/
noncomputable def relaxClock (E n Z σ₀ u : ℝ) : ℝ :=
  (σ₀ ^ (1 - n) + (n - 1) * (E / Z) * u) ^ (1 / (1 - n))

/-! ## Dwell (stress relaxation with elastic follow-up) -/

/-- `IsDwell E Z f σ₀ T σ` : the function `σ` is the stress history of a creep dwell of length
`T` that starts at `σ₀` and relaxes under a (possibly time-varying) follow-up factor `Z(t)`:

    dσ/dt = −(E / Z(t)) · f(σ(t))      for 0 ≤ t < T  (right derivative),
    σ continuous on [0, T],  σ(0) = σ₀.

A constant follow-up factor `Z` is written `IsDwell E (fun _ => Z) f σ₀ T σ`.

Every theorem assumes `Z(t) > 0`. Because the equation is imposed at every instant as a right
derivative, a follow-up factor that changes in steps must take its new value at the instant
of the step. -/
structure IsDwell (E : ℝ) (Z : ℝ → ℝ) (f : ℝ → ℝ) (σ₀ T : ℝ) (σ : ℝ → ℝ) : Prop where
  init : σ 0 = σ₀
  cont : ContinuousOn σ (Icc 0 T)
  deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt σ (-(E / Z t) * f (σ t)) (Ici t) t

/-- **Relaxation with primary load**: only the creep rate *in excess of* the rate at the
primary-load stress `σss` relaxes the stress,

    dσ/dt = −(E / Zs) · (f(σ) − f(σss)).

Public tutorial notes on R5 Volume 2/3, and a published reactor assessment that follows it,
integrate an equation of this form, with `σss` the rupture reference stress of the primary
loads (and, for a strain-hardening law, both creep rates taken at the same creep strain). The
follow-up factor in it is the one obtained by subtracting the creep strain due to the primary
load from the accumulated creep strain (statement `D4`). Ainsworth and Kim (2020) describe
that subtraction as an alternative definition of the follow-up factor given in R5, and write
the resulting factor `Zs`. The text of R5 is not public.

The theorems assume `σss ≤ σ₀`. When the start-of-dwell stress is below the primary-load
stress, public descriptions say R5 does not integrate this equation: it holds the stress at
`σss` for the whole dwell. That case is not modelled here. -/
def IsFloorDwell (E Zs : ℝ) (f : ℝ → ℝ) (σss σ₀ T : ℝ) (σ : ℝ → ℝ) : Prop :=
  IsDwell E (fun _ => Zs) (fun s => f s - f σss) σ₀ T σ

/-- **Strain-hardening dwell**, written for the creep strain `ε` accumulated *in this dwell*:

    dε/dt = F(σ₀ − (E/Z)·ε, ε₀ + ε)   for 0 < t < T (right derivative),     ε(0) = 0,

where `F σ e` is the creep rate at stress `σ` after total creep strain `e`, and `ε₀` is creep
strain carried in from earlier dwells (hardening memory). The stress is `σ₀ − (E/Z)·ε`.

`ε₀ = 0` models primary creep that is re-initiated at the start of the dwell. The rate may
then be infinite at `t = 0`, so the equation is only required for `t > 0`. The field `pos`
(creep strain is positive after the start) rules out the spurious solution `ε ≡ 0`, which
Lean's convention `0 ^ (−k) = 0` would otherwise admit for a power-law hardening term. -/
structure IsSHDwell (E Z : ℝ) (F : ℝ → ℝ → ℝ) (σ₀ ε₀ T : ℝ) (ε : ℝ → ℝ) : Prop where
  init : ε 0 = 0
  cont : ContinuousOn ε (Icc 0 T)
  pos : ∀ t ∈ Ioc 0 T, 0 < ε t
  deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt ε (F (σ₀ - E / Z * ε t) (ε₀ + ε t)) (Ici t) t

/-! ## Creep strain and ductility-exhaustion damage -/

/-- Creep strain accumulated over `[0, t]`: `∫₀ᵗ f(σ(s)) ds`. -/
noncomputable def creepStrain (f σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f (σ s)

/-- **SMDE ductility** (stress-modified ductility exhaustion) in its transition regime, without
shelves: `ε_f = C · ε̇^n₁ · σ^(−m₁)`. `C` lumps the temperature term at a fixed temperature.
Typically `n₁ > 0` (ductility rises with strain rate) and `m₁ ≥ 0` (ductility falls with
stress). `m₁ = 0` gives a purely rate-based ductility curve. -/
noncomputable def smde (C n₁ m₁ rate σ : ℝ) : ℝ :=
  C * rate ^ n₁ * σ ^ (-m₁)

/-- **SMDE ductility with constant lower and upper shelves**: `ε_f` clamped to `[εL, εU]`.
Intended for `εL ≤ εU`. -/
noncomputable def smdeShelved (C n₁ m₁ εL εU rate σ : ℝ) : ℝ :=
  max εL (min εU (smde C n₁ m₁ rate σ))

/-- **SMDE ductility in the form quoted from R5 Volume 2/3 Issue 3 (Revision 002)** in public
tutorial notes: the transition term bounded below by a lower branch that is itself the smaller
of a shelf value and a stress-dependent term,

    ε_f = max{ C·ε̇^n₁·σ^(−m₁),  min[ εL, C₂·σ^(−m₂) ] }.

There is no upper shelf in this form: the notes say the upper-shelf term is used when fitting
test data and is not recommended for plant assessments. One can be added with `E5a`–`E5c`. -/
noncomputable def smdeR5 (C n₁ m₁ εL C₂ m₂ rate σ : ℝ) : ℝ :=
  max (smde C n₁ m₁ rate σ) (min εL (C₂ * σ ^ (-m₂)))

/-- **Damage rate** at stress `σ` for ductility exhaustion: `ε̇ / ε_f(ε̇, σ)` with `ε̇ = f(σ)`.
`εf` is any ductility law taking (strain rate, stress). The theorems use it only where the
ductility is positive. -/
noncomputable def damageRate (εf : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  f σ / εf (f σ) σ

/-- **Creep damage accumulated over a dwell** `[0, T]`: `d_c = ∫₀ᵀ ε̇/ε_f dt`. -/
noncomputable def dwellDamage (εf : ℝ → ℝ → ℝ) (f σ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, damageRate εf f (σ t)

/-- **Per-dwell SMDE damage for Norton creep** under constant follow-up `Z`, as an explicit
function of every parameter. It is used in the sensitivity statements (Part F). -/
noncomputable def nortonSmdeDamage (E A n Z σ₀ T C n₁ m₁ : ℝ) : ℝ :=
  dwellDamage (smde C n₁ m₁) (norton A n) (nortonRelax E A n Z σ₀) T

/-- **Reference damage of a dwell.** The damage if the whole elastic follow-up strain `Z·σ₀/E`
were exhausted at the SMDE ductility of the reference strain rate `Z·σ₀/(E·T)` (that strain
spread evenly over the dwell) and the start-of-dwell stress. It contains no creep law. -/
noncomputable def dwellRefDamage (E Z σ₀ T C n₁ m₁ : ℝ) : ℝ :=
  (Z * σ₀ / E) / smde C n₁ m₁ (Z * σ₀ / (E * T)) σ₀

/-- **Master curve** for the damage of a relaxation dwell with Norton creep and SMDE ductility,
as a function of the relaxation ratio `x = σ(T)/σ₀`:
`Φ(x) = ((x^(1−n) − 1)/(n−1))^(−n₁) · ∫ₓ¹ s^(m₁ − n·n₁) ds`.
For rate-independent ductility (`n₁ = 0`, `m₁ = 0`) it is `1 − x`. Statement `F9` says that
the damage per dwell is `dwellRefDamage` times this function of the relaxation ratio. -/
noncomputable def masterCurve (n n₁ m₁ x : ℝ) : ℝ :=
  ((x ^ (1 - n) - 1) / (n - 1)) ^ (-n₁) * ∫ s in x..1, s ^ (m₁ - n * n₁)

end CreepLean
