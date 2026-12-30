# Abstract

The creep damage of a steel component whose creep rate is known only within a scatter band is
examined for materials that do not yield. One finite element solution, the band and the minimum
ductility bound the mean damage of a region for every material in the band. Under steady load and
temperature, with a ductility that depends on stress only, upper-bound creep rates give the largest
damage for one cast at a constant multiple of the reference rate. If the rate varies within the
component, they can be non-conservative: opposite a slowly creeping carburised layer on a wall free
to bend, they underestimated the damage by {{7.far_missed}} %. The bound on the creep strain at the
corner of a branched pipe was {{7.crept_ordinary_12}} % above the largest value found for creep
rates within a factor of 1.2 of the reference and {{7.crept_ordinary_2}} % for a factor of 2, or
{{7.crept_optimised_12}} % and {{7.crept_optimised_2}} % after optimisation. For the measured factor
of {{7.relax_factor}} it was of little use. Of {{7.tubes_inside_range}} tubes within the range of
the creep tests, {{7.tubes_inside_ok}} failed at strains within the limits for scatter by a factor
of {{7.sheet_width}}; outside it, {{7.tubes_outside_ok}} of {{7.tubes_outside_range}} did.{>>The
journal's limits for the abstract, the highlights, the number of words and the number of figures
were not checked, because its page does not open for a program. Please check its guide for authors.
This abstract is written for a limit of 200 words.<<}

**Keywords:** creep damage; material scatter; bounds; finite element analysis; carburisation; Type
316H stainless steel; R5

# Nomenclature

| Symbol | Meaning |
|:------------------|:----------------------------------------------------------|
| $A$, $n$ | coefficient and exponent of Norton creep |
| $a$, $b$ | bore radius and outer radius of a tube |
| $c_i$ | creep strain at point $i$ |
| $D_w$, $w_i$ | weighted creep damage, and the weight of point $i$ |
| $d$, $d_0$ | distance from the corner of the pipe, and radius of the region |
| $E$, $\nu$ | elastic modulus and Poisson's ratio |
| $F$ | scatter factor of the creep rate |
| $g_i$, $h_i$, $M_i$ | lower and upper curve of the band, and the band |
| $i$, $\varphi_i$ | integration point and its weight |
| $k$ | positive factor chosen by the analyst |
| $P$, $\sigma_P$, $u_P$, $f$ | strain or displacement to be bounded, also as a unit load; elastic stress, displacement and value of $P$ under this load |
| $Q$ | load of the component |
| $(s, r)$ | pair of stress and creep rate in the band |
| $\hat{\sigma}$, $\hat{c}$, $\hat{r}$, $\hat{u}$, $\hat{\rho}$ | stress, creep strain, creep rate and displacement of the trial solution, and residual stress of its initial creep strain |
| $T$, $t_{\mathrm{red}}$ | end of the period considered, and redistribution time |
| $\mathcal{W}$ | elastic energy of a stress field |
| $\varepsilon_f$, $\varepsilon_f^{\min}$ | creep ductility and its lower limit |
| $\sigma_N$ | tension in the carburised wall |
| $\Phi_i$, $\Phi_i^D$ | gap, without and with the damage term |
| $\omega_i$ | creep damage at point $i$ |

# 1. Introduction

The creep rate of a steel at a given stress and temperature varies between casts and tests, in one
study of Type 316H steel by a factor of 11 at nearly equal stress [@wang2016]. It is not known which
curve within the scatter describes the material of a component, and its creep rate may also vary
within the scatter with time, strain and position.

Current methods allow for the scatter by a factor on stress, strain or life, by analyses with
lower-bound and upper-bound data between which the response is assumed to lie, or by random sampling
from an assumed distribution [@boyle2013]. A reference stress, as in the R5 procedure for structures
at high temperature, requires no creep analysis of the structure, but gives an estimate for one
creep law [@boylespence1983; @webster1994]. In R5 the creep damage of a dwell is calculated by
ductility exhaustion from the initial stress, a creep law, an elastic follow-up factor and the creep
ductility [@ainsworth2006; @hughes2019]. The procedure itself was not available, and this work
relies on these public descriptions.{>>Please compare Section 6 and Table 3 with the text of R5
itself. The article says only what the public descriptions say, and it should not attribute a step
to R5 that the current issue words differently.<<}

None of these methods gives a limit for every material that is consistent with the creep data. If
the creep rate varies within a component, slower creep in one region can increase the creep strain
in another. The largest damage is then not that of the upper-bound creep law, and separate analyses
cannot establish it, because the number of materials in the band is infinite.

For a known creep law, bounds on the deformation of a creeping structure are classical [@martin1966;
@leckiemartin1967; @leckieponter1970; @ponter1974], and the linear matching method was extended to
creep rupture [@chen2003]. For an uncertain stress-strain curve in the deformation theory of
plasticity, Hlaváček formulated the largest response as a maximisation problem with convergent
approximations [@hlavacek1996]. The worst scenario method generalises this approach [@hlavacek2004].
The bounds used here hold for every material within a band of creep data. One finite element
solution gives an upper bound on a strain or on the mean creep damage of a region. They were derived
in a technical paper [@cakstins2026g], and their theory is given in a companion article
[@companion-d-band-theory]. No earlier bound of this kind was found in the sources read (Section
7.2).{>>Only you can settle the claim that this is new. The literature search was made by an AI
model. Please search for bounds with uncertain or interval creep data in assessments of plant before
you submit.<<}

A valid bound may be far above the damage of any real material, and a band that was derived from one
type of test may not hold for a component. This article examines for which materials upper-bound
creep data are conservative, how close the bound is for components, whether published tests confirm
a band under other conditions, and how the bound would be used with R5.

Proofs, tables of results and numerical methods are in the supplementary material, whose results are
numbered with the prefix S. The solutions and the comparison with tests are those of the technical
paper [@cakstins2026g]. New here are Proposition 4, a consequence of the known scaling of time
[@companion-g-cast-scatter], the calculations for other creep laws of one cast, the ordinary bounds
for the wall, and for the pipe a smaller region, other trial solutions and the measured
scatter.{>>These new results are made by `trials.py` in the folder of this article and stored in
`trials.json`. They use the tested code of the technical paper, but they are not among its stored
results, so the supplement does not contain them. Please consider moving them into the technical
paper.<<}

# 2. Bounds for a scatter band

## 2.1 Scatter band and creep damage

The component is represented by a finite element model with the integration points $i = 1, 2, \dots$
and the weights $\varphi_i$, the volumes that are assigned to the points. The product
$\sigma : \varepsilon$ is the sum of the products of the components.

The *scatter band* is described by two curves (Fig. 1a). At a given stress the creep rate lies
between $g_i$ and $h_i$. For multiaxial stress the band $M_i$ is the set of all pairs $(s, r)$ of
stress and creep rate that satisfy

{{7.eq:mises}}

where $\mathrm{dev}\, s$ is the deviator of the stress, $\overline{s}$ the von Mises stress and
$\overline{r}$ the equivalent creep rate, with $0 \leq g_i \leq h_i$ and $h_i(0) = 0$. Only the
magnitude of the creep rate is uncertain, not its direction. The band may differ from point to point
and in time. In the examples its middle is Norton's law, $\overline{r} = A \overline{s}^n$, and it
extends from $1/F$ to $F$ times this rate, so that the highest creep rate is $F^2$ times the lowest.
The number $F$ is called the scatter factor.

A *material in the band* is any history of stress and creep strain that satisfies equilibrium and
compatibility in the model, with pairs of stress and creep rate in the band. It may harden or
soften, and it may differ from point to point.

Creep damage is calculated by ductility exhaustion [@ainsworth2006],

{{7.eq:omega}}

where $\dot{c}_i$ is the creep rate and $\varepsilon_{f,i}$ the creep ductility, which may depend on
stress, strain rate, temperature and position. Crack initiation is assumed at $\omega = 1$. The
bounds concern the weighted damage

{{7.eq:weighted}}

If $\sum_i \varphi_i w_i = 1$, this is the mean damage of a region. *A bound on the mean does not
bound the largest value within the region.* The damage at a single point is not a suitable quantity,
because the bound on it can grow with each refinement of the mesh.

![**Fig. 1.** Input and result of the bound (schematic). (a) Creep tests (points) and the band
between its upper curve $h$ and its lower curve $g$. (b) Trial solution at one integration point
(filled circle). The gap $\Phi$ is the area of the largest rectangle between this point and a pair
of stress and creep rate in the band (open circle at the maximum). (c) Order of the results. The
largest value in the band lies in the shaded range.](artwork/fig-1.png){width=15cm}

## 2.2 Assumptions

**A1 (Model).** Strains are small. All integration weights are positive, and the supports prevent
every motion without strain. The elastic constants, with $E > 0$ and $-1 < \nu < 1/2$, may vary from
point to point and are constant in time. The loads and the thermal strains are given. They may vary
and reverse.

**A2 (Band).** The creep strain of the component is zero at $t = 0$ and continuous in time. At every
integration point and time the pair of stress and creep rate lies in the band.

**A3 (Ductility).** The creep ductility at point $i$ is never less than a known value
$\varepsilon_{f,i}^{\min} > 0$, whatever else it depends on.

**A4 (No yielding).** Creep strain is the only inelastic strain.

**A5 (Single displacement).** The structure has a single displacement, that is, the distribution of
its strains is fixed and only their magnitude is unknown. Each point carries a single stress, and
the curves of the band do not decrease with stress. This is used for Theorem 3 only.

Assumption A2 can only be established by tests (Section 4). By A4 all results below are for
materials that do not yield. The bounds have been extended to materials that yield and harden in
proportion to the plastic strain (Theorem S16 and Section 6.1), for models with the full stress
tensor or a single stress at each point, but not for plane stress and shells.

## 2.3 Bounds from one solution

A *trial solution* consists of stresses $\hat{\sigma}_i$, creep strains $\hat{c}_i$ and
displacements $\hat{u}$ of the same model, with the elastic constants and the thermal strains of the
component. The stresses are in equilibrium with a given load, and the creep strains are continuous
in time. Their rate $\hat{r}_i$ is otherwise arbitrary, and need not lie in the band. If the trial
solution starts with creep strains, these leave a residual stress $\hat{\rho}$ with the elastic
energy $\mathcal{W}(\hat{\rho})$. An ordinary solution starts without creep strain, and this energy
is zero.

The departure of the trial solution from the band is measured at every point and time by the *gap*
(Fig. 1b). For creep damage it is

{{7.eq:damage-gap}}

where $k > 0$ is a number that is chosen by the analyst. Without the last term it is denoted by
$\Phi_i$.

**Theorem 1 (Bound on creep damage).** Let A1 to A4 hold, let $k > 0$ and $w_i \geq 0$, and let the
trial solution carry the load $Q$ of the component. Then every material in the band satisfies

{{7.eq:damage-bound}}

**Theorem 2 (Bound on a strain or a displacement).** Let A1, A2 and A4 hold and let $k > 0$. Let
$P(u)$ be a displacement or a mean strain that is a fixed linear function of the displacements, and
let the trial solution carry the load $Q + kP$, in which $P$ is applied as a unit load with the
elastic stress $\sigma_P$ and the elastic displacement $u_P$. Then with $f = P(u_P)$ every material
in the band satisfies at the time $T$

{{7.eq:displacement}}

With $-P$ in place of $P$ the same formula gives a lower bound.

These are Theorems 3 and 4 of the companion article [@companion-d-band-theory]. The proofs are those
of Theorem S10 with Corollary S11 and of Theorem S8, and Corollary S9 states both for a general
finite element model. They follow from the elastic energy of the difference between the trial
solution and the actual solution, which cannot be negative.

For the band of Eq. ({{7.ref:mises}}) and a trial solution that creeps without a change of volume,
the maximum over two tensors reduces to one over the equivalent stress $\overline{s}$ and the
equivalent creep rate $\overline{r}$ (Proposition S12):

{{7.eq:scalar-gap}}

where the double bars denote the root of the sum of the squares of the nine components. The bracket
is convex in $\overline{r}$, so that only the two curves $\overline{r} = g_i$ and
$\overline{r} = h_i$ have to be searched. If the creep rate of the trial solution is constant and
its stress varies linearly within a time step, and neither the band nor the damage term changes in
it, the trapezoidal rule gives an upper bound on the time integral.

## 2.4 Upper-bound and lower-bound creep data

For structures with a single displacement no trial solution is required. The *upper-curve solution*
follows the curve $h_i$ of the band at every point and the *lower-curve solution* the curve $g_i$,
both under the loads of the component and from zero creep strain. A stress is positive if it acts in
the direction of the strain that a positive displacement causes. For a negative stress the creep
rate is negative, and $h_i$ is the lowest magnitude of the rate.

**Theorem 3 (Bounds from two solutions).** Let A1, A2, A4 and A5 hold. Then the creep strain of
every material in the band satisfies at every point and time

{{7.eq:two}}

where the limits are the creep strains of the lower-curve and the upper-curve solution. Let in
addition A3 hold, let the load and the thermal strains be constant in time, let the creep rate be
zero at zero stress, and let no stress be negative initially. Then the damage of every material at
every point is at most the equivalent creep strain of the upper-curve solution divided by the
minimum ductility.

This is Theorem 1 of the companion article [@companion-d-band-theory], proved as Theorem S3 and
Corollary S4. Examples of such structures are bars in parallel, shafts in torsion, beams with a
fixed neutral axis and long tubes of incompressible material under pressure. In a tube the
equivalent creep strain is $2/\sqrt{3}$ times the creep hoop strain, which alone would give too low
a damage. For a beam section with fibres at three or more depths that is free to extend and to bend,
the two solutions do not bound the creep strain of every material (Proposition S6).

For a restricted class of materials the highest creep rate is the most adverse one in any structure.

**Proposition 4 (Highest creep rate of one cast).** Let A1 and A4 hold, let the load and the thermal
strains be constant in time, and let the creep strain be zero at $t = 0$. Let the creep rate be
$\lambda$ times that of a reference law, which depends on the stress only and in which more stress
never gives less creep, with one constant factor $0 < \lambda \leq F$ for the whole component. Let
the ductility at a point depend on the stress only, and be the same function for every $\lambda$.
Then the damage at every point is at most that for $\lambda = F$.

The factor only rescales time: at the time $t$ the slower cast has the stresses and creep strains
that the faster one has at $\lambda t/F$. The proof is at the beginning of the supplementary
material. The proposition does not apply if the ductility also depends on the creep rate
[@companion-a-dwell] or on time, if the load or a thermal strain changes, if the creep law of the
cast has another dependence on stress, or if the factor varies within the component, as for a layer,
a weld or a local difference of the material.

## 2.5 Solutions and bounds compared

Table 1 defines the names that are used below. The *fast solution* has the highest creep rate of the
band at every point, whatever the sign of the stress, and is identical to the upper-curve solution
if no stress is negative. (The supplementary material and the companion article call the upper-curve
and the lower-curve solution of Section 2.4 the fast and the slow solution.)

: **Table 1.** Names of the solutions and bounds that are compared.

| Name | Creep rate or trial solution | Meaning |
|:----------------|:------------------------------|:------------------------|
| Reference solution | Middle of the band at every point | Conventional analysis with mean data |
| Fast solution | Highest rate of the band, $F$ times the reference, at every point | Analysis with upper-bound data |
| Largest value found | Highest rate where creep raises the quantity, according to an adjoint solution, and lowest rate elsewhere | Lower limit of the largest value in the band |
| Ordinary bound | Reference solution, or that for another creep law | Available with an existing program |
| Adjoint bound | Reference solution plus $k$ times the adjoint solution, $k$ optimised | Requires one more linear solution |
| Optimised bound | Creep strain at every point and time and $k$ optimised | Closest bound computed |

The largest value in the band is not known. It lies between the largest value found and every bound
(Fig. 1c). The excess of a bound over the largest value found is an upper limit of its overestimate,
and is stated in percent of the largest value found.

## 2.6 Formal proof and use of artificial intelligence

The theorems are stated and proved in Lean 4 [@demoura2021] with the library Mathlib [@mathlib2020],
Proposition 4 for this article. A small, fixed program checks every step of such a proof. It
establishes that a result follows from its assumptions, not that these describe a component, and it
does not extend to the computed results. Their code was tested against exact solutions and the
finite element program CalculiX [@calculix].

Claude, an AI model made by Anthropic, was used in the research under the direction of the author.
It wrote the Lean definitions, statements and proofs, the proofs in ordinary mathematics and the
computer code, performed the numerical studies, searched and read the literature, and read the
tables of the tube tests from scans. The proofs in ordinary mathematics were not machine-checked.
The supplementary material lists the versions of the software.{>>Elsevier asks that AI used in the
research itself is described so that it can be repeated: the name of the tool, its version and its
maker. Please add the versions of Claude that you used. Your account shows them.<<}

# 3. Components

## 3.1 Beam section and kinds of material

The beam section of the companion article [@companion-d-band-theory] shows which materials exceed
the fast solution. Six equal fibres with $n = 5$, free to extend and to bend, carry a tension with a
small bending moment. For $F = 2$ the damage of the least stressed fibre is as follows, relative to
the reference solution.

- *One cast, constant multiple of the reference rate.* The fast solution gives the largest damage
  (Proposition 4), {{7.section_damage_fast}} times that of the reference solution.
- *One cast, other dependence on stress.* Power laws with the exponents 4 and 3, limited by the
  curves of the band, give up to {{7.cast_4}} and {{7.cast_3}} times the reference value. A rate
  that remains constant with stress between the upper and the lower curve gives up to {{7.cast_0}}
  times.
- *Creep rate that varies within the section.* The largest value found is {{7.section_damage_found}}
  times the reference value. Some fibres creep slowly and restrain the section on their side, it
  rotates, and the strain on the other side increases.

Table 4 repeats the bounds for this section and, for the total strain, those for a plate with a hole
({{7.tetrahedra}} four-node tetrahedra, $n = 5$).

## 3.2 Branched steam pipe

The component is a steam pipe with a branch (Fig. 2). The creep law is fitted to the minimum creep
rates of the steel X20Cr13 at 500 °C [@ripamonti2024], with $n = {{7.pipe_n}}$ and a creep rate of
$8.06 \times 10^{-6}$ per hour at 240 MPa. The elastic modulus is {{7.modulus}} GPa. The pressure of
30 MPa acts for 5 000 hours. A quarter is modelled, with {{7.elements}} ten-node tetrahedra and
{{7.unknowns}} unknown displacements.

![**Fig. 2.** Steam pipe with a branch of the same steel, dimensions in mm. The pressure acts on all
inner faces, and the end faces carry the axial force of closed ends. (a) Section through both axes.
(b) Section across the pipe through the axis of the branch. (c) Hoop, radial and axial stress on an
element of the wall at the bore, drawn as tension.](artwork/fig-2.png){width=15cm}

The pipe is an example, not an actual component. The creep tests were made at {{7.tests_low}} to
{{7.tests_high}} MPa. In the reference solution {{7.creep_below}} % of the creep strain at the
corner accumulates at equivalent stresses below this range and {{7.creep_above}} % above it, and the
steady-state equivalent stress at the bore remote from the branch is only about {{7.remote_stress}}
MPa (Proposition S20). The fitted law is thus mostly extrapolated. Yielding is neglected, although
the elastic von Mises stress at the corner is {{7.corner_mises}} MPa in the weighted mean and
{{7.corner_peak}} MPa at the most stressed integration point. The scatter factors of 1.2 and 2 are
assumed. The creep tests of this steel scatter by a factor of {{7.relax_factor}} (Section 4.2),
which was used for the creep strain at the corner.{>>Please add the yield stress of X20Cr13 at 500
°C if you have it. If the corner yields at first loading, the bound needs the trial solution of
Theorem S16. The technical paper gives no yield stress for this steel.<<}

Three means are evaluated: the hoop strain at the corner and remote from the branch (Theorem 2), and
the accumulated equivalent creep strain at the corner (Theorem 1), which gives the creep damage when
divided by the minimum ductility. The mean at the corner has the weight

{{7.eq:region}}

at the distance $d$ from the corner, and zero beyond. With a sharp edge the mean would depend on the
mesh. The radius $d_0$, 0.8 times the wall thickness, is a choice for this example.

## 3.3 Discretisation error and comparison with CalculiX

The discretisation error is not included in the bounds. It was estimated by four meshes, each with
elements $1/\sqrt{2}$ times the size of the preceding one (Table {{7.tbl:mesh}} of the supplementary
material). Richardson's extrapolation places the results of the mesh used {{7.short_hoop}} % (hoop
strain at the corner) and {{7.short_creep}} % (creep strain) below the limit for vanishing element
size. The hoop strain at the corner in the reference solution is {{7.reference_calculix}} % by
CalculiX, extrapolated to vanishing time steps, and {{7.reference_own}} % by the solver written for
this work.

## 3.4 Bounds for the pipe

Fig. 3 compares the bounds with solutions for materials in the band, and Table 4 gives the
differences (Table {{7.tbl:pipe}} of the supplementary material).

![**Fig. 3.** Strains in the pipe of Fig. 2 after 5 000 hours, divided by the strain of the
reference solution, for scatter factors of 1.2 and 2. (a) Mean total hoop strain at the corner. (b)
Mean accumulated creep strain at the corner. (c) Mean total hoop strain remote from the branch. Grey
diamonds: fast solution. Open squares: largest value found. Filled circles: optimised bound. Filled
triangles: adjoint bound. Open triangles: ordinary bound, computed with CalculiX. The largest value
in the band lies in the shaded range. The scales differ.](artwork/fig-3.png){width=15cm}

*Fast solution.* A creep rate that varies within the pipe gave a creep strain at the corner that is
{{7.beyond_crept_12}} % above the fast solution for $F = 1.2$ and {{7.beyond_crept_2}} % for
$F = 2$. Creep in some elements relieves the corner, and a material that creeps slowly there
increases the strain at the corner. For one cast with another dependence on stress no such case was
found: of {{7.cast_laws}} laws for each factor, with exponents from 0 to 1.2 times that of the
reference, none exceeded the fast solution.

*Ordinary bound.* It was evaluated from the output of a CalculiX solution with the reference creep
rate (Section 6.1). For the creep strain at the corner, which determines the damage, $k$ was
optimised. For the hoop strains the trial solution carries the additional load $kP$, with one value
of $k$ for each $F$ that was selected beforehand. With $1/F$ to $F$ times the reference creep rate
in the trial solution, the bound on the creep strain is {{7.other_rates_12}} times as high for
$F = 1.2$ and {{7.other_rates_2}} times for $F = 2$.

*Adjoint and optimised bounds.* The adjoint solution, a linear solution backwards in time, gives the
sensitivity of the quantity to creep at every point and time. The optimisation was stopped after
{{7.evaluations}} evaluations and had not converged, so that the optimised bounds are those of the
trial solutions tried. All solutions of CalculiX for other distributions of the creep rate in the
band lie below the bounds.

*Creep part of the hoop strain.* Fig. 3 and Table 4 give total hoop strains, of which
{{7.far_elastic}} % are elastic remote from the branch. For the creep part alone and $F = 2$ the
ordinary bound there is {{7.far_crept_ordinary}} % and the optimised bound {{7.far_crept_optimised}}
% above the largest value found.

*Measured scatter.* For $F = {{7.relax_factor}}$ the creep strain at the corner is
{{7.measured_reference}} % in the reference solution, {{7.measured_fast}} % in the fast solution and
{{7.measured_found}} % for the most adverse material found. The ordinary bound is
{{7.measured_ordinary}} % and the optimised bound {{7.measured_optimised}} %. With the measured
scatter of this steel the bound at the corner is therefore of little use.

## 3.5 Influence of the region

In the reference solution the largest accumulated creep strain at an integration point within
$d_0 = 16$ mm of the corner is {{7.peak_16}} times the weighted mean. A bound on the mean therefore
does not exclude a higher damage at the corner itself. With $d_0 = 8$ mm this ratio is {{7.peak_8}},
and the mean increases only from {{7.mean_16}} % to {{7.mean_8}} %. The bounds, however, become much
less close: even the optimised bound for $F = 1.2$ is then {{7.optimised_8_12}} % above the largest
value found (Table 4).

The region should therefore be fixed beforehand by a physical length, for example the size of a
detectable crack or of the specimens from which the ductility was measured. {>>Please give the
region that an assessor would use at a corner of plant, and the reason. The value of 16 mm was
chosen for the example only, and the text above shows that the choice matters more than the mesh.<<}

# 4. Comparison with published tests

Two sets of published tests examine whether a band derived from one type of test holds for another,
without a parameter that is fitted to the latter. Both structures have a single displacement, so
that two solutions bound their response (Theorem 3). The tests therefore examine the band
(Assumption A2) and not the bound from one solution.

## 4.1 Tubes under internal pressure

A long tube of incompressible material with closed ends has a single displacement, and its hoop
strain is proportional to the inverse square of the radius (Proposition S20). Under internal
pressure the upper-curve solution is the fast solution. The lower-curve solution, with the lowest
creep rate, is called the slow solution.

Tubes of two alloys were tested to failure by NASA [@gumto1971; @morris1969]. For Haynes 25 the band
was derived from 40 tensile tests of sheet, by a power law fitted to the creep rates and a scatter
that includes every test. Its upper curve is {{7.sheet_width}} times its lower curve. For N-155 the
band was derived from 18 thin tubes and has a width of {{7.thin_width}}. The creep rates are
averages over the life, because only the strain at failure of the tubes was measured, and the
elastic modulus was assumed. Each tube is compared with the solutions for its own dimensions,
temperature, pressure and life (Fig. 4).

![**Fig. 4.** Measured bore strain at failure of each tube, divided by the strain of its fast
solution, with the data of [@gumto1971; @morris1969]. (a), (b) Haynes 25 tubes of two heats with an
outer diameter of about 9.6 mm and $b/a = 1.15$. (c) N-155 tubes with an outer diameter of 6.35 mm
and $b/a = 1.62$. Above the line at 1 the fast solution is non-conservative. Grey bars: range from
the slow to the fast solution. Filled circles: within the range (convex hull) of the tests from
which the band was derived. Open circles: extrapolated band.](artwork/fig-4.png){width=15cm}

A tube counts as within the range of the sheet tests if it lies inside their convex hull in the
plane of inverse temperature and logarithm of stress. Of the {{7.tubes_inside_range}} Haynes 25
tubes within this range, {{7.tubes_inside_ok}} lie between the two solutions, and one is
{{7.worst_inside}} % above the fast solution. Of the {{7.tubes_outside_range}} tubes outside only
{{7.tubes_outside_ok}} lie between them, and the others reach up to {{7.worst_outside}} times the
strain of the fast solution. Of the {{7.thick}} thick N-155 tubes, all outside the range of the thin
tubes, {{7.thick_ok}} lie between the two solutions, and two are up to {{7.worst_thick}} % above. 

Within the range of its tests the band is thus confirmed with one exception, but it is wide. The
extrapolated band is not confirmed, and all deviations are non-conservative. This depends on the
criterion for the range, which is not documented to have been chosen before the result was known. By
the separate ranges of temperature and stress {{7.tubes_by_ranges}} tubes are within, of which
{{7.tubes_by_ranges_ok}} lie between the two solutions. Small strain is an approximation, since the
bore strains reach {{7.bore_strain}} %.

The minimum ductility may not transfer between types of specimen either: {{7.tubes_brittle}} of the
{{7.heat_two}} tubes of the second heat, but none of the first, failed at a smaller equivalent
strain than the sheet, whose lowest strain at failure is {{7.sheet_least}} %.

## 4.2 Stress relaxation of X20Cr13

A bar that is held at a fixed length also has a single displacement. Its stress is reduced by creep
and by the delayed elastic strain, which is recovered after unloading. Limits for both also limit
the stress (Proposition S22).

Ripamonti published creep and relaxation tests of the steel X20Cr13 at 500 °C [@ripamonti2024]. The
band was derived from the four creep tests alone and extends by a factor of {{7.relax_factor}} above
and below its middle. The delayed strain was measured on the creep specimens after unloading, and
the largest of the four values was used. Two further bars were repeatedly loaded to 270 or 300 MPa
and held, in {{7.relax_tests}} tests (Fig. 5).

![**Fig. 5.** Four of the {{7.relax_tests}} relaxation tests of X20Cr13 at 500 °C, with the data of
[@ripamonti2024]. Circles: measured stress. Shaded: range that is calculated from the creep tests
alone. Dashed in (c) and (d): lower limit without the delayed elastic strain. The creep strain
before each test and the time under the initial stress are given.](artwork/fig-5.png){width=15cm}

Of the {{7.reloaded}} tests after a reloading {{7.relax_tests_inside}} lie completely within the
limits, and {{7.relax_inside}} of their {{7.relax_readings}} readings.

- *The delayed strain was introduced afterwards.* Without it only {{7.bare_tests}} tests and
  {{7.bare_inside}} readings lie within the limits, with deviations of up to {{7.bare_miss}} MPa.
  The agreement, on two bars only, is therefore not a blind prediction.
- *Theorems 1 and 2 contain no delayed elastic strain.* When its stress decreases, this steel
  violates Assumption A2 or A4.
- *The two first loadings deviate* by up to {{7.first_miss}} MPa at their very beginning, below the
  strain at which the creep tests start.
- *The comparison hardly examines the width of the band.* With a factor of 2 instead of
  {{7.relax_factor}}, {{7.relax_half}} readings would still lie within the limits. If the creep
  strain before each test is neglected, however, only {{7.relax_neglected}} do.

## 4.3 Scope of the comparison

The comparisons support the use of a band for another type of test, in the relaxation tests with a
moderate extrapolation ({{7.relax_beyond}} of the {{7.relax_readings}} readings). The tubes show
that an extrapolated band can fail.

# 5. Carburised wall with uncertain creep rates

## 5.1 Wall and material data

In the coolant of advanced gas-cooled reactors a carburised layer forms on Type 316H steel. It is
harder than the bulk, creeps more slowly and has a lower creep ductility [@cakstins2020]. Its creep
rate was taken as 22 times lower than that of the bulk on the basis of a single creep test
[@cakstins2020], which cannot justify a single creep law.

The wall is 3 mm thick with a layer of 0.25 mm on one face, and it carries a tension $\sigma_N$
along its length (Fig. 6a). The data are those of [@cakstins2020] for 550 °C: a creep exponent of
10.18, a creep rate of the bulk of $8.5 \times 10^{-8}$ per hour at 200 MPa, moduli of 157 GPa
(bulk) and 205 GPa (layer), and minimum ductilities of 2.6 % (bulk) and 0.75 % (layer). The wall and
its bands are also used in [@companion-c-growing-layer]. The widths of the bands are assumptions.
The creep rate of the bulk scatters by a factor of 2 above and below its middle. That of the layer
may have any value from the highest rate of the bulk down to 1/968 of the reference rate of the
bulk. Both may vary with depth and time. The wall is divided into 24 slices, and the damage is
averaged over the layer and over the outermost 0.55 mm (four slices) of the bulk at the opposite
face.

Plastic strain is not included, although the tension of 160 to 240 MPa is above the 0.2 % proof
stress of 131 MPa that was measured for one heat of the bulk [@cakstins2020] and above the limit
tension of the wall, which is {{7.limit_tension}} MPa without hardening if the proof stress of the
layer is 400 MPa. The wall is therefore an example, not an actual component.{>>The technical paper
does not say that this wall is calculated without yielding above the yield stress. Please judge
whether the stresses should be lowered, or the case repeated with Theorem S16.<<}

The *homogeneous assessment* treats the wall as bulk material with the highest creep rate of its
band. It divides the creep strain by the minimum ductility of the layer for the damage of the layer,
and by that of the bulk for the opposite face.

## 5.2 Creep damage

A wall that is constrained to remain straight, such as that of a long tube under an axial load, has
a single displacement and no negative stress at the start. The highest creep rate throughout then
gives the largest damage (Theorem 3). For the loads of Table 2 the homogeneous assessment is
{{7.straight_layer}} % below this value for the layer, and within 1 % of it at the opposite face.

A wall that is free to bend, such as a strip or a specimen with a layer on one face, has two
displacements. Table 2 and Fig. 6 give its damage.

: **Table 2.** Mean creep damage of the carburised wall that is free to bend, calculated without
yielding at a tension above the proof stress. In the trial solution of the ordinary bound the layer
creeps as the bulk does, at the reference rate of the bulk.

{{7.table:wall}}

![**Fig. 6.** Carburised wall that is free to bend. (a) Wall and load. (b) Mean creep damage of the
layer at $\sigma_N = 200$ MPa. (c) Mean creep damage at the opposite face. Dash-dotted with
triangles: ordinary bound, as in Table 2. Solid with circles: optimised bound. Dashed with squares:
largest value found. Dotted with diamonds: homogeneous assessment. The time is divided by the
redistribution time, in which the bulk creeps by its elastic strain at $\sigma_N$ and the reference
rate, $t_{\mathrm{red}} =$ {{7.red_time}} hours. The damage scales
differ.](artwork/fig-6.png){width=15cm}

*Opposite face.* Upper-bound creep data are non-conservative here with only one creep rate for the
layer and another for the bulk. A layer that creeps slowly restrains the wall on its side, the wall
bends, and the strain at the opposite face increases. After 30 000 hours at 200 MPa the damage with
the highest creep rate of the bulk is {{7.far_uniform}} for the lowest creep rate of the layer and
{{7.far_measured}} for the measured one, compared with {{7.far_homogeneous}} for the homogeneous
assessment. For all three loads such uniform rates give the largest value found to within
{{7.uniform_short}} %, and the homogeneous assessment is {{7.far_missed}} % below it.

*Layer.* The adverse material creeps fast in the layer and in most of the wall and slowly near the
opposite face, which requires a bulk whose creep rate varies through the thickness. The homogeneous
assessment is {{7.layer_missed}} % below its damage. With one creep rate for the layer and one for
the bulk, the largest damage found is only {{7.layer_uniform_above}} % above the homogeneous
assessment. At 100 and 120 MPa, below the proof stress, the deficit after 250 000 hours is
{{7.low_missed}} %, because the high initial stress of the stiffer layer has hardly relaxed. The
optimised bound is then {{7.low_optimised}} % above the largest value found
[@companion-c-growing-layer].



*Bounds.* The optimised bound is {{7.wall_optimised}} % above the largest value found in Table 2,
and {{7.early}} % at the opposite face after only 1 000 hours. The ordinary bound depends strongly
on the trial solution. With the reference rates of both materials, the bound for the layer is
{{7.plain_layer}} times the largest value found and of no use. With a layer that creeps as the bulk
does, it is {{7.homogeneous_layer}} % above the largest value found for the layer and
{{7.homogeneous_far}} % for the opposite face.

After 30 000 hours at 200 MPa the optimised bound for the layer, {{7.decision_optimised}}, excludes
a mean damage of 1 for every material in the band. The ordinary bound, {{7.decision_ordinary}}, does
not. At 160 MPa and 100 000 hours the ordinary bound of {{7.decision_low}} is sufficient. These
statements hold only if the wall does not yield. In a straight wall that yields, the damage at this
load exceeded the bound for low assumed hardening [@companion-b-existing-layer].

## 5.3 Value of further creep tests

The effect of a narrower band on the bound can be calculated before a test is made (Table
{{7.tbl:better}} of the supplementary material). After 30 000 hours at 200 MPa, tests that confirmed
the assumed creep rate of the layer within a factor of 2 would reduce the optimised bound for the
layer from {{7.better_layer_now}} to {{7.better_layer_layer}}, but hardly that for the opposite
face. Tests that confirmed the reference rate of the bulk within a factor of 1.2 would reduce the
latter from {{7.better_far_now}} to {{7.better_far_bulk}}.

# 6. Use in an assessment

## 6.1 Procedure

The procedure uses an existing finite element model and its output. Steps 3 and 4 were carried out
here with CalculiX for the creep strain at the corner of the pipe, without yielding.

1. *Band.* The lower and upper curves are set so that they contain the creep rate of the component.
   The tests should cover the stresses of the component. The gap, however, searches the band at all
   stresses, so that both curves are required also beyond those of the tests. There they rest on an
   assumption that has to be stated, for example the same power law with a wider band (Section 4.1).
   A weld or a layer has a band of its own.
2. *Region and ductility.* The region is fixed by a physical length (Section 3.5), which gives the
   weights $w_i$. The minimum ductility has to cover the stress state, the temperature and the heat
   of the component.
3. *Ordinary solution.* The component is analysed under its load history with one creep law, for
   example that in the middle of the band. For a strain or a displacement the model also carries the
   small load $kP$.
4. *Bound.* The creep strains at the end of each time increment are read from the output. The creep
   rate is taken as constant within the increment, and the stresses follow from an elastic solution
   with these creep strains. Within an increment the load and the thermal strains have to be linear
   in time, and the band and the damage term constant. If the temperature changes, they have to
   cover every temperature of the increment. The gap of Eq. ({{7.ref:scalar-gap}}) is evaluated at
   the start and at the end of each increment, integrated by the trapezoidal rule, multiplied by the
   weights $\varphi_i$ and summed. For damage the sum divided by $k$ is the bound, and the smallest
   value for several $k$ is used. For a strain or a displacement Eq. ({{7.ref:displacement}})
   applies.
5. *Decision.* If the bound is below the limit, so is the mean damage of the region in the model for
   every material in the band. The margin has to cover the discretisation error and the peak.
6. *Refinement.* If the bound is above the limit, the trial solution is improved by the adjoint
   solution, by numerical optimisation or by another creep law (Section 5.2). If a material in the
   band is found that exceeds the limit, no better bound can help, and the band has to be narrowed
   by tests (Section 5.3).

If the material yields, the trial solution has to flow at the *lowest* possible yield stress and to
harden as the material does, and its plastic flow adds a term to the bound (Theorem S16). With a
solution that does not yield, or yields too late, the value obtained can be too low.

## 6.2 Relation to the R5 procedure

Table 3 relates the bounds to the public descriptions of R5 [@ainsworth2006; @hughes2019].

: **Table 3.** Steps of a creep damage assessment by R5 and the use of the bounds.

| Step of the assessment | Use of the bounds |
|:------------------------|:------------------------------------------|
| Creep law: mean or upper-bound data | The two curves of the band replace the single law. The upper curve is sufficient with the minimum ductility under the conditions of Theorem 3, and under those of Proposition 4. |
| Stress at the assessed point, by finite elements or a reference stress | If the material does not yield, a finite element solution is a trial solution for the damage (otherwise see Section 6.1). A reference stress is simpler, but it gives an estimate for one creep law and no limit for the band. |
| Elastic follow-up factor for the relaxation in a dwell | Not required in a full model, because the trial solution contains the redistribution. |
| Creep damage with a lower bound of the ductility | Theorem 1 bounds the mean over a region for every creep law in the band, without yielding. |

The adjoint solution and the optimisation required a program written for this work.{>>The
article gives no computing times, because none are stored. For the readers of this journal please
consider a post-processing program for one commercial code. It would be the most useful addition.<<}

# 7. Discussion

## 7.1 Closeness of the bounds

Table 4 compares the components. The factor of 11 between the highest and the lowest creep rate
measured for Type 316H steel [@wang2016] corresponds to $F = 3.3$. A band of two standard deviations
on either side of the mean is wider, a factor of 35 [@companion-a-dwell], and was not examined.

: **Table 4.** Difference of the fast solution and of the bounds from the largest value found, in
percent of the latter. The wall is free to bend and does not yield. Its $F$ is that of the bulk, and
its ranges are those of Table 2. For $F = 3.3$, at 200 MPa and 30 000 hours, the band of the layer
is widened by the same ratio. In the trial solution of its ordinary bound the layer creeps as the
bulk does. Its adjoint bound is the smaller of two, from the reference solution and from the most
adverse material found. The region at the corner has a radius of 16 mm unless 8 mm is given. The
values for the section are also given in [@companion-d-band-theory]. Dash: not computed.

{{7.table:closeness}}

*Upper-bound creep data.* In Table 4 the fast solution is below the largest value found wherever it
was computed, because these materials have a creep rate that varies within the component. One cast
with a constant multiple of the reference rate cannot exceed the fast solution (Proposition 4).
Other creep laws of one cast exceeded it in the section, but not in the pipe. For the extension of a
plate with a hole it gave the largest value found [@companion-d-band-theory].

*Bounds.* A close bound required an optimised trial solution, and at the corner of the pipe also a
narrow band and a region that is not too small. With the scatter measured for its steel no useful
bound was obtained there. In the section and the wall the optimised bound was within
{{7.eleven_most}} % of the largest value found for a scatter of a factor of 11. The adjoint bound
was not in every case closer than the ordinary one, so that both should be calculated. The ordinary
bound, which an assessor would have first, is sufficient only for a low damage.

## 7.2 Limitations

- *The band is an assumption.* If the material leaves the band at the stresses that occur, the
  bounds do not apply, and in the tube tests all deviations were non-conservative.
- *The bounds concern a finite element model and a mean over a region.* The discretisation error and
  the peak in the region are not part of the proof.
- *The examples do not yield*, although the tension of the wall is above the proof stress and the
  elastic stress at the corner of the pipe is high.
- *Delayed elastic strain is not included in Theorems 1 and 2.* Where the stress decreases, a steel
  like X20Cr13 violates their assumptions (Section 4.2).
- *The bound from one solution has not been compared with an experiment.* No published test was
  identified of a structure that requires it. A beam that is free to bend, of a steel whose scatter
  was measured on bars of the same cast, would be suitable.
- *Aspects not covered.* The band does not limit the hydrostatic stress, so that the minimum
  ductility over the possible stress states has to be used. Fatigue damage, crack growth, large
  strain and elastic constants that change with time, for example by carburisation in service, are
  not covered.
- *Sources.* R5 was not available. The classical papers on energy theorems were read only as
  abstracts or in later descriptions, [@chen2003] as an abstract, the introduction of
  [@hlavacek1996], and the publisher's description of [@hlavacek2004].

# 8. Conclusions

One finite element solution, the scatter band and the minimum ductility give an upper bound on the
mean creep damage of a region for every material in the band. The conclusions are for components
that do not yield.

1. Under constant load and temperatures an analysis with upper-bound creep data gives the largest
   damage at every point for one cast whose creep rate is a constant multiple of the reference, if
   the ductility at a point is the same function of the stress only for all casts. With the minimum
   ductility it is also conservative for structures with a single displacement under the conditions
   of Theorem 3.
2. If the creep rate varies within the component, such an analysis can be non-conservative. It was
   {{7.beyond_all}} % below the largest value found at the corner of a pipe for scatter factors of
   1.2 to {{7.relax_factor}}, and {{7.fast_wall}} % in a carburised wall that is free to bend. In a
   beam section one cast with another dependence on stress also exceeded it.
3. For a 3 mm wall of Type 316H steel with a layer of 0.25 mm that exists before loading, free to
   bend, at 160 to 240 MPa for 100 000 to 10 000 hours, a homogeneous assessment with the highest
   creep rate and the ductility of the bulk is {{7.far_missed}} % below the largest damage found
   opposite the layer, for which a uniform low creep rate of the layer is sufficient. For the layer
   itself, with its own ductility, the deficit is {{7.layer_missed}} % at these loads, where it
   requires a bulk whose creep rate varies through the thickness, and {{7.low_missed}} % at 100 and
   120 MPa.
4. The closeness of the bound depends on the trial solution, the scatter and the region. For the
   mean creep strain within 16 mm of the corner of the pipe the ordinary bound is
   {{7.crept_ordinary_12}} % above the largest value found for creep rates within a factor of 1.2 of
   the reference and {{7.crept_ordinary_2}} % for a factor of 2, and with the best trial solution
   tried {{7.crept_optimised_12}} % and {{7.crept_optimised_2}} %. Within 8 mm it is much less
   close, and for the factor of {{7.relax_factor}} measured for this steel it is of little use.
5. Of {{7.tubes_inside_range}} Haynes 25 tubes within the range of the sheet tests,
   {{7.tubes_inside_ok}} lie within the limits calculated from a band with a width of
   {{7.sheet_width}}, and outside this range {{7.tubes_outside_ok}} of {{7.tubes_outside_range}}. Of
   {{7.reloaded}} relaxation tests of X20Cr13 after a reloading {{7.relax_tests_inside}} lie within
   the limits with a delayed elastic strain that was included afterwards, and {{7.bare_tests}}
   without it. These tests examine the band and not the bound from one solution.
6. The bound can be calculated by post-processing an ordinary solution, which is sufficient where
   the margin is large. Otherwise the trial solution has to be improved or the band narrowed by
   tests. The band must be established at the stresses and temperatures of the component.
