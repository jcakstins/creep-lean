# Abstract

Creep rates of one steel can differ tenfold between tests, and the creep law of a component is known
only within a scatter band. Commonly, the response is assumed to lie between the solutions for the
two limits of the band. For small strain, constant moduli and no yielding this is proved for the
creep strain of structures with a single displacement and one tensile stress at each point, if the
limits do not decrease with stress. With one stress at each point, only sets of such structures have
this property for every load, prescribed strain and band. For finite element models with positive
integration weights, one trial solution with any creep law and the minimum ductility bound the mean
creep damage of a region for every material in the band. This bound also holds with von Mises yielding,
linear kinematic hardening and moduli that increase by new stiffness formed free of stress. For the
least stressed fibre of a beam section and creep rates within a factor of 2 of a reference, the
bound from the reference solution was {{7.reference_above_2}} % above the largest damage found, and
that from an optimised trial solution {{7.damage_above_2}} %.{>>The journal's limits for the abstract, the highlights, the number of words
and the number of figures were not checked, because its page does not open for a program. Please
check its guide for authors. This abstract is written for a limit of 200 words.<<}

**Keywords:** creep; material scatter; energy bounds; creep damage; ductility exhaustion; finite
element analysis

# Nomenclature

| Symbol | Meaning |
|:------------------|:----------------------------------------------------------|
| $a_i$, $b_i^*$ | stress and creep strain of the adjoint solution |
| $b_i$, $\delta$ | strain at point $i$ for a unit of the single displacement, and this displacement |
| $c_i$, $c_i^{\mathrm{slow}}$, $c_i^{\mathrm{fast}}$ | creep strain in the actual material, in the slow and in the fast solution |
| $D_w$, $w_i$ | weighted creep damage, and the weight of the damage at point $i$ |
| $E$, $\nu$, $S_i$ | elastic modulus, Poisson's ratio and compliance |
| $F$, $n$ | scatter factor and exponent of the creep rate |
| $g_i$, $h_i$, $M_i$ | lower and upper curve of the band, and the band |
| $H_i$, $\mathcal{H}_0$ | hardening modulus, and initial energy of the difference of the back stresses |
| $i$, $\varphi_i$, $Y_i$ | integration point, its integration weight and its strain matrix |
| $k$ | positive factor chosen by the analyst |
| $L_i$ | function of Fitzpatrick for the band |
| $m_i$, $p_i$ | prescribed strain and plastic strain |
| $N_i$ | direction of the creep rate, with $N_i : \dot{c}_i = \dot{\overline{\varepsilon}}_i$ |
| $P$, $\sigma_P$, $u_P$, $f$ | displacement to be bounded, also as a load; elastic stress and displacement under this load; $P(u_P)$ |
| $Q$ | load of the component |
| $R_{ij}$ | redistribution matrix |
| $(s, r)$ | pair of stress and creep rate in the band |
| $\hat{\sigma}$, $\hat{c}$, $\hat{r}$, $\hat{u}$, $\hat{\rho}$ | stress, creep strain, creep rate and displacement of the trial solution, and residual stress of its initial creep strain |
| $t$, $T$ | time, and end of the period considered |
| $\mathcal{W}$ | elastic energy of a stress field |
| $W_i$ | stiffness $\varphi_i E_i$ of point $i$ |
| $X_i$ | back stress |
| $\varepsilon_f$, $\varepsilon_f^{\min}$ | creep ductility and its lower limit |
| $\gamma$, $\tau$ | magnitudes of a creep rate and of a stress deviator in the band |
| $\zeta_i$ | contribution of the plastic flow of the trial solution |
| $\kappa$, $\xi$ | rate factor of the third fibre, and relative increase of the stress in the first |
| $\Lambda_i$ | slope of the creep rate with stress |
| $\sigma_y$ | yield stress, with the limits $\sigma_y^{\min}$ and $\sigma_y^{\max}$ |
| $\Phi_i$, $\Phi_i^D$ | gap, without and with the damage term |
| $\omega_i$ | creep damage at point $i$ |

# 1. Introduction

The creep rate of a steel at high temperature depends strongly on the stress, and it varies between
casts and between tests. In one study of Type 316H steel the creep rates at nearly equal stress
differed by a factor of 11 [@wang2016]. It is therefore not known which curve within the scatter
band describes the material of a component (Fig. 1a), and the material need not follow any single
curve.

A common treatment is to analyse the component twice, with the slowest and with the fastest creep
data, and to assume that the actual response lies between the two solutions. The assumption is not
evident, because the creep strain at one point depends on the creep rates at all others.
Probabilistic methods [@boyle2013] give a frequency for an assumed distribution and not a largest
value. Since the number of materials in a band is infinite, the largest strain or damage cannot be
established by separate analyses and requires a proof.

For a *single known* creep law, bounds without a complete solution are classical. Martin, Leckie and
Ponter bounded the displacement of a creeping body by means of a small additional load that acts on
the displacement of interest [@martin1966; @leckiemartin1967; @leckieponter1970; @ponter1974], and
Leckie and Ponter included yielding [@leckieponter1970; @ponter1972]. Edelstein and Reichel bounded
transient creep in bending, torsion and pressure vessels, also with a damage law
[@edelsteinreichel1980; @reicheledelstein1980]. Halphen and Nguyen showed that two histories of one
material that creeps, yields and hardens approach each other in energy [@halphen1975]. Ladevèze
measured the extent to which a computed solution violates the constitutive law, and derived bounds
on the discretisation error from it [@ladeveze2006].

In the present work the single law is replaced by a *set* of laws. Kirchdoerfer and Ortiz replaced
the material law by a set of data in stress and strain, and sought the state closest to these data
that satisfies equilibrium and compatibility [@kirchdoerfer2016]. This gives one solution and no
bound. Hlaváček sought the largest response over uncertain stress-strain curves in plasticity
[@hlavacek1996], and Kanno, for elastic skeletal structures, bounded the response at a specified
confidence level by a search over a set of material laws [@kanno2024]. Lone et al. introduced a set
of laws for the energy of a load step, without creep and without a bound [@lone2026]. No source was
found that bounds creep strain or creep damage for every material within a band of data, and the
results are new only in this sense (Section 7.2).{>>This paragraph carries the claim of novelty, and
only you can settle it. The literature search was made by an AI model, and the papers of Martin,
Leckie, Ponter and Ladevèze were read only as abstracts or in later descriptions. Please obtain
them, and search for work on the error in the constitutive relation with uncertain laws and on
bounds for interval or set-valued creep laws. The lack-of-knowledge theory of Louf, Enjalbert,
Ladevèze and Romeuf (Comptes Rendus Mécanique 338, 2010, 424-433) is a place to start. A referee of
this journal will know these fields.<<}

The objective is to establish when the solutions for the two limits of a scatter
band enclose the response of every material in the band and, where they do not, to bound the
deformation and the damage of every such material from one solution. The first question is answered
for structures with one stress at each point that do not yield, and for bands whose limits do not
decrease with stress, by a condition on the elastic structure alone (Section 3). For finite element
models with positive integration weights, one trial solution with any creep law gives an upper bound
on the mean creep damage of a region or on a displacement (Section 4). The bound on damage is
extended to yielding and to elastic moduli that increase during creep (Section 5). The closeness of
the bounds is examined for three small models (Section 6).

The article is based on two technical papers [@cakstins2026g; @cakstins2026h]. The supplementary
material gives the proofs and further results, which are numbered with the prefix S.

# 2. Formulation

## 2.1 Structural model

The results are stated for a finite element model in small strain, which includes bars, beam
sections and solids. It has the displacements $u$ and the integration points $i = 1, 2, \dots$ with
the weights $\varphi_i > 0$, which are the shares of the volume that are assigned to the points. The
matrix $Y_i$ gives the strain $Y_i u$ at point $i$. The product $\sigma : \varepsilon$ is the sum of
the products of the components of a stress and a strain, and $\left\| \sigma \right\| = \sqrt{\sigma
: \sigma}$. At every time $t$

{{7.eq:balance}}

{{7.eq:fit}}

{{7.eq:band}}

Equation ({{7.ref:balance}}) is the principle of virtual work, in which $Q(t)(v)$ is the work of the
load on the displacement $v$. In Eq. ({{7.ref:fit}}) the strain is the sum of the elastic strain
$S_i \sigma_i$, the creep strain $c_i$ and a prescribed strain $m_i$, such as thermal strain.
Equation ({{7.ref:band}}) replaces the creep law.

![**Fig. 1.** Scatter of creep data and its effect on a structure (schematic). (a) Creep tests
(points), which define a band between an upper curve $h$ (solid) and a lower curve $g$ (dashed). The
creep rate of the component (dash-dotted) may lie anywhere in the band. (b) Structure under the load
$Q(t)$, with a displacement $P(u)$ to be bounded (dashed: deflection).](artwork/fig-1.png){width=15cm}

## 2.2 Scatter band

The *band* $M_i(t)$ is the set of all pairs $(s, r)$ of stress and creep rate that are admissible
according to the data. It may differ from point to point and in time. For a single stress and two
curves $g_i \leq h_i$ it is

{{7.eq:one-stress}}

and for von Mises creep, with the deviator $\mathrm{dev}\, s$ of the stress,

{{7.eq:mises}}

where $0 \leq g_i \leq h_i$ and $h_i(0) = 0$. In the band of Eq. ({{7.ref:mises}}) the material
creeps in the direction of the deviator without a change of volume, and only the magnitude of the
rate is uncertain. The results of Sections 4 and 5 hold for any set $M_i$, and Eq. ({{7.ref:mises}})
is used for the evaluation only. The gap defined in Section 4 searches the whole band, which
therefore has to be given also for stresses beyond the range of the tests.

A *material in the band* is any history that satisfies Eqs. ({{7.ref:balance}}) to ({{7.ref:band}}).
No creep law is assumed within the band. The material may harden, soften and differ from point to
point.

## 2.3 Creep damage

Creep damage is evaluated by ductility exhaustion, as defined in the R5 procedure [@ainsworth2006].
It is the time integral of the equivalent creep rate divided by the creep ductility $\varepsilon_f$,

{{7.eq:omega}}

At a point that carries a single stress, $\dot{\overline{\varepsilon}} = |\dot{c}|$. The bounds
concern the weighted damage

{{7.eq:weighted}}

If the weights satisfy $\sum_i \varphi_i w_i = 1$, $D_w$ is the mean damage of the region that they
select. The result is a bound on this mean and not on the largest damage in the region. The damage
or the strain *at* a point of a solid is not a suitable quantity, because the bound can grow with
each refinement of the mesh.

## 2.4 Assumptions

Assumptions A1 to A4 are those of the main result, Theorem 3. A5 is used only in Section 3, and A6
and A7 are introduced in Section 5.

**A1 (Structure).** Strains are small. The model satisfies Eqs. ({{7.ref:balance}}) and
({{7.ref:fit}}) with weights $\varphi_i > 0$, and the only displacement that causes no strain at any
point is zero. The load $Q(t)$ and the prescribed strains $m_i(t)$ are given. They may vary and
reverse.

**A2 (Elasticity).** The compliance $S_i$ is that of Hooke's law with $E > 0$ and $-1 < \nu < 1/2$.
Both may vary from point to point and are constant in time. At a point with a single stress only $E
> 0$ is required. The only inelastic strain is creep strain.

**A3 (Band).** At every point and time the pair of stress and creep rate lies in the band $M_i(t)$.
The creep strain is zero at $t = 0$ and continuous in time, and its rate is the derivative from the
right. The time integrals of the creep rate and of the gap defined in Section 4 exist.

**A4 (Ductility).** The ductility at point $i$ is never less than a known value
$\varepsilon_{f,i}^{\min} > 0$, whatever else it depends on.

**A5 (Single stress).** Each point carries a single stress $\sigma_i$, for which a positive
direction is chosen. The band is that of Eq. ({{7.ref:one-stress}}), and its curves $g_i$ and $h_i$
do not decrease with stress.

Assumption A3 is the essential one, and it can only be established by tests. An increase of the
creep rate by damage is covered as long as the rate remains in the band. For continuous loads and
prescribed strains and a creep rate that is a continuous function of stress and time, monotone in
the stress and Lipschitz on every bounded set of stresses, such as that of Norton creep with an
exponent of at least 1, exactly one history exists (Proposition S1.2). In other cases a history is
assumed to exist, and the bounds hold for every history.{>>A referee will ask how the limits of a
band are set in practice: as the envelope of the tests, as a multiple of the standard deviation, or
per cast. The theorems need a hard limit and give no probability. Please add your engineering
judgement for one steel here.<<}

## 2.5 Formal proof

The theorems are stated and proved in Lean 4 [@demoura2021] with the library
Mathlib [@mathlib2020]. A small, fixed program, the kernel, checks every step of a proof. The check establishes that each result follows from its
assumptions, and not that the assumptions describe a material. No step is left unproved, and only
the three standard axioms of Lean are used. The proofs in ordinary mathematics were not themselves
machine-checked.

# 3. Bounds from two solutions

## 3.1 Redistribution of stress

In this section each point carries a single stress (A5). The *slow solution* follows the lower curve
$g_i$ at every point and the *fast solution* the upper curve $h_i$, both from zero creep strain and
under the loads and prescribed strains of the component. In compression the creep rate is negative,
and the upper curve is the lowest magnitude of the rate. If any stress is compressive, the fast
solution therefore differs from the *solution with the highest creep rates*, in which the magnitude
of the rate is the largest in the band at every point.

Solution of Eqs. ({{7.ref:balance}}) and ({{7.ref:fit}}) for the stress gives

{{7.eq:stress}}

where $\sigma_i^{\mathrm{el}}$ is the stress without creep. The *redistribution matrix* $R$ depends
on the elastic stiffness and the weights alone. It is the projection that converts creep strains
into the total strains that result from them (Proposition S1.1). If $R_{ij} > 0$, creep at point $j$
transfers stress to point $i$. If $R_{ij} < 0$, creep at $j$ unloads $i$.

## 3.2 Structures with a single displacement

In a structure with a single displacement $\delta$ the distribution of the strains is fixed. The
strain at point $i$ is $b_i \delta$ with a constant $b_i$. Examples are bars in parallel ($b_i =
1$), a shaft in torsion, a beam with a fixed neutral axis, and a long tube of incompressible
material under pressure. The positive directions can be chosen so that $b_i \geq 0$, and the
redistribution matrix then has no negative entry,

{{7.eq:one-parameter}}

**Theorem 1 (Bounds from two solutions).** Let A1 to A3 and A5 hold for a structure with a single
displacement $\delta$ and strains $b_i \delta$, where the constants $b_i \geq 0$ are not all zero.

(a) The creep strain of every material in the band satisfies, at every point and time,

{{7.eq:two}}

and the displacement $\delta$ lies between those of the two solutions.

(b) Let A4 hold in addition. Let $c_i$ be the equivalent creep strain, let the load and the
prescribed strains be constant in time, let $g_i$ and $h_i$ be zero at zero stress, and let no
stress be negative initially. Then no stress is negative at any time, and

{{7.eq:two-damage}}

*Idea of the proof.* Part (a) is a comparison argument. Let $d_i = (c_i - c_i^{\mathrm{fast}})/b_i$
at the points with $b_i > 0$, and consider a time at which some $d_i$ is positive and the largest of
all. Since $\sum_j R_{ij} b_j = b_i$, $R_{ij} \geq 0$ and $d_j \leq d_i$, Eq. ({{7.ref:stress}})
gives

{{7.eq:two-proof}}

The stress of the material at this point does not exceed that of the fast solution and, as $h_i$
does not decrease, neither does its creep rate. The largest $d_i$ therefore cannot become positive.
For part (b) it is shown that no stress becomes negative under a constant load, so that the creep
strain is equal to the accumulated creep strain. The complete proofs are those of Theorem S1.3 and
Corollary S1.4.

With $R_{ij} \geq 0$ for $i \neq j$ the differential equations for the creep strains are
quasimonotone, and part (a) is the comparison theorem of Müller and Kamke for such systems
[@walter1998; @uhl1998]. The condition on the elastic structure, the structures that satisfy it and
part (b) were not found in the sources consulted.

The conditions on the material are needed, as two computed examples show. Of two parallel bars one
follows a curve that falls above a certain stress, and its creep strain for a material in the band
exceeds that of both solutions. Of three parallel bars one yields, and this bar has a larger creep
strain in the slow solution than in the fast one.

Part (b) needs its further conditions. Let two equal bars that are joined at both ends carry no load
and relax from a prescribed strain, the first in tension and the second in compression. In the fast
solution the second bar creeps at the lowest magnitude of the rate, and its damage is not bounded by
this solution. The solution with the highest creep rates does not bound the damage either, since the
first bar accumulates more if the second creeps slowly.

## 3.3 Necessary and sufficient condition

**Theorem 2 (Condition for bounds from two solutions).** Let A1 and A2 hold, and let each point
carry a single stress with a chosen positive direction. The slow and the fast solution bound the
creep strain of every material in the band, for every load, every prescribed strain and every band
that satisfies A3 and A5, if and only if $R_{ij} \geq 0$ for all $i \neq j$. Positive directions
with this property exist if and only if the points fall into groups that are independent of each
other, each of which is a structure with a single displacement.

The condition can be evaluated before any creep analysis. Its necessity has a mechanical meaning.
Let $R_{ij} < 0$, and let two materials follow one creep law, except that the second creeps more
slowly at $j$ by a constant factor. The law increases with stress, has a continuous slope and is
zero at zero stress, and a constant load produces a stress at $j$ in its positive direction. Point
$i$ is then unloaded less in the second material, which has the *larger* creep strain at $i$ for
some time after loading (Proposition S1.6). The proof of the theorem is that of Theorem S1.5. Its
first part has a known counterpart: a system with a continuous right-hand side has the comparison
property only if it is quasimonotone [@uhl1998]. The second part rests on the known structure of a
non-negative projection [@flor1969].

A beam section that is free to extend and to bend never satisfies the condition if it has fibres at
three or more depths, whatever directions are chosen (Proposition S1.6). No such condition is
available for a solid, where each point carries several stress components.

## 3.4 Section of three fibres

In Fig. 2(a), three equal fibres at the depths $1$, $0$ and $-1$ carry a mean tension $\sigma_N$
without a moment. At equal stress, fibre 3 creeps at $\kappa < 1$ times the rate of the others.
Equilibrium of force and moment gives the stresses $(1 + \xi, 1 - 2\xi, 1 + \xi)\,\sigma_N$. Since
the section remains plane, the three creep rates at steady state lie on a straight line. For a creep
rate proportional to $\sigma^n$ with $n > 0$ this gives

{{7.eq:three}}

Fibre 1 creeps $(1 + \xi)^n > 1$ times as fast as it would if all fibres had its creep rate. For
$\kappa = 1/2$ the increase is {{7.linear_half}} % for $n = 1$ and {{7.power_half}} % for $n = 10$,
and for a third fibre that does not creep it is {{7.linear_zero}} % and {{7.power_zero}} %
(Fig. 2c). The values for $n = 5$ lie between these. For $n = 1$ the creep strain of fibre 1 is also
larger at every time after loading (Proposition S1.7). The slow fibre restrains the section on its
side, the section rotates, and the strain on the opposite side increases. A material that follows
the upper curve of a band in fibres 1 and 2 and creeps more slowly in fibre 3 therefore exceeds the
steady creep rate of the fast solution in fibre 1.

![**Fig. 2.** Section of three equal fibres under a tension $N$, joined by end plates that remain
plane and are free to rotate. At equal stress fibre 3 creeps at $\kappa$ times the rate of the
others. (a) Geometry. (b) Creep rates at steady state over the depth $y$ for $n = 1$ and $\kappa =
0.5$, normalised by the rate of three fibres with equal creep properties (dashed). (c) Creep rate of
fibre 1, normalised in the same way, against $\kappa$. Solid with circles: $n = 1$. Dash-dotted with
triangles: $n = 10$.](artwork/fig-2.png){width=15cm}

# 4. Bounds from one solution

## 4.1 Trial solution and gap

For a general structure the bound is obtained from a single analysis. A *trial solution* is any set
of stresses $\hat{\sigma}_i$, creep strains $\hat{c}_i$ and displacements $\hat{u}$ that satisfies
Eq. ({{7.ref:balance}}) with its own load and Eq. ({{7.ref:fit}}) with the compliances and the
prescribed strains of the component. Its creep strain is continuous in time, and its creep rate
$\hat{r}_i$ is the derivative of this strain from the right. The bounds fail if it jumps, because
the gap defined below does not register the jump. The creep rate is otherwise arbitrary and need not
lie in the band. The trial solution may start with creep strains $\hat{c}_i(0)$, which cause a
residual stress $\hat{\rho}$ in equilibrium with zero load. The elastic energy of a stress field $x$
is $\mathcal{W}(x) = \frac{1}{2} \sum_i \varphi_i \, x_i : S_i x_i$. Two trial solutions are
distinguished: the one for damage carries the load $Q$ of the component, and the one for a
displacement a small unit load in addition (Section 4.3).

The departure of the trial solution from the band is measured by the *gap*

{{7.eq:gap}}

For a single stress the gap is the area of a rectangle (Fig. 3). In the theorems it may be replaced
by any larger number. The gap is zero if the band is a single curve that does not decrease with
stress and the trial solution follows it. It is infinite if the lower curve remains below a fixed
value less than $\hat{r}_i$ at all stresses, however high. Expansion of the product gives

{{7.eq:fitzpatrick}}

With a monotone operator in place of the band, $L_i$ is the function by which Fitzpatrick
represented this operator [@fitzpatrick1988]. The band is in general not monotone.

![**Fig. 3.** Definition of the gap for a single stress. The trial solution (filled circle) has the
stress $\hat{\sigma}$ and the creep rate $\hat{r}$. The gap $\Phi$ is the area of the largest
rectangle between this point and a pair $(s, r)$ of the band (open circle at the maximum). Solid:
upper curve $h$. Dashed: lower curve $g$.](artwork/fig-3.png){width=15cm}

## 4.2 Bound on creep damage

Creep damage is included by an additional term in the gap, with a freely chosen number $k > 0$,

{{7.eq:damage-gap}}

At a point with a single stress $\overline{r} = |r|$.

**Theorem 3 (Bound on creep damage from one solution).** Let A1 to A4 hold, let $k > 0$ and $w_i
\geq 0$, and let a trial solution carry the load $Q$ of the component. Then every material in the
band satisfies

{{7.eq:damage-bound}}

*Proof.* Let $x = \hat{\sigma} - \sigma$, $e = \hat{c} - c$ and $z = \hat{u} - u$ be the differences
between the trial solution and the actual solution. Both carry the load $Q$ and have the same
prescribed strains, which cancel. Equations ({{7.ref:balance}}) and ({{7.ref:fit}}) therefore give

{{7.eq:same-load}}

*Energy of the difference.* Hooke's law is symmetric, so that the rate of $\mathcal{W}(x)$ is the
work of $x$ on $S \dot{x}$. The second part of Eq. ({{7.ref:same-load}}) gives $S_i \dot{x}_i = Y_i
\dot{z} - \dot{e}_i$, and by the first part with $v = \dot{z}$ the term with $Y_i \dot{z}$ does no
work. Hence

{{7.eq:energy-rate}}

*Dissipation inequality.* The unknown pair $(\sigma_i, \dot{c}_i)$ lies in the band. By the
definition of the supremum in Eq. ({{7.ref:damage-gap}}) the product at each point is at most
$\Phi_i^D$ less the damage term for this pair, $k w_i \dot{\overline{\varepsilon}}_i /
\varepsilon_{f,i}^{\min}$. By A4 the latter is at least $k w_i$ times the actual damage rate.
Summation over the points gives

{{7.eq:energy-limit}}

*Integration.* At $t = 0$ the actual material has no creep strain, so that $x = \hat{\rho}$. At the
time $T$ the energy of the difference is not negative. Integration of Eq. ({{7.ref:energy-limit}})
from $0$ to $T$ therefore gives $0 \leq \mathcal{W}(\hat{\rho}) + \int_0^T \sum_i \varphi_i \Phi_i^D
\, dt - k D_w(T)$, and division by $k$ gives Eq. ({{7.ref:damage-bound}}). $\square$

Of the material only four facts are used: it remains in the band, its ductility is at least the
minimum, it has no creep strain initially, and its compliance and prescribed strains are those of
the trial solution. Neither a creep law nor monotonicity is required. The least value over all $k > 0$
is used. Theorem 3 is the case of ductility exhaustion (Corollary S1.11) of a theorem for any damage
measure whose rate is a function of stress and creep rate (Theorem S1.10).

The elements of the proof are known. For two histories of one material with a monotone law the gap
is zero, and the energy of the difference does not increase [@halphen1975]. A trial solution that
does not follow the law can supply energy, and the gap is the largest rate at which it can do so.
For a single stress and one linear law with the creep rate $\Lambda \sigma$ the gap is $(\Lambda
\hat{\sigma} - \hat{r})^2/(4\Lambda)$, the square of the violation of the law, which relates it to
the error measure of Ladevèze [@ladeveze2006].

## 4.3 Bound on a displacement

Let $P(u)$ be any fixed linear function of the displacements, for example the mean displacement of a
loaded face or a mean strain. As in the classical bounds, $P$ is also applied as a load. This unit
load has the elastic stress $\sigma_P$ and the elastic displacement $u_P$, and $f = P(u_P)$.

**Theorem 4 (Bound on a displacement from one solution).** Let A1 to A3 hold, let $k > 0$, and let a
trial solution carry the load $Q + kP$. Then every material in the band satisfies at the time $T$

{{7.eq:displacement}}

The same with $-P$ in place of $P$ gives a lower bound.

The proof follows that of Theorem 3 for the quantity $\mathcal{W}(x) - k P(z)$. The difference $x$
is now in equilibrium with the load $kP$, and the rate of this quantity is at most $\sum_i \varphi_i
\Phi_i$. At the time $T$ the stresses $x$ and $k \sigma_P$ carry the same load. Their difference
carries none and does no work on the strain $S_i \sigma_{P,i} = Y_i u_P$, so that $\mathcal{W}(x)
\geq k^2 f/2$. At $t = 0$ the actual material has no creep strain, and $x = k \sigma_P +
\hat{\rho}$, which determines the initial value. The complete proof is that of Theorem S1.8, with
Corollary S1.9 for the general finite element model.

A solution under $Q$ alone becomes a trial solution for a displacement if $k$ times the elastic
solution for the unit load is added to it and its creep strain is retained.

## 4.4 Evaluation of the gap and choice of the trial solution

For the von Mises band of Eq. ({{7.ref:mises}}) and a trial solution that creeps without a change of
volume, the supremum over two tensors reduces to one over two numbers, the magnitudes $\tau =
\left\| \mathrm{dev}\, s \right\|$ and $\gamma = \left\| r \right\|$ (Proposition S1.12),

{{7.eq:mises-gap}}

The damage term is added inside the supremum. If within a time step the creep rate of the trial
solution is constant, its stress varies linearly and the band and the damage term do not change, the
gap is a convex function of time, and the trapezoidal rule gives an upper bound on its integral.

The simplest trial solution is an ordinary finite element solution for a creep law in the middle of
the band, with only $k$ optimised. An adjoint solution can give a closer bound. Let $c$ be the
solution for a material in the band and $\Lambda_i(t)$ the slope of its creep rate with stress. The
adjoint solution $b^*$ is integrated backwards in time from $T$ under the unit load,

{{7.eq:adjoint}}

where $\rho(b^*)$ is the residual stress that results from the creep strain $b^*$. For damage,
$\sigma_P$ is replaced by $w_i N_i(t) / \varepsilon_{f,i}^{\min}$, where the tensor $N_i$ has the
direction of the creep rate and the magnitude for which $N_i : \dot{c}_i$ is the equivalent creep
rate. The quantity $a_i(t)$ is the sensitivity of the final value to a small increment of creep
strain at point $i$ and time $t$. The trial solution is $\hat{c} = c + k b^*$. It does not always
give a closer bound than $c$ itself (Section 6.2), and numerical optimisation can improve it
further. A material that creeps at the upper limit of the band where $a_i : \dot{c}_i > 0$ and at
the lower limit elsewhere is an adverse material, with which the closeness of the bound is assessed.

The bounds cannot be improved in general. For a single bar under a steady stress and a band around a
linear law they are exact for a suitable $k$ (Section {{7.app:derivations}} of the supplementary
material).

## 4.5 Continuous body

For a continuous body the sums over the integration points become integrals over the volume, and Eq.
({{7.ref:balance}}) becomes the weak form of equilibrium. Theorems 3 and 4 then hold for fields of
finite energy, under the conditions stated in Theorem S1.14 and Corollary S1.15. The unit load $P$
must have a stress of finite energy, which excludes the displacement of a single point of a solid.
The trial solution must be in equilibrium for every admissible displacement. A finite element
solution gives a bound only for the model with its mesh.

# 5. Yielding and increasing stiffness

## 5.1 Bound on creep damage

A thermal stress may exceed the yield stress, and the elastic modulus may increase during creep, for
example where carbides precipitate in a surface that carburises in service
[@companion-c-growing-layer]. New stiffness that forms in a strained material is assumed to be free
of stress at the instant of its formation, so that the elastic law relates rates [@bazant1979]. With
the plastic strain $p_i$, Eq. ({{7.ref:fit}}) becomes

{{8.eq:rate}}

and the back stress $X_i$ of a material with linear kinematic hardening follows

{{8.eq:back}}

For full stress tensors the uniaxial hardening modulus is $3H_i/2$. The creep and plastic strains
are continuous in time. If the load jumps, the jump of the strain is elastic with the current
stiffness.

**A6 (Yielding).** The material yields according to the von Mises criterion with the associated flow
rule under the stress $\sigma_i - X_i$, at a yield stress that may vary with time between known
limits $\sigma_{y,i}^{\min}$ and $\sigma_{y,i}^{\max}$. At each point it either hardens by Eq.
({{8.ref:back}}) with $H_i > 0$, or it does not harden and has no back stress. No change of load
that causes plastic flow is instantaneous.

**A7 (Stiffness).** The moduli $E_i(t)$ and $H_i(t)$ do not decrease with time. They may increase
continuously or in steps, independently at each point. Poisson's ratio is constant in time, with
$E_i$ and $\nu$ in the ranges of A2, and Eq. ({{8.ref:rate}}) replaces Eq. ({{7.ref:fit}}).

The trial solution now has a plastic strain rate $\dot{\hat{p}}_i$ and a back stress $\hat{X}_i$.
With the equivalent plastic rate $\overline{\dot{\hat{p}}}$, defined as in Eq. ({{7.ref:omega}}),
its flow enters through

{{8.eq:flow}}

**Theorem 5 (Yielding materials with increasing stiffness).** Let A1, A3 and A4 hold, but with any
stresses and inelastic strains at $t = 0$, and let A6 and A7 hold with full stress tensors at the points. Let a trial solution
carry the load $Q$ and satisfy Eqs. ({{7.ref:balance}}), ({{8.ref:rate}}) and ({{8.ref:back}}) with
the moduli and prescribed strains of the component at all times. Let its creep and plastic strains
be continuous in time, let its plastic flow preserve volume, and let the von Mises equivalent of
$\hat{\sigma}_i - \hat{X}_i$ not exceed $\sigma_{y,i}^{\min}$. It has no back stress where the
material does not harden. Then for every $k > 0$ and $w_i \geq 0$ every material in the band
satisfies

{{8.eq:evolving}}

Here $\mathcal{W}_0(\hat{\sigma} - \sigma)$ is the elastic energy of the difference of the initial
stresses, evaluated with the initial compliance, and $\mathcal{H}_0$ is the sum of $\varphi_i \,
(\hat{X}_i - X_i) : (\hat{X}_i - X_i)/(2 H_i)$ at $t = 0$ over the points that harden. The initial
stress and back stress of the material therefore have to be known, or a limit of these energies.

The proof is that of Theorem 3, with two additions. The first concerns the stiffness. If the
compliance is differentiable in time, the rate of the energy density of the difference is

{{8.eq:growth}}

The inequality holds because the energy of a given stress does not increase when the modulus
increases at a constant Poisson's ratio. *An increase of the stiffness therefore adds no term to the
bound.* The same holds for increases in steps (Proposition S2.2), but not if the stress is the
product of the current modulus and the total elastic strain (Proposition S2.1).

The second addition concerns the plastic flow. The energy stored by hardening is added to
$\mathcal{W}$. By Hill's principle of maximum plastic work [@hill1948], the flow of the actual
material can only reduce the energy of the difference, because the stress of the trial solution,
less its back stress, lies within every admissible yield surface. The flow of the trial solution
contributes at most $\zeta_i$, which is zero if the yield stress is known and the trial solution
flows as the material does. The complete proof is that of Theorem S2.4. If the material does not
harden at any point, the gap is required only for stresses up to $\sigma_y^{\max}$.

For constant moduli the bound, and a corresponding bound on a displacement, hold also for a
continuous body and for points with a single stress (Theorem S1.16).{>>This section extends the
theory to a modulus that increases in service. It comes from the carburised layer, but it stands
here without that application. If it distracts, Section 5 can be reduced to constant moduli without
a change of the title or the main result.<<}

## 5.2 Steady load and unknown history of the properties

If the load and the prescribed strains are constant in time, the histories of the moduli in
Theorem 5 need not be known. Let $\hat{\sigma}$ be any stress field, constant in time and in
equilibrium with the load, whose von Mises equivalent does not exceed the current yield stress at
any time, or its lowest value if the history is not known. Let the gap $\Phi_i^D$ be evaluated for
$\hat{r}_i = 0$ over all pairs of stress and creep rate that the point may attain at any time, with
the minimum ductility over all times. Then for every $k > 0$ (Theorem S2.8)

{{8.eq:steady}}

Here the time is measured from the end of load application, $\sigma_0$ is the stress at $t = 0$,
residual stress included, and $\mathcal{H}_0$ the sum of $\varphi_i \, X_i : X_i/(2 H_i)$ at $t = 0$
over the points that harden. No creep analysis is required. Since $\hat{r}_i = 0$, the supremum is
attained on the upper curve. The bound is of the classical type for a known law [@martin1966;
@leckiemartin1967; @ponter1974], applied to the upper curve. It is extended to damage, to every
material below this curve, to yielding and to moduli that increase along an unknown history.

# 6. Closeness of the bounds

## 6.1 Procedure

The creep law in the middle of each band is Norton's law with the exponent $n = 5$, and the band
extends from $1/F$ to $F$ times this rate, where $F$ is the *scatter factor*. If the factor of 11
cited in the introduction is the ratio of the limits, $F = \sqrt{11}$. The solution for the middle
of the band is the *reference solution*, by which all values are normalised.

The largest value over the band lies between the *largest value found*, that of an adverse material
from the adjoint solution of Section 4.4, and the bound. Their difference is therefore an upper
limit of the overestimate. In {{7.mixture_cases}} calculations for a section of six fibres this
search gave at least the largest value among the {{7.mixtures}} materials in which each fibre
creeps either at its highest or at its lowest rate throughout.

Two bounds are given: one with the reference solution itself as the trial solution and only $k$
optimised, and one with a trial solution that is improved by numerical optimisation. The strains
given are creep strains. The code was tested against exact solutions and the theorems, but it is not
proved correct.

## 6.2 Beam section and plate with a hole

The first model is a beam section of six equal fibres, free to extend and to bend, in tension with a
small bending moment. The elastic stresses at its faces are 1.2 and 0.8 times the mean stress. The
time considered is that at which the mean stress, held constant, gives a creep strain equal to its
elastic strain at the reference rate. All stresses in the fast solution are tensile, so that it is
also the solution with the highest creep rates.

At the most stressed face the optimised bound on the creep strain is less than 0.2 % above the
largest value found for all scatter factors. At the least stressed face the fast solution is not
conservative (Fig. 4a). For $F = 2$ it gives {{7.strain_fast}} times the reference creep strain,
whereas a material in the band reaches {{7.strain_found}} times. The optimised bound is
{{7.strain_above_2}} % above this value.

The damage of the least stressed fibre with constant ductility behaves similarly (Fig. 4b). For
$F = 2$ the fast solution gives {{7.damage_fast}} times the reference damage, and a material in the
band, whose creep rate differs between the fibres, {{7.damage_found}} times. The bound is
{{7.damage_reference}} times with the reference solution as the trial solution and
{{7.damage_bound}} times with the optimised one, {{7.reference_above_2}} and {{7.damage_above_2}} %
above the largest value found. For $F = \sqrt{11}$ these four values are {{7.wide_fast}},
{{7.wide_found}}, {{7.wide_reference}} and {{7.wide_bound}} times.

![**Fig. 4.** Bounds for a beam section in tension with a small bending moment, $n = 5$, normalised
by the reference solution. The creep rate lies between $1/F$ and $F$ times the reference rate. (a)
Creep strain of the least stressed face and (b) damage of the least stressed fibre of six, against
the scatter factor $F$. (c) Mean damage of a region at the least stressed face against its share of
the depth, for {{7.fibres}} fibres and $F = 2$. Dash-dotted with triangles: bound, reference
solution as the trial solution. Solid with circles: bound, optimised trial solution. Dashed with
open squares: largest value found. Dotted with diamonds: fast
solution.](artwork/fig-4.png){width=15cm}

The bound is less close for a smaller region (Fig. 4c). In a section of {{7.fibres}} fibres and for
$F = 2$ the two bounds on the mean damage of the less stressed half are {{7.region_half_reference}}
and {{7.region_half}} % above the largest value found, and those for the least stressed fibre alone
{{7.region_small_reference}} and {{7.region_small}} %. For the whole section the fast solution gives
the largest value found, and both bounds are less than 0.2 % above it.

The second model is a plate with a hole, a quarter of which is discretised into {{7.tetrahedra}}
tetrahedra with four nodes (Table 1). The damage is the mean over the material within half a radius
of the side of the hole, where the stress is highest, which is {{7.hole_share}} % of the volume. The
solution with the highest creep rates gives almost the largest extension of the loaded edge, and at
the hole a strain and a damage that are up to {{7.plate_fast_below}} % below the largest values
found.{>>The damage in the plate is a new result of this article,
computed with the code of the technical paper. The fast solution is only slightly low at the hole. A
referee may ask for a component in which it is clearly low at the governing location. The technical paper has it for a branched pipe, which is kept for another article.<<}

: **Table 1.** Bounds from one solution for the plate with a hole, normalised by the reference
solution: creep part of the extension of the loaded edge, mean creep hoop strain and mean creep
damage at the hole. In brackets: excess over the largest value found.

{{7.table:plate}}

## 6.3 Wall under cyclic heating

The third model includes yielding. A wall of six equal slices is free to extend but not to bend, and
one side is heated and cooled in three cycles with a dwell in each. The thermal strain is linear
over the thickness, and the elastic thermal stress at the faces is 2.5 times the lowest yield stress
$\sigma_y^{\min}$. A change of temperature takes 1/100 of the duration of a dwell. The reference
creep rate at $\sigma_y^{\min}$, multiplied by this duration, is 0.4 times the yield strain
$\sigma_y^{\min}/E$. The moduli are constant and there is no hardening. The quantity considered is
the accumulated creep strain of the cold face, which is in tension during the dwells. The bound is
that of Theorem S1.16 for a single stress at each point. In the reference solution the faces yield in every cycle. In the
cases computed with a thermal stress of 1.6 times $\sigma_y^{\min}$ the wall yields at the first
heating only.

If the yield stress is known, the optimised bound is {{7.wall_above_low}} to {{7.wall_above_high}} %
above the largest value found for scatter factors from 1.02 to 2 (Fig. 5a). The excess at $F = 1.02$
is due to the time steps and not to the scatter. For a single creep law, $F = 1$, it is
{{7.steps_excess}} % for {{7.steps_tried}} steps in each change of temperature, of which
{{7.steps_used}} are used here.

If the yield stress is known only within limits, the bound increases considerably (Fig. 5b). For $F
= 1.5$ and a highest yield stress 5 % above the lowest, it is {{7.wall_above_5}} % above the largest
value found, and for 25 % it is {{7.wall_above_25}} % above it. The response of the
wall changes much less.

The wall has a single displacement, but Theorem 1 does not apply because it yields. In the cases
computed, the fast solution for the more adverse yield stress was within
{{7.wall_fast_below}} % of the largest value found.

![**Fig. 5.** Accumulated creep strain of the cold face of a wall under three heating cycles, $n = 5$, normalised by the reference solution. The elastic thermal stress is 2.5
times the lowest yield stress. (a) Known yield stress, against the scatter factor $F$ of the creep
rate. (b) $F = 1.5$, against the ratio of the highest to the lowest yield stress. Lines and markers
as in Fig. 4. The largest value found and the fast solution are the larger of the values for the
lowest and the highest yield stress, and nearly coincide.](artwork/fig-5.png){width=15cm}

# 7. Discussion

## 7.1 Implications for assessment

Table 2 lists what each bound requires. For a structure with a single displacement that satisfies
the conditions of its first two rows, two analyses with the curves of the band enclose the creep
strain, and the fast solution with the minimum ductility is conservative for the damage. If such a
structure yields, the fast solution is only an estimate, and a proved limit is obtained from one
trial solution. In other structures the fast solution should not be assumed to be conservative. An
exception, under steady load and temperature and without yielding, is one cast whose creep rate is a
constant multiple of the reference. The highest rate then gives the largest
damage if the ductility is one function of the stress only for all casts
[@companion-e-band-application]. If it depends on the rate, this can fail
[@companion-a-dwell].{>>This section is written for a reader in structural integrity, and the
journal's readers are mechanicians. Please decide how much of it to keep, and check it against your
experience of assessments.<<}

For other structures that do not yield, an existing finite element solution for a creep law in the
middle of the band can be used as the trial solution for damage. The gap is evaluated from its
stresses and creep rates at the integration points, and the least bound over several values of $k$
is taken. Another band, minimum ductility or region does not require another analysis. If the damage
is not acceptable, the band can be narrowed or the trial solution optimised.

If the material yields, the trial solution has to flow at the lowest yield stress and to harden as
the material does. Otherwise the value obtained can be too low. If the component yields in every
cycle and the yield stress is uncertain, the bound can be too wide to be useful (Fig. 5b).

: **Table 2.** Conditions of the bounds. All of them assume small strain and a material that remains
in the band. The first four also assume constant elastic moduli, no yielding and no initial creep
strain. FE model: any finite element model with positive integration weights.

| Quantity | Analysis required | Structure and load | Further conditions | Result |
|:-------------|:----------------|:-------------------|:----------------------|:-----------|
| Creep strain | Two solutions, for the lower and the upper curve (in compression the upper curve is the lowest magnitude of the rate) | Single displacement, one stress at each point; any load | Curves do not decrease with stress | Theorem 1(a) |
| Creep damage | Fast solution | As above; constant load and prescribed strains, no stress negative initially | As above; curves zero at zero stress; minimum ductility | Theorem 1(b) |
| Mean creep damage of a region | One trial solution under $Q$ | FE model; any load | Minimum ductility | Theorem 3 |
| Displacement or mean strain | One trial solution under $Q + kP$ | FE model; any load | None | Theorem 4 |
| Mean creep damage with yielding | One trial solution under $Q$, with plastic flow | FE model with full stress tensors, not plane stress or shells; one stress at each point only with constant moduli; no instantaneous plastic flow | Minimum ductility; limits of the yield stress; moduli known, not decreasing, new stiffness free of stress, Poisson's ratio constant; linear kinematic or no hardening; initial stress and back stress known, or a limit of their energy | Theorem 5, S1.16 |
| Mean creep damage, steady load | One stress field in equilibrium and within yield | As for Theorem 5; constant load and prescribed strains | As for Theorem 5, but history of the moduli unknown | Eq. ({{8.ref:steady}}) |

## 7.2 Limitations

*Validity of the band.* The gap takes the band at all stresses, beyond the range of the tests, and
can be infinite (Section 4.1). A band that is extrapolated may not contain the material, and the
error can then be non-conservative.

*Closeness.* The bound can be far too high where the damage is small, the band is wide or the region
is small (Fig. 4).

*Material model.* Large strain, elastic moduli that decrease, for example on heating or by damage,
and hardening that saturates are not covered. An uncertain direction of creep, as in an anisotropic
steel, requires another formula for the gap than Eq. ({{7.ref:mises-gap}}). The bound of Section 5
was not derived for plane stress and shells.

*Verification.* The closeness of the bounds is an observation in three small models. The
discretisation error is not included. No published test was identified of a structure for which the
bound from one solution is required.{>>The technical paper proposes such a test: a beam that is free
to extend and to bend, of a steel whose scatter was measured on bars of the same cast, with the
displacement bounded before the test. If you know of data for a beam or a frame of this kind, a
comparison would strengthen the article more than any other addition.<<}

*Sources.* The papers of Martin, Leckie and Ponter, of Ladevèze, of Kanno, of Bažant and the second
of Edelstein and Reichel were consulted only as abstracts or in later descriptions, and the R5
procedure itself was not available. An earlier bound over a band may exist.

# 8. Conclusions

The conclusions are for small strain, and 1 to 3 for constant elastic moduli and a material that
does not yield and has no creep strain initially.

1. The solutions for the lower and the upper curve of the band, of which the upper is the lowest
   magnitude of the rate in compression, bound the creep strain of every material in the band if the structure has a single displacement and one stress at each point, and
   if the curves do not decrease with stress. On the further conditions of Table 2 the second
   solution also bounds the creep damage.
2. Among structures with one stress at each point, only sets of independent structures with a single
   displacement have this property for every load, every prescribed strain and every such band.
3. In any finite element model with positive integration weights, one trial solution with an
   arbitrary creep law bounds a displacement or, with the minimum ductility, the mean creep damage
   of a region for every material in the band. The band enters through one scalar at each
   integration point and time, the gap.
4. The bound on damage extends to von Mises yielding with linear kinematic hardening or without
   hardening. If new stiffness forms free of stress and Poisson's ratio is constant, it also extends
   to elastic and hardening moduli that increase during creep, and the increase adds no term. Scatter of the yield
   stress adds a term. Under constant load and constant prescribed strains the history of the moduli
   need not be known.
5. For $n = 5$ and creep rates within a factor of 2 of the reference, the bound on the damage of the
   least stressed fibre of a beam section was {{7.reference_above_2}} % above the largest damage
   found in the band with the reference solution as the trial solution, and {{7.damage_above_2}} %
   with an optimised one. In a wall that yields in every heating cycle the optimised bound on the
   creep strain of the cold face was {{7.wall_above_high}} % above the largest value found for this
   scatter and a known yield stress, and {{7.wall_above_5}} % for a scatter factor of 1.5 and an
   uncertainty of 5 % in the yield stress.

# Use of artificial intelligence in the research

Claude, an AI model made by Anthropic, was used in the research under the direction of the author.
It wrote the Lean definitions, statements and proofs, the proofs in ordinary mathematics and the
computer code, performed the computer algebra and the numerical study, and searched and read the
literature. The versions of the software are listed in the
supplementary material.{>>Elsevier asks that AI used in the research itself is described so that it
can be repeated: the name of the tool, its version and its maker. Please add the versions of Claude
that you used. Your account shows them.<<}
