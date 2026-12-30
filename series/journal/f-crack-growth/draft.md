# Abstract

Boiler components of Type 316H stainless steel in hot carbon dioxide form a carburised layer that
can crack in creep. The article asks how deep cracks grow and whether the bulk stops them. The
growth rate is taken as proportional to $(C^*)^q$ over the local ductility. If ductility and
geometry depend on depth only and the crack does not alter the stress, the depth from a given start
depends on one scalar of the load history, the growth load. For a tensile relaxation dwell with
constant modulus and follow-up, no primary load and $q \leq 1$, it has an upper bound without a
creep law. The crack-tip transient is additional. The bulk is not shown to stop cracks: in published
tests at steady load {{6.past}} of {{6.tests}} deepest cracks passed the layer. With literature
constants, predicted depths are {{6.least}} to {{6.most}} times those measured for equal cracks, and
{{6.advised_least}} to {{6.advised_most}} times for a single crack initially as deep as the layer,
with an equivalent depth. For fracture, bulk properties are conservative with an equivalent depth
containing the layer stress in the assessed state if, among other conditions, the bulk stress is
uniform and the weight function nowhere decreases inwards.{>>The journal's limits for the abstract,
the highlights, the number of words and the number of figures were not checked. Please check its
guide for authors. This abstract is written for a limit of 200 words.<<}

**Keywords:** creep crack growth; $C^*$; carburisation; stress relaxation; multiple cracks; Type
316H stainless steel

# Nomenclature

| Symbol | Meaning |
|:----------------|:------------------------------------------------------------|
| $a$, $a_0$ | depth of the crack, and its initial depth |
| $a_c$ | equivalent depth for growth beyond the layer, with $M$ in steady-state creep, Eq. ({{6.ref:equivalent}}) |
| $a_e$, $\delta$ | equivalent depth for fracture, with $M$ in the state assessed, and the length in it, Eq. ({{6.ref:extra}}) |
| $C^*$, $C(t)$ | crack-tip parameter in steady-state creep and in the transient |
| $c_n$ | driving length of a single shallow crack over its depth, for the creep exponent $n$ |
| $D$, $q$ | constants of the growth law |
| $E$, $E_0$, $\nu$ | modulus of a relaxation dwell, Young's modulus, and Poisson's ratio |
| $f$, $K_r$, $L_r$ | assessment curve, and its ratios for fracture and plastic collapse |
| $g$ | growth function, Eq. ({{6.ref:growth}}) |
| $K$, $K_\mathrm{mat}$, $Y$ | stress intensity factor, toughness, and geometry factor |
| $k$ | creep rate of the bulk over that of the layer at equal stress |
| $M$ | stress of the layer over that of the bulk, in steady-state creep unless the assessed state is named |
| $n$ | creep exponent |
| $P$, $P_L$ | load, and limit load of the cracked section |
| $p$, $p_L$ | creep power of the bulk and of the layer: stress times creep rate, both across the crack |
| $R$, $R_0$ | driving length in steady-state creep, and its elastic value |
| $s$ | spacing of equal cracks |
| $T$ | duration of a dwell |
| $t$, $t_L$ | time, and depth of the layer |
| $V$ | factor for the effect of plasticity on the $K$ of the additional stress |
| $Z$ | elastic follow-up factor |
| $\Delta\sigma$ | stress of the layer in excess of that of the bulk |
| $\varepsilon^c$, $\dot{\varepsilon}$ | creep strain since the start of growth, and creep rate, across the crack |
| $\varepsilon_f$ | creep ductility at the depth of the crack tip, as a fraction |
| $\Lambda$, $\Lambda_L$ | growth load, and its value when a single crack reaches the bulk |
| $\sigma$, $\sigma_0$, $\sigma_L$ | stress of the bulk across the crack, its value at the start of a dwell, and stress of the layer |

# 1. Introduction

Many boiler components of the UK's advanced gas-cooled reactors (AGRs) are made of Type 316H
stainless steel and are exposed to carbon dioxide at high temperature [@eatonmckay2022]. The gas
carburises the steel to a depth of a fraction of a millimetre. The layer is harder than the bulk,
creeps more slowly and is brittle. In steel carburised before testing, cracks were observed along
the grain boundaries of the layer at a creep strain of 0.5 %, and at 1 % their average depth was
close to that of the layer [@eatonmckay2022].

The rate of creep crack growth in laboratory specimens correlates with the parameter $C^*$ and
follows a power of it slightly below one [@webster1994]. In the model of Nikbin, Smith and Webster
the material in a small zone ahead of the tip fails when its creep ductility is exhausted, so that
the rate is inversely proportional to the ductility [@nikbin1986]. In creep-fatigue tests of
creep-ductile materials the average growth rate of a cycle is expressed as a function of the average
of the related parameter $C_t$ [@astme2760]. A crack in a carburised component differs in three
respects from one in a standard specimen. The stress often relaxes during each dwell and returns
with the next cycle. The ductility and the creep strength change with depth. A brittle layer can
crack at many places, and parallel cracks shield each other [@katinic2014].

The consequences for assessment are not settled. Cracks have been assumed to arrest near the depth
of the layer, which later tests put in doubt [@chevalier2018]. For fracture, the SINTAP/FITNET
procedure regards the properties of the weaker of two materials as conservative, but does not treat
the stress of a hard layer [@zerbst2007]. For a load that relaxes, a calculation of growth needs the
creep rate throughout the dwell, which depends on the cast and on the hardening from previous
dwells.

The present work asks how deep a crack from a carburised layer grows by creep under loads that relax
and return, whether the ductile steel beneath stops it, and what an assessor may assume.

Most of the means are known: the growth law, the separation of variables, the interpolation of the
transient at the crack tip [@ehlers1981], the inequalities of Jensen and of Chebyshev, and the
failure assessment diagram. One result was not found in the sources consulted and may be new, the
bound on creep crack growth in a dwell without a creep law (Theorem 3). The creep damage of a dwell
is bounded in [@companion-a-dwell]. Some sources were consulted only as abstracts or through later
descriptions [@nikbin1986; @he1981; @riedel1980; @katinic2014; @zimina2025], and of the test
standard only the published scope [@astme2760].{>>This paragraph carries the claim of novelty, and
only you can settle it. The search was made by an AI model. Please make your own, above all for
bounds on C(t) or C* under displacement control.<<} The R5, R6 and RCC-MR procedures were not
available, so that some of the results may be known there.{>>Please ask someone who has R5 Volume
4/5 and R6 whether they give a limit for the growth in a relaxation dwell, a rule for a crack that
leaves a carburised layer, or a rule for crack arrays. If they do, this paragraph and Section 7.1
change.<<} The article is made from a technical paper by the author [@cakstins2026f]. Numbers that
begin with S refer to the supplementary material.

# 2. Model

## 2.1 Growth law

A crack of depth $a(t)$ grows from the surface of a body that creeps (Fig. 1a). The stress
$\sigma(t)$ and the creep rate $\dot{\varepsilon}(t)$ are those of the uncracked body at the
location of the crack, both in the direction across the crack. Their product $p$ is termed the
*creep power* here. The crack-tip parameter is

{{6.eq:cstar}}

where the *driving length* $R$ depends on the geometry, the creep exponent and the stress state. The
reference stress estimate has this form with $R = R_0 = (K/\sigma)^2$, where $K$ is the elastic
stress intensity factor [@hughes2019]. The crack grows at the rate

{{6.eq:law}}

where $\varepsilon_f(a)$ is the creep ductility at the depth of the tip and $D$ and $q$ are
constants.

The stress state is given by the strain rate along the crack front. Relative to that across the
crack it is $-1/2$ in uniaxial tension, zero in plane strain and 1 in equibiaxial tension, the state
of a wall under a thermal stress. Driving lengths are for uniaxial tension here unless another state
is named, because the tests of Section 6 are bars. The equivalent strain rate of an incompressible
material does not change if the strain rate along the front changes its sign. At a given stress
across the crack, $C^*$ is therefore the same in uniaxial and in equibiaxial tension. In the latter
the creep rate across the crack is half as high, and $R$ is twice as large. If $p$ is calculated
with the creep rate of a bar at the same stress, $R$ for uniaxial tension applies to both.

![**Fig. 1.** Model of a crack in a carburised layer. (a) Cracks of depth $a$ and spacing $s$ that
grow from the surface through a layer of depth $t_L$ (hatched) into the bulk. (b) Load history with
three relaxation dwells. The area under the curve is the growth load $\Lambda$. (c) Resistance of
the material. The curve of $1/g$ is low in the brittle layer and high in the ductile bulk, and the
crack is at the depth at which the two shaded areas are equal.](artwork/fig-1.png){width=15cm}

## 2.2 Layer and bulk

The layer has the depth $t_L$ and a lower ductility than the bulk. At equal stress it creeps more
slowly than the bulk by the factor $k$, with the same creep exponent $n$. Layer and bulk are bonded
and have the same creep rate ahead of the crack. In steady-state creep the layer therefore carries
$M = k^{1/n}$ times the stress of the bulk [@companion-b-existing-layer]. The symbols $\sigma$ and
$p$ denote the stress and the creep power of the bulk. While the tip is in the layer, the higher
creep power of the layer is included as a factor $M$ in $R$.

## 2.3 Assumptions

Each result of Sections 3 to 5 names those of the following assumptions that it requires.

**A1.** Growth is by creep only and follows Eqs. ({{6.ref:cstar}}) and ({{6.ref:law}}) with constant
$D > 0$ and $q > 0$. Fatigue is not included.

**A2.** The ductility and the driving length depend on depth only. They are positive, and continuous
except at steps, where the values of the material ahead of the tip apply. The stresses of layer and
bulk keep a constant ratio, and the crack changes neither the stress nor the creep rate that load
it.

**A3.** A crack of depth $a_0$ is present at the start. Its depth is continuous in time.

**A4.** The creep power is not negative, and the integral of $p^q$ over the time considered is
finite. Jumps of the load are permitted.

**A5.** For a relaxation dwell: the stress is continuous in time and at no time compressive, and it
changes only because creep strain replaces elastic strain, with a constant modulus $E > 0$ and a
constant elastic follow-up factor $Z > 0$. The creep rate is not negative, and the creep strain of
the dwell is finite. There is no primary load.

**A6.** For fracture after penetration of the layer: the crack tip is in the bulk, and the crack is
less deep than the wall is thick. The bulk stress $\sigma > 0$ is uniform over the depth of the
crack. The additional stress $\Delta\sigma \geq 0$ of the layer does not increase with depth, and
its stress intensity factor is multiplied by a factor $V \geq 0$ for the effect of plasticity and
added. The weight function of the crack does not decrease from the mouth to the tip. The proof
stress is nowhere in the ligament below that of the bulk, and the limit load is the proof stress
integrated over the ligament.

That the driving length does not depend on time is exact for power-law creep with a single exponent
and a constant stress state. The time to initiation is not modelled.

## 2.4 Input data and numerical methods

The input data for Type 316H steel at 550 °C are listed in Table 1. The creep exponent of 9.82 was
measured on the steel of the tests. Dwells require a law with primary creep, and that of Table 1 has
the exponent 8.2 for secondary creep.

: **Table 1.** Input data. Ductilities are fractions in the equations.

{{6.table:inputs}}

The driving length was computed with a finite element program written for this purpose. Steady-state
power-law creep is solved as the equivalent nonlinear elastic problem, with eight-node elements and
a uniform strain rate along the crack front that sets the stress state. The mesh represents one cell
of an array of equal, parallel edge cracks, and a tall cell represents a single crack. $C^*$ is
evaluated as an energy integral over a domain around the tip. For single cracks it varied by at most
{{6.domains}} % between domains, and by {{6.near_spread}} % with a layer. For $n = 1$ and a shallow
crack in uniaxial tension the program gave $R = {{6.single_linear}}\,a$, and the exact value is
${{6.single_exact}}\,a$. The elastic $K$ under a non-uniform stress was obtained from the singular
integral equation of the crack.

## 2.5 Formal proof and use of artificial intelligence

The numbered results are proved in the proof assistant Lean 4, whose kernel checks every step. The
steps that the article adds to the technical paper are proved in the same way, among them those on
the stress state, on a wall strained in two directions and on the coefficient of the transient. The
check establishes that a result follows from the assumptions, and not that these describe the steel.
The printed proofs, under the numbers given with each result, are in the supplementary material and
were not themselves machine-checked.

Claude, an AI model made by Anthropic, wrote the proofs and the computer code, performed the
numerical study, and searched and read the literature, under the direction of the author.{>>Elsevier
asks that AI used in the research itself is described so that it can be repeated: the name of the
tool, its version and its maker. Please add the versions of Claude that you used. Your account shows
them.<<}

# 3. Growth under a varying load

## 3.1 Growth load and resistance

With Eq. ({{6.ref:cstar}}) the growth rate of Eq. ({{6.ref:law}}) is the product of a function of
depth and a function of time,

{{6.eq:growth}}

The *growth function* $g$ contains the geometry and the material. The load history enters through
one scalar, termed the *growth load* here,

{{6.eq:load}}

**Proposition 1 (Growth load).** Assume A1 to A4. At every time the depth satisfies

{{6.eq:balance}}

For a given initial depth, the depth is therefore the same function of the growth load for every
load history. Of two such cracks, one is no deeper than the other exactly when its growth load is no
larger.

This is the separation of variables ({{6.result:separation}}). The integral on the left-hand side is
termed the *resistance* between two depths. The growth loads of successive dwells are added, and the
depth at the end of service follows from one evaluation of the resistance (Fig. 1b and c). The
sequence of the dwells matters only if a dwell changes the growth load of later ones, as strain
hardening does.

A growth function that is nowhere lower gives a crack that is not shallower
({{6.result:materials}}), so that an upper estimate of the driving length is conservative. The same
holds for a greater initial depth, because it leaves a smaller resistance up to any later depth.

## 3.2 Ductility profile, passage and arrest

The growth load that takes a crack from $a_0$ to a depth $b$ is

{{6.eq:ductility}}

where the mean ductility $\overline{\varepsilon}_f$ has the weight $1/R^q$. The growth load to a
given depth is thus proportional to the ductility. If the assumed ductility never exceeds the actual
ductility at the tip, the predicted depth is never less than the actual depth, for the same initial
depth, driving length, creep power, $D$ and $q$ ({{6.result:ductility}}). This also holds if the
actual ductility depends on stress and creep rate.

**Proposition 2 (Passage and arrest).** Assume A1 to A4, and let $b > a_0$. If $g(x) \geq m > 0$ at
every depth from $a_0$ to $b$, the crack is deeper than $b$ once $\Lambda > (b - a_0)/m$. If instead
$g(x) \leq \beta(b - x)$ at every depth $x < b$, with $\beta \geq 0$, the crack never reaches $b$,
however large the growth load, and

{{6.eq:arrest}}

The first part ({{6.result:arrest}}) applies to a layer on a more ductile bulk. If the driving
length is nowhere below $R_{\min} > 0$ between $a_0$ and $b$, and the ductility nowhere above
$\varepsilon_{\max}$, the growth function is nowhere below $m = D\,R_{\min}^q/\varepsilon_{\max}$. A
step in ductility thus slows the crack and does not stop it. The second part requires a growth
function that decreases to zero at least in proportion to the remaining distance, for example
because the stress does so at depth. A threshold of the growth law, which A1 excludes, would have
the same effect.

## 3.3 Relaxation dwell

A dwell of duration $T$ starts at the stress $\sigma_0$. Under A5 the stress decreases at the rate

{{6.eq:relax}}

For $Z = 1$ the total strain is constant. For $Z > 1$ the surrounding structure unloads elastically,
and the same decrease in stress is accompanied by $Z$ times the creep strain. The modulus $E$
relates the stress and the creep strain across the crack. For a bar it is Young's modulus $E_0$,
which is used here.

**Theorem 3 (Growth load of a relaxation dwell).** Assume A5 and $0 < q \leq 1$. Then, whatever the
creep law,

{{6.eq:anylaw}}

The proof ({{6.result:any-law}}) combines an energy balance with Jensen's inequality. By Eq.
({{6.ref:relax}}) the creep work per unit volume, $\int \sigma\dot{\varepsilon}\,dt$, equals
$Z(\sigma_0^2 - \sigma(T)^2)/(2E)$, whatever the creep rate. For a given creep work and duration,
the integral of $p^q$ is greatest if the creep power is constant. The growth in a dwell is thus
limited by $Z$ times the elastic energy stored at its start. If the stress at the end of the dwell
is known, $\sigma_0^2$ in Eq. ({{6.ref:anylaw}}) can be replaced by $\sigma_0^2 - \sigma(T)^2$.

The bound increases with $T^{1-q}$, whereas the sum of the bounds for $N$ equal dwells is
proportional to $N$.

![**Fig. 2.** Growth load of one relaxation dwell over the bound of Theorem 3, as a function of the
relaxed stress, for $q = 0.85$ and without the transient at the crack tip. Thin solid: the bound.
Dotted: the bound with the stress at the end of the dwell. Dash-dotted, dashed and thick solid:
Norton creep with $n$ = 3, 5 and 9.82, with the maximum marked. Triangles: dwells of 10 to 100 000 h
(from right to left) from 189 MPa, computed with the primary and secondary creep of Table 1, for
$Z = 1$ (filled) and $Z = 3$ (open).](artwork/fig-2.png){width=15cm}

For Norton creep the growth load is greatest at one ratio of final to initial stress,
{{6.norton_ratio}} for $n = 9.82$ and $q = 0.85$, and is then {{6.norton_share}} of the bound (Fig.
2). A creep rate higher than that at the maximum gives less growth, because the stress relaxes early
in the dwell ({{6.result:worst}}, for $n > 1$ and $0 < q < 1$). The highest creep rate of a scatter
band is therefore not always the most severe one, as for creep damage [@companion-a-dwell]. With the
primary and secondary creep of Table 1, for dwells of 10 to 100 000 h from 189 MPa, the bound is
{{6.bound_low}} to {{6.bound_1_high}} times the computed value for $Z = 1$ and {{6.bound_low}} to
{{6.bound_3_high}} times for $Z = 3$. It is least accurate for short dwells, in which little stress
relaxes.

**Transient at the crack tip.** After an elastic start the field at the crack tip is at first
stronger than in steady-state creep, and the excess decreases in inverse proportion to time
[@riedel1980]. It is added to $C^*$,

{{6.eq:transient}}

For a steady load this is the interpolation $C^*(1 + t_T/t)$ of Ehlers and Riedel [-@ehlers1981]
with the transition time $t_T = K^2/((n + 1)E\,C^*)$. In plane strain, with the additional factor
$1 - \nu^2$ in $t_T$, they found it accurate to 5 % for the stresses at the tip of a compact tension
specimen. The exponent $n$ is that of secondary creep. If the product of stress and strain near the
tip keeps its initial value, the primary creep of Table 1 gives a lower coefficient,
{{6.primary_part}} in place of $1/(n + 1) = {{6.secondary_part}}$. If the depth is practically
constant in the dwell, and $0 < q < 1$, then

{{6.eq:total}}

({{6.result:transient}}). The creep law enters through its exponent only. For a single shallow crack
$R_0/R$ is constant, {{6.transient_ratio}} for $n = 8.2$. The growth load of a dwell after an
elastic start is then at most the right-hand side of Eq. ({{6.ref:total}}) divided by $R^q$, and the
depth may change in the dwell. The second term in the brackets is {{6.transient_share_1}} times the
first at $Z = 1$ and {{6.transient_share_3}} times at $Z = 3$.

In a wall that is strained equally in both directions, the modulus in the first term is
$E_0/(1 - \nu)$. The bound then holds for the creep rate of the wall, for which $R$ is twice as
large. The first term is then {{6.wall_factor}} times that of a bar for $q = 0.85$ and $\nu = 0.3$,
while the second term keeps $E_0$.

# 4. Growth through the layer

## 4.1 Driving length of single and neighbouring cracks

For a single crack that is shallow relative to the wall, the driving length is proportional to the
depth, $R = c_n\,a$, and $c_n$ increases with the creep exponent (Fig. 3a), as is known for cracks
in large bodies [@he1981]. For $n = 9.82$ it is {{6.single_factor}} in uniaxial tension, twice that
in equibiaxial tension and {{6.single_plane}} in plane strain, where the creep rate across the crack
at a given stress is lower. At this exponent, the elastic value of $3.95\,a$ with the creep rate of
a bar at the remote stress gives a $C^*$ that is too low by a factor of {{6.elastic_low}} in
uniaxial and equibiaxial tension, and too high by a factor of {{6.elastic_high}} in plane strain.

Closely spaced cracks unload the material between them. By the energy argument of Rice [-@rice1968]
for a cracked strip, the driving length of deep cracks with the spacing $s$ is a fraction of the
spacing and independent of the depth. In uniaxial tension the strip between two cracks still creeps
along the front, which reduces this fraction. The two limits are combined as

{{6.eq:limits}}

For $n = 9.82$ the second limit is ${{6.deep_factor}}\,s$. The finite element results are within
{{6.strip_error}} % of it up to $s = 6a$, and within {{6.alone_error}} % of the first limit from
$s = 32a$ (Fig. 3b). Eq. ({{6.ref:limits}}) is most inaccurate where the two limits are equal, at
$s = {{6.crossing}}\,a$. It is up to {{6.miss}} % too high there for the two exponents computed.

![**Fig. 3.** Driving length of surface cracks in uniform material, by finite elements. (a) Single
shallow crack in three stress states. Filled circles: uniaxial tension, with $c_n$ = {{6.factors}}
for $n$ = 1, 3, 5, 7, 8.2, 9.82 and 12. Open triangles: equibiaxial tension, open squares: plane
strain, dotted: elastic value $(K/\sigma)^2/a$. (b) Array of equal cracks in uniaxial tension.
Filled circles and solid line: finite elements and Eq. ({{6.ref:limits}}) for $n = 9.82$. Open
squares and dashed line: the same for $n = 1$.](artwork/fig-3.png){width=15cm}

For $q = 0.85$ the depth of a single shallow crack tends to the power {{6.power_single}} of the
growth load. In an array it becomes linear. At the spacings considered in Section 6, 0.42 and 0.83
mm, a single crack 0.2 mm deep grows {{6.alone_high}} and {{6.alone_low}} times as fast as a crack
in the array.

The shielding requires neighbours of similar depth. For an array of deep cracks alone, $4a$ apart,
$C^*$ is ${{6.gap4_none}}\,pa$ ($n = 9.82$). Cracks of half the depth halfway between them lower this to ${{6.gap4_half}}\,pa$.

## 4.2 Creep power in the layer

At equal creep rate, the creep powers of layer and bulk are in the ratio of their stresses. For one
creep exponent $n$ and a creep rate above zero ({{6.result:powers}}),

{{6.eq:powers}}

where $\dot{\varepsilon}_L(\sigma)$ is the creep rate of the layer at the bulk stress. For $k = 22$
and $n = 9.82$ the two ratios are {{6.stress_ratio}} and {{6.nominal}}. For a crack much shallower
than the layer, the stress and the creep law of the bulk, with the ductility of the layer, thus
underestimate the growth rate by a factor of {{6.bulk_growth}} only. The stress of the bulk in the
creep law of the layer underestimates it by a factor of {{6.nominal_growth}} and must not be used.

Near the interface the bulk ahead of the tip creeps faster and allows a larger opening of the crack.
In the finite element analyses of a single crack with $M = {{6.stress_ratio}}$, $C^*$ exceeds the
value from the creep power at the depth of the tip by {{6.near_half}} % at half the depth of the
layer, {{6.near_before}} % at $0.95\,t_L$ and {{6.near_last}} % at $0.99\,t_L$ (a factor of
{{6.near_growth}} in growth rate). Beyond the interface the excess is {{6.near_first}} % at
$1.005\,t_L$, {{6.near_after}} % at $1.05\,t_L$ and {{6.near_far}} % at $4\,t_L$. It still increases
towards the interface at the closest depths computed. From $1.005\,t_L$ to $4\,t_L$ it is covered by
the driving length

{{6.eq:equivalent}}

with the equivalent depth $a_c$, in which $M$ is the ratio in steady-state creep. This is an
observation in the cases computed and is not proved. Depths closer to the interface have little
influence: a start at $1.005\,t_L$ in place of $t_L$ increases the depths predicted with $a_c$ in
Section 6.3 by at most {{6.near_depth}} %.

## 4.3 Penetration of the layer

**Proposition 4 (Creep strain to penetration).** Assume A1 to A4 for a crack that grows from $a_0$
to $b$ in material of uniform ductility $\varepsilon_f$, at a steady stress $\sigma_L > 0$ and a
steady creep rate $\dot{\varepsilon} > 0$, with a driving length that is continuous between these
depths. When the crack reaches $b$, the creep strain since the start of its growth is given by

{{6.eq:used}}

where the ductility does not appear on the right-hand side ({{6.result:used}}). Here $R$ is the
driving length for the stress $\sigma_L$ of the material itself, without the factor $M$.

A lower ductility thus shortens the time to penetration and the time to exhaustion by the same
factor. For the stresses, creep rates and layer depths of the tests of Section 6, with $a_0 = 0.02$
mm, the crack penetrates the layer when the creep strain has reached {{6.used_low}} to
{{6.used_high}} % of the ductility. The largest value becomes {{6.used_vanishing}} % if the initial
depth tends to zero.

## 4.4 Growth beyond the interface

At the interface the growth rate decreases by the ratio of the two ductilities times $M^q$. For
ductilities of 1 and 21 % this is a factor of {{6.slowing}}, which mainly repeats the assumed
ductilities: layer ductilities of 0.3 and 5 % give {{6.slow_brittle}} and {{6.slow_ductile}}. Beyond
the interface a single crack accelerates again, whereas cracks in an array approach a constant rate
(Fig. 4).

![**Fig. 4.** Depth of a crack relative to the depth of the layer, as a function of the growth load
relative to the value $\Lambda_L$ at which a single crack reaches the interface. Uniaxial tension,
initial depth 0.02 mm, $t_L = 0.14$ mm, ductilities of 1 and 21 %, $n = 9.82$. (a) Single crack.
Dotted: ductility and stress of the layer at every depth, solid: layer and bulk, dashed: bulk at
every depth. (b) Layer and bulk. Solid: single crack, dash-dotted and dashed: arrays with
$s = {{6.far_ratio}}\,t_L$ and ${{6.near_ratio}}\,t_L$. Shaded: layer. The excess of $C^*$ at the
interface is not included.](artwork/fig-4.png){width=15cm}

# 5. Fracture after penetration of the layer

Fracture and plastic collapse are assessed with a failure assessment diagram [@zerbst2007],

{{6.eq:diagram}}

where $K_\mathrm{mat}$ is the toughness, $P$ the load and $P_L$ the limit load of the cracked
section. A penetrated layer is not part of the ligament and does not contribute to the limit load.
It does contribute to $K$, because after creep or yielding it carries a higher stress than the bulk.

**Theorem 5 (Fracture with a penetrated layer).** Assume A6, and let $Y$ be the geometry factor of
the crack at its actual depth $a$ under the bulk stress alone. Then

{{6.eq:extra}}

If Eq. ({{6.ref:diagram}}) is met under a load $P \geq 0$ with the right-hand side for $K$, the
toughness of the bulk and the limit load of the bulk, it is met for the section with the layer, for
every assessment curve $f$ that does not increase with $L_r$. For a sharp layer that carries $M$
times the stress of the bulk, $\delta = V(M - 1)\,t_L$.

The proof ({{6.result:extra}} and {{6.result:bulk}}) uses Chebyshev's integral inequality for the
weight function and the additional stress. The ratio $M$ is that of the stresses in the state that
is assessed: {{6.stress_ratio}} for this steel in steady-state creep, and {{6.strength}} if layer
and bulk are at their proof stresses of Table 1. The depth $a_c$ for growth must therefore not be
used for fracture. For a crack of 0.25 mm, a layer of 0.2 mm and $V = 1$, $a_c$ is {{6.state_creep}}
mm and $a_e$ at the proof stresses is {{6.state_yield}} mm, so that $K$ from $a_c$ would be too low
by a factor of {{6.state_k}}.

![**Fig. 5.** Stress intensity factor of a crack that has penetrated a layer of higher strength,
relative to the value for the stress of the bulk alone, with $V = 1$. Solid and dashed: bound of
Theorem 5 for $M$ = {{6.strength}} and {{6.stress_ratio}}. Dotted and dash-dotted: exact values of
an elastic edge crack. Filled circles and open squares: finite elements in uniaxial tension, square
root of the ratio of the energy integrals when layer and bulk deform inelastically with the exponent
9.82.](artwork/fig-5.png){width=15cm}

**Accuracy and range of validity.** For an elastic edge crack at least 5 % deeper than the layer,
the exact effect of the layer is {{6.exact_low}} to {{6.exact_high}} of the bound on it, that is, of
$\delta/a$ (Fig. 5). When both materials deform inelastically, it is {{6.fe_share_low}} to
{{6.fe_share_high}} in the cases computed, from $1.005\,t_L$ to $4\,t_L$. The condition on the
weight function restricts the use for deep cracks. For a surface crack ten times as long as deep, in
a tube with an inner radius of ten wall thicknesses, three tabulated solutions for stresses that
decrease with depth [@zerbst2007] give at most {{6.tube_shallow}} of the bound to half the wall
thickness, but one exceeds it by {{6.tube_deep}} % at 0.8 of the thickness. Where the wall can
rotate, the condition fails earlier: for an additional stress that decreases linearly to zero at the
tip, an estimate at half the wall thickness gives {{6.along_5}} to {{6.free_5}} of the bound. In
such cases $K$ should be calculated from the stress profile.

**Toughness of the layer.** No measured toughness of a carburised layer was available. An unstable
crack is taken to arrest at the first depth at which $K$ times a dynamic factor is below the arrest
toughness [@zerbst2007]. If the bulk meets this condition at the interface, a crack that becomes
unstable in the layer arrests there or before, whatever the toughness of the layer
({{6.result:run}}). For a layer of 0.2 mm at its proof stress of 516 MPa, $Y = 1.12$ and a dynamic
factor of 1.5, an arrest toughness of {{6.arrest}} MPa√m is sufficient. No arrest toughness of this
steel was found. The lowest toughness found for the start of tearing is {{6.toughness}} MPa√m, at
the tip of a creep crack and at room temperature [@mehmanparast2018].

# 6. Comparison with published tests

## 6.1 Tests and evaluation

Eaton-Mckay et al. [-@eatonmckay2022] interrupted {{6.tests}} creep tests on Type 316H steel at 550
°C that had been carburised before testing, and measured the cracks on sections. The specimens were
round bars of 7 mm diameter, and the layers were approximately 0.03, 0.07 and 0.14 mm deep. The
tests were run at a steady load of {{6.stress_low}} to {{6.stress_high}} MPa, up to a creep strain
of {{6.strain_low}} to {{6.strain_high}} % and for up to {{6.hours_high}} h. A section contained 48
cracks on average, which corresponds to a spacing of 0.42 mm if the cracks were counted on one edge
of the section and of 0.83 mm if they were counted on both. The publication does not state which
applies, and both values are used.{>>The authors of the tests can settle this with one e-mail. It
decides between the two kinds of circles in Fig. 6a and changes the mean ratio from {{6.mean_near}}
to {{6.mean_far}}.<<}

The growth load of a test is calculated from the measured creep strain $\varepsilon^c$ and time $t$
as $(\sigma\varepsilon^c)^q\,t^{1-q}$, which is exact for steady creep and an upper value for any
other creep curve at steady stress. No input was fitted to the crack depths, but the bulk ductility
of 21 % was selected after a value of 2.3 % had been tried. The driving lengths are those for
uniaxial tension. The results replace the predictions and the implied ductilities of the technical
paper, which are for plane strain.

All tests were loaded above the proof stress of the bulk in Table 1. The plastic strain on loading,
up to {{6.plastic_thick}} % for the 0.14 mm layers and {{6.plastic_thin}} % for the thinner ones, is
not included and can have opened cracks in the thinner layers before creep began. After such loading
the layer carries more than $M = {{6.stress_ratio}}$ times the stress of the bulk until steady-state
creep is reached, so that A2 is violated at first (Section 6.3).

## 6.2 Shape of the growth curve

No ductility and no value of $D$ are needed here. The exponent for which the depth of the deepest
cracks best follows the growth load, with a separate level for each cast and carburising treatment,
is $q$ = {{6.q_deep}} (95 % interval {{6.q_deep_low}} to {{6.q_deep_high}}), which agrees with the
value of 0.85 from the literature. A depth that depends on the creep strain alone is not excluded at
the 95 % level.

For the 0.14 mm layers, with $q = 0.85$ and steady creep in each test, the depth of the deepest
cracks increases linearly with the growth load (Fig. 6b). The line starts at {{6.line_start}} ±
{{6.line_start_error}} mm and shows no significant curvature. By Eq. ({{6.ref:balance}}) a growth
function that does not decrease with depth gives a curve that is convex ({{6.result:shape}}). A
single crack in uniform material has such a growth function, whatever its ductility. If it starts
from a depth far below 0.1 mm, its curve cannot follow the measured line. Loading alone was reported
to leave no cracks in these layers. For the thinner layers the start of the line, {{6.thin_start}} ±
{{6.thin_start_error}} mm, permits no conclusion.

No plateau of the depth was observed at the interface, and {{6.past}} of the {{6.tests}} deepest
cracks were deeper than the layer. The tests thus give no evidence that the bulk stops the cracks,
but do not exclude it for individual cracks, because no crack was followed in time.

## 6.3 Predicted depths

For the deepest crack of each test (Table 2), an array, the two ductilities and an initial depth of
0.02 mm, the predictions are on average {{6.mean_near}} and {{6.mean_far}} times the measured depths
for the two spacings, with scatter factors of {{6.scatter_near}} and {{6.scatter_far}} (Fig. 6a). A
fixed multiple of the depth of the layer, a rule without mechanics, has {{6.rule_scatter}}.

: **Table 2.** Predicted depth of the deepest crack over the measured depth in the 23 tests, for
variants of the model in uniaxial tension. Two ductilities are those of layer and bulk. With one
ductility throughout, the layer still carries $M$ times the stress. The mean is the geometric mean,
and the scatter factor is the exponential of the standard deviation of the logarithm of the ratio.
*With $a_c$*: driving length of Eq. ({{6.ref:equivalent}}). The other rows omit the excess of $C^*$
at the interface (Section 4.2).

{{6.table:models}}

![**Fig. 6.** Comparison with the deepest cracks of the 23 tests, in uniaxial tension. (a) Predicted
and measured depth. Filled and open circles: array with $s$ = 0.42 and 0.83 mm, layer and bulk, from
0.02 mm. Triangles: single crack from the interface with $a_c$, Eq. ({{6.ref:equivalent}}). Dashed:
equality, shaded: within a factor of two. (b) Depth as a function of the growth load, relative to
the smallest growth load of the tests. Filled circles: 0.14 mm layers, open squares: thinner layers,
dashed: linear fit to the circles. Solid, dash-dotted and dotted: arrays with $s$ = 0.42 and 0.83 mm
and single crack, all from 0.02 mm and without $a_c$. The curves are for a layer of 0.14 mm and are
not fitted.](artwork/fig-6.png){width=15cm}

**Brittle layer.** With the bulk ductility at every depth the mean ratio is {{6.bare_low}} to
{{6.bare_high}} for the arrays and for a single crack, and at least {{6.bare_below}} of the
{{6.tests}} cracks are deeper than predicted. With the constants of Table 1, a brittle layer is
therefore needed to explain the depths.

**Neighbouring cracks.** A single crack behind the brittle layer is predicted too deep in every
test, by factors of {{6.single_mean}} on average and {{6.single_most}} at most. Its scatter factor
of {{6.single_scatter}} is close to that of the arrays, so that neighbouring cracks are not needed
to explain the scatter. Its curve is convex, in contrast to the measured line (Fig. 6b). The arrays
give lines with slopes of {{6.slope_near}} and {{6.slope_far}} µm for each unit of growth load (MPa,
h), against the measured {{6.line_slope}} ± {{6.line_slope_error}} µm, but these start at
{{6.predicted_start}} mm and not at {{6.line_start}} mm.

In {{6.shallow_tests}} of the {{6.tests}} tests the mean depth is at most half the greatest. The
unknown spacing of the deep cracks then governs (Section 4.1). Four times the spacing gives the
lowest scatter factors of all variants. The array at the smaller spacing is no upper limit: for the
deepest crack of all, {{6.worst_depth}} mm, the ratio is {{6.least}}.

**Influence of the assumptions.** With the driving lengths for plane strain the mean ratios of the
arrays were {{6.stored_near}} and {{6.stored_far}} in the technical paper. The lower values here do
not confirm the model. Finite element values in place of Eq. ({{6.ref:limits}}) give {{6.fe_near}}
and {{6.fe_far}}. A crack as deep as the layer from the start changes the mean ratio by at most
{{6.start_change}} %.

A single crack from the interface with $a_c$, the growth step of Section 7.1, gives
{{6.advised_least}} to {{6.advised_most}} times the measured depths, {{6.advised_mean}} times on
average. With the transient of an elastic start the average is {{6.transient_mean}} and the largest
value {{6.transient_most}}. With {{6.strength}} times the stress of the bulk in the layer, as at the
proof stresses, and without the transient it is {{6.yielded_mean}}.

## 6.4 Implied ductility of the bulk

With Eq. ({{6.ref:ductility}}) each of the {{6.past}} cracks that penetrated the layer gives the
mean ductility of the bulk along its path. For $D = 3$ and a layer ductility of 1 % the median is
{{6.implied_near}} and {{6.implied_far}} % for arrays with the two spacings and {{6.implied_single}}
% for a single crack. The published ductility of 21 % [@zhou2020] lies between the first two. The
lowest value of all is {{6.implied_least}} %. The values show no trend with the creep rate, which
differs by a factor of {{6.implied_rates}} between these tests. With 2.3 % [@bradford23] every crack
would have to grow at least {{6.too_brittle}} times more slowly than the growth law predicts.

Only the ratio of the ductility to $D$ is determined. A crack that started late, or primary creep,
implies a lower ductility. With the constant $D$ for plane strain, 30 to 50 times higher
[@webster1994; @zhou2020], and the same layer ductility, the implied ductilities would all exceed
{{6.plane_strain}} %, which is not plausible if the cracks started early.

# 7. Discussion

## 7.1 Implications for assessment

The assumptions in Table 3 follow from a model and are not proposals to change a procedure.{>>Your
experience decides how this section reads, because an assessor will act on it. Please check above
all the choice between a single crack and an array, and the ductility that you would use for the
bulk.<<}

Only the predicted growth was compared with the tests (Section 6.3), with the measured creep strain,
at steady load and without the transient. It was conservative in all {{6.tests}} tests with a bulk
ductility of 21 %, which is a measured value and not a lower bound. With 2.3 % it gives at least
{{6.low_least}} times the measured depth and no useful result. The largest predicted depth,
{{6.advised_deepest}} mm in a bar of 3.5 mm radius, is beyond a shallow crack.

: **Table 3.** Implications of the model for an assessment.

| Quantity | Assumption | Basis | Conditions and exceptions |
|:------------|:---------------------|:-----------------|:-------------------------------|
| Initial depth | Depth of the layer, from the start of the service considered | Eq. ({{6.ref:balance}}), Section 6.3 | A1 to A4, crack initially within the layer. If it can become unstable there, the bulk has to be able to arrest it at the interface |
| Arrest at the interface | Not to be assumed | Proposition 2, Section 6.2 | Arrest is shown if the growth function decreases to zero at least in proportion to the remaining distance |
| Ductility below the layer | Nowhere above the ductility at the tip | {{6.result:ductility}} | Same initial depth, driving length, creep power, $D$ and $q$. Carbon that enters at the tip can lower the ductility |
| Growth in a relaxation dwell | Eq. ({{6.ref:anylaw}}), after an elastic start Eq. ({{6.ref:total}}) | Theorem 3, {{6.result:transient}} | A5, so no primary load. Modulus as in Section 3.3. Eq. ({{6.ref:anylaw}}): $q \leq 1$. Eq. ({{6.ref:total}}): $q < 1$, transient as in Eq. ({{6.ref:transient}}), $R_0/R$ constant. Divided by $R^q$ it is the growth load |
| Driving length of a crack beyond the layer | Eq. ({{6.ref:equivalent}}) for a single crack, with $M$ in creep | Finite elements, not proved | Uniaxial tension, or equibiaxial tension with the creep rate of a bar. With Eq. ({{6.ref:anylaw}}) or ({{6.ref:total}}) for a wall strained equally in both directions, twice this length in the first term. Crack shallow relative to the wall. Layer effect computed from $1.005\,t_L$ to $4\,t_L$, for $n = 9.82$ with $M$ of {{6.stress_ratio}} and {{6.strength}} and $n = 8.2$ with {{6.worked_ratio}} |
| Shielding by neighbouring cracks | Not to be credited without evidence of the depths and spacing of the neighbours | Sections 4.1 and 6.3 | At the smaller spacing an array of equal cracks underestimated {{6.below_near}} of {{6.tests}} deepest cracks |
| Creep law of the layer | Only with the stress of the layer | {{6.result:powers}} | One creep exponent, equal creep rates |
| Fracture | Bulk toughness and limit load, depth $a_e$ with $M$ in the assessed state, geometry factor of the depth $a$ | Theorem 5 | A6. Not for deep cracks, or for walls that can rotate, without a check of the weight function |

Under the conditions of the table the layer enters only through its depth and its stress, and not
through its ductility or toughness.

**Worked assessment.** A section of 40 mm in uniaxial tension, with a layer of 0.2 mm, undergoes ten
dwells of 1000 h from $\sigma_0 = 150$ MPa with $Z = 2$, each after an elastic start and without
primary load. For $n = 8.2$, $c_n$ is {{6.single_dwell}} and $k = 22$ gives $M = {{6.worked_ratio}}$
in creep.

1.  Initial depth: 0.2 mm, the depth of the layer.

2.  Growth load: with $R = c_n\,a_c$ and $R_0 = 3.95\,a_c$, $R_0/R$ is {{6.transient_ratio}}, and
    Eq. ({{6.ref:total}}) divided by $R^q$ gives at most {{6.worked_load}} for each dwell and
    {{6.worked_sum}} for all (MPa, h).

3.  Final depth: with a bulk ductility of 21 %, Eq. ({{6.ref:balance}}) gives {{6.worked_depth}} mm
    ({{6.worked_steady}} mm without the transient).

4.  Assessed state: with the bulk at 150 MPa and the layer at its proof stress of 516 MPa, an upper
    value without hardening, $M$ is {{6.worked_strength}} and $a_e$ is {{6.worked_equivalent}} mm
    for $V = 1$.

5.  Fracture: with $Y = 1.12$, $K$ is {{6.worked_k}} MPa√m, and $K_r = {{6.worked_kr}}$ for the
    toughness of {{6.toughness}} MPa√m (room temperature, Section 5). With the stress counted as
    load, $L_r$ is {{6.worked_lr}}, for which the standard curve [@zerbst2007] permits
    $K_r = {{6.worked_curve}}$.

Eq. ({{6.ref:diagram}}) is met. In a wall strained equally in both directions the depth is
{{6.worked_wall}} mm. With a ductility of 2.3 %, from a published curve at low creep rates
[@bradford23], the calculated crack is deeper than the section.

## 7.2 Limitations

**Growth law.** The constants describe a wide range of metallic materials in plane stress. Whether
the growth rate is inversely proportional to the ductility at a carburised grain boundary is not
known.

**Size of the cracks.** The cracks in the tests are at most a few grains deep, whereas the use of
$C^*$ assumes a crack that is long relative to the grain size and to the zone of failure at its tip.

**Tests.** A section can miss the deepest crack. No test with a single crack in a carburised layer
was identified, so that the recommended driving length is not validated. The results for dwells were
not compared with tests. Whether the layer was penetrated by creep crack growth or by unstable
fracture is not known. All tests were at steady load and in air. In pressurised carbon dioxide the
tip of a crack is carburised as it grows [@zimina2025], so that the ductility ahead of it may be
lower than that of the bulk.{>>Cracks from boiler components in service would be the best evidence
for or against arrest, and for the effect of the gas at the tip. If you know of published sections,
a comparison here would strengthen the article.<<}

**Layer.** Carburisation is graded. Proposition 1 and Theorem 5 permit a gradual profile, but the
numerical results are for a single step. By A2, the redistribution of stress between layer and bulk
within a dwell [@cakstins2026e] and the elastic follow-up added by the crack are neglected. The
ratio $M$ in creep rests on the creep rate of one hollow specimen [@chevalier2018]. Solid bars of
the cast of the tests indicate {{6.stronger_from}} to {{6.stronger_to}}
[@companion-b-existing-layer]. The depths calculated with $a_c$ are then on average
{{6.stronger_low}} to {{6.stronger_high}} times the measured ones instead of {{6.advised_mean}}, and those for arrays hardly change.

# 8. Conclusions

The growth rate is taken as proportional to $(C^*)^q$ and inversely proportional to the ductility at
the crack tip.

1.  If the ductility and the driving length depend on depth only, and the crack does not change the
    stress and the creep rate that load it, the depth reached from a given initial depth depends on
    the load history through one scalar, the growth load. With the other inputs unchanged, a lower
    bound on the ductility, an upper estimate of the driving length and a greater initial depth are
    each conservative for the depth.

2.  In a dwell without a primary load, in which the stress relaxes with constant modulus and
    follow-up factor and does not become compressive, the growth load has an upper bound for
    $q \leq 1$ that requires no creep law. For dwells of 10 to 100 000 h from 189 MPa with follow-up
    factors of 1 and 3 and $q = 0.85$, computed with a published creep law, it was {{6.bound_low}}
    to {{6.bound_3_high}} times the computed value. The transient at the crack tip after an elastic
    start is not included and has to be added.

3.  A step to a higher ductility slows the crack and is not shown to stop it. In the published tests
    {{6.past}} of the {{6.tests}} deepest cracks were deeper than the layer.

4.  At steady stress and creep rate, the fraction of the ductility of a uniform layer that is used
    while a crack grows through it does not depend on that ductility. For the conditions of the
    tests, $D = 3$, $q = 0.85$ and an initial depth of 0.02 mm it is {{6.used_low}} to
    {{6.used_high}} %.

5.  With constants and ductilities from the literature, a brittle layer and equal cracks at the two
    possible spacings of the tests give {{6.least}} to {{6.most}} times the measured depth of the
    deepest cracks. With the same inputs a single crack is predicted too deep in every test,
    {{6.single_mean}} times on average, with a similar scatter. The brittle layer is then needed to
    explain the depths, and neighbouring cracks are not needed to explain the scatter.

6.  A single crack as deep as the layer from the start, with the driving length for the equivalent
    depth $a_c$ of steady-state creep, a bulk ductility of 21 % and the measured creep strain, is
    predicted {{6.advised_least}} to {{6.advised_most}} times as deep as measured, without the
    transient.

7.  After a layer of higher strength has been penetrated, a fracture assessment with the toughness
    and the limit load of the bulk is conservative if $K$ is evaluated for the equivalent depth
    $a_e$ of Eq. ({{6.ref:extra}}), which contains the stress of the layer in the assessed state,
    with the geometry factor of the actual depth. This requires a tensile bulk stress that is
    uniform over the depth of the crack, an additional stress that is not negative and does not
    increase with depth, a weight function that does not decrease from the mouth to the tip, a proof
    stress of the ligament nowhere below that of the bulk, and an assessment curve that does not
    increase with $L_r$.
