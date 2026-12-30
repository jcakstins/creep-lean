# Abstract

Boiler tubes of Type 316H stainless steel in advanced gas-cooled reactors carburise under load at
about 550 °C, whereas test specimens are carburised before loading. A layer that is present at
loading takes a higher stress than the bulk, because it is stiffer. The creep damage is compared
with the homogeneous assessment, the creep strain without a layer divided by the layer's minimum
ductility. New stiffness is assumed, without a test, to form free of stress. The assessment is
proved to be conservative for a layer that forms simultaneously over its depth in a straight section
under steady tension, without swelling or thermal strain, if no modulus decreases, the bulk only
creeps, at a rate that depends on its stress alone and does not decrease with it, and the layer
strains inelastically no faster than the bulk at equal stress. Inward growth with increasing
modulus, which no theorem covers, was computed for 250 000 h. In flat walls at 80 to 120 MPa
pre-carburised layers had {{8.all_low}} to {{8.all_high}} times the damage of layers formed under
load in 20 000 h, if the bulk loads elastically. With uncertain creep rates the assessment was
exceeded in walls free to bend.{>>The journal's limits for the abstract, the highlights, the number
of words and the number of figures were not checked, because its page does not open for a program.
Please check its guide for authors. This abstract is written for a limit of 200 words.<<}

**Keywords:** creep damage; carburisation; surface layer; evolving elastic modulus; ductility
exhaustion; Type 316H stainless steel

# Nomenclature

| Symbol | Meaning |
|:----------------|:------------------------------------------------------------|
| $A$, $n$ | coefficient and exponent of the creep law $A\sigma^n$ of the bulk |
| $c$ | inelastic strain (creep and plastic strain) accumulated since load application |
| $c_L$, $c'_L$, $c_\mathrm{face}$ | $c$ of a layer formed under load, of a pre-carburised layer and of the surface fibre |
| $c_\mathrm{plain}$ | creep strain of the section without a layer |
| $D$ | creep damage of the layer |
| $d$ | depth of the layer |
| $E$, $E_1$ | elastic modulus, and its value after growth in Proposition 1 |
| $E_B$, $E_L$ | elastic modulus of the bulk and of the layer |
| $F$ | upper limit of the creep laws of layer and bulk |
| $f_B$, $f_L$, $f_0$ | creep law of the bulk, of the fully formed layer, and of the core of a section of fibres |
| $K$ | combined compliance of layer and bulk |
| $P$, $p$ | mean stress of the section, and internal pressure of the tube |
| $q_L$ | creep rate of the layer |
| $r_B$, $r_L$ | inelastic strain rate of the bulk and of the layer |
| $s$, $s_c$ | steady-state stress of the fully formed layer, and factor by which its creep rate is lower than that of the bulk |
| $t$, $t_\mathrm{red}$ | time since load application, and redistribution time |
| $x$ | creep strain of the section without a layer over its elastic strain; equal to $t/t_\mathrm{red}$ for steady tension |
| $y$ | relative stress $\sigma_L/P$ |
| $\delta_L$, $\delta_{\min}$ | creep ductility of the layer, and its minimum |
| $\varepsilon$, $\varepsilon_0$ | strain of the section, and its value immediately after load application |
| $\varepsilon_1$, $\varepsilon_\mathrm{form}$ | strain imposed in Proposition 1, and formation strain |
| $\sigma_B$, $\sigma_L$, $\sigma'_L$ | stress of the bulk, of a layer formed under load and of a pre-carburised layer |
| $\sigma_\mathrm{fl}$, $\sigma_\mathrm{res}$ | stress at the flank of the tube after pressurisation, and residual stress of the layer |
| $\phi$ | area fraction of the layer |

# 1. Introduction

Boiler tubes of the UK's advanced gas-cooled reactors (AGRs) are made of Type 316H stainless steel
and operate at about 550 °C. Carbon diffuses from the carbon dioxide coolant into the steel, and a
hardened layer with a depth of about 0.25 mm forms at the outer surface [@cakstins2020;
@eatonmckay2021]. This layer has a higher elastic modulus, yield stress and creep resistance than
the bulk material, and a lower creep ductility. In creep tests on carburised specimens the layer
cracked at small strains [@nasser2016; @eatonmckay2022], and the specimens failed earlier than
uncarburised ones [@nasser2016].

The published creep tests that were identified were performed on specimens that had been carburised
before the load was applied, referred to here as *pre-carburised*. In a boiler the layer forms over
years while the component carries its load. In a pre-carburised section the layer attracts a higher
stress than the bulk as soon as the load is applied, because of its higher modulus, and the creep
rate of this steel depends strongly on stress. A layer that forms under load carries the stress of
the bulk when the load is applied. The transfer of properties from pre-conditioned specimens to
service is considered uncertain [@hughes2019].

Components of AGRs are assessed with the R5 procedure [@ainsworth2006]. In one simplified treatment,
described by Cakstins [-@cakstins2020], a carburised component is treated as homogeneous, and its
creep strain is divided by a ductility that is reduced by a factor of 3.5. It is called the
*homogeneous assessment* here: the creep strain of the section without a layer, divided by the
minimum ductility of the layer. According to the R5 and R6 Panels, a simple approach to
carburisation was introduced into R5 Volume 2/3 in 2021 and is recognised as conservative
[@r5r6news56]. The procedure itself was not available.{>>R5 was not available. Please ask someone
who has Volume 2/3, Appendix A16, whether its simple approach is the homogeneous assessment as
defined here, and whether it says anything on the sequence of loading and carburisation. If it does,
this paragraph and Section 6.1 change.<<} That the homogeneous assessment is conservative is not
self-evident.

The steady-state stresses of two materials that creep in parallel are known [@hyde1996], and
transient solutions for a carburised layer that is present before loading were given by Cakstins
[-@cakstins2026b]. Bounds on the creep strain are known for a layer that hardens under a constant
load, but has the elastic modulus of the bulk [@cakstins2026c]. For concrete, Bažant showed that the
elastic law during solidification has to be written in the rates of stress and strain [@bazant1979;
@bazantprasannan1989]. Models for resins that cure under load use the same form [@hossain2009]. In
bodies that grow by accretion, new material is added free of stress to a body that is already
stressed, and the final stresses depend on the history [@brown1963].

No published source was identified that applies this rate form to a carburised layer, that states
under which conditions the homogeneous assessment is conservative for a layer formed under load, or
that bounds the difference between the two sequences when the modulus of the layer increases.
Corollary 3, Theorems 4 and 5 and the computed comparison for walls and a tube were thus not found
in the sources consulted. They are taken from a technical paper by the author [@cakstins2026h],
which also gives the dependence of the difference on the accumulated creep for a thin layer. The
results for other moduli of the layer (Section 4.2) appear here for the first time. Theorem 2 is an
elementary comparison argument. The works on concrete, resins and accretion and one of the test
programmes [@bazant1979; @bazantprasannan1989; @hossain2009; @brown1963; @nasser2016] were consulted
only as abstracts or through later descriptions.{>>This paragraph carries the claim of novelty, and
only you can settle it. The search was made by an AI model. Please make your own, above all for
layers that form under load in other fields: oxide scales, nitriding, cement, curing polymers. An
earlier bound for a creeping body whose stiffness grows may exist there.<<}

The present work asks how much less creep damage a layer takes if it forms under a steady load, and
whether the homogeneous assessment is then conservative. For a straight section under tension the
second question is answered by proof, on the assumptions of Section 2.4. For Type 316H steel at 550
°C the magnitude is computed for a flat wall and a branched boiler tube. The article is made from
two technical papers [@cakstins2026h; @cakstins2026c]. The supplementary material contains the
proofs, the numerical methods and further results. Numbers that begin with S refer to it.

# 2. Model

## 2.1 Section and sequence of loading

A strip of a wall carries the mean tensile stress $P$, and one of its faces is exposed to the
carburising gas (Fig. 1). The strip is homogeneous when the load is applied. The layer then forms at
the exposed face, where the elastic modulus, the yield stress and the creep resistance increase, and
the creep ductility decreases. The time $t$ is measured from the instant after load application, and
all strains denoted by $c$ are accumulated from this instant.

![**Fig. 1.** Formation of a carburised layer under load. (a) Strip of a wall under the mean stress
$P$ at load application. (b) The strip at time $t$, with a layer of depth $d(t)$. (c) Schematic
distribution of the elastic modulus, the yield stress and the creep resistance at three times: early
(dotted), later (dashed) and latest (solid).](artwork/fig-1.png){width=15cm}

## 2.2 Elastic law for stiffness formed under stress

When carbides precipitate at the time $t$, the material is already strained. It is assumed that the
new phase is free of stress at the instant of its formation and resists only the strain that is
imposed afterwards. The new stiffness then changes neither the stress nor the strain at that
instant, and the elastic law relates the rates,

{{8.eq:rate}}

where $E(t)$ is the current modulus and $c$ the inelastic strain. The elastic law commonly
implemented in finite element programs for a modulus that depends on a field variable instead
relates the stress to the total elastic strain,

{{8.eq:total}}

The two forms coincide if the modulus is constant. If it grows, Eq. ({{8.ref:total}}) increases the
stress even at constant strain.

**Proposition 1 (Energy release of the total form).** An elastic bar of unit volume with the modulus
$E$ is loaded to the strain $\varepsilon_1 \neq 0$, held at this strain while its modulus grows to
$E_1 > E$, and unloaded to zero strain. If the stress is at all times the product of the current
modulus and the total elastic strain, the net work done on the bar is
$-\tfrac{1}{2}(E_1 - E)\varepsilon_1^2$ and thus negative.

In the rate form the net work is positive, and the bar retains a strain after unloading
(Fig. {{8.fig:forms}} of the supplementary material). The argument is that of Bažant for concrete
[@bazant1979]. The proof is that of {{8.result:loop}}. The proposition does not show that a
carburised layer forms free of stress. For a change of modulus with temperature, which acts on the
whole elastic strain and is reversed on cooling, the total form is appropriate.

The rate form can be written with an additional strain, the formation strain
$\varepsilon_\mathrm{form}$:

{{8.eq:formation}}

Differentiation gives Eq. ({{8.ref:rate}}). In a multiaxial stress state the reciprocal of the
modulus is replaced by the elastic compliance tensor (Section {{8.sec:program}} of the supplementary
material).

## 2.3 Governing equations of the section

The layer occupies the area fraction $\phi$ and carries the stress $\sigma_L$. The bulk carries the
stress $\sigma_B$. The section remains straight, so that both have the strain $\varepsilon$. With
Eq. ({{8.ref:rate}}) for each region,

{{8.eq:section}}

where $E_B$ and $E_L$ are the current moduli, and $r_B$ and $r_L$ the inelastic strain rates.
Elimination of $\sigma_B$ gives the rate of the stress of the layer,

{{8.eq:layer-stress}}

The stress of the layer increases if and only if the layer strains inelastically at a lower rate
than the bulk. For a layer that forms under load the initial stress is $\sigma_L(0) = P$. In a
pre-carburised section that is loaded elastically it is $E_L P/(\phi E_L + (1 - \phi)E_B)$, which is
higher if $E_L > E_B$.

## 2.4 Assumptions

The theoretical results use five assumptions.

- **A1.** The section is straight and carries a steady tensile mean stress $P$ at uniform
  temperature. Strains are small. The layer occupies a fixed area fraction $\phi$, its properties
  change simultaneously over its depth, and it carries one stress. After load application there is
  no swelling and no thermal strain.
- **A2.** New stiffness forms free of stress, Eq. ({{8.ref:rate}}). The moduli do not decrease.
- **A3.** After load application the bulk deforms by creep only. Its creep rate $f_B$ depends on its
  stress alone and does not decrease with it.
- **A4.** At load application the layer has the properties of the bulk and carries the stress $P$.
  Afterwards its inelastic strain rate does not exceed the creep rate of the bulk at the same
  stress.
- **A5.** At every stress the inelastic strain rate of the layer is not lower than that of the fully
  formed layer, and its modulus is not higher. The inelastic strain rate of the fully formed layer
  does not decrease with stress. At the stress $s \geq P$ the fully formed layer creeps as fast as
  the adjacent bulk, $f_L(s) = f_B\left((P - \phi s)/(1 - \phi)\right)$, where $f_L$ is its
  inelastic strain rate.

Assumption A3 excludes primary creep of the bulk but does not require a power law. Assumption A4 is
supported by the available creep data, by which the creep rate of carburised material is lower by a
factor of 22 [@cakstins2020]. Assumption A5 states that carburisation progresses towards the fully
formed state and does not overshoot it. The stress $s$ is that of the layer in steady-state creep.
{>>The article stands or falls with A2. A referee in materials science will ask whether carbides
form free of stress or replace a matrix that carries stress. Please add your own judgement here,
with a source on carbide precipitation in this steel if you know one.<<}

## 2.5 Creep damage and homogeneous assessment

Creep damage is evaluated by ductility exhaustion,

{{8.eq:damage}}

where $q_L$ is the creep rate of the layer and $\delta_L$ its creep ductility, which may change
while the layer forms. The ductility is taken as independent of the strain rate and of the stress
state. Its minimum over the period is $\delta_{\min}$.

A section without a layer creeps at the constant rate $f_B(P)$. The homogeneous assessment is
therefore $t\,f_B(P)/\delta_{\min}$ for the straight section. For a component it is the creep strain
of the component without a layer, at the position of the layer, divided by $\delta_{\min}$.

## 2.6 Formal proof and use of artificial intelligence

Proposition 1, Theorems 2, 4 and 5 and Corollary 3 were proved in Lean 4, a proof assistant
[@demoura2021], with the library Mathlib [@mathlib2020]. A small, fixed program, the kernel, checks
every step of a proof. The check does not establish that the assumptions describe the steel. All
statements compile without unproved steps and depend only on the three standard axioms of Lean. The
steps that this article adds were proved in the same way: Corollary 3 without A5, the closed form in
Theorem 4, the normalised form of Section 3.4, the initial factors of Section 4.2 and the residual
stress of Section 4.6.

Claude, an AI model made by Anthropic, was used in the research under the direction of the author.
It wrote the Lean definitions, statements and proofs, the proofs in ordinary mathematics in the
supplementary material and the computer code, performed the computer algebra and the numerical
study, and searched and read the literature. The Lean kernel is not an AI system. The proofs in
ordinary mathematics are an account for the reader and were not themselves machine-checked.
{>>Elsevier asks that AI used in the research itself is described so that it can be repeated: the
name of the tool, its version and its maker. Please add the versions of Claude that you used. Your
account shows them.<<}

# 3. Theoretical results

## 3.1 Strain lag of a layer formed under load

**Theorem 2 (Strain lag).** Under A1 to A5, the following holds at all times after load application.
The stress of the layer satisfies

{{8.eq:stress-range}}

the inelastic strain of the layer lags the strain accumulated by the section, within the limits

{{8.eq:lag}}

and both are bounded by the creep strain of the section without a layer,

{{8.eq:strains}}

If the stress of the layer were below $P$, the bulk would carry more than $P$ and would creep at
least as fast as the layer, so that by Eq. ({{8.ref:layer-stress}}) the stress of the layer could
not decrease further. It therefore never falls below $P$, and the bulk never carries more than $P$.
The lag is the elastic strain that the layer gains, $\int_0^t \dot{\sigma}_L/E_L\, dt$, and its
limits follow by integration by parts, because the modulus does not decrease. The proof is that of
{{8.result:stress}} and {{8.result:lag}}. The lag is zero when the layer starts to form.

## 3.2 Conservatism of the homogeneous assessment

**Corollary 3 (Homogeneous assessment).** Let A1 to A4 hold. Let the creep rate of the layer be not
negative and not higher than its inelastic strain rate, and let its ductility, which may change, be
at least $\delta_{\min} > 0$. Then the creep damage of the layer satisfies

{{8.eq:simplified}}

The right-hand side is the homogeneous assessment, which is thus conservative under these
conditions. The proof is that of {{8.result:usual}}. Assumption A5 is not required, because it
enters Theorem 2 only through the upper limit $s$, which the highest stress that the layer reaches
can replace.

The modulus of the layer, the rate at which it forms and its creep law need not be known, provided
that its inelastic strain rate does not exceed the creep rate of the bulk at equal stress. If this
proviso is in doubt, an upper limit of the creep rate can be used. Let A1 and A2 hold, let the layer
carry the stress $P$ at load application, and let $F$ be a law that does not decrease with stress.
If the inelastic strain rate of the bulk and that of the layer, each at its own stress, do not
exceed $F$, then $c_L \leq t\,F(P)$ (case (a) of {{8.result:usual}}).

For a pre-carburised layer the homogeneous assessment is conservative under narrower conditions
(case (b) of {{8.result:usual}}). The section satisfies A1 and A3, the moduli are constant, the
initial stress of the layer lies between $P$ and $s$, and up to the stress $s$ the inelastic strain
rate of the layer does not exceed the creep rate of the adjacent bulk. If the bulk yields when the
load is applied, the initial stress of the layer can exceed $s$, and the result does not apply
[@companion-b-existing-layer].

## 3.3 Excess creep strain of a pre-carburised layer

**Theorem 4 (Excess creep strain).** Let A1 to A5 hold for a section in which the layer forms under
load, and let the modulus $E_B$ of the bulk be constant. A second section has the same bulk, the
same $\phi$ and the same $P$, and also satisfies A1 and A3. Its fully formed layer with the modulus
$E_L$ is present before loading, and the loading is elastic. Then, at all times, the stresses and
the inelastic strains of the two layers satisfy

{{8.eq:excess}}

The excess creep strain of the pre-carburised layer is thus limited to the difference between the
elastic strains of the two materials at the stress $s$. This strain is independent of the duration
of service. For the moduli of Table 1 it is {{8.difference}} microstrain for each MPa of $s$. The
proof is that of {{8.result:before}}, with the initial stress for elastic loading.

A layer formed under load does not necessarily have the lower creep strain. Before its properties
change it creeps at the rate of the bulk, and if the change extends over most of the life, its creep
strain can exceed that of a pre-carburised layer.

Elastic loading is essential. Creep tests are usually performed above the yield stress of the bulk.
The layer of a pre-carburised specimen then takes a much higher stress during loading. As it
relaxes, the bulk flows again and strains the layer further. In a computed bar under 200 MPa with
$\phi = 1/12$ the initial stress is {{8.bar_layer}} MPa in the pre-carburised layer, which is its
yield stress, and {{8.bar_bulk}} MPa in the bulk. After 250 000 h the creep strain of this layer
exceeds that of a layer formed immediately after loading by {{8.bar_least}} to {{8.bar_most}} %
strain, depending on the hardening of the bulk, which had to be assumed (Table {{8.tbl:bars}} of the
supplementary material).

For one modulus $E$ in both regions and creep laws $A\sigma^n$ with one exponent, a pre-carburised
layer that starts at a stress above $s$ has the higher creep strain when both sections have
accumulated the same strain, by at most the initial excess of its stress over $P$ divided by $E$
({{3.result:service}}). In {{3.above}} of {{3.cases}} cases that Cakstins [-@cakstins2026b] computed
from published tensile data (three stresses from 200 to 296 MPa, two area fractions, two ratios of
tensile strength and two of creep strength), the layer starts above $s$, and this limit is
{{3.more_low}} to {{3.more_high}} % strain. Cracks were observed in sectioned specimens from a creep
strain of 0.19 % [@eatonmckay2022].

## 3.4 Thin layer

If the layer is so thin that the stress of the bulk remains $P$, and both materials creep in
proportion to $\sigma^n$, the solution depends on few parameters. Let the creep rate of the fully
formed layer be lower than that of the bulk by the factor $s_c$ at equal stress, and let the layer
form immediately after load application. Time is expressed by the *redistribution time*
$t_\mathrm{red}$, in which the section without a layer creeps by its elastic strain [@webster1994],

{{8.eq:redistribution}}

With $y = \sigma_L/P$ the stress and the creep strain of the layer follow from

{{8.eq:thin}}

with $y(0) = 1$ for the layer formed under load and $y(0) = E_L/E_B$ for the pre-carburised layer.
Figure 2 shows both solutions for Type 316H steel.

![**Fig. 2.** Thin layer under steady tension, for $n = 10.18$, $s_c = 22$ and $E_L/E_B = 1.306$.
Solid: layer formed immediately after load application. Dashed: pre-carburised layer. (a) Stress of
the layer over the mean stress; dotted: steady state. (b) Creep strain of the layer over that of the
section without a layer; dotted: values of $x$ reached by uncarburised Type 316H steel at 550 °C
after 250 000 h at two stresses.](artwork/fig-2.png){width=15cm}

The steady-state stress is $s = {{8.steady}}P$. While $x$ is small, the creep rates of the two
layers differ by the factor $(E_L/E_B)^n = 1.306^{10.18} = {{8.initial_ratio}}$. When $x$ is large,
both layers creep at the rate of the bulk, their creep strains differ by the constant
$P(1/E_B - 1/E_L)$, and the ratio of the creep strains approaches one.

## 3.5 Layer growing from the surface into the bulk

In practice the layer grows from the surface inwards, which A1 excludes. For this case the section
is divided into any number of fibres. The fibre at the surface has the inelastic strain
$c_\mathrm{face}$.

**Theorem 5 (Growth from the surface).** A straight section under a steady mean stress $P \geq 0$,
without swelling or thermal strain, consists of fibres with a common elastic modulus that is uniform
and constant. All fibres carry the stress $P$ immediately after load application. Afterwards each
fibre creeps in the direction of its stress, by a law of its own that may change with time. At every
time and every tensile stress the creep rate of the surface fibre is not higher than that of any
other fibre, and that of the core, whose law $f_0$ does not change, is not lower. The laws of these
two fibres do not decrease with stress. Then no fibre is in compression, the surface fibre carries
at least the stress $P$ and at least the stress of any other fibre, and

{{8.eq:face}}

If the core is unchanged bulk material, $f_0 = f_B$, the homogeneous assessment is thus conservative
at the exposed surface under these conditions, irrespective of the rate of growth. The proof is that
of {{8.result:inwards}}. For a layer that grows inwards with an increasing modulus no corresponding
result was proved. The bound $t\, f_0(P)$ can fail if the surface fibre is not at all times the one
with the lowest creep rate: in a computed section of three fibres, in which the fibre below the
surface starts to creep later than the surface and the modulus of the surface then increases,
$c_\mathrm{face}$ exceeds $t\, f_0(P)$ by more than 3 %. The uniform modulus is needed as well: in a
second section, which breaks only this condition, with a surface of five times the modulus $E$ of
the other two fibres, the first inequality of Eq. ({{8.ref:face}}) fails, and $c_\mathrm{face}$
exceeds $\varepsilon - \varepsilon_0$ by {{8.lead}}$P/E$. Whether $c_\mathrm{face}$ can then also
exceed $t\, f_0(P)$ is not known.

# 4. Application to Type 316H steel at 550 °C

## 4.1 Material properties and numerical model

The properties of the steel before and after carburisation are given in Table 1. The bulk creeps at
the rate $A\sigma^n$ with $n = 10.18$ and $A = 3.195 \times 10^{-31}$ per hour for $\sigma$ in MPa,
without primary creep. The creep rate of the layer rests on a single creep test of a hollow bar at
{{8.specimen_stress}} MPa, and its ratio to that of the bulk is assumed to be the same at all
stresses.

: **Table 1.** Properties of Type 316H steel at 550 °C before and after carburisation
[@cakstins2020], and treatment of the change while the layer forms. The yield stresses are 0.2 %
proof stresses. The source gives a range of {{8.modulus_low}} to {{8.modulus_high}} GPa for the
modulus of the layer.

{{8.table:properties}}

The flat wall is 3 mm thick and has a layer of 0.25 mm on one face, so that $\phi = 1/12$. It is
constrained to remain straight or is free to bend. The mean stress is 80, 100 or 120 MPa for 250 000
h, which is below the yield stress of the bulk of 131 MPa. In contrast to A1, the layer grows from
the surface inwards. Its depth is proportional to the square root of time and is complete after 20
000 h or another specified time. Within a front of 0.05 mm the properties change progressively from
those of the bulk to those of the layer. The model thus combines an increasing modulus with inward
growth, which no result of Section 3 covers. The numerical methods are described in
Section {{8.app:derivations}} of the supplementary material.

## 4.2 Flat wall

For given creep laws and $\phi$, the difference between the sequences in a straight section is
governed by the ratio of the moduli and the accumulated creep $x$. Figure 3 shows this for
$\phi = 1/12$ and a layer that forms immediately after load application, from Eq.
({{8.ref:layer-stress}}). Before redistribution, the damage of the two layers differs by
the factor $(E_L/(\phi E_L + (1 - \phi)E_B))^n$. This is {{8.limit}} for the modulus of 205 GPa, and
{{8.limit_low}} and {{8.limit_high}} for the ends of the reported range. It decreases as $x$
increases (Fig. 3a). The homogeneous assessment initially exceeds the damage of the layer formed
under load by the ratio of the creep rates, 22. This margin also decreases, almost independently of
the modulus (Fig. 3b).

In the wall with inward growth the layer formed under load in 20 000 h has a lower damage than the
pre-carburised layer by a factor of {{8.wall_low}} to {{8.wall_high}} in the six cases of Table 2,
which have a layer modulus of 205 GPa, and the factor is smaller if the wall is free to bend. For
{{8.modulus_low}} and {{8.modulus_high}} GPa it is {{8.straight_low_from}} to {{8.straight_low_to}}
and {{8.straight_high_from}} to {{8.straight_high_to}} in the straight wall, and
{{8.bends_low_from}} to {{8.bends_low_to}} and {{8.bends_high_from}} to {{8.bends_high_to}} in the
wall that is free to bend. At 120 MPa $x$ is only {{8.x_120}}, and at 80 MPa {{8.x_80}}, so that the
effect of the initial stress is retained.

: **Table 2.** Creep damage of the layer after 250 000 h, at the surface of the flat wall and as a
mean over the region of Fig. 4b for the tube of Section 4.4. $x$: creep strain without a layer over
the elastic strain, for the tube at the flank and with the stress after pressurisation. Homogeneous
assessment: creep strain without a layer over the ductility of the layer of 0.75 %. Formation time
of the layer under load: 20 000 h.

{{8.table:damage}}

![**Fig. 3.** Difference between the sequences at 550 °C. (a) Damage of the pre-carburised layer and
(b) homogeneous assessment, both over the damage of the layer formed under load, against $x$. Lines:
straight section, layer formed immediately after load application, for three moduli of the layer.
Symbols: wall and tube of Table 2, layer formed in 20 000 h with $E_L$ = 205 GPa. (c) Damage at the
surface of the wall under 120 MPa after 250 000 h against the formation time; $t_\mathrm{red}$ =
{{8.t_red}} h. The pre-carburised layer is drawn left of zero.](artwork/fig-3.png){width=16cm}

The homogeneous assessment exceeds the damage of the layer formed under load by a factor of
{{8.over_wall_low}} to {{8.over_wall_high}}, and it also exceeds the damage of the pre-carburised
layer in all six cases. The latter margin requires loading without plastic strain (Section 6.5) and
depends on the modulus. In a straight section with
$\phi = 1/12$ and a layer modulus above {{8.modulus_at_s}} GPa the pre-carburised layer starts above
$s$, so that the result of Section 3.2 does not apply. For {{8.modulus_high}} GPa its damage in the
straight wall is {{8.over_239_low}} to {{8.over_239_high}} times the homogeneous assessment.

The creep law has no primary stage. If the creep rates of both materials are multiplied by 5 or 10,
$x$ increases in proportion. For the straight section at 120 MPa the factor between the sequences
then falls from {{8.at_once}} to {{8.at_once_5}} or {{8.at_once_10}}, and that between the
homogeneous assessment and the layer formed under load from {{8.margin}} to {{8.margin_5}} or
{{8.margin_10}}. On this estimate the neglect of rapid early creep overstates the benefit of the
sequence. Primary creep itself was not modelled.

The formation time, between 2 000 and 250 000 h, changes the damage by at most about {{8.spread}} %
for a given stress and support (Fig. 3c).

With the total form, Eq. ({{8.ref:total}}), a layer formed under load has nearly the damage of a
pre-carburised layer in all six cases, {{8.total_120}} instead of {{8.formed_120}} for the straight
wall at 120 MPa. The benefit of the sequence thus depends on A2.

## 4.3 Contribution of the individual properties

In the straight wall at 120 MPa the sequence acts through the modulus only, as a change of one
property at a time shows (Table {{8.tbl:one-at-a-time}} of the supplementary material). The higher
modulus alone increases the damage of the pre-carburised layer by a factor of {{8.modulus_factor}}.
If it develops under load, it has no effect, because the wall remains uniformly stressed. The yield
stress has no effect in either sequence, because it is not reached. The lower creep rate reduces the
damage by a factor of {{8.rate_factor}} and the lower ductility increases it by a factor of
{{8.ductility_factor}}, each independently of the sequence.

When all properties change, the layer formed under load has a lower damage than the wall without a
layer, {{8.formed_120}} compared with {{8.plain_120}}, whereas the pre-carburised layer has a higher
damage, {{8.before_120}}.

## 4.4 Branched boiler tube

The branched boiler tube (Fig. 4) has the dimensions given by Cakstins [-@cakstins2020]. The
internal pressure is 12.9 MPa, and the end faces carry the axial load of closed ends. The layer of
0.25 mm forms simultaneously over the whole outer surface and grows inwards as in Section 4.1. One
quarter is modelled, with 12 659 ten-node tetrahedra. The pressure is applied in 10 h and is then
constant. The damage is the mean in the layer within 4 mm of the most highly stressed point of the flank.

![**Fig. 4.** Cross-section of the branched boiler tube through the axis of the branch, with the
finite element mesh. (a) Tube, outside diameter 50.8 mm and wall thickness 5.38 mm, and branch,
outside diameter 38.1 mm and wall thickness 4.06 mm, truncated in the drawing. (b) Flank, with the
layer of 0.25 mm at the outer surface (dark elements) and the region over which the damage is
averaged (circle).](artwork/fig-4.png){width=15cm}

![**Fig. 5.** Layer at the flank of the tube of Fig. 4 under a constant internal pressure of 12.9
MPa at 550 °C. $t_\mathrm{red}$ = {{8.t_red_tube}} h; the curves end at 250 000 h. (a) Mean von
Mises stress over $\sigma_\mathrm{fl}$ = {{8.flank}} MPa, its value after pressurisation without a
layer. (b) Mean creep damage. Solid: layer formed under load in 20 000 h (no markers), 2 000 h
(triangles) and 100 000 h (open circles); the first two nearly coincide. Dashed: pre-carburised
layer. Dash-dotted: total form, 20 000 h. Dotted: homogeneous
assessment.](artwork/fig-5.png){width=16cm}

The results of Section 3 do not cover the tube, because its stress is neither uniform nor uniaxial
and the bulk yields locally during pressurisation. Figure 5 shows the response. The damage is
{{8.tube_before}} for the pre-carburised layer and {{8.tube_formed}} for the layer formed under load
in 20 000 h, which is lower by a factor of {{8.tube_less}}. The mean von Mises stresses after
pressurisation are {{8.flank_before}} and {{8.flank}} MPa. The homogeneous assessment gives
{{8.tube_simple}}, {{8.over_tube}} times the damage of the layer formed under load, and also above
that of the pre-carburised layer. For layer moduli of {{8.modulus_low}} and {{8.modulus_high}} GPa
the factor between the sequences is {{8.tubes_low}} and {{8.tubes_high}}, and for {{8.modulus_high}}
GPa the pre-carburised layer has {{8.over_239_tube}} times the damage of the homogeneous assessment.

## 4.5 Uncertain creep rates and kinetics

The creep rate of the bulk was then considered uncertain by a factor of 2 in either direction, and
that of the fully formed layer by a factor of 44, because it is based on one test. At equal stress
the fully formed layer thus creeps at between 2 times and 1/{{8.slowest}} of the reference rate of
the bulk. The creep rate may vary through the wall and with time, so that A4 is not imposed. The
most damaging combination was sought numerically. Table 3 gives the greatest damage found, which is
a lower limit of the greatest damage possible.

: **Table 3.** Damage of the flat wall and of the tube after 250 000 h for creep rates that are
uncertain by a factor of 2 for the bulk and of 44 for the fully formed layer. The homogeneous
assessment uses twice the reference creep rate of the bulk. Formation time of the layer under load:
20 000 h. The wall has fewer slices than for Table 2.

{{8.table:uncertain}}

For the layer formed under load the greatest damage found is more than ten times that for the
reference creep rates. In the straight wall it equals the homogeneous assessment to the figures
given, for example {{8.worst_120}} at 120 MPa, so that no margin remains. In the wall that is free
to bend it exceeds the homogeneous assessment by {{8.bend_over_100}} % at 100 MPa and
{{8.bend_over_120}} % at 120 MPa. A creep rate that differs through the thickness bends the wall,
which the homogeneous assessment ignores. At the flank of the tube the greatest damage found remains
below the homogeneous assessment. For the pre-carburised layer the greatest damage found is above
the homogeneous assessment in all five cases, by {{8.before_over_low}} to {{8.before_over_high}} %.

For a layer that forms after loading, an upper bound for creep rates within the same limits and for
arbitrary kinetics is given in [@cakstins2026h; @companion-d-band-theory]. It holds for both
supports under a steady load with constant swelling and thermal strain. At 120 MPa it is
{{8.bound_straight}} for the straight wall and {{8.bound_bend}} for the wall that is free to bend.
For the tube and the given kinetics the bounds are {{8.tube_bound_formed}}, and
{{8.tube_bound_before}} for the pre-carburised layer.

## 4.6 Residual stress after unloading

On elastic unloading the stress of the layer decreases by more than that of the bulk, because its
modulus is higher. A layer formed under load did not take up this additional stress on loading, and
it is left in compression as long as the bulk has crept little. For a straight section the residual
stress is then

{{8.eq:left}}

For the wall at 120 MPa it is {{8.residual_formula}} MPa. Creep transfers stress to the layer and
reduces the compression: the computed residual stress is {{8.residual_early}} MPa if the load is
removed after 25 000 h, {{8.residual_120}} MPa after 250 000 h, {{8.residual_500}} MPa after 500 000
h and +{{8.residual_800}} MPa, a tension, after 800 000 h. The total form gives {{8.residual_total}}
MPa after 250 000 h.

# 5. Comparison with independent calculations and published findings

## 5.1 Verification of the numerical solutions

The solutions for walls agree with those of an implicit solver from SciPy [@virtanen2020], and
straight walls whose layers form with random kinetics satisfy Theorem 2, Corollary 3 and Theorem 5.
The formation strain of Eq. ({{8.ref:formation}}) was verified with the finite element program
CalculiX [@calculix]: in a cube that is held at a stress of 100 MPa while its modulus increases by
30 %, the standard elastic law gives {{8.cube_total}} MPa and the formation strain {{8.cube_rate}}
MPa, as required.

Twice the number of slices changes the damage of the straight wall at 120 MPa by {{8.fine_slices}}
%, and twice the number of time steps by {{8.fine_steps}} %, and by {{8.fine_tube}} % for the tube.
With two refinements of the mesh the damage of the pre-carburised layer at the flank increases by
about 2 % each time [@companion-b-existing-layer], so that the error of the mesh is not known. The
mesh was not varied for the layer formed under load. It has one element over the depth of the layer,
which is wider than the front of 0.05 mm. A front of 0.1 mm or 0.25 mm lowers the damage of the
layer formed under load by {{8.front_100}} % or {{8.front_250}} %.

## 5.2 Published finite element analyses

The only published analyses of a layer formed during creep that were identified are those of a tube
joint by Cakstins [-@cakstins2020], in which the modulus and the other properties depended on a
field variable. As in the present results, the creep strain of the layer was lower than that of a
pre-carburised layer and did not exceed that of the joint without a layer.

In contrast to the present results, the solutions for layers formed at different times eventually
coincided with that for the joint that was carburised before loading. In the rate form the creep
strains retain a difference (Section 3.4). In the total form the difference between the inelastic
strains of layer and bulk depends on the current stresses and moduli only. This is consistent with a
total elastic law, but the analyses were not repeated.{>>These are analyses of your own thesis, so
only you can check this. Please look up how the elastic modulus depended on the field variable, and
whether the solutions coincided in the stress, the creep rate or the creep strain. If the total form
was used, say so here. It would turn an interpretation into a fact.<<}

## 5.3 Published tests

No test was identified that compares a layer formed under load with a pre-carburised one, so that
the main result is not confirmed by experiment. The cracking of pre-carburised specimens at small
creep strains [@nasser2016; @eatonmckay2022] is consistent with the strain differences given in
Section 3.3, but the low ductility alone may also explain it. The R5 and R6 Panels report that
carburised specimens in cyclic creep-fatigue tests with load-controlled dwells tolerated larger
effective creep strains than the simple approach predicts, and attribute this to a lower creep
strain in the layer [@r5r6news56]. Cyclic loading is outside the scope of Corollary 3. According to
the abstract of Rafferty et al. [-@rafferty2023], the hardness below the oxide depends on the stress
during carburisation. This effect is not included here.

# 6. Discussion

## 6.1 Use of the homogeneous assessment

Table 4 summarises when the homogeneous assessment can be used. The creep law of the bulk has to be
conservative. Uncertain creep rates can be covered by an upper limit for both the bulk and the layer
on the conditions of case (a) in Section 3.2.

: **Table 4.** Status of the homogeneous assessment for a carburised layer. Pre-carburised: layer
present before loading.

| Case | Homogeneous assessment | Basis |
|:------------------------------|:--------------------------|:------------------------------|
| Layer formed under load, straight section, steady tension, no swelling or thermal strain, simultaneous change over the depth | Conservative | Proved under A1 to A4 (Corollary 3) |
| The same, but layer growing inwards, and modulus uniform and constant | Conservative at the surface | Proved under the conditions of Theorem 5 |
| Layer formed under load, inward growth and increasing modulus, wall and tube of Section 4 | Conservative for the reference creep rates | Computed, not proved |
| Layer formed under load, wall free to bend, creep rates uncertain through the thickness | Exceeded by up to {{8.bend_over_120}} % in the cases found | Computed (Table 3) |
| Pre-carburised layer, straight section, steady tension, no swelling or thermal strain, initial stress of the layer between $P$ and $s$ | Conservative | Proved under the conditions of Section 3.2 |
| Pre-carburised layer, wall and tube of Section 4, creep rates uncertain | Exceeded in the five cases computed, by {{8.before_over_low}} to {{8.before_over_high}} % | Computed (Table 3) |
| Pre-carburised layer, straight wall and tube of Section 4, layer modulus of {{8.modulus_high}} GPa | Exceeded at the reference creep rates, up to {{8.over_239_high}} times | Computed (Section 4.2, Section 4.4) |
| Pre-carburised layer, bulk yields on loading | Not covered | Initial stress of the layer above $s$ in the bar computed at 200 MPa (Section 3.3) |
| Load raised after the layer has formed | Not covered | Additional load acts as on a pre-carburised layer |
| Swelling, thermal strain, primary creep, cyclic loading, loss of stiffness | Not covered | Outside A1 to A3 |

*Shutdowns.* If a straight section is reloaded to the same stress, without creep or yielding during
the shutdown and without residual thermal strain, the previous stresses are restored. If the load
after a restart exceeds its previous maximum, the stress of the layer increases as in a
pre-carburised section, in the absence of yielding by {{8.increment_wall}} times the applied
increment in the wall of Section 4 and {{8.increment_thin}} times in a thin layer, for a layer
modulus of 205 GPa.

*Swelling.* The uptake of carbon increases the volume of the layer, which is constrained by the
bulk. This reduces the tension in the layer. A swelling strain of 0.01 % would change the stress of
a thin layer that is constrained in one direction by about {{8.swelling}} MPa. This is comparable to
the difference between the initial stresses of the two sequences, {{8.gap}} MPa in the straight wall
at 120 MPa.

*Magnitude.* No value in Table 2 exceeds {{8.simple_120}}, so that for the reference creep rates
creep under these steady loads is not predicted to exhaust the ductility of the layer in either
sequence. The assessment of a carburised component is concerned mainly with cyclic loading
[@hughes2019], to which the proofs of Section 3 do not apply.{>>Please check this paragraph against
your experience. If you know a component in which a steady primary load governs the damage of the
layer, name it here. The article is more useful with a real case.<<}

## 6.2 Transfer of tests on pre-carburised specimens

On the conditions of Theorem 4 the stress of a pre-carburised layer is at no time lower than that of
a layer formed in the same section under the same steady tension. For this stress a pre-carburised
specimen is the more severe condition. If the specimen is loaded above the yield stress of the bulk,
as is usual, the creep strain of its layer can also be larger. In the bar of Section 3.3 at 200 MPa
the excess after 250 000 h is up to {{8.bar_most}} % strain, for the lowest hardening assumed. This
is comparable to the ductility of the layer, which may also differ if the layer forms under stress.

If a pre-carburised layer starts at a stress above $s$, its creep strain exceeds the strain that the
specimen accumulates after loading ({{3.result:service}}, for one modulus and creep laws $A\sigma^n$
with one exponent). A ductility that is derived from the strain that the specimen accumulates
between loading and cracking then underestimates that of the layer, which is conservative in an
assessment.

## 6.3 Finite element analysis of layers formed in service

An analysis that includes the layer has to start with the properties of the bulk throughout, and the
form of the elastic law has to be known. If the stress of a single element that is held at constant
strain rises in proportion to the modulus, the program uses the total form. This was found for
CalculiX, and is expected for Abaqus from its manual [@abaqus2016], but not verified there. The rate
form is obtained by adding the rate of the formation strain, Eq. ({{8.ref:formation}}), in a user
subroutine for creep or thermal strain.

A kinematic hardening modulus that changes needs a separate correction (Section {{8.sec:program}} of
the supplementary material).

## 6.4 Proposed test of the assumption on new stiffness

Equation ({{8.ref:left}}) allows a test of A2 without long creep times:

1. Three bars of one cast are prepared. The first is carburised without load. The second is
   carburised under a steady tension below the yield stress of the bulk, 131 MPa. The third is
   carburised without load and is then held under the same tension for the same time.
2. The bars are unloaded and cooled under identical conditions.
3. The axial stress in the layer is measured, for example by X-ray diffraction, and the elastic
   modulus of the layer is measured on the same bars.

The first bar gives the stress caused by swelling and cooling, and the third should give almost the
same value. In the second bar an additional compression is expected. For a layer with an area
fraction of 8 % it is {{8.residual_share}} times the applied tension if the bulk has crept little
and the modulus of the layer is 205 GPa, and {{8.share_low}} and {{8.share_high}} times for
{{8.modulus_low}} and {{8.modulus_high}} GPa. If the total form were correct, the second bar would
give the same result as the third.

At 131 MPa the signal is {{8.signal}} MPa for 205 GPa, and {{8.signal_low}} and {{8.signal_high}}
MPa for {{8.modulus_low}} and {{8.modulus_high}} GPa. To detect it as a difference between two kinds
of bars at the 5 % level (two-sided) with a probability of 90 %, the standard uncertainty of one
measurement, with the scatter between bars, may be at most {{8.uncertainty}} MPa with one bar of
each kind ({{8.uncertainty_low}} and {{8.uncertainty_high}} MPa for {{8.modulus_low}} and
{{8.modulus_high}} GPa). With an uncertainty of 20 MPa, {{8.bars_needed}} bars of each kind are
needed ({{8.bars_most}} and {{8.bars_least}} for {{8.modulus_low}} and {{8.modulus_high}} GPa). The
modulus of the layer should thus be measured before the test is planned. Normally distributed errors
with a known standard deviation are assumed.

A smaller compression than predicted would indicate that part of the new stiffness was under stress
when it formed, and a larger one that the new phase has replaced material that carried
stress.{>>Please judge whether this test is feasible: carburisation of a bar under load at 550 °C
within a reasonable time, and an X-ray stress measurement in a layer of 0.25 mm below an oxide, with
an accuracy of about 10 MPa. If you prefer hole drilling or sectioning, say so here.<<}

## 6.5 Limitations

Primary creep, a decrease of the modulus due to damage or cracking, and oxidation are not included.
The bulk is taken as elastic up to its 0.2 % proof stress. A smaller plastic strain on loading
raises the stress and the damage of a pre-carburised layer, which can then exceed the homogeneous
assessment [@companion-b-existing-layer], and raises the factors of Section 4.2. A layer that forms
after loading is not affected. In a wall that is free to bend, a layer increases the steady-state
creep rate of the opposite face [@companion-b-existing-layer], whose damage was not evaluated. The
data for the layer comprise one modulus with a range, one creep test and one ductility. An error in
the modulus of the layer is amplified by the stress exponent (Fig. 3a).{>>The modulus of 205 GPa for
the layer comes from your thesis. Because of the exponent, it decides the factors in the abstract.
If a second measurement exists, please add it here and in Section 4.1.<<} The modulus was varied for
the reference creep rates only. The growth with the square root of time and the variation of the
properties across the front were assumed.

# 7. Conclusions

The creep damage of a carburised layer that forms under load was compared with that of a layer that
is present before loading. New stiffness was assumed to form free of stress.

1. For a layer that forms under load in a straight section under steady tension, without swelling or
   thermal strain, and whose properties change simultaneously over its depth, the homogeneous
   assessment is proved to be conservative. The conditions are that the moduli do not decrease, that
   the bulk deforms after loading by creep only, at a rate that depends on its stress alone and does
   not decrease with it, and that the inelastic strain rate of the layer does not exceed the creep
   rate of the bulk at equal stress.
2. Let in addition the layer approach its final state without overshooting it, let the inelastic
   strain rate of the fully formed layer not decrease with stress, let the modulus of the bulk be
   constant, and let the loading be elastic. Then the stress of a pre-carburised layer that has the
   properties of this final state, in the same section under the same load, is at no time lower than
   that of the layer formed under load. Its excess creep strain does not exceed $s(1/E_B - 1/E_L)$,
   where $s$ is its steady-state stress.
3. In computations for Type 316H steel at 550 °C over 250 000 h, with inward growth and an
   increasing modulus, which no theorem covers, a layer formed under load in 20 000 h had less
   damage than a pre-carburised layer. For a layer modulus of 205 GPa the factor is {{8.wall_low}}
   to {{8.wall_high}} in a flat wall under 80 to 120 MPa and {{8.tube_less}} at the flank of a tube
   under 12.9 MPa. For the reported range of {{8.modulus_low}} to {{8.modulus_high}} GPa it is
   {{8.all_low}} to {{8.all_high}} in the wall and {{8.tubes_low}} to {{8.tubes_high}} in the tube.
   The factors of the wall hold for a bulk that stays elastic on loading and are higher otherwise.
   The homogeneous assessment exceeded the damage of the layer formed under load by factors of
   {{8.over_wall_low}} to {{8.over_wall_high}} in the wall and {{8.over_tube}} in the tube, which
   rest on one creep test of the layer. Higher creep rates of both materials reduce both factors.
4. For creep rates that are uncertain through the wall, the homogeneous assessment with the upper
   limit of the creep rate of the bulk had no margin in the most adverse cases found for a layer
   formed under load in the straight wall. The damage exceeded it by up to {{8.bend_over_120}} % for
   such a layer in the wall that is free to bend, and by {{8.before_over_low}} to
   {{8.before_over_high}} % for a pre-carburised layer in the five cases computed. For a layer
   modulus of {{8.modulus_high}} GPa a pre-carburised layer in the straight wall and in the tube
   exceeded it at the reference creep rates as well. The assessment is not established for bending,
   for a load that is raised after the layer has formed, for swelling, for primary creep, for cyclic
   loading, or for a pre-carburised layer whose bulk yields on loading.
5. If new stiffness forms free of stress, an elastic law in which the current modulus multiplies the
   total elastic strain does not reproduce the effect of the sequence. It gave {{8.total_low}} to
   {{8.total_high}} times the damage of the rate form in the cases computed. The form used by a
   finite element program should be checked.
6. The assumption on new stiffness has not been tested for a carburised layer. As long as the bulk
   has crept little, it predicts a residual compression after unloading, and measurements on bars
   carburised with and without load could refute it.
