# Abstract

High-temperature components are usually made of casts without creep tests. Creep damage by ductility
exhaustion is analysed for steady loads and temperatures, constant life and ductility ratios of
casts, and one yield stress. One solution for a reference material gives the damage of every cast.
The scatter factor of a cast is the higher of its inverse life and ductility ratios to the
reference. If the mean damage rate never increases, a further, exchangeable cast exceeds the
reference damage times the highest factor of $N$ tested casts with a probability, before the tests,
of at most $1/(N + 1)$: in one given component, or in several if the reference is fixed beforehand.
For 18 casts of Type 304 steel at 593 °C, the standard deviation of the logarithm of the damage at
the redistribution time and 0.7 times the limit load is lower than that of the life by factors of
{{9.red_tube_yield}} (tube) and {{9.red_plate_yield}} (hole in a plate), or {{9.red_tube_one}} and
{{9.red_plate_one}} without yielding. This is computed, not proved, and changes if yield stresses
differ. One of six test comparisons fails: of ten tubes, five exceed the factor {{9.factor_all}} of
19 casts and two that of the highest single bar, {{9.bars_highest}}.{>>The journal's limits for the
abstract, the number of words and the number of figures were not checked, because its page does not
open for a program. Please check its guide for authors. This abstract is written for a limit of 200
words.<<}

**Keywords:** creep damage; cast-to-cast variability; probabilistic assessment; ductility
exhaustion; stress redistribution; distribution-free bounds; Type 304 stainless steel

# Nomenclature

| Symbol | Meaning |
|:----------------|:------------------------------------------------------------|
| $D$, $D_{k,y}$ | creep damage in the reference material and in a cast |
| $E$ | elastic modulus |
| $e$ | creep rate ratio of a cast, $y/k$ |
| $f$, $f_{(j)}$ | scatter factor of a cast, and the $j$-th highest value of the tested casts |
| $F$, $F_\mathrm{L}$ | load and limit load |
| $k$, $y$ | life ratio and ductility ratio of a cast |
| $L_0$, $v_0$, $\delta_0$ | rupture life, minimum creep rate and creep ductility of the reference material |
| $m$, $n$ | exponents of the stress in the rupture life and in the creep rate |
| $N$ | number of tested casts |
| $S$ | strength of a cast |
| $s_D$, $s_S$ | standard deviations of $\ln D_{k,y}$ and $\ln S$ |
| $t$, $T$ | time, and time considered |
| $t_\mathrm{red}$ | redistribution time |
| $\kappa$ | weight of life: damage rate divided by the mean damage rate |
| $\sigma$, $\sigma_\mathrm{ref}$, $\sigma_\mathrm{y}$ | von Mises stress, reference stress, yield stress |

# 1. Introduction

Austenitic stainless steel components of advanced gas-cooled reactors (AGRs) and sodium-cooled fast
reactors operate at temperatures at which creep limits their life. The creep properties of these
steels differ between casts, the individual melts from which products are made. For 18 casts of Type
304 steel tested at 593 °C [@mcafee1980], the rupture life at the same stress differs by a factor of
up to {{9.spread_life}}, the minimum creep rate by up to {{9.spread_rate}} and the creep ductility
by up to {{9.spread_ductility}}. A component is in general made of a cast without creep tests.

Assessment procedures such as R5 calculate creep damage from creep laws and ductilities that are
bounds or best estimates for the material specification [@ainsworth2006]. The scatter of the damage
in a component differs from that of creep tests, because the stress relaxes at a rate that depends
on the cast.

Probabilistic assessments of AGR components propagate the scatter by Monte Carlo analysis with
fitted distributions and assumed correlations [@holtbradford2012; @bradfordholt2013; @bradford2014;
@zentuti2020]. Charts [@chavoshi2021design] and surrogate models [@chavoshi2023; @wang2023] reduce
the effort. The results depend strongly on the correlation. Bradford and Holt [-@bradfordholt2013]
predicted approximately seven times as many failures without a correlation between creep rate and
rupture strength as with one. In an example of Zentuti et al. [-@zentuti2018] an assumed correlation
of 0.8 between creep rate and ductility reduced the failure probability from 9.6 % to 1.4 %, whereas
the measured rank correlation had a mean of 0.55. Nicolas et al. [-@nicolas2021margin] treated creep
rate and rupture life as independent for lack of paired data, and called this a significant defect.
Relations between rupture life, minimum creep rate and tensile strength have been studied for creep
tests [@sikka1977; @wilshire2008; @evans2024], but not for components.

The effect of random creep properties on structures has been studied for steady-state creep. As
reviewed by Boyle [-@boyle2013], Cozzarelli and Huang [-@cozzarelli1971] found little scatter of the
stress and a large scatter of the displacement rate, Broberg and Westlund [-@broberg1978] a scatter
that decreases with size and redundancy, and Harlow and Delph [-@harlow2000] a deflection rate that
can vary by a factor of 5. The review reports no result on creep damage during stress
redistribution.

Several elements of the present derivation are known. That a constant factor on the creep rate acts
as a scaling of time follows directly from the equations for steady loads. Distribution-free
statements on the next observation [@vovk2022] and on a share of the population [@wilks1941] follow
from ranks alone. The new elements are a single score of a cast, obtained from its creep test, that
bounds its damage in every component, and the bound for an untested cast that follows. No published
source was found among those read that states either, or that relates the scatter of creep tests
analytically to that of the creep damage in a component. R5 was not available for the present work.
Some sources were available only as abstracts [@chavoshi2023; @tuck2021; @wilshire2008], those
reviewed by Boyle only through this review, and Wang et al. [-@wang2023] through the thesis of the
first author [@wang2023thesis]. {>>This paragraph carries the claim of novelty, and only you can
settle it. The literature search was made by an AI model. Please make your own, and start with the
full texts of Tuck et al. (2021), Zare Chavoshi and Tagarielli (2023), Harlow and Delph (2000) and
the two papers of Fu et al. (2024, 2026), which were not read in full.<<}

The present work addresses two questions: how much does the creep damage of a component scatter
between casts, and what can be stated about a cast that was never tested? The answers are applied to
19 casts of Type 304 steel in four components, two of them also with yielding, and compared with six
groups of published tests. The model, the theorems except Theorem 4(b) and most of the calculations
are taken from a technical paper [@cakstins2026i]. The supplementary material reproduces the proofs,
and its results have the prefix S.

# 2. Model

## 2.1 Life ratio and ductility ratio of a cast

A reference material has the minimum creep rate $v_0(\sigma)$ and the rupture life $L_0(\sigma)$ in
a creep test at the constant stress $\sigma$. The creep ductility is taken as the strain accumulated
at the minimum creep rate over the life, $\delta_0 = v_0 L_0$, which is the quantity of Monkman and
Grant [-@monkman1956]. A cast with the creep rate $v$ and the life $L$ is described by its life
ratio $k$ and its ductility ratio $y$,

{{9.eq:ratios}}

At the same stress the cast creeps at $v/v_0 = y/k$ times the rate of the reference material (Fig.
1a).

The ductility defined in this way is not the measured strain at failure. In the 83 creep tests of
Section 5.1 the median of the elongation at rupture over the product of life and minimum creep rate
is {{9.elongation}}. At equal stress the logarithm of the elongation has the correlation
{{9.corr_elongation}} with that of the life, against {{9.corr_ductility}} for the product.

## 2.2 Creep damage and assumptions

The damage at a position of a component is that of ductility exhaustion,

{{9.eq:damage}}

with the equivalent creep strain rate $\dot{\overline{c}}$ and the ductility $\delta$ in the current
state of the material. If the creep rate is the minimum creep rate at the current stress and the
ductility is $v_0 L_0$ at that stress, the integrand is $1/L_0(\sigma)$, and Eq. ({{9.ref:damage}})
coincides with the life-fraction rule [@robinson1955]. The results rest on five assumptions.

**A1.** Constant ratios. The ratios $k > 0$ and $y > 0$ of a cast are the same at every stress and
in every state of the material. The state comprises the stress and the accumulated creep strain.

**A2.** Steady operation. The loads, the prescribed displacements, the thermal strains and the
temperature do not vary with time. The elastic constants and the creep strain at time 0 are the same
for all casts, and the stress and strain history of the component is unique.

**A3.** Ductility exhaustion. Damage is creep strain divided by ductility, and it has no effect on
the deformation.

**A4.** No yielding. The total strain is the sum of the elastic, thermal and creep strains. For a
material that yields, A4 is replaced by **A4y**: the plastic flow does not depend on its rate, the
yield stress is constant in time and the same for all casts, and the loads are applied at time 0 and
held.

**A5.** Mean damage rate. In the reference material the damage $D(t)$ at the position considered
does not decrease, and $D(t)/t$ does not increase, for $t > 0$.

Assumption A1 is the central simplification (Section 6.2). Assumption A5 is satisfied if the damage
rate does not increase with time (Lemma S2), as where the stress decreases during redistribution and
the damage rate is a function of the stress alone that increases with it. It need not hold where
stress is transferred to the material, as away from the bore of a thick-walled tube. {>>A referee
will ask first about A1. Please add your own judgement on how far casts of one specification differ
by a constant factor, in particular in primary creep.<<}

![**Fig. 1.** Model of a cast. (a) Creep strain in a test at constant stress, at the minimum creep
rates. (b) Damage $D(t)$ at a position of a component made of the reference material. The damage of
the cast at the time $T$ is read at the time $yT/k$ and divided by $y$. The weight of life is the
slope of the tangent divided by the slope of the chord. Schematic.](artwork/fig-1.png){width=15cm}

## 2.3 Weight of life and redistribution time

For casts whose ratios are close to one, the results depend on the shape of the curve $D(t)$ through
one number, the damage rate divided by the mean damage rate up to the time considered,

{{9.eq:weight}}

It is called the weight of life here (Section 3.2). If the damage rate is constant, as at constant
stress, $\kappa = 1$. Once the damage has ceased to increase, $\kappa = 0$. Under A5, $\kappa$ lies
between these values wherever $D$ is positive and differentiable. Damage in proportion to a power of
time has a constant weight of life, the exponent of the power.

The time scale of stress redistribution is described by the reference stress $\sigma_\mathrm{ref}$
and the redistribution time $t_\mathrm{red}$ of the component [@webster1994],

{{9.eq:reference}}

{{9.eq:redistribution}}

where $F$ is the load and $F_\mathrm{L}$ the limit load of the same component for a rigid, perfectly
plastic material with the yield stress $\sigma_\mathrm{y}$. At the redistribution time a bar of the
reference material under the stress $\sigma_\mathrm{ref}$ has accumulated a creep strain equal to
its elastic strain. For a component that carries no load, the initial stress at the position
considered is used as the reference stress.

If the creep rate and the damage rate are powers of the stress, the weight of life and the scatter
of the damage for given casts depend on the load, the modulus and the creep rate only through
$t/t_\mathrm{red}$. This holds under A1 to A4 for a component under loads alone, without thermal
strains, prescribed displacements or creep strain at time 0 (Proposition S7), and in the same way
for a bar held at constant strain. The magnitude of the damage depends on the load.

## 2.4 Formal proof and use of artificial intelligence

The numbered results of Section 3 are stated and proved in Lean 4 [@demoura2021] with the library
Mathlib [@mathlib2020]. A small, fixed program checks every step of a proof. It establishes that
each result follows from its assumptions, and not that the assumptions describe the steel. Three
steps that the article adds are proved in the same way: the scaling of the solution under A4y
(Section 3.1), Eq. ({{9.ref:independent}}), and Theorem 4(b) with the example that follows it. The
other elementary steps of the text were not machine-checked.

Claude, an AI model made by Anthropic, was used in the research under the direction of the author.
It wrote the Lean definitions, statements and proofs, the proofs in ordinary mathematics and the
computer code, performed the computer algebra and the numerical studies, and searched and read the
literature. The versions of the software are listed in the supplementary material.{>>Elsevier asks
that AI used in the research itself is described so that it can be repeated: the name of the tool,
its version and its maker. Please add the versions of Claude that you used. Your account shows
them.<<}

# 3. Theoretical results

## 3.1 Damage of a cast from one reference solution

**Proposition 1 (Damage of a cast).** Let A1 to A4 hold. The stress and strain history of the
component made of the cast is that of the reference material with the time multiplied by $y/k$, and
the damage of the cast at every time $T > 0$ is

{{9.eq:cast}}

A cast that creeps faster proceeds further along the damage curve, and its ductility divides the
result (Fig. 1b). One finite element solution thus replaces those of a Monte Carlo analysis. The
proof is that of Proposition S1.

The scaling also holds for a material that yields if A4y takes the place of A4. The history of the
reference material with the time multiplied by $y/k$ then satisfies all equations of the cast, which
was proved in Lean for a body with a finite number of integration points. That the solution with
yielding is unique remains an assumption. Every result below that uses A4 only through Proposition 1
is then valid under A4y. The curve $D(t)$ changes, and A5 has to be confirmed on the solution with
yielding.

## 3.2 Bounds on the scatter of the damage

**Theorem 2 (Damage of two casts and its variance).** Let A1 to A5 hold. (a) For two casts with the
ratios $k$, $y$ and $k'$, $y'$, at every time $T > 0$,

{{9.eq:between}}

For part (b), let $k$ and $y$ be random, with any joint distribution for which $\ln k$ and $\ln y$
have finite variances, and let $D(t) > 0$ for $t > 0$. Then at every time $T > 0$

{{9.eq:variance}}

The two limits of part (a) are attained: under a constant damage rate the damage scatters as the
inverse of the rupture life, and once the stress has relaxed completely as the inverse of the
ductility. If one of the casts is the reference material itself, the damage of the other is at most
$f$ times that of the reference material, where

{{9.eq:factor}}

is the scatter factor of the cast. It follows from a creep test to rupture alone and is independent
of the component. Part (b) requires no knowledge of the correlation between life and ductility. Its
limit exceeds $\mathrm{Var} \ln k$, the variance for a creep test, so that the theorem alone does
not show a lower scatter in a component. The proofs are those of Theorem S3 and Theorem S5.

Between the limits, the weight of life determines the contributions of the two ratios. For a small
change of the ratios, the logarithm of the damage changes by $-\kappa$ times the change of $\ln k$
and by $-(1 - \kappa)$ times the change of $\ln y$ (Proposition S4). If the damage is proportional
to the power $\kappa$ of time, this holds for any change. The variance is then that known for a
weighted sum of two variables (Proposition S6),

{{9.eq:power}}

For a general curve $D(t)$, Eq. ({{9.ref:power}}) is an approximation for casts whose ratios are
close to one. The scatter in a component can thus be lower than that of either property. Unless $\ln
k - \ln y$ is constant, this variance is least at the weight

{{9.eq:least}}

which lies between zero and one if $\ln k$ and $\ln y$ are negatively correlated. The two
contributions then compensate each other.

The compensation depends on the relation between creep rate and life of the same cast. If the creep
rate ratio $e = y/k$ and the life ratio $k$ were independent, Proposition 1 with $y = ke$ would give

{{9.eq:independent}}

provided that both variances are finite and $D(t) > 0$ for $t > 0$. An analysis that draws creep
rate and rupture life independently therefore never obtains a scatter of the damage below that of
the rupture life, in any component that satisfies A1 to A4 and at any time.

If creep rate and ductility are known only as two separate distributions, and a deterministic
analysis with one value of each predicts no failure, the failure probability is at most the sum of
the probabilities that this creep rate is exceeded and that the ductility is below this value. This
is Boole's inequality, and the worst dependence of two variables is known [@makarov1982;
@rueschendorf1982; @frank1987]. Independence is not conservative in this sense. Theorem S20 gives
the details.

## 3.3 Single strength of a cast

A model for the joint distribution of $k$ and $y$ is that the casts differ in a single property, the
strength $S$, so that the creep rate and the life of a cast at the stress $\sigma$ are those of the
reference material at the stress $\sigma/S$. This normalisation is established for creep tests
[@sikka1977; @wilshire2008]. If the creep rate is proportional to $\sigma^n$ and the life to
$\sigma^{-m}$, then

{{9.eq:strength}}

**Theorem 3 (Scatter for a single strength).** Let A1 to A4 hold, let the strength $S > 0$ of a cast
be random with a finite variance of $\ln S$, and let Eq. ({{9.ref:strength}}) hold with real $n$ and
$m$. (a) If A5 holds and $D(t) > 0$ for $t > 0$, then at every time $T > 0$

{{9.eq:strength-limit}}

For part (b), let the damage in the reference material be $D(t) = c\,t^\kappa$ for $t > 0$, with
$c>0$ and real $\kappa$, instead of A5, and let $n \neq 0$. Then at every time $T > 0$

{{9.eq:strength-power}}

If $s_S > 0$, this is zero if and only if $\kappa = 1 - m/n$.

For the exponents of Type 304 steel the least scatter occurs at $\kappa = {{9.kappa_zero}}$. If $0 <
m < n$, a weak cast accumulates more damage under a maintained stress, because its life is short,
and a strong cast where the stress relaxes nearly completely, because its ductility is low. In a bar
held at constant strain the weight of life tends to {{9.kappa_end}} for this steel (Theorem S12),
close to the condition of least scatter. The proof is that of Theorem S11.

## 3.4 Bound for an untested cast

The tails of a distribution fitted to about 20 casts are extrapolations. The following bound assumes
no distribution, but only that the casts are exchangeable, which means that the order in which they
are taken carries no information. Casts drawn independently from one population have this property.

**Theorem 4 (Components of an untested cast).** The first $N$ of $N + 1$ casts are tested, and
components are made of the last one. For each component $c$ let A1 to A5 hold, with the damage $D_c$
in the reference material at the position considered and the time of interest $T_c > 0$. Let
$f_{(j)}$ be the $j$-th highest scatter factor of the tested casts relative to the reference
material, with $j \leq N$. (a) Let the reference material be fixed before the tests, and let the
scatter factors of all $N + 1$ casts be exchangeable. For any number of components, the probability
that the damage of at least one exceeds $f_{(j)}\,D_c(T_c)$ is at most $j/(N + 1)$. (b) For one
component, whose position and time are fixed before the tests, let the damages of the $N + 1$ casts
there be exchangeable. The probability that the damage of the last cast exceeds $f_{(j)}\,D_c(T_c)$
is at most $j/(N + 1)$ for any reference material with constant ratios to the casts, also one that
is fitted to the tested casts or is one of them.

One analysis of each component and one factor for all are sufficient. In part (a) the probability
does not increase with the number of components, because every exceedance requires the same event, a
cast that is less favourable than the tested ones. The statement on the ranks is that of conformal
prediction [@vovk2022], and Theorem 2(a) makes the scatter factor a score that covers every
component. The proof is that of Theorem S17. Part (b) is proved for the present article. By Theorem
2(a), the highest factor times the damage of any reference material is at least the damage of every
tested cast, so that an exceedance requires the last cast to have the highest damage of all ($j =
1$). The damages are exchangeable if the pairs of life and ductility are. With yielding the theorem
holds under A4y, and not for casts that differ in yield stress.

For several components the reference material has to be fixed before the tests. Let three casts have
lives in the ratio 1 : 4 : 16 and the inverse ratios of ductility, and take them in random order.
The reference material is the geometric mean of the first two. One component is a bar under constant
stress, and the other a bar whose stress has relaxed completely. In 4 of the 6 orders the third cast
exceeds the bound of the first two in one of the bars, instead of in at most 2.

The probability $1/(N + 1)$ refers to drawing all $N + 1$ casts together. Once $N$ casts are known,
a fixed but unknown share of the population lies above their highest factor. For casts drawn
independently from a continuous distribution it exceeds $1/(N+1)$ in $(N/(N+1))^N$ of all groups of
$N$ casts. With a confidence of 95 % it is not above $1-0.05^{1/N}$ (Proposition S15), which is the
tolerance limit of Wilks [-@wilks1941]. A share of at most 5 % with this confidence requires 59
tested casts. No rule that is fixed beforehand and uses only the scores of the $N$ casts can
guarantee a level below $1/(N + 1)$ for every population (Proposition S16).

# 4. Application to Type 304 steel at 593 °C

## 4.1 Material, components and method

The reference material has the mean laws of a compilation of the Oak Ridge National Laboratory
[@mcafee1980] for the rupture life and the minimum creep rate, with the exponents $m = 7.555$ and $n
= 9.703$. It describes each of 19 casts by a factor on the mean life and one on the mean creep rate,
derived from all tests on the cast. Scatter is expressed as the standard deviation of a natural
logarithm.

The creep rate factor of one cast, denoted 807, is printed as {{9.rate_807}}, whereas its five tests
at 593 °C [@sikka1975; @lee2026] have a geometric mean of {{9.rate_807_bars}}. It is taken as a
misprint, and the scatter is given for the other 18 casts. This omission is not neutral, because
cast 807 has the shortest lives of the 19: its life factor, {{9.life_807}}, agrees with its tests
({{9.lives_807}}). Its effect is therefore stated with the creep rate of its tests, and Section 4.5
uses all 19 casts. For the 18 casts the scatter is {{9.sd_life}} for the life ratio,
{{9.sd_ductility}} for the ductility ratio and {{9.sd_rate}} for the creep rate ratio. The logarithm
of life has the correlation {{9.corr_life_ductility}} with that of ductility and
{{9.corr_life_rate}} with that of creep rate.

Four components represent different degrees of stress relaxation (Table 1): a bar under constant
stress, which is the creep test, a long closed tube under internal pressure with a ratio of outer to
inner radius of 2, a plate under tension with a circular hole, and a bar held at constant strain.
Half the width and half the length of the plate are three hole radii, and its thickness is 0.8 hole
radii. Creep and damage follow the von Mises stress. The tube is analysed in plane strain with an
incompressible material and 20 rings of equal width. It is evaluated in the middle of the innermost
ring, 2.5 % of the inner radius from the bore. The plate is analysed in three dimensions with
quadratic tetrahedra and evaluated at the integration point of highest elastic stress. Its limit
load is that at which the mean stress in the section through the hole equals the yield stress.
Proposition 1 gives the damage of each cast from one analysis. Assumption A5 is satisfied in all
four. An analysis of the plate for each cast with the program CalculiX [@calculix] differs from
Proposition 1 by at most 0.3 %.

The components were first computed for loads that this steel cannot carry elastically: the initial
stresses are {{9.stress_first_low}} to {{9.stress_first_high}} MPa, whereas the yield stress at 593
°C is 70 to 105 MPa for two casts [@sikka1977]. The loads are {{9.tube_load_low}} to
{{9.tube_load_high}} times the limit load for the tube and {{9.plate_load_low}} to
{{9.plate_load_high}} times for the plate. The solutions without yielding are therefore used only in
the normalised form of Section 2.3. They hold up to first yield, at {{9.first_bore}} times the limit
load for the bore of the tube and {{9.first_plate}} times for the plate.{>>The technical paper
mentions the yield stress only under its limitations. Here it is treated as part of the study, with
a new calculation. Please check that the yield stress of 70 to 105 MPa from Sikka et al. (1977) is
what you would use for this steel at 593 °C.<<}

With the mean laws, an elastic modulus of 150 GPa and a yield stress of 105 MPa, the redistribution
time at first yield is about ${{9.time_tube_first}}$ h for the tube and ${{9.time_plate_first}}$ h
for the plate. At 0.7 times the limit load it is about ${{9.time_yielded}}$ h in both, and
${{9.time_yielded_low}}$ h for 70 MPa. These hours are uncertain. For 105 MPa they rest on the mean
creep law at {{9.reference_low}} to {{9.reference_high}} MPa, and a test at {{9.lowest_stress}} MPa
crept about {{9.lowest_times}} times as fast as expected from this law (Section 5.3). The times at
first yield may thus be much shorter.

: **Table 1.** Components made of the reference material, without yielding. First yield: load
divided by limit load at which yielding starts, for the tube at the bore. $\sigma_0$, $\sigma$:
stress at the position evaluated, at the start and at the time $t$. $s_D$: standard deviation of
$\ln D_{k,y}$ of the 18 casts. Highest damage: that of the 19 casts divided by the damage of the
reference material.

{{9.table:components}}

## 4.2 Stress redistribution and weight of life

In the tube and in the plate the stress falls from its elastic value towards the steady state (Fig.
2). The weight of life first falls below one half and then returns towards one. In the bar held at
constant strain both continue to fall, so that its damage depends increasingly on the ductility.

![**Fig. 2.** Stress redistribution in four components made of the reference material, without
yielding. (a) Von Mises stress at the position considered divided by the reference stress. (b)
Weight of life. Solid: bar under constant stress. Dashed: tube, near the bore. Dash-dotted: hole in
the plate. Dotted: bar at constant strain.](artwork/fig-2.png){width=15cm}

## 4.3 Scatter of the damage without yielding

At the redistribution time the standard deviation of $\ln D_{k,y}$ is {{9.sd_tube}} in the tube,
{{9.sd_plate}} in the plate and {{9.sd_held}} in the bar at constant strain, against {{9.sd_life}}
in the creep test (Fig. 3, Table 1). It is lower by factors of {{9.red_tube_one}},
{{9.red_plate_one}} and {{9.red_held_one}}. This is computed and not proved: the limit of Theorem
2(b), {{9.limit}}, lies above the value of the creep test. If 18 casts are drawn at random from the
18 with replacement (bootstrap), 95 % of the factors lie in the range {{9.red_tube_range}} for the
tube and {{9.red_plate_range}} for the plate. With cast 807 included, the factors are
{{9.red_tube_all}} and {{9.red_plate_all}}.

Under a primary load the reduction is absent at the start, when the damage rate has not yet changed.
It is greatest near one tenth of the redistribution time in the tube and somewhat earlier in the
plate, with factors of {{9.red_tube_early}} and {{9.red_plate_early}} at one tenth, and is mostly
lost again as the steady state is approached, with {{9.red_tube_late}} and {{9.red_plate_late}} at
ten times the redistribution time. In the bar at constant strain it continues to grow, from
{{9.red_held_early}} to {{9.red_held_late}} between these times.

Equation ({{9.ref:power}}) with the weight at the time considered gives the trend and not the values
(Fig. 3b). It deviates from the scatter of the casts by up to {{9.error_early}} %, {{9.error_one}} %
and {{9.error_late}} % at the three times of Table 1. The variances of the tests place the least
scatter at $\kappa_* = {{9.kappa_star}}$, close to the value of {{9.kappa_zero}} for a single
strength.

If the lives and the creep rates of the 18 casts are combined in all ways, as in independent
sampling, the standard deviation in the tube at the redistribution time is {{9.sd_independent}}
instead of {{9.sd_tube}}, above that of the creep test, as Eq. ({{9.ref:independent}}) requires.

The reduction depends on the exponents of the steel. For casts with a single strength in the tube
without yielding, creep exponents $n$ from 6 to 12 and ratios $m/n$ from 0.56 to 0.85, the standard
deviation at the redistribution time is {{9.ratio_low}} to {{9.ratio_high}} times that of the
rupture life.

![**Fig. 3.** Standard deviation of the logarithm of the damage for 18 casts of Type 304 steel at
593 °C in four components without yielding. (a) Against time, with the lines of Fig. 2. Line with
ticks: upper limit of Theorem 2(b). (b) Against the weight of life, at 0.1, 1 and 10 redistribution
times. Circle: bar under constant stress. Squares: tube. Triangles: plate. Diamonds: bar at constant
strain. Solid line: Eq. ({{9.ref:power}}). Dashed line: single strength, Theorem
3(b).](artwork/fig-3.png){width=15cm}

## 4.4 Effect of yielding

The tube and the plate were analysed again with an elastic, perfectly plastic material that also
creeps. At first the yield stress is the same for all casts (A4y). In normalised form the solution
depends on the load only through $F/F_\mathrm{L}$. Separate analyses of the casts of lowest and
highest creep rate agree with the scaling of Section 3.1 to within {{9.scaling_yield}} %. A second,
independent program for the tube gave the same scatter to within {{9.second_method}} %. Assumption
A5 was satisfied at every load within the accuracy of the solution.

Yielding on loading removes the peak of the elastic stress. The damage rate is then more nearly
constant, and the scatter approaches that of the creep test (Fig. 4). At 0.7 times the limit load
the standard deviation at the redistribution time is {{9.sd_tube_yield}} in the tube and
{{9.sd_plate_yield}} in the plate, which is lower than in the creep test by factors of
{{9.red_tube_yield}} (bootstrap range {{9.red_tube_yield_range}}) and {{9.red_plate_yield}}
({{9.red_plate_yield_range}}). With cast 807 the factors are {{9.red_tube_yield_all}} and
{{9.red_plate_yield_all}}. At 0.9 times the limit load the factor is {{9.red_tube_limit}} in the
tube, and in the plate no reduction remains.

![**Fig. 4.** Effect of yielding on the scatter of the damage of the 18 casts, with one yield stress
for all casts, against the load divided by the limit load. (a) Tube, near the bore. (b) Hole in the
plate. Dotted, triangles: 0.1 redistribution times. Solid, circles: 1. Dashed, squares: 10.
Dash-dotted: creep test at constant stress. Vertical dotted line: load at which yielding
starts.](artwork/fig-4.png){width=15cm}

The yield stresses of the 18 casts are not known, and those of the two casts with data differ by a
factor of 1.5. Two cases were therefore computed in which they scatter as much as the creep
strengths $k^{1/m}$, with the damage of each cast taken from the analysis at its own ratio of load
to limit load (Table 2). If the yield stress is proportional to the creep strength, the reduction is
greater than for one yield stress, and yielding does not diminish it in these cases. If the same
yield stresses are assigned to the casts at random, the reduction is on average smaller, and in the
plate it practically vanishes at one tenth of the redistribution time. The present data therefore do
not settle whether yielding diminishes the reduction.

A difference in yield stress also affects the bound for an untested cast, because the scatter factor
is independent of the yield stress. With the same creep properties, a cast with a yield stress 1.5
times as high has {{9.harder_early}} times the damage at 0.1 and {{9.harder_one}} times at 1
redistribution time in the tube at 0.8 times the limit load. For the unrelated yield stresses and
loads of 0.4 to 0.8 times the limit load, the damage of a cast reached up to {{9.over_factor}} times
the product of its scatter factor and the damage of the reference material. If the yield stress is
proportional to the creep strength, the product was not exceeded in any case computed.{>>The yield
stresses of the 19 casts at 593 °C would replace this assumption by data. The report of Sikka et al.
(1977) correlates creep and tensile properties by cast. Please check whether it lists the yield
stresses, or whether another source does.<<}

: **Table 2.** Factor by which the standard deviation of $\ln D_{k,y}$ of the 18 casts is lower than
in the creep test, at 0.7 times the limit load for the geometric mean of the yield stresses. Last
column: for the average standard deviation of 5000 random assignments, with the range of 95 % of
them in brackets.

{{9.table:yields}}

## 4.5 Bound for an untested cast

Of all 19 casts, cast 807 has the highest scatter factor, {{9.factor_all}}, the inverse of its life
ratio. Its misprinted creep rate factor does not matter, because the ductility ratios of its tests,
{{9.ductilities_807}}, are above one. Without this cast it would be {{9.factor_max}}. By Theorem 4,
the damage of one further, exchangeable cast exceeds {{9.factor_all}} times that of the reference
material with a probability, before the tests, of at most $1/20$ (5 %).

Three restrictions apply. First, 5 % refers to drawing all 20 casts together (Section 3.4). For
casts drawn independently, more than 5 % of the population lies above the highest factor in up to
{{9.share_groups}} % of all groups of 19 casts, and the share is below {{9.share_confidence}} % with
a confidence of 95 %. Second, the factors are averages over the tests on a cast, and the limit
covers the average of a further cast, not a single specimen. Of the 78 bars of the casts other than
796 in Section 5.1, {{9.bars_above}} have a scatter factor above {{9.factor_all}}, as have 5 of the
10 tubes of Section 5.4. Third, the mean laws of the reference material were fitted to data that
include the tested casts. The 5 % therefore holds for one component that is fixed beforehand
(Theorem 4(b)), and is not strictly proved for several together.

In a simulation, 20 000 groups of 20 casts were drawn from a lognormal distribution with the means,
variances and correlation of the 83 creep tests, without casts that creep more than 100 times as
fast as the reference material (about 2 in 10 000). In {{9.population}} % of the groups (proved
limit: 5 %) the last cast exceeded the highest factor of the others times the damage of the
reference material in at least one of the four components, at 2.0, 0.23, 0.62 and 170 redistribution
times in the order of Table 1 and without yielding.

# 5. Comparison with published tests

## 5.1 Data and criteria

The model was compared with tests on Type 304 steel at 593 °C from the Oak Ridge and Argonne
National Laboratories: 83 creep rupture tests on 20 casts at 207 and 241 MPa [@sikka1975; @lee2026],
the factors of the 18 casts [@mcafee1980], creep tests at 69 to 117 MPa [@brinkman1986], ten
pressurised tubes of one cast with and without an axial force [@corum1979], and strain cycles with a
hold at the maximum strain [@maiya1978; @diercks1976]. The criteria were written down before the
comparisons were evaluated (Table 3). At that time the data of T2 and T3 were unseen, the numbers of
T1 were known, and some of the data of T4 to T6 had been seen.

Repeated tests on one cast in the same condition at the same stress have standard deviations of
{{9.repeat_life}} for $\ln k$, {{9.repeat_ductility}} for $\ln y$ and {{9.repeat_rate}} for the
logarithm of the creep rate, from only 11 degrees of freedom. T2, T5 and T6 could therefore detect
only gross errors of the model. An eleventh tube was left out, because its loads were changed during
the test.

: **Table 3.** Comparison of the model with tests on Type 304 steel at 593 °C. The criteria of T2,
T3, T5 and T6 have a nominal level of 95 %. No level was fixed for T4. As received: annealed by the
mill. Reannealed: annealed again before the test [@brinkman1986].

{{9.table:comparisons}}

## 5.2 Single strength

For a single strength the scatter of life over that of creep rate is $m/n = {{9.slope_model}}$. The
18 casts at equal stress give {{9.slope_tests}} (Fig. 5a). The agreement is partly fortuitous. The
approximate 95 % interval of the measured ratio is {{9.ratio_error_low}} to {{9.ratio_error_high}}
for normally distributed logarithms. With cast 807 the ratio is {{9.ratio_with_807}} with its
printed creep rate factor and {{9.ratio_with_807_bars}} with the creep rate of its tests. The
scatter of the ductility is {{9.sd_ductility}} instead of the predicted {{9.ductility_model}}.

![**Fig. 5.** Tests on Type 304 steel at 593 °C. (a) Life ratio against creep rate ratio of 18
casts. Line: prediction for a single strength with the exponents of the mean laws. (b) Scatter
factors of single tests. Circles: bars of the other 19 casts. Diamonds: bars of cast 796. Squares:
tubes of cast 796, open if the hoop stress is below the axial stress, with the mean life at the von
Mises stress over the measured life. Dashed line: highest value of the
circles.](artwork/fig-5.png){width=15cm}

## 5.3 Constant ratios and untested casts

Between 207 and 241 MPa the ratios $k$ and $y$ of 33 pairs of tests show no change beyond the
scatter of repeated tests (T2). T6 compares creep rates relative to cast 796. The plan named long
tests at 69 to 117 MPa, but only at 69 MPa were cast 796 and another cast tested at the same stress.
There the ratios are {{9.long_544}} for cast 544, {{9.long_807}} for cast 807 and {{9.long_845}} for
cast 845, against {{9.short_544}}, {{9.short_807}} and {{9.short_845}} at the higher stresses. The
differences lie within the scatter of repeated tests.

In a comparison added after the evaluation, the creep rates of all {{9.long_count}} long tests at 69
to 117 MPa were divided by the mean law times the ratio of the same cast at 207 and 241 MPa. Of
these, {{9.long_inside}} lie within the 95 % limits of repeated tests. The two at 110 MPa lie below
them: cast 807 crept {{9.slow_807}} times and cast 845 {{9.slow_845}} times more slowly than
expected ($t$ = {{9.t_807}} and {{9.t_845}}). For independent tests, two or more outside have a
probability of {{9.long_chance}} %. A further test, on cast 796 at {{9.lowest_stress}} MPa, crept
about {{9.lowest_times}} times faster than expected. The mean law or the constant ratio may be what
fails.

In T3 each cast in turn was treated as the untested one, with its scatter factor at 207 MPa and
those of the other casts at 241 MPa. The number of casts above each rank did not exceed the 95 %
limit for the probability of Theorem 4. This examines whether scatter factors measured at different
stresses are exchangeable, and not the theorem.

## 5.4 Pressurised tubes

The comparison with pressurised tubes fails (T4). Two of 10 tubes, with factors of
{{9.tubes_above_low}} and {{9.tubes_above_high}}, exceed the highest factor of the 78 bars of the
other casts, {{9.bars_highest}} (Fig. 5b). The bars of the same cast have factors of only
{{9.own_bars_low}} to {{9.own_bars_high}}. If all 88 tests were exchangeable, at least one tube
would exceed all bars with a probability of at most {{9.tubes_chance}} %, and at least two with a
probability of at most {{9.two_tubes}} %. All tubes are of one cast, however, and are not
independent results, and the comparison concerns single specimens and not the cast averages of
Section 4.5. It indicates a difference between tubes and bars and does not prove it.

The product form would explain it, or an effect of the stress state that the von Mises stress does
not describe. For the second there is an indication, noticed after the evaluation. Two pairs of
tubes have the hoop and the axial stress exchanged and thus the same von Mises stress. Those with
the higher hoop stress had shorter lives, by factors of {{9.turned_low}} and {{9.turned_high}}. The
factors of the seven tubes whose hoop stress is at least the axial stress are {{9.hoop_low}} to
{{9.hoop_high}}, and those of the others {{9.axial_low}} to {{9.axial_high}}. This is a hypothesis
from few tests.{>>This observation is not in the technical paper. Do you know of other data on Type
304 or 316 tubes that show whether the hoop direction is weaker? It would decide what Section 6.1
can say about tubes.<<}

## 5.5 Holds at constant strain

For strain cycles with a hold, the creep damage per cycle was taken from the reduction in the number
of cycles to failure (T5). The {{9.holds}} ratios between cast 796 and another cast agree with the
limits of Theorem 2(a) if the scatter of the tests is included, but only {{9.holds_within}} lie
between the limits themselves, and the others lie above. For cast 807, which has the shortest lives
of the five casts compared, the ratio at holds of 60 min is {{9.hold_807}}, whereas the lives would
give {{9.hold_807_life}} and the ductilities {{9.hold_807_ductility}}. The direction is that of the
ductilities, but the magnitude is not predicted. The specimens yield, and the stress is restored in
every cycle, so that the conditions of the theorem are not met and the comparison is not evidence
for it.

# 6. Discussion

## 6.1 Implications for assessment

The information available on the casts determines which result can be used (Table 4). The
recommendations rest on a model and do not propose a change of an assessment procedure.

: **Table 4.** Use of the results in an assessment under the assumptions A1 to A5. For a component
that yields, A4y takes the place of A4.

| Available information | Procedure | Status |
|:------------------------|:------------------------------------|:------------------------------------|
| Life and creep rate of $N$ casts from the same tests | Damage of the reference material times the highest scatter factor | Exceeded with a probability, before the tests, of at most $1/(N + 1)$ by one further, exchangeable cast: in one component fixed beforehand, or in several if the reference material is fixed before the tests (Theorem 4). Covers cast averages, not single specimens |
| The same, scatter of the damage required | Eq. ({{9.ref:cast}}) for each tested cast | Exact for the model. The result is that of the tested casts and not of the population |
| Casts that differ in yield stress, and a component that yields | Analysis at the yield stress of each cast | Not covered by Theorem 4. The scatter can be higher or lower than for one yield stress (Table 2) |
| Probabilities below $1/(N + 1)$ | Fitted distribution | Rests on the assumed form of the distribution |

**Scatter of data and scatter of damage.** For the casts and components computed with one yield
stress, the scatter of the rupture life overestimates that of the damage where stress relaxes. A 5 %
rupture curve then does not give the damage that 5 % of the casts exceed.

**Creep rate and rupture life.** These should not be sampled independently (Section 3.2). Test
programmes should report both values and the yield stress for each cast.

**Tested casts.** Exchangeable casts have the same specification, product form and heat treatment,
and scatter factors obtained in the same way. Factors from bars cannot be assumed to cover tubes
(Section 5.4).{>>Your experience decides how this section reads, because an assessor will act on it.
A co-author who performs probabilistic assessments would strengthen it.<<}

## 6.2 Limitations

Tests support the constant ratios of A1 between 207 and 241 MPa, and for the creep rate of three
casts at 69 MPa. Two tests at 110 MPa and one at {{9.lowest_stress}} MPa disagree with these ratios
or with the mean creep law (Section 5.3). If casts differ in their stress exponents or in primary
creep, or if the loads vary with time, the theorems do not apply. The technical papers give a bound
that uses a scatter band of creep laws instead [@cakstins2026i; @companion-d-band-theory].

The ductility is the product of life and minimum creep rate. For the measured elongation the
compensation between life and ductility, on which the lower scatter in components rests, is weaker
(Section 2.1). For a creep strain that grows with the square root of time, the 83 single tests give
a standard deviation of the logarithm of the damage of {{9.half_ductility}} with the product and of
{{9.half_elongation}} with the elongation as the ductility, against {{9.sd_life_tests}} for that of
the life. Tests at 207 and 241 MPa do not establish either value at the lower stresses of service.
Effects of stress triaxiality and of a strain rate dependence that differs between casts are not
covered.

The calculations with yielding assume a perfectly plastic material. Since creep properties and
tensile strength of this steel are correlated [@sikka1977], yield stresses proportional to the creep
strengths may be closer to the steel than unrelated ones, but this was not tested. For Table 2 the
damage of the plate was interpolated between the loads analysed, which in the tube changes the
standard deviations by at most {{9.read_error}} %.

The data are for one steel at one temperature. The mean laws were fitted to them, so that Theorem 4
covers one component and not several together.

## 6.3 Application to other steels

An application to Type 316H steel requires paired values of life and minimum creep rate for each
cast. With the Monkman–Grant exponent of 0.56 to 0.62 reported for six batches of a similar
composition [@evans2024], a single strength would give the least scatter at a weight of life of
approximately 0.4, instead of {{9.kappa_zero}}. The most direct test of the model would be creep
tests and relaxation tests from one start stress on the same casts. For a single strength of each
cast, a lower scatter of the damage is predicted in relaxation.

# 7. Conclusions

The conclusions rest on the assumptions of Section 2.2: steady loads and temperatures, constant
ratios of life and ductility between casts, damage by ductility exhaustion, a mean damage rate that
does not increase with time, and either no yielding or one yield stress for all casts.

1.  One solution for a reference material gives the damage of every cast. The damage of two casts
    differs by a factor between the inverse ratio of their lives and the inverse ratio of their
    ductilities. The variance of the logarithm of the damage is at most the sum of those of life and
    ductility. This limit does not show by itself that the scatter is lower in a component than in
    the creep test. If creep rate and rupture life are sampled independently, it is never lower.

2.  The damage of one further, exchangeable cast exceeds that of the reference material times the
    highest scatter factor of $N$ tested casts with a probability of at most $1/(N + 1)$. This holds
    for one component that is fixed beforehand, also with a reference material fitted to the tested
    casts, and for any number of components if the reference material is fixed before the tests. No
    distribution is assumed. The probability refers to drawing all $N + 1$ casts together. For 19
    casts it is 5 %, whereas the share of the population above their highest factor is only known to
    be below {{9.share_confidence}} % with a confidence of 95 %. The limit covers averages of casts
    and not single specimens.

3.  For 18 casts of Type 304 steel at 593 °C with one yield stress, the computed standard deviation
    of the logarithm of the damage at the redistribution time and 0.7 times the limit load is lower
    than that of the rupture life by factors of {{9.red_tube_yield}} near the bore of a tube and
    {{9.red_plate_yield}} at a hole in a plate. Without yielding they are {{9.red_tube_one}} and
    {{9.red_plate_one}}, which applies up to {{9.first_bore}} and {{9.first_plate}} times the limit
    load, and the reduction under a primary load diminishes as the steady state is approached.

4.  The effect of yielding on this reduction depends on the yield stresses of the casts, which are
    not known. At the redistribution time and 0.7 times the limit load, the computed reduction is
    about the same as without yielding if they are proportional to the creep strengths. If they are
    unrelated, it is on average smaller than for one yield stress, and the damage of a cast can
    exceed the product of its scatter factor and the damage of the reference material.

5.  Of six comparisons with published tests, three show no disagreement, two of them with limited
    power. The agreement of the single strength was known beforehand, and that for holds at constant
    strain is weak. One fails: of ten pressurised tubes, two exceed the highest factor of single
    bars of other casts, {{9.bars_highest}}, and five the factor {{9.factor_all}} of the cast
    averages. The tested specimens have to represent the product form and the stress state of the
    component. In an added comparison, two of {{9.long_count}} long tests crept {{9.slow_807}} and
    {{9.slow_845}} times more slowly than the mean law and the constant ratios predict.
