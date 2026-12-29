---
title: Conservative choice of creep law for a relaxation dwell with elastic follow-up
subtitle: "Draft manuscript for the International Journal of Pressure Vessels and Piping"
---

# Abstract

Type 316H steel boiler components of advanced gas-cooled reactors experience dwells with stress
relaxation by creep. Creep rates scatter, and it is not evident which end of the scatter band is
conservative for creep damage, because a higher creep rate adds creep strain but relaxes the stress
and can raise the ductility. For one material point under Norton creep with elastic follow-up, no
primary load and scatter of the creep coefficient only, this is proved to depend on the ductility
model. The highest creep rate gives the greatest damage if the ductility depends on stress only, and
the lowest if the damage rate depends on stress only and does not decrease with it, as in
time-fraction rules. For a power-law ductility without shelves that increases with strain rate, less
than in proportion, and does not increase with stress, neither end is conservative in every case.
With primary creep the same order was computed for one dwell. In 27 dwells with ductility shelves
the greatest damage in the band exceeded that for the highest creep rate by up to {{excess_z1}} %
for a base curve and {{excess_modified}} % for stress-modified exponents of one cast. No published
test of this effect was identified.{>>The journal's limits for the abstract, the highlights, the
number of words and the number of figures were not checked, because its page does not open for a
program. Please check its guide for authors. This abstract is written for a limit of 200 words.<<}

**Keywords:** creep damage; stress relaxation; elastic follow-up; ductility exhaustion; Type 316H
stainless steel; creep scatter

# Nomenclature

| Symbol | Meaning |
|:----------------|:------------------------------------------------------------|
| $A$, $n$ | coefficient and exponent of Norton creep |
| $A_{\min}$, $A_{\max}$ | lowest and highest creep coefficient of the scatter band |
| $C$, $n_1$, $m_1$ | coefficient of the ductility, and its exponents of strain rate and stress |
| $d_c$, $d_\mathrm{ref}$ | creep damage of the dwell, and reference damage |
| $E$, $\overline{E}$, $\nu$ | Young's modulus, its equivalent for a multiaxial stress state, Poisson's ratio |
| $q$ | $1 + m_1 - n n_1$ |
| $s$ | variable of integration, stress divided by start stress |
| $t$, $T$ | time in the dwell, and its length |
| $x$, $x^*$ | relaxation ratio $\sigma_T/\sigma_0$, and its value at the greatest damage |
| $Z$ | elastic follow-up factor |
| $\dot{\varepsilon}_c$, $\dot{\varepsilon}_\mathrm{ref}$ | creep strain rate, and reference strain rate |
| $\varepsilon_f$, $\varepsilon_L$, $\varepsilon_U$ | creep ductility, and its lower and upper shelf |
| $\kappa$, $\Phi$ | greatest value of the master curve, and the master curve |
| $\sigma$, $\sigma_0$, $\sigma_T$ | stress, and its value at the start and at the end of the dwell |

# 1. Introduction

The upper sections of the boilers of the UK's advanced gas-cooled reactors (AGRs) operate in the
creep range and contain components of Type 316H stainless steel [@bradford2015]. In a creep-fatigue
assessment of such a component to the R5 procedure, each load cycle contains a dwell. The stress at
the assessed point relaxes by creep during the dwell, at a rate that is governed by the elastic
follow-up factor $Z$, and creep damage is calculated by ductility exhaustion [@ainsworth2006]. The
creep law enters this calculation twice. It determines the relaxation of the stress, and it
determines the strain rate at which the ductility is evaluated.

Creep rates are subject to considerable scatter. In one study of Type 316H steel the secondary creep
rates of tests at nearly the same stress differed by a factor of 11 [@wang2016]. A deterministic
assessment has to select one creep law from the scatter band. The upper end of the band gives the
largest creep strain and may therefore appear to be the conservative choice. In a relaxation dwell,
however, a higher creep rate has three effects. It increases the creep strain, it relaxes the stress
sooner, and at a given stress it increases the strain rate, and with it the ductility if this
increases with strain rate. The first effect increases the damage, whereas the second and the third
can reduce it. The end of the scatter band that is conservative for creep damage is consequently not
evident.

Ductility exhaustion with three regimes of strain rate was described by Hales [-@hales1994]. The
ductility has a constant upper shelf at high strain rates and a constant lower shelf at low strain
rates, where cavity growth is constrained. In the transition region between them it increases with
strain rate, and the strain rates of a relaxation dwell often extend over this region [@hales1994].
A form of the ductility that also depends on stress was introduced by Spindler
[-@spindler2006; -@spindler2007]. The relaxation equation with a follow-up factor, and its form with
a primary load, are established [@ainsworth2006; @hughes2019]. According to published guidance, a
larger follow-up factor increases the damage, and neglect of relaxation is conservative
[@ainsworth2006]. Damage by the time-fraction rule is governed by the stress alone [@wen2016]. In
probabilistic assessments of AGR components the scatter is propagated by Monte Carlo analysis
[@holtbradford2012; @bradfordholt2013; @zentuti2020], so that no single creep law has to be
selected. The selection remains necessary in a deterministic assessment.

No published source was identified that states which end of a creep scatter band is conservative in
a relaxation dwell for which type of ductility model. Two of the cases treated below, a ductility
that depends on stress only and the time-fraction rule, follow directly from known results. The case
of a ductility that increases with strain rate, and a bound on the damage that requires no creep
coefficient, were not found in the sources consulted. The R5 and R6 procedures, the R66 materials
data handbook, the RCC-MR code and a later paper on the stress-modified method [@spindlerpayten2011]
were not available for the present work. In particular, the guidance of R5 on the creep law for the
relaxation calculation could not be compared with the results.{>>This paragraph carries the claim of
novelty, and only you can settle it. (1) Ask someone who has R5 Volume 2/3 what it says about the
creep law to use for stress relaxation. If it already gives this advice, the paper becomes a proof
and a measure of known advice, and this paragraph changes. (2) The literature search was made by an
AI model. Make your own, and start with Spindler and Payten (2011), which was not available.<<}

The objective of the present work is to determine which creep law of a scatter band gives the
greatest creep damage in a relaxation dwell. For Norton creep without a primary load, and if only
the creep coefficient scatters, the answer depends on the variables of the ductility model. The
highest creep rate gives the greatest damage if the ductility depends on stress only. The lowest
creep rate gives the greatest damage if the damage rate depends on stress only and does not decrease
with it, as in a time-fraction rule. If the ductility is a power law without shelves that increases
with strain rate, less than in proportion, and does not increase with stress at a given strain rate,
neither end is conservative in every case. The greatest damage is then caused by the creep rate that
relaxes the stress to a fixed fraction of its start value or, if the band does not contain this
rate, by the end of the band that is closest to it.

These results are proved for secondary creep. Primary creep contributes to the relaxation in dwells
of this kind. The bound on the damage and the choice of the creep law are therefore examined with
primary creep by numerical solution in Section 4, and the relaxation model is compared with
published tests in Section 5. The theorems are proved in Lean 4 [@demoura2021] with the library
Mathlib [@mathlib2020]. The proofs in ordinary mathematics and the full conditions of each result
are given in the supplementary material, where the results are numbered with the prefix S.

# 2. Model

## 2.1 Stress relaxation with elastic follow-up

A single material point is considered, which creeps while it is restrained by the surrounding
elastic structure (Fig. 1a). The temperature is constant. Under Norton creep the creep strain rate
at the stress $\sigma$ is $\dot{\varepsilon}_c = A\sigma^n$, with the coefficient $A$ and the
exponent $n$. From its start value $\sigma_0$ the stress relaxes according to the relation
[@ainsworth2006]

{{eq:relax}}

where $t$ is the time in the dwell, $E$ is Young's modulus and $Z$ is the elastic follow-up factor.
The factor represents the strain that the structure transfers to the creeping region as its stress
falls. By Eq. ({{ref:relax}}) the creep strain of the dwell is $Z$ times the stress drop divided by
$E$. The value $Z = 1$ is relaxation at fixed total strain, and in the limit of large $Z$ the stress
remains constant. For $n > 1$ the solution is

{{eq:norton}}

Equation ({{ref:norton}}) is shown in Fig. 1(b) for three follow-up factors. For a multiaxial stress
state the quantities are von Mises equivalents, with the modulus $\overline{E} = 3E/(2(1+\nu))$ in
place of $E$, where $\nu$ is Poisson's ratio [@ainsworth2006]. The formulation of this section is
established, and no novelty is claimed for it.

![**Fig. 1.** Elastic follow-up model and stress relaxation in a dwell. (a) A creeping region
restrained by an elastic structure. (b) Stress relaxation for three follow-up factors $Z$ and Norton
creep with exponent 5, in dimensionless time. Solid: $Z = 1$. Dashed: $Z = 3$. Dash-dotted:
$Z = 10$.](artwork/fig-1.png){width=15cm}

## 2.2 Creep damage

The increment of creep damage is the increment of creep strain divided by the creep ductility
$\varepsilon_f$ at the current strain rate [@hales1994; @ainsworth2006] and, where the ductility
depends on it, at the current stress [@spindler2006]. The damage of a dwell of length $T$ is

{{eq:damage}}

A damage of one denotes exhaustion of the ductility. In the transition region the ductility is taken
as

{{eq:smde}}

with the coefficient $C$ and the exponents $n_1$ of the strain rate and $m_1$ of the stress. For
$m_1 = 0$ the ductility does not depend on stress at a given strain rate. For $m_1 > 0$ it decreases
with stress, which is the stress-modified form [@spindler2006; @spindler2007]. A lower shelf
$\varepsilon_L$ and an upper shelf $\varepsilon_U$ limit the ductility at low and at high strain
rates.

## 2.3 Assumptions

The theoretical results of Section 3 rest on four assumptions. A result that does not require all of
them states which ones it uses.

**A1.** Creep follows $\dot{\varepsilon}_c = A\sigma^n$ with one exponent $n > 1$ over the whole
dwell. There is no primary creep. Only the coefficient $A > 0$ differs between casts.

**A2.** The follow-up factor $Z$ is a positive constant, and there is no primary load.

**A3.** The ductility is Eq. ({{ref:smde}}) without shelves, with $C > 0$ and with the same $C$,
$n_1$ and $m_1$ for every cast.

**A4.** The analysis is for one material point, one dwell of length $T > 0$ and one temperature,
from a given start stress $\sigma_0 > 0$. The stress components relax in proportion, so that a
multiaxial ductility factor is a constant. It is included in $C$, and in the shelves where there are
any.

Assumptions A1 and A3 determine the scope of the results. Assumption A1 permits a solution in closed
form, but it is a simplification in two respects. Published creep exponents vary with stress: for
the average creep rate of Type 316H steel at 550 °C, values of 2.3 below and 7.5 above 1.035 times
the proof stress have been reported [@quintero2016, Table 2]. In addition, primary creep contributes
to the measured relaxation (Section 5). The effect of primary creep is examined numerically in
Section 4.

Assumption A3 assigns the scatter to the creep coefficient alone. Material properties do not scatter
independently, and casts with high creep strains tend to have high ductility
[@webster1994, Section 8.1.7]. Such a dependence is not included, and its effect on the results of
Section 3 was not determined. The assumption also states that the ductility is a function of strain
rate, with one coefficient $C$ for casts of low and high creep rate. This part of A3 decides which
case of the results in Section 3.3 applies, and under Norton creep it cannot be verified by tests on
one cast. The absence of shelves is less restrictive, because the damage bound and the effect of the
follow-up factor are also given for a ductility with shelves.{>>The paper stands or falls with A1
and A3. A referee will ask why they are reasonable for this steel. Please add your own engineering
judgement here.<<}

## 2.4 Types of ductility model

In their power-law form without shelves, the three types of ductility model in use are cases of Eq.
({{ref:smde}}) and differ in the exponent $n_1$ (Table 1). For $n_1 = 0$ the ductility depends on
stress only and, if also $m_1 = 0$, it is constant, as on a shelf. For $0 < n_1 < 1$ it increases
with strain rate, but less than in proportion, as in the transition region. For $n_1 = 1$ the strain
rate cancels from the damage rate, which becomes $\sigma^{m_1}/C$. This is the time-fraction rule
with the rupture time $C\sigma^{-m_1}$. Equation ({{ref:damage}}) with Eq. ({{ref:smde}}) therefore
covers all three types in this form.

: **Table 1.** Ductility models as cases of Eq. ({{ref:smde}}), and the creep rate that gives the
greatest damage in a dwell under A1 to A4 (Corollary 4).

| Model | $n_1$ | $m_1$ | Greatest damage from |
|:------------------------------|:--------|:--------|:------------------------------|
| Ductility depends on stress only | 0 | any | the highest creep rate |
| Ductility increases with strain rate, less than in proportion (transition region) | between 0 and 1 | 0 or more | the highest creep rate, the lowest, or one between them: Corollary 4(c) |
| Time fraction, rupture time $C\sigma^{-m_1}$ | 1 | 0 or more | the lowest creep rate |

## 2.5 Formal proof and use of artificial intelligence

The results of Section 3 are stated and proved in Lean 4. In this proof assistant a statement and
its proof are written in a formal language, and a small, fixed program, the kernel, checks every
step. The check establishes that each result follows from the assumptions. It does not establish
that the assumptions describe the steel. All statements compile without unproved steps and depend
only on the three standard axioms of Lean.

Claude, an AI model made by Anthropic, was used in the research under the direction of the author.
It wrote the Lean definitions, statements and proofs, the proofs in ordinary mathematics in the
supplementary material and the computer code, performed the computer algebra and the numerical
study, and searched and read the literature. The Lean kernel is not an AI system, and its check can
be repeated by any reader. The proofs in ordinary mathematics are an account for the reader and were
not themselves machine-checked. The versions of the software are listed in the supplementary
material.{>>Elsevier asks that AI used in the research itself is described so that it can be
repeated: the name of the tool, its version and its maker. Please add the versions of Claude that
you used. Your account shows them.<<}

# 3. Theoretical results

## 3.1 Master curve

The damage of a dwell is expressed with two reference quantities,

{{eq:ref}}

The reference strain rate is the rate that supplies the strain $Z\sigma_0/E$ uniformly over the
dwell. This strain is the creep strain on complete relaxation of the start stress. The reference
damage is the same strain divided by the ductility at the reference strain rate and the start
stress. Neither quantity contains the creep coefficient. The extent of the relaxation is described
by the relaxation ratio $x = \sigma_T/\sigma_0$, where $\sigma_T$ is the stress at the end of the
dwell. With these quantities

{{eq:master}}

**Theorem 1 (Master curve).** Under A1 to A4 the damage of the dwell is Eq. ({{ref:master}}), with
$q = 1 + m_1 - n n_1$ and the reference quantities of Eq. ({{ref:ref}}).

The creep coefficient, the follow-up factor, the start stress and the dwell length therefore affect
the damage only through the reference damage and the relaxation ratio. For given exponents all
dwells that satisfy A1 to A4 lie on one curve (Fig. 2). If the stress at the end of such a dwell is
known, from a relaxation calculation or a finite element analysis, Eq. ({{ref:master}}) gives the
damage without an integration in time.

For a constant ductility the master curve is $\Phi = 1 - x$. For the ductility of Fig. 2, which
increases with strain rate, it has a maximum. If the stress relaxes little, the creep strain is
small. Extensive relaxation requires a high creep rate, and the strain is then accumulated at a high
ductility. As a verification of the algebra and of the solver, {{norton_points}} computed dwells
with Norton creep agree with the curve to {{norton_gap}} parts in $10^9$. The dwells computed with
primary creep and a ductility with shelves are not covered by the theorem. All of them lie below the
curve in Fig. 2. The proof is that of Theorem S1.

![**Fig. 2.** Master curve of dwell damage for $n = 8.2$, $n_1 = 0.28$ and $m_1 = 0$. Open circles:
computed dwells for Norton creep, covered by Theorem 1. Crosses: computed dwells for the full
creep law with primary creep and a ductility with shelves, not covered. Dashed line: curve for a
ductility that does not depend on strain rate.](artwork/fig-2.png){width=15cm}

## 3.2 Maximum damage and bound independent of the creep coefficient

The maximum of the master curve lies at the relaxation ratio $x^*$ that satisfies

{{eq:root}}

and it bounds the damage of the dwell,

{{eq:kappa}}

**Theorem 2 (Maximum damage).** Let A1 to A4 hold with $0 < n_1 < 1$ and $m_1 \geq 0$. Eq.
({{ref:root}}) has exactly one solution $x^*$ in $(0, 1)$, and it depends only on $n$, $n_1$ and
$m_1$. As the creep coefficient $A$ increases, the damage of the dwell increases strictly until the
stress at the end of the dwell is $x^*\sigma_0$, and decreases strictly beyond. Hence Eq.
({{ref:kappa}}) holds for every $A$, with equality exactly when $\sigma_T = x^*\sigma_0$.

On the conditions of Theorem 2 the most damaging creep rate is the one that relaxes the stress to a
fixed fraction of its start value by the end of the dwell. The fraction does not depend on the start
stress, the dwell length, the follow-up factor or the modulus. For the base exponents $n = 8.2$,
$n_1 = 0.28$ and $m_1 = 0$, which are taken from public data for Type 316H steel (Section 4.1),
$x^* = {{x_star}}$ and $\kappa = {{kappa}}$. The maximum is flat: $\Phi$ is within 10 % of $\kappa$
for relaxation ratios from {{plateau_low}} to {{plateau_high}}. In this range the damage is
therefore insensitive to the creep coefficient. The proof is that of Theorem S2.

For a ductility with shelves the bound takes the following form.

{{eq:bound}}

**Corollary 3 (Bound for a ductility with shelves).** Let A1, A2 and A4 hold, and let the ductility
be Eq. ({{ref:smde}}) between constant shelves $0 < \varepsilon_L \leq \varepsilon_U$, with
$0 < n_1 < 1$, $m_1 \geq 0$ and the same constants for every cast. Then Eq. ({{ref:bound}}) holds
for every creep coefficient $A$, with $d_\mathrm{ref}$ evaluated from Eq. ({{ref:smde}}) without
shelves.

The first term of Eq. ({{ref:bound}}) is the known lower-shelf estimate [@ainsworth2006], evaluated
for complete relaxation of the start stress. The second term was not found in the sources consulted.
The input of the bound consists of the start stress, the strain $Z\sigma_0/E$, the dwell length, the
creep exponent and the ductility curve. Neither a creep coefficient nor a relaxation calculation is
required. The second term is the smaller one for short dwells. For the base ductility curve, $Z = 3$
and a start stress of 300 MPa this is the case for dwells shorter than about {{useful_dwell}} h.
Since the bound covers every creep rate, it is not sharp for a particular one, and it is intended
for screening. Its magnitude is examined in Section 4.2. The proof is that of Corollary S3.

## 3.3 Conservative creep law of a scatter band

**Corollary 4 (Conservative creep law).** Let A1 to A4 hold, and let the creep coefficients of a
band take all values from $A_{\min} > 0$ to $A_{\max} > A_{\min}$.

(a) If $n_1 \leq 0$, and in particular if the ductility depends on stress only ($n_1 = 0$), the
damage does not decrease as $A$ increases. The highest creep rate gives the greatest damage.

(b) If $n_1 \geq 1$ and $n(1 - n_1) + m_1 \geq 0$, and in particular for the time-fraction rule with
rupture time $C\sigma^{-m_1}$ ($n_1 = 1$, $m_1 \geq 0$), the damage does not increase as $A$
increases. The lowest creep rate gives the greatest damage.

(c) If $0 < n_1 < 1$ and $m_1 \geq 0$, the highest creep rate gives the greatest damage exactly when
it leaves $\sigma_T \geq x^*\sigma_0$, and the lowest exactly when it takes
$\sigma_T \leq x^*\sigma_0$. Otherwise the greatest damage is at the creep rate that relaxes the
stress to $x^*\sigma_0$.

Cases (a) and (b) are known or follow directly from known results. If the ductility depends on
stress only, a higher creep rate takes the material further along the same sequence of stresses in
the available time, with the same ductility at each stress, and the damage does not decrease. If the
damage rate depends on stress only and does not decrease with it, a higher creep rate lowers the
stress and therefore cannot increase the damage, which is the property of a stress-based rule
[@wen2016].

In case (c) two effects oppose each other. A higher creep rate extends the sequence of stresses,
which adds damage at the end of the dwell. It also raises the ductility at each stress of the
sequence, which removes damage. The first effect prevails as long as the stress at the end of the
dwell remains above $x^*\sigma_0$, and the second prevails below. This case was not found in the
sources consulted.

On the conditions of case (c) the conservative creep law of a band is identified with one relaxation
calculation. The stress at the end of the dwell is calculated for the highest creep rate of the
band. If it is at or above $x^*\sigma_0$, this creep rate gives the greatest damage. If it is lower,
a lower creep rate gives the greatest damage: the one that relaxes the stress to $x^*\sigma_0$ or,
if every law of the band relaxes the stress further, the lowest of the band. The rule is derived for
Norton creep, no primary load and a ductility without shelves, and it does not carry over to dwells
with primary creep or with shelves (Section 4.3). The proof is that of Corollary S5.

The variation of $x^*$ and $\kappa$ with the exponents is shown in Fig. 3. For $n = 8.2$ and
$m_1 = 0$, $x^*$ is {{x_star_2}} at the base value $n_1 = 0.28$, {{x_star_half}} at $n_1 = 0.5$ and
{{x_star_diffusion}} at $n_1 = 0.88$. The last two values of $n_1$ are based on Hales [-@hales1994]:
experiments indicate approximately one half, and diffusion-controlled cavity growth predicts
$(n - 1)/n$. For the stress-modified ductility of one cast, denoted BQ, with $n_1 = 0.84$ and
$m_1 = 4.3$ [@spindler2006], and the same creep exponent, $x^* = {{x_star_modified}}$. The greatest
damage is then caused by a creep rate that is low enough to leave the stress almost unrelaxed.

![**Fig. 3.** Relaxation ratio at maximum damage $x^*$ (left) and maximum $\kappa$ of the master curve
(right) against the rate exponent $n_1$ of the ductility, for three creep exponents with $m_1 = 0$ and,
dotted, for $n = 8.2$ with $m_1 = 1$. Case (a) of Corollary 4 is the left edge and case (b) the right
edge.](artwork/fig-3.png){width=15cm}

Under Norton creep, tests on one cast cannot determine which case applies. The strain rate is then a
function of the stress, so that a ductility expressed in terms of strain rate can also be expressed
in terms of stress. For one creep coefficient the damage of every dwell depends on $C$, $n_1$ and
$m_1$ only through $q$ and the product $C A^{n_1}$ (Corollary S5(iv)), and ductility models of
different types that agree in these two quantities give the same damage. They differ only if the
creep rate changes at a given stress, either between casts or through primary creep. Case (c) is
therefore a property of a model in which the ductility is assigned to strain rate with one
coefficient for all casts. It is not a finding about the steel.

## 3.4 Effect of the elastic follow-up factor

**Proposition 5 (Follow-up factor).** Let A1, A2 and A4 hold, and let the ductility be Eq.
({{ref:smde}}) with or without constant shelves $0 < \varepsilon_L \leq \varepsilon_U$. (a) If
$n_1 \leq 1 + m_1/n$, the damage of the dwell does not decrease as $Z$ increases. (b) The damage
increases at most in proportion to $Z$.

Part (a) agrees with the published guidance that a larger follow-up factor increases the damage
[@ainsworth2006], and it gives a condition under which this holds. All ductility exponents used in
the present work satisfy the condition. On the conditions of both parts, an overestimate of the
follow-up factor by a factor $r$ overestimates the damage by a factor between 1 and $r$. Part (b)
does not carry over to primary creep. With primary creep restarted at each dwell and no primary
load, the damage increased more than in proportion to $Z$ in {{z_above}} of {{z_cases}} computed
cases, by up to {{z_range}} % between two values of $Z$ (Section 2.5 of the supplementary material).
The proofs are those of Propositions S7 and S8.

Two further results are given in the supplementary material, and each limits a statement made above.
The first concerns a tensile part of the mean stress that is held constant by the surrounding
material while the equivalent stress relaxes. If the ductility has no shelves and a multiaxial
factor that is exponential in the ratio of mean to equivalent stress, the damage under Norton creep
without a primary load then has no bound with respect to the creep coefficient for $n_1 \leq 1$, and
Eq. ({{ref:kappa}}) does not hold (Theorem S6). With a lower shelf on the multiaxial ductility, the
first term of Eq. ({{ref:bound}}) remains valid. The second result concerns a primary load, strain
hardening and a ductility that depends on strain rate in combination. A larger follow-up factor can
then give less damage (Proposition S9).

# 4. Numerical study with primary creep

## 4.1 Material data and method

The theorems of Section 3 do not cover primary creep. In this section the damage bound and the
choice of the creep law are examined with primary creep by numerical solution. The results are
computed and not proved, and they do not constitute an assessment of any component.

The creep law is the RCC-MR law [@rccmr], which contains primary and secondary creep, with the
coefficients tabulated by Coules et al. [-@coules2020; -@coules2022]. The primary constants were
derived from data for Type 316L(N) steel and are valid up to 1 % strain [@wang2016]. Under varying
stress the law is applied with strain hardening: the creep rate is the larger of the secondary rate
and the primary rate at the current creep strain. Primary creep is restarted at the start of each
dwell unless stated otherwise. The material data are for 550 °C and are given in Table 2. The base
ductility curve was read by eye from a public plot [@bradford23]. The scatter band of the creep rate
extends from 0.17 to 6 times the mean, which represents two standard deviations on either side of
it. Stress, creep strain and damage were integrated simultaneously by the LSODA method
[@petzold1983] of SciPy [@virtanen2020] with a relative tolerance of $10^{-10}$.{>>A referee may
object to a curve that was read by eye from a plot. The published fit for cast BQ (Spindler, 2006)
is the alternative for the lead example, and Table 4 has both. Tell me if you want to change it,
because Tables 2 and 3 and Figures 2 and 4 would change with it.<<}

: **Table 2.** Material data. The loading conditions are given with each result.

{{table:material}}

## 4.2 Damage bound

The bound of Eq. ({{ref:bound}}) is compared in Table 3 with the damage computed for the base
ductility curve, $Z = 3$ and a dwell of 1500 h. The bound is {{below_low}} to {{below_high}} % below
the lower-shelf estimate for start stresses from 150 to 400 MPa. Since it covers every creep rate,
it is {{over_low}} to {{over_high}} times the damage computed with the mean creep law. For a known
creep law it is not always the lowest estimate: at 150 and 200 MPa the damage computed with the mean
creep law and without relaxation is lower than the bound.

The bound was also compared with the largest damage found over creep rates from 0.01 to 1000 times
the mean, for dwells from 500 to 10 000 h and follow-up factors from 1 to 10. For the base curve the
start stresses were 150 to 400 MPa, and the creep law was Norton's or contained primary creep, which
was either restarted at each dwell or carried in from earlier dwells. For 21 further ductility
curves the start stresses were 200 to 400 MPa, and primary creep was restarted. The damage did not
exceed the bound in any of the {{cases_once}} cases computed, of which {{norton_cases}} are for
Norton creep. The largest value was {{closest}} times the bound, for the stress-modified ductility
of cast BQ without shelves, and {{closest_base}} for the base curve. For Norton creep this agrees
with Corollary 3. With primary creep it is an observation in the cases computed and not a theorem.

: **Table 3.** Creep damage of one dwell of 1500 h for $Z = 3$, with primary creep. Third column: largest
damage over creep rates from 0.01 to 1000 times the mean. The bound is Eq. ({{ref:bound}}). Last column:
constant stress with the mean creep law.

{{table:bound}}

## 4.3 Conservative creep law with primary creep

The damage of one dwell is shown in Fig. 4 against the creep rate for four ductility models: a
constant ductility, the base curve without its shelves, the stress-modified exponents of cast BQ
with the shelves of the strain-rate fit for the same cast, and the time-fraction rule with a rupture
time inversely proportional to the stress. The start stress is 300 MPa, the follow-up factor is 3
and the dwell is 1500 h. For Norton creep (Fig. 4a) Corollary 4 applies to the three models without
shelves, and the computed maxima agree with it. With primary creep (Fig. 4b) the order of the models
is the same. The greatest damage occurs at the highest creep rate for the constant ductility, at the
lowest for the time-fraction rule, and at an intermediate creep rate for the two ductility models
that increase with strain rate. Only for the stress-modified ductility with primary creep does this
intermediate rate lie within the scatter band.

The position of the maximum does not carry over. The greatest damage occurs at a relaxation ratio
below $x^*$ for the base curve without shelves and with primary creep, and for the stress-modified
ductility with shelves under either creep law. The comparison of the end-of-dwell stress with
$x^*\sigma_0$ is therefore not a valid rule for a creep law with primary creep, nor for a ductility
with shelves.

With primary creep, the choice of the creep law within the scatter band matters for all four models
in this dwell. The greatest damage in the band is that for the highest creep rate for the constant
ductility and that for the lowest for the time-fraction rule. For the stress-modified ductility it
occurs at an intermediate creep rate and exceeds the damage for the highest creep rate of the band
by {{band_excess}} %. For the base curve without shelves the highest creep rate gives the greatest
damage in the band to within 0.1 %, and the lowest creep rate gives {{band_lowest}} % less. Above
the mean creep rate the damage is almost independent of the creep rate: from the mean to 100 times
the mean it remains within {{flat}} % of its maximum.

The magnitude of the effect is measured by the greatest damage in the scatter band divided by the
damage for its highest creep rate. For the base curve with its shelves, start stresses from 150 to
400 MPa and three dwell lengths, the greatest damage exceeded that for the highest creep rate by at
most {{excess_z1}} % for $Z = 1$ and {{excess_z3}} % for $Z = 3$. With the band sampled at seven
creep rates, a rate below the highest one was the most damaging in {{slower_wins}} of these
{{base_cases}} cases. For the stress-modified exponents of cast BQ with shelves the excess was at
most {{excess_modified}} % in the 27 dwells of Table 4. For the base curve the selection of the
highest creep rate thus causes a small error, whereas the error is considerable for a ductility that
depends strongly on stress.

![**Fig. 4.** Damage of one dwell against creep rate for four ductility models, each divided by its largest
value, for a start stress of 300 MPa, $Z = 3$ and 1500 h. (a) Norton creep. Corollary 4 gives the
maxima of the three models without shelves. (b) Creep law with primary creep, computed. Markers: maxima.
Shaded,
between thin lines: creep-rate band of two standard deviations. The curve for $n_1 = 0.28$ is the base curve
without its shelves.](artwork/fig-4.png){width=16cm}

## 4.4 Sensitivity to the ductility constants

The ductility constants used in assessments are not public. Each constant of the base curve was
therefore varied with the others unchanged, and two published fits for cast BQ [@spindler2006] were
included. A selection is given in Table 4, and all 22 variants are given in the supplementary
material. The bound held in every variant. In every variant there were also dwells in which a creep
rate below the highest one gave the greater damage.

The magnitude of the effect depends mainly on the stress exponent $m_1$ of the ductility. The ratio
of the greatest damage in the band to that for the highest creep rate was at most {{ratio_base}} for
the base curve, and it reached {{ratio_m4}} for $m_1 = 4$. The rate exponent $n_1$ had less
influence: for values from 0.1 to 0.85 the ratio did not exceed {{ratio_n085}}. Shelves can reduce
the effect, because the ductility is constant on a shelf and the highest creep rate is then the most
damaging. For the stress-modified fit of cast BQ the ratio was {{ratio_shelved}} with shelves and
{{ratio_bare}} without. The published fit has no shelves, and at low strain rates and 550 °C its
ductility is far below any lower shelf. The value without shelves should therefore not be
interpreted as the magnitude of the effect.

All values of damage depend on the lower shelf of the ductility, which has not been measured at 550
°C (Section 6.2). The relaxation ratio $x^*$ and the maximum $\kappa$ depend on the exponents only.

: **Table 4.** Effect of the ductility constants, with primary creep. Each row covers 27 dwells: 200, 300 and
400 MPa; 500, 1500 and 10 000 h; $Z = 1$, 3 and 10. Damage ÷ bound: largest damage over creep rates from
0.01 to 1000 times the mean, divided by Eq. ({{ref:bound}}). Largest ÷ highest rate: greatest damage in the
scatter band divided by the damage for its highest creep rate. All 22 variants are in the supplementary
material.

{{table:ductility}}

# 5. Comparison with published tests

No experiments were performed for the present work. The relaxation model was compared with {{tests}}
published tests on Type 316H steel, of which {{tests_fixed}} are relaxation tests at fixed strain at
475 to 550 °C [@wang2016] and {{follow_up_tests}} are tests at 550 °C with springs in series and
measured follow-up factors from {{z_low}} to {{z_high}} [@wang2018]. The mean RCC-MR law was used
with the coefficients for each test temperature, with primary creep from zero strain and a Young's
modulus of 160 GPa. One further relaxation test of Wang et al. [-@wang2016], at 600 °C, was omitted
because no coefficients were available for this temperature. No parameter was fitted. The results
are shown in Fig. 5, and the individual values are given in Appendix B of the supplementary
material.

![**Fig. 5.** Stress at the end of the dwell divided by the start stress in published relaxation tests on
Type 316H steel [@wang2016; @wang2018]: computed against measured. Filled: creep law with primary creep.
Open: secondary creep only. No parameter is fitted. Dashed
line: exact agreement.](artwork/fig-5.png){width=11cm}

With primary creep, the computed stress at the end of the dwell is within {{miss}} MPa of the
measured one in {{tests_within}} of the {{tests}} tests. The exception is the test with the lowest
start stress, 125 MPa, for which the difference is {{worst_miss}} MPa and the computed stress drop
is 2.2 times the measured one. The model is therefore not validated at low stress. With secondary
creep only, the computed stress at the end of the dwell is {{high_low}} to {{high_high}} MPa too
high. The Norton model of Section 3 does not predict these tests, and Theorems 1 and 2 describe them
in form only.

The agreement obtained with primary creep has limitations. All the material had been in service. The
material of the {{follow_up_tests}} tests with follow-up had also been aged in the laboratory, and
its loading produced strains of 0.5 to 9.7 %, mostly plastic, which are neglected in the model. The
authors of these tests fitted the RCC-MR law to creep tests on the same material and found that both
of its hardening forms "overestimate the level of stress relaxation for almost all of the tests and
durations" [@wang2018]. The agreement obtained here with a law that was not fitted may therefore be
partly fortuitous.

The measured relaxation ratios lie between {{ratio_low}} and {{ratio_high}}. All are below the value
$x^* = {{x_star_modified}}$ of the stress-modified exponents, and only {{tests_below}} of the
{{tests}} is below the value {{x_star_2}} of the base exponents. This comparison does not show that
the dwells were past their most damaging condition, because $x^*$ has this meaning only for Norton
creep and a ductility without shelves.

No published test was identified that varies the creep rate alone and measures the damage of a
dwell. The main result of the present work is therefore not confirmed by experiment. It could be
tested by relaxation dwells on casts of different creep strength, repeated to failure from the same
start stress and with the same temperature, dwell length and follow-up factor. In the model of
Section 2, a ductility that is a function of stress only gives a damage per dwell that does not
decrease from the casts of low creep rate to those of high creep rate. A ductility that is a
function of strain rate, with one coefficient for all casts, can give a maximum at an intermediate
creep rate. The ductility of each cast would have to be measured separately, because the comparison
requires casts that differ in creep rate and not in the ductility constants.

# 6. Discussion

## 6.1 Implications for assessment

The results have the following implications for the deterministic assessment of a relaxation dwell.
They are derived from a model and are not proposals to change the R5 procedure.

The type of the ductility model should be identified before a creep law is selected from a scatter
band (Table 1). If the ductility depends on stress only, or remains on the same constant shelf
throughout the dwell for every creep law of the band, the highest creep rate is conservative for the
creep damage of the dwell. This holds for a band that is obtained by scaling of one creep law
without strain hardening, with or without a primary load (Proposition S4). If the damage rate
depends on stress only and does not decrease with it, as in a time-fraction rule, the lowest creep
rate is conservative for a creep law without strain hardening and without a primary load (Corollary
S5).

If the ductility increases with strain rate, but less than in proportion, neither end of the band
should be assumed to be conservative. The damage should be calculated for several creep rates over
the band, and the greatest value should be taken. The comparison of the end-of-dwell stress with
$x^*\sigma_0$ can replace this calculation only for Norton creep, no primary load and a power-law
ductility without shelves. In the cases computed with primary creep, the greatest damage in the band
exceeded that for the highest creep rate by at most {{excess_z1}} % for the base ductility curve and
by up to {{excess_modified}} % for the stress-modified exponents of cast BQ with shelves. For a
ductility of the second kind the highest creep rate should therefore not be used without this
calculation.

On the conditions of Corollary 3, the bound of Eq. ({{ref:bound}}) can be used for screening before
a creep coefficient is selected, if the creep exponent is known. With primary creep it was not
exceeded in the cases computed, but it is not proved. A probabilistic assessment in which the creep
rate is sampled [@holtbradford2012; @bradfordholt2013; @zentuti2020] covers the three types of
ductility model without modification.{>>Your experience decides how this section reads, because an
assessor will act on it. A co-author who uses R5 would strengthen it, and could answer the question
on R5 in the introduction.<<}

## 6.2 Limitations

The theoretical results are proved for Norton creep with one exponent. Primary creep contributes to
the relaxation in the published tests, and with primary creep both the bound and the order of the
ductility models are observations in numerical solutions. The order was examined for the single
dwell of Fig. 4.

The case of a ductility that increases with strain rate depends on the assumption that one
coefficient applies to casts of low and high creep rate. The assumption was not verified. If the
ductility is in fact a function of stress only, case (a) of Corollary 4 applies, and the highest
creep rate is conservative on the conditions given in Section 6.1.

The lower shelf of the ductility has not been measured at 550 °C. Creep ductility data for Type 316H
steel at this temperature exist only at very high stress, and the form with three regimes is assumed
there by analogy with 600 to 700 °C [@wen2016]. One estimate is a lower shelf of 0.9 % and an upper
shelf of 13.6 %, for a ductility expressed as a function of stress and defined with an average creep
rate [@quintero2016]. The base curve used here has 2.3 % and 40 %. All values of damage, and the
extent to which the bound improves on the lower-shelf estimate, depend on the lower shelf.

The stress components are assumed to relax in proportion. Triaxial stress states occur below the
surface at stress concentrations and close to welds [@spindler2004]. If a tensile part of the mean
stress does not relax there, the bound of Eq. ({{ref:kappa}}) is lost on the conditions of Theorem
S6, and both the bound and the choice of the creep law require the history of the mean stress.

The analysis is for a single dwell with a given start stress. Cyclic plasticity, the change of the
start stress from cycle to cycle, compressive dwells and fatigue damage are not included. A primary
load in combination with strain hardening is not covered by the theorems of Section 3. For the creep
law of Section 4 and the primary loads computed in the supplementary material, the decrease of the
damage with an increase of the follow-up factor was below 1 %.

## 6.3 Application to other materials and damage rules

The theorems contain no property of Type 316H steel. They apply to any material and temperature for
which A1 to A4 are acceptable, with the exponents of that material. They also concern the comparison
of damage rules. Under A1 to A4 the creep law that is conservative for a ductility of stress only is
at the opposite end of the scatter band from the creep law that is conservative for a time-fraction
rule. A bounding creep law that was selected for one damage rule should therefore not be transferred
to another rule without examination.

# 7. Conclusions

The creep law of a scatter band that gives the greatest creep damage in a relaxation dwell with
elastic follow-up was determined for a single material point. The following conclusions are drawn.

1.  For Norton creep without a primary load, and if only the creep coefficient scatters, the conservative
    end of the scatter band depends on the ductility model. The highest creep rate gives the greatest
    damage if the ductility depends on stress only. The lowest creep rate does if the damage rate depends
    on stress only and does not decrease with it, as in a time-fraction rule.

2.  On the same conditions, neither end is conservative in every case for a power-law ductility without
    shelves that increases with strain rate, less than in proportion, and does not increase with stress at
    a given strain rate. The most damaging creep rate is the one that relaxes the stress to a fixed
    fraction of its start value. The fraction depends on the exponents only and is {{x_star_2}} for the
    base exponents $n = 8.2$, $n_1 = 0.28$ and $m_1 = 0$.

3.  On the conditions of conclusion 2, and also if the power-law ductility is limited by constant shelves,
    the damage of the dwell is bounded before a creep coefficient is selected. With primary creep the
    bound was not exceeded in the cases computed, but it is not proved.

4.  With primary creep the same order of the ductility models was computed for one dwell of 1500 h with a
    start stress of 300 MPa and $Z = 3$. For start stresses of 200 to 400 MPa, dwells of 500 to 10 000 h and
    $Z$ from 1 to 10, the greatest damage in the scatter band exceeded that for the highest creep rate by
    at most {{excess_z1}} % for the base ductility curve and {{excess_modified}} % for the stress-modified
    exponents of cast BQ with shelves.

5.  No published test was identified that varies the creep rate alone and measures the damage of a dwell.
    Relaxation dwells on casts of different creep strength, repeated to failure under equal conditions,
    would test the result.

# Data availability

The proofs, the code, the data and the results are available at
<https://github.com/jcakstins/creep-lean>.{>>Add the commit, or better an archive with a DOI (for
example Zenodo), because a repository can change. The journal also asks for author contributions,
competing interests, funding and thanks. They are not in this draft, because they are facts that
only you know.<<}

# Declaration of generative AI and AI-assisted technologies in the manuscript preparation process

During the preparation of this work the author used Claude (Anthropic) to draft the text, the
figures, the tables and the supplementary material. After using this tool, the author reviewed and
edited the content as needed and takes full responsibility for the content of the published
article.{>>The second sentence is not true yet. It becomes true when you have checked and edited the
text. Elsevier accepts AI as a support with human oversight and asks for this statement directly
before the references. It does not accept sections that were generated without a real intellectual
contribution of the author, so your changes to the argument matter, above all in the introduction,
Section 2.3, Section 6 and the conclusions.<<}

# References
