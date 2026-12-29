---
title: Conservative choice of creep law for a relaxation dwell with elastic follow-up
subtitle: "Working outline. Target journal: International Journal of Pressure Vessels and Piping"
---

> **How to use this document.** Shaded boxes are notes. Each says what one paragraph has to do, on
> which evidence, and how long it is. Write the paragraph in your own words where it says "to be
> written", then delete the box. What is not shaded can stay: equations, formal statements,
> captions and tables. Do not change the conditions in a formal statement. They are what was
> proved. Work in a copy named `manuscript.docx`, because the build replaces this file.
>
> The target is {{words}} words. S before a number means the supplementary material.

# Before writing

> **Decisions and reading that only the author can do**
>
> **1. R5, Volume 2/3.** Ask someone with access what it says about the creep law to use for stress
> relaxation. If it already says that the conservative end depends on the ductility model, the paper
> becomes a proof and a measure of known advice, and the introduction changes. Do this first.
>
> **2. Literature.** The searches so far were made by an AI model. "Not found in the literature" needs
> your own search. Start with Spindler and Payten (2011), which was not available.
>
> **3. Sources left out.** The technical paper cites three sources that were not read: Hales (1983),
> Ainsworth (1977, second paper) and Frederick and Armstrong (1966). The argument here does not need
> them. Read them before you add them.
>
> **4. Lead example.** The base ductility curve was read by eye from a public plot. A referee may
> object. The published fit for cast BQ [@spindler2006] is the alternative, and Table 4 has both.
>
> **5. Co-author.** A person who uses R5 would answer the first question and strengthen Section 6.
>
> **6. Guide for authors.** The limits on words, abstract, highlights and figures were not verified,
> because the journal's page does not open for a program. Check them.

# Abstract

> **¶ 0.1 (at most 200 words, no equations).** Write it last. One sentence each for:
> the component and the problem (Type 316H, dwell, creep rates that scatter); the question (which end
> of the scatter band is conservative); the method (proof for Norton creep, numerical solutions for
> the law with primary creep, published relaxation tests); the main result; one number with its
> case; the limit.
>
> Main result with its conditions: Norton creep, no primary load, only the creep coefficient
> scatters. The conservative end is the highest creep rate if the ductility depends on stress only,
> the lowest for a damage rate that depends on stress only and does not decrease with it (time fraction),
> and neither in general if the ductility increases with strain rate, but less than in proportion.
>
> Leave out: Lean, the name of the theorem, "any result may already be known" (item 2 above settles
> it).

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

> **¶ 1.1 Setting (120 words).** Type 316H boiler components of the advanced gas-cooled reactors work
> in the creep range [@bradford2015]. In a creep-fatigue assessment each cycle has a dwell. The stress
> relaxes at a rate set by the elastic follow-up factor $Z$, and damage is counted by ductility
> exhaustion [@ainsworth2006]. You know this field from your thesis: say why it matters in practice.

> **¶ 1.2 Problem (130 words).** Creep rates scatter: a factor of 11 in secondary rate at nearly the
> same stress in one study [@wang2016]. A higher creep rate does three things at once: it adds
> creep strain, it lowers the stress sooner, and it raises the ductility if that increases with
> strain rate. The first adds damage and the other two can remove it. So the conservative end of the
> band is not obvious. This is the paragraph that makes the reader stay.

> **¶ 1.3 What is known (220 words).** Ductility exhaustion with three regimes of strain rate [@hales1994].
> The stress-modified ductility [@spindler2006; @spindler2007]. The relaxation equation with follow-up,
> and with a primary load [@ainsworth2006; @hughes2019]. Guidance that a larger $Z$ gives more
> damage [@ainsworth2006]. Time-fraction damage depends on stress alone [@wen2016].
> Probabilistic assessments sample the creep rate and so avoid the choice [@holtbradford2012;
> @bradfordholt2013, both in this journal; @zentuti2020].

> **¶ 1.4 Gap (80 words).** No source found says which end is conservative for which ductility model.
> Two of the three cases follow at once from known facts, and the paper should say so. The case of a
> ductility that increases with strain rate, and the bound that needs no creep coefficient, were not
> found. *Depends on items 1 and 2 above.*

> **¶ 1.5 Aim and answer (170 words).** State the answer here, not only at the end. Then say plainly
> what a referee will ask: the proofs are for secondary (Norton) creep. Primary creep matters in
> these dwells, so Section 4 repeats the bound and the choice of creep law with it, by numerical
> solution, and Section 5 compares the relaxation with published tests.

> **¶ 1.6 Verification (80 words).** The results are proved in Lean 4 [@demoura2021] with
> Mathlib [@mathlib2020]: a program checks every step of each proof. It does not check that the model
> describes the steel. The proofs are also given in ordinary mathematics in the supplementary
> material. Link to the repository. One paragraph is enough for this journal.

# 2. Model

> **¶ 2.1 Relaxation (170 words).** One material point, restrained by an elastic structure (Fig. 1).
> The creep strain rate is $\dot{\varepsilon}_c = A\sigma^n$ and the stress follows
> Eq. ({{ref:relax}}). Explain $Z$: the creep strain of the dwell is $Z$ times the stress drop divided
> by $E$. $Z = 1$ is fixed strain, and a large $Z$ approaches constant stress. The solution for Norton
> creep is Eq. ({{ref:norton}}). For a multiaxial state use von Mises equivalents and
> $\overline{E} = 3E/(2(1+\nu))$ in place of $E$ [@ainsworth2006]. None of this is new: cite it.

{{eq:relax}}

{{eq:norton}}

![**Fig. 1.** Elastic follow-up model and stress relaxation in a dwell. (a) A creeping region
restrained by an elastic structure. (b) Stress relaxation for three follow-up factors $Z$ and Norton
creep with exponent 5, in dimensionless time.](artwork/fig-1.png){width=15cm}

> **¶ 2.2 Damage (170 words).** Each increment of creep strain is divided by the ductility at the
> current strain rate and stress, Eq. ({{ref:damage}}) [@hales1994; @ainsworth2006]. Describe the
> ductility: constant at low rates (lower shelf $\varepsilon_L$), constant at high rates (upper shelf
> $\varepsilon_U$), and rising in between, Eq. ({{ref:smde}}). Damage $d_c = 1$ is failure.

{{eq:damage}}

{{eq:smde}}

> **¶ 2.3 Assumptions (100 words around the list).** Stated once, here, and called A1 to A4 from now
> on. This is what lets the other sections be short.

**A1.** Creep follows $\dot{\varepsilon}_c = A\sigma^n$ with one exponent $n > 1$ over the whole dwell.
There is no primary creep. Only the coefficient $A > 0$ differs between casts.

**A2.** The follow-up factor $Z$ is a positive constant, and there is no primary load.

**A3.** The ductility is Eq. ({{ref:smde}}) without shelves, with $C > 0$ and with the same $C$, $n_1$ and
$m_1$ for every cast.

**A4.** The analysis is for one material point, one dwell of length $T > 0$ and one temperature, from a
given start stress $\sigma_0 > 0$. The stress components relax in proportion, so that a multiaxial
ductility factor is a constant. It is included in $C$, and in the shelves where there are any.

> **¶ 2.4 Three ductility models (160 words).** Table 1. Explain that the exponent $n_1$ sorts the models
> in use. A ductility that depends on stress only has $n_1 = 0$. The time-fraction rule is
> the same equation with $n_1 = 1$. Ductility exhaustion in the transition region lies between them.
> The reader now sees that one equation covers all three.

: **Table 1.** Ductility models as cases of Eq. ({{ref:smde}}), and the creep rate that gives the
greatest damage in a dwell under A1 to A4 (Corollary 4).

| Model | $n_1$ | $m_1$ | Greatest damage from |
|:------------------------------|:--------|:--------|:------------------------------|
| Ductility depends on stress only | 0 | any | the highest creep rate |
| Ductility increases with strain rate, less than in proportion (transition region) | between 0 and 1 | 0 or more | the highest creep rate, the lowest, or one between them: Corollary 4(c) |
| Time fraction, rupture time $C\sigma^{-m_1}$ | 1 | 0 or more | the lowest creep rate |

> **¶ 2.5 Judgement on A1 and A3 (300 words).** The paper stands or falls with these two. Say why each is
> reasonable and where it is not. A1: published exponents change with stress, and measured relaxation
> has primary creep in it (Section 5). A3: material properties do not scatter independently, and casts
> with high creep strain tend to have high ductility [@webster1994, Section 8.1.7].
> This is engineering judgement and has to be yours.

# 3. Results

## 3.1 Master curve

> **¶ 3.1 (120 words).** Introduce the two reference quantities of Eq. ({{ref:ref}}) in words. The reference
> strain rate spreads the strain $Z\sigma_0/E$ evenly over the dwell. The reference damage is that
> strain divided by the ductility at that rate and at the start stress. Neither contains the creep
> coefficient. That is the point. Define the relaxation ratio $x = \sigma_T/\sigma_0$, with $\sigma_T$
> the stress at the end of the dwell.

{{eq:ref}}

{{eq:master}}

**Theorem 1 (Master curve).** Under A1 to A4 the damage of the dwell is Eq. ({{ref:master}}), with
$q = 1 + m_1 - n n_1$ and the reference quantities of Eq. ({{ref:ref}}).

> **¶ 3.2 Meaning (200 words).** Under A1 to A4 the damage of every dwell is one curve of one variable (Fig. 2). If the end
> stress is known, from a relaxation calculation or a finite element analysis, the damage follows
> without integration in time. Why the curve has a maximum: with little relaxation there is little
> creep strain, and with much relaxation the strain came at a high rate and so at a high ductility.
> Check of the algebra: {{norton_points}} computed dwells agree with the curve to {{norton_gap}} parts in
> $10^9$. Proof: Theorem S1.

![**Fig. 2.** Master curve of dwell damage for $n = 8.2$, $n_1 = 0.28$ and $m_1 = 0$. Open circles:
computed dwells for Norton creep, covered by Theorem 1. Grey points: computed dwells for the full
creep law with primary creep and a ductility with shelves, not covered. Dashed line: curve for a
ductility that does not depend on strain rate.](artwork/fig-2.png){width=15cm}

## 3.2 Maximum damage and a bound without a creep coefficient

{{eq:root}}

{{eq:kappa}}

**Theorem 2 (Maximum damage).** Let A1 to A4 hold with $0 < n_1 < 1$ and $m_1 \geq 0$.
Eq. ({{ref:root}}) has exactly one solution $x^*$ in $(0, 1)$, and it depends only on $n$, $n_1$ and
$m_1$. As the creep coefficient $A$ increases, the damage of the dwell increases strictly until the
stress at the end of the dwell is $x^*\sigma_0$, and decreases strictly beyond. Hence
Eq. ({{ref:kappa}}) holds for every $A$, with equality exactly when $\sigma_T = x^*\sigma_0$.

> **¶ 3.3 Meaning (200 words).** The worst creep rate is the one that relaxes the stress to a fixed fraction
> of its start value. The fraction does not depend on the stress level, the dwell length, $Z$ or $E$.
> For the base exponents $x^* = {{x_star}}$ and $\kappa = {{kappa}}$. The maximum is flat: within 10 %
> for $x$ from {{plateau_low}} to {{plateau_high}}. So the exact creep rate matters little near
> the worst case, which is good news for an assessor. Proof: Theorem S2.

{{eq:bound}}

**Corollary 3 (Bound for a ductility with shelves).** Let A1, A2 and A4 hold, and let the ductility be
Eq. ({{ref:smde}}) between constant shelves $0 < \varepsilon_L \leq \varepsilon_U$, with $0 < n_1 < 1$,
$m_1 \geq 0$ and the same constants for every cast. Then Eq. ({{ref:bound}}) holds for every creep coefficient $A$, with $d_\mathrm{ref}$
evaluated from Eq. ({{ref:smde}}) without shelves.

> **¶ 3.4 Use of the bound (180 words).** What goes in: start stress, $Z\sigma_0/E$, dwell length, creep
> exponent, ductility curve. What does not: a creep coefficient or a relaxation calculation. The first
> term is the known lower-shelf estimate for full relaxation, and the second is new here. The second
> is the smaller one for short dwells: below about {{useful_dwell}} h at 300 MPa with $Z = 3$ and the
> base curve. Say honestly that it is a screening bound and not a sharp one (Table 3).

## 3.3 Conservative creep law of a scatter band

**Corollary 4 (Conservative creep law).** Let A1 to A4 hold, and let the creep coefficients of a band take all
values from $A_{\min} > 0$ to $A_{\max} > A_{\min}$.

(a) If $n_1 \leq 0$, and in particular if the ductility depends on stress only ($n_1 = 0$), the damage
does not decrease as $A$ increases. The highest creep rate gives the greatest damage.

(b) If $n_1 \geq 1$ and $n(1 - n_1) + m_1 \geq 0$, and in particular for the time-fraction rule with rupture
time $C\sigma^{-m_1}$ ($n_1 = 1$, $m_1 \geq 0$), the damage does not increase as $A$ increases. The lowest
creep rate gives the greatest damage.

(c) If $0 < n_1 < 1$ and $m_1 \geq 0$, the highest creep rate gives the greatest damage exactly when it
leaves $\sigma_T \geq x^*\sigma_0$, and the lowest exactly when it takes $\sigma_T \leq x^*\sigma_0$. Otherwise
the greatest damage is at the creep rate that relaxes the stress to $x^*\sigma_0$.

> **¶ 3.5 Main result (300 words).** The heart of the paper. (a) and (b) are known or follow at once: say so.
> (c) is the new one. Give the physical reason for each in one sentence. Then the rule for (c):
> calculate the relaxation with the highest creep rate of the band and look at the end stress. If it is
> at or above $x^*\sigma_0$, that law is conservative. If not, a slower one is. Proof: Corollary S5.

> **¶ 3.6 How $x^*$ depends on the exponents (170 words).** Fig. 3. For $n = 8.2$ and $m_1 = 0$ it is
> {{x_star_2}} at $n_1 = 0.28$, {{x_star_half}} at $n_1 = 0.5$ (experiment [@hales1994]) and {{x_star_diffusion}}
> at $n_1 = 0.88$ (diffusion-controlled growth [@hales1994]). For the stress-modified exponents of cast BQ
> it is {{x_star_modified}}: almost any relaxation is then past the worst case.

![**Fig. 3.** Relaxation ratio at maximum damage $x^*$ (left) and maximum $\kappa$ of the master curve
(right) against the rate exponent $n_1$ of the ductility, for three creep exponents with $m_1 = 0$ and,
dashed, for $n = 8.2$ with $m_1 = 1$. Case (a) of Corollary 4 is the left edge and case (b) the right
edge.](artwork/fig-3.png){width=15cm}

> **¶ 3.7 One cast cannot decide (170 words).** Under Norton creep the strain rate is a function of stress.
> A ductility written against strain rate can then be written against stress, and tests on one cast fit
> both. The models differ only when the creep rate changes at a given stress, that is between casts.
> So case (c) is a property of the model and not a finding about the steel. Proof: Corollary S5(iv).

## 3.4 Elastic follow-up factor

**Proposition 5 (Follow-up factor).** Let A1, A2 and A4 hold, and let the ductility be Eq. ({{ref:smde}}) with
or without constant shelves $0 < \varepsilon_L \leq \varepsilon_U$. (a) If $n_1 \leq 1 + m_1/n$, the damage of the dwell does not decrease
as $Z$ increases. (b) The damage increases at most in proportion to $Z$.

> **¶ 3.8 Meaning (160 words).** For Norton creep without a primary load, an overestimate of $Z$ by a
> factor $r$ gives a damage that is between 1 and $r$ times too high, if the condition in (a) holds. All
> exponents used here satisfy it. This is the published guidance [@ainsworth2006] with its condition and
> with a limit on how much it costs. Say that (b) does not carry over to primary creep: with primary
> creep restarted at each dwell the damage increased more than in proportion to $Z$ in {{z_above}} of
> {{z_cases}} computed cases, by up to {{z_range}} % between two values of $Z$ (Section 2.5 of the
> supplementary material). Proofs: Propositions S7 and S8.

> **¶ 3.9 What is left out (100 words).** Two further results are in the supplementary material, and each limits
> a statement above. If a tensile part of the mean stress is held constant while the equivalent stress
> relaxes, the ductility has an exponential multiaxial factor and there are no shelves, Eq. ({{ref:kappa}}) no longer holds and the damage has no such
> bound (Theorem S6). With a lower shelf on the multiaxial ductility, the first term of
> Eq. ({{ref:bound}}) remains. With strain hardening, a primary load and a rate-dependent ductility
> together, a larger $Z$ can give less damage (Proposition S9).

# 4. Numerical study with primary creep

> **¶ 4.1 Purpose, data and method (270 words).** A1 excludes primary creep. This section puts it back. The
> creep law is the RCC-MR law with primary and secondary creep under strain hardening. Primary creep
> restarts at each dwell. Data in Table 2. Stress, strain and damage are integrated together with LSODA
> (relative tolerance $10^{-10}$). Say clearly that everything here is computed and not proved, and that
> the values are public data and not assessment data.

: **Table 2.** Material data. The loading conditions are given with each result.

{{table:material}}

> **¶ 4.2 Bound (270 words).** Table 3. For the base curve, $Z = 3$ and 1500 h the bound is {{below_low}} to
> {{below_high}} % below the lower-shelf estimate, and {{over_low}} to {{over_high}} times the damage for the
> mean creep law. Over creep rates from 0.01 to 1000 times the mean, no computed damage exceeded the
> bound in {{cases_once}} cases, {{norton_cases}} of them for Norton creep and the others with primary
> creep, either restarted at each dwell or carried in from earlier dwells. (The technical paper says
> {{cases}}, because it counts {{twice}} dwells of the base curve twice.) The closest was {{closest}} of the bound, for the
> stress-modified ductility without shelves. Write "in the cases computed". It is not a theorem for this
> creep law.

: **Table 3.** Creep damage of one dwell of 1500 h for $Z = 3$, with primary creep. Third column: largest
damage over creep rates from 0.01 to 1000 times the mean. The bound is Eq. ({{ref:bound}}). Last column:
constant stress with the mean creep law.

{{table:bound}}

> **¶ 4.3 Choice of creep law (330 words).** Fig. 4 is the answer to the main objection. Left: Norton creep,
> where Corollary 4 applies to the three models without shelves. Right: the same dwells with primary
> creep. The order of the cases is the same: the worst creep rate is the highest for a constant
> ductility, the lowest for time fraction, and in between for a ductility that increases with strain rate.
>
> Say what does not carry over. With primary creep, or with shelves, the maximum is no longer at
> $x^*\sigma_0$. In this dwell only the stress-modified ductility with primary creep has its maximum
> inside the scatter band, and with primary creep the curve for $n_1 = 0.28$ is nearly flat above the
> mean creep rate.
>
> Then the size of the effect. Over the scatter band the greatest damage exceeds that of the highest
> creep rate by at most {{excess_z1}} % at $Z = 1$ and {{excess_z3}} % at $Z = 3$ for the base curve with
> its shelves, and by {{excess_modified}} % for the stress-modified exponents of cast BQ with shelves. It
> reaches a factor of {{ratio_m4}} for $m_1 = 4$ (Table 4). A slower law was the worst in {{slower_wins}} of
> {{base_cases}} base cases. A referee will respect a paper that says the effect is small where it is.

![**Fig. 4.** Damage of one dwell against creep rate for four ductility models, each divided by its largest
value, for a start stress of 300 MPa, $Z = 3$ and 1500 h. (a) Norton creep. Corollary 4 gives the
maxima of the three models without shelves. (b) Creep law with primary creep, computed. Dots: maxima.
Shaded: creep-rate band of two standard deviations. The curve for $n_1 = 0.28$ is the base curve
without its shelves.](artwork/fig-4.png){width=16cm}

> **¶ 4.4 Sensitivity to the ductility constants (330 words).** Table 4. The constants used in assessments are
> not public, so each one was varied. Two messages. The bound held in every row. The size of the effect
> grows most with the stress exponent $m_1$. Shelves reduce it, because on a shelf case (a) applies. The lower shelf has not been measured at 550 °C. All damage values depend on it. The ratios
> $x^*$ and $\kappa$ do not.

: **Table 4.** Effect of the ductility constants, with primary creep. Each row covers 27 dwells: 200, 300 and
400 MPa; 500, 1500 and 10 000 h; $Z = 1$, 3 and 10. Damage ÷ bound: largest damage over creep rates from
0.01 to 1000 times the mean, divided by Eq. ({{ref:bound}}). Largest ÷ highest rate: greatest damage in the
scatter band divided by the damage for its highest creep rate. All 22 variants are in the supplementary
material.

{{table:ductility}}

# 5. Comparison with published tests

> **¶ 5.1 What was compared (180 words).** {{tests}} published relaxation tests on Type 316H, {{follow_up_tests}} of
> them with measured follow-up factors from {{z_low}} to {{z_high}} [@wang2016; @wang2018]. No parameter was
> fitted. No test was done for this paper.

![**Fig. 5.** Stress at the end of the dwell divided by the start stress in published relaxation tests on
Type 316H steel [@wang2016; @wang2018]: computed against measured. Filled: creep law with primary creep.
Open: secondary creep only. No parameter is fitted. Line: exact
agreement.](artwork/fig-5.png){width=11cm}

> **¶ 5.2 Where the model agrees, and where it does not (270 words).** With primary creep, the end stress of
> {{tests_within}} tests is within {{miss}} MPa of the measured one. The exception is the test at the lowest
> start stress, 125 MPa, with {{worst_miss}} MPa. With secondary creep only, the end stress is {{high_low}} to
> {{high_high}} MPa too high. So the Norton model of Section 3 does not predict these tests, and the paper
> says so. All the material had been in service. That of the {{follow_up_tests}} tests with follow-up was
> also aged in the laboratory, and its loading gave up to 9.7 % strain, which the model leaves out
> [@wang2018].

> **¶ 5.3 What no test shows (250 words).** The measured relaxation ratios run from {{ratio_low}} to
> {{ratio_high}}. Only {{tests_below}} of the {{tests}} is below $x^* = {{x_star_2}}$ of the base exponents, and
> all are below the {{x_star_modified}} of the stress-modified exponents. So the tests are past the $x^*$ of
> one of these models and rarely past that of the other. Do not say that they were past their worst case:
> $x^*$ is the worst case only for Norton creep without shelves. No published test was found that changes
> the creep rate alone and measures the damage of a dwell. The main result is therefore not confirmed by
> experiment. Say what would test it: relaxation dwells at the same stress on
> casts of different creep strength, taken to failure. This is a strong ending for the section and an
> invitation to others.

# 6. Discussion

> **¶ 6.1 Advice for an assessor (330 words).** In the order in which the choices are made. (1) Find which case
> of Table 1 the ductility model belongs to. (2) Only then choose the end of the scatter band. (3) If the
> ductility increases with strain rate, less than in proportion, calculate the damage for several creep
> rates over the band and take the greatest. The comparison of the end stress with $x^*\sigma_0$ replaces
> this only for Norton creep, no primary load and no shelves. (4) Sampling the creep rate, as in a
> probabilistic assessment, covers all three cases. This is advice from a model and not a proposal to
> change R5. Your experience decides how this section reads.

> **¶ 6.2 Limits (330 words).** One paragraph, the important ones first. Primary creep: proved without, computed
> with. Ductility of casts: one $C$ for all is an assumption that decides case (c). Lower shelf not measured
> at 550 °C. A tensile mean stress that does not relax (below the surface, at welds) removes the
> bound, except for its lower-shelf term. Primary load with strain hardening. One point, one dwell, no plasticity, no cycle-to-cycle change.

> **¶ 6.3 Wider use (240 words).** Optional. Where else the result matters: other steels with a rate-dependent
> ductility, other codes that use time fraction, and the difference between codes that this could
> explain. Only with sources that you have read.

# 7. Conclusions

> **¶ 7.1 (200 words, four or five points).** Each point must be true when it is read alone, so each names its
> conditions in a few words. Suggested contents:
>
> **1.** The conservative end of a creep scatter band depends on the ductility model: which end for
> which model (Norton creep, no primary load, only the creep coefficient scatters).
>
> **2.** For a power-law ductility without shelves that increases with strain rate, less than in
> proportion, and does not increase with stress, the worst creep rate relaxes the stress to a fixed
> fraction of its start value, {{x_star_2}} for the base exponents (same conditions as 1).
>
> **3.** The damage can be bounded before a creep coefficient is chosen (conditions of Corollary 3).
>
> **4.** With primary creep the same order was found in the dwell of Fig. 4. In the dwells of Table 4 (200 to
> 400 MPa, 500 to 10 000 h, $Z$ from 1 to 10) the greatest damage in the scatter band exceeded that of
> the highest creep rate by at most {{excess_z1}} % for the base curve and {{excess_modified}} % for the
> stress-modified exponents of cast BQ with shelves.
>
> **5.** No published test measures this. A test on casts of different creep strength would.

# Back matter

> **¶ 8.1 Use of AI in the research (in Section 2 or in an appendix, 120 words).** Elsevier asks that AI used in
> the research itself is described so that it can be repeated: the name of the tool, its version and its
> maker. Facts: Claude (Anthropic) wrote the Lean statements and proofs, the proofs in ordinary
> mathematics, the computer code and the numerical study, under your direction. The Lean kernel, which is
> not AI, checked every proof. Fill in the versions yourself.

> **¶ 8.2 Declaration of generative AI and AI-assisted technologies in the manuscript preparation process.** Its
> own section, directly before the references. It has to describe what really happened, so write it
> when the text is finished. It must name the tool, what it was used for, and that you reviewed and
> edited the content and take full responsibility for it. As things stand it would say: outline, figures,
> tables, formal statements and supplementary material by the tool, and the text by the author. Change it
> if that is no longer true.

> **¶ 8.3 Data availability.** The proofs, the code, the data and the results are public:
> <https://github.com/jcakstins/creep-lean>. Give the commit. An archive with a DOI (for example Zenodo) is
> better, because a repository can change.

> **¶ 8.4 The rest.** Author contributions (CRediT), competing interests, funding, thanks. The journal
> has set forms for these.

# Checklist: conditions of each claim (delete before submission)

> A short sentence is where a true result becomes a false one. Before you send the paper, check every sentence
> that repeats a result against this table.

| Claim | Conditions that have to stay | Where proved | What goes wrong without them |
|:------------------|:----------------------|:----------|:----------------------|
| The damage is a reference damage times a master curve | A1 to A4 | S1 | With primary creep or shelves the computed points leave the curve |
| The damage is bounded before a creep coefficient is chosen | A1, A2, A4, constant shelves or none, $0 < n_1 < 1$, $m_1 \geq 0$ | S2, S3 | With primary creep it is an observation in the cases computed. With a held tensile mean stress, an exponential multiaxial factor and no shelves there is no such bound (S6) |
| The highest creep rate is conservative | The ductility depends on stress only, or stays on the same shelf for every law of the band | S4 | False in general for a rate-dependent ductility and for time fraction |
| The lowest creep rate is conservative | The damage rate depends on stress only and does not decrease with it, or $n_1 \geq 1$ and $n(1 - n_1) + m_1 \geq 0$ | S5(iii) | False in general for $0 < n_1 < 1$ and for a ductility that depends on stress only |
| Neither end is conservative | "In general" or "not in every case", with $0 < n_1 < 1$ and $m_1 \geq 0$ | S5(i) | "Never" is false. In many dwells one of the ends is the worst |
| The rule with $x^*\sigma_0$ | A1 to A4, $0 < n_1 < 1$, $m_1 \geq 0$ | S2, S5(i) | Not valid with a primary load, with shelves or with primary creep. In Fig. 4 the maxima move away from $x^*\sigma_0$ |
| $x^* = {{x_star}}$ and $\kappa = {{kappa}}$ | $n = 8.2$, $n_1 = 0.28$, $m_1 = 0$ | computed from S2 | They are values of one example and not of the steel |
| A larger $Z$ is conservative | $n_1 \leq 1 + m_1/n$, Norton creep, constant $Z$, no primary load, no held mean stress | S7 | Can fail for some hardening laws with a rate-dependent ductility (S17), also with a primary load (S9). It can also fail with a held tensile mean stress (computed example in `build.py`) |
| The damage increases at most in proportion to $Z$ | No strain hardening, no primary load, no held mean stress | S8 | With primary creep it was exceeded in {{z_above}} of {{z_cases}} computed cases |
| Tests on one cast cannot tell the models apart | Norton creep | S5(iv) | With primary creep the strain rate is not a function of stress alone |
| The model predicts relaxation tests | "End stress", with primary creep, {{tests_within}} of {{tests}} tests within {{miss}} MPa | compared | It says nothing on damage. No test measured that |
| New | "Not found in the sources consulted", after your own search | your reading | R5 was not available |

# References
