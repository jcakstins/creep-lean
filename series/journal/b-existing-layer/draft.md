# Abstract

A homogeneous assessment of carburised Type 316H steel divides the creep strain calculated without
the layer by the minimum ductility of the layer. When does it underestimate the damage of a layer
present before loading, by how much and how often? Limits were proved in the proof assistant Lean
for straight sections whose creep rates depend only on stress and do not decrease with it. Under
constant tension, a uniform layer that creeps no faster than the bulk is assessed conservatively if
its stress ratio to the bulk at the start of the dwell does not exceed that of the steady state.
Otherwise at most an elastic strain is missed, once, plus, if the bulk yields and hardens without
recovery, its plastic strain at the mean stress. In a wall at 120 MPa, below the bulk proof stress,
the damage after 100 000 h was {{7.ratio_mid_120}} times the assessment only for a bulk that stays
elastic on loading: assumed smooth tensile curves gave {{7.smooth_120_low}} to {{7.smooth_120_high}}
times. In strain-controlled cycles with dwells, for Norton creep with one exponent and perfect
plasticity, the underestimate recurs in every steady cycle of a layer of high yield stress above a
limiting strain range.{>>The journal's limits for the abstract, the highlights and the number of
words and figures were not checked, because its page does not open for a program. Please check its
guide for authors. This abstract is written for a limit of 200 words.<<}

**Keywords:** creep damage; carburisation; stress redistribution; ductility exhaustion; Type 316H
stainless steel; plasticity

# Nomenclature

| Symbol | Meaning |
|:----------------|:------------------------------------------------------------|
| $c_i$, $c_L$ | creep strain of slice $i$ and of the layer since the start of the dwell |
| $c_0$, $\dot{\varepsilon}_0$ | creep strain and creep rate of the section without a layer |
| $D_h$, $D_L$ | damage of the layer by the homogeneous assessment, and in the layered section |
| $E$, $E_i$, $E_L$, $E_B$ | Young's modulus; of slice $i$, layer and bulk |
| $e_i$ | inelastic strain of slice $i$ at the start of the dwell |
| $f_i$, $f_L$, $f_B$ | creep law, the creep rate as a function of stress; of slice $i$, layer and bulk |
| $H$ | hardening modulus of the bulk, increase of its yield stress per unit of plastic strain |
| $K$ | strain that the layer loses relative to the bulk for each unit of stress that it loses |
| $k$ | factor by which the layer creeps more slowly than the bulk at equal stress |
| $m$ | ratio of the moduli, $E_L/E_B$ |
| $N$ | exponent of the smooth tensile curve of the bulk |
| $n$ | exponent of Norton creep |
| $P$ | mean stress on the section |
| $q_i$, $q_{\max}$, $q_{\min}$ | elastic over-strain of slice $i$, and its largest and smallest value |
| $s$ | ratio of the yield stresses, $\sigma_y/\sigma_{yB}$ |
| $t$ | time in the dwell |
| $\Delta\varepsilon$, $\Delta\varepsilon_1$, $\Delta\varepsilon_2$ | strain range, and its two limiting values |
| $\varepsilon$, $\dot{\varepsilon}^{\ast}$ | total strain, and steady-state creep rate of the section |
| $\varepsilon_{fL}$ | minimum creep ductility of the layer |
| $\varepsilon_p(\sigma)$ | plastic strain of the bulk material on first loading to the stress $\sigma$ |
| $\varepsilon_{yB}$ | yield strain of the bulk, $\sigma_{yB}/E_B$ |
| $\rho$ | ratio $\sigma_L^{\ast}/\sigma_B^{\ast}$ of the stresses of layer and bulk in the steady state |
| $\sigma_i$, $\sigma_i^{\ast}$ | stress of slice $i$, and its value in the steady state |
| $\sigma_{\min}$ | stress below which the layer does not fall in the dwell |
| $\sigma_0^{\infty}$ | stress at the start of the dwell in the steady cycle |
| $\tau$ | ratio $\sigma_L(0)/\sigma_B(0)$ of the stresses of layer and bulk at the start of the dwell |
| $\phi$, $\phi_i$ | area fraction of the layer and of slice $i$ |

Subscripts: $L$ layer, $B$ bulk, $y$ yield, $0$ section without a layer.

# 1. Introduction

Boiler components of the UK's advanced gas-cooled reactors (AGRs) are made of Type 316H stainless
steel and operate at approximately 550 °C. Carbon diffuses from the carbon dioxide coolant into the
steel, and a carburised layer forms at the exposed surface [@cakstins2020; @hughes2019]. The layer
is harder than the bulk material, its creep rate and its creep ductility are lower, and cracks
initiate in it [@hughes2019; @eatonmckay2022]. In plant its depth is 0.25 to 1 mm, measured to a
hardness 10 % above that of the bulk [@hughes2019].

The simplest assessment does not represent the layer. The creep strain is calculated for the section
without a layer, and the damage is obtained by ductility exhaustion [@ainsworth2006], with the
minimum creep ductility of the layer in place of that of the bulk. This is called the homogeneous
assessment here. It is not quoted from the R5 procedure. It accounts for the lower ductility only.
The layer carries a higher stress, because it is stiffer and yields later, but at a given stress its
creep rate is lower. Its creep strain may therefore be smaller or larger than in a homogeneous
component [@hughes2019].

For Norton creep with one exponent the steady state of two bars in parallel is known in closed form,
and the more creep-resistant bar carries the higher stress [@hyde1996]. This solution was applied to
a carburised layer, and extended to graded bars and cylinders, in [@cakstins2020]. The
preceding redistribution adds approximately one elastic strain to the creep strain of a beam
[@webster1994, Section 3.4.2]. For creep-fatigue, a review of the assessment of carburised
components expects the homogeneous treatment to be conservative at low strain ranges and not at high
ones, and describes the criterion as the subject of current work [@hughes2019]. Two internal reports
of the operator are not public. One, a numerical study, gives a limit of approximately 0.3 % strain
range for dwells of 10 000 h [@chevalier2018]. The other compares, for one dwell, the stress
mismatch on loading with the mismatch that creep would leave [@chevalier2014b].{>>Two internal
reports of the operator are cited here and below, as in your technical papers: Chevalier 2014b and
2018. Please settle whether they may be cited in a journal, and whether the values taken from them
(0.75 % ductility, 0.3 % strain range) may be printed.<<}

No source was found among those consulted that states under which loading the homogeneous assessment
underestimates the creep damage of the layer, or that bounds the amount if the bulk yields. The R5
and R6 procedures were not available.{>>This paragraph carries the claim of novelty, and only you
can settle it. The literature search was made by an AI model. Please make your own, and start with
R5 Volume 2/3, Appendix A16 (2021). An issue of R5/R6 News describes a simple approach to
carburisation in it that is recognised as conservative because it leaves out the changes in the
other properties. If that is the homogeneous assessment of this article, the introduction has to say
so, and Section 3.3 contradicts the word conservative.<<}

The objective is to determine when the homogeneous assessment underestimates the creep damage of a
carburised layer that is present before the load is applied, by how much, and how often. The answer
rests on one criterion: the ratio of the stresses of layer and bulk at the start of a dwell,
compared with the ratio in the steady state. If the first ratio is higher, the layer sheds stress in
the dwell, and its creep strain contains a part that the homogeneous assessment does not.

The layer is fully formed before the load is applied. A companion article treats the same wall and
tube with a layer that forms in service [@companion-c-growing-layer].

The theoretical results are proved in Lean 4 [@demoura2021] with the library Mathlib [@mathlib2020].
Theorem 1, Corollary 4 and the solutions for the tube are collected from five technical papers
[@cakstins2026b; @cakstins2026c; @cakstins2026d; @cakstins2026e; @cakstins2026g]. Their proofs in
ordinary mathematics are in the supplementary material, where results are numbered with
the prefix S. Corollary 2, Theorem 3 and the solutions for a bulk that yields were derived for this
article. For a uniform layer, forms of Corollary 2(b) and of the plastic term of Theorem 3 are also
in [@cakstins2026h].

# 2. Model and criterion

## 2.1 Layered section

The section is divided into slices that act in parallel (Fig. 1a). The bulk is one slice, and the
layer is one slice or several, so that its properties can vary with depth. Slice $i$ has the area
fraction $\phi_i$, the modulus $E_i$ and the creep law $f_i$. All slices have the same total strain
$\varepsilon$, and under a mean stress $P$

{{2.eq:bars}}

where $c_i$ is the creep strain since the start of the dwell and $e_i$ is the inelastic strain that
the slice has at that time, for example from yielding on loading. In the steady state all slices
creep at one rate $\dot{\varepsilon}^{\ast}$, and their stresses $\sigma_i^{\ast}$ are constant. The
model is established [@hyde1996; @cakstins2020].

![**Fig. 1.** Model and criterion, schematic. (a) Section of a uniform layer and the bulk, which
share one total strain. (b) Ratio of the stresses of layer and bulk under constant load. Solid: the
ratio starts above its steady-state value $\rho$ (dashed), and the homogeneous assessment can be
exceeded once. Dotted: it starts below. (c) The same ratio in strain-controlled cycles with dwells.
Solid: above the limiting strain range. Dotted: below it.](artwork/fig-1.png){width=15cm}

## 2.2 Homogeneous assessment

The homogeneous assessment gives the layer the damage $D_h$, and the layered section gives it the
damage $D_L$,

{{2.eq:homogeneous}}

where $c_0$ is the creep strain of the same section, made of the bulk material throughout, under the
same loading, and $\varepsilon_{fL}$ is the minimum creep ductility of the layer. Their ratio is the
ratio of the creep strains. The assessment is called conservative if $D_L \leq D_h$, which is a
statement about the layer only. Plastic strain of the layer on loading is not contained in either
value.

## 2.3 Assumptions

**A1.** The section consists of slices in parallel under uniaxial stress with one common total
strain. The layer is intact and bonded to the bulk. There is no thermal strain and no swelling.

**A2.** The temperature and the moduli are constant. The creep rate of a slice depends on its
current stress only and does not decrease with it. There is no primary and no tertiary creep.

**A3.** Creep follows Norton's law with one exponent $n > 0$ in all slices, which differ in their
creep strength.

**A4.** The load is constant during the dwell, and creep is the only inelastic strain after its
start. The stresses at the start may result from elastic loading, from plastic loading or from a
residual mismatch.

**A5.** The section consists of a uniform layer and the bulk. The load is applied once and is then
constant. The bulk may yield on loading and in the dwell. Its yield stress depends on its plastic
strain only and rises with it. The layer does not yield in the dwell.

**A6.** The slices are elastic-perfectly plastic. The section is cycled between two fixed limits of
total strain, with dwells of one length at the upper limit. No slice starts its first dwell in
compression.

Assumption A1 excludes bending and cracks, and A2 excludes primary creep, which is present in Type
316H steel at 550 °C. Assumption A3 is restrictive, because the exponent of the layer is not known:
its creep rate was derived at one stress [@chevalier2018].{>>A referee will ask why one exponent is
acceptable for layer and bulk. Please add your engineering judgement, and say whether other creep
tests of carburised 316H steel at more than one stress are known to you.<<}

## 2.4 Material data

Two sets of published data for Type 316H steel at 550 °C are used (Table 1). The first is for one
cast that was tested as received and after carburisation in simulated reactor gas [@eatonmckay2022].
The specimens were solid bars with a carburised layer of {{2.deep}} % of the section in five tests
and {{2.shallow}} % in one. The second was compiled for a boiler steel [@cakstins2020]. The creep
ductility of 0.75 % is a bounding value for the layer [@chevalier2018].

: **Table 1.** Material data at 550 °C. Test cast: [@eatonmckay2022], with the modulus ratio of
[@cakstins2020]. Boiler steel: [@cakstins2020].

| Property | Test cast | Boiler steel |
|:----------------------------------------|:------------------|:------------------|
| Modulus of the bulk (GPa) | {{2.modulus}} | 157 |
| Modulus ratio $m$ | {{2.m}} | {{2.m}} |
| 0.2 % proof stress of bulk and layer (MPa) | {{2.proof}} and {{2.layer_proof}} | 131 and 400 |
| Yield stress ratio $s$ | {{2.tau}} | {{7.yield_ratio}} |
| Norton exponent $n$ | {{2.n}} | {{7.exponent}} |
| Creep rate of the bulk at 200 MPa (10^−8^ h^−1^) | {{2.rate}} | {{7.rate}} |
| Creep strength ratio $\rho$ | {{2.rho_hollow}} to {{2.rho_high}}, inferred | {{7.rho}} |
| Creep ductility of bulk and layer (%) | not used and {{7.ductility}} | {{7.bulk_ductility}} and {{7.ductility}} |

The creep rate of the bulk is that at 200 MPa in Table 1 times $\left(\sigma/200\right)^n$, with
$\sigma$ in MPa. It is called the reference creep rate. The creep strength ratio is the least
certain entry. A creep rate of the layer that is $k = {{7.slower}}$ times lower than that of the
bulk was derived from a single hollow specimen at one stress [@chevalier2018; @cakstins2020].
Because the exponent is high, the creep strength $\rho = k^{1/n}$ is only {{7.rho}} times that of
the bulk with the exponent of the boiler steel, and {{2.rho_hollow}} times with that of the test
cast. The solid bars of the test cast indicate {{2.rho_low}} to {{2.rho_high}} (Section 3.4).

Neither source gives a tensile curve of the bulk, and two kinds were assumed. The first is elastic
up to the proof stress and has linear hardening above it, with a hardening modulus $H$ of 2, 5 or
20 GPa per unit of plastic strain, the range used in [@cakstins2026h]. The second is smooth, with a
plastic strain of 0.2 % times $\left(\sigma/\sigma_{yB}\right)^N$ and an exponent $N$ of 5, 8 or 12.
The layer is elastic up to its proof stress and perfectly plastic there.{>>The tensile curve of the
bulk decides the result at service stresses, below the proof stress, and the size of the numbers in
Sections 3.3 and 3.4. Both curves are assumptions. If you have tensile curves of Type 316H steel at
550 °C from 0.001 to 2 % plastic strain, please replace them: the computation takes a few
seconds.<<}

## 2.5 Criterion

The homogeneous assessment misses the strain that comes from the stress that the layer loses in the
dwell. Two stress ratios decide whether it loses stress,

{{2.eq:ratios}}

the first at the start of the dwell and the second in the steady state. If $\tau \leq \rho$, the
layer starts at or below its steady-state stress. If $\tau > \rho$, it starts above it and sheds
stress, and the homogeneous assessment can be exceeded (Fig. 1b). For Norton creep with one exponent
$\rho$ is the creep strength ratio $k^{1/n}$ of Table 1. It is a property of the two materials,
whereas $\tau$ depends on the loading.

*Elastic loading.* The ratio is that of the moduli, $\tau = m$. With the data of Table 1 it is
{{2.m}}, slightly below the lowest value of $\rho$.

*Yielding on loading.* If the bulk has the plastic strain $\varepsilon_p$ after loading and the
layer is still elastic, equal total strains give

{{2.eq:onset}}

With the data of the boiler steel and the bulk at its proof stress, $\tau$ exceeds $\rho$ from a
plastic strain of {{7.onset}} % on. This is far below the 0.2 % that defines the proof stress. If
both materials yield without hardening, $\tau$ reaches the ratio $s$ of the yield stresses, which is
{{2.tau}} and {{7.yield_ratio}} for the two sets of data.

*Strain-controlled cycles.* In cycles with a large strain range layer and bulk return to their yield
stresses in every cycle, and every dwell starts at $\tau = s$ (Fig. 1c). The slices then relax
independently of each other, and the modulus ratio $m$ becomes a second limit beside $\rho$ (Section
5).

## 2.6 Formal proof and use of artificial intelligence

The numbered results are stated and proved in Lean 4. A small, fixed program, the kernel, checks
every step of a proof. This establishes that each result follows from its assumptions, and not that
the assumptions describe the steel. The proofs in ordinary mathematics were not themselves
machine-checked. The criterion after yielding and the condition on the yield stress in Corollary 4
were proved in the same way.

Claude, an AI model made by Anthropic, was used in the research under the direction of the author.
It wrote the Lean definitions, statements and proofs, the proofs in ordinary mathematics and the
computer code, performed the computer algebra and the numerical studies, and searched and read the
literature. The versions of the software are listed in the supplementary material.{>>Elsevier asks
that AI used in the research itself is described so that it can be repeated: the name of the tool,
its version and its maker. Please add the versions of Claude that you used. Your account shows
them.<<}

# 3. Constant load

## 3.1 Bulk that does not yield in the dwell

The difference between the initial stress of a slice and its steady-state stress, expressed as an
elastic strain, is its *over-strain*,

{{2.eq:over}}

It is positive in a slice that starts above its steady-state stress. The largest and the smallest
over-strain in the section are $q_{\max}$ and $q_{\min}$. In terms of these quantities

{{2.eq:many}}

**Theorem 1 (Creep strain during stress redistribution).** Let A1, A2 and A4 hold, and let the
section have a steady state. Then Eq. ({{2.ref:many}}) holds for every slice at every time $t$ of
the dwell.

The creep strain of a slice thus never departs from the line of the steady state by more than an
elastic strain that is known at the start of the dwell. The order of magnitude is known from
reference stress estimates [@webster1994, Section 3.4.2]. The proof is that of
{{2.result:many-bars}}.

The section without a layer carries the stress $P$ and creeps at the constant rate
$\dot{\varepsilon}_0$ of the bulk material at that stress.

**Corollary 2 (Homogeneous assessment under constant load).** Let the conditions of Theorem 1 hold,
and let no slice creep faster at the stress $P$ than the bulk material. (a) Then at every time of
the dwell

{{2.eq:excess}}

\(b) If the over-strain of slice $i$ is the smallest of all, then $c_i(t) \leq c_0(t)$ at every
time. For a uniform layer on the bulk this holds for the layer if $\tau \leq \rho$, provided that
the bulk is in tension at the start and in the steady state, and that the layer is not in
compression in the steady state. (c) If the steady state of the layered section is slower than
$\dot{\varepsilon}_0$, then $c_i(t) \leq c_0(t)$ as soon as

{{2.eq:vanish}}

*Proof.* If the steady state were faster than $\dot{\varepsilon}_0$, every slice would need a stress
above $P$, and the slices would carry more than the load. Hence $\dot{\varepsilon}^{\ast} t \leq
c_0(t)$, and Eq. ({{2.ref:many}}) gives (a) and (c). For a layer and a bulk that carry one load,
$\tau \leq \rho$ means that the layer starts at or below its steady-state stress and the bulk at or
above it. The over-strain of the layer is then the smallest one, which gives (b).

The term $q_i - q_{\min}$ is the elastic strain that the homogeneous assessment can miss. For a
uniform layer that sheds stress it is

{{2.eq:allowance}}

which tends to $P(\tau - \rho)/E_L$ for $\phi \to 0$. It does not grow with time and is an addition
to the damage, not a factor on it. With elastic loading and the modulus ratio of Table 1 it is zero.
The moduli reported for the layer differ, and for the highest ratio, 1.52 [@cakstins2020], $\tau$
exceeds the lowest $\rho$. In the wall of Section 3.3 at 120 MPa, with a bulk that stays elastic,
the layer then has {{7.stiff_ratio}} times the assessment after 100 000 h, but its damage is small,
{{7.stiff_damage}}.

## 3.2 Bulk that yields

If the bulk yields on loading, its plastic strain increases the total strain, and with it the stress
of the layer. During the dwell the layer sheds stress to the bulk. The bulk has been left at its
yield stress by the loading, so that any increase of its stress makes it yield again. The layer has
to follow this plastic strain and relaxes more slowly. Its creep strain is then no longer limited by
an elastic strain.

**Theorem 3 (Homogeneous assessment with yielding of the bulk).** Let A1, A2 and A5 hold. Let
$\sigma_{\min}$ lie between the mean stress $P$ and the initial stress $\sigma_L(0)$ of the layer.
Up to the stress $\sigma_{\min}$, let the layer creep no faster than the bulk beside it, at the
stress that the bulk then carries. Then the stress of the layer does not fall below $\sigma_{\min}$
during the dwell, and at every time

{{2.eq:yield}}

with $K$ from Eq. ({{2.ref:allowance}}) and the plastic strain $\varepsilon_p(\sigma)$ of the bulk
material on first loading to the stress $\sigma$.

The proof is given in Appendix A. The first additional term is the elastic strain of Eq.
({{2.ref:allowance}}). The second is the plastic strain that the bulk had still to undergo after
loading: without the layer it would have been loaded to $P$, and the layer had taken a part of this
load.

The stress $\sigma_{\min}$ follows from the criterion. The layer creeps no faster than the bulk
beside it up to its steady-state stress, because neither creep rate decreases with stress. If $\tau
> \rho \geq 1$, $\sigma_{\min} = \sigma_L^{\ast}$ can therefore be used, and both terms are present.
If $\tau \leq \rho$ and the layer starts at or above $P$, $\sigma_{\min} = \sigma_L(0)$ can be used.
The stress of the bulk then does not exceed its initial value in the dwell, the bulk does not yield
again, both terms vanish, and the homogeneous assessment is conservative as in Corollary 2(b). After
yielding on loading this is the exception, as Eq. ({{2.ref:onset}}) shows.

The plastic term is at most $\varepsilon_p(P)$, which can be read from the tensile curve of the
bulk.

## 3.3 Straight wall of the boiler steel

The size of the two terms is shown for a straight wall of 3 mm with a layer of 0.25 mm on one face,
an area fraction of 8.3 %, with the data and the reference creep rate of the boiler steel. The rate
equations of the section were integrated numerically. For linear hardening and the measured creep
rate of the layer the results agree with the program of [@cakstins2026h].

If the bulk stays elastic on loading (Table 2 and Fig. 2), $\tau = {{7.tau_120}}$ is below $\rho =
{{7.rho}}$, and the damage of the layer at 100 and 120 MPa is {{7.low_ratio}} to
{{7.low_ratio_high}} times the assessment. This result depends on a bulk that is elastic up to its
proof stress of 131 MPa. With the smooth tensile curves through the same proof stress, $\tau$
exceeds $\rho$ at both stresses. After 100 000 h the damage of the layer is {{7.smooth_100_low}} to
{{7.smooth_100_high}} times the assessment at 100 MPa and {{7.smooth_120_low}} to
{{7.smooth_120_high}} times at 120 MPa, where it is {{7.smooth_damage_low}} to
{{7.smooth_damage_high}}. Theorem 3 still bounds it: for $N = 8$ at 120 MPa the damage is
{{7.smooth_layer}} and the bound {{7.smooth_bound}}. The plastic strain on loading therefore
decides, and not the proof stress.

With linear hardening the bulk of the wall yields from a mean stress of {{7.yields_from}} MPa on. At
140 MPa the damage of the layer is {{7.ratio_140_low}} to {{7.ratio_140_high}} times the assessment,
depending on time and hardening, and at 160 MPa it is {{7.ratio_160_low}} to {{7.ratio_160_high}}
times.

The ratio decreases with time, because the missed strain is added once, and at higher loads, where
the assessment itself approaches a damage of one. At 200 MPa it is {{7.ratio_200_low}} to
{{7.ratio_200_high}}.

: **Table 2.** Straight wall of the boiler steel with a layer of 0.25 mm. $D_h$: homogeneous
assessment. $D_L$: damage of the layer. Bound: right-hand side of Eq. ({{2.ref:yield}}) divided by
the ductility. These three are for 100 000 h. The ratios are $D_L/D_h$. In the last column, for
100 000 h, the layer creeps as fast as the bulk. Bulk: elastic on loading, smooth tensile curve with
the exponent $N$, or linear hardening with $H$ in GPa.

{{7.table:wall}}

![**Fig. 2.** Straight wall of the boiler steel with a layer of 0.25 mm after 100 000 h, against the
mean stress. (a) Damage of the layer divided by the homogeneous assessment. (b) Damage of the layer
and homogeneous assessment (dotted). Solid, circles: $H$ = 2 GPa. Dashed, open squares: 5 GPa.
Dash-dotted, triangles: 20 GPa. Dotted, diamonds: smooth tensile curve, $N$ = 8. Thin vertical line:
load from which the bulk with linear hardening yields on loading. Thin horizontal lines: ratio of
one and damage of one.](artwork/fig-2.png){width=15cm}

The assessment also relies on the lower creep rate of the layer. If the layer creeps as fast as the
bulk, $\rho = 1$, and the assessment is exceeded at every load, by factors of {{7.bulk_rate_low}} to
{{7.bulk_rate_high}} for the loads and times of Table 2.

## 3.4 Carburised test bars

The bars of the test cast were carburised before the creep tests and loaded to 200 to 296 MPa
[@eatonmckay2022]. All these stresses are above the proof stress of the bulk, {{2.proof}} MPa.
Figure 3 shows the solution for a bar with the deeper layer at 240 MPa and $\rho = {{2.rho_low}}$.
After loading the layer is at its proof stress of {{2.bar_layer}} MPa and the bulk is at
{{2.bar_bulk}} MPa, so that $\tau = {{2.bar_tau}}$. If the bulk did not yield again, the missed
strain would be at most {{2.bar_shed}} %. The plastic term of Eq. ({{2.ref:yield}}) adds
{{2.bar_flow_low}} to {{2.bar_flow_high}} %, depending on the hardening. After 1000 h the computed
creep strain of the layer is {{2.bar_late}} to {{2.bar_early}} %, against {{2.bar_early_assessed}} %
in the homogeneous assessment. For the lowest hardening the layer reaches its ductility of
{{7.ductility}} % after {{2.reached_soft}} h, and according to the assessment after
{{2.reached_assessed}} h. For the higher hardening moduli the assessment becomes conservative before
that, because the layer reduces the creep rate of the bar.

![**Fig. 3.** Bar of the test cast with a layer of 7.7 % of the section at a mean stress of 240 MPa,
after yielding of layer and bulk on loading. (a) Stress of the layer. (b) Creep strain of the layer.
Solid with circles: hardening modulus $H$ = 2 GPa. Dashed, open squares: 5 GPa. Dash-dotted,
triangles: 20 GPa. Solid without markers: bulk that does not yield in the dwell. Dotted: steady
state in (a) and creep strain of the homogeneous assessment in (b). Thin horizontal line: ductility
of the layer.](artwork/fig-3.png){width=15cm}

The calculation was repeated for mean stresses of 200, 240 and 296 MPa, both layer depths and creep
strength ratios of {{2.rho_hollow}}, {{2.rho_low}} and {{2.rho_high}}. The strain that the
assessment misses at any time is at most {{2.missed_hard}}, {{2.missed_middle}} and
{{2.missed_soft}} % for hardening moduli of 20, 5 and 2 GPa, against at most {{2.shed_most}} % from
the elastic term. The highest value is {{2.missed_soft_share}} times the ductility of the layer and
belongs to the lowest strength ratio. For the ratios that the solid bars indicate, the missed strain
is at most {{2.missed_bars}} %, and for the highest of them {{2.missed_strong}} %.

This leads to a hypothesis. A specimen that is carburised before a creep test and loaded above the
yield stress of its bulk can use up the ductility of the layer early, because the bulk continues to
yield while the layer relaxes. The test programme does not decide this. In every treatment the
deepest crack had crossed the carburised depth by a creep strain of {{3.through_low}} to
{{3.through_high}} %, but the ductility of {{7.ductility}} % was based on deeper cracks, of about
200 µm [@chevalier2018]. A test would compare specimens with and without a layer at one stress above
the yield stress. For the bar of Fig. 3, with $\rho = {{2.rho_low}}$, the strain in the first 100 h
of the dwell is {{2.strain_low}} to {{2.strain_high}} times that of the bar without a layer. It is
the larger one only if $\rho$ is below {{2.longer_low}} to {{2.longer_high}}, and the layer reaches
its ductility before the time of the assessment only if $\rho$ is below {{2.early_low}} to
{{2.early_high}}, depending on the hardening. For a higher ratio, such as {{2.rho_high}}, the model
predicts no early failure, and the test does not decide.{>>I consider this the result with the most
direct use: it can be tested on small bars. Please say whether such pairs of tests exist, or whether
strain records of the first hours of the published tests are available to you.<<}

The five bars with the deeper layer crept {{2.slower_low}} to {{2.slower_high}} times more slowly
than the bars without a layer [@eatonmckay2022], which in the steady state of the model requires a
creep strength ratio between {{2.rho_low}} and {{2.rho_high}}. The bar with the shallow layer would
require 6.8 and approximately 1500 MPa in the layer, which is not credible: the model does not
describe this test.

## 3.5 Relief of the bulk and graded layers

The assessment becomes conservative with time if the layer reduces the creep rate of the section
(Corollary 2(c)). For Norton creep with one exponent, tension in layer and bulk and a section that
remains straight, the known steady state of two bars [@hyde1996] gives ({{7.result:layer}}, where
$m$ and $s$ stand for $\rho$ and $k$)

{{7.eq:share}}

In the wall of Table 2 the layer reduces the creep rate by {{7.relief}} %. In a wall that is free to
bend, which the criterion does not cover, a thin layer of higher creep resistance on one face
increases the steady-state creep rate of the opposite face. An assessment with the data of the bulk
is then not conservative there [@companion-e-band-application].

Theorem 1 and Corollary 2(a) hold for a graded layer as well. The condition $\tau \leq \rho$ does
not: in a graded layer a slice that starts below its own steady-state stress can still exceed the
assessment, by the over-strain that other slices shed. For Norton creep with one exponent, grading
also increases the steady-state damage rate at the surface above that of a uniform layer if the
ductility decreases with stress [@spindler2006], because the strongest slice carries the highest
stress ({{3.result:stress-modified}}).

# 4. Tubes under internal pressure

In a tube the stress is multiaxial, and the uniaxial ductility is multiplied by a factor that
depends on stress ratios. In the steady state of a long closed tube of a von Mises material these
ratios are those of plane strain at a surface free of pressure, whatever the stiffness, strength or
grading of the wall ({{4.result:stress-state}}). Such a factor then needs no correction for the
layer at the surface. Before the steady state this is only approximately so.

In a branched boiler tube with the dimensions given in [@cakstins2020] the section does not remain
straight (Fig. 4). The internal pressure, less the external one, is 12.9 MPa, the end faces carry
the axial force of closed ends, and the dwell is 250 000 h. The finite element solution contains the
yielding on loading, without hardening, and the reference creep rates of layer and bulk. The damage
is evaluated at the flank of the branch, where the stress in the layer is highest, with the uniaxial
ductility and without a multiaxial factor. It is a mean over the depth of the layer and 4 mm of the
circumference. The homogeneous assessment is the mean over the same region of the tube without a
layer.

![**Fig. 4.** Branched boiler tube, dimensions in mm: tube Ø50.8 with a wall of 5.38, branch Ø38.1
with a wall of 4.06. The layer on the outer surface is drawn four times too thick in (a) and (b).
(a) Longitudinal section. (b) Cross-section. (c) Flank, to scale, with the region of 4 mm over which
the damage is averaged.](artwork/fig-4.png){width=15cm}

![**Fig. 5.** Boiler tube of Fig. 4 with layers of 0.0625 to 1 mm. (a) Mean creep damage at the
flank after 250 000 h. Solid, circles: layer. Dashed, open squares: homogeneous assessment. (b) Mean
von Mises stress of the layer at the flank divided by that in the same region of the tube without a
layer. Solid, circles: start of the dwell. Dashed, open squares: end. Dotted: creep strength ratio
$\rho$.](artwork/fig-5.png){width=15cm}

For a layer of 0.25 mm, which is {{7.tube_share}} % of the area of the tube, the homogeneous
assessment gives {{7.tube_homogeneous}} and the damage of the layer is {{7.tube_damage}}. The
assessment is conservative for layers of {{7.tube_from}} to 1 mm, for which the damage of the layer
is {{7.ratio_0125}} to {{7.ratio_1}} times the assessment (Fig. 5a). The layer modulus is 205 GPa.
For 239 GPa, the highest reported, the damage of a layer of 0.25 mm exceeds the assessment
[@companion-c-growing-layer]. For the thinnest layer, 0.0625 mm, it is {{7.thin_ratio}} times the
assessment.

In this case the creep strength ratio does not predict the result. The mean stress of the layer,
divided by that of the tube without a layer, is {{7.thin_start}} at the start of the dwell, below
$\rho = {{7.rho_fine}}$ (Fig. 5b). The layer sheds stress all the same, to a ratio of
{{7.thin_ends}} at the end. The criterion compares $\tau$ with the ratio in the steady state. For a
section that bends this need not be the creep strength ratio, and the steady state of the tube was
not computed. The excess is small, a creep strain of {{7.thin_excess_strain}} % at a damage of
{{7.thin_tube}}, and may be an error of the solution. For the layer of 0.25 mm, three meshes of
increasing fineness give a damage of {{7.mesh_coarse}}, {{7.mesh_usual}} and {{7.mesh_fine}}. They
do not converge visibly: the error of the mesh is unknown. The thinnest layer was computed on one
mesh only.

If a layer of 0.25 mm and the bulk both creep at twice the reference rate of the bulk, the damage of
the layer is {{7.fast_layer}}. The homogeneous assessment is then at most {{7.fast_assessed}}, twice
the value for the reference rate, because the stress of the tube without a layer decreases at the
flank.

# 5. Strain-controlled cycles with dwells

## 5.1 Creep strain of a slice in one dwell

In creep-fatigue the surrounding structure imposes the strain range of the section. Under strain
control the slices relax independently of each other. The bulk of a layered section then behaves as
the section without a layer, and $c_0$ in Eq. ({{2.ref:homogeneous}}) is the creep strain of the
bulk. The plastic term of Theorem 3 has no counterpart here: the strain of the section is
prescribed, and the bulk does not yield in the dwell, because its stress decreases.

For Norton creep with one exponent the comparison depends on two ratios. The slice creeps faster
than the bulk at the start of the dwell if its stress ratio $\tau$ exceeds $\rho$, and it has the
larger elastic strain to convert into creep strain if $\tau$ exceeds $m$. The two sufficient
conditions

{{5.eq:criterion}}

give, for every dwell length, a creep strain of the slice of at most that of the bulk (left) and of
at least that of the bulk (right), if neither starts in compression. For $n > 1$ and a stress ratio
between $m$ and $\rho$ the result depends on the dwell length ({{5.result:complete}}).

## 5.2 Limiting strain ranges

The start-of-dwell stress of a slice changes from cycle to cycle until the cycle repeats. For the
material of A6 with Norton creep and a strain range $\Delta\varepsilon$ it tends to

{{5.eq:steady}}

for a slice with the modulus $E$ and the yield stress $\sigma_y$ ({{5.result:steady}}). The two
values $\sigma_y$ and $E\Delta\varepsilon - \sigma_y$ are the known simple estimates of the
start-of-dwell stress outside and inside shakedown [@bradfordnotes]. A slice of low yield stress
returns to yield in every cycle. A slice of high yield stress relaxes in tension until it yields in
compression on unloading, and then starts its dwells at $E\Delta\varepsilon - \sigma_y$, which is
lower for a higher yield stress. Insertion of Eq. ({{5.ref:steady}}) for slice and bulk in Eq.
({{5.ref:criterion}}) gives the limits between the two,

{{5.eq:ranges}}

where $\varepsilon_{yB}$ is the yield strain of the bulk.

**Corollary 4 (Limiting strain ranges).** Let A1, A3 and A6 hold, and compare the steady cycles of a
slice and of the bulk for any one dwell length, with $\Delta\varepsilon_1$ and $\Delta\varepsilon_2$
from Eq. ({{5.ref:ranges}}). (a) If $s \geq 2m - \min\left(m, \rho\right)$, the creep strain per
cycle of the slice is at most that of the bulk for every strain range up to $\Delta\varepsilon_1$.
(b) If $s \geq \max\left(m, \rho\right)$, it is at least that of the bulk for every strain range
from $\Delta\varepsilon_2$ on. (c) If $n > 1$ and $s > \max\left(m, \rho\right)$, then between the
two strain ranges it is above that of the bulk for some dwell lengths and below it for others.

The proof is that of {{5.result:regions}}. In the steady cycle the homogeneous assessment is thus
conservative for the slice up to $\Delta\varepsilon_1$ and non-conservative from
$\Delta\varepsilon_2$ on, except where the two creep strains are equal.

The condition of part (a) is the same as $\Delta\varepsilon_1 \geq 2\varepsilon_{yB}$. If every
slice of a layer meets it, the homogeneous assessment is conservative for the whole layer in the
steady cycle up to two yield strains of the bulk, the strain range above which the bulk yields in
both directions. The data of Table 1 meet it, also with the highest modulus ratio of 1.52, at the
surface and in every slice of a layer with the grading of Fig. 6.

![**Fig. 6.** Bulk and layer under strain-controlled cycles with dwells, for the test cast. (a)
Response at a strain range of three bulk yield strains, for dwells of 10 000 h. The inset enlarges
the end of loading. Dashed: bulk. Dotted: surface slice, first cycle. Solid: surface slice, steady
cycle. The markers show the start of the dwell. Numbers, for the surface slice: loading (1), first
dwell (2), unloading to yield in compression (3), reloading (4) and later dwells (5). (b) Creep
strain of a slice per steady cycle relative to that of the bulk. Grey, up to the solid line: at most
that of the bulk. Hatched, from the dashed line on: at least that of the bulk. White: dependent on
the dwell length. Modulus and creep strength increase linearly with the yield stress (assumed).
Dash-dotted: surface of the layer. Dotted: two bulk yield strains.](artwork/fig-6.png){width=15cm}

## 5.3 Magnitude for a carburised layer

The limiting strain ranges were evaluated with the proof stresses and the exponent of the test cast,
$s = {{2.tau}}$, the modulus ratio of the boiler steel, $m = {{2.m}}$, and the creep rate of the
hollow specimen, $\rho = {{5.rho}}$. They are {{5.first_percent}} % and {{5.second_percent}} % for
the surface slice. They combine data from three sources and are not limits for the layer as a whole.
If the modulus and the creep strength increase linearly with the yield stress (assumed), the slices
of lower yield stress exceed the creep strain of the bulk before the surface does, just above two
bulk yield strains, which is {{5.both_ways}} % for this cast (Fig. 6b).

The limits depend on the data. A creep strength ratio of {{2.rho_low}} to {{2.rho_high}}, as
inferred from the solid bars, leaves $\Delta\varepsilon_1$ of the surface unchanged and raises
$\Delta\varepsilon_2$ to between {{5.second_low}} and {{5.second_high}} %. A modulus ratio of 1.52
lowers the two limits to {{5.high_first}} and {{5.high_second}} %. With the data of the boiler steel
both limits of the surface are {{7.second_limit}} %, and two bulk yield strains are
{{7.second_yield}} %. With an assumed hardening law instead of perfect plasticity, in which yielding
begins at 0.6 times the final strength, the surface reaches the creep strain of the bulk at
{{5.hard_low}} to {{5.hard_high}} %, depending on the dwell length.

At a strain range of six bulk yield strains, or {{5.six_percent}} %, the surface returns to its
yield stress in every cycle. It creeps {{5.surface_short}} % in each dwell of 1000 h and
{{5.surface_long}} % in each dwell of 10 000 h, so that {{5.used_up_short}} and {{5.used_up_long}}
such dwells use up the ductility of {{7.ductility}} %. The bulk creeps {{5.bulk_short}} and
{{5.bulk_long}} %, and the ratios are {{5.ratio_short}} and {{5.ratio_long}}. These values omit
primary creep. With that of [@companion-a-dwell], starting anew in each dwell, the bulk would creep
{{5.primary_short}} and {{5.primary_long}} %. The ratios would be at most {{5.primary_ratio_short}}
and {{5.primary_ratio_long}}, because the surface cannot creep more than its elastic strain at
yield.

*First dwells.* The surface can start its first dwell at its yield stress although it does not
return to it later. At three bulk yield strains it creeps {{5.first_dwell}} % in a first dwell of
10 000 h. The creep strain of all dwells of a slice until it first yields in compression is at most
its elastic strain at the start of the first one, as long as its stress remains tensile in the
dwells (by the argument of {{5.result:once}}). At two bulk yield strains this elastic strain is
{{5.both_ways}} %, or {{5.elastic_share}} % of the ductility of {{7.ductility}} %.

*Elastic follow-up.* The limiting strain ranges do not apply if the strain of the section increases
during the dwell, because the surrounding structure unloads elastically. {{5.result:excess}} bounds
the creep strain in each dwell for that case.

# 6. Discussion

## 6.1 Implications for assessment

Table 3 orders the cases by the criterion.

: **Table 3.** Homogeneous assessment of the creep damage of a carburised layer that is present
before loading. Rows 1 to 3: uniform layer that creeps no faster than the bulk, straight section,
layer and bulk in tension, constant load, applied once, creep rates that depend on stress only (no
primary creep). Rows 4 and 5: strain-controlled cycles with dwells, Norton creep with one exponent,
perfect plasticity.

| Loading | Stress ratio | Assessment | Correction | Basis |
|:----------------------|:----------------|:----------------|:----------------------|:-------------|
| 1. Bulk elastic on loading, not only below its proof stress | $\tau = m \leq \rho$ | conservative | none | Corollary 2(b) |
| 2. No yielding in the dwell | $\tau > \rho$ | can be exceeded, once | add $K\left(\sigma_L(0) - \sigma_L^{\ast}\right)$ to the creep strain | Corollary 2(a) |
| 3. Bulk with plastic strain on loading | $\tau > \rho$ | can be exceeded, once | add also $\varepsilon_p(P)$, if the bulk hardens with plastic strain and does not recover | Theorem 3 |
| 4. Cycles up to $2\varepsilon_{yB}$, $s \geq 2m - \min\left(m, \rho\right)$ in every slice | steady cycle: $\leq \min\left(m, \rho\right)$ | conservative in the steady cycle | add the elastic strain at the start of the first dwell, once | Corollary 4(a), {{5.result:once}} |
| 5. Cycles from $\Delta\varepsilon_2$ on, $s \geq \max\left(m, \rho\right)$ | steady cycle: $\geq \max\left(m, \rho\right)$ | not conservative, every cycle | calculate the layer with its own start-of-dwell stress | Corollary 4(b) |
| 6. Section that bends, tube | not covered | exceeded in one of five tubes | represent the layer | computed |

*Constant load.* For a section that remains straight, the plastic strain of the bulk on loading has
to be checked, and not its proof stress: for the boiler steel a plastic strain of {{7.onset}} % is
sufficient to raise $\tau$ above $\rho$. The homogeneous assessment can be used as it is only if the
tensile curve shows no plastic strain at the mean stress, the creep strength ratio is at least the
modulus ratio, and the creep rates depend on stress only (no primary creep). If one of the first two
conditions is not met, two strains are added once, before the creep strain is divided by the
ductility: the elastic strain that the layer sheds, and the plastic strain of the tensile curve at
the mean stress. If the stresses of the layer are not known, the mean stress $P$ can take the place
of $\sigma_L^{\ast}$, and for a layer that does not harden its yield stress that of $\sigma_L(0)$.
For the wall of Table 2 the correction covers the damage of the layer in every case, and at 160 MPa
with the lowest hardening it raises the assessment from {{7.assessed_160}} to {{7.corrected}},
against a computed damage of {{7.damage_160_high}}. Otherwise the layer has to be represented in the
analysis.

*Cycles.* The elastic strain to be added in row 4 is at most {{5.elastic_share}} % of the ductility
for the test cast. Beyond two bulk yield strains the layer has to be examined slice by slice,
because slices below the surface can exceed the bulk first. For perfect plasticity Eq.
({{5.ref:steady}}) gives the start-of-dwell stress of each slice.{>>This section says what an
assessor may do. Please check it against your experience, in particular whether two bulk yield
strains (0.26 % for the test cast, 0.17 % for the boiler steel, with proof stresses of the first
loading) is a useful limit for real boiler cycles, or whether it is exceeded so often that the
advice should begin with the range above it.<<}

## 6.2 Comparison with previous work

The results confirm, for the model of Section 5, the expectation of Hughes et al. [-@hughes2019]
that the homogeneous treatment is conservative at low strain ranges and not at high ones. The
numerical limit of approximately 0.3 % in [@chevalier2018] lies between two bulk yield strains and
the limit of the surface of Section 5.3.

Corollary 2 confirms the comparison of stress mismatches in [@chevalier2014b] for a uniform layer
under constant load, but not if the bulk yields in the dwell.

In cyclic tests with load-controlled dwells, carburised specimens tolerated larger creep strains
than a simple approach to carburisation predicts, which was attributed to the lower creep strain in
the layer [@r5r6news56]. This is consistent with a low initial stress ratio, but the stresses in
these tests are not reported. No published test at high strain ranges with strain-controlled dwells
was identified.

## 6.3 Limitations

*Tensile curve of the bulk.* Whether and by how much the assessment is exceeded under constant load
depends on the tensile curve of the bulk, which was assumed. Theorem 3 does not depend on its form,
but creep strain that hardens the bulk, or recovery that softens it, is not contained. The layer was
assumed elastic up to its proof stress. Plastic strain below it would lower $\tau$.

*Bending, multiaxial stress and geometry* are covered only by one computed tube, whose margin cannot
be transferred to other components.

*Creep behaviour.* Primary creep is not covered. If layer and bulk have the same primary creep at
equal stress, an assumed strain of 0.2 to 0.01 % at the mean stress, with a time constant of 300 h,
gives {{7.primary_low}} to {{7.primary_high}} times the assessment after 100 000 h in the wall at
120 MPa, although the bulk stays elastic. A cracked layer does not carry its share of the load, so
that the model applies up to initiation only.

*Ductility and fatigue.* If the minimum ductility does not cover the higher stress of the layer, the
damage is underestimated further. Fatigue damage is not considered.

*Cyclic plasticity.* The results for cycles are for perfect plasticity with the proof stresses of
the first loading. A higher yield stress of the bulk after cyclic hardening raises
$\varepsilon_{yB}$ and the limits with it. Yielding that begins below the proof stress lowers them
(Section 5.3). Load-controlled dwells within a plastic cycle are not treated.

*Material data.* The layers of the test cast were formed in the laboratory. The creep rate, the
modulus and the yield stress of the layer were not measured on the same material.

# 7. Conclusions

The conclusions apply to a carburised layer that is present before the load is applied, and to its
homogeneous assessment. Conclusions 1 to 4 are for a section that remains straight.

1. The criterion is the ratio of the stresses of layer and bulk at the start of a dwell. Under
   constant load the assessment is conservative if this ratio does not exceed that of the steady
   state. The conditions are a uniform layer that creeps no faster than the bulk at equal stress,
   tension in layer and bulk, and creep rates that depend on stress only and do not decrease with
   it.

2. If the ratio is higher, on the same conditions, the assessment can miss a creep strain once. If
   creep is the only inelastic strain in the dwell, this strain is at most an elastic strain,
   calculated from the initial and the steady-state stresses. If the bulk yields, at most its
   plastic strain at the mean stress has to be added, provided that its yield stress rises with its
   plastic strain and does not recover.

3. The assessment can be relied on only if the bulk stays elastic on loading, and a stress below its
   proof stress does not ensure this. In a straight wall of a boiler steel at 120 MPa, with a proof
   stress of the bulk of 131 MPa, the damage of the layer after 100 000 h was {{7.ratio_mid_120}}
   times the assessment for an elastic bulk, and {{7.smooth_120_low}} to {{7.smooth_120_high}} times
   for assumed smooth tensile curves. At 160 MPa it was {{7.ratio_mid_low}} to {{7.ratio_mid_high}}
   times for assumed linear hardening. Specimens that are carburised before a creep test and loaded
   above the yield stress of the bulk may fail in the layer early. Tests can decide this hypothesis
   only for a low creep strength ratio, in the computed bar below {{2.early_low}} to
   {{2.early_high}}.

4. Under strain-controlled cycles with dwells of one length, for Norton creep with one exponent and
   perfect plasticity, the assessment is conservative in the steady cycle up to two yield strains of
   the bulk, if the yield stress ratio $s$ of every slice is at least $2m - \min\left(m,
   \rho\right)$. The elastic strain at the start of the first dwell has to be added once. From a
   second limiting strain range on, the assessment is not conservative in any steady cycle for a
   slice with $s \geq \max\left(m, \rho\right)$. For the surface of the layer this limit was
   {{5.second_percent}} % with data combined from several sources, and slices below the surface can
   exceed the bulk from just above {{5.both_ways}} %.

5. The criterion does not cover bending. In a branched boiler tube with the measured creep rate of
   the layer and a layer modulus of 205 GPa the assessment was conservative for layers of
   {{7.tube_from}} to 1 mm, but it was exceeded for 0.0625 mm, although the initial stress ratio was
   below the creep strength ratio: the layer shed stress in the dwell.

# Appendix A. Proof of Theorem 3

The stress of the bulk beside a layer with the stress $\sigma_L$ is $\sigma_B = \left(P -
\phi\sigma_L\right)/\left(1 - \phi\right)$, because the load is constant. Let $p$ be the plastic
strain of the bulk and $a \geq 0$ its rate. Layer and bulk have the same rate of total strain, which
gives

{{2.eq:rate}}

*Stress of the layer.* At a stress of the layer below $\sigma_{\min}$ the bulk beside it creeps at
least as fast as the layer, by assumption. The right-hand side is then not negative, and the stress
of the layer does not decrease. It starts at or above $\sigma_{\min}$ and therefore never falls
below it.

*Stress and plastic strain of the bulk.* Since $\sigma_L \geq \sigma_{\min} \geq P$, the bulk
carries at most $P$. It creeps at most at its rate at $P$, which is $\dot{\varepsilon}_0$. It yields
only at a stress that has reached its yield stress, and this rises with its plastic strain. The
plastic strain therefore stays at or below $\varepsilon_p(P)$.

*Creep strain of the layer.* Integration of Eq. ({{2.ref:rate}}) from the start of the dwell gives

{{2.eq:integral}}

The first term is at most $\dot{\varepsilon}_0 t = c_0(t)$, the plastic strains are $p(t) \leq
\varepsilon_p(P)$ and $p(0) = \varepsilon_p\left(\sigma_B(0)\right)$, and $\sigma_L(t) \geq
\sigma_{\min}$. This is Eq. ({{2.ref:yield}}).
