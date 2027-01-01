"""Section 1: background, literature, objectives and contributions."""

from __future__ import annotations

from paperkit import Context, sig, steps, text

import tables
from facts import facts


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    return [
        "## Introduction {#sec:introduction}",
        "### Background",
        text(
            "Austenitic stainless steel components of advanced gas-cooled reactors (AGRs) and",
            "sodium-cooled fast reactors operate at temperatures at which creep limits their",
            "life. The creep properties of these steels differ between *casts*, the individual",
            "melts from which products are made. In the tests of the Oak Ridge National",
            "Laboratory on Type 304 stainless steel at 593 °C [@sikka1975; @mcafee1980] the",
            f"rupture life of the {f.results['casts']['number']} casts considered here differs by",
            f"a factor of up to {sig(f.spread['life'], 2)} at the same stress, the minimum creep",
            f"rate by a factor of up to {sig(f.spread['rate'], 2)}, and the creep ductility by a",
            f"factor of up to {sig(f.spread['ductility'], 2)}. A component is in general made of",
            "a cast on which no creep test was performed.",
        ),
        text(
            "Assessment procedures such as R5 [@r5; @ainsworth2006] calculate the creep damage",
            "of a component from creep laws and ductilities that are bounds or best estimates",
            "for the material specification. The scatter in the data is that of uniaxial tests",
            "under constant load. The scatter of the damage in a component differs from it,",
            "because the stress in a component redistributes and relaxes at a rate that itself",
            "depends on the cast.",
        ),
        "### Previous work",
        text(
            "Probabilistic creep assessments for AGR components propagate the scatter by Monte",
            "Carlo analysis [@holtbradford2012; @bradfordholt2013; @bradford2014; @zentuti2017;",
            "@zentuti2020]. A creep law is chosen, a distribution is fitted to each parameter, a",
            "correlation between the parameters is assumed, and the assessment is repeated many",
            "times. Zare Chavoshi et al. reviewed the practice in the nuclear sector",
            "[@chavoshi2021] and proposed a simplified procedure, in which the failure",
            "probability is read from a chart against a reference damage [@chavoshi2021design].",
            "The chart was derived from 188 Monte Carlo analyses of one benchmark problem",
            "according to Volume 2/3 of R5. Zare Chavoshi and Tagarielli replaced the repeated",
            "assessment by machine learning models that were trained on Monte Carlo analyses",
            "[@chavoshi2023]. Wang et al. combined a direct cyclic analysis with a neural",
            "network for the creep–fatigue failure of pressurised components [@wang2023]. In",
            "their examples the coefficient and the exponent of the creep law have normal",
            "distributions with a coefficient of variation of 0.1, and no correlation between",
            "them is stated [@wang2023thesis].",
        ),
        text(
            "The relaxation of the stress in the dwell is calculated numerically in the",
            "assessment according to R5 [@chavoshi2021design] and in the direct cyclic analysis",
            "[@wang2023thesis]. Two recent studies concern its effect on the reliability. Fu et",
            "al. considered",
            "a representative stress that depends on time in the creep reliability of components",
            "[@fu2024], and stress relaxation that depends on the number of cycles in the",
            "creep–fatigue reliability of nuclear components [@fu2026]. The influence of the",
            "material parameters was determined by numerical sensitivity analysis. In the",
            "assessment of an AGR tubeplate by Zentuti et al. [@zentuti2020] the ductility had",
            "the largest influence of 13 random inputs on the creep damage, followed by the",
            "creep rate.",
        ),
        text(
            "The correlation between the parameters has a strong effect. Bradford and Holt",
            "[@bradfordholt2013] assumed a coefficient between $-0.80$ and $-0.73$ for creep",
            "rate and rupture strength, and predicted approximately 7 times as many failures",
            "without it. Zentuti et al. [@zentuti2018] determined the rank correlation between",
            "average creep rate and ductility of Type 316H steel in 25 sets of tests, each at",
            "one temperature and stress. Its mean is 0.55 and its standard deviation 0.17. In",
            "their example an assumed correlation of 0.8 reduced the failure probability from",
            "9.6 % to 1.4 %. Tuck et al. [@tuck2021] reviewed probabilistic assessments",
            "according to Volume 2/3 of R5 and found that they are not reported consistently, in",
            "particular with respect to correlations.",
        ),
        text(
            "Nicolas et al. assessed the design rules of the ASME Code with a Monte Carlo",
            "analysis of the steady-state stress and a fitted distribution of the rupture life",
            "[@nicolas2021; @nicolas2021margin]. Creep rate and rupture life were treated as",
            "independent. The authors describe this as a significant defect, because a",
            "correlation between the minimum creep rate and the creep strength is almost",
            "certain. They state that the data often do not identify the cast in both",
            "measurements [@nicolas2021margin], and that simplified methods without extensive",
            "sampling are required before statistical approaches become practical",
            "[@nicolas2021]. Evans [@evans2024] showed that errors of measurement in both",
            "quantities distort the relation between rupture life and minimum creep rate that is",
            "obtained by linear regression. Other recent probabilistic models describe the",
            "scatter of test specimens [@chakraborty2021; @hossain2021].",
        ),
        text(
            "Attempts to explain the differences between casts, rather than to describe them",
            "statistically, relate the creep properties to a second property of the cast. Sikka et",
            "al. [@sikka1977] correlated rupture life and minimum creep rate of Type 304 and Type",
            "316 steel with the short-term tensile strength of each cast at the test temperature,",
            "and Wilshire and Scharning [@wilshire2008] normalised the stress by the tensile",
            "strength. These correlations refer to creep tests and not to components.",
        ),
        text(
            "Creep of bodies with random properties has been analysed for steady-state creep and",
            "small fluctuations [@broberg1978; @popov2012]. For general engineering models,",
            "bounds on a failure probability are available if the response is monotone in the",
            "random inputs [@derocquigny2009] or if its oscillation is limited [@owhadi2013].",
            "The best possible bounds on the distribution of a sum of two random variables with",
            "unknown dependence are known [@makarov1982; @rueschendorf1982; @frank1987], as are",
            "distribution-free statements on the next observation [@vovk2022] and on a share of",
            "the population [@wilks1941].",
        ),
        "### Research gap",
        text(
            "In the component assessments cited, the scatter is propagated by repeated analysis,",
            "by a chart derived from such analyses or by a surrogate model. The result is a",
            "failure probability for the assumed distributions and the assumed correlation. It",
            "does not show why the scatter of the damage differs from that of the creep tests,",
            "how the difference depends on the stress relaxation, or what remains valid if the",
            "distributions or the correlation are not known. Two gaps in the literature follow.",
        ),
        steps(
            "*Analytical relation.* No published source was identified that relates the scatter of "
            "creep tests between casts analytically to the scatter of the creep damage in a "
            "component.",
            "*Validity without assumed distributions.* No published source was identified that "
            "states which part of a probabilistic creep assessment remains valid without an "
            "assumed distribution and an assumed correlation.",
        ),
        text(
            "The present work addresses both. @tbl:gaps lists the open questions, the recent work",
            "on each and the results that address it under the assumptions of @sec:model. The",
            f"sensitivity in {n.name('heldbar')} and the results on creep rate and rupture life",
            f"after {n.name('strength')} assume in addition a single strength of each cast",
            "(@sec:strength).",
        ),
        tables.gaps(n),
        "### Objectives and contributions",
        text(
            "The objective of the present work is an analytical model for the variability of",
            "creep damage between casts, with all theorems formally proved, and its",
            "comparison with tests. A result is described as *new* if it was not found in the",
            "sources consulted (@sec:limits). The contributions are as follows.",
        ),
        steps(
            "*Two ratios for each cast.* A cast is described by the ratios of its rupture life "
            "and of its creep ductility to those of a reference material. Under steady loads a "
            "single solution for the reference material gives the damage of every cast "
            f"({n.name('cast')}). The underlying scaling of time is known.",
            "*Scatter of the damage.* If the mean damage rate at the position considered does "
            "not increase with time in the reference material, the damage of two casts differs "
            "by a factor between the inverse ratio of their lives and the inverse ratio of "
            f"their ductilities ({n.name('between')}). A single number, the damage rate divided "
            "by the mean damage rate, determines the weights of the two "
            f"({n.name('weights')}). Under the same condition the variance of the logarithm of the "
            "damage is at most the sum of the variances of the logarithms of life and ductility "
            f"({n.name('variance')}). If the damage follows a power of time "
            f"it is given by these variances and their covariance ({n.name('power')}).",
            "*Origin of the scatter.* If each cast has a single strength, the model predicts "
            "the ratios between the scatter of life, creep rate and ductility, whether a slightly "
            "stronger cast has the higher damage in a component, and a power of time for which "
            "all casts have the same damage "
            f"({n.name('testscatter')} to {n.name('scatter')}). For a bar held at constant strain "
            "the stress and the final sensitivity of the damage to strength are given in closed "
            f"form ({n.name('heldbar')}). If the mean damage rate does not increase and a higher "
            "strength raises the life and lowers the ductility of a cast, the failure "
            "probability is bounded by the share of casts at or beyond two limits of strength "
            f"({n.name('failure')}).",
            "*Untested casts without an assumed distribution.* If the mean damage rate does not "
            "increase, the damage of all components made of an untested cast is bounded, with a "
            "stated probability, by the scatter of the tested casts, provided that the untested "
            f"cast is exchangeable with them ({n.name('untested')}). With the bounds of "
            "[@cakstins2026g] this extends to variable loads and to creep laws that are not "
            f"multiples of one another ({n.name('component')}).",
            "*Unknown dependence.* The highest failure probability for any dependence between "
            f"creep rate and ductility is obtained from one solution ({n.name('anylink')}). A "
            "range of measured rank correlations that do not exclude it is given "
            f"({n.name('correlation')}), and for jointly lognormal variables the condition "
            "under which it is conservative for the failure probability to neglect a positive "
            f"correlation ({n.name('normal')}).",
            "*Comparison with tests.* The model is compared with six groups of published tests "
            "on Type 304 steel at 593 °C, against criteria that were fixed beforehand "
            "(@sec:comparison). One of the six comparisons fails.",
        ),
        "### Formal verification",
        text(
            "The theorems are proved in Lean 4, a proof assistant [@demoura2021], with the library",
            "Mathlib [@mathlib2020]. The statement and its proof are written in a formal language,",
            "and every step is checked by a small, fixed program. A result described as *proved*",
            "therefore holds for the model exactly as it is stated. A result described as",
            "*computed* rests on computer algebra or on a numerical solver, which were tested but",
            "not proved. The verification concerns the model and not the material: whether the",
            "model describes the steel can only be established by experiment. The proofs were",
            "generated by an AI model, as described in @sec:ai.",
        ),
    ]
