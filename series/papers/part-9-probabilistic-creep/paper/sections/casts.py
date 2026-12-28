"""Section 5: untested casts, without an assumed distribution."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Distribution-free bounds for untested casts {#sec:casts}",
        "### Ranks of the tested casts",
        text(
            "The number of casts with creep tests is of the order of 20. The tails of a",
            "distribution fitted to so few casts are extrapolations. This section requires no",
            "distribution. In this section and in the probabilities quoted from it, $m$, $n$ and",
            "$p$ are numbers of casts and not exponents. A *score* is a number assigned to each",
            "cast by a rule that is fixed before the tests, for example the scatter factor of",
            "@eq:factor. A higher score is less favourable. The scores of a group of casts are",
            "*exchangeable* if every permutation of the casts has the same joint distribution,",
            "that is, if the order in which the casts are taken carries no information.",
        ),
        n.statement(
            "next",
            """Scores of casts drawn independently from one population are exchangeable. Let the
            scores of $m + p$ casts be exchangeable, of which the first $m >= 1$ are tested. If $p =
            1$, the probability that the score of the untested cast exceeds the $j$-th highest
            tested score is at most $j \\/ (m + 1)$ for each $j <= m$. For any $p$, the probability
            that at least one of the $p$ untested casts has a score above the highest tested score
            is at most $p \\/ (m + p)$.""",
        ),
        proof(
            text(
                "All permutations are equally likely, so that the untested cast occupies each rank",
                "with the same probability, apart from ties, which only reduce the probability of",
                "exceedance. The highest of $m + p$ scores is one of the $p$ untested ones with",
                "probability at most $p \\/ (m + p)$, if ties are assigned to the tested casts.",
            )
        ),
        text(
            "This is the principle of conformal prediction [@vovk2022]. With 19 tested casts the",
            "probability for one further cast is at most 5 %. The probability refers to the",
            "selection of all 20 casts. A statement with *confidence* separates the tested casts",
            "from the population.",
        ),
        n.statement(
            "confidence",
            """Let $m >= 1$ casts be drawn independently from a population and tested, and let $0
            <= epsilon <= 1$. The probability that more than the share $epsilon$ of the population
            has a score above the highest tested score is at most $(1 - epsilon)^m$.""",
        ),
        proof(
            text(
                "Let $A$ be the set of the scores above which more than the share $epsilon$ of",
                "the population lies. With every score, $A$ contains all lower ones, so that a",
                "cast has a score in $A$ with probability at most $1 - epsilon$. If more than",
                "the share $epsilon$ lies above the highest tested score, this score and all",
                "other tested scores are in $A$. The $m$ draws are independent.",
            )
        ),
        text(
            "This is the one-sided tolerance limit of Wilks [@wilks1941]. A share of 5 % with 95",
            "% confidence requires 59 casts by this limit, because $0.95^59 < 0.05 <= 0.95^58$.",
            "The following result limits what can be obtained from the scores of few casts by",
            "any rule.",
        ),
        n.statement(
            "norule",
            """Consider any rule that converts the scores of $m$ tested casts into a limit, and any
            $eta > 0$. There is a population with finitely many scores, all positive, for which the
            score of the next cast exceeds the limit with a probability of at least $1 \\/ (m + 1) -
            eta$, if all $m + 1$ casts are drawn independently.""",
        ),
        proof(
            text(
                "The population is constructed from the given rule. It has $N >= 1 \\/ eta$",
                "equally likely scores, each of which is higher than every limit that the rule",
                "gives for tested scores below it. The limit is then exceeded whenever the next",
                "cast has the single highest score of the $m + 1$ casts. The probability of this",
                "is $1\\/N sum_(i = 0)^(N - 1) (i\\/N)^m >= integral_0^1 x^m dif x - 1\\/N =",
                "1\\/(m + 1) - 1\\/N$.",
            )
        ),
        text(
            "Without an assumption on the population, 19 casts therefore cannot support a",
            "probability of exceedance below 5 %. Lower probabilities quoted in assessments rest",
            "on the assumed form of the distribution and not on the tests.",
        ),
        "### Components of an untested cast",
        n.statement(
            "untested",
            """The scatter factors $f_i = max(1 \\/ k_i, 1 \\/ y_i)$ of $m + 1$ casts, with $k_i,
            y_i > 0$, are exchangeable, and the first $m$ casts are tested. Any number of
            components with steady loads, temperatures and thermal strains are made of the last
            cast. For the component $c$ let $D_c (t)$ be the damage
            at the position considered in the reference material, which does not decrease for $t >
            0$ while $D_c (t) \\/ t$ does not increase, and let $T_c > 0$ be the time of interest.
            Then for each $j <= m$ the probability that the damage of at least one component
            exceeds""",
            """$display(f_((j)) thin D_c (T_c) ,)$""",
            """with the $j$-th highest scatter factor $f_((j))$ of the tested casts, is at most $j
            \\/ (m + 1)$.""",
        ),
        proof(
            text(
                f"By {n.name('between')} with the reference material as the first cast, the damage",
                "of the last cast is at most $f_(m + 1) D_c (T_c)$ in every component. An",
                "exceedance in any component thus implies $f_(m + 1) > f_((j))$, and",
                f"{n.name('next')} applies.",
            )
        ),
        text(
            "The bound on the probability does not increase with the number of components,",
            "because an exceedance in any of them requires the single event that the cast is",
            "less favourable than the tested ones. The assessment consists of one analysis of",
            "each component with the reference material and one factor for all components.",
        ),
        "### Band of creep laws {#sec:band}",
        text(
            f"{n.name('untested')} assumes constant ratios and steady loads. If the creep laws",
            "of the casts differ in form, or if the loads vary, the bound on a damage measure",
            "derived in [@cakstins2026g] can be used instead. The component is a finite element",
            "model for small strains, with the integration points $i$, their volumes $phi_i > 0$",
            "and symmetric, positive definite elastic constants that do not vary with time. The",
            "total strain is the sum of the elastic, thermal and creep strains, and the material",
            "does not yield.",
            "Loads and thermal strains may vary with time, and so may the temperature if its",
            "effect on the elastic constants is neglected. A *band of width* $l$ specifies, for",
            "each point and time, the admissible combinations of stress $sigma$, creep rate",
            "$dot(c)$ and damage rate $d$. A cast *stays in the band* if its stress, creep rate",
            "and damage rate at every point and time are such a combination. The damage measure",
            "is $integral_0^T sum_i phi_i w_i d_i dif t$ with weights $w_i$ that select a",
            "region.",
        ),
        text(
            "A *trial solution* is a solution $hat(sigma), hat(c)$ for any creep law, with the",
            "same elastic constants, loads and thermal strains, which may start with a creep",
            "strain $hat(c) (0)$. Let $q > 0$, and let $g_i (t)$ be numbers with",
        ),
        tb.equation(
            "(hat(sigma)_i - sigma) : (dot(c) - dot(hat(c))_i) + q thin w_i d <= g_i (t)",
            label="eq:gap",
        ),
        text(
            "for all combinations $sigma, dot(c), d$ of the band, where the colon denotes the sum",
            "of the products of the tensor components. The *bound of the trial",
            "solution* is",
        ),
        tb.equation(
            "Omega = 1/q (integral_0^T sum_i phi_i g_i dif t + cal(W)_0) ,",
            label="eq:trial",
        ),
        text(
            "where $cal(W)_0$ is the elastic energy of the residual stress that the creep strain",
            "$hat(c) (0)$ alone would cause in the unloaded component.",
        ),
        n.statement(
            "component",
            """All casts are free of creep strain at the start. (i) The damage measure of every cast
            that stays in the band of width $l$ is at most the bound $Omega$ of any trial solution
            for this band. For (ii) to (iv), consider any family of components, each with its own
            geometry, loads and temperatures, and a trial solution for each component and width,
            with the bound $Omega_c (l)$. The *score* of a cast is a width such that in every
            component of the family, and in every combination with other casts, the cast stays in
            every band at least as wide. (ii) If the
            scores of $m + 1$ casts are exchangeable and the components are made of the last one,
            the probability that a damage measure exceeds $Omega_c (l_((j)))$ in at least one
            component is at most $j \\/ (m + 1)$, with the $j$-th highest score $l_((j))$ of the
            first $m$ casts, $j <= m$. (iii) If the scores of $m + p$ casts are exchangeable, $m >=
            1$, and the components are made of the last $p$, in any combination, the probability
            that a damage measure exceeds $Omega_c (l_((1)))$ in at least one component is at most
            $p \\/ (m + p)$. (iv) If $m >= 1$ tested casts are drawn independently from a population
            and $0 <= epsilon <= 1$, the probability that more than the share $epsilon$ of the
            population exceeds $Omega_c (l_((1)))$ in at least one component is at most $(1 -
            epsilon)^m$.""",
        ),
        proof(
            text(
                "(i) Let $cal(W)$ be the elastic energy of the difference between the stresses",
                "of the trial solution and the cast. Both are in equilibrium with the same",
                "loads, so that $dot(cal(W)) = sum_i phi_i (hat(sigma)_i - sigma_i) : (dot(c)_i",
                "- dot(hat(c))_i) <= sum_i phi_i g_i - q sum_i phi_i w_i d_i$ by @eq:gap.",
                "Initially $cal(W) = cal(W)_0$, and $cal(W) >= 0$ at the end. Integration gives",
                "the bound. (ii) to (iv) An exceedance implies by (i) that a cast did not stay",
                "in the band, and hence that its score is above the tested one.",
                f"{n.name('next')} and {n.name('confidence')} give the probabilities.",
            )
        ),
        text(
            "The damage rate can be tied to the creep rate in the band, so that a cast which",
            "creeps fast and has a high ductility is not combined with the low ductility of",
            "another cast. The bands of all widths must be fixed before the tests. The envelope",
            "of the creep laws of the tested casts is not such a band: if the creep laws cross,",
            "the probability that an untested cast lies outside the envelope at one of several",
            "stresses can exceed $1 \\/ (m + 1)$. A score can be obtained from creep tests only",
            "on the assumption that the band also contains the behaviour of the cast in the",
            "component. In part (iii) the components may consist of several casts, such as the",
            "two sides of a weld or all pipes of a plant.",
        ),
        n.statement(
            "unpaired",
            f"""Let the creep rate be measured on $m$ casts and the ductility on $n$ other casts,
            and let the band of {n.name("component")} have two widths $l$ and $l'$. The scores in
            creep rate of the first group and the untested cast are exchangeable, and so are the
            scores in ductility of the second group and the untested cast. The untested cast is free
            of creep strain at the start and stays, in every component of the family, in every band
            whose widths are at least its two scores. Then, whatever the dependence between its two
            scores, the probability that a damage measure of the untested cast exceeds $Omega_c
            (l_((i)), l'_((j)))$ in at least one component is at most""",
            """$display(i/(m + 1) + j/(n + 1) ,)$""",
            """with the $i$-th highest score in creep rate, $i <= m$, and the $j$-th highest score
            in ductility, $j <= n$, of the tested casts.""",
        ),
        proof(
            text(
                f"By part (i) of {n.name('component')} an exceedance implies that one of the two",
                "scores of the untested cast is above the corresponding tested score.",
                f"{n.name('next')} bounds the probability of each event, and the probability that",
                "at least one occurs is at most the sum.",
            )
        ),
        text(
            "If both properties are measured on the same casts and combined in one score, such",
            f"as the scatter factor in {n.name('untested')}, one test programme supports the",
            "probability $1 \\/ (m + 1)$. If they are measured on different casts the",
            "probabilities add.",
        ),
    ]
