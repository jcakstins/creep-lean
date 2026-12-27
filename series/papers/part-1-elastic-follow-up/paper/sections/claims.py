"""Section 3: the results the paper leads with. Each is stated with its hypotheses and the
kind of evidence it rests on, with its size from the stored results where it has one. The
proofs in ordinary mathematics are in Appendix A (sections/appendix_proofs.py)."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    hours,
    percent_less,
    percent_more,
    sig,
    text,
)

import figures
import tables


def section(paper: Context) -> list:
    return [
        "## Results {#sec:claims}",
        text(
            "Throughout this section the creep law is Norton's with $n > 1$, the follow-up",
            "factor is constant, there is no primary load, and the ductility is @eq:smde",
            "without shelves, unless a result says otherwise. The constants $E$, $Z$, $A$, $C$,",
            "$sigma_0$ and the dwell length $T$ are positive. The Lean statements behind",
            "each result are named in its last line and listed in Appendix C. Appendix A has",
            "the proofs in ordinary mathematics. Numbers are for mean Type 316H data at",
            "550 °C taken from public documents (Appendix B).",
        ),
        *_master_curve(paper),
        *_maximum(paper),
        *_conservative_law(paper),
        *_constraint(paper),
        *_follow_up(paper),
    ]


def _master_curve(paper: Context) -> list:
    n, curve = paper.numbered, paper.results["master_curve"]
    return [
        "### A master curve of dwell damage {#sec:curve}",
        tb.equation(
            'dot(epsilon)_"ref" = (Z sigma_0)/(E T), quad '
            'd_"ref" = (Z sigma_0 \\/ E)/(epsilon_f (dot(epsilon)_"ref", sigma_0))',
            label="eq:ref",
        ),
        tb.equation(
            'd_c = d_"ref" Phi(x), quad '
            "Phi(x) = ((x^(1-n) - 1)/(n - 1))^(-n_1) integral_x^1 s^(q-1) dif s",
            label="eq:master",
        ),
        n.statement(
            "master-curve",
            """Let $f(sigma) = A sigma^n$ with $A > 0$ and $n > 1$, let $E$, $Z$, $sigma_0$,
            $T$ and $C$ be positive, and let the ductility be @eq:smde. With the reference
            strain rate and the reference damage of @eq:ref, the damage of the dwell is
            @eq:master.""",
        ),
        text(
            "The reference damage is the strain that the follow-up can supply,",
            "$Z sigma_0 \\/ E$, over the ductility at the average strain rate that would",
            "supply it in the dwell. It contains no creep coefficient. The creep",
            "coefficient, the follow-up factor, the start stress and the dwell length enter",
            "the damage only through the reference damage and the relaxation ratio. The",
            "proof substitutes $s = sigma_0 r$ in @eq:e1 and eliminates $A$ with",
            "@eq:norton at $t = T$. For a constant ductility $Phi(x) = 1 - x$, the",
            "lower-shelf estimate. Given the stress at the end of a dwell, from a relaxation",
            "calculation or a finite-element analysis, @eq:master gives the damage without",
            "an integration in time. As a check on the algebra and on the solver used in",
            f"Appendix B, {len(curve['norton_points'])} computed Norton dwells lie on the",
            f"curve to {sig(curve['largest_gap_from_curve'] * 1e9, 1)} parts in $10^9$",
            "(@fig:master).",
        ),
    ]


def _maximum(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    curve = results["master_curve"]
    worst, peak = curve["worst_relaxation_ratio"], curve["peak"]
    low, high = curve["plateau"]
    highest_full = max(point["damage_over_reference"] for point in curve["full_model_points"])
    summary = curve["bound"]["summary"]
    variants = results["ductility_ranges"]["variants"]
    base = {row["constant"]: row for row in variants}["published curve"]
    cases = sum(model["cases"] for model in summary.values()) + sum(
        row["cases"] for row in variants
    )
    above = sum(model["above_bound"] for model in summary.values()) + sum(
        row["above_bound"] for row in variants
    )
    assert above == 0, "the text says that no computed case exceeded the bound"
    closest = max(
        [model["largest_damage_over_bound"] for model in summary.values()]
        + [row["largest_damage_over_bound"] for row in variants]
    )
    rows = tables.bound_rows(
        results, model="full law, primary creep restarted", follow_up=3.0, dwell=1500.0
    )
    below_shelf = [row["bound"] / row["lower_shelf_estimate"] for row in rows]
    over_mean = [row["bound"] / row["mean_law_damage"] for row in rows]
    return [
        "### One maximum, and a bound without a creep coefficient {#sec:bound}",
        tb.equation(
            "x^q (1 - x^(n-1)) = n_1 (n - 1) integral_x^1 s^(q-1) dif s",
            label="eq:root",
        ),
        tb.equation('d_c <= kappa d_"ref", quad kappa = Phi(x^*)', label="eq:kappa"),
        n.statement(
            "worst-case",
            "Let $n > 1$, $0 < n_1 < 1$ and $m_1 >= 0$.",
            """(i) @eq:root has exactly one solution $x^*$ in $(0, 1)$. It depends only on
            the exponents $n$, $n_1$ and $m_1$.""",
            """(ii) For all positive $E$, $Z$, $sigma_0$, $T$ and $C$, the damage of the
            dwell, as a function of the creep coefficient $A$, increases strictly up to one
            value $A^*$ and decreases strictly beyond it. A creep coefficient gives the most
            damage exactly when it relaxes the stress to $x^* sigma_0$ by the end of the
            dwell.""",
            """(iii) Hence @eq:kappa holds for every creep coefficient, with equality exactly
            when $sigma_T = x^* sigma_0$.""",
            """(iv) Now let only $n > 1$ and $0 < n_1 < 1 + m_1$. For each $A$ there is a dwell
            length beyond which the derivative of the damage with respect to $A$ is
            negative.""",
        ),
        tb.figure(
            figures.master_curve(results),
            caption=(
                "The master curve of dwell damage for n = 8.2, n₁ = 0.28 and m₁ = 0, with "
                "computed dwells for Norton creep (open circles, which the theorem covers) "
                "and for the full creep law with primary creep and a shelved ductility (grey "
                "points, which it does not). The dashed line is the curve for a ductility "
                "that does not depend on strain rate."
            ),
            label="fig:master",
        ),
        text(
            "For the base exponents of this paper, $n = 8.2$, $n_1 = 0.28$ and $m_1 = 0$,",
            f"$x^* = {sig(worst)}$ and $kappa = {sig(peak)}$. The maximum is flat: $Phi$ is",
            f"within 10 % of $kappa$ for $x$ between {sig(low, 2)} and {sig(high, 2)}. The",
            "theorem is for one Norton exponent over the whole relaxation and a ductility",
            "without shelves. With the public creep law, which has primary creep, and a",
            "shelved ductility, the computed points of @fig:master all lie below the curve,",
            f"the highest at {sig(highest_full)} of the reference damage. That is an",
            "observation in a solver, not a theorem.",
        ),
        tb.equation(
            'd_c <= min((Z sigma_0)/(E epsilon_L), kappa d_"ref" + (Z sigma_0)/(E epsilon_U))',
            label="eq:bound",
        ),
        tb.equation(
            '(epsilon_f (dot(epsilon)_"ref", sigma_0))/epsilon_L > '
            "kappa/(1 - epsilon_L \\/ epsilon_U)",
            label="eq:useful",
        ),
        n.statement(
            "shelves",
            """Let $d_c$ be the damage of the dwell for the ductility @eq:smde without
            shelves.""",
            """(i) For the R5 form of the ductility, with any $epsilon_L$, $C_2$ and $m_2$,
            the damage of the dwell is at most $d_c$.""",
            """(ii) For the ductility with constant shelves $epsilon_L > 0$ and
            $epsilon_U >= epsilon_L$, the damage of the dwell is at most
            $d_c + Z (sigma_0 - sigma_T) \\/ (E epsilon_U)$, and at most
            $Z (sigma_0 - sigma_T) \\/ (E epsilon_L)$.""",
            """(iii) Hence, if $0 < n_1 < 1$, $m_1 >= 0$ and $T > 0$, the damage of the dwell
            with constant shelves satisfies @eq:bound for every creep coefficient.""",
            """(iv) If $epsilon_U > epsilon_L$, the second term of @eq:bound is the smaller
            one exactly when @eq:useful holds, where $epsilon_f$ is @eq:smde without
            shelves.""",
            """(v) For any continuous non-decreasing creep law with $f(0) = 0$, any $sigma_0 >= 0$
            and any ductility that is at least $epsilon_L > 0$ throughout the dwell, the damage is
            at most the first term of @eq:bound.""",
        ),
        text(
            "The first term of @eq:bound is the lower-shelf estimate with the whole start",
            "stress taken as relaxed. The second is the result of this section. Neither",
            "needs a creep coefficient or a relaxation calculation: the inputs are the",
            "follow-up strain $Z sigma_0 \\/ E$, the dwell length, the creep exponent and a",
            "ductility curve, which may be any lower envelope of the data of this form. By",
            "@eq:useful the second term is the smaller one only when the ductility at the",
            "reference strain rate is far enough above the lower shelf. For $n_1 > 0$ that is",
            "so for short dwells and large follow-up factors.",
        ),
        text(
            "With the base curve at $Z = 3$ and 1500 h, the bound is",
            f"{percent_less(max(below_shelf))} to {percent_less(min(below_shelf))} % below",
            "the lower-shelf estimate for start stresses from 150 to 400 MPa, and",
            f"{sig(min(over_mean), 2)} to {sig(max(over_mean), 2)} times the damage computed",
            "with the mean creep law, which is the price of covering every creep rate",
            "(@tbl:bound). At 300 MPa it improves on the lower-shelf estimate for dwells",
            f"shorter than about {hours(float(sig(base['longest_useful_dwell'], 2)))} h. For",
            "the public creep law with primary creep, the largest damage over creep rates",
            f"from 0.01 to 1000 times the mean stayed below the bound in all {hours(cases)}",
            f"cases computed, the closest at {sig(closest, 2)} of it (Appendix B). That too",
            "is an observation. Every size in this paragraph depends on the lower shelf of",
            "the ductility, which is not measured at 550 °C (@sec:limits).",
        ),
    ]


def _conservative_law(paper: Context) -> list:
    n, results = paper.numbered, paper.results
    study = results["ductility_ranges"]
    variants = {row["constant"]: row for row in study["variants"]}
    rate_only = variants["cast BQ, rate only"]
    modified, shelved = (
        variants["cast BQ, stress-modified"],
        variants["cast BQ, stress-modified, shelved"],
    )
    steepest = max(
        (row for row in study["variants"] if row["constant"] == "stress exponent"),
        key=lambda row: row["value"],
    )
    grid = study["exponent_map"]["rate_exponent"]
    (line,) = (
        line
        for line in study["exponent_map"]["lines"]
        if (line["creep_exponent"], line["stress_exponent"]) == (8.2, 0.0)
    )

    def worst_at(rate_exponent: float) -> float:
        (index,) = (i for i, value in enumerate(grid) if abs(value - rate_exponent) < 1e-9)
        return line["worst_relaxation_ratio"][index]

    base_scatter = tables.scatter_rows(results, "primary creep restarted")
    band = study["scatter_band"]
    return [
        "### Which creep law is conservative {#sec:law}",
        text(
            "Creep rates scatter from cast to cast. Let the scatter move the creep",
            "coefficient $A$ and leave the ductility constants where they are. Which end of",
            "the band gives the most damage then depends on what the ductility is a",
            "function of. The supposition is a simplification: material properties do not",
            "scatter independently, and casts with high creep strains tend to have high",
            "ductility [@webster1994, Section 8.1.7].",
        ),
        tb.equation(
            "d_c = 1/(C A^(n_1)) integral_0^(A T) S(u)^p dif u, quad "
            "S(u) = (sigma_0^(1-n) + (n - 1) E/Z u)^(-1/(n-1))",
            label="eq:clock",
        ),
        tb.equation(
            "A (partial d_c)/(partial A) = T D(sigma_T) - n_1 d_c",
            label="eq:sens",
        ),
        n.statement(
            "clock",
            """(i) Let $phi$ be non-decreasing with $phi(sigma_"eq") = 0$ and
            $sigma_"eq" <= sigma_0$, let $0 < k_1 <= k_2$, and let $sigma_i$ be the dwell from
            $sigma_0$ for the creep law $k_i phi$. Then $sigma_1 (t) = sigma_2 (k_1 t \\/ k_2)$,
            and $k_1 integral_0^T g(sigma_1) dif t <= k_2 integral_0^T g(sigma_2) dif t$ for
            every $g$ that is non-decreasing and non-negative on $[sigma_"eq", sigma_0]$.""",
            """(ii) Hence, for a non-decreasing creep law $f$ and a ductility that is a positive
            function of stress only and does not rise with it, multiplying the creep law by a
            factor of one or more cannot reduce the damage of a dwell, without a primary load
            ($f(0) = 0$, $sigma_0 >= 0$) or with one ($f(sigma_"ss") >= 0$, $sigma_"ss" <=
            sigma_0$).""",
            """(iii) For Norton creep and the ductility @eq:smde, the stress is
            $sigma(t) = S(A t)$, the damage is @eq:clock, and its derivative with respect to
            the creep coefficient is @eq:sens, where $D(sigma_T)$ is the damage rate at the
            end of the dwell.""",
            "(iv) If $n_1 <= 0$ in (iii), the damage is non-decreasing in $A$.",
            """(v) With constant shelves $0 < epsilon_L < epsilon_U$, and if $n n_1 != m_1$,
            @eq:sens holds with the damage accumulated between the shelves in place of $d_c$
            in its last term. It also holds for a factor $k$ on a continuous, positive creep
            law with strain hardening (@eq:hardfloor), with or without a primary load, in place
            of $A$. The factor makes one history run $k$ times faster. The condition is that
            the stress stays positive and that @eq:smde equals $epsilon_L$ or $epsilon_U$ only
            for a set of instants of measure zero.""",
        ),
        text(
            "@eq:sens has one term for each effect of a faster creep law. It reaches",
            "further along the same stress history in the time available, which adds the",
            "damage rate at the end of the dwell times its length. It also raises the",
            "ductility at every instant, which removes the fraction $n_1$ of the damage. The",
            "condition $n n_1 != m_1$ in (v) says that the ductility changes as the stress",
            "relaxes. If it stayed at the edge of a shelf for the whole dwell, a faster and a",
            "slower law would not change it alike, and the damage could have no derivative.",
        ),
        n.statement(
            "conservative-law",
            """Let the ductility be @eq:smde with the same $C$, $n_1$ and $m_1$ for every
            creep coefficient $A$.""",
            f"""(i) *Ductility assigned to strain rate in the transition region,*
            $0 < n_1 < 1$ and $m_1 >= 0$. The damage has one maximum in $A$, where the
            stress relaxes to $x^* sigma_0$ ({n.name("worst-case")}). Of all creep
            coefficients from $A_1$ to $A_2 > A_1$, the greatest gives the most damage exactly
            when it leaves $sigma_T$ at or above $x^* sigma_0$, and the smallest exactly when
            it takes $sigma_T$ to $x^* sigma_0$ or below. So neither is always the worst.""",
            f"""(ii) *Ductility a function of stress only,* $n_1 = 0$, or any $n_1 <= 0$. The
            damage is non-decreasing in $A$: the fastest law is the worst. On the conditions of
            {n.name("clock")}(ii) the same holds for a factor on any non-decreasing creep law
            and any positive ductility that depends on stress only and does not rise with
            it.""",
            f"""(iii) *Damage rate a function of stress only,* $n_1 = 1$ and $m_1 >= 0$, which
            is the time-fraction rule with rupture time $C sigma^(-m_1)$; or any $n_1 >= 1$
            with $p >= 0$. The damage is non-increasing in $A$: the slowest law is the
            worst. For two creep laws that are non-decreasing in stress, with $f(0) = 0$
            and $sigma_0 >= 0$, the slower one leaves the higher stress at every instant
            ({n.name("ordering")}), so it gives at least as much damage for any damage
            rate that is a non-decreasing function of stress alone.""",
            """(iv) For one creep coefficient, the damage of every dwell depends on $C$,
            $n_1$ and $m_1$ only through $q = 1 + m_1 - n n_1$ and the product
            $C A^(n_1)$.""",
        ),
        text(
            "Parts (ii) and (iii) are the two familiar cases. Part (iii) is what a",
            "stress-based rule gives [@wen2016], and it is one line from @eq:sens: if",
            "$p >= 0$ the damage rate is lowest at the end of the dwell, so",
            "$T D(sigma_T) <= d_c$. Part (i), in between, was not found in the sources read.",
        ),
        text(
            "Part (iv) says why the choice between the three cannot be read from the tests",
            "of one cast. Under Norton creep the strain rate is a function of the stress,",
            "so a ductility written against strain rate can be rewritten against stress.",
            "Hales notes that under steady creep the descriptions of endurance by time and",
            "by strain to failure are interchangeable, and writes the ductility of his",
            "diffusion-controlled regime both against stress and against strain rate",
            "[@hales1994, Eqs 4, 9 and 10]. In that regime his cavity growth rate is",
            "proportional to stress and the rupture time inversely proportional to it",
            "[@hales1994, Eqs 7 and 8]. As a rupture time this is $n_1 = 1$, $m_1 = 1$, case",
            "(iii): the slowest law is the worst. As a ductility against strain rate it is",
            "$n_1 = (n - 1) \\/ n$, $m_1 = 0$, case (i), with",
            f"$x^* = {sig(worst_at(0.88), 2)}$ for $n = 8.2$. Both have $q = 2 - n$, so no",
            "test at one creep coefficient separates them (A.10 gives the steps).",
        ),
        text(
            "The cases differ only when the creep rate changes at a given stress: between",
            "casts, which is the scatter question itself, or through primary creep.",
            f"{n.name('conservative-law')}(i), and with it the turning point of",
            f"{n.name('worst-case')}, is therefore a property of a model that assigns the",
            "ductility to strain rate with one constant $C$ for fast and slow casts. It is",
            "an inference from that model, not a finding about the steel. Tests on casts of",
            "different creep strength at one stress would decide it. None was found.",
        ),
        tb.figure(
            figures.exponent_map(results),
            caption=(
                "The worst-case relaxation ratio x* (left) and the peak κ of the master curve "
                "(right) against the rate exponent n₁ of the ductility, for three creep "
                "exponents with m₁ = 0 and, dashed, for n = 8.2 with m₁ = 1. Case (ii) of "
                f"{n.name('conservative-law')} is the left edge and case (iii) the right."
            ),
            label="fig:exponents",
        ),
        text(
            "@fig:exponents shows how $x^*$ moves between the two limits. For $n = 8.2$ and",
            f"$m_1 = 0$ it is {sig(worst_at(0.28), 2)} at the base value $n_1 = 0.28$ of",
            f"this paper, {sig(worst_at(0.5), 2)} at $n_1 = 0.5$ and",
            f"{sig(worst_at(0.88), 2)} at $n_1 = 0.88$. The last two are the values that",
            "Hales gives: diffusion-controlled growth predicts $n_1 = (n - 1) \\/ n$, and",
            "experiment suggests about one half [@hales1994, p. 587]. For the published",
            "stress-modified exponents of one cast,",
            "$n_1 = 0.84$ and $m_1 = 4.3$ [@spindler2006],",
            "and the same creep exponent,",
            f"$x^* = {sig(modified['worst_relaxation_ratio'], 2)}$: the worst law is one slow",
            "enough to leave the stress almost unrelaxed.",
        ),
        text(
            "How much the choice matters depends on the shelves, because on a shelf case",
            "(ii) applies. With the public creep law and a creep-rate band of",
            f"{band[0]:g} to {band[1]:g} times the mean, the most damaging law of the band",
            "gave at most",
            f"{percent_more(tables.largest_ratio(base_scatter, follow_up=1.0))} % more damage",
            "than the fastest at $Z = 1$ and",
            f"{percent_more(tables.largest_ratio(base_scatter, follow_up=3.0))} % at $Z = 3$",
            f"with the base curve, {percent_more(rate_only['largest_worst_over_fastest'])} %",
            "with the published fit against strain rate for one cast, and",
            f"{percent_more(shelved['largest_worst_over_fastest'])} % with the stress-modified",
            "exponents and the shelves of that fit. It gave",
            f"{sig(steepest['largest_worst_over_fastest'], 2)} times the damage when a stress",
            f"exponent $m_1 = {steepest['value']:g}$ was added to the base curve (computed;",
            "@tbl:ductility, @tbl:castbq).",
            "The stress-modified fit as published has no shelves, and the factor of",
            f"{sig(modified['largest_worst_over_fastest'], 2)} computed with it has no",
            "meaning as a size.",
        ),
    ]


def _constraint(paper: Context) -> list:
    n, study = paper.numbered, paper.results["constraint"]
    rate, modified = study["cases"]
    assert (rate["name"], modified["name"]) == ("rate", "stress_modified")
    held = [
        case["held_mean_stress"]["spindler_rate_dependent"]["critical"] for case in (rate, modified)
    ]
    return [
        "### A mean stress that does not relax {#sec:constraint}",
        text(
            "The results above take the multiaxial ductility factor as constant. Creep",
            "relaxes the equivalent stress and can leave a mean stress that the surrounding",
            "material holds. Let the mean stress have one part proportional to the",
            "equivalent stress $sigma$ and one part $sigma_h >= 0$ that is held. A factor of",
            "the exponential kind,",
            "$exp[alpha (1 - sigma_1 \\/ sigma) + beta (1\\/2 - 3 sigma_m \\/ (2 sigma))]$",
            "with $sigma_1$ the maximum principal and $sigma_m$ the mean stress",
            "[@spindler2004], is then a constant times $exp(-lambda sigma_h \\/ sigma)$ with",
            "$lambda = alpha + 3 beta \\/ 2$ (derived in A.10), and the ductility of the",
            "dwell is",
        ),
        tb.equation(
            "epsilon_f = C dot(epsilon)_c^(n_1) sigma^(-m_1) exp(-a sigma_0 / sigma), quad "
            "a = (lambda sigma_h)/sigma_0",
            label="eq:held",
        ),
        tb.equation(
            'd_c = d_"ref" Phi_a (x), quad '
            "Phi_a (x) = ((x^(1-n) - 1)/(n - 1))^(-n_1) "
            "integral_x^1 s^(q-1) e^(a (1\\/s - 1)) dif s",
            label="eq:heldcurve",
        ),
        n.statement(
            "constraint",
            """Let $f(sigma) = A sigma^n$ with $A > 0$ and $n > 1$, let $E$, $Z$, $sigma_0$,
            $T$ and $C$ be positive, and let the ductility be @eq:held with $a >= 0$.""",
            """(i) The damage of the dwell is @eq:heldcurve, where $d_"ref"$ is @eq:ref
            evaluated with the ductility @eq:held. For $a = 0$ this is @eq:master.""",
            """(ii) If $n_1 < 1$ and $a >= 1 + m_1 - n_1$, the damage of the dwell is strictly
            increasing in the creep coefficient $A$ on $(0, oo)$.""",
            """(iii) If $n_1 <= 1$ and $a > 0$, the damage of the dwell is unbounded in $A$.
            In particular no bound of the form @eq:kappa holds.""",
            """(iv) If $0 < n_1 < 1$ and $m_1 >= 0$, there is one critical value $a_c$, with
            $0 < a_c <= 1 + m_1 - n_1$, that depends on the exponents only. The damage of the
            dwell is non-decreasing in $A$ on $(0, oo)$ exactly when $a >= a_c$.""",
        ),
        text(
            "As the equivalent stress relaxes, the ratio of mean to equivalent stress rises,",
            "which lowers the ductility. At $a >= q - 1$ this outweighs every other change of the",
            "ductility. It then falls through the whole dwell, and the strain that a faster law",
            "adds at the end is the most damaging strain. With enough constraint the",
            "fastest law is the worst for every rate exponent $n_1 < 1$, and with any",
            "constraint the bound @eq:kappa is lost for $n_1 <= 1$. Computed from",
            "@eq:heldcurve, the critical value of",
            f"part (iv) is $a_c = {sig(rate['critical_constraint'], 2)}$ for the base",
            f"exponents and {sig(modified['critical_constraint'], 2)} for the stress-modified",
            f"ones, with the creep exponents {rate['creep_exponent']:g} and",
            f"{modified['creep_exponent']:g}.",
            "With Spindler's constants for a rate-dependent ductility",
            f"($lambda = {study['sensitivities']['spindler_rate_dependent']:g}$) those are",
            f"held mean stresses of {100 * held[0]:.0f} % and {100 * held[1]:.0f} % of the",
            "start stress (@tbl:constraint). For scale, the mean stress of a uniaxial",
            "stress is one third of its equivalent stress.",
        ),
        text(
            "Three cautions. The held part $sigma_h$ is an input, zero at a free surface and",
            "wherever the stress components relax in proportion; how much a component holds is a",
            "question for a structural analysis. The exponential factor was fitted to biaxial",
            "tests in which the mean stress is at most two thirds of the equivalent stress",
            "[@spindler2004], and part (iii) uses it far beyond that: it says that the bound",
            "cannot be relied on, not that the damage is unlimited, and where a lower shelf",
            "applies to the multiaxial ductility the first term of @eq:bound still holds",
            f"({n.name('shelves')}(v)). And that triaxial stress states arise below the surface at",
            "stress concentrations and close to welds is known [@spindler2004]; what was not found",
            "in the sources read is the statement for one dwell. The literature on reheat cracking",
            "was not searched in any depth.",
        ),
    ]


def _follow_up(paper: Context) -> list:
    n = paper.numbered
    scan = paper.results["follow_up_scan"]
    restarted = scan["proportional_growth"]["primary_creep_restarted"]
    long = paper.results["follow_up_long_dwells"]
    public, primary = long["public_law"], long["primary_branch"]
    assert scan["non_decreasing"] == scan["cases"], "the text says there was no exception"
    assert public["smallest_no_relaxation_over_largest"] >= 1, "the text says so"
    assert primary["smallest_no_relaxation_over_largest"] >= 1, "the text says so"
    return [
        "### The follow-up factor {#sec:z}",
        text(
            "That a larger follow-up factor gives more creep damage, and that neglecting",
            "relaxation is safe, is published guidance [@ainsworth2006]. For the whole",
            "structure above shakedown, Ainsworth proved in 1977 that the cyclic stationary",
            "state does not depend on the initial residual stress and that the solution",
            "without creep bounds the creep energy dissipation in that state",
            "[@ainsworth1977]. Two statements for a single point, which hold during any",
            "dwell including the transient, were not found in the sources read. Both follow",
            "in a few lines from @eq:e1 and the ordering of two dwells (Appendix A).",
        ),
        n.statement(
            "direction",
            """Let $f(sigma) = A sigma^n$ with $A > 0$ and $n > 0$, let the ductility
            between its shelves be @eq:smde, and let $p = n (1 - n_1) + m_1$. Without shelves
            the damage rate is non-decreasing in stress exactly when $p >= 0$, that is when
            $n_1 <= 1 + m_1 \\/ n$. If $p >= 0$, the creep damage of a dwell is non-decreasing in
            the follow-up factor, for the ductility with constant shelves $epsilon_L, epsilon_U >
            0$ and for the R5 form with $epsilon_L, C_2 > 0$ and $m_2 >= 0$, with a primary load
            $0 <= sigma_"ss" <= sigma_0$ (the factor is then $Z_s$) or without one. The condition
            is sharp: for $n > 1$, $T > 0$, no shelves and no primary load, the damage is
            non-decreasing in $Z$ if and only if $p >= 0$.""",
        ),
        n.statement(
            "proportional",
            """Let $f$ be continuous and non-decreasing with $f(0) = 0$, and let $1 \\/ epsilon_f
            (f(s), s)$ be continuous and non-negative at the stresses $s$ that the dwells pass
            through. For constant factors $Z_1 <= Z_2$ and the same start stress $sigma_0 >= 0$ and
            dwell length, $d_c (Z_2) \\/ Z_2 <= d_c (Z_1) \\/ Z_1$.""",
        ),
        text(
            f"With {n.name('direction')}, a follow-up factor that is too large by a factor",
            "$r$ over-estimates the damage of a dwell by a factor between 1 and $r$. Every",
            "ductility exponent used in this paper satisfies $p >= 0$.",
            f"{n.name('proportional')} needs a creep law without hardening and no primary",
            "load: with the public creep law and primary creep restarted at each dwell, the",
            f"damage grew faster than $Z$ in {restarted['above_proportional']} of",
            f"{restarted['cases']} computed cases, by up to",
            f"{percent_more(restarted['largest_growth_over_proportional'])} %.",
        ),
        text(
            "**Strain hardening.** Let the creep rate $F(sigma, e)$ also depend on the creep",
            "strain $e$, which starts the dwell at $epsilon_0 >= 0$. With a primary load the",
            "dwell is",
        ),
        tb.equation(
            'D^+ sigma = -E/Z (F(sigma, e) - F(sigma_"ss", e)), quad D^+ e = F(sigma, e)',
            label="eq:hardfloor",
        ),
        text(
            "at every instant after the start. At the start the rate of primary creep can be",
            "infinite. The creep strain of the dwell is positive as soon as it has started.",
        ),
        n.statement(
            "primary-hardening",
            """(i) *No primary load.* Let the creep rate be the larger of a primary rate $A sigma^n
            \\/ e^m$ and a secondary rate $B sigma^k$, with $A, B > 0$, $1 <= k <= n$ and $m >= 0$,
            and let $sigma_0 > 0$. The creep rate at every instant after the start is
            non-decreasing in $Z$. So is the damage of the dwell for the ductility @eq:smde with
            constant shelves $epsilon_L, epsilon_U > 0$, $n_1 <= 1$ and $m_1 >= 0$.""",
            """(ii) *With a primary load.* Let $sigma_"ss" <= sigma_0$. For creep strains
            $e > epsilon_0$ let the creep rate $F(sigma, e)$ be non-decreasing in stress at every
            stress. For $sigma >= sigma_"ss"$ and $e > epsilon_0$ let it be positive, and
            continuous in stress and creep strain together, and let $F(sigma, e)$ and
            $F(sigma, e) - F(sigma_"ss", e)$ be non-increasing in $e$. The creep strain and the
            stress are at every instant non-decreasing in $Z$. So is the damage, if
            the ductility is a positive and continuous function of stress only that does not
            rise with it. The law of part (i) has these properties for $sigma_"ss" > 0$. So
            has a rate $a(sigma) \\/ c(e)$ with $a$ and $c$ continuous and non-decreasing,
            $a(sigma_"ss") > 0$, and $c(e) > 0$ for $e > epsilon_0$.""",
            """(iii) With a primary load and a ductility that depends on strain rate, the
            damage can fall as $Z$ rises. It does so for the creep rate $sigma^2 \\/ e$ and a
            ductility equal to the creep rate between two constant shelves.""",
        ),
        text(
            "Parts (i) and (ii) cover the public creep law @eq:rccmr, which is the law of part",
            "(i) with $n = a_3 \\/ a_2$ and $k = a_5$ (A.10). It satisfies $1 <= k <= n$ and",
            "$m >= 0$ at every temperature of its table. The reason for part (iii) is that a",
            "dwell that stays at a high stress uses up its primary creep fast, at a high",
            "ductility. A dwell with a small $Z$ relaxes at once to the primary stress and then",
            "takes almost the same creep strain slowly, at a low ductility. Secondary creep and",
            "the shelves of the ductility both work against this. In dwells of 30,000 to",
            "300,000 h with the public creep law over the band of creep rates, primary",
            "stresses of 60 to 150 MPa and $m_1$ from 0 to 2, the",
            f"damage fell in {public['falling']} of {public['cases']} cases, by at most",
            f"{100 * (1 - public['worst']['lowest_over_earlier']):.1f} %. With the primary",
            "branch of that law on its own and a ductility without shelves it fell by up to",
            f"{100 * (1 - primary['worst']['lowest_over_earlier']):.0f} %. In the",
            f"{scan['cases']} cases with dwells of up to 10,000 h it never fell. Neglecting",
            "relaxation gave the most damage in every case.",
        ),
    ]
