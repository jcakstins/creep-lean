"""Section 3: the principal results. Each is stated with its hypotheses and the kind of
evidence it rests on, with numerical values from the stored results where they exist. The
proofs in ordinary mathematics are in Appendix A (sections/appendix_proofs.py)."""

from __future__ import annotations

import math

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
from tables import lower, upper


def _percent_at_most(ratio: float) -> str:
    """A ratio as the percentage it is above one, to one decimal and rounded up."""
    return f"{math.ceil(1000 * (ratio - 1) - 1e-6) / 10:.1f}"


def section(paper: Context) -> list:
    return [
        "## Theoretical results {#sec:claims}",
        text(
            "Throughout this section the creep law is Norton's with $n > 1$, the follow-up",
            "factor is constant, there is no primary load, and the ductility is @eq:smde",
            "without shelves, unless stated otherwise in a result. The constants $E$, $Z$, $A$,",
            "$C$, $sigma_0$ and the dwell length $T$ are positive. The Lean statements behind",
            "each result are named in its last line and listed in Appendix C. The proofs in",
            "ordinary mathematics are given in Appendix A. Numerical values are for mean Type",
            "316H data at 550 °C taken from public documents (Appendix B).",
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
        "### Master curve of dwell damage {#sec:curve}",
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
            "The reference damage is the creep strain that elastic follow-up supplies on",
            "complete relaxation, $Z sigma_0 \\/ E$, divided by the ductility at the start",
            "stress and at the strain rate that would supply this strain uniformly over the",
            "dwell. It contains no creep coefficient. The creep coefficient, the follow-up",
            "factor, the start stress and the dwell length affect the damage only through the",
            "reference damage and the relaxation ratio. In the proof, $s = sigma_0 r$ is",
            "substituted in @eq:e1 and $A$ is eliminated with @eq:norton at $t = T$. For a",
            "constant ductility $Phi(x) = 1 - x$, which is the lower-shelf estimate. If the",
            "stress at the end of a dwell is known from a relaxation calculation or a finite",
            "element analysis, @eq:master gives the damage without an integration in time. As a",
            "verification of the algebra and of the solver used in Appendix B,",
            f"{len(curve['norton_points'])} computed Norton dwells agree with the curve to",
            f"{upper(curve['largest_gap_from_curve'] * 1e9, 1)} parts in $10^9$ (@fig:master).",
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
    # The dwells of the base curve are among those of the full creep law, so they count once.
    restarted = summary["full law, primary creep restarted"]
    assert base["largest_damage_over_bound"] == restarted["largest_damage_over_bound"]
    counted = (*summary.values(), *(row for row in variants if row is not base))
    cases = sum(study["cases"] for study in counted)
    above = sum(model["above_bound"] for model in summary.values()) + sum(
        row["above_bound"] for row in variants
    )
    assert above == 0, "the text says that no computed case exceeded the bound"
    closest_on_base = max(model["largest_damage_over_bound"] for model in summary.values())
    tightest = max(variants, key=lambda row: row["largest_damage_over_bound"])
    closest = tightest["largest_damage_over_bound"]
    assert tightest["constant"] == "cast BQ, stress-modified", "the text names this curve"
    assert closest > closest_on_base, "the text calls it the largest of all cases"
    rows = tables.bound_rows(
        results, model="full law, primary creep restarted", follow_up=3.0, dwell=1500.0
    )
    below_shelf = [row["bound"] / row["lower_shelf_estimate"] for row in rows]
    over_mean = [row["bound"] / row["mean_law_damage"] for row in rows]
    return [
        "### Maximum damage and bound independent of the creep coefficient {#sec:bound}",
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
            value $A^*$ and decreases strictly beyond it. A creep coefficient gives the greatest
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
                "Master curve of dwell damage for n = 8.2, n₁ = 0.28 and m₁ = 0. Open circles: "
                "computed dwells for Norton creep, which are covered by the theorem. "
                "Crosses: computed dwells for the full creep law with primary creep and a "
                "ductility with shelves, which are not covered. Dashed line: curve for a "
                "ductility that is independent of strain rate."
            ),
            label="fig:master",
        ),
        text(
            "For the base exponents adopted here, $n = 8.2$, $n_1 = 0.28$ and $m_1 = 0$,",
            f"$x^* = {sig(worst)}$ and $kappa = {sig(peak)}$. The maximum is flat: $Phi$ is",
            f"within 10 % of $kappa$ for $x$ between {upper(low)} and {lower(high)}.",
            "The theorem applies to one Norton exponent over the entire relaxation and a ductility",
            "without shelves. For the public creep law, which includes primary creep, and a",
            "ductility with shelves, all computed points of @fig:master lie below the curve,",
            f"the highest at {sig(highest_full)} times the reference damage. This is an",
            "observation in the numerical solutions and not a theorem.",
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
            "The first term of @eq:bound is the lower-shelf estimate for complete relaxation of",
            "the start stress. The second term is the result of this section. Neither requires a",
            "creep coefficient or a relaxation calculation. The input consists of the start",
            "stress, the follow-up strain $Z sigma_0 \\/ E$, the dwell length, the creep exponent",
            "and a ductility curve,",
            "which may be any lower envelope of the data of this form. By @eq:useful the second",
            "term is the smaller one exactly if @eq:smde, at the reference strain rate and the",
            "start stress, exceeds a certain multiple of the lower shelf, which is",
            f"{sig(base['ductility_over_shelf_needed'], 2)} for the base curve. For $n_1 > 0$",
            "this is the case for short dwells and large follow-up factors.",
        ),
        text(
            "For the base curve with $Z = 3$ and a dwell of 1500 h, the bound is",
            f"{percent_less(max(below_shelf))} to {percent_less(min(below_shelf))} % below the",
            "lower-shelf estimate for start stresses from 150 to 400 MPa. Since it covers every",
            f"creep rate, it is {sig(min(over_mean), 2)} to {sig(max(over_mean), 2)} times the",
            "damage computed with the mean creep law (@tbl:bound). At 300 MPa it improves on the",
            "lower-shelf estimate for dwells shorter than about",
            f"{hours(float(sig(base['longest_useful_dwell'], 2)))} h. These values depend on the",
            "lower shelf of the ductility, which has not been measured at 550 °C (@sec:limits).",
        ),
        text(
            "The bound was also compared with numerical solutions for each creep law considered",
            "and, for the public creep law with primary creep, for each ductility curve of",
            "Appendix B. The largest damage over creep rates from 0.01 to 1000 times the mean",
            f"remained below the bound in all {hours(cases)} cases computed. The largest value was",
            f"{sig(closest, 2)} times the bound, for the stress-modified ductility of one cast",
            "without shelves, and",
            f"{sig(closest_on_base, 2)} for the base curve. With primary creep this is an",
            "observation and not a theorem.",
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
        "### Conservative creep law of a scatter band {#sec:law}",
        text(
            "Creep rates scatter from cast to cast. The scatter is assumed to affect the creep",
            "coefficient $A$ and to leave the ductility constants unchanged. The end of the band",
            "that gives the greatest damage then depends on the variables of the ductility model.",
            "The assumption is a simplification: material properties do not scatter",
            "independently, and casts with high creep strains tend to have high ductility",
            "[@webster1994, Section 8.1.7]. In @eq:clock, $S$ is the stress of the Norton dwell",
            "@eq:norton as a function of $u = A t$.",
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
            every $g$ that is non-negative on $[sigma_"eq", sigma_0]$ and for which the integral of
            $g(sigma_2)$ exists.""",
            """(ii) Hence, for a non-decreasing creep law $f$ and a ductility that is a positive
            and continuous function of stress only, multiplying the creep law by a
            factor of one or more cannot reduce the damage of a dwell, without a primary load
            ($f(0) = 0$, $sigma_0 >= 0$) or with one ($f(sigma_"ss") >= 0$, $sigma_"ss" <=
            sigma_0$). The ductility may increase or decrease with stress.""",
            """(iii) For Norton creep and the ductility @eq:smde, the stress is
            $sigma(t) = S(A t)$, the damage is @eq:clock, and its derivative with respect to
            the creep coefficient is @eq:sens, where $D(sigma_T)$ is the damage rate at the
            end of the dwell.""",
            "(iv) If $n_1 <= 0$ in (iii), the damage is non-decreasing in $A$.",
            """(v) With constant shelves $0 < epsilon_L < epsilon_U$, and if $n n_1 != m_1$,
            @eq:sens holds with the damage accumulated between the shelves in place of $d_c$
            in its last term. It also holds for a factor $k$ on a continuous, positive creep
            law with strain hardening (@eq:hardfloor), with or without a primary load, in place
            of $A$. A history for the factor 1, read at the time $k t$, is a history for the factor
            $k$ at the time $t$. The condition is that the stress stays positive and that @eq:smde
            equals $epsilon_L$ or $epsilon_U$ only for a set of instants of measure zero.""",
        ),
        text(
            "The two terms of @eq:sens represent the two effects of a higher creep rate. First,",
            "the material advances further along the same stress history in the available time,",
            "which adds the damage rate at the end of the dwell multiplied by the dwell length.",
            "Second, the ductility at each stress of the history increases if $n_1 > 0$, which",
            "removes the fraction $n_1$ of the damage. The condition $n n_1 != m_1$ in (v)",
            "ensures that the ductility changes as the stress relaxes. If the ductility remained",
            "at the corner of a shelf throughout the dwell, an increase and a decrease of the",
            "creep rate would have different effects on it, and the derivative of the damage",
            "might not exist.",
        ),
        n.statement(
            "conservative-law",
            """Let the ductility be @eq:smde with the same $C$, $n_1$ and $m_1$ for every
            creep coefficient $A$.""",
            f"""(i) *Ductility assigned to strain rate in the transition region,*
            $0 < n_1 < 1$ and $m_1 >= 0$. The damage has one maximum in $A$, where the
            stress relaxes to $x^* sigma_0$ ({n.name("worst-case")}). Of all creep
            coefficients from $A_1$ to $A_2 > A_1$, the largest gives the greatest damage
            exactly when it leaves $sigma_T$ at or above $x^* sigma_0$, and the smallest exactly
            when it takes $sigma_T$ to $x^* sigma_0$ or below. Neither of the two is therefore the
            most damaging in every case.""",
            f"""(ii) *Ductility a function of stress only,* $n_1 = 0$, or any $n_1 <= 0$. The
            damage is non-decreasing in $A$, and the highest creep rate gives the greatest damage.
            On the conditions of {n.name("clock")}(ii) the same holds for a factor on any
            non-decreasing creep law and any positive and continuous ductility that depends on
            stress only.""",
            f"""(iii) *Damage rate a function of stress only,* $n_1 = 1$ and $m_1 >= 0$, which is
            the time-fraction rule with rupture time $C sigma^(-m_1)$; or any $n_1 >= 1$ with $p >=
            0$. The damage is non-increasing in $A$, and the lowest creep rate gives the greatest
            damage. For two creep laws that are non-decreasing in stress, with $f(0) = 0$ and
            $sigma_0 >= 0$, the law with the lower creep rate leaves a stress at least as high at
            every instant ({n.name("ordering")}), so it gives at least as much damage for any damage
            rate that is a non-decreasing function of stress alone.""",
            """(iv) For one creep coefficient, the damage of every dwell depends on $C$,
            $n_1$ and $m_1$ only through $q = 1 + m_1 - n n_1$ and the product
            $C A^(n_1)$.""",
        ),
        text(
            "Cases (ii) and (iii) are known. Case (iii) is the result of a stress-based",
            "rule [@wen2016] and follows directly from @eq:sens: if $p >= 0$ the damage rate is",
            "lowest at the end of the dwell, so that $T D(sigma_T) <= d_c$. The",
            "intermediate case (i) was not found in the sources consulted.",
        ),
        text(
            "Part (iv) explains why tests on one cast cannot determine which of the three cases",
            "applies. Under Norton creep the strain rate is a function of the stress, so that a",
            "ductility expressed in terms of strain rate can also be expressed in terms of stress.",
            "According to Hales, the descriptions of endurance by time and by strain to failure",
            "are interchangeable under steady creep, and the ductility of the",
            "diffusion-controlled regime is given both against stress and against strain rate",
            "[@hales1994, Eqs 4, 9 and 10]. In that regime the cavity growth rate is proportional",
            "to stress and the rupture time inversely proportional to it [@hales1994, Eqs 7 and",
            "8]. Expressed as a rupture time this gives $n_1 = 1$ and $m_1 = 1$, which is case",
            "(iii), and the lowest creep rate is conservative. Expressed as a ductility against",
            "strain rate it gives $n_1 = (n - 1) \\/ n$ and $m_1 = 0$, which is case (i), with",
            f"$x^* = {sig(worst_at(0.88), 2)}$ for $n = 8.2$. In both cases $q = 2 - n$, so that",
            "tests at one creep coefficient do not distinguish them (derivation in A.10).",
        ),
        text(
            "The cases differ only if the creep rate changes at a given stress, either between",
            "casts, which is the subject of the present analysis, or through primary creep.",
            f"{n.name('conservative-law')}(i), and with it the maximum of",
            f"{n.name('worst-case')}, is therefore a property of a model in which the ductility is",
            "assigned to strain rate with one constant $C$ for casts of high and low creep rate.",
            "It is an inference from that model and not a finding about the steel. Tests at one",
            "stress on casts of different creep strength would distinguish the cases. No such",
            "tests were identified.",
        ),
        tb.figure(
            figures.exponent_map(results),
            caption=(
                "Relaxation ratio at maximum damage x* (left) and maximum κ of the master curve "
                "(right) against the rate exponent n₁ of the ductility, for three creep "
                "exponents with m₁ = 0 and, dotted, for n = 8.2 with m₁ = 1. Case (ii) of "
                f"{n.name('conservative-law')} corresponds to the left edge and case (iii) to the "
                "right edge."
            ),
            label="fig:exponents",
        ),
        text(
            "The variation of $x^*$ between the two limits is shown in @fig:exponents. For",
            f"$n = 8.2$ and $m_1 = 0$ it is {sig(worst_at(0.28), 2)} at the base value",
            f"$n_1 = 0.28$, {sig(worst_at(0.5), 2)} at $n_1 = 0.5$ and",
            f"{sig(worst_at(0.88), 2)} at $n_1 = 0.88$. The last two values of $n_1$ are those",
            "given by Hales: diffusion-controlled growth predicts $n_1 = (n - 1) \\/ n$, and",
            "experiments indicate approximately one half [@hales1994, p. 587]. For the published",
            "stress-modified exponents of one cast, $n_1 = 0.84$ and $m_1 = 4.3$ [@spindler2006],",
            "and the same creep exponent,",
            f"$x^* = {sig(modified['worst_relaxation_ratio'], 2)}$, so that the greatest damage",
            "is caused by a creep rate low enough to leave the stress almost unrelaxed.",
        ),
        text(
            "The magnitude of the effect depends on the shelves, because case (ii) applies on a",
            "shelf. For the public creep law and a creep-rate band of",
            f"{band[0]:g} to {band[1]:g} times the mean, the damage by the most damaging law of",
            "the band exceeded that by the highest creep rate by at most",
            f"{_percent_at_most(tables.largest_ratio(base_scatter, follow_up=1.0))} % at $Z = 1$",
            f"and {_percent_at_most(tables.largest_ratio(base_scatter, follow_up=3.0))} % at",
            "$Z = 3$ with the base curve,",
            f"{_percent_at_most(rate_only['largest_worst_over_fastest'])} % with the",
            "published fit against strain rate for one cast, and",
            f"{_percent_at_most(shelved['largest_worst_over_fastest'])} % with the stress-modified",
            "exponents and the shelves of that fit. The ratio of the two damages reached",
            f"{sig(steepest['largest_worst_over_fastest'], 2)} when a stress exponent",
            f"$m_1 = {steepest['value']:g}$ was added to the base curve (computed; @tbl:ductility,",
            "@tbl:castbq). The stress-modified fit as published has no shelves, and the factor of",
            f"{sig(modified['largest_worst_over_fastest'], 2)} computed with it should",
            "not be interpreted as the magnitude of the effect.",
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
        "### Effect of a non-relaxing mean stress {#sec:constraint}",
        text(
            "In the preceding results the multiaxial ductility factor is constant. Creep relaxes",
            "the equivalent stress, whereas part of the mean stress may be maintained by the",
            "constraint of the surrounding material. Let the deviatoric stress keep its",
            "direction as it relaxes, and let the mean stress consist of one part proportional",
            "to the equivalent stress $sigma$ and one part $sigma_h >= 0$ that is held constant.",
            "A multiaxial factor of exponential form, $exp[alpha (1 - sigma_1 \\/ sigma) + beta",
            "(1\\/2 - 3 sigma_m \\/ (2 sigma))]$ with $sigma_1$ the maximum principal stress,",
            "$sigma_m$ the mean stress and $alpha$ and $beta$ constants of the material",
            "[@spindler2004], is then a constant times $exp(-lambda",
            "sigma_h \\/ sigma)$ with $lambda = alpha + 3 beta \\/ 2$ (derived in A.10), and the",
            "ductility of the dwell is",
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
            "As the equivalent stress relaxes, the ratio of mean to equivalent stress increases",
            "and reduces the ductility. For $a >= q - 1$ the ductility decreases",
            "throughout the dwell, and the additional strain",
            "that a higher creep rate produces at the end of the dwell is the most damaging. With",
            "sufficient constraint the highest creep rate is conservative for every rate exponent",
            "$n_1 < 1$, and with any constraint $a > 0$ the bound @eq:kappa does not hold for",
            "$n_1 <= 1$. The critical value of part (iv), computed from @eq:heldcurve, is",
            f"$a_c = {sig(rate['critical_constraint'], 2)}$ for the base",
            f"exponents and {sig(modified['critical_constraint'], 2)} for the stress-modified",
            f"ones, with the creep exponents {rate['creep_exponent']:g} and",
            f"{modified['creep_exponent']:g}.",
            "With Spindler's constants for a rate-dependent ductility",
            f"($lambda = {study['sensitivities']['spindler_rate_dependent']:g}$) these values",
            f"correspond to held mean stresses of {100 * held[0]:.0f} % and",
            f"{100 * held[1]:.0f} % of the start stress (@tbl:constraint). For comparison, the",
            "mean stress in uniaxial tension is one third of the equivalent stress.",
        ),
        text(
            "Three limitations apply. First, the held part $sigma_h$ is an input, which is zero",
            "at a free surface and wherever the stress components relax in proportion. Its value",
            "in a component has to be determined by a structural analysis. Second, the exponential",
            "factor was fitted to biaxial tests in which the mean stress is at most two thirds of",
            "the equivalent stress [@spindler2004], and part (iii) applies it far outside this",
            "range. The implication is that the bound cannot be relied upon, and not that the",
            "damage is unlimited. Where a lower shelf applies to the multiaxial ductility, the",
            "first term of @eq:bound remains valid",
            f"({n.name('shelves')}(v)). Third, the occurrence of triaxial stress states below the",
            "surface at stress concentrations and close to welds is known [@spindler2004]. The",
            "statement for a single dwell was not found in the sources consulted, but the",
            "literature on reheat cracking was not searched in depth.",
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
        "### Effect of the elastic follow-up factor {#sec:z}",
        text(
            "According to published guidance, a larger follow-up factor increases the creep",
            "damage, and neglect of relaxation is conservative [@ainsworth2006]. For a complete",
            "structure above shakedown, it was proved in [@ainsworth1977] that the cyclic",
            "stationary state does not depend on the initial residual stress and that the",
            "solution without creep bounds the creep energy dissipation in that state. The",
            "following two statements for a single point, which hold during any dwell including",
            "the transient, were not found in the sources consulted. Both follow directly from",
            "the ordering of two dwells, the second together with @eq:e1 (Appendix A).",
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
            f"On the conditions of both {n.name('direction')} and {n.name('proportional')}, an",
            "overestimate of the follow-up factor by a factor $r$ overestimates the damage of a",
            "dwell by a factor between 1 and $r$. All ductility exponents used in the present",
            f"work satisfy $p >= 0$. {n.name('proportional')} requires a creep law without",
            "strain hardening and no primary load. For the public creep law with primary creep",
            "restarted at each dwell and no primary load, the damage increased more than in",
            "proportion to $Z$ in",
            f"{restarted['above_proportional']} of {restarted['cases']} computed cases, by up to",
            f"{percent_more(restarted['largest_growth_over_proportional'])} % from one computed",
            "value of $Z$ to the next and by up to",
            f"{percent_more(restarted['largest_growth_over_proportional_in_the_range'])} %",
            "between any two of them.",
        ),
        text(
            "Strain hardening is considered next. Let the creep rate $F(sigma, e)$ also depend on",
            "the creep strain $e$, which has the value $epsilon_0 >= 0$ at the start of the dwell.",
            "With a primary load the dwell is",
        ),
        tb.equation(
            'D^+ sigma = -E/Z (F(sigma, e) - F(sigma_"ss", e)), quad D^+ e = F(sigma, e)',
            label="eq:hardfloor",
        ),
        text(
            "at every instant after the start. At the start the rate of primary creep can be",
            "infinite. The creep strain of the dwell is positive at every instant after the start.",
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
            increase with it. The law of part (i) has these properties for $sigma_"ss" > 0$. So
            has a rate $a(sigma) \\/ c(e)$ with $a$ and $c$ continuous and non-decreasing,
            $a(sigma_"ss") > 0$, and $c(e) > 0$ for $e > epsilon_0$.""",
            """(iii) With a primary load and a ductility that depends on strain rate, the
            damage can decrease as $Z$ increases. This occurs for the creep rate $sigma^2 \\/ e$
            and a ductility equal to the creep rate between two constant shelves.""",
        ),
        text(
            "Parts (i) and (ii) apply to the public creep law @eq:rccmr, which is the law of part",
            "(i) with $n = a_3 \\/ a_2$ and $k = a_5$ (A.10) and satisfies $1 <= k <= n$ and",
            "$m >= 0$ at every temperature of its table. The mechanism of part (iii) is as",
            "follows. In a dwell that remains at a high stress, primary creep is exhausted at a",
            "high rate and therefore at a high ductility. In a dwell with a small $Z$ the stress",
            "relaxes rapidly to the primary stress, and almost the same creep strain is then",
            "accumulated at a low rate and a low ductility. Secondary creep and the shelves of the",
            "ductility both reduce this effect. In dwells of 30 000 to 300 000 h with the public",
            "creep law over the band of creep rates, primary stresses of 60 to 150 MPa and $m_1$",
            f"from 0 to 2, the damage decreased with $Z$ in {public['falling']} of",
            f"{public['cases']} cases, by at most",
            f"{100 * (1 - public['worst']['lowest_over_earlier']):.1f} %. For the primary branch",
            "of that law alone and a ductility without shelves it decreased by up to",
            f"{100 * (1 - primary['worst']['lowest_over_earlier']):.0f} %. In the",
            f"{scan['cases']} cases with dwells of up to 10 000 h no decrease was observed. The",
            "damage without relaxation was the greatest in every case computed.",
        ),
    ]
