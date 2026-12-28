"""Section 3, second part: the growth load of a relaxation dwell."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, hours, proof, sig, text

import figures
import tables
from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    top = f.results["exponent"]
    worst, bound = f.worst(top), f.dwell["any_law"]
    example = f.dwell["example"]
    strain, follow = f.dwell_over_bound(1.0, "full"), f.dwell_over_bound(3.0, "full")
    total = example["any_law_mm"] + example["transient_mm"]
    lengths = [row["hours"] for row in f.dwell["rows"]]
    return [
        "### Relaxation dwell {#sec:dwell}",
        text(
            "A dwell of duration $T$ starts at the stress $sigma_0$. Creep strain replaces elastic",
            "strain, and the stress decreases at the rate",
        ),
        tb.equation("dot(sigma) = -E / Z dot(epsilon) (t)", label="eq:relax"),
        text(
            "where $E$ is the elastic modulus and $Z$ the elastic follow-up factor [@hughes2019].",
            "For $Z = 1$ the total strain is constant. For $Z = 3$ the same decrease in stress is",
            "accompanied by three times the creep strain, because the structure around the region",
            "unloads elastically. The creep rate $dot(epsilon) (t) >= 0$ is not specified. It may",
            "be that of Norton creep, of primary creep with any hardening rule, or of a measured",
            "curve. @eq:relax contains no primary load. A primary stress does not relax and",
            "continues to cause creep, which the elastic energy stored at the start does not",
            "limit. The results of this section do not apply to such a dwell.",
        ),
        tb.equation("Lambda <= ((Z sigma_0^2) / (2 E))^q T^(1 - q)", label="eq:anylaw"),
        n.statement(
            "any-law",
            """Let the stress in a dwell be continuous in time and at no time compressive. Let
            it follow @eq:relax with constant $E > 0$ and $Z > 0$ and a creep rate $dot(epsilon)
            >= 0$ whose integral over the dwell is finite. Then for $0 < q <= 1$ the growth load
            of the dwell satisfies @eq:anylaw, whatever the creep law.""",
        ),
        proof(
            "*Step 1.* The creep work per unit volume follows from @eq:relax alone:",
            "$integral_0^T sigma dot(epsilon) dif t = -(Z \\/ E) integral_0^T sigma dot(sigma)",
            "dif t$. So $W = Z (sigma_0^2 - sigma (T)^2) \\/ (2 E)$, which is at most",
            "$Z sigma_0^2 \\/ (2 E)$.",
            "*Step 2.* The function $x^q$ is concave, so the mean of $p^q$ over the dwell is at",
            "most the mean of $p$ to the power $q$. This gives $Lambda <= W^q T^(1 - q)$, for any",
            "history of creep power.",
        ),
        text(
            "**Interpretation.** The creep work in such a dwell, which drives the growth, cannot",
            "exceed $Z$ times the elastic energy stored at the start. The creep law determines",
            "only the fraction of this limit that is reached. The bound increases as $T^(1 -",
            f"q)$, which for $q = {f.q:g}$ is a factor of {sig(10 ** (1 - f.q), 2)} for a dwell",
            "ten times longer.",
        ),
        text(
            "**Transient at the crack tip.** After an elastic start the crack-tip field is",
            "stronger than the steady-state field, and the excess decreases as $1 \\/ t$",
            "[@riedel1980]. For a steady load $C(t)$ is commonly interpolated between the two",
            "[@hughes2019]. Let $R$ be the driving length in steady-state creep by a power law",
            "with the exponent $n$, and $R_0 = (K \\/ sigma)^2$ the elastic one. For a steady",
            "stress and creep rate the interpolation is",
        ),
        tb.equation(
            "C(t) = R p x^(n + 1) / (x^(n + 1) - 1), quad x = 1 + R / R_0 epsilon^c / epsilon^e",
            label="eq:joined",
        ),
        text(
            "where $epsilon^c$ is the creep strain since loading and $epsilon^e = sigma \\/ E$ the",
            "elastic strain. The reference stress estimate has $R = R_0$, and $x$ is then the",
            "ratio of total to elastic strain. In the present work the two limits are added",
            "instead:",
        ),
        tb.equation(
            "C(t) = R p(t) + R_0 (sigma_0^2) / ((n + 1) E t)",
            label="eq:transient",
        ),
        text(
            "The elastic energy release rate is taken as $R_0 sigma_0^2 \\/ E$, without the plane",
            "strain factor $1 - nu^2$, which slightly overestimates the term.",
        ),
        tb.equation(
            "integral_0^T C(t)^q dif t <= (sigma_0^2 / E)^q T^(1 - q) "
            "[((R Z) / 2)^q + R_0^q / ((1 - q) (n + 1)^q)]",
            label="eq:total",
        ),
        n.statement(
            "transient",
            f"""Let the dwell be as in {n.name("any-law")}, with the transient of @eq:transient
            at a depth that is practically constant, so that $R$ and $R_0$ are constant. For $0
            < q < 1$ the integral of $C(t)^q$ over the dwell satisfies @eq:total. Without a
            transient this integral is $R^q$ times the growth load. Under a steady stress and a
            steady creep rate, both above zero, the interpolation @eq:joined is at no time above
            the sum @eq:transient.""",
        ),
        proof(
            "For positive $x$ and $y$, $(x + y)^q <= x^q + y^q$. The first term is @eq:anylaw. The",
            "second is the integral of $t^(-q)$, which is $T^(1 - q) \\/ (1 - q)$ and is finite,",
            "although the integral of $1 \\/ t$ is not. For the interpolation put $x = 1 + z$.",
            "Then $x^(n + 1) >= 1 + (n + 1) z$, so @eq:joined is at most",
            "$R p (1 + 1 \\/ [(n + 1) z])$. With $z = R E dot(epsilon) t \\/ (R_0 sigma)$ this is",
            "@eq:transient.",
        ),
        text(
            f"**Interpretation.** For $Z = 1$ and $n = {f.dwell['exponent']:g}$ the two terms in",
            f"the brackets of @eq:total are of similar magnitude, {sig(bound, 2)} $R^q$ and",
            f"{sig(f.dwell['transient'], 2)} $R_0^q$. For a shallow crack $R_0$ is smaller than",
            "$R$ (@sec:driving). The transient cannot be neglected for a dwell that starts from",
            "an elastic state.",
        ),
        tb.equation(
            "Lambda / ((Z sigma_0^2 \\/ E)^q T^(1 - q)) = "
            "((n - 1) / (x^(1 - n) - 1))^(1 - q) (1 - x^mu) / mu, quad mu = (n + 1) q - n + 1",
            label="eq:master",
        ),
        n.statement(
            "worst",
            """Let a dwell from a stress $sigma_0 > 0$ follow @eq:relax with Norton creep,
            $dot(epsilon) = A sigma^n$ with $A > 0$ and $n > 1$, and let $0 < q < 1$. The growth
            load is @eq:master, where $x = sigma (T) \\/ sigma_0$. For $mu = 0$ the last factor is
            $-ln x$. The growth load is greatest at one relaxation ratio $x^*$ in (0, 1), set by
            $n$ and $q$ alone. For a given initial stress, modulus, follow-up factor and duration
            of the dwell, no creep coefficient gives a greater growth load than the one that relaxes
            the stress to $x^* sigma_0$, and there is such a coefficient.""",
        ),
        proof(
            "With $dot(epsilon) = A sigma^n$, change the variable from time to stress:",
            "$Lambda = (Z \\/ E) A^(q - 1) integral sigma^(mu - 1) dif sigma$ from",
            "$sigma (T)$ to $sigma_0$. The dwell time",
            "gives $A = Z (x^(1 - n) - 1) sigma_0^(1 - n) \\/ ((n - 1) E T)$, which is above zero",
            "for every $x$ in (0, 1). Together they give @eq:master.",
            "*Uniqueness of the maximum.* Let $u = x^(1 - n) - 1$, which is proportional to $A$",
            "for a given dwell. Then @eq:master is proportional to",
            "$u^(q - 1) integral_0^u (1 + v)^(-r) dif v$ with $r = q (n + 1) \\/ (n - 1)$. Its",
            "slope is zero where $h (u) = 1 - q$, with",
            "$1 \\/ h (u) = integral_0^1 [(1 + u) \\/ (1 + u y)]^r dif y$. The fraction increases",
            "with $u$, so $h$ decreases. It starts at 1 and tends to $max(0, 1 - r)$, which is",
            "below $1 - q$ because $r > q$. So there is one maximum.",
        ),
        text(
            f"**Interpretation.** For $n = {top:g}$ and $q = {f.q:g}$ the most severe case is",
            f"relaxation to {sig(worst['ratio'], 2)} of the initial stress, with",
            f"{sig(worst['value'] / bound, 2)} of the bound for any creep law (@fig:dwell). A",
            "creep rate higher than this gives a smaller growth load, because the stress relaxes",
            "early in the dwell. A cast with a higher creep rate is therefore not always the",
            "more severe one for crack growth in a dwell. Under a primary load this argument",
            "does not hold, because the primary stress remains.",
        ),
        tb.figure(
            figures.dwell(f),
            caption=(
                f"Growth load of a single dwell with Z = 1 and q = {f.q:g} as a function of the "
                "relaxed stress. The curves for Norton creep are @eq:master, and their maxima are "
                f"those of {n.name('worst')}. The dotted bound requires the stress at the end of "
                "the dwell. The dashed bound is @eq:anylaw and does not require it."
            ),
            label="fig:dwell",
        ),
        text(
            "The curve of @fig:dwell also gives the creep damage of a dwell, with other exponents",
            "[@cakstins2026].",
        ),
        text(
            "**Accuracy of the bound.** @tbl:dwells gives the results for dwells of",
            f"{hours(min(lengths))} to {hours(max(lengths))} h from",
            f"{f.dwell['start_stress']:.0f} MPa, computed with the creep law of @tbl:inputs,",
            f"which comprises primary and secondary creep. The growth load is {span(strain)} of",
            f"the bound under strain control and {span(follow)} for $Z = 3$. In these cases the",
            "bound is too high by a factor of about two to three.",
        ),
        tables.dwells(f),
        text(
            f"**Numerical example.** A single crack of {example['depth']:g} mm depth in bulk",
            f"material is considered, with an initial stress of {f.dwell['start_stress']:.0f} MPa,",
            f"$Z = 1$, $n = {f.dwell['exponent']:g}$ and a dwell of {hours(example['hours'])} h.",
            f"With the driving lengths at the start, @eq:total gives {sig(total, 2)} mm of growth:",
            f"{sig(example['any_law_mm'], 2)} mm from the relaxation and",
            f"{sig(example['transient_mm'], 2)} mm from the transient. The most severe case of",
            f"Norton creep gives {sig(example['norton_mm'], 2)} mm in place of the first",
            "contribution. Both driving lengths increase in proportion to the depth during growth.",
            "With the first form of @eq:depths the growth is then at most",
            f"{sig(example['growing_mm'], 2)} mm.",
        ),
    ]
