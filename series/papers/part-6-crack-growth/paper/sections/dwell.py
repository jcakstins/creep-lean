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
    return [
        "### A relaxation dwell {#sec:dwell}",
        text(
            "A dwell of length $T$ starts at the stress $sigma_0$. Creep strain replaces elastic",
            "strain, and the stress falls at the rate",
        ),
        tb.equation("dot(sigma) = -E / Z dot(epsilon) (t)", label="eq:relax"),
        text(
            "where $E$ is the elastic modulus and $Z$ the elastic follow-up factor [@hughes2019].",
            "For $Z = 1$ the total strain is fixed. For $Z = 3$ the same fall in stress comes with",
            "three times the creep strain, because the structure around the region springs back.",
            "The creep rate $dot(epsilon) (t) >= 0$ is left open. It may be Norton creep, primary",
            "creep with any hardening rule, or a measured curve.",
        ),
        tb.equation("Lambda <= ((Z sigma_0^2) / (2 E))^q T^(1 - q)", label="eq:anylaw"),
        n.statement(
            "any-law",
            """For $0 < q <= 1$ the growth load of a dwell that follows @eq:relax and stays in
            tension satisfies @eq:anylaw, whatever the creep law.""",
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
            "**What it says.** The elastic energy stored at the start, times $Z$, is all that a",
            "dwell can spend on growth. The creep law decides only how much of it is spent. The",
            "bound rises as $T^(1 - q)$, which for $q = 0.85$ is a factor of",
            f"{sig(10 ** (1 - f.q), 2)} for a dwell ten times longer.",
        ),
        text(
            "**The transient.** After an elastic start the field at the crack tip is stronger than",
            "the steady one, and the excess falls as $1 \\/ t$ [@riedel1980]. For a steady load",
            "$C(t)$ is commonly interpolated between the two [@hughes2019]. Here the two are",
            "added, which is never less than the interpolation:",
        ),
        tb.equation(
            "C(t) = R p(t) + R_0 (sigma_0^2) / ((n + 1) E t)",
            label="eq:transient",
        ),
        text(
            "Here $R_0 = (K \\/ sigma)^2$ is the elastic driving length. The elastic energy",
            "release rate is taken as $R_0 sigma_0^2 \\/ E$, without the plane strain factor",
            "$1 - nu^2$, which makes the term slightly high.",
        ),
        tb.equation(
            "integral_0^T C(t)^q dif t <= (sigma_0^2 / E)^q T^(1 - q) "
            "[((R Z) / 2)^q + R_0^q / ((1 - q) (n + 1)^q)]",
            label="eq:total",
        ),
        n.statement(
            "transient",
            """For $0 < q < 1$ the growth load of the dwell with the transient of @eq:transient
            satisfies @eq:total. For a steady load the usual interpolation of $C(t)$, written with
            the ratio of total to elastic strain, is never above the sum.""",
        ),
        proof(
            "For positive $x$ and $y$, $(x + y)^q <= x^q + y^q$. The first term is @eq:anylaw. The",
            "second is the integral of $t^(-q)$, which is $T^(1 - q) \\/ (1 - q)$ and is finite,",
            "although the integral of $1 \\/ t$ is not.",
        ),
        text(
            "**What it says.** The two terms are of like size. For $Z = 1$ and",
            f"$n = {f.dwell['exponent']:g}$ they are {sig(bound, 2)} $R^q$ and",
            f"{sig(f.dwell['transient'], 2)} $R_0^q$. For a shallow crack $R_0$ is smaller than",
            "$R$ (@sec:driving). The transient cannot be dropped for a dwell that starts from an",
            "elastic state.",
        ),
        tb.equation(
            "Lambda / ((Z sigma_0^2 \\/ E)^q T^(1 - q)) = "
            "((n - 1) / (x^(1 - n) - 1))^(1 - q) (1 - x^mu) / mu, quad mu = (n + 1) q - n + 1",
            label="eq:master",
        ),
        n.statement(
            "worst",
            """For Norton creep with $n > 1$ and $0 < q < 1$ the growth load is @eq:master, where
            $x = sigma (T) \\/ sigma_0$. It is greatest at one relaxation ratio $x^*$ in (0, 1), set
            by $n$ and $q$ alone. No creep coefficient gives more growth than the one that relaxes
            the stress to $x^* sigma_0$ in the dwell.""",
        ),
        proof(
            "With $dot(epsilon) = A sigma^n$, change the variable from time to stress:",
            "$Lambda = (Z \\/ E) A^(q - 1) integral sigma^(mu - 1) dif sigma$ from",
            "$sigma (T)$ to $sigma_0$. The dwell time",
            "gives $A = Z (x^(1 - n) - 1) sigma_0^(1 - n) \\/ ((n - 1) E T)$. Together they give",
            "@eq:master.",
            "*One maximum.* Let $u = x^(1 - n) - 1$, which is in proportion to $A$ for a given",
            "dwell. Then @eq:master is in proportion to $u^(q - 1) integral_0^u (1 + v)^(-r)",
            "dif v$ with $r = q (n + 1) \\/ (n - 1)$. Its slope is zero where $h (u) = 1 - q$,",
            "with $1 \\/ h (u) = integral_0^1 [(1 + u) \\/ (1 + u y)]^r dif y$. The fraction",
            "rises with $u$, so $h$ falls. It starts at 1 and tends to $max(0, 1 - r)$, which",
            "is below $1 - q$ because $r > q$. So there is one maximum.",
        ),
        text(
            f"**What it says.** For $n = {top:g}$ the worst case is relaxation to",
            f"{sig(worst['ratio'], 2)} of the start stress, with",
            f"{sig(worst['value'] / bound, 2)} of the bound for any creep law (@fig:dwell). Faster",
            "creep than this gives less growth, because the stress is gone early. A cast that",
            "creeps faster is therefore not always the worse one for crack growth in a dwell.",
        ),
        tb.figure(
            figures.dwell(f),
            caption=(
                "Growth load of one dwell with Z = 1 and q = 0.85, against how far the stress has "
                f"relaxed. Norton creep is @eq:master, and its greatest values are those of "
                f"{n.name('worst')}. The dotted bound needs the stress at the end of the dwell. "
                "The dashed one is @eq:anylaw and does not."
            ),
            label="fig:dwell",
        ),
        text(
            "The curve of @fig:dwell also gives the creep damage of a dwell, with other exponents",
            "[@cakstins2026].",
        ),
        text(
            "**How close the bound is.** @tbl:dwells gives dwells computed with the creep law of",
            "@tbl:inputs, which has primary and secondary creep. The growth load is",
            f"{span(strain)} of the bound under strain control and {span(follow)} with $Z = 3$. In",
            "these cases the bound is high by a factor of two to three.",
        ),
        tables.dwells(f),
        text(
            f"**Size.** Take a single crack {example['depth']:g} mm deep in bulk material, a start",
            f"stress of {f.dwell['start_stress']:.0f} MPa, $Z = 1$ and a dwell of",
            f"{hours(example['hours'])} h. By @eq:total the crack grows by at most",
            f"{sig(total, 2)} mm in the dwell: {sig(example['any_law_mm'], 2)} mm from the",
            f"relaxation and {sig(example['transient_mm'], 2)} mm from the transient. The worst",
            f"Norton creep gives {sig(example['norton_mm'], 2)} mm in place of the first number.",
            "The change of depth within the dwell is neglected here.",
        ),
    ]
