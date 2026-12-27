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
            """Let the stress in a dwell be continuous in time and at no time compressive. Let it
            follow @eq:relax with constant $E > 0$ and $Z > 0$ and a creep rate $dot(epsilon) >= 0$
            that adds up to a finite strain. Then for $0 < q <= 1$ the growth load of the dwell
            satisfies @eq:anylaw, whatever the creep law.""",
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
            f"bound rises as $T^(1 - q)$, which for $q = {f.q:g}$ is a factor of",
            f"{sig(10 ** (1 - f.q), 2)} for a dwell ten times longer.",
        ),
        text(
            "**The transient.** After an elastic start the field at the crack tip is stronger than",
            "the steady one, and the excess falls as $1 \\/ t$ [@riedel1980]. For a steady load",
            "$C(t)$ is commonly interpolated between the two [@hughes2019]. Let $R$ be the driving",
            "length in steady creep by a power law with the exponent $n$, and",
            "$R_0 = (K \\/ sigma)^2$ the elastic one. For a steady stress and creep rate the form",
            "that joins the two is",
        ),
        tb.equation(
            "C(t) = R p x^(n + 1) / (x^(n + 1) - 1), quad x = 1 + R / R_0 epsilon^c / epsilon^e",
            label="eq:joined",
        ),
        text(
            "where $epsilon^c$ is the creep strain since loading and $epsilon^e = sigma \\/ E$ the",
            "elastic strain. The reference stress estimate has $R = R_0$, and $x$ is then the",
            "ratio of total to elastic strain. Here the two limits are added instead:",
        ),
        tb.equation(
            "C(t) = R p(t) + R_0 (sigma_0^2) / ((n + 1) E t)",
            label="eq:transient",
        ),
        text(
            "The elastic energy release rate is taken as $R_0 sigma_0^2 \\/ E$, without the plane",
            "strain factor $1 - nu^2$, which makes the term slightly high.",
        ),
        tb.equation(
            "integral_0^T C(t)^q dif t <= (sigma_0^2 / E)^q T^(1 - q) "
            "[((R Z) / 2)^q + R_0^q / ((1 - q) (n + 1)^q)]",
            label="eq:total",
        ),
        n.statement(
            "transient",
            f"""Let the dwell be as in {n.name("any-law")}, with the transient of @eq:transient at
            a depth that hardly changes, so that $R$ and $R_0$ are constant. For $0 < q < 1$ the
            integral of $C(t)^q$ over the dwell satisfies @eq:total. Without a transient this
            integral is $R^q$ times the growth load. Under a steady stress and a steady creep rate,
            both above zero, the interpolation @eq:joined is at no time above the sum
            @eq:transient.""",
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
            """Let a dwell from a stress $sigma_0 > 0$ follow @eq:relax with Norton creep,
            $dot(epsilon) = A sigma^n$ with $A > 0$ and $n > 1$, and let $0 < q < 1$. The growth
            load is @eq:master, where $x = sigma (T) \\/ sigma_0$. For $mu = 0$ the last factor is
            $-ln x$. The growth load is greatest at one relaxation ratio $x^*$ in (0, 1), set by
            $n$ and $q$ alone. For a given start stress, modulus, follow-up factor and length of
            the dwell, no creep coefficient gives more growth than the one that relaxes the stress
            to $x^* sigma_0$, and there is such a coefficient.""",
        ),
        proof(
            "With $dot(epsilon) = A sigma^n$, change the variable from time to stress:",
            "$Lambda = (Z \\/ E) A^(q - 1) integral sigma^(mu - 1) dif sigma$ from",
            "$sigma (T)$ to $sigma_0$. The dwell time",
            "gives $A = Z (x^(1 - n) - 1) sigma_0^(1 - n) \\/ ((n - 1) E T)$, which is above zero",
            "for every $x$ in (0, 1). Together they give @eq:master.",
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
                f"Growth load of one dwell with Z = 1 and q = {f.q:g}, against how far the stress "
                f"has relaxed. Norton creep is @eq:master, and its greatest values are those of "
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
            f"**How close the bound is.** @tbl:dwells gives dwells of {hours(min(lengths))} to",
            f"{hours(max(lengths))} h from {f.dwell['start_stress']:.0f} MPa, computed with the",
            "creep law of @tbl:inputs, which has primary and secondary creep. The growth load is",
            f"{span(strain)} of the bound under strain control and {span(follow)} with $Z = 3$. In",
            "these cases the bound is high by a factor of two to three.",
        ),
        tables.dwells(f),
        text(
            f"**Size.** Take a single crack {example['depth']:g} mm deep in bulk material, a start",
            f"stress of {f.dwell['start_stress']:.0f} MPa, $Z = 1$, $n = {f.dwell['exponent']:g}$",
            f"and a dwell of {hours(example['hours'])} h. With the driving lengths of the start,",
            f"@eq:total gives {sig(total, 2)} mm of growth: {sig(example['any_law_mm'], 2)} mm",
            f"from the relaxation and {sig(example['transient_mm'], 2)} mm from the transient. The",
            "worst",
            f"Norton creep gives {sig(example['norton_mm'], 2)} mm in place of the first number.",
            "Both driving lengths rise in proportion to the depth while the crack grows. With the",
            "first form of @eq:depths the growth is then at most",
            f"{sig(example['growing_mm'], 2)} mm.",
        ),
    ]
