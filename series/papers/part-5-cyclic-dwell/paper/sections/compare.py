"""Section 4: a slice of the layer and the bulk in a strain-controlled dwell."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    closing,
    proof,
    sig,
    text,
)

import tables
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Strain-controlled dwell of layer and bulk {#sec:compare}",
        "### Sufficient conditions",
        text(
            "For $Z = 1$ a slice $L$ of the layer and the bulk $B$ relax independently",
            f"({n.name('slice-rate')}) from the start-of-dwell stresses $sigma_(0 L)$ and",
            "$sigma_(0 B)$. The bulk follows Norton's law $A sigma^n$ with $n > 0$, and the",
            "creep rate of the slice is lower by a factor of $k > 0$ at equal stress. For starts",
            "in tension the creep rate of the slice at the start of the dwell is then at least",
            "that of the bulk if",
        ),
        tb.equation("(sigma_(0 L) / sigma_(0 B))^n >= k", label="eq:criterion"),
        n.statement(
            "more",
            """Under strain control and with these Norton laws, let the slice and the bulk start in
            tension, and let the modulus $E_L$ of the slice be at most $k^(1 \\/ n)$ times the
            modulus $E_B$ of the bulk. If @eq:criterion holds, the creep rate of the slice is at
            least that of the bulk at every instant, and so is its creep strain, for every dwell
            length. The same holds for any two creep laws $f_L$ and $f_B$ that do not decrease with
            stress and a factor $q$, with $f_B (0) = 0$ and, for $s >= 0$, $f_B (s) <= f_L (q s)$
            and $E_L f_L (q s) <= q E_B f_B (s)$, if the start-of-dwell stress of the slice is at
            least $q$ times that of the bulk.""",
        ),
        proof(
            "For Norton's law put $q = k^(1 \\/ n)$. Then $f_L (q s) = f_B (s)$, and the condition",
            "on the moduli gives $E_L f_L (q s) <= q E_B f_B (s)$, so only the general case has to",
            "be proved. The bulk does not enter compression, because it does not creep at",
            "zero stress, so the two conditions on the laws hold at $s = sigma_B$ throughout. The",
            "slice starts with $sigma_L >= q sigma_B$. Suppose that later",
            "$sigma_L < q sigma_B$ over some time. Its law does not decrease with stress, so in",
            "that time its stress decreases at the rate $E_L f_L (sigma_L) <= E_L f_L (q sigma_B)",
            "<= q E_B f_B (sigma_B)$, which is the rate at which $q sigma_B$ decreases. The",
            "difference $sigma_L - q sigma_B$ then does not decrease in that time, so it cannot",
            "have become negative. Hence $sigma_L >= q sigma_B$ throughout, and",
            "$f_L (sigma_L) >= f_L (q sigma_B) >= f_B (sigma_B)$.",
        ),
        text(
            "The condition on the moduli holds for a slice with the modulus of the bulk and",
            "$k >= 1$. It cannot be omitted: with $k = 1$, equal start-of-dwell stresses and a",
            "higher modulus, the slice loses more stress for the same creep strain and accumulates",
            "less creep strain than the bulk, although @eq:criterion holds.",
            f"{n.name('complete')} gives the criterion that replaces it.",
        ),
        n.statement(
            "less",
            """Under strain control, let both creep laws be zero at zero stress and not decrease
            with stress, and let the bulk start in tension or at zero stress. If the modulus of the
            slice is at least that of the bulk, its creep rate does not exceed that of the bulk at
            the same tensile stress, and its start-of-dwell stress does not exceed that of the bulk,
            its creep strain is at most that of the bulk for every dwell length.""",
        ),
        proof(
            "The bulk does not enter compression, because it does not creep at zero stress, so",
            "its creep strain is not negative at any time. Suppose that the creep strain of the",
            "slice exceeded that of the bulk over some time. The modulus of the slice is at least",
            "that of the bulk, so its stress would then have decreased further, from an initial",
            "value that was no higher, and would be below that of the bulk. Its creep rate would",
            "be no higher than its rate at the stress of the bulk, and so no higher than that of",
            "the bulk. The excess could not have grown from zero.",
        ),
        "### Criterion for Norton creep",
        n.statement(
            "complete",
            """Let the bulk creep as $A sigma^n$ with $n > 0$. Let a slice have $m > 0$ times the
            modulus of the bulk and a creep rate lower by a factor of $k > 0$ at the same stress.
            Let neither start a strain-controlled dwell in compression. The slice has at least the
            creep strain of the bulk for every dwell length if it starts with at least the creep
            rate and at least the elastic strain of the bulk, which is $sigma_(0 L) >= max(m, k^(1
            \\/ n)) sigma_(0 B)$. It has at most the creep strain of the bulk for every dwell
            length if neither its creep rate nor its elastic strain at the start exceeds that of
            the bulk, which is $sigma_(0 L) <= min(m, k^(1 \\/ n)) sigma_(0 B)$. If $n > 1$ and
            both start in tension, the converse of each also holds: from a start-of-dwell stress
            between the two limits the slice has more creep strain than the bulk in some dwells and
            less in others.""",
        ),
        proof(
            "Each stress is expressed by its elastic strain, $x = sigma \\/ E$. A dwell at",
            "constant strain with Norton's law $A sigma^n$ and the modulus $E$ is then a dwell",
            "with the law $a x^n$, $a = A E^n$, and the modulus one, and the creep strain is the",
            "decrease of $x$. Slice and bulk now have the same modulus. Let the two dwells be",
            "numbered such that the first starts with at least the creep rate and at least the",
            "elastic strain of the second, $a_1 x_1^n >= a_2 x_2^n$ and $x_1 >= x_2$ at the start,",
            "and put $q = (a_2 \\/ a_1)^(1 \\/ n)$, so that $x_1 >= q x_2$ at the start. If the",
            "second starts at zero stress, it does not creep, and the result is immediate. If",
            f"$q >= 1$, the first is the slice of {n.name('more')}, with $k = q^n$ and equal",
            "moduli. If $q <= 1$, the creep rate of the second does not exceed that of the first",
            f"at the same $x$, and its initial $x$ is no higher, which is {n.name('less')}. In",
            "both cases the first has at least the creep strain of the second. The slice starts",
            "with at least the elastic strain of the bulk when $sigma_(0 L) \\/ (m E) >=",
            "sigma_(0 B) \\/ E$, and with at least its creep rate when @eq:criterion holds. That",
            "gives the two limits.",
            end=False,
        ),
        closing(
            "For the converse, the creep strain after a time $t$ is the initial creep rate",
            "multiplied by $t$, apart from a term that is small compared with $t$. The dwell with",
            "the lower initial creep rate therefore has the lower creep strain when it is",
            "sufficiently short. With $n > 1$ both stresses tend to zero in a long dwell, so each",
            "creep strain tends to the elastic strain at the start, and the dwell with the lower",
            "initial elastic strain has the lower creep strain when it is sufficiently long. From",
            "a start-of-dwell stress between the two limits the slice has more of one and less of",
            "the other.",
        ),
        text(
            "The initial creep rate thus governs short dwells and the initial elastic strain",
            "long ones, for $n > 1$. For a slice in which both are higher, or both are lower,",
            "the comparison is independent of the dwell length. The two limits have a direct",
            "interpretation: $m$ is the ratio of the elastic stresses of slice and bulk at the",
            "same strain, and $k^(1 \\/ n)$ is the ratio of their creep strengths.",
        ),
        "### Crossover of the creep rates",
        text(
            "For $n > 1$ and a modulus ratio $m$ below the ratio $k^(1 \\/ n)$ of the creep",
            "strengths, the creep rate of a slice that starts in tension with a lower creep rate",
            "than the bulk, whose modulus is $E$, reaches that of the bulk at the time",
        ),
        tb.equation(
            "t_r = (k^((n - 1) / n) sigma_(0 L)^(1 - n) - sigma_(0 B)^(1 - n)) / "
            "((n - 1) E A (1 - m k^(-1 / n)))",
            label="eq:crossover",
        ),
        n.statement(
            "crossover",
            """Let the bulk have the modulus $E$ and creep as $A sigma^n$ with $n > 1$. Let the
            slice have a creep rate lower by a factor of $k > 0$ at the same stress and $m$ times
            the modulus of the bulk, with $0 < m < k^(1 \\/ n)$. Let both start a strain-controlled
            dwell at positive stresses. Then the creep rate of the slice is at least that of the
            bulk exactly from the time $t_r$ of @eq:crossover onwards. The time $t_r$ is
            positive exactly when $sigma_(0 L) < k^(1 \\/ n) sigma_(0 B)$. After the start and up
            to $t_r$ the creep strain of the slice is below that of the bulk. If
            $sigma_(0 L) > m sigma_(0 B)$, it is above that of the bulk in every sufficiently long
            dwell.""",
        ),
        proof(
            "At constant strain, Norton relaxation has the closed form",
            "$sigma^(1 - n) = sigma_0^(1 - n) + (n - 1) E A t$ (Eq. 3 of [@cakstins2026] with",
            "$Z = 1$). Write $u_B = sigma_(0 B)^(1 - n) + (n - 1) E A t$",
            "for the bulk and $u_L = sigma_(0 L)^(1 - n) + (n - 1) m E A t \\/ k$ for the",
            "slice, so that $sigma_B = u_B^(-1 \\/ (n - 1))$ and",
            "$sigma_L = u_L^(-1 \\/ (n - 1))$. The creep rate of the slice is at least that of the",
            "bulk when $(A \\/ k) sigma_L^n >= A sigma_B^n$, that is when",
            "$sigma_L >= k^(1 \\/ n) sigma_B$. Raising both sides to the power $1 - n$,",
            "which is negative and reverses the order, gives",
            "$u_L <= k^(-(n - 1) \\/ n) u_B$, or $k^((n - 1) \\/ n) u_L <= u_B$. Both",
            "sides are linear in $t$:",
            end=False,
        ),
        tb.equation(
            "k^((n - 1) / n) sigma_(0 L)^(1 - n) + (n - 1) E A m k^(-1 / n) t <= "
            "sigma_(0 B)^(1 - n) + (n - 1) E A t",
            label="eq:linear",
        ),
        closing(
            "Here $k^((n - 1) \\/ n) \\/ k = k^(-1 \\/ n)$, and $m k^(-1 \\/ n)$ is below one.",
            "Collecting the terms in $t$ and dividing by $(n - 1) E A (1 - m k^(-1 \\/ n))$,",
            "which is positive, gives $t >= t_r$. The numerator of @eq:crossover is positive",
            "when $k^((n - 1) \\/ n) sigma_(0 L)^(1 - n) > sigma_(0 B)^(1 - n)$. Taking the",
            "power $1 \\/ (1 - n)$ of both sides, which again reverses the order, gives",
            "$sigma_(0 L) < k^(1 \\/ n) sigma_(0 B)$. Until $t_r$ the slice has the lower creep",
            "rate, so at $t_r$ its creep strain, the integral of that rate, is still below that of",
            "the bulk. In a long dwell both stresses relax towards zero. The creep strains tend to",
            "$sigma_(0 L) \\/ (m E)$ and $sigma_(0 B) \\/ E$, and the slice with the higher",
            "initial elastic strain has the higher creep strain.",
        ),
        text(
            "For a slice with $m > k^(1 \\/ n)$ the same holds with slice and bulk exchanged.",
            "For a start-of-dwell stress between the two limits, the dwell length therefore",
            "determines which of the two has more creep strain. This is the crossover that the",
            "numerical study of [@chevalier2018] reports.",
        ),
        n.statement(
            "scaled",
            """Let the yield stress and the creep strength of a slice both be $h >= 1$ times those
            of the bulk, so that it creeps at the rate $f_B (s \\/ h)$, where $f_B$ does not
            decrease with stress and $f_B (0) = 0$. Let both have the same modulus and start a
            strain-controlled dwell at yield in tension. Then the stress of the slice at time $t$
            is $h$ times that of the bulk at time $t \\/ h$, and its creep strain is between one
            and $h$ times that of the bulk.""",
        ),
        proof(
            "Substitution of $h sigma_B (t \\/ h)$ into the relaxation equation of the slice shows",
            "that it is a solution. It is the only one from that initial stress, because the law",
            f"does not decrease with stress [@cakstins2026]. The lower bound is {n.name('more')}",
            "with $q = h$. The upper bound holds because the bulk has relaxed further at $t$ than",
            "at $t \\/ h$.",
        ),
        "### Application to carburised Type 316H steel",
        text(
            "The creep rate of the carburised layer of Type 316H steel is reported to be lower",
            f"than that of the bulk at equal stress by a factor of about {f.rate_factor:.0f}",
            "[@cakstins2020; @chevalier2018]. With the exponent",
            f"$n = {sig(f.exponent, 2)}$ of the cast of",
            "[@eatonmckay2022] at 550 °C this corresponds to a creep strength of only",
            f"{sig(f.strength_ratio, 3)} times that of the bulk. The modulus of the layer is also",
            "higher. The moduli given in [@cakstins2020] are in the ratio $m =",
            f"{sig(f.stiffness_ratio, 3)}$, which is used in the following. The two limits of",
            f"{n.name('complete')} are then close together.",
        ),
        text(
            f"The proof stress of the layer, in contrast, is {sig(f.surface_yield, 2)} times",
            "that of the bulk [@eatonmckay2022]. If layer and bulk both start at their yield",
            "stresses, the ratio of the stresses is far above both limits. @tbl:dwell shows the",
            "consequence: the creep strain of the layer is many times that of the bulk in a",
            "short dwell, and the ratio decreases towards that of the initial elastic strains in",
            "a long one. The ratio of the yield stresses of layer and bulk exceeds that of their",
            "creep strengths by a wide margin, so that the comparison is governed by the",
            "start-of-dwell stress of the layer. This stress is determined in @sec:cycle.",
        ),
        tables.one_dwell(f),
    ]
