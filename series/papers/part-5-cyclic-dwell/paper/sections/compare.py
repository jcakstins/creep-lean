"""Section 4: a slice of the layer against the bulk in one strain-controlled dwell."""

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
        "## The layer against the bulk in one dwell {#sec:compare}",
        text(
            "Take $Z = 1$. A slice $L$ of the layer and the bulk $B$ then relax",
            f"independently ({n.name('slice-rate')}), from the start-of-dwell stresses",
            "$sigma_(0 L)$ and $sigma_(0 B)$. The bulk creeps by Norton's law",
            "$A sigma^n$ and the slice $k$ times more slowly at the same stress.",
        ),
        tb.equation("(sigma_(0 L) / sigma_(0 B))^n >= k", label="eq:criterion"),
        n.statement(
            "more",
            """Under strain control, let the slice and the bulk start in tension, and let the
            modulus $E_L$ of the slice be at most $k^(1 \\/ n)$ times the modulus $E_B$ of the
            bulk. If @eq:criterion holds, the
            creep rate of the slice is at least that of the bulk at every instant, and so is
            its creep strain, for every dwell length. The same holds for any two creep laws
            $f_L$ and $f_B$ that do not fall with stress and a factor $q$, with $f_B (0) = 0$
            and, for $s >= 0$, $f_B (s) <= f_L (q s)$ and $E_L f_L (q s) <= q E_B f_B (s)$, if the
            slice starts at least $q$ times higher.""",
        ),
        proof(
            "For Norton's law put $q = k^(1 \\/ n)$. Then $f_L (q s) = f_B (s)$, and the condition",
            "on the moduli gives $E_L f_L (q s) <= q E_B f_B (s)$, so the general case is the only",
            "one to prove. The bulk does not go into compression, because it does not creep at",
            "zero stress, so the two conditions on the laws hold at $s = sigma_B$ throughout. The",
            "slice starts with $sigma_L >= q sigma_B$. Suppose that later",
            "$sigma_L < q sigma_B$ over some time. Its law does not fall with stress, so in that",
            "time its stress falls at the rate $E_L f_L (sigma_L) <= E_L f_L (q sigma_B) <= q E_B",
            "f_B (sigma_B)$, which is the rate at which $q sigma_B$ falls. The difference",
            "$sigma_L - q sigma_B$ then does not shrink in that time, so it cannot have become",
            "negative. Hence $sigma_L >= q sigma_B$ throughout, and",
            "$f_L (sigma_L) >= f_L (q sigma_B) >= f_B (sigma_B)$.",
        ),
        text(
            "The condition on the moduli holds for a slice with the modulus of the bulk and",
            "$k >= 1$. It cannot be left out: with $k = 1$, equal starts and a higher modulus the",
            "slice loses more stress for the same creep strain and has less creep strain than",
            f"the bulk, although @eq:criterion holds. {n.name('complete')} says what replaces it.",
        ),
        n.statement(
            "less",
            """Under strain control, let both creep laws be zero at zero stress and not fall
            with stress, and let the bulk start in tension or at zero stress. If the slice is at
            least as stiff as the bulk, creeps no faster at the same tensile stress, and starts
            its dwell no higher, its creep strain is at most that of the bulk for every dwell
            length.""",
        ),
        proof(
            "The bulk does not go into compression, because it does not creep at zero stress, so",
            "its creep strain is never negative. Suppose the slice were ahead in creep strain over",
            "some time. The slice is at least as stiff, so its stress would then have dropped",
            "further, from a start that was no higher, and would be below the bulk's. Its creep",
            "rate would be no higher than its rate at the stress of the bulk, and so no higher",
            "than the bulk's. Its lead could not have grown from zero.",
        ),
        n.statement(
            "complete",
            """Let the bulk creep as $A sigma^n$ with $n > 0$. Let a slice have $m > 0$ times the
            modulus of the bulk and creep $k > 0$ times more slowly at the same stress. Let neither
            start a strain-controlled dwell in compression. The slice has at least the creep strain
            of the bulk for every dwell length if it starts with at least the creep rate and at
            least the elastic strain of the bulk, which is
            $sigma_(0 L) >= max(m, k^(1 \\/ n)) sigma_(0 B)$. It has at most the creep strain of the
            bulk for every dwell length if it starts with at most both, which is
            $sigma_(0 L) <= min(m, k^(1 \\/ n)) sigma_(0 B)$. If $n > 1$ and both start in tension,
            the converse of each also holds: from a start between the two limits the slice has more
            creep strain than the bulk in some dwells and less in others.""",
        ),
        proof(
            "Measure each stress by its elastic strain, $x = sigma \\/ E$. A dwell at fixed",
            "strain with Norton's law $A sigma^n$ and the modulus $E$ is then a dwell with the",
            "law $a x^n$, $a = A E^n$, and the modulus one, and the creep strain is the drop of",
            "$x$. Slice and bulk now have the same modulus. Name the two dwells so that the",
            "first starts with at least the creep rate and at least the elastic strain of the",
            "second, $a_1 x_1^n >= a_2 x_2^n$ and $x_1 >= x_2$ at the start, and put $q = (a_2",
            "\\/ a_1)^(1 \\/ n)$, so that $x_1 >= q x_2$ at the start. If the second starts at",
            "zero stress it does not creep, and nothing is left to prove. If $q >= 1$, the first",
            f"is the slice of {n.name('more')}, with $k = q^n$ and equal moduli. If $q <= 1$,",
            "the second creeps no faster than the first at the same $x$ and starts no higher,",
            f"which is {n.name('less')}. In both cases the first has at least the creep strain",
            "of the second. The slice starts with at least the elastic strain of the bulk when",
            "$sigma_(0 L) \\/ (m E) >= sigma_(0 B) \\/ E$, and with at least its creep rate when",
            "@eq:criterion holds. That gives the two limits.",
            end=False,
        ),
        closing(
            "For the converse, the creep strain after a time $t$ is the creep rate at the start",
            "times $t$, but for a part that is small against $t$. A dwell that starts with the",
            "lower creep rate is therefore behind when it is short enough. With $n > 1$ both",
            "stresses tend to zero in a long dwell, so each creep strain tends to the elastic",
            "strain at the start, and a dwell that starts with less elastic strain is behind",
            "when it is long enough. From a start between the two limits the slice has more of",
            "one and less of the other.",
        ),
        text(
            "The creep rate at the start thus decides the short dwells and the elastic strain at",
            "the start the long ones, and for a slice that has more of both, or less of both,",
            "the length of the dwell does not matter. The two limits have simple meanings: $m$",
            "is the ratio of the elastic stresses of slice and bulk at the same strain, and",
            "$k^(1 \\/ n)$ is the ratio of their creep strengths. The next proposition gives the",
            "time at which the creep rates cross.",
        ),
        tb.equation(
            "t_r = (k^((n - 1) / n) sigma_(0 L)^(1 - n) - sigma_(0 B)^(1 - n)) / "
            "((n - 1) E A (1 - m k^(-1 / n)))",
            label="eq:crossover",
        ),
        n.statement(
            "crossover",
            """Let the bulk have the modulus $E$ and creep as $A sigma^n$ with $n > 1$. Let the
            slice creep $k > 0$ times more slowly at the same stress and have $m$ times the modulus
            of the bulk, with $0 < m < k^(1 \\/ n)$. Let both start a strain-controlled dwell at
            positive stresses. Then the creep rate of the slice is at least that of the
            bulk exactly from the time $t_r$ of @eq:crossover onwards. The time $t_r$ is
            positive exactly when $sigma_(0 L) < k^(1 \\/ n) sigma_(0 B)$. Up to $t_r$ the
            creep strain of the slice is below the bulk's. If
            $sigma_(0 L) > m sigma_(0 B)$, it is above the bulk's in every dwell that is long
            enough.""",
        ),
        proof(
            "At fixed strain, Norton relaxation has the closed form",
            "$sigma^(1 - n) = sigma_0^(1 - n) + (n - 1) E A t$ (Part I, Eq. 3 with",
            "$Z = 1$ [@cakstins2026]). Write $u_B = sigma_(0 B)^(1 - n) + (n - 1) E A t$",
            "for the bulk and $u_L = sigma_(0 L)^(1 - n) + (n - 1) m E A t \\/ k$ for the",
            "slice, so that $sigma_B = u_B^(-1 \\/ (n - 1))$ and",
            "$sigma_L = u_L^(-1 \\/ (n - 1))$. The slice creeps at least as fast as the",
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
            "rate, so at $t_r$ its creep strain, the integral of that rate, is still below the",
            "bulk's. In a long dwell both stresses relax towards zero. The creep strains tend to",
            "$sigma_(0 L) \\/ (m E)$ and $sigma_(0 B) \\/ E$, and the slice that started with",
            "more elastic strain is ahead.",
        ),
        text(
            "For a slice with $m > k^(1 \\/ n)$ the same holds with slice and bulk exchanged.",
            "For a start between the two limits, which of the two has more creep strain",
            "therefore depends on the length of the dwell. This is the crossover that the",
            "numerical study of [@chevalier2018] reports.",
        ),
        n.statement(
            "scaled",
            """Let the yield stress and the creep strength of a slice both be $h >= 1$ times
            those of the bulk, so that it creeps at the rate $f_B (s \\/ h)$, where $f_B$ does
            not fall with stress and $f_B (0) = 0$. Let both have the same modulus and start a
            strain-controlled dwell at yield. Then the stress of the slice at time $t$ is $h$
            times that of the bulk at time $t \\/ h$, and its creep strain is between one and $h$
            times that of the bulk.""",
        ),
        proof(
            "Substitute $h sigma_B (t \\/ h)$ into the relaxation equation of the slice: it is a",
            "solution, and the only one from that start, because the law does not fall with stress",
            "(Part I [@cakstins2026]). The",
            f"lower bound is {n.name('more')} with $q = h$. The upper bound holds because the",
            "bulk has relaxed further at $t$ than at $t \\/ h$.",
        ),
        text(
            "**For a carburised layer.** The layer of Type 316H is reported to creep about",
            f"{f.rate_factor:.0f} times more slowly than the bulk [@cakstins2020;",
            f"@chevalier2018]. With the exponent $n = {sig(f.exponent, 2)}$ of the cast of Part",
            f"III that is a creep strength only {sig(f.strength_ratio, 3)} times the bulk's. The",
            "layer is also stiffer. The moduli in the author's thesis [@cakstins2020] are in the",
            f"ratio $m = {sig(f.stiffness_ratio, 3)}$, which is the value used from here on. The",
            f"two limits of {n.name('complete')} are then close together. The proof stress of",
            f"the layer, in contrast, is {sig(f.surface_yield, 2)} times the bulk's",
            "[@eatonmckay2022]. A layer loaded to its yield stress is far above both limits.",
            "@tbl:dwell shows what that costs: many times the creep strain of the bulk in a",
            "short dwell, falling towards the ratio of the elastic strains at the start in a",
            "long one. The yield stress of the layer exceeds its creep strength by a wide",
            "margin, so what decides the outcome is the stress at which the layer starts its",
            "dwell. Section 5 finds that stress.",
        ),
        tables.one_dwell(f),
    ]
