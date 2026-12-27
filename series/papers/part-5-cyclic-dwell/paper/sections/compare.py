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
            """Let the modulus $E_L$ of the slice be at most $k^(1 \\/ n)$ times the modulus
            $E_B$ of the bulk, and let the bulk start in tension. If @eq:criterion holds, the
            creep rate of the slice is at least that of the bulk at every instant, and so is
            its creep strain, for every dwell length. The same holds for any two monotone
            creep laws $f_L$ and $f_B$ and a factor $q$ with $f_B (0) = 0$ and, for
            $s >= 0$, $f_B (s) <= f_L (q s)$ and $E_L f_L (q s) <= q E_B f_B (s)$, if the
            slice starts at least $q$ times higher.""",
        ),
        proof(
            "Put $q = k^(1 \\/ n)$, the stress ratio at which the two creep rates are equal.",
            "The slice starts at or above $q sigma_(0 B)$. If its stress came down to",
            "$q sigma_B$, the two would be creeping at the same rate $f$. Then $q sigma_B$",
            "would be falling at $q E_B f$, which is at least the rate $E_L f$ of the slice. The",
            "slice therefore stays at or above $q sigma_B$, and its creep rate is never below",
            "the bulk's.",
        ),
        text(
            "The condition on the moduli holds for a slice with the modulus of the bulk and",
            "$k >= 1$. It cannot be left out: with $k = 1$, equal starts and a higher modulus the",
            "slice loses more stress for the same creep strain and has less creep strain than",
            "the bulk, although @eq:criterion holds.",
        ),
        n.statement(
            "less",
            """Let both creep laws be monotone and that of the bulk zero at zero stress, and
            let the bulk start in tension. If the slice is at least as stiff as the bulk,
            creeps no faster at the same tensile stress, and starts its dwell no higher, its
            creep strain is at most that of the bulk for every dwell length.""",
        ),
        proof(
            "Suppose the slice were ahead in creep strain at some instant. It would then",
            "have dropped further from a start that was no higher, so its stress would be",
            "below the bulk's and its creep rate no higher. It cannot get ahead.",
        ),
        text(
            "**Between the two.** Let the slice have the modulus of the bulk and creep more",
            "slowly, $k > 1$. A slice that starts between one and $k^(1 \\/ n)$ times",
            "the bulk's stress creeps more slowly than the bulk at first. It also relaxes",
            "more slowly, so its stress falls behind less and less, and its creep rate",
            "overtakes the bulk's at the time",
        ),
        tb.equation(
            "t_r = (k^((n - 1) / n) sigma_(0 L)^(1 - n) - sigma_(0 B)^(1 - n)) / "
            "((n - 1) E A (1 - k^(-1 / n)))",
            label="eq:crossover",
        ),
        n.statement(
            "crossover",
            """Let bulk and slice follow Norton's law with exponent $n > 1$ and have the
            same modulus $E$. Let the bulk creep as $A sigma^n$ and the slice $k > 1$ times
            more slowly at the same stress. Let both start a strain-controlled dwell at
            positive stresses. Then the creep rate of the slice is at least that of the
            bulk exactly from the time $t_r$ of @eq:crossover onwards. The time $t_r$ is
            positive exactly when $sigma_(0 L) < k^(1 \\/ n) sigma_(0 B)$. Up to $t_r$ the
            creep strain of the slice is below the bulk's. If
            $sigma_(0 L) > sigma_(0 B)$, it is above the bulk's in every dwell that is long
            enough.""",
        ),
        proof(
            "At fixed strain, Norton relaxation has the closed form",
            "$sigma^(1 - n) = sigma_0^(1 - n) + (n - 1) E A t$ (Part I, Eq. 3 with",
            "$Z = 1$ [@cakstins2026]). Write $u_B = sigma_(0 B)^(1 - n) + (n - 1) E A t$",
            "for the bulk and $u_L = sigma_(0 L)^(1 - n) + (n - 1) E A t \\/ k$ for the",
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
            "k^((n - 1) / n) sigma_(0 L)^(1 - n) + (n - 1) E A k^(-1 / n) t <= "
            "sigma_(0 B)^(1 - n) + (n - 1) E A t",
            label="eq:linear",
        ),
        closing(
            "Here $k^((n - 1) \\/ n) \\/ k = k^(-1 \\/ n)$, which is below one.",
            "Collecting the terms in $t$ and dividing by $(n - 1) E A (1 - k^(-1 \\/ n))$,",
            "which is positive, gives $t >= t_r$. The numerator of @eq:crossover is",
            "positive when",
            "$k^((n - 1) \\/ n) sigma_(0 L)^(1 - n) > sigma_(0 B)^(1 - n)$. Taking the",
            "power $1 \\/ (1 - n)$ of both sides, which again reverses the order, gives",
            "$sigma_(0 L) < k^(1 \\/ n) sigma_(0 B)$. Until $t_r$ the slice has the lower creep",
            "rate, so at $t_r$ its creep strain, the integral of that rate, is still below",
            "the bulk's. In a long dwell both stresses relax towards zero. The creep strains",
            "tend to $sigma_(0 L) \\/ E$ and $sigma_(0 B) \\/ E$, and the slice that started",
            "higher is ahead.",
        ),
        text(
            "For a start between one and $k^(1 \\/ n)$ times the bulk's, which of the two has",
            "more creep strain therefore depends on the length of the dwell. This is the",
            "crossover that the numerical study of [@chevalier2018] reports.",
        ),
        n.statement(
            "scaled",
            """Let the yield stress and the creep strength of a slice both be $h >= 1$ times
            those of the bulk, so that it creeps at the rate $f_B (s \\/ h)$ with $f_B$
            monotone and $f_B (0) = 0$. Let both have the same modulus and start a dwell at
            yield. Then the stress of the slice at time $t$ is $h$ times that of the bulk at
            time $t \\/ h$, and its creep strain is between one and $h$ times that of the
            bulk.""",
        ),
        proof(
            "Substitute $h sigma (t \\/ h)$ into the relaxation equation of the slice. The",
            f"lower bound is {n.name('more')} with $q = h$. The upper bound holds because the",
            "bulk has relaxed further at $t$ than at $t \\/ h$.",
        ),
        text(
            "**For a carburised layer.** The layer of Type 316H is reported to creep about",
            f"{f.rate_factor:.0f} times more slowly than the bulk [@cakstins2020; @chevalier2018].",
            "With the",
            f"exponent $n = {sig(f.exponent, 2)}$ of the cast of Part III that is a creep",
            f"strength only {sig(f.strength_ratio, 3)} times the bulk's, while the proof",
            f"stress of the layer is {sig(f.surface_yield, 2)} times the bulk's",
            "[@eatonmckay2022]. A layer loaded to its yield stress is far above the",
            "threshold of @eq:criterion. The modulus of the layer may be up to",
            f"{sig(f.strength_ratio, 3)} times the bulk's for {n.name('more')} to hold.",
            "@tbl:dwell shows, for equal moduli, what that costs: many times",
            "the creep strain of the bulk in a short dwell, falling towards the ratio of the",
            "start stresses in a long one. The yield stress of the layer exceeds its creep",
            "strength by a wide margin, so what decides the outcome is the stress at which",
            "the layer starts its dwell. Section 5 finds that stress.",
        ),
        tables.one_dwell(f),
    ]
