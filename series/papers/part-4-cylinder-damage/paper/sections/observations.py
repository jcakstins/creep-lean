"""Section 3: the two observations, each with a short proof in ordinary mathematics."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Context,
    proof,
    sig,
    text,
)

from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    # what the text says of the runs before the steady state
    assert f.highest_triaxiality() <= f.surface_triaxiality
    ratios = (
        f"{', '.join(sig(r, 3) for r in f.radius_ratios[:-1])} and {sig(f.radius_ratios[-1], 3)}"
    )
    return [
        "## Two observations on a layer {#sec:results}",
        "### The stress state at a free surface and within the layer {#sec:state}",
        tb.equation(
            "overline(sigma) = sqrt(3) / 2 (sigma_theta - sigma_r), quad "
            "sigma_m / overline(sigma) = 1 / sqrt(3) + sigma_r / overline(sigma), quad "
            "sigma_1 / overline(sigma) = 2 / sqrt(3) + sigma_r / overline(sigma)",
            label="eq:state",
        ),
        tb.equation(
            "F = F_0 exp[-(p + (3 q) / 2) sigma_r / overline(sigma)], "
            "quad F_0 = exp[-(2 / sqrt(3) - 1) p - (sqrt(3) - 1) / 2 q]",
            label="eq:factor",
        ),
        n.statement(
            "stress-state",
            """With no axial creep and $sigma_theta > sigma_r$, the von Mises stress, the
            triaxiality and the largest principal stress, which is the hoop stress, are
            given by @eq:state: the stress state, as a multiaxial ductility factor sees it,
            is the one ratio $sigma_r \\/ overline(sigma)$. At a surface with no pressure on
            it that ratio is zero, whatever the wall is made of. In the steady state it is
            nowhere positive, so a factor that does not rise with the triaxiality is nowhere
            lower than at the outer surface. Spindler's factor is @eq:factor, and $F_0$ at
            that surface. For $p + 3 q \\/ 2 >= 0$ it does not rise with the triaxiality, and
            nor do the other factors of Appendix A, for $n > 1 \\/ 2$, where the triaxiality is
            positive.""",
        ),
        proof(
            "Put $sigma_z = (sigma_r + sigma_theta) \\/ 2$ into the von Mises stress and the",
            "mean stress, and the two ratios of @eq:state into @eq:spindler. The radial stress",
            "rises from $-P$ at the bore to zero at the outer surface, because",
            "$r sigma_r' = sigma_theta - sigma_r > 0$ (Appendix C). The forms of Appendix A are",
            "decreasing functions of $T > 0$ by inspection. For that of Wen and",
            "Tu this needs $n > 1 \\/ 2$.",
        ),
        tb.equation(
            "(sigma_r (r)) / (overline(sigma) (r)) <= -n / sqrt(3) [1 - (r / b)^(2 / n)]",
            label="eq:layer",
        ),
        n.statement(
            "layer-triaxiality",
            """In the steady state with a free outer surface, let the creep strength not fall
            from the radius $r$ to the surface. Then @eq:layer holds, with equality if the
            strength is uniform from $r$ to the surface, and without it if $r < b$ and the
            strength is greater everywhere between $r$ and the surface.""",
        ),
        proof(
            "By equilibrium and @eq:state the radial stress at $r$ is minus the integral of",
            "$2 overline(sigma) \\/ (sqrt(3) s)$ from $r$ to $b$, and by @eq:steady",
            "$overline(sigma) (s)$ there is at least",
            "$overline(sigma) (r) (s \\/ r)^(-2 \\/ n)$.",
        ),
        text(
            "**What they say.** @eq:state is the familiar stress state of plane strain, and",
            "at the outer surface of a closed tube it is the 2:1 biaxial state. The",
            "observation is that nothing about the wall enters it: not the thickness, the",
            "creep exponent, or the presence, strength or grading of a layer. Any factor",
            "of the stress ratios has, at the surface of a carburised tube, the value it has",
            "at the surface of a plain one. Within the layer, the right side of @eq:layer is",
            "the value in a wall of one strength. A uniform layer has exactly the triaxiality",
            "of such a wall at every depth within itself, which the thesis saw in its",
            "numbers [@cakstins2020], and a layer that hardens all the way to the surface has",
            "less at every depth below it.",
            "In a thin layer both are close to the surface value: the right side of",
            "@eq:layer is about $-2 x \\/ (sqrt(3) b)$ at a depth $x$.",
        ),
        text(
            "**What they do not show.** They are about the factor. That the multiaxial",
            "ductility of the layer is its uniaxial ductility times a factor whose constants",
            "were fitted to uncarburised steel is an assumption; no multiaxial creep test on",
            "carburised material was found. They also hold only in the steady state. Between",
            "loading and the steady state the axial stress is in general not the mean of the other",
            "two; in the runs of a solver written for this part, for a tube loaded elastically,",
            "the triaxiality at the surface stayed at or below its steady value, which is an",
            "observation and not a theorem.",
        ),
        "### Damage at the surface {#sec:damage}",
        tb.equation('t_"layer" / t_"plain" = 1 / f (W / W_0)^n', label="eq:damage"),
        n.statement(
            "surface-damage",
            """Let the uniaxial ductility be a property of the depth. In the steady state the
            time for the outer surface to reach a given damage, over that of the same tube
            without a layer and with a surface ductility $f$ times higher, is @eq:damage,
            where $W_0$ is $W$ without the layer.""",
        ),
        proof(
            f"Divide the creep rate of {n.name('steady')} at the surface by $d F$. There",
            "$F$ is the same with and without the layer, so only the rate and $f$ are left.",
        ),
        text(
            "In the steady state a layer therefore acts on the damage of its own surface in two",
            "ways only. Its strength lowers the creep rate of the whole wall, by $(W \\/ W_0)^n$,",
            "and its uniaxial ductility is lower, by $f$, which includes whatever the stress in",
            "the layer does to that ductility. The multiaxial factor cancels. For the four",
            "published layers of [@eatonmckay2022] on tubes with a wall of",
            f"{sig(f.wall, 1)} mm and ratios of outer to inner radius of {ratios}, with creep",
            "strength taken as proportional to hardness, the first is a factor of",
            f"{span(f.over('rate_reduction'))}, while the layer carries",
            f"{span(f.over('surface_stress_over_plain'))} times the von Mises stress of a",
            "surface without it. The second is the larger: the thesis put the ductility of",
            f"the layer {sig(f.ductility_reduction, 2)} times below the bulk's",
            "[@cakstins2020], and [@hughes2019] report it as significantly lower.",
        ),
    ]
