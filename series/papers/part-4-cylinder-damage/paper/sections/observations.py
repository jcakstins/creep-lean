"""Section 3: the effect of a surface layer in the steady state, with short proofs."""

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
    # what the text says of the solutions before the steady state
    assert f.highest_triaxiality() <= f.surface_triaxiality
    ratios = (
        f"{', '.join(sig(r, 3) for r in f.radius_ratios[:-1])} and {sig(f.radius_ratios[-1], 3)}"
    )
    return [
        "## Effect of a surface layer in the steady state {#sec:results}",
        "### Stress state and multiaxial ductility factor {#sec:state}",
        text(
            "With no axial creep and $sigma_theta > sigma_r$, the stress state in the wall and",
            "Spindler's factor of @eq:spindler take the form",
        ),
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
            given by @eq:state. The stress state on which a multiaxial ductility factor depends
            is therefore characterised by the single ratio $sigma_r \\/ overline(sigma)$. At a
            surface free of pressure this ratio is zero, irrespective of the properties of the
            wall. In the steady state it is not positive at any radius, so that a factor that does
            not increase with the triaxiality is at no radius lower than at the outer surface.
            Spindler's factor is given by @eq:factor, and equals $F_0$ at that surface. For
            $p + 3 q \\/ 2 >= 0$ it does not increase with the triaxiality. The other factors of
            Appendix A, for $n > 1 \\/ 2$, do not increase with the triaxiality where it is
            positive.""",
        ),
        proof(
            "Substitution of $sigma_z = (sigma_r + sigma_theta) \\/ 2$ into the von Mises stress",
            "and the mean stress gives @eq:state, and substitution of the two ratios of @eq:state",
            "into @eq:spindler gives @eq:factor. The radial stress increases from $-P$ at the",
            "bore to zero at the outer surface, because",
            "$r sigma_r' = sigma_theta - sigma_r > 0$ (Appendix C). The forms of Appendix A are",
            "decreasing functions of $T > 0$ by inspection. For that of Wen and",
            "Tu this requires $n > 1 \\/ 2$.",
        ),
        text(
            "The radial stress in a surface layer is compared with that in a wall of uniform",
            "strength by the inequality",
        ),
        tb.equation(
            "(sigma_r (r)) / (overline(sigma) (r)) <= -n / sqrt(3) [1 - (r / b)^(2 / n)]",
            label="eq:layer",
        ),
        n.statement(
            "layer-triaxiality",
            """In the steady state with a free outer surface, let the creep strength not decrease
            from the radius $r$ to the surface. Then @eq:layer holds, with equality if the
            strength is uniform from $r$ to the surface, and with strict inequality if $r < b$ and
            the strength is greater than at $r$ everywhere between $r$ and the surface.""",
        ),
        proof(
            "By equilibrium and @eq:state the radial stress at $r$ is minus the integral of",
            "$2 overline(sigma) \\/ (sqrt(3) s)$ from $r$ to $b$, and by @eq:steady",
            "$overline(sigma) (s)$ there is at least",
            "$overline(sigma) (r) (s \\/ r)^(-2 \\/ n)$.",
        ),
        text(
            "**Interpretation.** @eq:state is the stress state of plane strain, and at the outer",
            "surface of a closed tube it is the 2:1 biaxial state. No property of the wall enters",
            "it there: neither the thickness nor the creep exponent, nor the presence, strength or",
            "grading of a layer. Any factor of the stress ratios therefore has the same value at",
            "the surface of a carburised tube as at the surface of an uncarburised one. Within",
            "the layer, the right-hand side of @eq:layer is the value in a wall of uniform",
            "strength. A uniform layer has exactly the triaxiality of such a wall at every depth",
            "within itself, as found numerically in [@cakstins2020], and a layer whose strength",
            "increases strictly up to the surface has a lower triaxiality at every depth within",
            "itself below the surface. In a thin layer whose strength varies by a moderate factor",
            "both are close to the surface value: the right-hand",
            "side of @eq:layer is approximately $-2 x \\/ (sqrt(3) b)$ at a depth $x$.",
        ),
        text(
            "**Scope.** The results concern the factor. It is an assumption that the multiaxial",
            "ductility of the layer is its uniaxial ductility multiplied by a factor whose",
            "constants were fitted to uncarburised steel. No multiaxial creep test on carburised",
            "material was identified. The results are also restricted to the steady state.",
            "Between loading and the steady state the axial stress is in general not the mean of",
            "the other two. In the solutions obtained with a solver written for the present work,",
            "for a tube loaded elastically, the triaxiality at the surface did not exceed its",
            "steady-state value. This was computed and is not proved.",
        ),
        "### Creep damage at the surface {#sec:damage}",
        text(
            'The times to a given damage of the outer surface, $t_"layer"$ for a tube with a layer',
            'and $t_"plain"$ for the same tube without one, are compared by the ratio',
        ),
        tb.equation('t_"layer" / t_"plain" = 1 / f (W / W_0)^n', label="eq:damage"),
        n.statement(
            "surface-damage",
            """Let the uniaxial ductility be a function of the depth. In the steady state the
            time for the outer surface to reach a given damage, divided by that of the same tube
            without a layer and with a surface ductility higher by a factor of $f$, is given by
            @eq:damage, where $W_0$ is the value of $W$ without the layer.""",
        ),
        proof(
            f"The creep rate of {n.name('steady')} at the surface is divided by $d F$. At the",
            "surface $F$ is the same with and without the layer, so that only the creep rate and",
            "$f$ remain.",
        ),
        text(
            "In the steady state a layer therefore affects the damage of its own surface in two",
            "ways only. Its strength reduces the creep rate of the whole wall by the factor $(W",
            "\\/ W_0)^n$, and its uniaxial ductility is lower by the factor $f$, which includes",
            "any effect of the stress in the layer on that ductility. The multiaxial factor",
            "cancels. For the four published layers of [@eatonmckay2022] on tubes with a wall",
            f"thickness of {sig(f.wall, 1)} mm and ratios of outer to inner radius of {ratios},",
            "with a creep strength assumed proportional to hardness, the first effect is a",
            f"factor of {span(f.over('rate_reduction'))}, while the von Mises stress at the",
            f"surface is {span(f.over('surface_stress_over_plain'))} times that at the surface",
            "of the tube without a layer. The second effect is larger: in [@cakstins2020] the",
            "ductility of the layer was lower than that of the bulk by a factor of",
            f"{sig(f.ductility_reduction, 2)}, and [@hughes2019] report it as significantly",
            "lower.",
        ),
    ]
