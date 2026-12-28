"""Section 2: the two ratios of a cast, and the damage from one solution."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, proof, text

import schematic
import tables


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Formulation {#sec:model}",
        text(
            "@tbl:symbols lists the symbols. Those used within a single result or proof are",
            "defined there.",
        ),
        tables.symbols(n),
        "### Ratios of a cast",
        text(
            "A *reference material* has the minimum creep rate $v_0 (sigma)$ and the rupture life",
            "$L_0 (sigma)$ in a creep test at the constant stress $sigma$. In the numerical work",
            "these are the mean laws of the material specification. The creep ductility is taken",
            "as the creep strain accumulated at the minimum creep rate over the life, $delta_0 =",
            "v_0 L_0$, which is the quantity of Monkman and Grant [@monkman1956]. A cast with",
            "the creep rate $v$ and the life $L$ is described by its *life ratio* $k$ and its",
            "*ductility ratio* $y$,",
        ),
        tb.equation(
            "k = L(sigma) / (L_0 (sigma)) , quad y = (v(sigma) L(sigma)) / "
            "(v_0 (sigma) L_0 (sigma)) .",
            label="eq:ratios",
        ),
        text(
            "At the same stress the cast therefore creeps at $v \\/ v_0 = y \\/ k$ times the rate",
            "of the reference material (@fig:model a). Five assumptions are made.",
        ),
        bullets(
            "**Constant ratios.** The ratios $k$ and $y$ of a cast are the same at every stress "
            "and in every state of the material. The *state* comprises the stress and the "
            "accumulated creep strain, but not the time.",
            "**Steady operation.** The loads, the prescribed displacements, the thermal strains "
            "and the temperature do not vary with time. The elastic constants and the creep "
            "strain at time 0 are the same for all casts.",
            "**Ductility exhaustion.** Damage is creep strain divided by ductility and has no "
            "effect on the deformation.",
            "**No yielding.** The total strain is the sum of the elastic, thermal and creep "
            "strains. The material does not yield.",
            "**Unique solution.** The loads, the prescribed displacements, the thermal strains, "
            "the creep strain at time 0, the elastic law and the creep law determine the stress "
            "and strain history of a component uniquely.",
        ),
        text(
            "The damage at a position of the component at time $T$ is",
        ),
        tb.equation(
            "D(T) = integral_0^T dot(macron(c)) / delta dif t ,",
            label="eq:damage",
        ),
        text(
            "with the equivalent creep strain rate $dot(macron(c))$ and the ductility $delta$,",
            "which may depend on the state. If the creep rate is the minimum creep rate at the",
            "current stress and the ductility is $v_0 L_0$ at that stress, the integrand is $1 \\/",
            "L_0 (sigma)$, and @eq:damage coincides with the life-fraction rule [@robinson1955].",
        ),
        "### Damage of a cast from one reference solution",
        n.statement(
            "cast",
            """The loads, the temperature and the thermal strains of a component are steady, and
            $D(t)$ is the damage at a position at every time $t >= 0$ if the component is made of
            the reference material. In the same state a cast creeps at $e = y \\/ k > 0$ times the
            rate of the reference material and has $y > 0$ times its ductility. Then, in a test at
            a constant stress in which the creep rate and the ductility do not change with time,
            the life of the cast is $k$ times that of the reference material. The solution for the
            component made of the cast is, at each time $t$, the reference solution at the time $e
            t$, and its damage is""",
            """$display(D_(k, y) (T) = 1/y thin D(y/k thin T) .)$""",
        ),
        proof(
            text(
                "At a constant creep rate and ductility the life is ductility over creep rate, $y",
                "delta_0 \\/ (e v_0) = k L_0$. Let",
                "$sigma(t)$, $c(t)$ and $u(t)$ be the stress, creep strain and displacement of",
                "the reference solution. The fields $sigma(e t)$, $c(e t)$ and $u(e t)$ are in",
                "equilibrium with the same steady load and satisfy the same elastic law. Their",
                "creep rate is $e dot(c) (e t)$, which is the creep rate of the cast in the",
                "state at that time. The damage is $integral_0^T e dot(macron(c)) (e t) \\/ (y",
                "delta) dif t$. The substitution $s = e t$ gives the result.",
            )
        ),
        text(
            "The results below that contain $D_(k, y) (T)$ hold under the conditions of",
            f"{n.name('cast')}, in particular under steady loads. This scaling of time is well",
            "known and is used in [@cakstins2026] for the relaxation of a dwell. Its consequence",
            "is shown in @fig:model b: a cast that creeps faster proceeds further along the",
            "damage curve of the reference material, and its ductility divides the result. One",
            "finite element solution thus replaces the repeated solutions of a Monte Carlo",
            "analysis for this class of materials.",
        ),
        tb.figure(
            schematic.model(),
            caption=(
                "Model of a cast. (a) Creep strain against time in a test at constant stress for "
                "the reference material and for a cast with the life ratio $k$ and the ductility "
                "ratio $y$, at the minimum creep rates. (b) Damage $D(t)$ at a position of a "
                "component made of the reference material. The damage of the cast at time $T$ is "
                "read at the time $y T \\/ k$ and divided by $y$. The weight of life $kappa$ is "
                "the slope of the curve divided by the slope of the chord from the origin. "
                "Schematic."
            ),
            label="fig:model",
            place="top",
        ),
        "### Weight of life {#sec:weight}",
        text(
            "The results of the next section depend on the shape of the curve $D(t)$ through a",
            "single number, the damage rate divided by the mean damage rate up to that time:",
        ),
        tb.equation("kappa(t) = (t thin D'(t)) / (D(t)) .", label="eq:weight"),
        text(
            "It is the exponent of the power of time that is tangent to $D$ in logarithmic",
            "coordinates. For a constant damage rate, as at a constant stress and the minimum",
            "creep rate, $kappa = 1$, and once the damage has ceased to increase $kappa = 0$.",
            "Most results require that the mean damage rate $D(t) \\/ t$ does not increase with",
            "time, which is equivalent to $kappa <= 1$ if $D$ is positive and differentiable.",
            "The following condition is sufficient.",
        ),
        n.statement(
            "slowing",
            """If the damage rate at a position is integrable, not negative, and does not increase
            for $t > 0$, the damage $D(t)$ does not decrease and the mean damage rate $D(t) \\/ t$
            does not increase for $t > 0$.""",
        ),
        proof(
            text(
                "The damage does not decrease because its rate is not negative. The mean of a",
                "function that does not increase, taken over $[0, t]$, is at least",
                "its value at $t$, and an extension of the interval adds values that do not exceed",
                "this mean.",
            )
        ),
        text(
            "The condition is met where the stress decreases during redistribution or relaxation",
            "and the damage rate depends on the stress alone and increases with it. It is not",
            "met at every position. Where stress is transferred to a position, for example away",
            "from the bore of a thick tube, the damage rate increases and $kappa$ may exceed",
            "one. The condition can be checked on the reference solution.",
        ),
    ]
