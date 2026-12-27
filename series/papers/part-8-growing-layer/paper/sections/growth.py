"""Section 2: the elastic law of a metal whose stiffness grows under stress."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, text

import schematic


def section(paper: Context) -> list:
    n = paper.numbered
    cube = paper.results["held cube"]
    before, after = cube["as it stands"]
    kept = cube["with the formation strain"][1]
    return [
        "## Stiffness that forms under stress {#sec:growth}",
        "### The rate form",
        text(
            "Let $sigma$ be the stress, $epsilon$ the strain, $c$ the strain that is not elastic,",
            "which is creep and plastic strain together, and $m$ a strain that comes without",
            "stress, such as thermal strain or swelling. Let $S(t)$ be the *compliance* at the",
            "time $t$, a tensor that turns stress into elastic strain. In a bar it is $1 \\/ E$.",
        ),
        text(
            "At the time $t$ carbides form in a metal that is already strained. They are born into",
            "the strained metal, so they do not feel the strain that came before them. They resist",
            "only the strain that comes after. The new stiffness therefore changes neither the",
            "stress nor the strain at the instant when it forms, and the elastic law connects the",
            "*rates*:",
        ),
        tb.equation(
            'S(t) dot(sigma) + dot(c) + dot(m) = dot(epsilon) quad quad quad "(rate form)".',
            label="eq:rate",
        ),
        text(
            "The compliance may fall in steps or smoothly, but never rise. The usual law of a",
            "finite element program with a modulus that depends on a field is another one:",
        ),
        tb.equation(
            'S(t) sigma + c + m = epsilon quad quad quad "(total form)".',
            label="eq:total",
        ),
        text(
            "If the modulus is constant, the two are the same. If it changes, they are not: in the",
            "total form the stress jumps when the modulus does (@fig:forms a).",
        ),
        tb.figure(
            schematic.two_forms(),
            caption=(
                "A bar is strained to $x$ with the modulus $E$. It is held there while its modulus "
                "grows to $E'$, and is then let go. Drawn for $E' = 1.6 E$. (a) Total form: the "
                "stress jumps, and the bar gives out more energy than was put in. (b) Rate form: "
                "the stress stays, and the bar keeps the strain $f = (1 - E \\/ E') x$."
            ),
            label="fig:forms",
        ),
        n.statement(
            "loop",
            """Strain a bar to $x != 0$ with the modulus $E$, hold it while the modulus grows to
            $E' > E$, and let it go. If the stress is always the modulus of the instant times the
            whole elastic strain, the work put into the bar is""",
            "$display(integral_0^x E y dif y + integral_x^0 E' y dif y = -1/2 (E' - E) x^2 < 0 .)$",
        ),
        text(
            "So the bar gives out energy that no load has put in. A chemical reaction could supply",
            "it, but nothing in the total form says so. In the rate form the work is $1\\/2 thin E",
            "x^2 (1 - E \\/ E')$, which is positive. The metal keeps it, as in @fig:forms b.",
        ),
        text(
            "*Which form is right depends on what makes the modulus change.* When a metal is",
            "heated, its atoms are held less tightly. The change is the same for all of the",
            "elastic strain, and cooling takes it back. The total form is right for this. When new",
            "solid matter forms, the rate form is right [@bazant1979]. For a carburised layer we",
            "assume the rate form. @sec:test describes a test of this assumption.",
        ),
        "### How to use it in a finite element program {#sec:program}",
        text(
            "Integrate @eq:rate in time and compare with @eq:total. The difference is one more",
            "strain, which we call the *formation strain* $f$:",
        ),
        tb.equation(
            "S(t) sigma + c + m + f = epsilon, quad quad dot(f) = -dot(S)(t) sigma .",
            label="eq:formation",
        ),
        proof(
            "Take the rate of the first equation: $S dot(sigma) + dot(S) sigma + dot(c) + dot(m) +",
            "dot(f) = dot(epsilon)$. The second and the last term on the left cancel, and",
            "@eq:rate is left.",
        ),
        text(
            "So a program that only knows the total form gives the right answer if the rate",
            "$-dot(S) sigma$ is added to the creep rate. In most programs a user routine for creep",
            "or for thermal strain can do this. For a bar whose modulus grows from $E$ to $E'$ in",
            "one step under the stress $sigma$, it is the strain $sigma (1 \\/ E - 1 \\/ E')$.",
        ),
        text(
            f"*A check with CalculiX.* A cube is stretched to {before:.0f} MPa and held while its",
            f"modulus grows by 30 %. CalculiX as it stands then reports {after:.0f} MPa, although",
            f"nothing has moved. With the formation strain it reports {kept:.0f} MPa. The manual",
            "of Abaqus also defines the stress from the total elastic strain [@abaqus2016], so the",
            "same is to be expected there. We have not run it.",
        ),
    ]
