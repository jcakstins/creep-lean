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
            "A rate is that of the time just after an instant, so the metal may change its law at",
            "any instant. Such a rate does not see a jump. So one more condition belongs to",
            "@eq:rate: *the creep strain and the plastic strain never jump*. The load and $m$ may",
            "jump. Then the stress and the strain jump by an elastic step with the stiffness of",
            "that instant, $Delta epsilon = S(t) Delta sigma + Delta m$. So a load that makes the",
            "metal yield comes without a jump, and the yield stress does not fall below the stress",
            "in one step. The compliance may fall in steps or smoothly, but",
            "never rise.",
        ),
        text(
            "*The hardening of a metal is a stiffness too.* With linear kinematic hardening the",
            "metal yields under $sigma - X$, where $X$ is the *back stress*. It is the stress of a",
            "spring in the metal that the plastic strain $p$ stretches. The modulus $H(t)$ of this",
            "spring may grow, and what holds for the carbides holds here: the part of the modulus",
            "that is new does not feel the plastic strain that came before it. So this law",
            "connects rates as well:",
        ),
        tb.equation("dot(X) = H(t) thin dot(p) .", label="eq:back"),
        text(
            "While no metal flows, $X$ stays, however much $H$ grows, and $X$ never jumps. If $H$",
            "is constant, this is the law $X = H p$ of Part VII [@cakstins2026g]. The spring holds",
            "the energy $X : X \\/ (2 H)$ in each unit of the volume. In a bar in tension the",
            "yield stress rises by $3 H \\/ 2$ for each unit of plastic strain.",
        ),
        text(
            "The usual elastic law of a finite element program with a modulus that depends on a",
            "field is another one:",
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
        proof(
            "At the strain $y$ the stress is $E y$ on the way out, which takes the work $E x^2 \\/",
            "2$. While the bar is held, its stress grows to $E' x$, but nothing moves. On the way",
            "back the stress is $E' y$, and the bar gives back $E' x^2 \\/ 2$, which is more.",
        ),
        text(
            "So the bar gives out energy that no load has put in. A chemical reaction could supply",
            "it, but nothing in the total form says so. In the rate form the work is $1\\/2 thin E",
            "x^2 (1 - E \\/ E')$, which is positive. The metal keeps it, as in @fig:forms b.",
        ),
        text(
            "The same holds for the hardening. With $X = H(t) p$ the spring takes the work $H p :",
            "p \\/ 2$ while the metal flows to the plastic strain $p$, and gives back $H' p : p",
            "\\/ 2$ after its modulus has grown to $H'$.",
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
        text(
            "The rate of the first equation is $S dot(sigma) + dot(S) sigma + dot(c) + dot(m) +",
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
            "*If the metal hardens, look at its back stress too.* A program that computes it as",
            "$X = H(t) p$, with the modulus of the instant, does not follow @eq:back once $H$",
            "changes. The formation strain does not mend this, and the bounds of @sec:bounds can",
            "fail for such a run. The back stress has to be added up from its rates.",
        ),
        text(
            f"*A check with CalculiX.* A cube is stretched to {before:.0f} MPa and held while its",
            f"modulus grows by 30 %. CalculiX as it stands then reports {after:.0f} MPa, although",
            f"nothing has moved. With the formation strain it reports {kept:.0f} MPa. The manual",
            "of Abaqus also defines the stress from the total elastic strain [@abaqus2016], so the",
            "same is to be expected there. We have not run it.",
        ),
    ]
