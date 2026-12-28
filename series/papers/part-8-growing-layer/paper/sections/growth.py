"""Section 2: the elastic law of a material whose stiffness grows under stress."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, text

import schematic
import tables


def section(paper: Context) -> list:
    n = paper.numbered
    cube = paper.results["held cube"]
    before, after = cube["as it stands"]
    kept = cube["with the formation strain"][1]
    return [
        "## Constitutive formulation {#sec:growth}",
        text(
            "@tbl:symbols lists the symbols. Those used within a single result or proof are",
            "defined there.",
        ),
        tables.symbols(n),
        "### Rate form of the elastic law",
        text(
            "Let $sigma$ denote the stress, $epsilon$ the total strain, $c$ the inelastic",
            "strain, which comprises creep and plastic strain, and $m$ a strain that arises",
            "without stress, such as thermal strain or swelling. Let $S(t)$ denote the",
            "*compliance* at time $t$, a tensor that maps stress to elastic strain. In a bar it",
            "is $1 \\/ E$.",
        ),
        text(
            "At time $t$ carbides precipitate in a material that is already strained. The newly",
            "formed phase is assumed to be free of stress at the instant of its formation, so",
            "that it resists only the strain that is imposed subsequently. The new stiffness",
            "therefore changes neither the stress nor the strain at that instant, and the",
            "elastic law relates the *rates*:",
        ),
        tb.equation(
            'S(t) dot(sigma) + dot(c) + dot(m) = dot(epsilon) quad quad quad "(rate form)".',
            label="eq:rate",
        ),
        text(
            "Rates are understood as derivatives from the right, so that the properties may",
            "change at any instant. Since such a rate does not represent a discontinuity,",
            "@eq:rate is supplemented by the condition that *the creep strain and the plastic",
            "strain are continuous in time*. The load and $m$ may be discontinuous, in which",
            "case the stress and the strain change by an elastic increment with the current",
            "stiffness, $Delta epsilon = S(t) Delta sigma + Delta m$. Consequently, a load that",
            "causes yielding is applied continuously, and the yield stress does not fall below",
            "the current stress in a single step. The compliance may decrease in steps or",
            "continuously but does not increase.",
        ),
        text(
            "*Hardening.* The same reasoning applies to the hardening modulus. With linear",
            "kinematic hardening the material yields under $sigma - X$, where $X$ is the *back",
            "stress*. It corresponds to the stress in an internal spring that is extended by the",
            "plastic strain $p$. The modulus $H(t)$ of this spring may grow, and the newly formed",
            "part of the modulus does not respond to the plastic strain that preceded it. The",
            "hardening law therefore also relates rates:",
        ),
        tb.equation("dot(X) = H(t) thin dot(p) .", label="eq:back"),
        text(
            "In the absence of plastic flow $X$ remains constant irrespective of the growth of",
            "$H$, and $X$ is continuous in time. For constant $H$ the law reduces to $X = H p$,",
            "as used in [@cakstins2026g]. The energy stored in the spring per unit volume is $X",
            ": X \\/ (2 H)$, where the colon denotes the double contraction. In a bar under",
            "tension the yield stress increases by $3 H \\/ 2$ per unit of plastic strain.",
        ),
        text(
            "The elastic law that is commonly implemented in finite element programs for a modulus",
            "that depends on a field variable has a different form:",
        ),
        tb.equation(
            'S(t) sigma + c + m = epsilon quad quad quad "(total form)".',
            label="eq:total",
        ),
        text(
            "The two forms coincide for a constant modulus. For a modulus that changes they",
            "differ: in the total form the stress changes with the modulus even at constant",
            "strain (@fig:forms a).",
        ),
        tb.figure(
            schematic.two_forms(),
            caption=(
                "Loading of a bar to the strain $x$ with the modulus $E$, growth of the modulus to "
                "$E'$ at constant strain, and unloading, drawn for $E' = 1.6 E$. (a) Total form: "
                "the stress increases at constant strain, and the energy released exceeds the work "
                "input. (b) Rate form: the stress is unchanged, and the bar retains the strain $f "
                "= (1 - E \\/ E') x$."
            ),
            label="fig:forms",
        ),
        n.statement(
            "loop",
            """An elastic bar of unit volume with the modulus $E$ is loaded to the strain $x != 0$,
            is held at this strain while the modulus grows to $E' > E$, and is unloaded. If the
            stress is at all times the product of the current modulus and the total elastic strain,
            the work done on the bar is""",
            "$display(integral_0^x E y dif y + integral_x^0 E' y dif y = -1/2 (E' - E) x^2 < 0 .)$",
        ),
        proof(
            "During loading the stress at the strain $y$ is $E y$, and the work done is $E x^2 \\/",
            "2$. While the strain is held the stress increases to $E' x$, but no work is done.",
            "During unloading the stress is $E' y$, and the bar returns $E' x^2 \\/ 2$, which is",
            "larger.",
        ),
        text(
            "The bar thus releases energy that was not supplied by the load. A chemical reaction",
            "could provide this energy, but the total form contains no such term. In the rate",
            "form the net work is $1\\/2 thin E x^2 (1 - E \\/ E')$, which is positive and is",
            "retained by the material (@fig:forms b).",
        ),
        text(
            "The same conclusion applies to the hardening. With $X = H(t) p$ the spring absorbs",
            "the work $H p : p \\/ 2$ during plastic flow to the strain $p$ and returns $H' p :",
            "p \\/ 2$ after its modulus has grown to $H'$.",
        ),
        text(
            "The appropriate form depends on the mechanism by which the modulus changes. A change",
            "of modulus with temperature results from a change of the interatomic stiffness, acts",
            "on the whole of the elastic strain and is reversed on cooling. The total form is then",
            "appropriate. When new solid material forms, the rate form is appropriate",
            "[@bazant1979]. The rate form is assumed here for a carburised layer. An experimental",
            "test of this assumption is described in @sec:test.",
        ),
        "### Finite element implementation {#sec:program}",
        text(
            "Integration of @eq:rate in time and comparison with @eq:total yield an additional",
            "strain, here termed the *formation strain* $f$:",
        ),
        tb.equation(
            "S(t) sigma + c + m + f = epsilon, quad quad dot(f) = -dot(S)(t) sigma .",
            label="eq:formation",
        ),
        text(
            "The rate of the first equation is $S dot(sigma) + dot(S) sigma + dot(c) + dot(m) +",
            "dot(f) = dot(epsilon)$. The second and the last term on the left-hand side cancel,",
            "and @eq:rate is recovered.",
        ),
        text(
            "A program that implements only the total form therefore reproduces the rate form if",
            "the rate $-dot(S) sigma$ is added to the creep rate. In most programs this is",
            "possible in a user subroutine for creep or thermal strain. For a bar whose modulus",
            "grows from $E$ to $E'$ in a single step under the stress $sigma$, the formation",
            "strain is $sigma (1 \\/ E - 1 \\/ E')$.",
        ),
        text(
            "For a hardening material the back stress requires the same treatment. A program",
            "that evaluates $X = H(t) p$ with the current modulus does not satisfy @eq:back once",
            "$H$ changes. The formation strain does not correct this, and the bounds of",
            "@sec:bounds can be violated by such a solution. The back stress has to be",
            "integrated from its rate.",
        ),
        text(
            f"*Verification with CalculiX.* A cube is strained to a stress of {before:.0f} MPa and",
            "held while its modulus grows by 30 %. With the standard elastic law CalculiX reports",
            f"{after:.0f} MPa at unchanged strain. With the formation strain it reports {kept:.0f}",
            "MPa. The Abaqus manual also defines the stress from the total elastic strain",
            "[@abaqus2016], so that the same behaviour is expected there. This was not verified by",
            "an analysis.",
        ),
    ]
