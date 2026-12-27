"""Section 2: the general model of a growing creep crack, and how it is worked out and tested."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, text

import schematic
import tables
from facts import facts


def section(paper: Context) -> list:
    f = facts(paper)
    law = f.results["law"]
    first, second = f.tests["spacings"]
    return [
        "## Model and methods {#sec:methods}",
        "### The model {#sec:model}",
        text(
            "A crack of depth $a (t)$ grows in a body that creeps (@fig:model). Take the stress",
            "$sigma (t)$ and the creep rate $dot(epsilon) (t)$ at the place of the crack as they",
            "would be without it. Their product is the creep power per unit volume,",
            "$p = sigma dot(epsilon)$. The crack-tip parameter is",
        ),
        tb.equation("C^* (t) = p(t) R(a), quad p = sigma dot(epsilon)", label="eq:cstar"),
        text(
            "where $R$ has the dimension of length and is called the *driving length* here. It",
            "holds the geometry. The reference stress estimate has this form, with",
            "$R = (K \\/ sigma)^2$ and $K$ the stress intensity factor [@hughes2019].",
            "The crack grows at the rate",
        ),
        tb.equation("dot(a) = D (C^*)^q / (epsilon_f (a))", label="eq:law"),
        text(
            "where $epsilon_f (a)$ is the creep ductility at the depth of the tip. For the",
            f"numbers, $D = {law['coefficient']:g}$ and $q = {law['exponent']:g}$ are used, with",
            "$dot(a)$ in mm/h, $C^*$ in MJ/m²h and the ductility as a fraction. These are the",
            "constants for plane stress [@nikbin1986; @webster1994]. Specimens of ductile alloys",
            "follow them [@webster1994]. The results of @sec:general hold for any $D > 0$ and",
            "$q > 0$. Those of @sec:dwell name a smaller range of $q$. Where the right side of",
            "@eq:law jumps, in time or at a step in the material, the rate is the one from that",
            "instant on.",
        ),
        tb.figure(schematic.model(), caption=schematic.CAPTION, label="fig:model"),
        text("The model rests on five assumptions."),
        bullets(
            "The crack is described by $C^*$. The zone at its tip where material fails is small "
            "against its depth.",
            "The driving length depends on the geometry and not on time. This is exact for "
            "power-law creep with one exponent.",
            "The crack does not change the stress and creep rate that load it. It is small "
            "against the section.",
            "A crack of depth $a_0$ is there at the start. Its formation is not modelled.",
            "Growth is by creep. Fatigue growth is left out and would be added cycle by cycle.",
        ),
        text(
            "The transient after an elastic start is not in @eq:cstar. @sec:dwell adds it.",
        ),
        tables.symbols(),
        "### Proofs and computations {#sec:proofs}",
        text(
            "**Proofs.** The propositions are derived in the text and proved in Lean 4 with the",
            "library Mathlib [@demoura2021; @mathlib2020]. Their formulas are also checked with",
            "computer algebra, and the solvers are tested against them. Lean is a",
            "proof assistant. A statement and its proof are written in a formal language, and a",
            "small, fixed program checks every step. This guards against errors of algebra and",
            "against conditions left unsaid. It does not show that the model fits the steel, which",
            "is a matter for tests.",
        ),
        text(
            "**Finite elements.** The driving length was computed with a program written for this",
            "paper. Steady power-law creep is solved as the equivalent nonlinear elastic problem,",
            "in plane strain, with eight-node elements that are graded towards the tip. The",
            "mesh is one cell of a row of equal, parallel cracks. A tall cell gives a single",
            "crack. $C^*$ is an energy integral over a domain around the tip. For $n = 1$ the",
            f"program gives {sig(f.single(1.0), 3)} $a$ for a shallow edge crack, against the",
            f"exact {sig(f.cracks['reference_factor'], 3)} $a$. The integral changes by less than",
            f"{100 * f.cracks['largest_domain_spread']:.1f} % between domains in every case.",
            "The stress intensity factor of an elastic edge crack under an uneven stress was found",
            "from the singular integral equation of the crack.",
        ),
        "### Tests and material data {#sec:data}",
        text(
            f"The model is compared with the {f.tests['count']} interrupted creep tests of",
            "Eaton-Mckay et al. [@eatonmckay2022]. They were made in air at 550 °C on Type 316H",
            "carburised beforehand. The layers are about 0.03, 0.07 and 0.14 mm deep. For each",
            "test the paper gives the stress, the time, the creep strain, the depth of the",
            "deepest crack and the mean depth. A test piece had 48 cracks on average. This is a",
            f"spacing of {sig(first, 2)} mm if they were counted on one edge of the section and",
            f"{sig(second, 2)} mm if on both. The paper does not say which, so both values are",
            "used. @tbl:inputs lists the other inputs.",
        ),
        tables.inputs(f),
    ]
