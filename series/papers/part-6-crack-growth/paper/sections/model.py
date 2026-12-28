"""Section 2: the crack growth model, the numerical methods and the test data."""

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
        "### Crack growth model {#sec:model}",
        text(
            "A crack of depth $a (t)$ grows in a creeping body (@fig:model). Let $sigma (t)$ and",
            "$dot(epsilon) (t)$ denote the stress and the creep rate at the location of the crack",
            "in the uncracked body. Their product is the creep power per unit volume, $p = sigma",
            "dot(epsilon)$. The crack-tip parameter is",
        ),
        tb.equation("C^* (t) = p(t) R(a), quad p = sigma dot(epsilon)", label="eq:cstar"),
        text(
            "where $R$ has the dimension of length and is termed the *driving length* here. It",
            "contains the influence of the geometry. The reference stress estimate has this form,",
            "with $R = (K \\/ sigma)^2$ and $K$ the stress intensity factor [@hughes2019]. The",
            "crack grows at the rate",
        ),
        tb.equation("dot(a) = D (C^*)^q / (epsilon_f (a))", label="eq:law"),
        text(
            "where $epsilon_f (a)$ is the creep ductility at the depth of the tip. In the",
            f"numerical work $D = {law['coefficient']:g}$ and $q = {law['exponent']:g}$ are used,",
            "with $dot(a)$ in mm/h, $C^*$ in MJ/m²h and the ductility as a fraction. These are the",
            "constants for plane stress [@nikbin1986; @webster1994]. Specimens of ductile alloys",
            "follow them [@webster1994]. The results of @sec:general hold for any $D > 0$ and $q >",
            "0$. Those of @sec:dwell are restricted to a smaller range of $q$, which is stated",
            "there. Where the right-hand side of @eq:law is discontinuous, in time or at a step in",
            "the material, the rate is the one from that instant on.",
        ),
        tb.figure(schematic.model(), caption=schematic.CAPTION, label="fig:model"),
        text("The model is based on five assumptions."),
        bullets(
            "The crack is characterised by $C^*$. The zone at its tip in which the material fails "
            "is small relative to its depth.",
            "The driving length depends on the geometry and not on time. This is exact for "
            "power-law creep with a single exponent.",
            "The crack does not change the stress and the creep rate that load it. It is small "
            "relative to the section.",
            "A crack of depth $a_0$ is present at the start. Its initiation is not modelled.",
            "Growth is by creep. Fatigue crack growth is omitted and would be added cycle by "
            "cycle.",
        ),
        text(
            "The transient after an elastic start is not included in @eq:cstar. It is added in",
            "@sec:dwell.",
        ),
        tables.symbols(),
        "### Numerical methods {#sec:proofs}",
        text(
            "**Finite element analysis.** The driving length was computed with a program written",
            "for the present work. Steady-state power-law creep is solved as the equivalent",
            "nonlinear elastic problem, in plane strain, with eight-node elements that are graded",
            "towards the tip. The mesh represents one cell of an array of equal, parallel cracks.",
            "A tall cell represents a single crack. $C^*$ is evaluated as an energy integral over",
            f"a domain around the tip. For $n = 1$ the program gives {sig(f.single(1.0), 3)} $a$",
            "for a shallow edge crack, compared with the exact",
            f"{sig(f.cracks['reference_factor'], 3)} $a$. The integral varies by less than",
            f"{100 * f.cracks['largest_domain_spread']:.1f} % between domains in every case.",
        ),
        text(
            "**Integral equation.** The stress intensity factor of an elastic edge crack under a",
            "non-uniform stress was obtained from the singular integral equation of the crack.",
        ),
        "### Test data and material properties {#sec:data}",
        text(
            f"The model is compared with the {f.tests['count']} interrupted creep tests of",
            "Eaton-Mckay et al. [@eatonmckay2022]. The tests were performed in air at 550 °C on",
            "Type 316H steel that had been carburised before testing. The layers are approximately",
            "0.03, 0.07 and 0.14 mm deep. For each test the publication gives the stress, the",
            "time, the creep strain, the depth of the deepest crack and the mean depth. A specimen",
            f"contained 48 cracks on average. This corresponds to a spacing of {sig(first, 2)} mm",
            f"if the cracks were counted on one edge of the section and of {sig(second, 2)} mm if",
            "they were counted on both. The publication does not state which applies, and both",
            "values are therefore used. The other inputs are listed in @tbl:inputs.",
        ),
        tables.inputs(f),
    ]
