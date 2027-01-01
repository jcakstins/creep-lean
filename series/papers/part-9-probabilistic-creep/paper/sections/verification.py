"""Section 10: verification of the proofs, the equations and the numerical results."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, text

import figures
from facts import facts, upper


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    scaling = max(f.results["analysis of each bar"].values())
    each, higher = f.results["casts in calculix"]
    most = max(each["largest difference"], higher["largest difference"])
    apart = f"{sig(100 * most, 1)}\N{NO-BREAK SPACE}%"
    number, level = f.results["casts"]["number"], f"{higher['level']:g}"
    spread = [f"{f.deviation_in_calculix(at):.3f}" for at in f.relative_times]
    return [
        "## Verification {#sec:verification}",
        bullets(
            f"**Proofs.** The {len(paper.sources.statements)} statements behind the numbered "
            "results are proved in Lean 4. They are listed in Appendix A.",
            "**Equations.** The equations behind the results were derived independently by "
            f"computer algebra, in {paper.sources.steps} steps that can be inspected and "
            "repeated.",
            "**Traceability.** The file `links.md` identifies the evidence for each numbered "
            "result, each equation and each function that evaluates a formula: a Lean "
            "statement, a step of computer algebra or a test.",
            "**Statements.** Each numbered result was tested as printed with random cases, "
            "including cases at the limits of its conditions. Probabilities were obtained by "
            "enumeration, linear programming or quadrature and not by sampling. Faults "
            "introduced deliberately into the tested conclusions were detected.",
            "**Bar at constant strain.** The relaxation and the damage agree with the closed form. "
            f"For {n.name('heldbar')} the relaxation of individual casts was also integrated "
            "numerically, each with its own creep law.",
            f"**Scaling.** Individual analyses of casts agree with {n.name('cast')} to within "
            f"{upper(100 * scaling)} % in the four components.",
            "**Casts in finite elements.** In the plate, the damage of every cast agrees to within "
            f"{apart} with an analysis of that cast in CalculiX [@calculix], as described below.",
            "**Plate.** The forces on every section balance the applied load.",
            "**Data.** The ratios of a bar, the life of a tube and the damage of a hold were "
            "recalculated by hand, and the statistics of repeated tests by a second formula. The "
            "tabulated values were read from images of the printed pages where the text layer of "
            "the scans was unreliable.",
        ),
        text(
            "The proofs concern the equations. The programs that compute the numerical results are",
            "tested but not proved.",
        ),
        text(
            f"The comparison with CalculiX uses one model that contains {number} plates with a",
            "hole, one for each cast. Each plate has the creep constant of its cast, and all",
            "follow the same increments of time. The mesh has half as many elements in each",
            "direction as that of @sec:application. The error of the time integration is removed",
            "by extrapolation from two runs, the second with increments of half the length. The",
            f"standard deviation of $ln D$ from CalculiX is {spread[0]}, {spread[1]} and",
            f"{spread[2]} at 0.1, 1 and 10 redistribution times. {n.name('cast')} gives the damage",
            "of the same casts from one solution with the reference material on the same mesh",
            f"(@fig:calculix). The two differ by at most {apart} in any cast, at",
            f"any of the times shown and at both loads. At {level} times the load the scatter at",
            "the same multiple of the redistribution time is unchanged, as",
            f"{n.name('level')} states.",
            "The comparison verifies the scaling and the numerical solution. It does not test the",
            "assumptions of @sec:model, which CalculiX shares: all casts have the same stress",
            "exponents, and the material does not yield.",
        ),
        tb.figure(
            figures.in_calculix(f),
            caption=(
                f"Creep damage $D$ at the edge of the hole in the plate for the {number} casts of "
                "Type 304 steel at 593 °C, against the time $t$ divided by the redistribution time "
                '$t_"red"$ of the reference material. Lines: '
                f"{n.name('cast')} with one solution for the reference material. Points: CalculiX, "
                "with one plate for each cast. (a) Damage of each cast at the load of "
                "@tbl:components. Dotted line: failure, $D = 1$. (b) Standard deviation of $ln D$. "
                f"Filled points: load of @tbl:components. Open points: {level} times this load. "
                "Dotted line: creep tests at constant stress."
            ),
            label="fig:calculix",
        ),
    ]
