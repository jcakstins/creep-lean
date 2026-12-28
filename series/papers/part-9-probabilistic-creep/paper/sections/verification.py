"""Section 10: verification of the proofs, the equations and the numerical results."""

from __future__ import annotations

from paperkit import Context, bullets, sig, text

from facts import facts


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    scaling = max(f.results["analysis of each bar"].values())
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
            f"{sig(100 * scaling, 2)} % in the four components.",
            "**Casts in finite elements.** A single model in CalculiX [@calculix] contains one "
            f"plate with a hole for each of the {f.results['casts']['number']} casts. Each plate "
            "has the creep constant of its cast, and all follow the same increments of time. The "
            "mesh is coarse, with the curved quadratic elements of the study. At 0.1 and at 1 "
            "redistribution time, the damage of every cast and the standard deviation of its "
            f"logarithm agree to within 0.1 % with those that {n.name('cast')} gives from one "
            "analysis of the reference material.",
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
    ]
