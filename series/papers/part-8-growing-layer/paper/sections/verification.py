"""Section 8: verification of the proofs, the equations and the numerical results."""

from __future__ import annotations

from paperkit import Context, bullets, sig, text

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    fine = f.results["fineness"]
    slices, steps = (abs(fine[key] / fine["usual"] - 1) for key in ("slices", "steps"))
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
            "**Wall with a growing layer.** The solutions agree with those of an independent "
            "implicit solver from SciPy [@virtanen2020], for the straight wall and the wall "
            "that is free to bend, and for layers that form instantaneously, in 3 000 hours and "
            "in 40 000 hours.",
            "**Wall with constant properties.** The solutions reproduce those of [@cakstins2026g], "
            "whose program was verified against exact solutions and CalculiX.",
            "**Thin layer.** The solution for a wall with a very thin layer follows @eq:thin, "
            "and the final difference between the two layers is $P (1 \\/ E_B - 1 \\/ E_L)$.",
            "**Theorems for steady tension.** Straight walls whose layers form with random "
            f"kinetics satisfy {n.name('stress')}, {n.name('lag')}, {n.name('usual')} and "
            f"{n.name('inwards')}. Layers with formation times from 3 000 to 5 million hours, "
            "in analyses sufficiently long for the creep strain to reach many times the elastic "
            f"strain, satisfy {n.name('before')}, as do the bars loaded above the yield stress "
            "in @tbl:bars.",
            "**Bounds for random materials.** For random creep rates within the bands, walls "
            "that creep, walls that also yield and a small three-dimensional body that also "
            f"yields satisfy {n.name('damage')}. Layers with random kinetics satisfy "
            f"{n.name('every-course')}, which gives the exact damage of a bar. The energy of "
            f"the difference between two histories in {n.name('forget')} does not increase in "
            "any time step, with and without yielding, and the creep work of a stress field "
            f"without load does not exceed the limit of {n.name('locked-in')}.",
            "**Rate law of the back stress.** Two bars without load, one with hardening and one "
            f"with creep, satisfy {n.name('damage')} and {n.name('locked-in')} during growth of "
            "the hardening modulus if the back stress follows @eq:back. With $X = H(t) p$ both "
            "bounds are exceeded.",
            "**Boiler tube.** The elastic response of a body whose stiffness changes agrees "
            "with that of a body with the current stiffness from the start. On the mesh of the "
            "tube the depth of each integration point, its properties and the regional mean are "
            "tested.",
            "**Formation strain.** The formation strain was implemented in CalculiX (see "
            "@sec:program).",
            "**Discretisation.** For the straight wall at 120 MPa, doubling the number of "
            f"slices changes the damage by {sig(100 * slices, 1)} %, and doubling the number of "
            f"time steps changes it by {sig(100 * steps, 1)} %. The discretisation error of the "
            "tube mesh was quantified in [@cakstins2026g].",
        ),
        text(
            "The proofs concern the equations. The programs that compute the numerical results are",
            "tested but not proved.",
        ),
    ]
