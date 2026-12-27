"""Section 8: how the proofs, the equations and the numbers were checked."""

from __future__ import annotations

from paperkit import Context, bullets, sig, text

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    fine = f.results["fineness"]
    slices, steps = (abs(fine[key] / fine["usual"] - 1) for key in ("slices", "steps"))
    return [
        "## How the results were checked {#sec:verification}",
        bullets(
            f"**Proofs.** The {len(paper.sources.statements)} statements behind the numbered "
            "results are proved in Lean 4 [@demoura2021], with the library Mathlib "
            "[@mathlib2020]. Appendix A lists them.",
            "**Equations.** The equations behind the results are derived a second time by "
            f"computer algebra, in {paper.sources.steps} steps that can be read and rerun.",
            "**Links.** The file `links.md` names what stands behind each numbered result, each "
            "equation and each function that computes a formula: a Lean statement, a step of "
            "algebra or a test.",
            "**The run of a growing wall.** It agrees with an implicit solver of another kind from "
            "SciPy [@virtanen2020], straight and bent, for layers that form in no time, in 3 000 "
            "and in 40 000 hours.",
            "**A wall that does not change** gives the numbers of Part VII, whose program was "
            "compared with exact solutions and with CalculiX [@cakstins2026g].",
            "**The thin layer.** A wall with a very thin layer follows @eq:thin, and in the end "
            "the two layers differ by $P (1 \\/ E_B - 1 \\/ E_L)$.",
            "**The theorems for tension.** Straight walls whose layers form on random courses keep "
            f"to {n.name('stress')}, {n.name('lag')}, {n.name('usual')} and {n.name('inwards')}. "
            "Layers that take from 3 000 to 5 million hours to form, in runs so long that they "
            f"creep many elastic strains, keep to {n.name('before')}, and so do the bars above the "
            "yield stress of @tbl:bars.",
            "**The bounds against random metals.** Metals with random creep rates in the bands, in "
            "walls that creep and in walls and a small solid that also yield, all stay below "
            f"{n.name('damage')}. Layers with random courses stay below {n.name('every-course')}, "
            "which gives the exact damage of a bar. The energy between two histories of "
            f"{n.name('forget')} grows in no step, with and without yielding, and a stress without "
            f"load does no more creep work than {n.name('locked-in')} allows.",
            "**The law of the back stress.** Two bars without load, one that hardens and one that "
            f"creeps, keep to {n.name('damage')} and {n.name('locked-in')} while the modulus of "
            "the hardening grows, if the back stress follows @eq:back. With $X = H(t) p$ they "
            "exceed both bounds.",
            "**The tube.** The elastic answers of a solid whose stiffness changes agree with those "
            "of a solid that has the stiffness of the instant from the start. On the mesh of the "
            "tube the depth of each point, its properties and the mean over the region are tested.",
            "**The formation strain** was put into CalculiX (@sec:program).",
            "**Fineness.** In the straight wall at 120 MPa, twice as many slices change the damage "
            f"by {sig(100 * slices, 1)} % and twice as many time steps by "
            f"{sig(100 * steps, 1)} %. The error of the mesh of the tube was measured in Part VII.",
        ),
        text(
            "The proofs are about the equations. The programs that compute the numbers are tested",
            "and not proved.",
        ),
    ]
