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
            "**The run of a growing wall.** It agrees with an implicit solver of another kind from "
            "SciPy [@virtanen2020], straight and bent, for layers that form in no time, in 3 000 "
            "and in 40 000 hours.",
            "**A wall that does not change** gives the numbers of Part VII, whose program was "
            "compared with exact solutions and with CalculiX [@cakstins2026g].",
            "**The thin layer.** A wall with a very thin layer follows @eq:thin, and in the end "
            "the two layers differ by $P (1 \\/ E_B - 1 \\/ E_L)$. Layers that take from 3 000 to "
            "5 million hours to form, in runs so long that they creep many elastic strains, keep "
            f"to {n.name('before')}.",
            "**The theorems against random metals.** Metals with random creep rates in the bands, "
            f"and layers with random courses, all stay below the bounds. The energy of "
            f"{n.name('forget')} falls in every step, with and without yielding.",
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
