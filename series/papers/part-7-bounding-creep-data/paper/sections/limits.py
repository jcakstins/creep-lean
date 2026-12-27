"""Section 11: the limits, and what comes next."""

from __future__ import annotations

from paperkit import Context, bullets, text

from facts import facts, percent


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Limits {#sec:limits}",
        bullets(
            "**The band is an assumption about the metal.** The theorems say what follows if the "
            "metal stays in it. The tubes of Haynes 25 show that it can leave a band that was "
            "stretched beyond its tests, and on the unsafe side.",
            "**Wide scatter.** For data within a factor of 2 the bound at the corner of the pipe "
            f"is up to {percent(max(f.pipe_excess[2.0]))} % above the worst material found "
            "(@sec:bounds). How much of this distance is in the bound is not known.",
            "**Small damage.** The bound starts from an energy, so it is loose where the damage is "
            "small. In the boiler tube it is several times the worst damage found "
            "(@sec:tube-bounds).",
            "**Scatter in the yield stress is expensive.** If the yield stress is only known "
            "within limits, the bound pays for the plastic flow of every metal between them "
            "(@tbl:plate). The hardening modulus must be known, and the hardening must be in "
            "proportion to the plastic strain.",
            "**The ductility.** Its scatter goes straight into the damage. No theorem about "
            "balance can reduce it, so the lowest ductility must be used.",
            "**The tube has its layer before it is loaded.** The author's thesis shows that a "
            "layer that forms during creep avoids the early redistribution of stress that a "
            "pre-carburised one goes through, and takes less damage [@cakstins2020]. The effects "
            "of modulus and yield stress in @tbl:one-at-a-time are those of a pre-carburised "
            "part, and are probably too large for service. A creep rate and a ductility that "
            "change in time are covered by the theorems. A modulus that grows in time is not.",
            "**Small strains and linear elasticity.** The late stage of creep, in which a bar "
            "necks or cracks open, is not covered, nor is damage that softens the elastic "
            "response. The faster creep that damage causes is covered as long as it stays in the "
            "band.",
            "**Creep along the deviator.** The von Mises band leaves the size of the creep rate "
            "open, not its direction. A steel that creeps faster in one direction needs a wider "
            f"set $M$. {n.name('one-run')} holds for it, but the gap needs another formula.",
            f"**The numbers are for finite element models.** {n.name('body')} holds for the body "
            "itself, but its trial must balance the load at every point, and a trial by finite "
            "elements does so only for the displacements of the mesh. The error of the mesh comes "
            "on top "
            "(@sec:mesh). It was measured on finer meshes and is not proved. So was the rounding "
            "error of the computer, which is far smaller.",
            "**Means, not points.** In a solid the bound is for a displacement or a mean over a "
            "region.",
            "**Computed, not proved.** Lean proves the theorems. The numbers come from Python code "
            "that was tested against them, against exact solutions and against CalculiX. The code "
            "itself is not proved correct.",
            "**Not yet tested in a component.** The published tests check the band in structures "
            "with one displacement. No test was found of a structure for which "
            f"{n.name('one-run')} is needed.",
            "**Data read by machine.** The tables of the two NASA reports were read from scans by "
            "the AI model and checked against the values that the reports derive from them.",
        ),
        text(
            "**Sources not read.** R5 and R6 themselves. The papers of Martin, Leckie and Ponter",
            "[@martin1966; @leckiemartin1967; @leckieponter1970; @ponter1974] and of Ladevèze",
            "[@ladeveze2006] were read as abstracts or in later descriptions only, and Edelstein",
            "and Reichel's second paper [@reicheledelstein1980] as an abstract. An earlier bound",
            "over a band of creep laws may exist in sources that we did not find.",
        ),
        text(
            "**Next.** The most useful step is a test: a beam that stretches and bends, made of a",
            "steel whose scatter has been measured on bars of the same cast, with the displacement",
            "bounded before the test. For the layer it is a second creep test of carburised steel,",
            "on a bar that is loaded straight, and tests of the layer in dwells. Others are a",
            "modulus that grows with the layer, a proof for the error of the mesh, and a small",
            "program that reads the output of an existing finite element run and returns the",
            "bound.",
        ),
    ]
