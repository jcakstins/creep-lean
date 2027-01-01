"""Section 11: limitations and further work."""

from __future__ import annotations

from paperkit import Context, bullets, text

from facts import facts, upper


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Limitations and further work {#sec:limits}",
        bullets(
            "**Validity of the band.** The band is an assumption about the material, and the "
            "theorems apply only if the material remains in it. The Haynes 25 tubes show that a "
            "material can lie outside a band that is extrapolated beyond its tests, and that the "
            "error can be non-conservative.",
            f"**Existence of a history.** {n.name('history')} proves this for loads and prescribed "
            "strains that are continuous in time and for creep rates that are a continuous "
            "function of stress and "
            "time, whose slope is bounded for bounded stress, and that do not decrease with "
            "stress, such as Norton creep with an exponent of at least 1. For discontinuous loads "
            "or prescribed strains, "
            "for creep rates that depend on the history and for materials that yield it is "
            "assumed. The bounds hold for every history that satisfies the equations.",
            "**Two solutions: single stress at each point.** The condition for the structures in "
            f"which two solutions bound the creep strain ({n.name('exactly')}) is proved only for "
            "a single stress at each point. For a solid with several displacements no such "
            "condition is available. The curves of the band must not decrease with stress.",
            "**Wide scatter.** For data within a factor of 2 the bound at the corner of the pipe "
            f"is up to {upper(100 * max(f.pipe_excess[2.0]), 3)} % above the most adverse "
            "material found (@sec:bounds). It is not known how much of this difference is "
            "an overestimate by the bound.",
            "**Small damage.** The bound is derived from an energy and is therefore not close "
            "where the damage is small. In the boiler tube it is several times the largest damage "
            "found (@sec:tube-bounds).",
            "**Scatter of the yield stress.** If the yield stress is only known within limits, "
            "the bound includes the plastic flow of every material between them and increases "
            "considerably (@tbl:plate). The hardening modulus must be known and constant in time, "
            "and the hardening must be kinematic and in proportion to the plastic strain. "
            f"{n.name('yield')} is stated for the full tensors of a solid and for bars. Its "
            "application to plane stress and to shells that yield has not been derived.",
            "**Ductility.** The scatter of the ductility enters the damage directly and cannot be "
            "reduced by any theorem on equilibrium. The minimum ductility must therefore be used.",
            "**Pre-carburised layer.** In the tube analyses the layer is present before loading. "
            "It was shown in [@cakstins2020] that a layer that forms during creep avoids the "
            "initial redistribution of stress in a pre-carburised component and accumulates less "
            "damage. The effects of modulus and yield stress in @tbl:one-at-a-time are those of a "
            "pre-carburised component and are probably too large for service. A creep rate and a "
            "ductility that change with time are covered by the theorems. A modulus that changes "
            "with time, because of the temperature or the growth of a layer, is not.",
            "**Small strains and linear elasticity.** The late stage of creep, in which necking "
            "occurs or cracks open, is not covered, nor is damage that reduces the elastic "
            "stiffness. An increase of the creep rate due to damage is covered as long as the rate "
            "remains in the band.",
            "**Direction of creep.** In the von Mises band the magnitude of the creep rate is "
            "uncertain, but not its direction. A steel with anisotropic creep requires a wider set "
            f"$M$. {n.name('one-run')} holds for it, but the gap requires another formula.",
            f"**Discretisation.** {n.name('body')} holds for the body itself, but its trial "
            "solution must be in equilibrium with the load at every point, whereas a finite "
            "element trial solution satisfies equilibrium only for the displacements of the mesh. "
            "The numerical results are therefore bounds for finite element models, and the "
            "discretisation error is additional (@sec:mesh). It was estimated by mesh refinement "
            "and is not proved. The same applies to the rounding error, which is far smaller "
            "according to the comparisons with exact solutions.",
            "**Regional means.** In a solid the bound applies to a mean over a region, or to a "
            "displacement whose unit load has a stress of finite energy. The displacement of a "
            "single point does not satisfy this condition.",
            "**Computed results.** The theorems are proved in Lean. The numerical results are "
            "obtained with Python code that was tested against the theorems, exact solutions and "
            "CalculiX. The code itself is not proved correct.",
            "**Experimental validation.** The published tests examine the band in structures with "
            "a single displacement. No published test was identified of a structure for which "
            f"{n.name('one-run')} is required.",
            "**Data extraction.** The tables of the two NASA reports were read from scans by the "
            "AI model and checked against the values derived from them in the reports.",
        ),
        text(
            "**Sources not consulted in full.** R5 and R6 themselves were not available. The",
            "papers of Martin, Leckie and Ponter [@martin1966; @leckiemartin1967;",
            "@leckieponter1970; @ponter1974] and of Ladevèze [@ladeveze2006] were consulted only",
            "as abstracts or in later descriptions, and the second paper of Edelstein and",
            "Reichel [@reicheledelstein1980] only as an abstract. An earlier bound over a band",
            "of creep laws may exist in sources that were not identified.",
        ),
        text(
            "**Further work.** The most important step is an experimental test: a beam that is",
            "free to extend and bend, made of a steel whose scatter has been measured on bars of",
            "the same cast, with the displacement bounded before the test. For the carburised",
            "layer a second creep test is required, on a carburised bar loaded without bending,",
            "together with tests of the layer in dwells. Further topics are a modulus that",
            "increases as the layer grows, a proof for the discretisation error, and a",
            "post-processing program that evaluates the bound from the output of an existing",
            "finite element analysis.",
        ),
    ]
