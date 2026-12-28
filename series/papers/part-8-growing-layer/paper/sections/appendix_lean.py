"""Appendix A: the Lean statements of each numbered result."""

from __future__ import annotations

from paperkit import Context, bullets, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix A. Lean statements of the numbered results {#app:lean}",
        text(
            "The files are in the folder `lean/Part8` of this paper in the repository. The Lean",
            "text of every statement, with its hypotheses and the axioms on which it depends, is",
            "given in `statements.md`, which is generated from the Lean sources. Those",
            "hypotheses are authoritative.",
        ),
        text(
            "It is assumed throughout that integrands are integrable and that stresses and",
            "strains have a derivative from the right at every time. These conditions are not",
            "repeated in the text. The continuity conditions are stated below @eq:rate.",
        ),
        text(
            "The analysis is supplied by Mathlib [@mathlib2020]. The following notions were",
            "defined for the present work: a finite element model whose stiffness changes with",
            "time, a solution of it in the rate form, and a section of two materials. They",
            "extend the definitions of [@cakstins2026g]: integration points with strain",
            "matrices, the scatter band, the gap and the flow of a yielding material.",
        ),
        bullets(
            *(
                f"**{n.name(result.key)}.** "
                + ", ".join(f"{sid} `{name}`" for sid, name in n.theorem_names(result.key))
                + "."
                for result in n
            )
        ),
    ]
