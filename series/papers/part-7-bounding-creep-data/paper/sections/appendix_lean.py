"""Appendix A: the Lean statements of each numbered result."""

from __future__ import annotations

from paperkit import Context, bullets, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix A. Lean statements of the numbered results {#app:lean}",
        text(
            "The files are in the folder `lean/Part7` of this paper in the repository. The exact",
            "Lean text of every statement, with its hypotheses and the axioms on which it depends,",
            "is given in `statements.md`, which is generated from the Lean sources. Those",
            "hypotheses are authoritative.",
        ),
        text(
            "The analysis is supplied by Mathlib [@mathlib2020]: derivatives, integrals and spaces",
            "with a scalar product. It contains no solid mechanics. The following notions were",
            "defined for the present work: a structure with a single displacement, the",
            "redistribution matrix, a finite element model as a set of integration points with",
            "strain matrices, the band, the gap, Hooke's law, the deviator and the von Mises band.",
            "A tensor is an array of nine numbers with the product of @eq:work.",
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
