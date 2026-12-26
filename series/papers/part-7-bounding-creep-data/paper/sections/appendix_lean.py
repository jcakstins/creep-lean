"""Appendix A: which Lean statements stand behind each numbered result."""

from __future__ import annotations

from paperkit import Context, bullets, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix A. The Lean statements behind each result {#app:lean}",
        text(
            "The files are in the folder `lean/Part7` of this paper in the repository. The exact",
            "Lean text of every statement, with its hypotheses and the axioms it depends on, is in",
            "`statements.md`, which is generated from the Lean sources. Those hypotheses are the",
            "authoritative ones.",
        ),
        text(
            "Mathlib [@mathlib2020] supplies the analysis: derivatives, integrals and spaces with",
            "a scalar product. It has no solid mechanics. The notions of this paper were defined",
            "for it: a structure with one displacement, the redistribution matrix, a finite",
            "element model as a set of integration points with strain matrices, the band, the gap,",
            "Hooke's law, the deviator and the von Mises band. A tensor is an array of nine",
            "numbers with the product of @eq:work.",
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
