"""Appendix A: which Lean statements stand behind each numbered result."""

from __future__ import annotations

from paperkit import Context, bullets, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix A. The Lean statements behind each result {#app:lean}",
        text(
            "The files are in the folder `lean/Part8` of this paper in the repository. The exact",
            "Lean text of every statement, with its hypotheses and the axioms it depends on, is in",
            "`statements.md`, which is generated from the Lean sources. Those hypotheses are the",
            "authoritative ones.",
        ),
        text(
            "Integrals are over quantities that can be integrated, and a stress or strain has a",
            "rate from the right at every time. The text does not repeat such conditions. What may",
            "not jump is said once, below @eq:rate.",
        ),
        text(
            "Mathlib [@mathlib2020] supplies the analysis. The notions of this paper were defined",
            "for it: a finite element model whose stiffness changes with time, a run of it in the",
            "rate form, and a section of two metals. They build on the definitions of Part VII:",
            "integration points with strain matrices, the band, the gap and the flow of a metal",
            "that yields.",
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
