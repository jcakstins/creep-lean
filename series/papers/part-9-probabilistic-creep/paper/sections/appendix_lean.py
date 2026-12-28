"""Appendix A: the Lean statements of each numbered result."""

from __future__ import annotations

from paperkit import Context, bullets, text


def section(paper: Context) -> list:
    n = paper.numbered
    return [
        "## Appendix A. Lean statements of the numbered results {#app:lean}",
        text(
            "The files are in the folder `lean/Part9` of this paper in the repository. The Lean",
            "text of every statement, with its hypotheses and the definitions on which it rests,",
            "is given in `statements.md`, which is generated from the Lean sources. Those",
            "hypotheses are authoritative.",
        ),
        text(
            "It is assumed throughout that random quantities are measurable, that integrands are",
            "integrable and that creep strains are continuous in time, with a derivative from the",
            "right at every time. These conditions are not repeated in the text.",
        ),
        text(
            "The analysis and the probability theory are supplied by Mathlib [@mathlib2020]. The",
            "following notions were defined for the present work: the rank of a cast among",
            "tested casts, exchangeable casts, the damage of a cast from the reference curve,",
            "the weight of life, the redistribution time and the strength of a cast. The",
            "component, the scatter band, the trial solution and its gap are those of",
            "[@cakstins2026g].",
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
