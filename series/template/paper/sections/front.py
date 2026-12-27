"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import SERIES, Context, text

TITLE = "__TITLE__"
SUBTITLE = "What the paper asks, in one sentence"
DATE = "undated"
AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part __ROMAN__ of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed and not "
    "submitted anywhere."
)


def section(paper: Context) -> list:
    return [
        tb.note(
            "**Produced with AI.** Claude, an AI model made by Anthropic, wrote the proofs, the "
            "code and the text of this paper under the author's direction. A computer program "
            "checked the proofs. It did not check the assumptions, which are listed under Limits. "
            "The author has not yet reviewed this draft, and it needs review by a specialist.",
            kind="warning",
        ),
        "---",
        text("**Abstract.**"),
        "---",
    ]
