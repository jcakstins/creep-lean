"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, text

TITLE = "Distribution-free probabilistic bounds on creep damage"
SUBTITLE = "Method, material and component, as a noun phrase"
DATE = "undated"
AUTHORS = "**Janis Cakstins**"
STATUS = f"Draft of {DATE}. Not peer reviewed and not submitted anywhere."


def section(paper: Context) -> list:
    return [
        tb.note(
            "**Produced with AI.** Claude, an AI model made by Anthropic, wrote the proofs, the "
            "code and the text of this paper under the author's direction. A computer program "
            "checked the proofs. It did not check the assumptions. The principal ones are listed "
            "under Limitations. The author has not yet reviewed this draft, and it needs review "
            "by a specialist.",
            kind="warning",
        ),
        "---",
        text("**Abstract.**"),
        "---",
    ]
