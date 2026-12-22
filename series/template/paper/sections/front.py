"""The title block and the abstract."""

from __future__ import annotations

from paperkit import SERIES, Context, opening, text

TITLE = "__TITLE__"
SUBTITLE = "What the paper asks, in one sentence"
DATE = "undated"
AUTHORS = "**Janis Cakstins**"
STATUS = (
    f"Part __ROMAN__ of the series *{SERIES}*. Draft of {DATE}. Not peer reviewed and not "
    "submitted anywhere."
)


def section(paper: Context) -> list:
    return [opening.notice(), "---", text("**Abstract.**"), "---"]
