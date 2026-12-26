"""The paper's numbered results, declared once in the order they appear."""

from __future__ import annotations

import paperkit
from paperkit import Result

DECLARED: tuple[Result, ...] = ()
# Result("key", "Proposition", "Its title", ("A1", "A2"), standing="new"),


class Numbered(paperkit.Numbered):
    declared = DECLARED
