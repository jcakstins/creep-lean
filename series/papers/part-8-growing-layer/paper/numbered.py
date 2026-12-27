"""The paper's numbered results, declared once in the order they appear."""

from __future__ import annotations

import paperkit
from paperkit import Result

# "new" marks what was not found in the sources read; "setting" what is known, or follows from it in
# a few lines.
DECLARED = (
    Result("loop", "Proposition", "The total form gives out energy", ("W17",)),
    Result(
        "growth",
        "Proposition",
        "Growth adds nothing to the difference of two runs",
        ("W1", "W2", "W22"),
        standing="new",
    ),
    Result(
        "forget", "Theorem", "The energy between two histories never grows", ("W3",), standing="new"
    ),
    Result(
        "damage",
        "Theorem",
        "One run bounds the damage of a metal that changes",
        ("W4", "W5", "W18"),
        standing="new",
    ),
    Result(
        "displacement",
        "Corollary",
        "One run bounds a displacement while the stiffness grows",
        ("W6", "W19"),
        standing="new",
    ),
    Result(
        "locked-in",
        "Corollary",
        "A locked-in stress still spends only what it stored",
        ("W7", "W20"),
        standing="new",
    ),
    Result("course", "Proposition", "Another course of the stiffness", ("W8",), standing="new"),
    Result(
        "every-course",
        "Theorem",
        "One steady state bounds every course of the change",
        ("W9", "W21", "W23"),
        standing="new",
    ),
    Result("stress", "Proposition", "The stress of the layer", ("W10",), standing="new"),
    Result(
        "lag",
        "Theorem",
        "A layer that forms under load never leads",
        ("W11", "W12"),
        standing="new",
    ),
    Result(
        "usual",
        "Corollary",
        "The usual assessment is safe for such a layer",
        ("W13", "W24", "W26"),
        standing="new",
    ),
    Result(
        "before",
        "Theorem",
        "What it costs if the layer was there before the load",
        ("W14", "W15", "W25"),
        standing="new",
    ),
    Result("inwards", "Theorem", "A layer that grows inwards", ("W16",), standing="new"),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
