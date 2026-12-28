"""The paper's numbered results, declared once in the order they appear."""

from __future__ import annotations

import paperkit
from paperkit import Result

# "new" marks what was not found in the sources read; "setting" what is known, or follows from it in
# a few lines.
DECLARED = (
    Result("loop", "Proposition", "Net energy release of the total form", ("W17",)),
    Result(
        "growth",
        "Proposition",
        "Effect of stiffness growth on the energy of the difference",
        ("W1", "W2", "W22"),
        standing="new",
    ),
    Result(
        "forget",
        "Theorem",
        "Energy of the difference between two histories",
        ("W3",),
        standing="new",
    ),
    Result(
        "damage",
        "Theorem",
        "Bound on creep damage for evolving properties",
        ("W4", "W5", "W18"),
        standing="new",
    ),
    Result(
        "displacement",
        "Corollary",
        "Bound on displacement for increasing stiffness",
        ("W6", "W19"),
        standing="new",
    ),
    Result(
        "locked-in",
        "Corollary",
        "Creep work of a self-equilibrated stress field",
        ("W7", "W20"),
        standing="new",
    ),
    Result(
        "course",
        "Proposition",
        "Equivalent solution for a different compliance history",
        ("W8",),
        standing="new",
    ),
    Result(
        "every-course",
        "Theorem",
        "Bound on creep damage for arbitrary kinetics",
        ("W9", "W21", "W23"),
        standing="new",
    ),
    Result(
        "stress",
        "Proposition",
        "Bounds on the stress of a layer formed under load",
        ("W10",),
        standing="new",
    ),
    Result(
        "lag",
        "Theorem",
        "Strain lag of a layer formed under load",
        ("W11", "W12"),
        standing="new",
    ),
    Result(
        "usual",
        "Corollary",
        "Conservatism of the homogeneous assessment under steady tension",
        ("W13", "W24", "W26"),
        standing="new",
    ),
    Result(
        "before",
        "Theorem",
        "Excess creep strain of a pre-carburised layer",
        ("W14", "W15", "W25"),
        standing="new",
    ),
    Result(
        "inwards",
        "Theorem",
        "Surface creep strain of a layer growing into the bulk",
        ("W16",),
        standing="new",
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
