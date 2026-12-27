"""The paper's numbered results.

They are declared once, in the order they appear: first the results that are known, which the
setting states in a line or two with their sources, then the three that carry the paper's two
observations. From that one list come the numbers ("Proposition 5"), the statement blocks,
and the list in Appendix B that ties each result to the Lean statements behind it. The build
stops if a Lean statement is cited that does not exist or is not proved, or if a statement of
the Lean development is cited nowhere.
"""

from __future__ import annotations

import paperkit
from paperkit import Result

# In order of appearance. Section 2 states the known results; Section 3 states and proves the
# observations.
DECLARED = (
    Result(
        "closed-ends",
        "Proposition",
        "Closed ends",
        ("C1", "C1a"),
        standing="setting",
    ),
    Result(
        "surface-strain",
        "Proposition",
        "The strain rate at every depth",
        ("C2", "C2a", "C2b"),
        standing="setting",
    ),
    Result(
        "steady",
        "Proposition",
        "The steady state of a graded wall",
        ("C5", "C5a", "C5b", "C5c", "C6", "C6a"),
        standing="setting",
    ),
    Result(
        "uniform",
        "Corollary",
        "The equivalent uniform layer in a tube",
        ("C6b",),
        standing="setting",
    ),
    Result(
        "stress-state",
        "Proposition",
        "The stress state at a free surface",
        ("C3", "C4", "C4a", "C4b", "C4c"),
        standing="new",
    ),
    Result(
        "layer-triaxiality",
        "Proposition",
        "A layer does not raise the triaxiality within itself",
        ("C7", "C7a"),
        standing="new",
    ),
    Result(
        "surface-damage",
        "Corollary",
        "Damage at the surface",
        ("C8",),
        standing="new",
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
