"""The paper's numbered results.

They are declared once, in the order they appear: first the two known results for a single
material, which the formulation states with their sources, then the results of the paper.
From that one list come the numbers ("Proposition 5"), the statement blocks, and the list in
Appendix A that ties each result to the Lean statements behind it. The build stops if a Lean
statement is cited that does not exist or is not proved, or if a statement of the Lean
development is cited nowhere.
"""

from __future__ import annotations

import paperkit
from paperkit import Result

DECLARED = (
    Result(
        "return-map",
        "Proposition",
        "Start-of-dwell stress of the subsequent cycle",
        ("K0", "K0a", "K0b", "K0c", "K1", "K2"),
        standing="setting",
    ),
    Result(
        "once",
        "Proposition",
        "Accumulated creep strain without yielding in compression",
        ("K4", "K4a"),
        standing="setting",
    ),
    Result(
        "identity",
        "Proposition",
        "Creep strain of a slice in a dwell with elastic follow-up",
        ("F0", "F0a", "F1", "F1a", "F2"),
        standing="new",
    ),
    Result(
        "excess",
        "Corollary",
        "Bound on the excess creep strain of a slice",
        ("F3", "F4", "F5", "F5a"),
        standing="new",
    ),
    Result(
        "slice-rate",
        "Proposition",
        "Stress rate and follow-up factor of a slice",
        ("F6", "F6a", "F7", "F8", "F9"),
        standing="new",
    ),
    Result(
        "more",
        "Proposition",
        "Sufficient condition for at least the creep strain of the bulk",
        ("H1", "H1a", "H1b"),
        standing="new",
    ),
    Result(
        "less",
        "Proposition",
        "Sufficient condition for at most the creep strain of the bulk",
        ("H2",),
        standing="new",
    ),
    Result(
        "complete",
        "Proposition",
        "Criterion for the relative creep strain under strain control and Norton creep",
        ("H5", "H5a", "H5b"),
        standing="new",
    ),
    Result(
        "crossover",
        "Proposition",
        "Crossover time of the creep rates",
        ("H4", "H4a", "H4b", "H4c", "H4d", "H4e"),
        standing="new",
    ),
    Result(
        "scaled",
        "Corollary",
        "Creep strain for a proportional increase of yield stress and creep strength",
        ("H3", "H3a", "H3b"),
        standing="new",
    ),
    Result(
        "steady",
        "Proposition",
        "Steady start-of-dwell stress of a slice",
        ("K3", "K3a", "K3b", "K3c", "K3d", "K3e"),
        standing="new",
    ),
    Result(
        "steady-cycle",
        "Proposition",
        "Yielding in compression in the steady cycle",
        ("K5", "K5a"),
        standing="new",
    ),
    Result(
        "regions",
        "Corollary",
        "Limiting strain ranges for the relative creep strain",
        ("K6", "K6a"),
        standing="new",
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
