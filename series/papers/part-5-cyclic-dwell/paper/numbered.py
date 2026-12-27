"""The paper's numbered results.

They are declared once, in the order they appear: first the two results that are known for a
single material, which the setting states with their sources, then the results of the paper.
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
        "The next start-of-dwell stress",
        ("K0", "K0a", "K0b", "K0c", "K1", "K2"),
        standing="setting",
    ),
    Result(
        "once",
        "Proposition",
        "A slice that never yields in compression",
        ("K4", "K4a"),
        standing="setting",
    ),
    Result(
        "identity",
        "Proposition",
        "The creep strain of a slice in a dwell with follow-up",
        ("F0", "F0a", "F1", "F1a", "F2"),
        standing="new",
    ),
    Result(
        "excess",
        "Corollary",
        "How far a slice can run ahead of the section",
        ("F3", "F4", "F5", "F5a"),
        standing="new",
    ),
    Result(
        "slice-rate",
        "Proposition",
        "Each slice has a follow-up factor of its own",
        ("F6", "F6a", "F7", "F8", "F9"),
        standing="new",
    ),
    Result(
        "more",
        "Proposition",
        "When a hard slice has at least the creep strain of the bulk",
        ("H1", "H1a", "H1b"),
        standing="new",
    ),
    Result(
        "less",
        "Proposition",
        "When it has at most that of the bulk",
        ("H2",),
        standing="new",
    ),
    Result(
        "complete",
        "Proposition",
        "When the comparison comes out the same for every dwell length",
        ("H5", "H5a", "H5b"),
        standing="new",
    ),
    Result(
        "crossover",
        "Proposition",
        "When the creep rate of the slice overtakes the bulk's",
        ("H4", "H4a", "H4b", "H4c", "H4d", "H4e"),
        standing="new",
    ),
    Result(
        "scaled",
        "Corollary",
        "A slice harder by one factor in yield and in creep",
        ("H3", "H3a", "H3b"),
        standing="new",
    ),
    Result(
        "steady",
        "Proposition",
        "The start-of-dwell stress of a hard slice falls from cycle to cycle",
        ("K3", "K3a", "K3b", "K3c", "K3d", "K3e"),
        standing="new",
    ),
    Result(
        "steady-cycle",
        "Proposition",
        "The steady cycle of a hard slice",
        ("K5", "K5a"),
        standing="new",
    ),
    Result(
        "regions",
        "Corollary",
        "Where the layer is ahead of the bulk and where it is behind",
        ("K6", "K6a"),
        standing="new",
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
