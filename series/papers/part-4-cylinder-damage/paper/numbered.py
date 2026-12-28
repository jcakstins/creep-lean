"""The paper's numbered results.

They are declared once, in the order they appear. From that one list come the numbers
("Proposition 5"), the statement blocks, and the list in Appendix B that ties each result to its
Lean statements. The build stops if a Lean statement is cited that does not exist or is not proved,
or if a statement of the Lean development is cited nowhere.
"""

from __future__ import annotations

import paperkit
from paperkit import Result

# "setting" marks the known results of Section 2; "new" marks those of Section 3, which were not
# found in the sources read.
DECLARED = (
    Result(
        "closed-ends",
        "Proposition",
        "Axial stress and axial force without axial creep",
        ("C1", "C1a"),
        standing="setting",
    ),
    Result(
        "surface-strain",
        "Proposition",
        "Steady-state creep strain rate through the wall",
        ("C2", "C2a", "C2b"),
        standing="setting",
    ),
    Result(
        "steady",
        "Proposition",
        "Steady state of a graded wall",
        ("C5", "C5a", "C5b", "C5c", "C6", "C6a"),
        standing="setting",
    ),
    Result(
        "uniform",
        "Corollary",
        "Equivalent uniform layer in a tube",
        ("C6b",),
        standing="setting",
    ),
    Result(
        "stress-state",
        "Proposition",
        "Stress state and ductility factor in the wall",
        ("C3", "C4", "C4a", "C4b", "C4c"),
        standing="new",
    ),
    Result(
        "layer-triaxiality",
        "Proposition",
        "Bound on the stress ratio within a surface layer",
        ("C7", "C7a"),
        standing="new",
    ),
    Result(
        "surface-damage",
        "Corollary",
        "Time to a given damage at the surface",
        ("C8",),
        standing="new",
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
