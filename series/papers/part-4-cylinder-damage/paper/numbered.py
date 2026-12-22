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
        ("C1",),
        standing="setting",
    ),
    Result(
        "surface-strain",
        "Proposition",
        "The strain rate at every depth",
        ("C2",),
        "Lean proves $abs(b u(b) - r u(r)) <= M (b^2 - r^2) \\/ 2$ for a displacement $u$ "
        "whose radial and hoop strains sum to within $M$ of zero. Its use for rates in the "
        "steady state, where $M = 0$, and the factor $2 \\/ sqrt(3)$ in @eq:record are "
        "derived in Appendix C.",
        standing="setting",
    ),
    Result(
        "steady",
        "Proposition",
        "The steady state of a graded wall",
        ("C5", "C6"),
        "Lean takes the form $c kappa (r) r^(-2 \\/ n)$ of the stress as a hypothesis and "
        "proves @eq:steady and the share $w_j$ of a ring from it. That this stress gives the "
        "creep rate $c^n \\/ r^2$ is derived in Appendix C.",
        standing="setting",
    ),
    Result(
        "uniform",
        "Corollary",
        "The equivalent uniform layer in a tube",
        (),
        "The sum over rings is the integral of {steady} cut at the ring edges, done by hand. "
        "With the shares $w_j$ the statements G1 and G2 of Part II [@cakstins2026b] and D5 "
        "of Part III [@cakstins2026c] apply as they stand: they are proved in Lean for any "
        "positive shares.",
        standing="setting",
    ),
    Result(
        "stress-state",
        "Proposition",
        "The stress state at a free surface",
        ("C3", "C4"),
        "Lean proves @eq:state, and @eq:factor for Spindler's form. That any other factor of "
        "the two stress ratios is likewise one number at a free surface follows from "
        "@eq:state without further proof.",
        standing="new",
    ),
    Result(
        "layer-triaxiality",
        "Proposition",
        "A layer does not raise the triaxiality within itself",
        ("C7",),
        "Lean proves the inequality in the form $sigma_r (r) <= -n c kappa (r) "
        "(r^(-2 \\/ n) - b^(-2 \\/ n)) \\/ sqrt(3)$. The division by the stress, and the "
        "case of equality, are derived in Appendix C.",
        standing="new",
    ),
    Result(
        "surface-damage",
        "Corollary",
        "Damage at the surface",
        (),
        "A division of the creep rate of {steady} by the ductility of {stress_state}, "
        "derived in Appendix C and not in Lean.",
        standing="new",
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
    by_hand_mark = "*[See Appendix B]*"
