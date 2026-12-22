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
        ("K1", "K2"),
        "Lean proves the two cases for the stress of a perfectly plastic slice, written as "
        "the elastic trial stress held within the yield stress.",
        standing="setting",
    ),
    Result(
        "once",
        "Proposition",
        "A slice that never yields in compression",
        ("K4",),
        standing="setting",
    ),
    Result(
        "identity",
        "Proposition",
        "The creep strain of a slice in a dwell with follow-up",
        ("F1", "F2"),
        "Lean takes @eq:follow and the shared strain as the definition of the dwell and "
        "does not derive @eq:follow from a structure in series. Both identities are also "
        "checked by computer algebra.",
        standing="new",
    ),
    Result(
        "excess",
        "Corollary",
        "How far a slice can run ahead of the section",
        ("F3", "F4", "F5"),
        standing="new",
    ),
    Result(
        "slice-rate",
        "Proposition",
        "Each slice has a follow-up factor of its own",
        ("F6", "F7", "F8", "F9"),
        "Lean proves @eq:rate as a right derivative, and the bounds on it as inequalities "
        "between rates. The factor $Z_i$ is the paper's name for their ratio.",
        standing="new",
    ),
    Result(
        "more",
        "Proposition",
        "When a hard slice has more creep strain than the bulk",
        ("H1", "H1a"),
        "Lean proves the general comparison H1 for two creep laws and a factor $q$, and the "
        "Norton case H1a with the hypothesis written as $k^(1 \\/ n) sigma_(0 B) <= "
        "sigma_(0 L)$.",
        standing="new",
    ),
    Result(
        "less",
        "Proposition",
        "When it has less",
        ("H2",),
        standing="new",
    ),
    Result(
        "crossover",
        "Proposition",
        "When the creep rate of the slice overtakes the bulk's",
        ("H4", "H4a"),
        "Lean proves both for the closed form of Norton relaxation, which statement A4 of "
        "Part I proves to be the solution. That the creep strain is still behind at $t_r$ "
        "follows by integrating the two rates and is not in Lean.",
        standing="new",
    ),
    Result(
        "scaled",
        "Corollary",
        "A slice harder by one factor in yield and in creep",
        ("H3", "H3a"),
        standing="new",
    ),
    Result(
        "steady",
        "Proposition",
        "The start-of-dwell stress of a hard slice falls from cycle to cycle",
        ("K3",),
        "Lean proves the limit for any sequence that obeys the recurrence of {return_map}, "
        "with the stress drop of a dwell as a function of its start stress. That Norton "
        "relaxation of a fixed length gives such a function follows by hand from its "
        "closed form, which is checked by computer algebra.",
        standing="new",
    ),
    Result(
        "steady-cycle",
        "Proposition",
        "The steady cycle of a hard slice",
        ("K5",),
        standing="new",
    ),
    Result(
        "regions",
        "Corollary",
        "Where the layer is ahead of the bulk and where it is behind",
        (),
        "It combines Propositions {steady_n}, {more_n} and {less_n} by hand. Lean proves each "
        "of the three; "
        "the combination is not in Lean.",
        standing="new",
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
