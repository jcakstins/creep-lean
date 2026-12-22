"""The paper's numbered results: lemmas, propositions, theorems and corollaries.

They are declared once, in the order they appear. From that one list come the numbers
("Proposition 4"), the statement blocks, and the list in Appendix B that ties each result to
the Lean statements behind it. The build stops
if a Lean statement is cited that does not exist or is not proved, or if a statement of the
Lean development is cited nowhere.
"""

from __future__ import annotations

import paperkit
from paperkit import Result

# In order of appearance. The first five are statements of the setting, given in Section 2 in
# a line or two each. The last two, marked "new", carry the two claims of the paper (not found
# in the sources read): each is a few lines of algebra, and what is claimed is the consequence
# drawn from it, not the algebra.
DECLARED = (
    Result("slice-strain", "Proposition", "The creep strain of a slice", ("D1",)),
    Result(
        "measured",
        "Proposition",
        "The specimen records the creep strain of every slice",
        ("D2",),
    ),
    Result("order", "Proposition", "Slices crack in the order of their ductilities", ("D3",)),
    Result(
        "bar-steady",
        "Proposition",
        "The steady state of a round bar is uniaxial",
        ("T1", "T2", "T3"),
        "Lean takes the equal radial and hoop creep rates of T1 as a hypothesis of T2. That "
        "the uniaxial state does creep with those rates is checked by computer algebra.",
    ),
    Result(
        "thin-layer",
        "Proposition",
        "Hoop stress of a thin layer before the steady state",
        ("T4",),
    ),
    Result(
        "service",
        "Corollary",
        "A layer that hardens under load",
        (),
        "The identity is that of {slice_strain}, whose proof uses only the shared strain and so "
        "holds when the creep laws change with time; Lean states it for fixed laws. That the "
        "stress of the layer stays between its start value and its final steady-state value "
        "is proved in Part II for a uniform layer hardened at once (two bars, with the bulk "
        "as the bar that starts above its steady-state stress) and is observed in the solver "
        "for a layer that hardens gradually.",
        "new",
    ),
    Result(
        "stress-modified",
        "Proposition",
        "Stress and damage rate in a graded layer against a uniform one",
        ("D4", "D5"),
        "Lean states the damage rates. The steady-state stresses and the uniform layer with "
        "the same creep rate are those of Part II. The sizes for the published layers are "
        "computed, not proved.",
        "new",
    ),
)
assert all(result.standing in ("setting", "new") for result in DECLARED)


class Numbered(paperkit.Numbered):
    declared = DECLARED
    by_hand_mark = "*[See Appendix B]*"

    def line(self, key: str, *lines: str) -> str:
        """A statement of the setting in running text: number, title, the statement in a line
        or two, and the Lean statements that it rests on."""
        _, result = self._results[key]
        body = " ".join(" ".join(line.split()) for line in lines)
        return f"**{self.name(key)}** ({result.title}; Lean {self.lean(key)}). {body}"
