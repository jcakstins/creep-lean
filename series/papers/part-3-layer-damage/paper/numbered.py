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

# In order of appearance. The first five are preliminary results, given in Section 2 in a line or
# two each. The last two, marked "new", are the contributions of the paper (not found in the
# sources read): each is a few lines of algebra, and what is claimed is the consequence drawn from
# it, not the algebra.
DECLARED = (
    Result("slice-strain", "Proposition", "Creep strain of a slice", ("D1",)),
    Result(
        "measured",
        "Proposition",
        "Creep strain of a slice relative to the strain of the specimen",
        ("D2",),
    ),
    Result("order", "Proposition", "Order in which slices reach unit damage", ("D3",)),
    Result(
        "bar-steady",
        "Proposition",
        "Steady-state stresses in a solid round bar",
        ("T1", "T2", "T5", "T6", "T3"),
    ),
    Result(
        "thin-layer",
        "Proposition",
        "Hoop stress of a thin layer after uniaxial flow",
        ("T4",),
    ),
    Result(
        "service",
        "Proposition",
        "Creep strain of a layer formed under load and of a pre-carburised layer",
        ("S1", "S2", "S3", "S4"),
        standing="new",
    ),
    Result(
        "stress-modified",
        "Proposition",
        "Stress and damage rate in a graded layer relative to a uniform layer",
        ("D4", "D5", "D6"),
        standing="new",
    ),
)
assert all(result.standing in ("setting", "new") for result in DECLARED)


class Numbered(paperkit.Numbered):
    declared = DECLARED

    def line(self, key: str, *lines: str) -> str:
        """A preliminary result in running text: number, title, the statement in a line or two,
        and the Lean statements that it rests on."""
        _, result = self._results[key]
        body = " ".join(" ".join(line.split()) for line in lines)
        return f"**{self.name(key)}** ({result.title}; Lean {self.lean(key)}). {body}"
