"""The paper's numbered results, declared once in the order they appear.

From this list come the numbers ("Proposition 5"), the statement blocks, and the list in
Appendix A that ties each result to the Lean statements behind it. The build stops if a Lean
statement is cited that does not exist or is not proved, or if one is cited nowhere.
"""

from __future__ import annotations

import paperkit
from paperkit import Result

DECLARED: tuple[Result, ...] = (
    Result(
        "separation",
        "Proposition",
        "Resistance equals growth load",
        ("G0", "G1", "G2", "G2a", "G2b"),
    ),
    Result("materials", "Proposition", "Comparison of materials", ("G3",)),
    Result(
        "ductility",
        "Proposition",
        "The ductility as a variable",
        ("G9", "G9a", "G10"),
    ),
    Result(
        "shape",
        "Proposition",
        "What the shape of the growth curve shows",
        ("G4", "G5"),
        standing="new",
    ),
    Result("arrest", "Proposition", "Slowing is not arrest", ("G6", "G7"), standing="new"),
    Result(
        "any-law",
        "Theorem",
        "Growth load of a dwell for any creep law",
        ("W1", "W2", "W3"),
        standing="new",
    ),
    Result(
        "transient",
        "Proposition",
        "The transient at the crack tip adds at most a fixed amount",
        ("W4", "W5", "W6"),
        standing="new",
    ),
    Result(
        "worst",
        "Proposition",
        "The worst relaxation for Norton creep",
        ("W7", "W7a", "W8", "W8a"),
        standing="new",
    ),
    Result("error", "Proposition", "An error in the driving length", ("G8",)),
    Result(
        "closed",
        "Proposition",
        "Depth in the two limits",
        ("L1", "L2", "L6"),
        "Not in Lean: the factor of a single shallow crack, which is a fit to finite elements, and "
        "the step from the energy of the strip to $C^*$, which is the argument of [@rice1968].",
    ),
    Result(
        "share",
        "Proposition",
        "The share of life beyond a depth",
        ("F7", "F7b", "F7a"),
        standing="new",
    ),
    Result(
        "wall",
        "Proposition",
        "The wall for which toughness does not matter",
        ("F8", "F9", "F10", "F11"),
        "F9 is the case of a constant geometry factor. F11 gives the limit in mm for the tabulated "
        "crack, with straight lines between the values of the table.",
        standing="new",
    ),
    Result(
        "held",
        "Proposition",
        "How a tube holds its wall at a long crack",
        ("F13", "F13a", "F14", "F14a"),
        "Lean starts from the stiffness of the wall, the pressure that pushes a deflection back "
        "and the moments in the ring. The stress intensity factors of the strip are computed.",
    ),
    Result(
        "powers",
        "Proposition",
        "Which stress and which creep rate enter $C^*$",
        ("L3", "L4"),
        standing="new",
    ),
    Result(
        "used",
        "Proposition",
        "Creep strain used up when the crack arrives",
        ("L5",),
        standing="new",
    ),
    Result(
        "extra",
        "Proposition",
        "The layer as a greater depth",
        ("F1", "F2", "F2a", "F12"),
        "By F12 every weight that does not fall from the mouth to the tip meets the condition. "
        "For an edge crack in a thick body the weight itself was computed and meets it. For tubes "
        "only the bound was compared, in the cases named in the text.",
        standing="new",
    ),
    Result(
        "bulk",
        "Theorem",
        "An assessment with bulk properties and the depth $a_e$ is safe",
        ("F3", "F4"),
        "That the ligament yields under its own proof stress is assumed.",
        standing="new",
    ),
    Result(
        "run",
        "Proposition",
        "A crack that runs through the layer",
        ("F5", "F6"),
        standing="new",
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
