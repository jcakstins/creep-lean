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
        "Equality of resistance and growth load",
        ("G0", "G1", "G2", "G2a", "G2b"),
    ),
    Result("materials", "Proposition", "Comparison of materials", ("G3",)),
    Result(
        "ductility",
        "Proposition",
        "Growth load and depth for variable ductility",
        ("G9", "G9a", "G10"),
    ),
    Result(
        "shape",
        "Proposition",
        "Curvature of the depth as a function of the growth load",
        ("G4", "G5"),
        standing="new",
    ),
    Result(
        "arrest",
        "Proposition",
        "Sufficient conditions for crack passage and crack arrest",
        ("G6", "G7"),
        standing="new",
    ),
    Result(
        "any-law",
        "Theorem",
        "Bound on the growth load of a relaxation dwell for any creep law",
        ("W1", "W2", "W3"),
        standing="new",
    ),
    Result(
        "transient",
        "Proposition",
        "Bound including the transient at the crack tip",
        ("W4", "W5", "W6"),
        standing="new",
    ),
    Result(
        "worst",
        "Proposition",
        "Greatest growth load of a relaxation dwell for Norton creep",
        ("W7", "W7a", "W8", "W8a"),
        standing="new",
    ),
    Result("error", "Proposition", "Effect of an error in the driving length", ("G8",)),
    Result(
        "closed",
        "Proposition",
        "Crack depth in the two limits of the driving length",
        ("L1", "L2", "L6"),
        "Not in Lean: the factor of a single shallow crack, which is a fit to finite element "
        "results, and the step from the energy of the strip to $C^*$, which is the argument of "
        "[@rice1968].",
    ),
    Result(
        "share",
        "Proposition",
        "Fraction of the life beyond a given depth",
        ("F7", "F7b", "F7a"),
        standing="new",
    ),
    Result(
        "wall",
        "Proposition",
        "Limiting wall thickness for collapse before fracture",
        ("F8", "F9", "F10", "F11"),
        "F9 is the case of a constant geometry factor. F11 gives the limit in mm for the tabulated "
        "crack, with linear interpolation between the values of the table.",
        standing="new",
    ),
    Result(
        "held",
        "Proposition",
        "Rotational restraint of the wall at a long crack in a tube",
        ("F13", "F13a", "F14", "F14a"),
        "Lean starts from the stiffness of the wall, the pressure that opposes a deflection "
        "and the moments in the ring. The stress intensity factors of the strip are computed.",
    ),
    Result(
        "powers",
        "Proposition",
        "Creep power of the layer relative to two approximations",
        ("L3", "L4"),
        standing="new",
    ),
    Result(
        "used",
        "Proposition",
        "Creep strain accumulated during growth to a given depth",
        ("L5",),
        standing="new",
    ),
    Result(
        "extra",
        "Proposition",
        "Bound on the stress intensity factor for a penetrated layer of higher strength",
        ("F1", "F2", "F2a", "F12"),
        "By F12 every weight function that does not decrease from the mouth to the tip meets the "
        "condition. For an edge crack in a thick body the weight function itself was computed and "
        "meets it. For tubes only the bound was compared, in the cases named in the text.",
        standing="new",
    ),
    Result(
        "bulk",
        "Theorem",
        "Fracture assessment with bulk properties and the depth $a_e$",
        ("F3", "F4"),
        "That the ligament yields under its own proof stress is assumed.",
        standing="new",
    ),
    Result(
        "run",
        "Proposition",
        "Arrest of a crack that becomes unstable in the layer",
        ("F5", "F6"),
        standing="new",
    ),
)


class Numbered(paperkit.Numbered):
    declared = DECLARED
