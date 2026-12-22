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
        ("G0", "G1", "G2"),
        "Lean assumes a continuous growth function. Where the ductility jumps, as at the edge "
        "of a layer, the result is applied to each side in turn.",
    ),
    Result("materials", "Proposition", "Comparison of materials", ("G3",)),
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
        "The transient at the crack tip adds a fixed amount",
        ("W4", "W5", "W6"),
        "Lean proves the bound for one driving length in both terms. The elastic length in the "
        "second term, used in the example, follows from W4, which holds for any size of the "
        "transient.",
        standing="new",
    ),
    Result(
        "worst",
        "Proposition",
        "The worst relaxation for Norton creep",
        ("W7",),
        "Lean states the greatest value and when it is reached. That the growth load is "
        "@eq:master at every other relaxation ratio is derived in the text and checked by "
        "computer algebra.",
        standing="new",
    ),
    Result(
        "closed",
        "Proposition",
        "Depth in the two limits",
        ("L1", "L2"),
        "The two driving lengths are not in Lean.",
    ),
    Result("share", "Proposition", "The share of life beyond a depth", ("F7",), standing="new"),
    Result(
        "wall",
        "Proposition",
        "The wall for which toughness does not matter",
        ("F8", "F9"),
        "Lean proves it for a constant geometry factor. The values of @tbl:toughness use the "
        "factor of the depth and are computed.",
        standing="new",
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
        "The layer as extra depth",
        ("F1", "F2"),
        "The condition on the weight is a hypothesis in Lean. It was checked for the cases named "
        "in the text.",
        standing="new",
    ),
    Result(
        "bulk",
        "Theorem",
        "An assessment with bulk properties is safe",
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
