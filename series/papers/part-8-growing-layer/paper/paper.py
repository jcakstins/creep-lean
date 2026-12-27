"""Typeset Part VIII.

    python paper.py    # writes ../part-8-growing-layer.pdf and page images in pages/

Nothing is computed here. numbered.py holds the list of results and ties each to its Lean
statements; sections/ holds the text, one module per section; figures and tables draw from
results.json and tube.json, which study.py and tube.py write. To change a number, change its source
and rebuild.
"""

from pathlib import Path

from paperkit import opening, typeset

from numbered import Numbered
from sections import (
    appendix_derivations,
    appendix_lean,
    assessment,
    bounds,
    front,
    growth,
    introduction,
    layer,
    limits,
    statement,
    tube,
    verification,
    wall,
)

BODY = (
    front,
    opening,
    introduction,
    growth,
    bounds,
    layer,
    wall,
    tube,
    assessment,
    verification,
    limits,
    statement,
)
APPENDICES = (appendix_lean, appendix_derivations)

if __name__ == "__main__":
    typeset(Path(__file__).resolve().parents[1], front, Numbered, BODY, APPENDICES)
