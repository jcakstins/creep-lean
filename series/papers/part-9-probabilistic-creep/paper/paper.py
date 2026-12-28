"""Typeset the paper.

    python paper.py    # writes ../part-9-probabilistic-creep.pdf and page images in pages/

Nothing is computed here. numbered.py holds the list of results and ties each to its Lean
statements; sections/ holds the text, one module per section; figures and tables draw from
results.json, which study.py writes. To change a number, change its source and rebuild.
"""

from pathlib import Path

from paperkit import typeset

from numbered import Numbered
from sections import (
    appendix_derivations,
    appendix_lean,
    application,
    assessment,
    casts,
    comparison,
    dependence,
    front,
    introduction,
    limits,
    model,
    scatter,
    statement,
    strength,
    verification,
)

BODY = (
    front,
    introduction,
    model,
    scatter,
    strength,
    casts,
    dependence,
    application,
    comparison,
    assessment,
    verification,
    limits,
    statement,
)
APPENDICES = (appendix_lean, appendix_derivations)

if __name__ == "__main__":
    typeset(Path(__file__).resolve().parents[1], front, Numbered, BODY, APPENDICES)
