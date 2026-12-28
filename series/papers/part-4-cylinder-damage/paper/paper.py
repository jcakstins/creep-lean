"""Typeset the paper.

    python paper.py    # writes ../part-4-cylinder-damage.pdf and page images in pages/

Nothing is computed here. numbered.py holds the list of results and ties each to its Lean
statements; sections/ holds the text, one module per section; figures.py and tables.py draw
from results.json, which study.py writes. To change a number, change its source and rebuild.
"""

from pathlib import Path

from paperkit import typeset

from numbered import Numbered
from sections import (
    appendix_derivations,
    appendix_factors,
    appendix_lean,
    front,
    introduction,
    limits,
    observations,
    prediction,
    setting,
    statement,
)

BODY = (
    front,
    introduction,
    setting,
    observations,
    prediction,
    limits,
    statement,
)
APPENDICES = (appendix_factors, appendix_lean, appendix_derivations)

if __name__ == "__main__":
    typeset(Path(__file__).resolve().parents[1], front, Numbered, BODY, APPENDICES)
