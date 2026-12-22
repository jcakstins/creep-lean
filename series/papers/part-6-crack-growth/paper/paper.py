"""Typeset Part VI.

    python paper.py    # writes ../part-6-crack-growth.pdf and page images in pages/

Nothing is computed here. numbered.py holds the list of results and ties each to its Lean
statements; sections/ holds the text, one module per section; figures and tables draw from
results.json, which study.py writes. To change a number, change its source and rebuild.
"""

from pathlib import Path

from paperkit import opening, typeset

from numbered import Numbered
from sections import (
    appendix_lean,
    assessment,
    driving,
    dwell,
    front,
    general,
    introduction,
    layer,
    limits,
    model,
    statement,
    tests,
)

BODY = (
    front,
    introduction,
    opening,
    model,
    general,
    dwell,
    driving,
    layer,
    tests,
    assessment,
    limits,
    statement,
)
APPENDICES = (appendix_lean,)

if __name__ == "__main__":
    typeset(Path(__file__).resolve().parents[1], front, Numbered, BODY, APPENDICES)
