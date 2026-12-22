"""Typeset the paper on creep damage in a carburised cylinder under pressure.

    python paper.py    # writes ../part-4-cylinder-damage.pdf and page images in pages/

Nothing is computed here. numbered.py holds the list of results and ties each to its Lean
statements; sections/ holds the text, one module per section; figures.py and tables.py draw
from results.json, which study.py writes. To change a number, change its source and rebuild.
"""

from pathlib import Path

from paperkit import opening, typeset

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

# In reading order: what is claimed and what is known, the setting with the known results in
# a line each, the two observations, the prediction and the limits. The statement on AI use
# closes the body, just before the references.
BODY = (
    front,
    opening,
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
