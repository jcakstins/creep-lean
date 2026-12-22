"""Typeset the two-bar paper.

    python paper.py    # writes ../part-2-two-material-creep.pdf and page images in pages/

Nothing is computed here. numbered.py holds the list of results and ties each to its Lean
statements; sections/ holds the text, one module per section; figures.py and tables.py draw
from results.json, which study.py writes. To change a number, change its source and rebuild.
"""

from pathlib import Path

from paperkit import opening, typeset

from numbered import Numbered
from sections import (
    appendix_lean,
    appendix_proofs,
    appendix_tests,
    findings,
    front,
    introduction,
    limits,
    setting,
    statement,
    tests,
)

# In reading order: the model and the three known results that carry the proofs, the three
# theorems with their comparison against the classical energy theorems, the published
# specimens, and the limits. The statement on AI use closes the body, just before the
# references. Appendix A holds the other statements of the model and what is not in Lean,
# Appendix B lists the Lean statements, and Appendix C the published values and the cases.
BODY = (
    front,
    opening,
    introduction,
    setting,
    findings,
    tests,
    limits,
    statement,
)
APPENDICES = (appendix_proofs, appendix_lean, appendix_tests)

if __name__ == "__main__":
    typeset(Path(__file__).resolve().parents[1], front, Numbered, BODY, APPENDICES)
