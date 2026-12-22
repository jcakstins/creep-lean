"""Typeset the Topic 1 paper.

    python paper.py    # writes ../part-1-elastic-follow-up.pdf and page images in pages/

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
    appendix_study,
    claims,
    closing,
    front,
    introduction,
    model,
    statement,
)

# In reading order: what is claimed and what is known, the model, the claims with their
# sizes, what published tests say, what the claims would change in an assessment, and the
# limits. The statement on AI use closes the body, just before the references. Appendix A
# holds the known results in brief and the proofs of the claims; Appendix B the numerical
# study and the published tests; Appendix C ties every result to its Lean statements.
BODY = (
    front,
    opening,
    introduction,
    model,
    claims,
    closing,
    statement,
)
APPENDICES = (appendix_proofs, appendix_study, appendix_lean)

if __name__ == "__main__":
    typeset(Path(__file__).resolve().parents[1], front, Numbered, BODY, APPENDICES)
