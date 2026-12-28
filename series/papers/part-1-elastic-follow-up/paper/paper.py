"""Typeset the paper.

    python paper.py    # writes ../part-1-elastic-follow-up.pdf and page images in pages/

Nothing is computed here. numbered.py holds the list of results and ties each to its Lean
statements; sections/ holds the text, one module per section; figures.py and tables.py draw
from results.json, which study.py writes. To change a number, change its source and rebuild.
"""

from pathlib import Path

from paperkit import typeset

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

# In reading order: introduction, model, theoretical results, comparison with published tests,
# implications for assessment and limitations (closing), and the statement on AI. Appendix A holds
# the supporting results in brief and the proofs, Appendix B the numerical study and the published
# tests, and Appendix C the Lean statements of every result.
BODY = (
    front,
    introduction,
    model,
    claims,
    closing,
    statement,
)
APPENDICES = (appendix_proofs, appendix_study, appendix_lean)

if __name__ == "__main__":
    typeset(Path(__file__).resolve().parents[1], front, Numbered, BODY, APPENDICES)
