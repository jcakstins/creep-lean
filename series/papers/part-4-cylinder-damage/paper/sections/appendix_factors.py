"""Appendix A: the published factors at the stress state of the surface, and the hoop strain
each gives."""

from __future__ import annotations

from paperkit import (
    Context,
    sig,
    text,
)

import tables
from facts import facts


def section(paper: Context) -> list:
    f = facts(paper)
    return [
        "## Appendix A. The factors behind the prediction {#app:factors}",
        text(
            "@tbl:factors gives each factor at the free surface, where the triaxiality $T$ is",
            "$1 \\/ sqrt(3)$ and the largest principal stress $2 \\/ sqrt(3)$ times the von",
            "Mises stress, and the hoop strain of @eq:tube with it. In the forms,",
            "$k = (n - 1 \\/ 2) \\/ (n + 1 \\/ 2)$ with the creep exponent $n$ of",
            f"{sig(f.creep_exponent, 3)}. The forms and Spindler's constants are as given in",
            "the review [@wen2016], and the last form is from [@kim2012]; the original papers",
            "behind the others were not read. That review finds that Spindler's form with",
            "$p = 2.38$ and $q = 1.04$ gives a lower bound to the notched-bar data it",
            "collects, and that the six forms between it and the last fit the band of those",
            "data. It sets aside two forms for cavity growth by diffusion as non-conservative",
            f"in biaxial tension; they would give {sig(f.diffusion[0], 2)} and",
            f"{sig(f.diffusion[1], 2)} here and are left out. The last form of the table is",
            f"{sig(f.factors[-1].uniaxial, 3)}, not one, in uniaxial tension (@sec:prediction).",
        ),
        tables.factors(f),
    ]
