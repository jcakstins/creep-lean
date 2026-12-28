"""Appendix A: the published factors at the free surface, and the hoop strain each gives."""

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
        "## Appendix A. Published multiaxial ductility factors {#app:factors}",
        text(
            "@tbl:factors gives the value of each factor at the free surface, where the",
            "triaxiality $T$ is $1 \\/ sqrt(3)$ and the largest principal stress is $2 \\/",
            "sqrt(3)$ times the von Mises stress, and the corresponding hoop strain of @eq:tube.",
            "In the forms, $k = (n - 1 \\/ 2) \\/ (n + 1 \\/ 2)$ with the creep exponent $n$ of",
            f"{sig(f.creep_exponent, 3)}. The forms and Spindler's constants are as given in the",
            "review [@wen2016], and the last form is from [@kim2012]. The original papers on the",
            "other forms were not read. The review finds that Spindler's form with $p = 2.38$",
            "and $q = 1.04$ gives a lower bound to the notched-bar data it collects, and that",
            "the six forms between it and the last fit the band of those data. It excludes two",
            "forms for cavity growth by diffusion as non-conservative in biaxial tension. They",
            f"would give {sig(f.diffusion[0], 2)} and {sig(f.diffusion[1], 2)} here and are",
            f"omitted. The last form of the table gives {sig(f.factors[-1].uniaxial, 3)}, and",
            "not one, in uniaxial tension (@sec:prediction).",
        ),
        tables.factors(f),
    ]
