"""Appendix A: the published sectioned tests, for a reader who wants to check Section 5."""

from __future__ import annotations

from paperkit import (
    Context,
    count,
    sig,
    text,
)

import tables
from facts import facts, span


def section(paper: Context) -> list:
    results = paper.results
    f = facts(paper)
    tests = [test for row in results["cracking_against_strain"]["rows"] for test in row["tests"]]
    study = results["stress_modified_ductility"]
    shapes = list(study["by_shape"].values())
    return [
        "## Appendix A. The published sectioned tests {#app:tests}",
        text(
            "This appendix holds the numbers behind @sec:cracking; nothing in it is claimed",
            "as a finding. Eaton-Mckay and co-authors pre-conditioned two casts of Type 316H",
            "in simulated reactor gas by two treatments, creep tested 7 mm specimens at",
            "550 °C, interrupted the tests and sectioned them [@eatonmckay2022].",
            f"@tbl:conditions summarises the {f.tests} tests with crack depths and",
            "@tbl:pairs the pairs interrupted at one strain.",
        ),
        tables.conditions(results),
        text(
            "One further comparison is recorded, not claimed: it rests on the withdrawn",
            "reading and on creep strength proportional to hardness. Spindler's",
            "stress-modified ductility for another cast [@spindler2006], evaluated with",
            "nothing fitted at the local stress at the mean crack depth, gave the creep",
            "strain at interruption to within a median factor of",
            f"{span([shape['observed_over_predicted_median'] for shape in shapes])} and a",
            f"scatter factor of about {sig(max(s['scatter_factor'] for s in shapes), 1)}. The",
            "rise of ductility with creep rate that the fit predicts is not seen in the",
            "tests.",
        ),
        tables.pairs(results),
        text(
            "The slower test of a pair has the deeper cracks in",
            f"{count(f.pairs_deeper_when_slower)} of the {count(f.pairs)}, so there is some",
            "effect of time or rate, small beside the range of rates and beside the scatter",
            "of depths within one specimen, which is about half the mean. The plastic strain",
            f"on loading, up to {sig(max(t['loading_plastic_strain'] for t in tests), 2)} %,",
            "shows no consistent relation to crack depth.",
        ),
    ]
