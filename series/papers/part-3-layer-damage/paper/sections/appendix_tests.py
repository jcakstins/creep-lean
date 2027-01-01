"""Appendix A: the published data on which Section 5 is based."""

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
        "## Appendix A. Published data from sectioned creep tests {#app:tests}",
        text(
            "This appendix gives the data on which @sec:cracking is based. No novelty is claimed",
            "for its contents. Eaton-Mckay and co-authors pre-conditioned two casts of Type 316H",
            "steel in simulated reactor gas by two treatments, performed creep tests on 7 mm",
            "specimens at 550 °C, interrupted the tests and sectioned the specimens",
            f"[@eatonmckay2022]. @tbl:conditions summarises the {f.tests} tests with crack depths",
            "and @tbl:pairs the pairs interrupted at the same strain.",
        ),
        tables.conditions(results),
        text(
            "One further comparison is recorded but is not claimed as a result, because it rests",
            "on the ductility profile that @sec:cracking does not support, and on a creep",
            "strength proportional to hardness.",
            "Spindler's stress-modified ductility for another cast [@spindler2006], evaluated",
            "without fitted parameters at the local stress at the mean crack depth, gave the",
            "creep strain at interruption to within a median factor of",
            f"{span([shape['observed_over_predicted_median'] for shape in shapes])} and a",
            f"scatter factor of about {sig(max(s['scatter_factor'] for s in shapes), 1)}. The",
            "increase of ductility with creep rate in these tests is lower than the fit predicts.",
        ),
        tables.pairs(results),
        text(
            "The slower test of a pair has the deeper cracks in",
            f"{count(f.pairs_deeper_when_slower)} of the {count(f.pairs)} pairs, which indicates",
            "some effect of time or rate. The effect is small compared with the range of rates and",
            "with the scatter of depths within one specimen, which is about half the mean. The",
            "plastic strain",
            f"on loading, up to {sig(max(t['loading_plastic_strain'] for t in tests), 2)} %,",
            "shows no consistent relation to crack depth.",
        ),
    ]
