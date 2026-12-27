"""Appendix C: the published values used, the reading of the published creep rates, and the
cases computed for Section 5."""

from __future__ import annotations

from paperkit import (
    Context,
    count,
    hours,
    sig,
    text,
)

import tables


def _percent(strain: float, digits: int = 2) -> str:
    return sig(100.0 * strain, digits)


def section(paper: Context) -> list:
    results = paper.results
    n = paper.numbered
    study = results["published_tests"]
    specimen = study["specimen_proof_stress"]
    earlier = study["earlier_value"]["strength_ratio"]
    low, high = study["as_received_scatter"]
    cases = results["cases"]["rows"]
    quoted = [row for row in cases if row["strength_ratio"] > earlier + 1e-9]
    elastic = [r for r in results["elastic"]["rows"] if r["strength_ratio"] > earlier + 1e-9]
    cracking = results["cases"]["cracking_strain"]
    loads = sorted({row["load"] for row in cases})
    moduli = sorted({row["modulus_ratio"] for row in elastic})
    assert len(loads) == 3, "the text names three stresses"

    def time_ratio(row: dict) -> float:
        return row["time_to_cracking_strain_over_steady"]

    bound_gap = max(abs(time_ratio(row) - row["bound_on_that_ratio"]) for row in cases)
    thin_error = max(
        abs(row["thin_layer_estimate"] - row["layer_over_strain"])
        for row in cases
        if row["layer_share"] < 0.05
    )
    early, later = (max(r["lowest_rate_after"][x] for r in cases) for x in ("0.1", "1"))
    undershoot = 1.0 - min(row["lowest_strain_rate_over_steady"] for row in cases)
    deep, shallow, low_mn = results["graded_layer"]["rows"]

    def reductions(row: dict) -> list[float]:
        return [shape["reduction"] for shape in row["by_shape"].values()]

    surface = [
        shape["surface_stress_over_uniform"]
        for shape in results["uniform_or_graded"]["rows"][0]["by_shape"].values()
    ]
    control = results["displacement_control"]
    return [
        "## Appendix C. The published tests: values, reading and cases {#app:tests}",
        text(
            "This appendix holds what a reader needs to check @sec:tests. Every measured",
            "value is from one paper [@eatonmckay2022] and its High Mn cast (@tbl:data). Tests",
            "that its authors report as cracked on loading are left out. Nothing is fitted",
            "to the carburised tests; the as-received rates scatter about their Norton fit by",
            f"factors of {sig(low, 2)} to {sig(high, 2)}.",
            "The tensile ratio read from the carburised specimens is",
            "$1 + (Y_s \\/ Y - 1) \\/ phi_2$, with $Y_s$ the proof stress of the specimen and $Y$",
            "that of the metal as received. This assumes that the bulk carries $Y$ when the",
            "specimen is at its proof stress.",
        ),
        tables.data(results),
        tables.published(results),
        text(
            f"**The cases.** The {len(cases)} cases are three stresses across the range of",
            f"the tests ({loads[0]:.0f}, {loads[1]:.0f} and {loads[2]:.0f} MPa), the two layer",
            "shares, two tensile ratios and three creep strength ratios. The tensile ratios are",
            f"{sig(results['cases']['tensile_ratios'][0], 2)} and",
            f"{sig(study['proof_stress_ratio'])}, the second being the published proof stress",
            "of the layer over that of the bulk; the proof stress of the carburised",
            f"specimens implies {sig(specimen['tensile_ratio'], 2)} if the bulk is unchanged by",
            "the treatment. Two of the creep strength ratios span the reading of",
            f"@tbl:published; the third, {sig(earlier)}, is a lower value quoted in the",
            "author's thesis [@cakstins2020] that is kept in the stored results and not used",
            "in this paper. @tbl:plastic gives the deeper layer at 240 MPa.",
        ),
        tables.plastic(results),
        text(
            f"The layer's creep strain reaches {100 * cracking:.1f} % at",
            f"{sig(min(time_ratio(r) for r in quoted), 2)} to",
            f"{sig(max(time_ratio(r) for r in quoted), 2)} of the time that the steady state",
            f"gives. {n.name('strain-bound')} bounds that ratio for a strain $epsilon$ without any",
            "integration: from below by $1 - a^* \\/ epsilon$ for a layer that sheds stress, from",
            "above by $1 + a^* \\/ epsilon$ for one that gains stress. The solver's ratio is",
            f"within {sig(bound_gap, 1)} of the bound in every case. For the thin layer @eq:thin",
            f"is within {_percent(thin_error, 1)} % strain of the exact allowance. The rate of the",
            "total strain, which is what a creep test records, has a lowest value over the dwell",
            f"within {sig(100 * undershoot, 1)} % of the steady-state rate in every case. This is",
            f"for a dwell of {results['cases']['time_constants_run']:.0f} time constants. In a",
            "shorter test the lowest rate is higher: up to",
            f"{sig(early, 3)} times the steady one if",
            "the test ends after 0.1 of a time constant, and up to",
            f"{sig(later, 3)} times after one. A minimum",
            "creep rate measured on such a specimen is therefore close to the steady-state rate of",
            "the model if the test lasts at least about one time constant. After elastic loading",
            "the layer would start at",
            f"{sig(min(r['start_over_steady_layer'] for r in elastic), 2)} to",
            f"{sig(max(r['start_over_steady_layer'] for r in elastic), 2)} of its steady-state",
            f"stress and gain stress, for a modulus of the layer {moduli[0]:g} to {moduli[-1]:g}",
            "times that of the bulk; the modulus of the layer is not among the published values.",
        ),
        text(
            "**Creep strength in proportion to hardness.** As a check on the reading, the layer",
            "was also graded: creep strength proportional to hardness, with the published peak",
            "hardness at the surface, the published depth, and three assumed profile shapes",
            f"between them, since the measured profile was not read. By {n.name('norton')} the",
            "reduction of the steady creep rate is then the $n$-th power of the area mean of the",
            "hardness ratio. Nothing is fitted. For the deeper layer this gives",
            f"{sig(min(reductions(deep)), 2)} to {sig(max(reductions(deep)), 2)} against",
            f"{sig(min(deep['measured_reduction']), 2)} to",
            f"{sig(max(deep['measured_reduction']), 2)} measured; for the shallow layer",
            f"{sig(max(reductions(shallow)), 2)} against",
            f"{sig(shallow['measured_reduction'][0], 2)} in the one test; and for the second, Low",
            f"Mn, cast {sig(min(reductions(low_mn)), 2)} to {sig(max(reductions(low_mn)), 2)}",
            f"against about {sig(min(low_mn['measured_reduction']), 1)} in",
            f"{count(low_mn['tests'])} tests, a weak comparison because that cast has one",
            "published as-received rate. No single relation between hardness and creep strength",
            "fits the three conditions, which is the fourth caveat of @sec:tests seen in the data.",
            "Under the same assumption the steady-state stress at the surface is",
            f"{sig(min(surface), 2)} to {sig(max(surface), 2)} times that of the equivalent",
            f"uniform layer of {n.name('uniform-equivalent')}.",
        ),
        text(
            f"**No load.** As a check on {n.name('displacement')}, two equal bars with a",
            f"mismatch strain of {_percent(abs(control['mismatch']))} % and no load were held",
            f"for {hours(control['hours'])} hours with a rate-dependent ductility. The",
            "solver's damage for the layer agrees with the closed form to the solver's",
            "tolerance, and falls by a factor of",
            f"{sig(control['rows'][0]['layer_damage'] / control['rows'][-1]['layer_damage'], 2)}",
            "as the partner's creep coefficient is raised from zero to",
            f"{control['rows'][-1]['partner_creep_factor']:.0f} times that of the bulk.",
        ),
    ]
