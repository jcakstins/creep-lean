"""Appendix C: the published values used, the interpretation of the published creep rates, and the
cases computed for Section 4."""

from __future__ import annotations

import math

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


def _limit(value: float) -> str:
    """Two digits for a sentence that says "within": a limit is not rounded down."""
    step = 10.0 ** (math.floor(math.log10(value)) - 1)
    return sig(math.ceil(value / step) * step, 2)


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
        "## Appendix C. Published test data and computed cases {#app:tests}",
        text(
            "**Test data.** This appendix gives the values required to verify @sec:tests. The",
            "measured creep rates, proof stresses, hardnesses and depths are from one paper",
            "[@eatonmckay2022] and, unless the second cast is named, from its High Mn cast",
            "(@tbl:data). Tests that were reported as cracked on loading are excluded. No quantity",
            "is fitted to the carburised tests. The as-received rates scatter about their Norton",
            f"fit by factors of {sig(low, 2)} to {sig(high, 2)}. The tensile ratio inferred from",
            "the carburised specimens is $1 + (Y_s \\/ Y - 1) \\/ phi_2$, with $Y_s$ the proof",
            "stress of the specimen and $Y$ that of the as-received material. It is assumed that",
            "the bulk carries $Y$ when the specimen is at its proof stress.",
        ),
        tables.data(results),
        tables.published(results),
        text(
            f"**Computed cases.** The {len(cases)} cases comprise three stresses across the",
            f"range of the tests ({loads[0]:.0f}, {loads[1]:.0f} and {loads[2]:.0f} MPa), the",
            "two area fractions of the layer, two tensile ratios and three creep strength",
            f"ratios. The tensile ratios are {sig(results['cases']['tensile_ratios'][0], 2)} and",
            f"{sig(study['proof_stress_ratio'])}. The second is the published proof stress of",
            "the layer divided by that of the bulk. The proof stress of the carburised specimens",
            f"implies {sig(specimen['tensile_ratio'], 2)} if the bulk is unchanged by the",
            "treatment. Two of the creep strength ratios are the limits of the range inferred",
            f"for the deeper layer in @tbl:published. The third, {sig(earlier)}, is a lower",
            "value quoted in [@cakstins2020]. Its results are kept in the stored results and are",
            "included only in the statements on all cases. In every case the layer has the",
            f"exponent of the bulk and {sig(results['cases']['modulus_ratio'], 3)} times its",
            "modulus. @tbl:plastic gives the results for the deeper",
            "layer at 240 MPa.",
        ),
        tables.plastic(results),
        text(
            "With the two inferred creep strength ratios the creep strain of the layer reaches",
            f"{100 * cracking:.1f} % at {sig(min(time_ratio(r) for r in quoted), 2)} to",
            f"{sig(max(time_ratio(r) for r in quoted), 2)} of the time given by the steady",
            f"state. {n.name('strain-bound')} bounds this ratio for a strain $epsilon$ without",
            "integration: from below by $1 - a^* \\/ epsilon$ for a layer that sheds stress, and",
            "from above by $1 + a^* \\/ epsilon$ for a layer that gains stress. The ratio from",
            f"the numerical solution is within {_limit(bound_gap)} of the bound in every case.",
            f"For the thin layer @eq:thin is within {_limit(100 * thin_error)} % strain of the",
            "exact allowance. The lowest value over the dwell of the rate of the total strain,",
            "which is the quantity recorded in a creep test, is in every case lower than the",
            f"steady-state rate by approximately {sig(100 * undershoot, 1)} % at most, for a",
            f"dwell of {results['cases']['time_constants_run']:.0f} time constants. In a shorter",
            f"test the lowest rate can be higher: up to {sig(early, 3)} times the steady-state",
            f"rate if the test ends after 0.1 of a time constant, and up to {sig(later, 3)}",
            "times after one time constant. In these cases the minimum creep rate is therefore",
            "close to the steady-state rate of the model if the test lasts at least",
            "approximately one time constant. After elastic loading, and with the two inferred",
            "creep strength ratios, the initial stress of the",
            f"deeper layer would be {sig(min(r['start_over_steady_layer'] for r in elastic), 2)}",
            f"to {sig(max(r['start_over_steady_layer'] for r in elastic), 2)} of its",
            "steady-state stress, and the layer would gain stress, for a modulus of the layer of",
            f"{sig(moduli[0], 3)} to {sig(moduli[-1], 3)} times that of the bulk, which includes",
            "the range of the values given in [@cakstins2020].",
        ),
        text(
            "**Creep strength proportional to hardness.** As a check on the interpretation, the",
            "layer was also graded, with a creep strength proportional to hardness, the",
            "published peak hardness at the surface, the published depth, and three assumed",
            "profile shapes between them, since the measured profile was not read. By",
            f"{n.name('norton')} the reduction of the steady creep rate is then the $n$-th power",
            "of the area mean of the hardness ratio. No quantity is fitted. For the deeper layer",
            f"the reduction is {sig(min(reductions(deep)), 2)} to",
            f"{sig(max(reductions(deep)), 2)}, against measured values of",
            f"{sig(min(deep['measured_reduction']), 2)} to",
            f"{sig(max(deep['measured_reduction']), 2)}. For the shallow layer it is",
            f"{sig(max(reductions(shallow)), 2)}, against",
            f"{sig(shallow['measured_reduction'][0], 2)} in the one test. For the second cast,",
            f"with low Mn, it is {sig(min(reductions(low_mn)), 2)} to",
            f"{sig(max(reductions(low_mn)), 2)}, against approximately",
            f"{sig(min(low_mn['measured_reduction']), 1)} in {count(low_mn['tests'])} tests. The",
            "last comparison is weak because only one as-received rate is published for that",
            "cast. No single relation between hardness and creep strength fits the three",
            "conditions, which illustrates the fourth limitation given in @sec:tests. Under the",
            "same assumption the steady-state stress at the surface of the deeper layer is",
            f"{sig(min(surface), 2)} to {sig(max(surface), 2)} times that of the equivalent",
            "uniform layer of",
            f"{n.name('uniform-equivalent')}.",
        ),
        text(
            f"**Relaxation without external load.** As a check on {n.name('displacement')}, two",
            f"equal bars with a mismatch strain of {_percent(abs(control['mismatch']))} % and no",
            f"external load were held for {hours(control['hours'])} hours with a rate-dependent",
            "ductility. The computed creep damage of the layer agrees with that of the single",
            "point, multiplied by the factor of the proposition, to",
            "within the tolerance of the solver, and decreases by a factor of",
            f"{sig(control['rows'][0]['layer_damage'] / control['rows'][-1]['layer_damage'], 2)}",
            "as the creep coefficient of the adjacent bar is increased from zero to",
            f"{control['rows'][-1]['partner_creep_factor']:.0f} times that of the bulk.",
        ),
    ]
