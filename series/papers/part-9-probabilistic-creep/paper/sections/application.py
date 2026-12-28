"""Section 7: four components of Type 304 steel with the casts of the tests."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

import figures
import tables
from facts import CONSTANT, HELD, PLATE, TUBE, facts, percent
from part9 import cases, steel


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    r = f.results
    casts, bars = r["casts"], r["bars"]
    drawn = r["drawn casts"]
    untested, failed = drawn["untested cast"], drawn["failures"]
    fast = 1e5 * drawn["excluded as too fast"]
    scaling = max(r["analysis of each bar"].values())
    worst = [row["worst link"] for rows in r["links"].values() for row in rows if row["worst link"]]
    rank = bars["rank correlation of speed and ductility"]
    assert all(rank > 1 - 6 * share * (1 - share) for share in worst)
    steps = max(abs(value) for value in r["finer steps"].values())
    return [
        "## Numerical application {#sec:application}",
        "### Material, components and method",
        text(
            "The reference material is defined by the mean laws for rupture life and minimum",
            "creep rate of Type 304 steel at 593 °C [@mcafee1980], $L_0 = 7.24 dot 10^19 thin",
            f"sigma^(-{steel.LIFE_EXPONENT:.2f})$ h and $v_0 = 1.06 dot 10^(-24) thin",
            f"sigma^{steel.RATE_EXPONENT:.2f}$ % per hour, with $sigma$ in MPa. The elastic",
            f"modulus is assumed to be {cases.MODULUS / 1e3:.0f} GPa. The von Mises stress",
            "governs creep and damage, and the material does not yield. Four components under",
            "steady loads represent different degrees of stress relaxation: a bar under 120 MPa;",
            "a long closed tube with a ratio of outer to inner radius of 2 under an internal",
            "pressure of 75 MPa, evaluated in the innermost of 20 rings of equal width, whose",
            "middle is 2.5 % of the inner radius from the bore; a square plate with a circular",
            "hole under a uniform tension of 70 MPa on two opposite edges, with half the width and",
            "half the length equal to three hole radii and a thickness of 0.8 hole radii,",
            "evaluated at the integration point with the highest elastic stress at",
            "the hole; and a bar loaded to 200 MPa and then held at constant strain. The plate",
            "was analysed in three dimensions with quadratic tetrahedra whose edges follow the",
            "hole.",
        ),
        text(
            "Each component was analysed once with the reference material. In none of the four",
            "does the mean damage rate increase during the analysis, as the theorems require.",
            f"The damage of each cast follows from {n.name('cast')}. As a check,",
            f"{len(range(0, bars['number'], 4))} casts were also analysed individually in each",
            "component, and their damage differed from the scaled solution by at most",
            f"{sig(100 * scaling, 2)} %. @tbl:components gives the results after 1000 hours.",
        ),
        tables.components(f),
        "### Scatter of the damage",
        text(
            f"The {casts['number']} casts of [@mcafee1980] are each described by a factor on the",
            "mean life and a factor on the mean creep rate, derived from all tests of the cast",
            "(one of 19 casts is omitted because of a misprint in its factor). The standard",
            f"deviation of $ln k$ is {casts['deviation of life']:.2f} and that of $ln y$ is",
            f"{casts['deviation of ductility']:.2f}, with a correlation of",
            f"${casts['correlation']:.2f}$. @tbl:scatter and @fig:scatter compare the scatter of",
            "the damage of these casts in the four components with the theoretical results.",
        ),
        tables.scatter(f),
        tb.figure(
            figures.scatter(f),
            caption=(
                "Creep damage of the reference material and its scatter between casts for Type "
                "304 steel at 593 °C. (a) Damage against time in the four components of "
                "@tbl:components, in logarithmic coordinates. The slope of each curve is the "
                "weight of life. (b) Standard deviation of the logarithm of the damage after "
                f"1000 hours against the weight of life. Points: the {casts['number']} casts in "
                f"the four components. Solid line: {n.name('power')} with the variances of the "
                f"tests. Dashed line: single strength, {n.name('scatter')}. Dotted line: upper "
                f"limit of {n.name('variance')}."
            ),
            label="fig:scatter",
        ),
        text(
            "After 1000 hours the scatter of the damage at the bore of the tube is lower than",
            f"that of the creep test by a factor of {sig(f.reduction(TUBE), 2)}, in the plate by",
            f"a factor of {sig(f.reduction(PLATE), 2)} and in the bar at constant strain by a",
            f"factor of {sig(f.reduction(HELD), 2)}. {n.name('power')}, evaluated with the",
            f"weight at 1000 hours, deviates by between {percent(min(f.formula_errors))} and",
            f"{percent(max(f.formula_errors))} % from the scatter of the casts in the three",
            "components with stress redistribution. The largest deviation is that of the plate,",
            "where the weight of life varies considerably with time. The upper limit is not",
            "reached by any component.",
        ),
        text(
            "Under a primary load the reduction decreases with time (@tbl:later), because the",
            "weight of life returns to one as the stress approaches the steady state. After",
            f"10 000 hours the factor is {sig(f.last_reduction(TUBE), 2)} at the bore of the tube",
            f"and {sig(f.last_reduction(PLATE), 2)} in the plate. In the bar at constant strain,",
            f"which carries no primary load, it is {sig(f.last_reduction(HELD), 2)}.",
            f"{n.name('power')} then overestimates the scatter by up to",
            f"{percent(max(f.last_formula_errors))} %. The casts creep at rates that differ by a",
            f"factor of up to {sig(f.spread['rate'], 2)}, and their damage is read from the",
            "reference solution at times that differ by the same factor and have different",
            "weights of life.",
        ),
        tables.later(f),
        text(
            "The scatter calculated from the tests has its minimum at the weight $kappa_* =",
            f"{casts['least scatter']['weight of life']:.2f}$ (@eq:least). The single-strength",
            f"model places it at $kappa_0 = {f.least_weight:.2f}$ (@eq:cancel), which is derived",
            "from the exponents of the mean laws alone. The model predicts the scatter in the",
            "first three components after 1000 hours within",
            f"{percent(max(f.strength_errors))} %. Near $kappa_0$",
            "it predicts almost none, whereas the least scatter calculated from the tests is",
            f"{casts['least scatter']['deviation']:.2f}. This remainder is the part of the",
            "variability that a single strength does not explain. It is comparable with the",
            f"standard deviation of {r['tests']['repeats']['ductility']['deviation']:.2f}",
            "between repeated tests on one cast for the logarithm of the ductility",
            "(@sec:comparison).",
        ),
        "### Failure probability of a population",
        text(
            "The strengths of the casts, taken from their life ratios, have a mean logarithm of",
            f"{f.one['mean strength']:.3f} and a standard deviation of",
            f"{f.one['deviation of strength']:.3f}. For a lognormal distribution with these",
            "values, 100 000 strengths were drawn and their damage after 1000 hours was compared",
            f"with {n.name('failure')} (@tbl:failures). Casts that creep more than 100 times as",
            "fast as the reference material were excluded from the draws, which concerns",
            f"approximately {fast:.0f} of 100 000. For the bar under constant stress the lower",
            "limit of strength is exact, since the weight of life is one, and the probability of",
            "a strength above the upper limit is negligible, so that the difference between the",
            "two values results from the sampling and from the excluded casts. For the plate the",
            "bound exceeds the calculated share by a factor of",
            f"{sig(failed[PLATE]['bound'] / failed[PLATE]['failed'], 2)}. All failures are those",
            "of weak casts. The numbers depend on the lognormal distribution, which the tests",
            "cannot confirm in this range.",
        ),
        tables.failures(f),
        "### Untested casts",
        text(
            f"To illustrate {n.name('untested')}, {untested['groups'] // 1000} 000 groups of 20",
            "casts were drawn from a lognormal distribution of $k$ and $y$, again without casts",
            "that creep more than 100 times as fast as the reference material, with the means,",
            f"variances and correlation of {bars['number']} individual creep tests on casts of",
            "this steel [@sikka1975; @lee2026]. The first 19 casts of each group were treated as",
            "tested. The damage of the last cast exceeded the highest scatter factor times the",
            f"reference damage in {percent(untested['shares']['any of them'])} % of the groups",
            "in at least one of the four components, against the proved limit of 5 %. The shares",
            f"for the individual components are {percent(untested['shares'][CONSTANT])} %",
            f"(constant stress), {percent(untested['shares'][TUBE])} % (tube),",
            f"{percent(untested['shares'][PLATE])} % (plate) and",
            f"{percent(untested['shares'][HELD])} % (constant strain).",
        ),
        "### Dependence of creep rate and ductility",
        text(
            f"For the {bars['number']} individual tests the rank correlation between the creep",
            "rate ratio and the ductility ratio is",
            f"{bars['rank correlation of speed and ductility']:.2f}. @tbl:links gives the share",
            "of these tests, treated as casts, that would fail in each component for three",
            "dependences: the measured pairs, all combinations of a creep rate with a ductility",
            f"(independence), and the least favourable pairing of {n.name('anylink')}, with the",
            "damage in place of the creep strain because the ductility depends on the stress.",
            "Independence gives at least the share of failures of the measured pairs in every",
            "case. Where any pairing leads to failures, the least favourable one gives a higher",
            "share than independence. In the bar",
            "at constant strain no pairing leads to a failure within 10 000 hours. For the least",
            "favourable shares above zero in the table the measured rank correlation is above the",
            f"interval of {n.name('correlation')}, which therefore does not apply to them.",
        ),
        tables.links(f),
        "### Discretisation",
        text(
            "Doubling the number of time steps changes the damage by at most",
            f"{sig(100 * steps, 1)} %. A finer mesh of the plate, with 16 by 10 instead of 12 by",
            "8 elements around the hole and across the plate, changes its damage by",
            f"{sig(100 * abs(r['finer mesh']), 1)} %.",
        ),
    ]
