"""Section 7: four components of Type 304 steel with the casts of the tests."""

from __future__ import annotations

import math

import tabard as tb
from paperkit import Context, bullets, sig, text

import figures
import tables
from facts import CONSTANT, HELD, PLATE, TUBE, facts, percent, thousands, upper
from part9 import cases, steel


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    r = f.results
    casts, bars = r["casts"], r["bars"]
    drawn = r["drawn casts"]
    untested, failed = drawn["untested cast"], drawn["failures"]
    excluded = 1e5 * drawn["excluded as too fast"]
    scaling = max(r["analysis of each bar"].values())
    worst = [row["worst link"] for rows in r["links"].values() for row in rows if row["worst link"]]
    rank = bars["rank correlation of speed and ductility"]
    assert all(rank > 1 - 6 * share * (1 - share) for share in worst)
    steps = max(abs(value) for value in r["finer steps"].values())
    others = r["other loads"][TUBE]
    low, high = (row["level"] for row in others)
    slow, fast = (row["redistribution time"] for row in others)
    most = math.ceil(1e4 * f.difference_of_loads) / 1e4
    return [
        "## Numerical application {#sec:application}",
        "### Material, components and method",
        text(
            "The reference material is defined by the mean laws for rupture life and minimum",
            "creep rate of Type 304 steel at 593 °C [@mcafee1980], $L_0 = 7.24 dot 10^19 thin",
            f"sigma^(-{steel.LIFE_EXPONENT:.2f})$ h and $v_0 = 1.06 dot 10^(-24) thin",
            f"sigma^{steel.RATE_EXPONENT:.2f}$ % per hour, with $sigma$ in MPa. The",
            "calculations use the constants of that source without rounding. The elastic",
            f"modulus is assumed to be {cases.MODULUS / 1e3:.0f} GPa. The von Mises stress",
            "governs creep and damage, and the material does not yield. Four components under",
            "steady loads represent different degrees of stress relaxation.",
        ),
        bullets(
            "**Bar under constant stress.** The stress is 120 MPa.",
            '**Tube.** A long closed tube with the ratio $r_"o" \\/ r_"i" = 2$ of outer to '
            'inner radius is under the internal pressure $p_"i" = 75$ MPa. It is evaluated in '
            "the innermost of 20 rings of equal width, whose middle is 2.5 % of the inner "
            "radius from the bore.",
            '**Plate.** A square plate with a circular hole of radius $r_"h"$ is under the '
            'uniform tension $sigma_"t" = 70$ MPa on two opposite edges. Half the width $W$ and '
            "half the length are equal to three hole radii, and the thickness is 0.8 hole radii. "
            "The plate is evaluated at the integration point with the highest elastic stress at "
            "the hole. It was analysed in three dimensions with quadratic tetrahedra whose edges "
            "follow the hole.",
            "**Bar under constant strain.** The bar is loaded to 200 MPa and then held at constant "
            "strain.",
        ),
        text("The reference stresses of @eq:reference are"),
        tb.equation(
            'sigma_"ref" = (sqrt(3) thin p_"i") / (2 ln (r_"o" \\/ r_"i")) quad "(tube)", quad '
            'sigma_"ref" = (sigma_"t" W) / (W - r_"h") quad "(plate)" .',
            label="eq:components",
        ),
        text(
            "For the tube, the hoop stress in a rigid, perfectly plastic material exceeds the",
            'radial stress by $2 sigma_"y" \\/ sqrt(3)$ at every radius according to the von Mises',
            "criterion in plane strain. Equilibrium then gives the limit pressure $(2 \\/ sqrt(3))",
            'thin sigma_"y" ln(r_"o" \\/ r_"i")$. For the plate, the limit load is taken as the',
            "load at which the mean stress in the section through the hole is equal to the yield",
            "stress. The reference stress of the bar under constant stress is that stress. The bar",
            "under constant strain carries no load, and its initial stress is used.",
            "@tbl:components gives the reference stresses and the redistribution times of",
            "@eq:redistribution.",
        ),
        tables.components(f),
        text(
            "Each component was analysed once with the reference material. In none of the four",
            "does the mean damage rate increase during the analysis, as the theorems require.",
            f"The damage of each cast follows from {n.name('cast')}. As a check,",
            f"{len(range(0, bars['number'], 4))} casts were also analysed individually in each",
            "component, and their damage after 1000 hours differed from the scaled solution by",
            f"at most {upper(100 * scaling)} %. @fig:history shows the stress and the weight of",
            "life. In the tube and in the plate the stress decreases towards the steady state",
            "under the primary load. The weight of life has a minimum below one half and then",
            "returns towards one. In the bar under constant strain the stress continues to",
            "decrease, and so does the weight of life, which tends to $1 - m \\/ (n - 1) =",
            f"{1 - steel.LIFE_EXPONENT / (steel.RATE_EXPONENT - 1):.2f}$ ({n.name('heldbar')}).",
        ),
        tb.figure(
            figures.history(f),
            caption=(
                "Stress redistribution in the four components of @tbl:components, made of the "
                "reference material, against the time $t$ divided by the redistribution time "
                '$t_"red"$. (a) Von Mises stress $sigma$ at the position considered, divided by '
                'the reference stress $sigma_"ref"$. (b) Weight of life $kappa$. Type 304 steel at '
                "593 °C."
            ),
            label="fig:history",
        ),
        "### Scatter of the damage",
        text(
            f"The {casts['number']} casts of [@mcafee1980] are each described by a factor on the",
            "mean life and a factor on the mean creep rate, derived from all tests of the cast",
            "(one of 19 casts is omitted because of a misprint in its factor). The standard",
            f"deviation of $ln k$ is {casts['deviation of life']:.2f} and that of $ln y$ is",
            f"{casts['deviation of ductility']:.2f}, with a correlation of",
            f"${casts['correlation']:.2f}$. @fig:scatter and @tbl:times show the scatter of the",
            "damage of these casts in the four components against the time divided by the",
            "redistribution time.",
        ),
        tb.figure(
            figures.scatter(f),
            caption=(
                "Standard deviation of the logarithm of the damage $D$ of the "
                f"{casts['number']} casts of Type 304 steel at 593 °C in the four components of "
                "@tbl:components. (a) Against the time $t$ divided by the redistribution time "
                '$t_"red"$ of the reference material. Lines: loads of @tbl:components. Symbols: '
                f"{low:g} times (circles) and {high:g} times (crosses) these loads. (b) "
                "Against the weight of life $kappa$. Points: the four components at 0.1, 1 and 10 "
                f"redistribution times. Solid line: {n.name('power')} with the variances of the "
                f"tests. Dashed line: single strength, {n.name('scatter')}. Dotted line: upper "
                f"limit of {n.name('variance')}."
            ),
            label="fig:scatter",
        ),
        tables.times(f),
        text(
            "At the redistribution time the scatter of the damage at the bore of the tube is",
            f"lower than that of the creep test by a factor of {sig(f.reduction(TUBE), 2)}, in the",
            f"plate by a factor of {sig(f.reduction(PLATE), 2)} and in the bar at constant strain",
            f"by a factor of {sig(f.reduction(HELD), 2)}. Under a primary load the reduction is",
            "largest before the redistribution time and is lost as the stress approaches the",
            f"steady state: the factor is {sig(f.reduction(TUBE, 0.1), 2)} in the tube and",
            f"{sig(f.reduction(PLATE, 0.1), 2)} in the plate at one tenth of the redistribution",
            f"time, and {sig(f.reduction(TUBE, 10), 2)} and {sig(f.reduction(PLATE, 10), 2)} at",
            "ten times the redistribution time. The bar at constant strain, which carries no",
            f"primary load, behaves in the opposite way, with {sig(f.reduction(HELD, 0.1), 2)} and",
            f"{sig(f.reduction(HELD, 10), 2)}. The upper limit is not reached by any component.",
        ),
        text(
            "The components have no thermal strains and no creep strain at time 0, and only the",
            "bar at constant strain has a prescribed displacement other than zero. By",
            f"{n.name('level')} these values therefore do not depend on the load level, which for",
            "this bar is its strain. As a check, each component was also analysed at",
            f"{low:g} and {high:g} times its load or strain. The redistribution time of the tube",
            f"is then {thousands(float(sig(slow, 2)))} and",
            f'{sig(fast, 2)} hours. At equal $t \\/ t_"red"$ the weight of life and the scatter',
            f"in all components differ by at most {most:.4f} from those in",
            "@tbl:times.",
        ),
        tables.scatter(f),
        text(
            "@tbl:scatter compares the scatter at the redistribution time with the theory.",
            f"{n.name('power')}, evaluated with the weight at the time considered, deviates from",
            "the scatter of the casts in the three components with stress redistribution by at",
            f"most {upper(100 * max(f.formula_errors(0.1)))} % at one tenth of the redistribution",
            f"time, {upper(100 * max(f.formula_errors(1)))} % at the redistribution time and",
            f"{upper(100 * max(f.formula_errors(10)))} % at ten times this time. The casts creep",
            f"at rates that differ by a factor of up to {sig(f.spread['rate'], 2)}, and their",
            "damage is read from the reference solution at times that differ by the same factor",
            "and have different weights of life. The formula therefore shows the trend, and the",
            f"scatter of real casts requires {n.name('cast')}.",
        ),
        text(
            "The scatter calculated from the tests has its minimum at the weight $kappa_* =",
            f"{casts['least scatter']['weight of life']:.2f}$ (@eq:least). The single-strength",
            f"model places it at $kappa_0 = {f.least_weight:.2f}$ (@eq:cancel), which is derived",
            "from the exponents of the mean laws alone. Near $kappa_0$ the model predicts almost",
            "no scatter, whereas the least scatter calculated from the tests is",
            f"{casts['least scatter']['deviation']:.2f}. This remainder is the part of the",
            "variability that a single strength does not explain. It is comparable with the",
            f"standard deviation of {r['tests']['repeats']['ductility']['deviation']:.2f}",
            "between repeated tests on one cast for the logarithm of the ductility",
            "(@sec:comparison).",
        ),
        "### Failure probability of a population",
        text(
            "The failure probability depends on the magnitude of the damage and hence on the load",
            "level and on the time itself. It is given for the loads of @tbl:components and the",
            "time of 1000 hours, which is",
            f"{sig(r['time'] / f.component(CONSTANT)['redistribution time'], 2)} redistribution",
            "times for the bar under constant stress,",
            f"{sig(r['time'] / f.component(TUBE)['redistribution time'], 2)} for the tube,",
            f"{sig(r['time'] / f.component(PLATE)['redistribution time'], 2)} for the plate and",
            f"{sig(r['time'] / f.component(HELD)['redistribution time'], 2)} for the bar under",
            "constant strain.",
        ),
        text(
            "The strengths of the casts, taken from their life ratios, have a mean logarithm of",
            f"{f.one['mean strength']:.3f} and a standard deviation of",
            f"{f.one['deviation of strength']:.3f}. For a lognormal distribution with these",
            "values, 100 000 strengths were drawn and their damage after 1000 hours was compared",
            f"with {n.name('failure')} (@tbl:failures). Casts that creep more than 100 times as",
            "fast as the reference material were excluded from the draws, which concerns",
            f"approximately {excluded:.0f} of 100 000. For the bar under constant stress the lower",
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
