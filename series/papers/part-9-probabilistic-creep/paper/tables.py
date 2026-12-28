"""The paper's tables. Nothing is computed here beyond ratios and rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import Sources, sig

from facts import CONSTANT, HELD, NAMES, PLATE, TUBE, Facts, percent, thousands


def _table(rows: list[tuple], names: tuple[str, ...], caption: str, label: str):
    return tb.table(
        [dict(zip(names, row, strict=True)) for row in rows],
        caption=caption,
        label=label,
        markdown=True,
    )


LOADS = {
    CONSTANT: "120 MPa",
    TUBE: "75 MPa pressure",
    PLATE: "70 MPa tension",
    HELD: "200 MPa initial stress",
}


def hours(value: float) -> str:
    rounded = sig(value, 2)
    return rounded if value < 10 else thousands(float(rounded))


def symbols(n):
    rows = [
        ("$sigma$", "Von Mises equivalent stress; in @sec:band the stress tensor"),
        ("$c$, $dot(macron(c))$", "Creep strain tensor, equivalent creep strain rate"),
        ("$t$, $T$", "Time, time considered"),
        (
            "$v_0$, $L_0$, $delta_0$",
            "Minimum creep rate, rupture life and creep ductility of the reference material in a "
            "test at constant stress",
        ),
        ("$v$, $L$, $delta$", "Creep rate, rupture life and creep ductility of a cast"),
        ("$k$, $y$", "Life ratio and ductility ratio of a cast, @eq:ratios"),
        (
            "$D$, $D_(k, y)$",
            f"Damage in the reference material, @eq:damage, and in a cast, {n.name('cast')}",
        ),
        ("$kappa$", "Weight of life, @eq:weight"),
        ("$kappa_*$, $kappa_0$", "Weights of life with the least scatter, @eq:least, @eq:cancel"),
        ("$f$", "Scatter factor of a cast, @eq:factor"),
        (
            '$"Var"$, $"Cov"$, $Delta$',
            "Variance, covariance, difference of a quantity between two casts",
        ),
        ("$P(dot.c)$", "Probability of an event"),
        ("$E$", "Elastic modulus"),
        ('$F$, $F_"L"$, $sigma_"y"$', "Load, limit load, yield stress, @eq:reference"),
        (
            '$sigma_"ref"$, $t_"red"$',
            "Reference stress, @eq:reference, and redistribution time, @eq:redistribution",
        ),
        (
            "$n$, $m$",
            "Exponents of the stress in the laws of the creep rate and of the rupture life; in "
            "@sec:casts numbers of casts",
        ),
        ("$A$, $B$", "Factors in the laws $v_0 = A sigma^n$ and $L_0 = B sigma^(-m)$"),
        ("$S$", "Strength of a cast, @sec:strength"),
        ("$s_D$, $s_S$", "Standard deviations of $ln D_(k, y)$ and $ln S$"),
        ("$f_((j))$, $l_((j))$", "$j$-th highest scatter factor and score of the tested casts"),
        (
            "$Omega$, $cal(W)_0$",
            "Bound of a trial solution and elastic energy at the start, @eq:trial",
        ),
        ("$phi_i$, $w_i$, $g_i$, $q$", "Quantities of the trial solution, @eq:gap"),
        ("$x$, $a$", "Equivalent creep strain in the reference material, creep factor of a cast"),
        ("$p^*$, $r$", "Highest failure probability, rank correlation, @sec:dependence"),
    ]
    return _table(rows, ("Symbol", "Meaning"), "Nomenclature.", "tbl:symbols")


def gaps(n):
    rows = [
        (
            "Scatter of the damage in a component",
            "Monte Carlo analysis [@bradfordholt2013; @zentuti2020], chart derived from such "
            "analyses [@chavoshi2021design] or surrogate model [@chavoshi2023; @wang2023]",
            "Analytical relation to the scatter of creep tests",
            f"{n.name('between')}, {n.name('variance')} and {n.name('power')}",
        ),
        (
            "Stress relaxation",
            "Stress that depends on time, with numerical sensitivity analysis [@fu2024; @fu2026]",
            "Influence of life and of ductility as a function of the relaxation",
            f"{n.name('weights')} and {n.name('heldbar')}",
        ),
        (
            "Creep rate and rupture life",
            "Treated as independent for lack of paired data [@nicolas2021margin]; regression with "
            "errors in both [@evans2024]",
            "Common origin of the scatter of both, and its effect on a component",
            f"{n.name('strength')} to {n.name('scatter')}",
        ),
        (
            "Creep rate and ductility",
            "Measured rank correlation [@zentuti2018]; inconsistent reporting of correlations "
            "[@tuck2021]",
            "Highest failure probability for an unknown dependence",
            f"{n.name('anylink')} to {n.name('normal')}",
        ),
        (
            "Untested casts",
            "Fitted distribution of the rupture life [@nicolas2021]",
            "Limit of the damage in components without an assumed distribution",
            f"{n.name('untested')} and {n.name('component')}",
        ),
    ]
    return _table(
        rows,
        ("Subject", "Recent work", "Open question", "Present work"),
        "Open questions in the literature consulted and the results of the present work that "
        "address them. Of the sources in this table, [@chavoshi2023; @fu2024; @fu2026; @tuck2021] "
        "were available only as abstracts, and [@wang2023] through the thesis [@wang2023thesis].",
        "tbl:gaps",
    )


def components(f: Facts):
    rows = []
    for name, words in NAMES.items():
        case = f.component(name)
        rows.append(
            (
                words,
                LOADS[name],
                f"{case['reference stress']:.0f}",
                hours(case["redistribution time"]),
                f"{case['first stress']:.2f}",
                f"{case['stress'][-1]:.2f}",
                sig(case["damage"], 2),
            )
        )
    return _table(
        rows,
        (
            "Component",
            "Load",
            "Reference stress (MPa)",
            "Redistribution time (h)",
            "Initial stress ratio",
            "Final stress ratio",
            "Damage",
        ),
        'Components made of the reference material: load, reference stress $sigma_"ref"$, '
        'redistribution time $t_"red"$, ratio $sigma \\/ sigma_"ref"$ of the von Mises stress at '
        'the position considered to the reference stress at $t = 0$ and at $t = 10 thin t_"red"$, '
        'and damage $D$ at $t = t_"red"$.',
        "tbl:components",
    )


def times(f: Facts):
    """The weight of life and the scatter of the damage at three times."""
    rows = []
    for name, words in NAMES.items():
        found = [f.scatter(name, at) for at in f.relative_times]
        weights = [f"{row['weight of life']:.2f}" for row in found]
        rows.append((words, *weights, *(f"{row['deviation']:.2f}" for row in found)))
    return _table(
        rows,
        (
            "Component",
            *(f"Weight at {at:g}" for at in f.relative_times),
            *(f"Scatter at {at:g}" for at in f.relative_times),
        ),
        "Weight of life $kappa$ in the reference material and scatter of the damage of the "
        f"{f.results['casts']['number']} casts at 0.1, 1 and 10 times the redistribution time "
        '$t_"red"$ of the reference material. Scatter is the standard deviation of the logarithm '
        "of the damage.",
        "tbl:times",
    )


def scatter(f: Facts):
    rows = []
    for name, words in NAMES.items():
        row = f.scatter(name)
        rows.append(
            (
                words,
                f"{row['weight of life']:.2f}",
                f"{row['deviation']:.2f}",
                f"{row['from the weights']:.2f}",
                f"{f.deviation_of_strength(row['weight of life']):.2f}",
                f"{row['limit']:.2f}",
            )
        )
    return _table(
        rows,
        (
            "Component",
            "Weight of life",
            "Casts",
            "Power of time",
            "Single strength",
            "Upper limit",
        ),
        "Standard deviation of the logarithm of the damage at the redistribution time for the "
        f"{f.results['casts']['number']} casts. The last three columns are the results for damage "
        "proportional to a power of time, with the weight of life at the redistribution time, for "
        "one strength of each cast, and the upper limit for a mean damage rate that does not "
        "increase.",
        "tbl:scatter",
    )


def failures(f: Facts):
    rows = []
    for name, words in NAMES.items():
        row = f.results["drawn casts"]["failures"][name]
        rows.append(
            (
                words,
                sig(row["damage of the reference"], 2),
                f"{row['low']:.2f}",
                f"{row['high']:.2f}",
                percent(row["failed"]),
                percent(row["bound"]),
            )
        )
    return _table(
        rows,
        (
            "Component",
            "Damage of the reference material",
            "Lower limit of strength",
            "Upper limit of strength",
            "Calculated failures (%)",
            "Bound (%)",
        ),
        "Failure probability after 1000 hours for a lognormal distribution of the strength: share "
        "of 100 000 drawn casts that fail, and the bound from the two limits of strength, "
        "calculated from the distribution function.",
        "tbl:failures",
    )


def links(f: Facts):
    rows = [
        (
            words,
            thousands(row["time"]),
            sig(row["damage of the reference"], 2),
            percent(row["own link"]),
            percent(row["no link"]),
            percent(row["worst link"]),
        )
        for name, words in NAMES.items()
        for row in f.results["links"][name]
    ]
    return _table(
        rows,
        (
            "Component",
            "Time (h)",
            "Damage of the reference material",
            "Measured pairs (%)",
            "Independence (%)",
            "Least favourable (%)",
        ),
        f"Share of failures among the {f.results['bars']['number']} individual tests, each treated "
        "as a cast, for three dependences between creep rate and ductility.",
        "tbl:links",
    )


def comparisons(f: Facts):
    tests = f.results["tests"]
    two, one = tests["two stresses"], tests["one strength"]
    received, reannealed = (tests["untested cast"][key][0] for key in ("received", "reannealed"))
    tubes, holds, long = tests["tubes"], tests["holds"], tests["long tests"]

    def agreement(good: bool) -> str:
        return "Yes" if good else "**No**"

    rows = [
        (
            "T1",
            "Scatter of life over scatter of creep rate between casts",
            f"{one['ratio of exponents']:.3f}",
            f"{one['ratio']:.3f}",
            "Known beforehand",
        ),
        (
            "T2",
            "Change of the ratios between 207 and 241 MPa, variance over that of repeated tests",
            f"Below {two['life']['limit']:.2f}",
            f"Life {two['life']['F']:.2f}, ductility {two['ductility']['F']:.2f}",
            agreement(two["life"]["agrees"] and two["ductility"]["agrees"]),
        ),
        (
            "T3",
            "Casts at 207 MPa above the highest scatter factor of the other casts at 241 MPa",
            f"At most {received['limit']} as received, {reannealed['limit']} reannealed",
            f"{received['above']} and {reannealed['above']}",
            agreement(all(r["agrees"] for rows in tests["untested cast"].values() for r in rows)),
        ),
        (
            "T4",
            "Tubes above the highest scatter factor of the bars of the other casts",
            "None",
            f"{len(tubes['above'])} of {len(tubes['factors'])}",
            agreement(tubes["agrees"]),
        ),
        (
            "T5",
            "Creep damage of strain cycles with a hold, ratio of two casts",
            "Between the inverse ratios of life and ductility",
            f"{sum(row['agrees'] for row in holds)} of {len(holds)} within the scatter",
            agreement(all(row["agrees"] for row in holds)),
        ),
        (
            "T6",
            "Creep rate ratio of two casts at 69 MPa against 207 and 241 MPa",
            "Equal within the scatter of repeated tests",
            f"{sum(row['agrees'] for row in long)} of {len(long)}",
            agreement(all(row["agrees"] for row in long)),
        ),
    ]
    return _table(
        rows,
        ("Test", "Quantity", "Prediction", "Measured", "Agreement"),
        "Comparison of the model with tests on Type 304 steel at 593 °C. The criteria of T2, T3, "
        "T5 and T6 have a nominal level of 95 %. No level was fixed for T4.",
        "tbl:comparisons",
    )


def use(n, f: Facts):
    rows = [
        (
            "Life and ductility of each cast from the same tests, steady loads",
            "One analysis of each component with the reference material, multiplied by the highest "
            f"scatter factor of $m$ casts ({n.name('untested')})",
            "Exceeded with a probability of at most $1 \\/ (m + 1)$ for one further cast that is "
            "exchangeable with the tested ones, in any number of components",
        ),
        (
            "Creep laws of different form, varying loads",
            "Trial solution for the band whose width is the highest score of the tested casts, "
            f"from bands of all widths fixed before the tests ({n.name('component')})",
            "The same probability, also only for an exchangeable cast. No creep law is assumed "
            "within the band. The elastic constants must not vary with time",
        ),
        (
            "Creep rate and ductility from different casts",
            f"Sum of two exceedance probabilities ({n.name('anylink')} and {n.name('unpaired')})",
            "Holds for every dependence. The further cast must be exchangeable with the casts of "
            "both groups",
        ),
        (
            "Probabilities below $1 \\/ (m + 1)$",
            f"Distribution of life and ductility, or of the strength ({n.name('failure')})",
            "Depends on the assumed form of the distribution, which $m$ casts cannot establish "
            f"({n.name('norule')})",
        ),
        (
            "Priority of further tests",
            f"Weight of life at the position considered ({n.name('weights')})",
            "Life tests if the weight is close to one, ductility tests if it is close to zero",
        ),
    ]
    return _table(
        rows,
        ("Available information", "Method", "Status of the result"),
        "Recommendations for assessment under the assumptions of @sec:model. The mean damage rate "
        "at the position considered must not increase with time, except for the bounds from a "
        "trial solution and from the sum of two probabilities.",
        "tbl:use",
    )


def versions(sources: Sources):
    repository = sources.repository
    if repository.commit is None:
        commit = "Not recorded: this copy was built outside a git checkout"
    else:
        commit = f"`{repository.commit}`" + (
            " plus uncommitted changes" if repository.modified else ""
        )
    v = sources.versions
    rows = [
        ("Proof assistant", f"Lean 4, version {v['lean']}"),
        ("Mathematical library", f"Mathlib, commit `{v['mathlib']}`"),
        ("Computer algebra", f"SymPy {v['sympy']}"),
        (
            "Numerical code",
            f"Written for this work, with NumPy {v['numpy']}, SciPy {v['scipy']} "
            f"[@virtanen2020] and Python {v['python']}",
        ),
        ("Finite element program", "CalculiX 2.21 [@calculix]"),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        rows,
        ("Item", "Version or location"),
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
