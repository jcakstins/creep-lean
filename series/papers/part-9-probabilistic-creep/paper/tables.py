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
    PLATE: "70 MPa remote tension",
    HELD: "200 MPa initial stress",
}


def components(f: Facts):
    rows = []
    for name, words in NAMES.items():
        case = f.component(name)
        rows.append(
            (
                words,
                LOADS[name],
                f"{case['first stress']:.0f}",
                f"{case['last stress']:.0f}",
                sig(case["damage"], 2),
                f"{case['weight of life']:.2f}",
            )
        )
    return _table(
        rows,
        (
            "Component",
            "Load",
            "Initial stress (MPa)",
            "Stress after 100 000 h (MPa)",
            "Damage",
            "Weight of life",
        ),
        "Components made of the reference material: von Mises stress at the position considered at "
        "load application and after 100 000 hours, and damage and weight of life after 1000 hours.",
        "tbl:components",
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
        "Standard deviation of the logarithm of the damage after 1000 hours for the "
        f"{f.results['casts']['number']} casts. The last three columns are the results for damage "
        "proportional to a power of time, with the weight of life at 1000 hours, for one strength "
        "of each cast, and the upper limit for a decreasing mean damage rate.",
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
        "Failure probability after 1000 hours for a lognormal distribution of the strength, from "
        "100 000 drawn casts, and the bound from the two limits of strength.",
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
        "Comparison of the model with tests on Type 304 steel at 593 °C. All criteria are at the "
        "95 % level.",
        "tbl:comparisons",
    )


def use(n, f: Facts):
    rows = [
        (
            "Life and ductility of each cast from the same tests, steady loads",
            "One analysis with the reference material, multiplied by the highest scatter factor of "
            f"$m$ casts ({n.name('untested')})",
            "Exceeded with a probability of at most $1 \\/ (m + 1)$ for one further cast, in any "
            "number of components",
        ),
        (
            "Creep laws of different form, varying loads",
            f"Trial solution for the band that contains the tested casts ({n.name('component')})",
            "The same probability. No creep law is assumed within the band",
        ),
        (
            "Creep rate and ductility from different casts",
            f"Sum of two exceedance probabilities ({n.name('anylink')} and {n.name('unpaired')})",
            "Holds for every dependence and is attained by one",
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
