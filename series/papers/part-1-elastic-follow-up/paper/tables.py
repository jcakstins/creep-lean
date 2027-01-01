"""The paper's tables. Each takes what it needs (results.json as loaded, the sources, the
numbered results) and returns a tabard table. Nothing is computed here beyond ratios and
rounding."""

from __future__ import annotations

import math

import tabard as tb
from paperkit import (
    Sources,
    hours,
    number,
    sig,
)

# ------------------------------------------------------------------------------------- model


def upper(value: float, digits: int = 2) -> str:
    """A positive `value` to `digits` significant figures, rounded up: for "at most"."""
    unit = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.ceil(value / unit - 1e-9) * unit, digits)


def lower(value: float, digits: int = 2) -> str:
    """A positive `value` to `digits` significant figures, rounded down: for "at least"."""
    unit = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.floor(value / unit + 1e-9) * unit, digits)


def symbols(n):
    rows = [
        (
            "$sigma$, $sigma_0$, $sigma_T$",
            "Stress, and its values at the start and at the end of the dwell",
        ),
        ('$sigma_"ss"$', "Stress sustained by the primary load, @eq:floor"),
        ("$t$, $T$, $D^+$", "Time in the dwell, length of the dwell, right derivative in time"),
        (
            "$E$, $overline(E)$, $nu$",
            "Young's modulus, its equivalent for a multiaxial stress state, Poisson's ratio",
        ),
        (
            "$Z$, $Z_s$",
            "Elastic follow-up factor without a primary load, @eq:relax, and with one, @eq:floor; "
            "in @eq:hardfloor $Z$ is the factor with a primary load",
        ),
        (
            "$epsilon_c$, $dot(epsilon)_c$",
            "Creep strain of the dwell and its rate; in Appendix A also without the subscript",
        ),
        ("$f$", "Creep law, the creep strain rate as a function of stress"),
        ("$A$, $n$", "Coefficient and exponent of Norton creep, $f = A sigma^n$"),
        ("$d_c$, $D$", "Creep damage of the dwell and damage rate, @eq:damage"),
        ("$epsilon_f$", "Creep ductility"),
        (
            "$C$, $n_1$, $m_1$",
            "Coefficient of the ductility in the transition region, and its exponents of strain "
            "rate and stress, @eq:smde",
        ),
        ("$epsilon_L$, $epsilon_U$", "Lower and upper shelf of the ductility"),
        ("$C_2$, $m_2$", "Constants of the lower limit of the ductility in the R5 form"),
        ("$p$, $q$", "Exponents of the stress in the damage rate and in the damage, @eq:closed"),
        ("$x$", "Relaxation ratio, $sigma_T \\/ sigma_0$"),
        (
            '$dot(epsilon)_"ref"$, $d_"ref"$',
            "Reference strain rate and reference damage, @eq:ref",
        ),
        (
            "$Phi$, $x^*$, $kappa$",
            "Master curve, @eq:master, relaxation ratio at its maximum, @eq:root, and the maximum, "
            "@eq:kappa",
        ),
        ("$S$, $u$", "Stress of a Norton dwell as a function of $u = A t$, @eq:clock"),
        (
            "$sigma_1$, $sigma_m$, $sigma_h$",
            "Maximum principal stress, mean stress and its constant part, @sec:constraint; "
            "elsewhere $sigma_1$ and $sigma_2$ are the stresses of two dwells",
        ),
        (
            "$alpha$, $beta$, $lambda$",
            "Constants of the multiaxial ductility factor, @sec:constraint",
        ),
        ("$hat(s)$, $I$", "Direction of the deviatoric stress and unit tensor, Appendix A"),
        (
            "$a$, $a_c$, $Phi_a$",
            "Constraint ratio, @eq:held, its critical value, "
            f"{n.name('constraint')}, and the master curve with a held mean stress, @eq:heldcurve",
        ),
        (
            "$F$, $e$, $epsilon_0$",
            "Creep rate with strain hardening, creep strain and its value at the start of the "
            "dwell, @sec:z; in @eq:heldcurve $e$ is the base of natural logarithms",
        ),
        (
            "$m$, $B$, $k$",
            "Exponent of the creep strain in the primary rate $A sigma^n \\/ e^m$, and "
            "coefficient and exponent of the secondary rate $B sigma^k$; in "
            f"{n.name('clock')} $k$ is a factor on the creep law",
        ),
        (
            "$a_1$ to $a_5$, $t_p$",
            "Constants of the public creep law, and the time at which its primary and secondary "
            "rates are equal, @eq:rccmr",
        ),
        (
            "$B'$, $beta$",
            f"In {n.name('records')} and Appendix B, constants of a relaxation record that is "
            "logarithmic in time",
        ),
    ]
    return tb.table(
        [{"Symbol": symbol, "Meaning": meaning} for symbol, meaning in rows],
        caption="Nomenclature.",
        label="tbl:symbols",
        markdown=True,
    )


# --------------------------------------------------------------------------- numerical study


def material(results: dict):
    factors = results["creep_scatter"]["creep_rate_factors"]
    rows = [
        (
            "Creep law at 550 °C",
            "$a_1 = 2.96 times 10^(-14)$, $a_2 = 0.42131$, $a_3 = 4.18$, "
            "$a_4 = 5.28 times 10^(-26)$, $a_5 = 8.2$ in @eq:rccmr (MPa, h, strain as a fraction)",
            "RCC-MR coefficients as tabulated in [@coules2020], converted from strain in "
            "per cent; primary coefficients as in [@wang2016, Table 4]",
        ),
        (
            "Moduli",
            "$E = 160$ GPa, $nu = 0.3$, so $overline(E) = 184.6$ GPa",
            "Rounded values assumed for the present study",
        ),
        (
            "Creep ductility, mean",
            "Lower shelf 2.3 % below a strain rate of $3 times 10^(-9)$ per second, then "
            "rising with $n_1 = 0.28$ to an upper shelf of 40 %; $m_1 = 0$",
            "Read by eye from a published plot credited to the R66 handbook [@bradford23]",
        ),
        (
            "Creep ductility, lower bound",
            "Lower shelf 0.9 % below the same strain rate, then rising with the same exponent to "
            "the same upper shelf",
            "Same plot, lower 97.5 % line",
        ),
        (
            "Dwell length",
            "500, 1500 and 10 000 h; in the study of the follow-up factor (@sec:z) also "
            "30 000 to 300 000 h",
            "Range includes the average dwells of 542 to 822 h reported for boiler components "
            "[@bradford2015]. The longest dwells are limiting cases",
        ),
        (
            "Start-of-dwell stress; primary stress",
            "150 to 400 MPa; 60 MPa, in the study of the follow-up factor also 100 and 150 MPa",
            "Assumed. The upper limits are deliberately severe cases",
        ),
        (
            "Creep-rate factor",
            f"{factors[0]:g} to {factors[-1]:g}",
            "Two standard deviations either side of the mean, with the scatter of 0.3805 in "
            "$log_10$ of the creep strain rate [@zentuti2020; @chavoshi2021] read as a "
            "standard deviation",
        ),
    ]
    return tb.table(
        [{"Quantity": q, "Value": v, "Source": s} for q, v, s in rows],
        caption="Material data and loading conditions of the numerical study.",
        label="tbl:material",
        markdown=True,
    )


def bound_rows(
    results: dict,
    *,
    model: str,
    follow_up: float,
    dwell: float,
    start_stress: float | None = None,
) -> list[dict]:
    """The rows of the bound study for one model, follow-up factor and dwell length (and one
    start stress, if given)."""
    return [
        row
        for row in results["master_curve"]["bound"]["rows"]
        if row["model"] == model
        and row["follow_up"] == follow_up
        and row["hours"] == dwell
        and (start_stress is None or row["start_stress"] == start_stress)
    ]


def bound(results: dict, *, follow_up: float = 3.0, dwell: float = 1500.0):
    rows = bound_rows(
        results, model="full law, primary creep restarted", follow_up=follow_up, dwell=dwell
    )
    return tb.table(
        [
            {
                "Start stress (MPa)": f"{row['start_stress']:g}",
                "Mean creep law": sig(row["mean_law_damage"]),
                "Largest over creep rate": sig(row["largest_damage"]),
                "Bound": sig(row["bound"]),
                "Lower-shelf estimate": sig(row["lower_shelf_estimate"]),
                "No relaxation": sig(row["no_relaxation_damage"]),
            }
            for row in rows
        ],
        caption=(
            f"Creep damage of one dwell of {dwell:g} h for Z = {follow_up:g}, with the full "
            "creep law and primary creep restarted. Second column: mean creep law. Third "
            "column: largest damage found over creep rates from 0.01 to 1000 times the mean. "
            "The bound is @eq:bound. The bound and the lower-shelf estimate, which is evaluated "
            "for complete relaxation of the start stress, do not require a creep coefficient. "
            "Last column: constant stress with the mean creep law."
        ),
        label="tbl:bound",
        markdown=True,
    )


def scatter_rows(results: dict, variant: str) -> list[dict]:
    return results["creep_scatter"]["variants"][variant]


def largest_ratio(rows: list[dict], *, follow_up: float, start_stress: float | None = None):
    """The largest of (most damage in the scatter band) / (damage with the fastest creep)."""
    return max(
        row["worst_over_fastest"]
        for row in rows
        if row["follow_up"] == follow_up
        and (start_stress is None or row["start_stress"] == start_stress)
    )


VARIANT_NAMES = {
    "primary creep restarted": "Base case",
    "with primary load": "Primary stress of 60 MPa",
    "creep strain carried in": "1 % prior creep strain",
    "lower-bound ductility": "Lower-bound ductility",
    "knee 10 times lower": "Transition rate lower by a factor of 10",
    "knee 100 times lower": "Transition rate lower by a factor of 100",
    "no shelves": "Ductility without shelves",
}


def scatter(results: dict):
    variants = results["creep_scatter"]["variants"]
    assert set(variants) == set(VARIANT_NAMES), "study.py and tables.py name different variants"
    return tb.table(
        [
            {
                "Variant": VARIANT_NAMES[name],
                "Z = 1": f"{largest_ratio(rows, follow_up=1.0):.2f}",
                "Z = 3": f"{largest_ratio(rows, follow_up=3.0):.2f}",
            }
            for name, rows in variants.items()
        ],
        caption=(
            "Largest damage per dwell over the creep-rate band divided by the damage for the "
            "highest creep rate of the band. The largest value over five start stresses from "
            "150 to 400 MPa and three dwell lengths is given. A value of 1.00 indicates that the "
            "highest creep rate is the most damaging. The base case has primary creep restarted, "
            "the mean ductility and no primary load. Each variant differs from it in one "
            "respect. The transition rate is the strain rate at which the ductility leaves its "
            "lower shelf."
        ),
        label="tbl:scatter",
    )


_PUBLISHED_FITS = {
    "cast BQ, rate only": "Strain rate only",
    "cast BQ, stress-modified": "Stress-modified",
    "cast BQ, stress-modified, shelved": "Stress-modified, shelved",
}


def _ductility_row(label: str, row: dict) -> dict:
    """One variant of the ductility curve, as both tables of the sensitivity study show it."""
    shelf_estimate = row["smallest_bound_over_lower_shelf_estimate"]
    useful = row["longest_useful_dwell"]
    return {
        "Ductility": label,
        "x*": f"{row['worst_relaxation_ratio']:.3f}",
        "κ": f"{row['peak']:.3f}",
        "Damage ÷ bound": f"{row['largest_damage_over_bound']:.2f}",
        "Bound ÷ shelf estimate": "" if shelf_estimate is None else f"{shelf_estimate:.2f}",
        "Limiting dwell (h)": "" if useful is None else hours(float(sig(useful, 2))),
        "Largest ÷ highest rate": f"{row['largest_worst_over_fastest']:.2f}",
    }


def ductility_ranges(results: dict):
    """The variants that change one constant of the base curve."""
    study = results["ductility_ranges"]

    def what(row: dict) -> str:
        value = None if row["value"] is None else number(row["value"])
        match row["constant"]:
            case "published curve":
                return "Base curve"
            case "rate exponent":
                return f"$n_1 = {value:g}$"
            case "stress exponent":
                return f"$m_1 = {value:g}$"
            case "knee rate":
                return f"Transition rate × {value / study['knee_rate']:g}"
            case "lower shelf":
                return f"$epsilon_L$ = {100 * value:g} %"
            case "upper shelf":
                return "No $epsilon_U$" if math.isinf(value) else f"$epsilon_U$ = {100 * value:g} %"
        raise ValueError(row["constant"])

    rows = [row for row in study["variants"] if row["constant"] not in _PUBLISHED_FITS]
    return tb.table(
        [_ductility_row(what(row), row) for row in rows],
        caption=(
            "Effect of a change of individual ductility constants, for the full creep law with "
            f"primary creep restarted. Each row covers {rows[0]['cases']} dwells (start stress "
            "200, 300 and 400 MPa; 500, 1500 and 10 000 h; Z = 1, 3 and 10). The base curve is "
            "read from the published plot (n₁ = 0.28, m₁ = 0, lower shelf 2.3 %, upper shelf "
            "40 %). Damage ÷ bound: largest damage over creep rates from 0.01 to 1000 times the "
            "mean divided by the bound of @eq:bound, which is below 1 in every row. Bound ÷ shelf "
            "estimate: smallest ratio of the bound to the lower-shelf estimate. Limiting dwell: "
            "dwell length below which the bound is lower than the lower-shelf estimate, for Z = 3 "
            "and 300 MPa (@eq:useful). Largest ÷ highest rate: largest ratio of the greatest "
            "damage in the scatter band to the damage for the highest creep rate of the band. "
            "Transition rate: strain rate at which the ductility leaves its lower shelf, as a "
            "multiple of that of the base curve."
        ),
        label="tbl:ductility",
        markdown=True,
    )


def published_fits(results: dict):
    """The variants that use the published mean fits for cast BQ: one column per fit, so the
    quantities of the sensitivity table are the rows here."""
    fits = {
        _PUBLISHED_FITS[row["constant"]]: _ductility_row("", row)
        for row in results["ductility_ranges"]["variants"]
        if row["constant"] in _PUBLISHED_FITS
    }
    quantities = {
        "x*": "Relaxation ratio x*",
        "κ": "Maximum of the master curve κ",
        "Damage ÷ bound": "Damage ÷ bound, largest value",
        "Bound ÷ shelf estimate": "Bound ÷ shelf estimate, smallest value",
        "Limiting dwell (h)": "Limiting dwell (h)",
        "Largest ÷ highest rate": "Largest ÷ highest rate, largest value",
    }
    return tb.table(
        [
            {"Quantity": label} | {fit: values[quantity] for fit, values in fits.items()}
            for quantity, label in quantities.items()
        ],
        caption=(
            "Results for the published mean ductility fits for Type 316H cast BQ "
            "[@spindler2006] in place of the base curve. The rows correspond to the columns of "
            "@tbl:ductility. The fit against strain rate only has n₁ = 0.33 and shelves of "
            "6.0 % and 50 %. The stress-modified fit has n₁ = 0.84, m₁ = 4.3 and no shelves. "
            "It therefore has no lower-shelf estimate, and the two corresponding cells are empty. "
            "In the last column the shelves of the first fit are combined with it, which is an "
            "assumption of the present study."
        ),
        label="tbl:castbq",
    )


def stepped_bar(results: dict):
    return tb.table(
        [
            {
                "Shank length (mm)": f"{row['shank_length']:g}",
                "Z from the geometry": f"{row['follow_up_from_geometry']:g}",
                "Dwell model with that Z": f"{row['dwell_model_damage']:.4f}",
                "Bar, elastic shank": f"{row['bar_damage_elastic_shank']:.4f}",
                "Bar, creeping shank": f"{row['bar_damage_creeping_shank']:.4f}",
                "Effective Z, creeping shank": f"{row['effective_follow_up_creeping_shank']:.2f}",
            }
            for row in results["stepped_bar"]
        ],
        caption=(
            "Creep damage in the gauge length of a stepped bar held at fixed overall length for "
            "1500 h from a gauge stress of 300 MPa, against the dwell model with the follow-up "
            "factor given by the elastic compliances."
        ),
        label="tbl:bar",
    )


def constraint_thresholds(results: dict):
    """The constraint ratio from which the highest creep rate is the most damaging, and the held
    mean stress it corresponds to for three multiaxial ductility factors."""
    study = results["constraint"]
    names = {
        "rate": "Strain rate only",
        "stress_modified": "Stress-modified, cast BQ",
    }
    factors = (
        ("spindler_rate_dependent", "Spindler, rate-dependent"),
        ("spindler_rate_independent", "Spindler, rate-independent"),
        ("rice_tracey", "Rice and Tracey"),
    )
    return tb.table(
        [
            {
                "Ductility": names[case["name"]],
                "n": f"{case['creep_exponent']:g}",
                "n₁": f"{case['rate_exponent']:.4g}",
                "m₁": f"{case['stress_exponent']:.4g}",
                "a, computed": f"{case['critical_constraint']:.2f}",
                "a, proved": f"{case['proved_constraint']:.2f}",
            }
            | {
                f"{label} (λ = {study['sensitivities'][key]:.4g})": (
                    f"{case['held_mean_stress'][key]['critical']:.2f}"
                )
                for key, label in factors
            }
            for case in study["cases"]
        ],
        caption=(
            "Constraint ratio a at and above which the damage does not decrease with the creep "
            "rate: critical value determined numerically and sufficient value of the theorem, "
            "1 + m₁ − n₁. The last three columns give the critical value as the held mean "
            "stress divided by the start stress, for three multiaxial ductility factors."
        ),
        label="tbl:constraint",
    )


# -------------------------------------------------------------------------------- experiments


def relaxation_tests(results: dict):
    rows = results["relaxation_tests"]["rows"]
    return tb.table(
        [
            {
                "Test": f"{row['test']}",
                "Temperature (°C)": f"{row['temperature']}",
                "Duration (h)": hours(row["hours"]),
                "Start stress (MPa)": f"{row['start_stress']:g}",
                "End stress, measured (MPa)": f"{row['measured_end_stress']:g}",
                "End stress, model (MPa)": f"{row['model_end_stress']:.1f}",
                "Model − measured (MPa)": (
                    f"{row['model_end_stress'] - row['measured_end_stress']:+.1f}"
                ),
                "Secondary creep only (MPa)": f"{row['secondary_creep_only_end_stress']:.1f}",
                "Measured x": f"{row['measured_end_stress'] / row['start_stress']:.2f}",
            }
            for row in rows
        ],
        caption=(
            "Stress relaxation tests on ex-service Type 316H steel at constant strain (Z = 1) "
            "from [@wang2016, Table 3], compared with the dwell model for the public mean creep "
            "law, primary creep from zero strain and a Young's modulus of "
            f"{results['relaxation_tests']['modulus'] / 1000:g} GPa. No parameter is fitted. The "
            "results for secondary creep only are obtained with the Norton branch of the same law. "
            "The last column gives the measured relaxation ratio."
        ),
        label="tbl:tests",
        markdown=True,
    )


def follow_up_tests(results: dict):
    rows = results["follow_up_tests"]["rows"]
    return tb.table(
        [
            {
                # one word at least as wide as the longest name, so that no name wraps
                "Specimen": row["test"],
                "Z, measured": f"{row['follow_up']:g}",
                "Duration (h)": hours(row["hours"]),
                "Start stress (MPa)": f"{row['start_stress']:g}",
                "End stress, measured (MPa)": f"{row['measured_end_stress']:g}",
                "End stress, model (MPa)": f"{row['model_end_stress']:.1f}",
                "Model − measured (MPa)": (
                    f"{row['model_end_stress'] - row['measured_end_stress']:+.1f}"
                ),
                "Stress drop, model ÷ measured": f"{stress_drop_ratio(row):.2f}",
                "Measured x": f"{row['measured_end_stress'] / row['start_stress']:.2f}",
            }
            for row in rows
        ],
        caption=(
            "Relaxation tests with elastic follow-up on ex-service, laboratory-aged Type 316H "
            "steel at 550 °C from [@wang2018, Table 3] (true stresses), compared with the dwell "
            "model for the measured follow-up factor, the public mean creep law, primary creep "
            "from zero strain and a Young's modulus of "
            f"{results['follow_up_tests']['modulus'] / 1000:g} GPa. No parameter is fitted. The "
            "creep strain of a dwell is Z times the stress drop divided by the modulus, so that "
            "the ratio of the stress drops is also the ratio of the creep strains. The last column "
            "gives the measured relaxation ratio."
        ),
        label="tbl:followup",
        markdown=True,
    )


def secondary_share(row: dict) -> float:
    """The part of the measured stress drop that the Norton branch alone predicts."""
    return (row["start_stress"] - row["secondary_creep_only_end_stress"]) / (
        row["start_stress"] - row["measured_end_stress"]
    )


def stress_drop_ratio(row: dict) -> float:
    """Stress drop of the model over the measured one, for a row of a relaxation study."""
    return (row["start_stress"] - row["model_end_stress"]) / (
        row["start_stress"] - row["measured_end_stress"]
    )


def follow_up_effect_excess(results: dict) -> str:
    """By how much the model overstates the measured effect of follow-up on the stress after
    1000 h, in words. The source gives the measured differences as approximate, so the text
    gives a fraction and not a percentage."""
    rows = results["follow_up_tests"]["effect_at_1000_h"]["rows"]
    excess = [row["model_difference"] / row["measured_difference"] - 1 for row in rows]
    if not (0.175 <= min(excess) <= 0.225 and 0.225 <= max(excess) <= 0.275):
        raise ValueError(f"the text says a fifth to a quarter, the results say {excess}")
    return "about a fifth to a quarter"


# ------------------------------------------------------------------------------- verification


def versions(sources: Sources):
    repository = sources.repository
    if repository.commit is None:
        commit = "Not recorded: this copy was built outside a git checkout"
    else:
        commit = f"`{repository.commit}`" + (
            " plus uncommitted changes" if repository.modified else ""
        )
    rows = [
        ("Proof assistant", f"Lean 4, version {sources.versions['lean']}"),
        ("Mathematical library", f"Mathlib, commit `{sources.versions['mathlib']}`"),
        (
            "Differential equation solver",
            f"LSODA through `solve_ivp` of SciPy {sources.versions['scipy']}, with NumPy "
            f"{sources.versions['numpy']} and Python {sources.versions['python']}",
        ),
        ("Computer algebra", f"SymPy {sources.versions['sympy']}"),
        ("Finite element solver", "None. No finite element analysis is used in this paper"),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return tb.table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        caption="Software versions and the location of the sources.",
        label="tbl:versions",
        markdown=True,
    )


def replot_summary(results: dict) -> dict:
    """The values given in the text for the creep-fatigue tests."""
    study = results["creep_fatigue_replot"]
    rows = study["rows"]

    def spread(key: str) -> float:
        return max(row[key] for row in rows) / min(row[key] for row in rows)

    over_paper = [row["recorded_over_reference"] / row["curve_at_paper_exponent"] for row in rows]
    over_implied = [
        row["recorded_over_reference"] / row["curve_at_implied_exponent"] for row in rows
    ]
    return {
        "tests": len(rows),
        "stresses": (min(r["start_stress"] for r in rows), max(r["start_stress"] for r in rows)),
        "ratios": (
            min(r["relaxation_ratio"] for r in rows),
            max(r["relaxation_ratio"] for r in rows),
        ),
        "implied": (
            min(r["implied_exponent"] for r in rows),
            max(r["implied_exponent"] for r in rows),
        ),
        "recompute_gap": max(abs(row["recomputed_over_published"] - 1) for row in rows),
        "spread_per_dwell": spread("damage_per_dwell"),
        "spread_recorded": spread("recorded_over_reference"),
        "spread_at_failure": spread("at_failure_over_reference"),
        "over_paper": (min(over_paper), max(over_paper)),
        "implied_gap": max(abs(ratio - 1) for ratio in over_implied),
        "recorded_above_bound": sum(r["recorded_over_reference"] > study["peak"] for r in rows),
        "failure_above_bound": sum(r["at_failure_over_reference"] > study["peak"] for r in rows),
        "above_worst": sum(r["relaxation_ratio"] > study["worst_relaxation_ratio"] for r in rows),
    }
