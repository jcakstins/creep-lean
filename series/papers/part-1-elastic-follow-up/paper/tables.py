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

from figures import follow_up_label

# ------------------------------------------------------------------------------------- model


def notation():
    rows = [
        (
            "$sigma_0$, $sigma_T$, $T$",
            "Stress at the start and at the end of the dwell; its length",
        ),
        ("$x$", "Relaxation ratio $sigma_T \\/ sigma_0$"),
        ("$Z$, $Z_s$", "Elastic follow-up factor; the factor used with a primary load"),
        (
            "$E$",
            "Modulus in the relaxation equation; $overline(E) = (3 E)/(2 (1 + nu))$ when stress "
            "and strain are von Mises equivalents",
        ),
        ("$f(sigma)$", "Creep strain rate without hardening; Norton creep is $A sigma^n$"),
        ("$F(sigma, e)$", "Creep strain rate at stress $sigma$ after creep strain $e$"),
        ('$sigma_"ss"$', "Stress sustained by the primary load"),
        (
            "$epsilon_f$",
            "Creep ductility, with constants $C$, $n_1$, $m_1$ and shelves $epsilon_L$, "
            "$epsilon_U$",
        ),
        ("$D(sigma)$, $d_c$", "Damage rate $f \\/ epsilon_f$; creep damage of one dwell"),
        ("$p$, $q$", "$p = n(1 - n_1) + m_1$ and $q = 1 + m_1 - n n_1$"),
        (
            '$d_"ref"$, $Phi$, $x^*$, $kappa$',
            "Reference damage, master curve, worst-case relaxation ratio and peak "
            "$kappa = Phi(x^*)$",
        ),
        ("$D^+ g(t)$", "Right derivative of $g$ at $t$"),
    ]
    return tb.table(
        [{"Symbol": s, "Meaning": m} for s, m in rows],
        caption="Notation.",
        label="tbl:notation",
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
            "per cent; the primary coefficients are those of [@wang2016, Table 4]",
        ),
        (
            "Moduli",
            "$E = 160$ GPa, $nu = 0.3$, so $overline(E) = 184.6$ GPa",
            "Round values assumed for this study",
        ),
        (
            "Creep ductility, mean",
            "Lower shelf 2.3 % below a strain rate of $3 times 10^(-9)$ per second, then "
            "rising with $n_1 = 0.28$ to an upper shelf of 40 %; $m_1 = 0$",
            "Read by eye from a published plot credited to the R66 handbook [@bradford23]",
        ),
        (
            "Creep ductility, lower bound",
            "As the mean curve with a lower shelf of 0.9 %",
            "Same plot, lower 97.5 % line",
        ),
        (
            "Dwell length",
            "500, 1500 and 10 000 h",
            "Brackets the average dwells of 542 to 822 h reported for boiler components "
            "[@bradford2015]",
        ),
        (
            "Start-of-dwell stress; primary stress",
            "150 to 400 MPa; 60 MPa",
            "Assumed. The upper end is a deliberately severe case",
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
        caption="Material data and loading used in the numerical study.",
        label="tbl:material",
        markdown=True,
    )


def benefit_rows(results: dict, dwell: float) -> list[dict]:
    """The rows of `follow_up_benefit` for one dwell length."""
    return [row for row in results["follow_up_benefit"]["rows"] if row["hours"] == dwell]


def benefit(results: dict, dwell: float):
    """Damage per dwell relative to Z = 3: one column per start stress, one row per factor."""
    follow_ups = [number(z) for z in results["follow_up_benefit"]["follow_ups"]]
    at_three = follow_ups.index(3.0)
    columns = benefit_rows(results, dwell)

    def row(name: str, cell) -> dict:
        return {"Follow-up factor": name} | {
            f"{column['start_stress']:g} MPa": cell(column) for column in columns
        }

    def ratio_at(index: int):
        def cell(column: dict):
            ratio = sig(column["damage"][index] / column["damage"][at_three])
            beyond_validity = column["creep_strain"][index] > 0.01
            return tb.cell(ratio, tone="muted") if beyond_validity else ratio

        return cell

    rows = [
        row(follow_up_label(z).capitalize(), ratio_at(follow_ups.index(z)))
        for z in (1.0, 2.0, 3.0, 5.0, 10.0, math.inf)
    ]
    rows.append(row("Damage at Z = 3", lambda column: sig(column["damage"][at_three])))
    rows.append(
        row(
            "Creep strain at Z = 3 (%)",
            lambda column: sig(100 * column["creep_strain"][at_three], 2),
        )
    )
    return tb.table(
        rows,
        caption=(
            f"Creep damage per dwell divided by its value at Z = 3, for a dwell of {dwell:g} h "
            f"with a primary stress of {results['follow_up_benefit']['primary_stress']:g} MPa "
            "and primary creep restarted. Each column is one start-of-dwell stress. The last "
            "two rows give the damage and the creep strain of the dwell at Z = 3. Entries in "
            "grey are dwells whose creep strain is above 1 %, beyond the stated validity of "
            "the creep law."
        ),
        label="tbl:benefit",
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
                "Largest over all creep rates": sig(row["largest_damage"]),
                "Bound": sig(row["bound"]),
                "Lower-shelf estimate": sig(row["lower_shelf_estimate"]),
                "No relaxation": sig(row["no_relaxation_damage"]),
            }
            for row in rows
        ],
        caption=(
            f"Creep damage of one dwell of {dwell:g} h at Z = {follow_up:g}, with the full "
            "creep law and primary creep restarted. The second column uses the mean creep "
            "law. The third is the largest damage found over creep rates from 0.01 to 1000 "
            "times the mean. The bound is @eq:bound. It and the lower-shelf estimate (with "
            "the whole start stress taken as relaxed) need no creep law. The last column "
            "holds the stress constant, with the mean creep law."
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
    "creep strain carried in": "1 % creep strain carried in",
    "lower-bound ductility": "Lower-bound ductility",
    "knee 10 times lower": "Knee at a strain rate 10 times lower",
    "knee 100 times lower": "Knee at a strain rate 100 times lower",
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
            "Largest damage per dwell over the creep-rate band, divided by the damage with "
            "the fastest creep in the band: the largest value over five start stresses from "
            "150 to 400 MPa and three dwell lengths. A value of 1.00 means the fastest creep is "
            "the worst case. The base case has primary creep restarted, the mean ductility "
            "and no primary load, and each variant changes one thing. The knee is the strain "
            "rate at which the ductility leaves its lower shelf."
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
        "Useful below (h)": "" if useful is None else hours(float(sig(useful, 2))),
        "Worst ÷ fastest": f"{row['largest_worst_over_fastest']:.2f}",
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
                return f"Knee × {value / study['knee_rate']:g}"
            case "lower shelf":
                return f"$epsilon_L$ = {100 * value:g} %"
            case "upper shelf":
                return "No $epsilon_U$" if math.isinf(value) else f"$epsilon_U$ = {100 * value:g} %"
        raise ValueError(row["constant"])

    rows = [row for row in study["variants"] if row["constant"] not in _PUBLISHED_FITS]
    return tb.table(
        [_ductility_row(what(row), row) for row in rows],
        caption=(
            "One ductility constant changed at a time; the full creep law with primary creep "
            f"restarted. Each row covers {rows[0]['cases']} dwells (start stress 200, 300 and "
            "400 MPa; 500, 1500 and 10 000 h; Z = 1, 3 and 10). The base curve is the one "
            "read from the published plot (n₁ = 0.28, m₁ = 0, lower shelf 2.3 %, upper shelf "
            "40 %). Damage ÷ bound: the largest damage over creep rates from 0.01 to 1000 "
            "times the mean, over the bound of @eq:bound; below 1 in every row. Bound ÷ shelf "
            "estimate: the smallest ratio of the bound to the lower-shelf estimate, so how "
            "far the bound improves on it at best. Useful below: the dwell length under which "
            "the bound improves at all, for Z = 3 and 300 MPa (@eq:useful). Worst ÷ fastest: "
            "the most damage in the scatter band over the damage with the fastest creep in "
            "the band, at its largest. Knee: the strain rate at which the ductility leaves "
            "its lower shelf, as a multiple of that of the base curve."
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
        "x*": "Worst-case relaxation ratio x*",
        "κ": "Peak of the master curve κ",
        "Damage ÷ bound": "Damage ÷ bound, largest",
        "Bound ÷ shelf estimate": "Bound ÷ shelf estimate, smallest",
        "Useful below (h)": "Bound useful below (h)",
        "Worst ÷ fastest": "Worst ÷ fastest, largest",
    }
    return tb.table(
        [
            {"Quantity": label} | {fit: values[quantity] for fit, values in fits.items()}
            for quantity, label in quantities.items()
        ],
        caption=(
            "The same study with the published mean ductility fits for Type 316H cast BQ "
            "[@spindler2006] in place of the base curve. The rows are the columns of "
            "@tbl:ductility. The fit against strain rate only has n₁ = 0.33 with shelves of "
            "6.0 % and 50 %. The stress-modified fit has n₁ = 0.84 and m₁ = 4.3 and no "
            "shelves, so it has no lower-shelf estimate and those two cells are empty. The "
            "last column gives it the shelves of the first fit, which is an assumption of "
            "this study."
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
    """The constraint ratio from which the fastest creep law is the worst case, and the held
    mean stress it corresponds to for three multiaxial ductility factors."""
    study = results["constraint"]
    names = {
        "rate": "Against strain rate only",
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
                "n₁": f"{case['rate_exponent']:.2f}",
                "m₁": f"{case['stress_exponent']:.2g}",
                "a, numerical": f"{case['critical_constraint']:.2f}",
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
            "The constraint ratio a from which a faster creep law always gives more damage: "
            "the critical value found numerically and the sufficient value of the theorem, "
            "1 + m₁ − n₁. The last three columns give the critical value as a held mean "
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
            "Stress relaxation tests on ex-service Type 316H at constant strain (Z = 1) from "
            "[@wang2016, Table 3], against the dwell model with the public mean creep law, "
            "primary creep started from zero and Young's modulus "
            f"{results['relaxation_tests']['modulus'] / 1000:g} GPa. Nothing is fitted. The "
            "column for secondary creep only uses the Norton branch of the same law. The last "
            "column is the measured relaxation ratio."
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
            "at 550 °C from [@wang2018, Table 3] (true stresses), against the dwell model "
            "with the measured follow-up factor, the public mean creep law, primary creep "
            "started from zero and Young's modulus "
            f"{results['follow_up_tests']['modulus'] / 1000:g} GPa. Nothing is fitted. The "
            "creep strain of a dwell is Z times the stress drop over the modulus, so the "
            "ratio of stress drops is also the ratio of creep strains. The last column is "
            "the measured relaxation ratio."
        ),
        label="tbl:followup",
        markdown=True,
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
        ("Finite-element solver", "None. No finite-element analysis is used in this paper"),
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
    """The numbers the text quotes about the replotted creep-fatigue tests."""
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
