"""The paper's tables. Each takes what it needs (results.json as loaded, the sources) and
returns a tabard table. Nothing is computed here beyond ratios and rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Sources,
    hours,
    sig,
)

from facts import span


def _table(rows: list[dict], caption: str, label: str):
    return tb.table(rows, caption=caption, label=label, markdown=True)


def _span(values, digits: int = 2) -> str:
    low, high = sig(min(values), digits), sig(max(values), digits)
    return low if low == high else f"{low} to {high}"


def conditions(results: dict):
    def microns(tests: list[dict], key: str) -> str:
        return f"{1000 * min(t[key] for t in tests):.0f} to {1000 * max(t[key] for t in tests):.0f}"

    rows = []
    for row in results["cracking_against_strain"]["rows"]:
        tests = row["tests"]
        rows.append(
            {
                "Cast and treatment": row["condition"],
                "Carburised depth (µm)": f"{1000 * row['carburised_depth']:.0f}",
                "Tests": f"{len(tests)}",
                "Creep strain (%)": _span([t["creep_strain"] for t in tests]),
                "Mean crack depth (µm)": microns(tests, "mean_crack"),
                "Maximum crack depth (µm)": microns(tests, "deepest_crack"),
                "Linear fit, surface to carburised depth (%)": (
                    f"{row['strain_at_surface']:.2f} to {row['strain_at_carburised_depth']:.2f}"
                ).replace("-", "\u2212"),
            }
        )
    return _table(
        rows,
        "Interrupted and sectioned creep tests on pre-carburised Type 316H steel at 550 °C "
        "[@eatonmckay2022]. Last column: values at the surface and at the carburised depth of a "
        "linear fit of the creep strain against the mean crack depth, made for the present work. "
        "The inference drawn from this fit is withdrawn in @sec:cracking.",
        "tbl:conditions",
    )


def pairs(results: dict):
    rows = []
    for row in results["cracking_against_strain"]["rows"]:
        for pair in row["same_strain_pairs"]:
            rows.append(
                {
                    "Cast and treatment": row["condition"],
                    "Creep strain (%)": sig(pair["creep_strain"], 2),
                    "Stress (MPa)": " / ".join(f"{s:.0f}" for s in pair["stresses"]),
                    "Duration (h)": " / ".join(hours(h) for h in pair["hours"]),
                    "Rate ratio": sig(pair["rate_ratio"], 2),
                    "Depth ratio": f"{pair['depth_ratio']:.2f}",
                }
            )
    return _table(
        rows,
        "Pairs of tests on the same cast and treatment interrupted at the same creep strain, "
        "with the faster test given first. Rate ratio: average creep rate of the faster test "
        "divided by that of the slower test. Depth ratio: mean crack depth of the slower test "
        "divided by that of the faster test.",
        "tbl:pairs",
    )


def uniform(results: dict):
    study = results["uniform_layer_damage"]
    rows = [
        {
            "Cast and treatment": row["condition"],
            "Surface stress ratio": _span(row["surface_over_mean_strength"], 3),
            "Surface damage rate ratio": _span(row["damage_rate_factor"]),
        }
        for row in study["rows"]
    ]
    return _table(
        rows,
        "Steady-state stress and damage rate at the surface of the graded layer, divided by those "
        "of the uniform layer with the mean creep strength, for a creep strength proportional to "
        "hardness. The ranges cover three assumed shapes of the hardness profile between the "
        "published peak and the published depth. The damage rate is for a ductility that decreases "
        "with stress to the power "
        f"{sig(study['stress_exponent'], 2)} [@spindler2006].",
        "tbl:uniform",
    )


def service(results: dict):
    rows = []
    for row in results["carburised_in_service"]["rows"]:
        reached = {sig(100 * lag["largest"], 2) for lag in row["lag"].values()}
        assert len(reached) == 1, "the three rates of formation give one lag"
        stiffer = [100 * lag["final"] for lag in row["lag_with_layer_modulus"].values()]
        rows.append(
            {
                "Area fraction of the layer (%)": f"{100 * row['layer_share']:.1f}",
                "Mean stress (MPa)": f"{row['load']:.0f}",
                "Creep strength ratio": sig(row["strength_ratio"], 3),
                "Steady-state stress of the layer (MPa)": f"{row['layer_steady_stress']:.0f}",
                "Bound on the lag (% strain)": sig(100 * row["lag_bound"], 2),
                "Computed final lag (% strain)": reached.pop(),
                "Computed final lag, higher modulus (% strain)": span(stiffer),
            }
        )
    return _table(
        rows,
        "Strain lag of a layer formed under load relative to the specimen. The layers have the "
        "area fractions of the two treatments of the High Mn cast. In the bound and in the first "
        "computed value, which is the same for the three rates of formation, layer and bulk have "
        "the modulus of the as-received cast. In the last column the modulus of the layer "
        f"increases to {sig(results['modulus_ratio'], 3)} times this value while the layer forms, "
        "and the range covers the three rates of formation.",
        "tbl:service",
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
            "Differential equation solver",
            f"LSODA through `solve_ivp` of SciPy {v['scipy']}, with NumPy {v['numpy']} and "
            f"Python {v['python']}",
        ),
        ("Finite element solver", "None. No finite element analysis is used in this paper"),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
