"""The paper's tables. Each takes what it needs (results.json as loaded, the sources) and
returns a tabard table. Nothing is computed here beyond ratios and rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Sources,
    hours,
    sig,
)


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
                "Depth (µm)": f"{1000 * row['carburised_depth']:.0f}",
                "Tests": f"{len(tests)}",
                "Creep strain (%)": _span([t["creep_strain"] for t in tests]),
                "Mean crack (µm)": microns(tests, "mean_crack"),
                "Deepest crack (µm)": microns(tests, "deepest_crack"),
                "Line, surface to depth (%)": (
                    f"{row['strain_at_surface']:.2f} to {row['strain_at_carburised_depth']:.2f}"
                ).replace("-", "\u2212"),
            }
        )
    return _table(
        rows,
        "The interrupted and sectioned creep tests at 550 °C [@eatonmckay2022]. Depth: the "
        "carburised depth. Last column: the straight line fitted here to creep strain "
        "against mean crack depth, read at the surface and at the carburised depth, which "
        "@sec:cracking withdraws as a finding.",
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
        "Pairs of tests on the same cast and treatment that were interrupted at the same "
        "creep strain, faster test first: the ratio of their average creep rates, faster "
        "over slower, and of their mean crack depths, slower over faster.",
        "tbl:pairs",
    )


def uniform(results: dict):
    study = results["uniform_layer_damage"]
    rows = [
        {
            "Cast and treatment": row["condition"],
            "Stress at the surface": _span(row["surface_over_mean_strength"], 3),
            "Damage rate at the surface": _span(row["damage_rate_factor"]),
        }
        for row in study["rows"]
    ]
    return _table(
        rows,
        "Stress and damage rate at the surface of the graded layer in the steady state, as "
        "ratios to those of the uniform layer with the mean creep strength, if creep "
        "strength is proportional to hardness. The ranges are over three assumed shapes of "
        "the hardness profile between the published peak and the published depth. The "
        "damage rate is for a ductility that falls with stress to the power "
        f"{sig(study['stress_exponent'], 2)} [@spindler2006].",
        "tbl:uniform",
    )


def service(results: dict):
    rows = []
    for row in results["carburised_in_service"]["rows"]:
        reached = {sig(100 * lag["largest"], 2) for lag in row["lag"].values()}
        assert len(reached) == 1, "the three rates of hardening give one lag"
        rows.append(
            {
                "Mean stress (MPa)": f"{row['load']:.0f}",
                "Strength ratio of the layer": sig(row["strength_ratio"], 3),
                "Final stress of the layer (MPa)": f"{row['layer_steady_stress']:.0f}",
                "Bound on the lag (% strain)": sig(100 * row["lag_bound"], 2),
                "Lag reached in the solver (% strain)": reached.pop(),
            }
        )
    return _table(
        rows,
        "A layer that hardens under load: the amount by which its creep strain ends below "
        "that of the specimen, for three rates of hardening. The layer has the share of the "
        "heavier High Mn treatment and "
        "both parts have the modulus of the cast as received.",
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
        (
            "Earlier development",
            f"CreepLean, github.com/jcakstins/creep-lean, commit `{v['creep_lean']}`",
        ),
        ("Computer algebra", f"SymPy {v['sympy']}"),
        (
            "Differential equation solver",
            f"LSODA through `solve_ivp` of SciPy {v['scipy']}, with NumPy {v['numpy']} and "
            f"Python {v['python']}",
        ),
        ("Finite-element solver", "None. No finite-element analysis is used in this paper"),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
