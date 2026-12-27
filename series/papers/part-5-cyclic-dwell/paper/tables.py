"""The paper's tables. Each takes what it needs (the facts, the sources) and returns a tabard
table. Nothing is computed here beyond rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Sources,
    sig,
)

from facts import Facts


def _table(rows: list[dict], caption: str, label: str):
    return tb.table(rows, caption=caption, label=label, markdown=True)


def one_dwell(f: Facts):
    rows = []
    for row in f.results["one_dwell"]["rows"]:
        entry = {"Start stress over the bulk's": sig(row["start_over_bulk"], 3)}
        for ratio in row["ratios"]:
            entry[f"bulk relaxed to {ratio['bulk_relaxed_to']:g}"] = sig(
                ratio["creep_over_bulk"], 2
            )
        crossover = row["bulk_stress_at_rate_crossover"]
        entry["Rates cross when the bulk is at"] = (
            "ahead from the start" if crossover is None else sig(crossover, 2)
        )
        rows.append(entry)
    return _table(
        rows,
        "One strain-controlled dwell. Creep strain of a slice that creeps "
        f"{f.rate_factor:.0f} times more slowly than the bulk, over the creep strain of the "
        "bulk, which starts at its yield stress. The slice has "
        f"{sig(f.stiffness_ratio, 3)} times the modulus of the bulk. Columns are dwell lengths, "
        "named by the "
        "stress the bulk has relaxed to, as a fraction of its yield stress. The last column "
        "is that fraction at the time of @eq:crossover.",
        "tbl:dwell",
    )


def follow_up(f: Facts):
    study = f.results["follow_up"]
    rows = []
    for row in study["rows"]:
        rows.append(
            {
                "Follow-up factor": f"{row['follow_up']:.0f}",
                "Strain range on loading": f"{row['strain_range']:.0f}",
                "Start-of-dwell stress, bulk to surface": ", ".join(
                    sig(v, 2) for v in row["start"]
                ),
                "Creep strain per cycle over the bulk's": ", ".join(
                    sig(v, 2) if v >= 0.005 else "0" for v in row["creep_over_bulk"]
                ),
            }
        )
    return _table(
        rows,
        "A graded layer of "
        f"{100 * study['layer_fraction']:.0f} % of the section on a bulk, after "
        f"{study['cycles']} cycles, without and with structural follow-up. The strain range is "
        "that of the section from its lowest strain to the start of the dwell, in bulk yield "
        "strains. The dwell is as long as the one in which the bulk on its own, at fixed strain, "
        f"relaxes from its yield stress to {f.results['transient']['bulk_relaxed_to']:g} of it. "
        "Six slices with yield stresses "
        f"of {', '.join(sig(v, 2) for v in study['yields'])} times the bulk's. Stresses are "
        "over the bulk yield stress.",
        "tbl:followup",
    )


def stiffness(f: Facts):
    study = f.results["stiffness"]
    rows = []
    for row in study["rows"]:
        entry = {
            "Ratio of the moduli": f"{row['ratio']:.2f}",
            "At most the bulk's up to": f"{f.percent(row['surface_behind_up_to'])} %",
            "At least the bulk's from": f"{f.percent(row['surface_ahead_from'])} %",
        }
        for point in row["at_strain_range"]:
            creep = point["creep_over_bulk"]["0.7"]
            shown = f"{creep:.2f}" if creep < 1 else sig(creep, 2)
            entry[f"at {point['strain_range']:.0f}"] = shown
        rows.append(entry)
    return _table(
        rows,
        "The surface of the layer for four ratios of the moduli, with the same yield stress and "
        "creep rate. The two strain ranges are those of @eq:ranges, for the proof stress and "
        "modulus of [@eatonmckay2022], rounded to the nearest 0.01 %. The last columns are the "
        "creep strain per cycle over the bulk's in the steady cycle, at strain ranges of 3, 4 "
        "and 6 bulk yield strains, for a dwell in which the bulk relaxes to 0.7 of its yield "
        "stress. The first row is a layer with the modulus of the bulk, the third has the ratio "
        "of the author's thesis, and the second and the fourth are the ends of its range "
        "[@cakstins2020].",
        "tbl:stiffness",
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
            f"Radau through `solve_ivp` of SciPy {v['scipy']}, with NumPy {v['numpy']} and "
            f"Python {v['python']}",
        ),
        ("Finite-element solver", "None"),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
