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


def symbols(n):
    rows = [
        ("$t$", "Time from the start of the dwell"),
        ("$epsilon$, $epsilon^p$", "Total strain of the section, plastic strain of a slice"),
        (
            "$phi_i$, $E_i$, $sigma_i$, $epsilon^c_i$",
            "Area fraction, modulus, stress and creep strain of slice $i$",
        ),
        ("$phi$", "Area fraction of a layer, @sec:layer"),
        (
            "$S$, $S_0$, $overline(E)$",
            "Mean stress, mean stress at the start of the dwell and mean modulus of the section",
        ),
        (
            "$overline(epsilon)^c$",
            "Mean creep strain of the section, weighted by area and modulus, @eq:excess",
        ),
        (
            "$f_i$, $overline(f)$",
            "Creep rate of slice $i$, mean creep rate of the section, @eq:rate",
        ),
        (
            "$Z$, $Z_i$",
            f"Elastic follow-up factor, @eq:follow, and that of slice $i$, {n.name('slice-rate')}",
        ),
        (
            "$L$, $a$",
            "Length and area of the section, @eq:follow; $L$ also denotes a slice of the layer",
        ),
        (
            "$C$, $c$",
            "Higher and lower of $m$ and $k^(1 \\/ n)$, @eq:ranges; in @eq:follow $C$ is the "
            "compliance of the structure",
        ),
        (
            "$Delta epsilon$, $R$",
            "Strain range, elastic stress range of a slice, $R = E Delta epsilon$",
        ),
        ("$E$", "Modulus of a slice; in @eq:crossover that of the bulk"),
        ("$sigma_y$", "Yield stress of a slice"),
        ("$sigma_(y B)$, $epsilon_(y B)$", "Yield stress and yield strain of the bulk"),
        (
            "$sigma_0$, $rho$, $sigma_0^+$",
            "Start-of-dwell stress, stress drop in the dwell and start-of-dwell stress of the next "
            "cycle, @eq:map",
        ),
        ("$sigma_0^oo$", "Steady start-of-dwell stress, @eq:steady"),
        (
            "$sigma_L$, $E_L$, $f_L$",
            "Stress, modulus and creep law of a slice of the layer; with the subscript $B$ those "
            "of the bulk",
        ),
        ("$sigma_(0 L)$, $sigma_(0 B)$", "Start-of-dwell stresses of the slice and of the bulk"),
        ("$A$, $n$", "Coefficient and exponent of Norton's law $A sigma^n$ of the bulk"),
        (
            "$m$, $k$",
            "Modulus of the slice over that of the bulk; creep rate of the bulk over that of the "
            "slice at equal stress",
        ),
        (
            "$s$",
            "In @sec:introduction yield stress of the slice over that of the bulk; in @sec:compare "
            "a stress",
        ),
        ("$q$", f"Factor on the stress of the bulk, {n.name('more')}"),
        ("$t_r$", "Crossover time of the creep rates, @eq:crossover"),
        ("$Delta epsilon_1$, $Delta epsilon_2$", "Limiting strain ranges, @eq:ranges"),
        (
            "$h$",
            f"Ratio of the yield stresses and of the creep strengths, {n.name('scaled')}; in "
            "@eq:hardening saturated strength",
        ),
        (
            "$theta$, $g$, $alpha$",
            "Constants and back stress of the hardening law, @eq:hardening",
        ),
    ]
    return _table(
        [{"Symbol": symbol, "Meaning": meaning} for symbol, meaning in rows],
        "Nomenclature.",
        "tbl:symbols",
    )


def one_dwell(f: Facts):
    rows = []
    for row in f.results["one_dwell"]["rows"]:
        entry = {"Initial stress ratio": sig(row["start_over_bulk"], 3)}
        for ratio in row["ratios"]:
            entry[f"Bulk relaxed to {ratio['bulk_relaxed_to']:g}"] = sig(
                ratio["creep_over_bulk"], 2
            )
        crossover = row["bulk_stress_at_rate_crossover"]
        entry["Bulk stress at crossover"] = "none" if crossover is None else sig(crossover, 2)
        rows.append(entry)
    return _table(
        rows,
        "Creep strain of a slice in one strain-controlled dwell relative to that of the bulk, "
        "which starts at its yield stress. The creep rate of the slice is lower than that of the "
        f"bulk by a factor of {f.rate_factor:.0f} at equal stress, and its modulus is "
        f"{sig(f.stiffness_ratio, 3)} times that of the bulk. The initial stress ratio is the "
        "start-of-dwell stress of the slice divided by that of the bulk. The next columns are "
        "dwell lengths, defined by the stress to which the bulk has relaxed as a fraction of its "
        "yield stress. The last column is that fraction at the time of @eq:crossover. There is "
        "none if the creep rate of the slice is higher from the start of the dwell.",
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
                "Relative creep strain per cycle, bulk to surface": ", ".join(
                    sig(v, 2) if v >= 0.005 else "0" for v in row["creep_over_bulk"]
                ),
            }
        )
    return _table(
        rows,
        "Start-of-dwell stress and creep strain of the slices of a section with a graded layer of "
        f"{100 * study['layer_fraction']:.0f} % of its area after "
        f"{study['cycles']} cycles, without and with elastic follow-up. The strain range is "
        "that of the section from its lowest strain to the start of the dwell, in bulk yield "
        "strains. The duration of the dwell is that in which the homogeneous bulk at constant "
        "strain relaxes from its yield stress to "
        f"{f.results['transient']['bulk_relaxed_to']:g} of it. The six slices have yield stresses "
        f"of {', '.join(sig(v, 2) for v in study['yields'])} times that of the bulk. Stresses are "
        "divided by the yield stress of the bulk, and creep strains by that of the bulk.",
        "tbl:followup",
    )


def stiffness(f: Facts):
    study = f.results["stiffness"]
    rows = []
    for row in study["rows"]:
        entry = {
            "Modulus ratio": f"{row['ratio']:.2f}",
            "First limiting strain range": f"{f.percent(row['surface_behind_up_to'])} %",
            "Second limiting strain range": f"{f.percent(row['surface_ahead_from'])} %",
        }
        for point in row["at_strain_range"]:
            creep = point["creep_over_bulk"]["0.7"]
            shown = f"{creep:.2f}" if creep < 1 else sig(creep, 2)
            entry[f"Range {point['strain_range']:.0f}"] = shown
        rows.append(entry)
    return _table(
        rows,
        "Limiting strain ranges and relative creep strain of the surface of the layer under strain "
        "control for four ratios of the moduli of layer and bulk, with the same yield stress and "
        "creep rate. The creep strain per steady cycle is at most that of the bulk up to the first "
        "limiting strain range and at least that of the bulk from the second. Both are those of "
        "@eq:ranges, for the proof stress and modulus of [@eatonmckay2022], rounded to the "
        "nearest 0.01 %. "
        "The last columns are the creep strain per steady cycle divided by "
        "that of the bulk, at strain ranges of 3, 4 and 6 bulk yield strains, for a dwell in which "
        "the bulk relaxes to 0.7 of its yield stress. The first row is a layer with the modulus of "
        "the bulk, the third has the ratio of [@cakstins2020], and the second and the fourth are "
        "the ends of the range given there.",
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
        ("Finite element solver", "None"),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
