"""The paper's tables. Each takes what it needs (results.json as loaded, the sources) and
returns a tabard table. Nothing is computed here beyond ratios and rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import (
    Sources,
    hours,
    sig,
)

from numbered import Numbered


def _percent(strain: float, digits: int = 2) -> str:
    return sig(100.0 * strain, digits)


def _table(rows: list[dict], caption: str, label: str):
    return tb.table(rows, caption=caption, label=label, markdown=True)


def data(results: dict):
    study = results["published_tests"]
    deep = study["specimen_proof_stress"]
    low, high = (sig(value, 2) for value in deep["tensile_ratio_range"])
    conditions = {row["condition"]: row for row in study["rows"]}
    hardness = " and ".join(sig(row["hardness_ratio"]) for row in conditions.values())
    depths = " and ".join(f"{1000 * row['carburised_depth']:.0f}" for row in conditions.values())
    rows = [
        (
            "Young's modulus, as received",
            f"{study['modulus_as_received'] / 1e3:.0f} GPa",
        ),
        (
            "0.2 % proof stress, as received",
            f"{study['proof_stress_as_received']:.0f} MPa",
        ),
        (
            "Creep rate, as received",
            f"$A sigma^n$ with $n = {sig(study['fitted_exponent'])}$, fitted here to "
            f"{study['as_received_tests']} published rates",
        ),
        ("0.2 % proof stress of the layer", f"{study['layer_proof_stress']:.0f} MPa"),
        (
            "Ratio of the modulus of the layer to that of the bulk",
            f"{sig(results['cases']['modulus_ratio'], 3)} [@cakstins2020]",
        ),
        ("Carburised depth", f"{depths} µm for the two treatments"),
        ("Ratio of the peak hardness of the layer to the bulk hardness", hardness),
        (
            "0.2 % proof stress of the carburised specimens",
            f"{deep['measured'][0]:.0f} to {deep['measured'][1]:.0f} MPa after the heavier "
            f"treatment; a tensile ratio of {sig(deep['tensile_ratio'], 2)} ({low} to {high})",
        ),
    ]
    return _table(
        [{"Quantity at 550 °C": name, "Published value": value} for name, value in rows],
        "Values used, from the published tests on the High Mn cast [@eatonmckay2022] unless "
        "another source is given. The "
        "exponent is fitted, and the tensile ratio in the last row is inferred from the proof "
        "stress of the specimens (text above). The creep strength and the tensile curve of the "
        "layer are not among the published values and are varied.",
        "tbl:data",
    )


def plastic(results: dict):
    study = results["cases"]
    earlier = results["published_tests"]["earlier_value"]["strength_ratio"]
    cracking = f"{100 * study['cracking_strain']:.1f} %"
    share = max(row["layer_share"] for row in study["rows"])
    load = 240.0
    rows = []
    for row in study["rows"]:
        if row["load"] != load or row["layer_share"] != share:
            continue
        if row["strength_ratio"] <= earlier + 1e-9:
            continue  # a lower ratio from another source: stored, not quoted
        time_ratio = row["time_to_cracking_strain_over_steady"]
        rows.append(
            {
                "Tensile ratio": sig(row["tensile_ratio"]),
                "Creep strength ratio": sig(row["strength_ratio"]),
                "Initial layer stress (MPa)": f"{row['start_stresses'][1]:.0f}",
                "Steady-state layer stress (MPa)": f"{row['steady_stresses'][1]:.0f}",
                "Signed allowance (%)": f"{100 * row['layer_over_strain']:.2f}".replace(
                    "-", "\u2212"
                ),
                "Thin-layer estimate (%)": f"{100 * row['thin_layer_estimate']:.2f}".replace(
                    "-", "\u2212"
                ),
                "Time constant (h)": hours(float(sig(row["time_constant"], 2))),
                f"Relative time to {cracking} creep strain": f"{time_ratio:.2f}",
            }
        )
    return _table(
        rows,
        "Computed response after plastic loading to "
        f"{load:.0f} MPa, for a layer of {100 * share:.1f} % of the section with "
        f"{sig(study['modulus_ratio'], 3)} times the "
        "modulus of the bulk. The allowance has the sign of @eq:thin: positive if the initial "
        "stress of the layer exceeds its steady-state stress, so that the layer sheds stress. The "
        "thin-layer estimate is that of @eq:thin. The last column is the time at which the creep "
        "strain of the layer reaches "
        f"{cracking}, divided by the time given by the steady state.",
        "tbl:plastic",
    )


def published(results: dict):
    rows = [
        {
            "Layer depth (mm)": f"{row['carburised_depth']:g}",
            "Layer area fraction (%)": f"{100 * row['layer_share']:.1f}",
            "Stress (MPa)": f"{row['stress']:.0f}",
            "Measured rate reduction factor": sig(row["measured_reduction"]),
            "Inferred creep strength ratio": sig(row["strength_ratio_needed"]),
            "Inferred layer stress (MPa)": f"{float(sig(row['layer_stress_needed'])):.0f}",
        }
        for row in results["published_tests"]["rows"]
    ]
    return _table(
        rows,
        "Reduction of the minimum creep rate of pre-carburised specimens [@eatonmckay2022] "
        "relative to the rate fitted to the as-received condition of the same cast, with the "
        "creep strength ratio and the steady-state layer stress that a uniform layer of the "
        "published depth would require for each. The deeper layer results from 3000 hours at "
        "600 °C, the shallow layer from 8000 hours at 550 °C.",
        "tbl:published",
    )


def prior(n: Numbered):
    """The energy theorems of Boyle and Spence (1983) compared with the present bounds."""
    here = f"Theorems {n.number('strain-bound')} and {n.number('many-bars')}"
    rows = [
        (
            "Structure",
            "Any body under constant loads",
            "Bars in parallel under a constant load, with a common total strain",
        ),
        (
            "Bounded quantity",
            "Result 1: the elastic energy of $sigma - sigma^*$. Result 2: the work of the "
            "additional deflection, here $P Delta epsilon$",
            "The creep strain of each bar, the total strain and the stress of each bar",
        ),
        (
            "Validity in time",
            "Result 1: every instant. Result 2: the limit of long time; at a finite time only "
            "$Delta epsilon(t) >= 0$",
            "Every instant",
        ),
        (
            "Creep law",
            "Result 1: monotone in stress, which for a bar is the class considered here. Result 2: "
            "a power law with a single exponent; its coefficient may vary over the body "
            "(their Section 8.3)",
            "Non-decreasing in stress, with a steady state; no power law required",
        ),
        (
            "Initial state",
            "Elastic. With a thermal strain that is constant in time, which has the form of "
            "a mismatch strain, Result 1 is retained, the upper bound of Result 2 gains a "
            "term and its lower bound loses its sign (their Section 8.3)",
            "Any: elastic, plastic, or with a residual mismatch",
        ),
        (
            "Norm",
            "Energy, a weighted mean square over the body. For one slice of area fraction "
            "$phi_i$ it gives a stress bound that increases as $phi_i^(-1\\/2)$ when a layer is "
            f"divided into ever thinner slices ({n.name('energy')}). For a layer of one bar on a "
            "bulk it gives "
            "$E_2 abs(q_2)$",
            "Maximum over the bars. No factor $1 \\/ phi_i$ appears: the constant is unchanged "
            "when a bar is divided into thinner slices, and it is $Z E_2 abs(q_2)$ for the "
            "stress of a layer of one bar",
        ),
        (
            "Additional total strain (Norton creep, elastic loading, tensile load)",
            "$Delta epsilon(t) >= 0$ at every instant; in the limit of long time "
            "$S <= Delta epsilon <= (n + 2) S$",
            '$-q_"max" <= Delta epsilon(t) <= -q_"min"$ at every instant',
        ),
    ]
    return _table(
        [
            {"": aspect, "Boyle and Spence, Results 1 and 2": theirs, here: ours}
            for aspect, theirs, ours in rows
        ],
        "Comparison of the energy theorems of Boyle and Spence [@boylespence1983, Sections 8.1 "
        "to 8.3] with the present bounds, for the bars of @eq:bars. The symbols are those of the "
        "text. The middle column is an interpretation of the cited sections.",
        "tbl:prior",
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
        (
            "Finite-element solver",
            "None. No finite-element analysis is used in this paper",
        ),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
