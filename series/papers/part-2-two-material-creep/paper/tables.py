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
        ("Carburised depth", f"{depths} µm for the two treatments"),
        ("Peak hardness of the layer over bulk hardness", hardness),
        (
            "0.2 % proof stress of the carburised specimens",
            f"{deep['measured'][0]:.0f} to {deep['measured'][1]:.0f} MPa after the heavier "
            f"treatment; a tensile ratio of {sig(deep['tensile_ratio'], 2)} ({low} to {high})",
        ),
    ]
    return _table(
        [{"Quantity at 550 °C": name, "Published value": value} for name, value in rows],
        "Values used, all from the published tests on the High Mn cast [@eatonmckay2022]. The "
        "tensile ratio in the last row is this paper's reading of the specimens' proof stress: "
        "$1 + (Y_s \\/ Y - 1) \\/ phi_2$ with $Y_s$ the proof stress of the specimen and $Y$ that "
        "of the metal as received, assuming that the bulk carries $Y$ when the specimen is at "
        "its proof stress. The creep strength, the "
        "tensile curve and the modulus of the layer are not among the published values and "
        "are varied.",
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
            continue  # a lower ratio from an earlier source: stored, not quoted
        time_ratio = row["time_to_cracking_strain_over_steady"]
        rows.append(
            {
                "Tensile ratio": sig(row["tensile_ratio"]),
                "Creep strength ratio": sig(row["strength_ratio"]),
                "Layer stress, start (MPa)": f"{row['start_stresses'][1]:.0f}",
                "Layer stress, steady (MPa)": f"{row['steady_stresses'][1]:.0f}",
                "Allowance with its sign (%)": f"{100 * row['layer_over_strain']:.2f}".replace(
                    "-", "\u2212"
                ),
                "Thin-layer estimate (%)": f"{100 * row['thin_layer_estimate']:.2f}".replace(
                    "-", "\u2212"
                ),
                "Time constant (h)": hours(float(sig(row["time_constant"], 2))),
                f"Time to {cracking} in the layer": f"{time_ratio:.2f}",
            }
        )
    return _table(
        rows,
        f"Plastic loading of the {100 * share:.1f} % layer to {load:.0f} MPa, from the solver. "
        "The allowance has the sign of @eq:thin: positive when the layer starts above its "
        "steady-state stress and sheds. The thin-layer estimate is "
        "@eq:thin. The last column "
        f"is the time for the layer's creep strain to reach {cracking}, as a ratio to the "
        "steady-state estimate.",
        "tbl:plastic",
    )


def published(results: dict):
    rows = [
        {
            "Layer depth (mm)": f"{row['carburised_depth']:g}",
            "Layer share (%)": f"{100 * row['layer_share']:.1f}",
            "Stress (MPa)": f"{row['stress']:.0f}",
            "Measured reduction": sig(row["measured_reduction"]),
            "Creep strength ratio implied": sig(row["strength_ratio_needed"]),
            "Layer stress implied (MPa)": f"{float(sig(row['layer_stress_needed'])):.0f}",
        }
        for row in results["published_tests"]["rows"]
    ]
    return _table(
        rows,
        "Published minimum creep rates of pre-carburised specimens [@eatonmckay2022] as a "
        "reduction on the fitted rate of the same cast as received, and the creep strength "
        "ratio and steady-state layer stress that a uniform layer of the published depth "
        "would need to give each. The deeper layer is from 3000 hours at 600 °C, the shallow "
        "one from 8000 hours at 550 °C.",
        "tbl:published",
    )


def prior(n: Numbered):
    """The energy theorems of Boyle and Spence (1983) beside the bounds of this paper."""
    here = f"Theorems {n.number('strain-bound')} and {n.number('many-bars')}"
    rows = [
        (
            "Structure",
            "Any body under constant loads",
            "Bars in parallel with one total strain",
        ),
        (
            "What is bounded",
            "Result 1: the elastic energy of $sigma - sigma^*$. Result 2: the work of the "
            "extra deflection, here $P Delta epsilon$",
            "The creep strain of each bar, the total strain and the stress of each bar",
        ),
        (
            "At what time",
            "Result 1, and the lower bound of Result 2: every instant. The upper bound of "
            "Result 2: the limit of long time",
            "Every instant",
        ),
        (
            "Creep law",
            "Result 1: monotone in stress, which for a bar is the class used here. Result 2: "
            "a power law with one exponent; its coefficient may vary over the body "
            "(their Section 8.3)",
            "Non-decreasing in stress; no power law",
        ),
        (
            "Start of the dwell",
            "Elastic. With a thermal strain that is constant in time, which has the form of "
            "a mismatch strain, Result 1 is kept, the upper bound of Result 2 gains a term "
            "and its lower bound loses its sign (their Section 8.3)",
            "Any: elastic, plastic, or with a residual mismatch",
        ),
        (
            "Norm",
            "Energy, a weighted mean square over the body. For one slice of share $phi_i$ it "
            "gives a stress bound that grows as $phi_i^(-1\\/2)$ when a layer is cut into ever "
            f"thinner slices ({n.name('energy')}). For a layer of one bar on a bulk it gives "
            "$E_2 abs(q_2)$",
            "Maximum over the bars. No factor $1 \\/ phi_i$ appears: the constant stays the same "
            "when a bar is cut into thinner slices, and it is $Z E_2 abs(q_2)$ for the stress "
            "of a layer of one bar",
        ),
        (
            "Extra total strain, Norton creep, elastic start, tensile load",
            "$Delta epsilon(t) >= 0$ at every instant; in the limit "
            "$S <= Delta epsilon <= (n + 2) S$",
            '$-q_"max" <= Delta epsilon(t) <= -q_"min"$ at every instant',
        ),
    ]
    return _table(
        [
            {"": aspect, "Boyle and Spence, Results 1 and 2": theirs, here: ours}
            for aspect, theirs, ours in rows
        ],
        "The energy theorems of Boyle and Spence [@boylespence1983, Sections 8.1 to 8.3] "
        "beside the bounds of this paper, for the bars of @eq:bars. The symbols are those of "
        "the text. The middle column is this paper's reading of the book.",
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
