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


def symbols(n):
    rows = [
        ("$sigma_i$, $c_i$", "Stress of slice $i$ and its creep strain since loading"),
        ("$E_i$, $phi_i$", "Young's modulus and area fraction of slice $i$"),
        ("$f_i$", "Creep law of slice $i$, the creep strain rate as a function of stress"),
        ("$m_i$", "Strain of slice $i$ at the start other than elastic and creep strain"),
        ("$P$, $epsilon$", "Mean stress on the section, total strain common to all slices"),
        ("$t$, $D^+$", "Time since loading, right derivative in time"),
        (
            "$sigma_i^*$, $dot(epsilon)^*$",
            "Steady-state stress of slice $i$ and common creep rate in the steady state",
        ),
        ("$A_i$, $n$", "Coefficient of slice $i$ and common exponent of Norton creep"),
        ("$kappa_i$", "Creep strength of slice $i$, $A_i^(-1\\/n)$"),
        (
            '$q_i$, $q_"max"$, $q_"min"$',
            "Elastic over-strain of slice $i$ at the start of the dwell, and the largest and the "
            "smallest of all slices, @eq:part2",
        ),
        ("$a$", "Spread of the elastic over-strains, @eq:part2"),
        (
            "$E$, $E_L$",
            "Modulus of the bulk, modulus of the carburised layer if it differs, @sec:service",
        ),
        (
            "$phi$, $rho$",
            "Area fraction of the layer, and creep strength of the fully formed layer divided by "
            "that of the bulk, @eq:lag",
        ),
        (
            "$sigma_L$, $c_L$, $sigma_L^*$",
            "Stress and creep strain of a layer formed under load, and its final steady-state "
            f"stress, {n.name('service')}",
        ),
        (
            "$sigma_S$, $c_S$",
            f"Stress and creep strain of a pre-carburised layer, {n.name('service')}",
        ),
        ("$t_1$, $t_2$", "Instants of equal section strain in the two sequences, @eq:kinds"),
        (
            "$C$, $n_1$, $m_1$",
            "Coefficient of the ductility $C dot(epsilon)^(n_1) sigma^(-m_1)$, and its exponents "
            "of strain rate and stress, @sec:uniform",
        ),
        ("$dot(D)_i$", "Damage rate of slice $i$ in the steady state, @eq:smde"),
        (
            "$overline(kappa)$, $sigma_U^*$, $dot(D)_U$",
            "Creep strength, steady-state stress and damage rate of the uniform layer, @eq:smde",
        ),
        ("$nu$", f"Poisson's ratio, {n.name('thin-layer')}"),
    ]
    return _table(
        [{"Symbol": symbol, "Meaning": meaning} for symbol, meaning in rows],
        "Nomenclature.",
        "tbl:symbols",
    )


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
