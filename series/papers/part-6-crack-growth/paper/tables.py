"""The paper's tables. Nothing is computed here beyond rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import Sources, hours, sig

from facts import Facts


def _table(rows: list[dict], caption: str, label: str):
    return tb.table(rows, caption=caption, label=label, markdown=True)


def _scientific(value: float) -> str:
    """A number with three digits as a power of ten, for a formula."""
    digits, power = f"{value:.2e}".split("e")
    return f"{digits} times 10^({int(power)})"


def symbols():
    rows = [
        ("$a$, $a_0$", "depth of the crack, and its depth at the start"),
        ("$sigma$, $dot(epsilon)$", "stress and creep rate at the place of the crack, without it"),
        ("$p = sigma dot(epsilon)$", "creep power per unit volume"),
        ("$R(a)$, $R_0$", "driving length: $C^* = p R$, and its elastic value"),
        ("$D$, $q$", "constants of the growth law, @eq:law"),
        ("$epsilon_f (a)$", "creep ductility at the depth $a$"),
        ("$g(a)$", "growth function: the geometry and the material, @eq:growth"),
        ("$Lambda$", "growth load: the history, @eq:load"),
        ("$n$, $Z$", "creep exponent, elastic follow-up factor"),
        ("$E$, $nu$", "elastic modulus, Poisson's ratio"),
        ("$sigma_0$, $T$", "stress at the start of a dwell, and its length"),
        ("$s$, $t_L$", "spacing of equal cracks, depth of the layer"),
        ("$k$, $M$", "how much slower the layer creeps; its stress over the bulk's"),
        ("$K$, $K_(m a t)$, $Y$", "stress intensity factor, toughness, geometry factor"),
        ("$K_r$, $L_r$, $f$", "the two ratios of the failure assessment, and its curve"),
        ("$T_w$, $T^*$", "thickness of the wall, its limit for collapse before fracture"),
        ("$m$", "greatest value of $Y (x) (1 - x) sqrt(x)$ for $x = a \\/ T_w$, @eq:wall"),
        ("$r$, $ell$", "mean radius of a tube, length over which it holds its wall, @eq:held"),
        ("$sigma_y$, $J$", "proof stress of the bulk, toughness as an energy"),
        (
            "$delta$, $V$",
            "length in the depth $a_e$ of @eq:extra, factor on $K$ of the layer's extra stress",
        ),
    ]
    return _table(
        [{"Symbol": symbol, "Meaning": meaning} for symbol, meaning in rows],
        "Symbols.",
        "tbl:symbols",
    )


def inputs(f: Facts):
    ductility, law, creep = f.results["ductility"], f.results["law"], f.dwell["creep_law"]
    young, poisson = f.dwell["youngs_modulus"], f.dwell["poisson_ratio"]
    rows = [
        (
            "Growth law",
            f"$D = {law['coefficient']:g}$, $q = {law['exponent']:g}$ (mm/h, MJ/m²h)",
            "Plane stress [@webster1994]",
        ),
        (
            "Creep exponent",
            f"$n = {f.results['exponent']:g}$",
            "One cast of the tests [@eatonmckay2022]",
        ),
        (
            "How much slower the layer creeps",
            f"$k = {f.layer['slower']}$",
            "One hollow test piece [@chevalier2018]",
        ),
        ("Ductility of the layer", f"{100 * ductility['layer']:.0f} %", "[@cakstins2020]"),
        (
            "Ductility of the bulk",
            f"{100 * ductility['bulk']:.0f} %",
            "As-received Type 316H at 550 °C [@zhou2020]",
        ),
        (
            "Proof stress at 550 °C, fracture only",
            f"bulk {f.results['fracture']['proof_bulk']:.0f} MPa, "
            f"layer {f.results['fracture']['proof_layer']:.0f} MPa",
            "[@eatonmckay2022]",
        ),
        ("Depth of the crack at the start", f"{f.results['first_depth']:g} mm", "Assumed"),
        (
            "Creep law, dwells only",
            f"primary strain ${_scientific(creep['primary'])} "
            f"t^{creep['primary_time_exponent']:.3g} "
            f"sigma^{creep['primary_stress_exponent']:.3g}$, secondary rate "
            f"${_scientific(creep['secondary'])} sigma^{creep['secondary_stress_exponent']:.3g}$ "
            "(MPa, h)",
            "RCC-MR at 550 °C, as tabulated in [@coules2020]; strain hardening",
        ),
        (
            "Modulus, dwells only",
            f"$E = {f.dwell['modulus'] / 1000:.0f}$ GPa",
            f"$3 E_0 \\/ (2 (1 + nu))$ with $E_0 = {young / 1000:.0f}$ GPa, $nu = {poisson:g}$, "
            "round values",
        ),
    ]
    return _table(
        [{"Quantity": name, "Value": value, "Source": source} for name, value, source in rows],
        "Inputs.",
        "tbl:inputs",
    )


def dwells(f: Facts):
    rows = []
    for index, row in enumerate(r for r in f.dwell["rows"] if r["follow_up"] == 1.0):
        other = [r for r in f.dwell["rows"] if r["follow_up"] == 3.0][index]
        rows.append(
            {
                "Dwell (h)": hours(row["hours"]),
                "Z = 1: stress falls to": sig(row["full_relaxed_to"], 2),
                "Z = 1: growth load over bound": sig(f.dwell_over_bound(1.0, "full")[index], 2),
                "Z = 3: stress falls to": sig(other["full_relaxed_to"], 2),
                "Z = 3: growth load over bound": sig(f.dwell_over_bound(3.0, "full")[index], 2),
            }
        )
    return _table(
        rows,
        f"Dwells from {f.dwell['start_stress']:.0f} MPa computed with the creep law of "
        "@tbl:inputs. Stresses are over the start stress. The bound is @eq:anylaw.",
        "tbl:dwells",
    )


def explanations(f: Facts):
    against = f.tests["against_deepest"]
    cases = (
        ("One crack; the layer's ductility throughout", [against["single_uniform_layer"]]),
        ("One crack; layer and bulk ductility", [against["single"]]),
        ("Neighbours; the bulk's ductility throughout", against["crowded_uniform_bulk"]),
        ("**Neighbours; layer and bulk ductility**", against["crowded"]),
        (
            f"The same with a bulk ductility of {sig(100 * f.tests['low_ductility'], 2)} %",
            against["crowded_low_ductility"],
        ),
    )

    def mean(value: float) -> str:
        return f"{value:.1e}" if value > 1e4 else sig(value, 2)

    rows = [
        {
            "What is included": name,
            "Predicted over measured, mean": ", ".join(
                "over 100 000" if c["mean"] > 1e5 else mean(c["mean"]) for c in found
            ),
            "Scatter factor": ", ".join(sig(c["scatter"], 3) for c in found),
        }
        for name, found in cases
    ]
    base = f.tests["baseline_scatter"]
    for name, key in (
        ("*No model:* one depth for all tests", "one_depth"),
        ("*No model:* a multiple of the layer depth", "layer_depth"),
    ):
        rows.append(
            {
                "What is included": name,
                "Predicted over measured, mean": "fitted",
                "Scatter factor": sig(base[key], 3),
            }
        )
    first, second = f.tests["spacings"]
    return _table(
        rows,
        f"Competing explanations against the deepest cracks of the {f.tests['count']} tests. Two "
        f"values are for crack spacings of {sig(first, 2)} and {sig(second, 2)} mm. The mean is "
        "the geometric mean. The scatter factor is the exponential of the standard deviation of "
        "the logarithm of predicted over measured depth.",
        "tbl:explanations",
    )


def toughness(f: Facts):
    end = f.results["fracture"]

    def row(steel: str, state: str, tested: str, limits: dict) -> dict:
        walls = (limits["wall"], limits["wall_along"])
        short, long = (sig(wall, 2) if wall < 100 else "over 100" for wall in walls)
        return {
            "Steel": steel,
            "State": state,
            "Test, °C": tested,
            "J, kJ/m²": f"{limits['j']:.0f}",
            "K, MPa√m": f"{limits['toughness']:.0f}",
            "T*, mm": short,
            "T* long, mm": long,
        }

    rows = [
        row(
            f"{r['material']} [@{r['source']}]",
            r["state"],
            "room" if r["test_temperature"] == 20 else f"{r['test_temperature']}",
            r,
        )
        for r in end["measured"]
    ]
    rows.append(row("*Half of the lowest value*", "*estimate*", "", end["cautious"]))
    return _table(
        rows,
        "Toughness at the start of tearing, as J and as K, and the limit T* of @eq:wall for a tube "
        "of Type 316H at 550 °C with that toughness: for the tabulated crack, and long for a crack "
        "along the whole tube. Aged steel was tested at the temperature at "
        "which it was aged. The crept steel had first been compressed by 8 %.",
        "tbl:toughness",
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
            "Numerical work",
            f"SciPy {v['scipy']} and NumPy {v['numpy']} with Python {v['python']}",
        ),
        (
            "Finite element solver",
            "Written for this paper: plane strain, eight-node elements, power-law creep",
        ),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
