"""The paper's tables. Nothing is computed here beyond rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import Sources, hours, sig

from facts import Facts, no_less


def _table(rows: list[dict], caption: str, label: str):
    return tb.table(rows, caption=caption, label=label, markdown=True)


def _scientific(value: float) -> str:
    """A number with three digits as a power of ten, for a formula."""
    digits, power = f"{value:.2e}".split("e")
    return f"{digits} times 10^({int(power)})"


def symbols():
    rows = [
        ("$a$, $a_0$", "depth of the crack, and its initial depth"),
        ("$sigma$, $dot(epsilon)$", "stress and creep rate of the uncracked body at the crack"),
        ("$p = sigma dot(epsilon)$", "creep power per unit volume"),
        ("$R(a)$, $R_0$", "driving length, $C^* = p R$, and its elastic value"),
        ("$D$, $q$", "constants of the growth law, @eq:law"),
        ("$epsilon_f (a)$", "creep ductility at the depth $a$"),
        ("$g(a)$", "growth function (geometry and material), @eq:growth"),
        ("$Lambda$", "growth load (load history), @eq:load"),
        ("$n$, $Z$", "creep exponent, elastic follow-up factor"),
        ("$E$, $nu$", "elastic modulus, Poisson's ratio"),
        ("$sigma_0$, $T$", "initial stress and duration of a dwell"),
        ("$s$, $t_L$", "spacing of equal cracks, depth of the layer"),
        (
            "$k$, $M$",
            "creep rate of the bulk over that of the layer at equal stress; stress of the layer "
            "over that of the bulk",
        ),
        ("$K$, $K_(m a t)$, $Y$", "stress intensity factor, toughness, geometry factor"),
        ("$K_r$, $L_r$, $f$", "ratios of the failure assessment, and assessment curve"),
        ("$T_w$, $T^*$", "thickness of the wall, and its limit for collapse before fracture"),
        ("$m$", "greatest value of $Y (x) (1 - x) sqrt(x)$ for $x = a \\/ T_w$, @eq:wall"),
        ("$r$, $ell$", "mean radius of a tube, length for the restraint of its wall, @eq:held"),
        ("$sigma_y$, $J$", "proof stress of the bulk, toughness expressed as energy"),
        (
            "$delta$, $V$",
            "length in the depth $a_e$ of @eq:extra, factor on the $K$ of the additional stress of "
            "the layer",
        ),
        (
            "$t$, $epsilon^c$, $epsilon^e$",
            "time, creep strain since loading, elastic strain, @eq:joined",
        ),
        (
            "$C^*$, $C(t)$",
            "crack-tip parameter in steady-state creep, @eq:cstar, and in the transient, "
            "@eq:transient",
        ),
        (
            "$overline(epsilon)_f$, $epsilon_(f L)$",
            "mean ductility over a range of depth, @eq:ductility, and ductility of the layer",
        ),
        (
            "$P$, $P_L$, $M_y$",
            "load and limit load, @eq:diagram; proof stress of the layer over that of the bulk, "
            "@eq:lr",
        ),
        (
            "$Delta sigma$, $a_e$",
            "additional stress of the layer, and depth of a crack that accounts for it, @eq:extra",
        ),
        ("$K_a$, $f_d$", "arrest toughness and dynamic factor, @sec:strong"),
        (
            "$x$",
            "depth; in @eq:joined a function of the creep strain, in @eq:master the stress at the "
            "end of a dwell over $sigma_0$, in @eq:wall the relative depth $a \\/ T_w$",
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
    fracture = f.results["fracture"]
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
            "Creep rate of the bulk over that of the layer, at equal stress",
            f"$k = {f.layer['slower']}$",
            "One hollow specimen [@chevalier2018]",
        ),
        ("Ductility of the layer", f"{100 * ductility['layer']:.0f} %", "[@cakstins2020]"),
        (
            "Ductility of the bulk",
            f"{100 * ductility['bulk']:.0f} %",
            "As-received Type 316H at 550 °C [@zhou2020]",
        ),
        (
            "Proof stress at 550 °C, for fracture only",
            f"bulk {fracture['proof_bulk']:.0f} MPa, layer {fracture['proof_layer']:.0f} MPa",
            "[@eatonmckay2022]",
        ),
        (
            "Young's modulus and Poisson's ratio, for fracture only",
            f"{fracture['modulus_gpa']:.0f} GPa, {poisson:g}",
            "Modulus of the as-received steel [@eatonmckay2022]; Poisson's ratio assumed",
        ),
        ("Initial depth of the crack", f"{f.results['first_depth']:g} mm", "Assumed"),
        (
            "Creep law, for dwells only",
            f"primary strain ${_scientific(creep['primary'])} "
            f"t^{creep['primary_time_exponent']:.3g} "
            f"sigma^{creep['primary_stress_exponent']:.3g}$, secondary rate "
            f"${_scientific(creep['secondary'])} sigma^{creep['secondary_stress_exponent']:.3g}$ "
            "(MPa, h)",
            "RCC-MR at 550 °C, as tabulated in [@coules2020]; strain hardening",
        ),
        (
            "Modulus, for dwells only",
            f"$E = {f.dwell['modulus'] / 1000:.0f}$ GPa",
            f"$3 E_0 \\/ (2 (1 + nu))$ with Young's modulus $E_0 = {young / 1000:.0f}$ GPa and "
            f"$nu = {poisson:g}$, rounded values",
        ),
    ]
    return _table(
        [{"Quantity": name, "Value": value, "Source": source} for name, value, source in rows],
        "Input data.",
        "tbl:inputs",
    )


def dwells(f: Facts):
    rows = []
    for index, row in enumerate(r for r in f.dwell["rows"] if r["follow_up"] == 1.0):
        other = [r for r in f.dwell["rows"] if r["follow_up"] == 3.0][index]
        rows.append(
            {
                "Dwell (h)": hours(row["hours"]),
                "Z = 1: relaxed stress": sig(row["full_relaxed_to"], 2),
                "Z = 1: growth load": sig(f.dwell_over_bound(1.0, "full")[index], 2),
                "Z = 3: relaxed stress": sig(other["full_relaxed_to"], 2),
                "Z = 3: growth load": sig(f.dwell_over_bound(3.0, "full")[index], 2),
            }
        )
    return _table(
        rows,
        f"Results for dwells from {f.dwell['start_stress']:.0f} MPa computed with the creep law of "
        "@tbl:inputs. The stress at the end of the dwell is relative to the initial stress, and "
        "the growth load is relative to the bound of @eq:anylaw.",
        "tbl:dwells",
    )


def explanations(f: Facts):
    against = f.tests["against_deepest"]
    cases = (
        ("Single crack; ductility of the layer throughout", [against["single_uniform_layer"]]),
        ("Single crack; ductilities of layer and bulk", [against["single"]]),
        ("Crack array; ductility of the bulk throughout", against["crowded_uniform_bulk"]),
        ("**Crack array; ductilities of layer and bulk**", against["crowded"]),
        (
            f"As above, with a bulk ductility of {sig(100 * f.tests['low_ductility'], 2)} %",
            against["crowded_low_ductility"],
        ),
    )

    def mean(value: float) -> str:
        return f"{value:.1e}" if value > 1e4 else sig(value, 2)

    rows = [
        {
            "Model": name,
            "Mean ratio": ", ".join(
                "over 100 000" if c["mean"] > 1e5 else mean(c["mean"]) for c in found
            ),
            "Scatter factor": ", ".join(sig(c["scatter"], 3) for c in found),
        }
        for name, found in cases
    ]
    base = f.tests["baseline_scatter"]
    for name, key in (
        ("*Empirical:* a single depth for all tests", "one_depth"),
        ("*Empirical:* a multiple of the layer depth", "layer_depth"),
    ):
        rows.append(
            {
                "Model": name,
                "Mean ratio": "fitted",
                "Scatter factor": sig(base[key], 3),
            }
        )
    first, second = f.tests["spacings"]
    return _table(
        rows,
        f"Comparison of model variants with the deepest cracks of the {f.tests['count']} tests. "
        f"Two values are for crack spacings of {sig(first, 2)} and {sig(second, 2)} mm. The mean "
        "ratio is the geometric mean of predicted over measured depth. The scatter factor is the "
        "exponential of the standard deviation of the logarithm of this ratio.",
        "tbl:explanations",
    )


def toughness(f: Facts):
    end = f.results["fracture"]

    def row(steel: str, state: str, tested: str, limits: dict) -> dict:
        walls = (limits["wall"], limits["wall_along"])
        short, long = (no_less(wall) if wall < 100 else "over 100" for wall in walls)
        return {
            "Steel": steel,
            "State": state,
            "Test, °C": tested,
            "J, kJ/m²": f"{limits['j']:.0f}",
            "K, MPa√m": f"{limits['toughness']:.0f}",
            "T*, mm": short,
            "T* axial, mm": long,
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
        "Toughness at the start of tearing, as J and as K, and the limit T* of @eq:wall for "
        "a tube of Type 316H steel at 550 °C with this toughness, for the tabulated crack and for "
        "an axial crack along the whole tube. The limits are rounded down. K is calculated from J "
        "by @eq:wall with the modulus of @tbl:inputs for fracture. Aged steel was tested at the "
        "ageing temperature. The crept steel had previously been compressed by 8 %.",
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
            "Developed for the present work: plane strain, eight-node elements, power-law creep",
        ),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
