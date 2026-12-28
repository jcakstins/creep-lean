"""The paper's tables. Nothing is computed here beyond ratios and rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import Sources, sig

from facts import BEFORE, FORMED, STRAIGHT, UNDER, Facts, thousands, whole
from part7 import carburised as c


def _table(rows: list[tuple], names: tuple[str, ...], caption: str, label: str):
    return tb.table(
        [dict(zip(names, row, strict=True)) for row in rows],
        caption=caption,
        label=label,
        markdown=True,
    )


def symbols(n):
    rows = [
        ("$sigma$, $epsilon$", "Stress, total strain"),
        (
            "$c$, $p$, $m$",
            "Inelastic strain, plastic strain and strain that arises without stress; in "
            "@fig:section $p$ is the internal pressure",
        ),
        ("$S$, $E$, $E'$", "Compliance, elastic modulus and modulus after its growth"),
        ("$X$, $H$", "Back stress and hardening modulus, @eq:back"),
        (
            "$f$, $f_B$, $f_0$",
            "Formation strain, @eq:formation; with a subscript the creep law of the bulk or of the "
            "core",
        ),
        ("$t$, $T$", "Time, end of the period considered"),
        ("$sigma : epsilon$", "Double contraction, the sum of the products of the components"),
        ("$Omega$, $V$, $Q$", "Body, volume and load, @eq:weak"),
        (
            "$u$, $v$, $epsilon(v)$",
            "Displacement, admissible displacement or difference of two displacements, strain of "
            "$v$",
        ),
        ("$hat(sigma)$, $hat(u)$, $hat(r)$", "A hat denotes the second or the trial solution"),
        (
            "$r$, $a$, $d$",
            "Inelastic strain rate, plastic strain rate, difference of the inelastic strain rates "
            "of two solutions; in @fig:problem $d(t)$ is the depth of the layer",
        ),
        (
            "$x$, $y$",
            "Relative time and relative stress of the layer, @eq:thin; in @sec:bounds $x$ is the "
            "difference of two stresses and $y$ a creep rate, in @fig:forms $x$ is a strain",
        ),
        (
            "$P$, $k$",
            "Mean stress of the section; in @sec:bounds a fixed load and its factor",
        ),
        (
            "$cal(W)_t$, $cal(H)_0$",
            f"Energy of a stress field, @eq:energy, and of the back stress, {n.name('damage')}",
        ),
        (
            "$macron(c)$, $delta$, $w$, $D_w$",
            "Equivalent creep strain, creep ductility, weight and mean creep damage, @eq:damage",
        ),
        (
            "$cal(M)$, $Gamma_k$, $z$",
            f"Scatter band, gap, @eq:gap, and contribution of the plastic flow, {n.name('damage')}",
        ),
        (
            "$R_min$, $R_max$, $delta_min$",
            "Limits of the yield stress, lower limit of the ductility",
        ),
        ("$sigma_0$, $epsilon_0$", "Stress and strain immediately after load application"),
        ("$phi$, $phi_j$", "Area fraction of the layer and of fibre $j$"),
        (
            "$sigma_L$, $E_L$, $r_L$, $c_L$",
            "Stress, modulus, inelastic strain rate and inelastic strain of the layer; with the "
            f"subscript $B$ those of the bulk; a prime denotes the second section of "
            f"{n.name('before')}",
        ),
        ("$K$", "Compliance of the layer and the bulk in combination, @eq:layer-stress"),
        (
            "$s$",
            f"Upper limit of the stress of the layer, {n.name('stress')}; in @eq:gap a stress of "
            "the band",
        ),
        (
            '$c_"plain"$, $c_"face"$',
            "Creep strain of the uncarburised section, @eq:thin, and of the surface fibre, "
            "@sec:inwards",
        ),
        (
            "$A$, $n$, $s_c$",
            "Coefficient and exponent of the creep law $A sigma^n$ of the bulk, factor by which "
            "the creep rate of the layer is lower",
        ),
        (
            '$t_"red"$, $sigma_f$',
            "Redistribution time, @eq:redistribution, and stress at the flank of the tube after "
            "pressurisation, @sec:tube",
        ),
        ('$sigma_"res"$', "Residual stress of the layer after unloading, @eq:left"),
    ]
    return _table(rows, ("Symbol", "Meaning"), "Nomenclature.", "tbl:symbols")


def properties():
    rows = [
        (
            "Elastic modulus $E$ (GPa)",
            f"{c.BULK_MODULUS / 1e3:.0f}",
            f"{c.LAYER_MODULUS / 1e3:.0f}",
            "Rate form, @eq:rate",
        ),
        (
            "Yield stress (MPa)",
            f"{c.BULK_YIELD:.0f}",
            f"{c.LAYER_YIELD:.0f}",
            "Current value in the flow rule",
        ),
        (
            "Relative creep rate at equal stress",
            "1",
            f"1\\/{c.LAYER_SLOWER:.0f}",
            "Geometric interpolation",
        ),
        (
            "Creep ductility (%)",
            f"{100 * c.BULK_DUCTILITY:.1f}",
            f"{100 * c.LAYER_DUCTILITY:.2f}",
            "Current value in the damage rate",
        ),
    ]
    size, power = f"{c.homogeneous_rate(1.0):.3e}".split("e")
    return _table(
        rows,
        ("Property", "Bulk", "Layer", "Treatment of the change"),
        "Material properties of Type 316H steel at 550 °C before and after carburisation, taken "
        "from [@cakstins2020]. The creep rate of the bulk is $A sigma^n$ with $n = "
        f"{c.EXPONENT}$ and $A = {size} dot 10^({int(power)})$ per hour for $sigma$ in MPa.",
        "tbl:properties",
    )


def _damage(value: float) -> str:
    return sig(value, 2)


def bars(f: Facts):
    rows = [
        (
            thousands(row["hardening"]),
            f"{row['creeps more by, %']:.2f}",
            f"{row['bound for a metal that only creeps, %']:.2f}",
            f"{row['still to flow, %']:.2f}",
        )
        for row in f.results["bars above yield"]
    ]
    return _table(
        rows,
        (
            "Hardening (MPa)",
            "Excess creep strain (%)",
            "Bound without plastic flow of the bulk (%)",
            "Contribution of plastic flow (%)",
        ),
        "Excess creep strain of a pre-carburised layer over that of a layer formed immediately "
        "after load application, after 250 000 hours in a bar under "
        f"{f.results['bars above yield'][0]['tension']:.0f} MPa. The bound is the sum of the last "
        "two columns. The hardening is the increase of the yield stress of the bulk per unit of "
        "plastic strain. No hardening data were available, and the values are assumed.",
        "tbl:bars",
    )


def _support(row: dict) -> str:
    return "straight" if row["support"] == STRAIGHT else "free to bend"


def walls(f: Facts):
    rows = []
    for row in f.results["walls"]:
        under = f.face(row["tension"], row["support"], FORMED)
        before = f.face(row["tension"], row["support"], 0.0)
        rows.append(
            (
                f"{row['tension']:.0f}",
                _support(row),
                sig(row["plain"]["over the elastic strain"], 2),
                _damage(row["plain"]["damage with the least ductility"]),
                _damage(before["damage"]),
                _damage(under["damage"]),
                _damage(row["total form"]["damage"]),
                whole(before["stress of the face without load"]),
                whole(under["stress of the face without load"]),
            )
        )
    return _table(
        rows,
        (
            "Stress (MPa)",
            "Wall",
            "x",
            "Homogeneous assessment",
            "Pre-carburised",
            "Formed under load",
            "Formed under load, total form",
            "Residual, pre-carburised",
            "Residual, formed under load",
        ),
        "Creep damage at the surface of a flat wall of 3 mm with a layer of 0.25 mm after 250 000 "
        "hours under the given mean stress, for a wall that remains straight or is free to bend. "
        "$x$ is the creep strain of the uncarburised wall divided by its elastic strain. The "
        "homogeneous assessment divides that creep strain by the ductility of the layer. The "
        f"formation time of the layer is {thousands(FORMED)} hours. The last two columns give the "
        "residual stress at the surface after unloading, in MPa.",
        "tbl:walls",
    )


NAMES = {
    "nothing": "None",
    "ductility": "Creep ductility",
    "modulus": "Elastic modulus",
    "yield stress": "Yield stress",
    "creep rate": "Creep rate",
    "all four": "All four",
}


def one_at_a_time(f: Facts):
    wall, tube = f.results["one property at a time"], f.tube["properties"]
    rows = [
        (
            NAMES[name],
            _damage(wall[name][BEFORE]["damage"]),
            _damage(wall[name][UNDER]["damage"]),
            _damage(
                f.tube_course(FORMED)["damage"] if name == "all four" else tube[name]["damage"]
            ),
        )
        for name in NAMES
    ]
    return _table(
        rows,
        (
            "Property changed",
            "Wall, pre-carburised",
            "Wall, formed under load",
            "Tube, formed under load",
        ),
        "Creep damage of the layer after 250 000 hours for a change of individual properties. "
        "The wall is constrained to remain straight under 120 MPa, which is below its yield "
        f"stress. The tube is that of @sec:tube. The formation time is {thousands(FORMED)} "
        "hours.",
        "tbl:one-at-a-time",
    )


def bounds(f: Facts):
    rows = [
        (
            f"Wall, {row['tension']:.0f} MPa, {_support(row)}",
            "Pre-carburised" if not row["formed"] else "Formed under load",
            _damage(row["middle run"]),
            _damage(row["worst material found"]),
            _damage(row["bound"]),
        )
        for row in f.results["known course"]
    ]
    rows += [
        (
            "Tube, flank",
            "Pre-carburised" if not row["formed"] else "Formed under load",
            _damage(row["middle run"]),
            _damage(row["worst material found"]),
            _damage(row["bound"]),
        )
        for row in f.tube["bounds"]
    ]
    return _table(
        rows,
        ("Component", "Layer", "Reference creep rates", "Largest found", "Proved bound"),
        "Creep damage of the layer after 250 000 hours for creep rates that are uncertain by a "
        f"factor of {c.SCATTER:.0f} for the bulk and of {c.OPEN:.0f} for the fully formed layer. "
        "The damage of every material within these bands does not exceed the bound.",
        "tbl:bounds",
    )


def every_course(f: Facts):
    rows = [
        (
            f"{row['tension']:.0f} MPa, {_support(row)}",
            _damage(row["plain and fast, least ductility"]) if row["support"] == STRAIGHT else "–",
            _damage(row["bound"]),
        )
        for row in f.results["any course"]
    ]
    return _table(
        rows,
        ("Wall", "Bound for steady tension", "Bound from a steady trial field"),
        "Bounds on the damage at the surface after 250 000 hours that are independent of the "
        "kinetics of layer formation. The first is proved for a layer whose properties change "
        "simultaneously over its depth in a wall that remains straight, the second for arbitrary "
        "kinetics.",
        "tbl:every-course",
    )


def use(n, f: Facts):
    rows = [
        (
            "Layer formed in service",
            "Homogeneous assessment: creep strain of the uncarburised section divided by the "
            "minimum ductility of the layer",
            "Conservative in a straight section under steady tension for a layer whose "
            "properties change simultaneously over its depth, if the moduli do not decrease, the "
            "creep rate of the layer does not exceed that of the bulk at equal stress, and the "
            "creep rate of the bulk "
            f"depends on its stress alone and does not decrease with it ({n.name('usual')})",
        ),
        (
            "Layer formed in service, complex geometry or loading",
            "Finite element analysis with the rate form or the total form",
            "The rate form is appropriate if new stiffness forms free of stress. In the present "
            "analyses the total form gave higher damage",
        ),
        (
            "Layer formed in service, unknown kinetics or creep rate",
            f"{n.name('damage')} if only the creep rate is uncertain. {n.name('every-course')} "
            "if the kinetics are also unknown and the load, the thermal strains and the "
            "swelling are steady",
            "Proved for every creep rate in the band and, in the second case, for arbitrary "
            "kinetics. The bounds exceed the largest damage found by a factor of "
            f"{sig(min(f.excess), 2)} to {sig(max(f.excess), 2)} for the walls and "
            f"{sig(f.tube_excess(FORMED), 2)} for the tube",
        ),
        (
            "Pre-carburised test specimen",
            "Analysis with the layer present before load application",
            "The stress of the layer is at no time lower than that of a layer formed in the "
            "same specimen under the same steady tension, if the properties of the latter change "
            "simultaneously over its depth, its creep rate lies between that of the fully formed "
            "layer and that of the bulk at equal stress, its modulus does not exceed that of the "
            "fully formed layer, the creep rate of the bulk depends on its stress alone, and no "
            f"creep rate decreases with stress ({n.name('before')})",
        ),
        (
            "Load increase above the previous maximum after layer formation",
            "Additional load applied as for a pre-carburised layer",
            "In the absence of yielding of the bulk the stress increment of the layer is $E_L \\/ "
            "(phi E_L + (1 - phi) E_B)$ times the applied increment, and $E_L \\/ E_B$ times for a "
            "thin layer",
        ),
    ]
    return _table(
        rows,
        ("Case", "Recommended analysis", "Status of the result"),
        "Recommendations for assessment.",
        "tbl:use",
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
            "Numerical code",
            f"Written for this work, with NumPy {v['numpy']}, SciPy {v['scipy']} "
            f"[@virtanen2020] and Python {v['python']}",
        ),
        ("Finite element program", "CalculiX 2.21 [@calculix]"),
        ("Repository", repository.url or "Not yet published"),
        ("Commit of the sources", commit),
    ]
    return _table(
        rows,
        ("Item", "Version or location"),
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
