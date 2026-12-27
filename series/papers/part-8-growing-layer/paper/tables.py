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


def earlier():
    rows = [
        (
            "I [@cakstins2026]",
            "One stress that relaxes in a dwell",
            "Its comparison of two histories, in the proofs of @sec:layer",
        ),
        (
            "II [@cakstins2026b]",
            "Layer and metal as bars in parallel",
            "The model of @sec:layer",
        ),
        (
            "III [@cakstins2026c]",
            "A layer that hardens under a steady load, with one constant modulus, no yield and one "
            "law for the metal",
            "The question. @sec:layer lets the modulus and the yield stress change too or, with "
            "one constant modulus, the depth",
        ),
        (
            "IV, V, VI [@cakstins2026d; @cakstins2026e; @cakstins2026f]",
            "A cylinder, dwells and cracks, with a layer that is there from the start",
            "What to compare with. Nothing is taken over",
        ),
        (
            "VII [@cakstins2026g]",
            "Bounds for any body and every creep law in a band, with constant moduli",
            "Its bounds, which @sec:bounds extends to a stiffness that grows, and its tube",
        ),
    ]
    return _table(
        rows,
        ("Part", "What it treats", "What is used here"),
        "The earlier parts of the series and what this part takes from them.",
        "tbl:earlier",
    )


def properties():
    rows = [
        (
            "Modulus $E$ (GPa)",
            f"{c.BULK_MODULUS / 1e3:.0f}",
            f"{c.LAYER_MODULUS / 1e3:.0f}",
            "Rate form, @eq:rate",
        ),
        (
            "Yield stress (MPa)",
            f"{c.BULK_YIELD:.0f}",
            f"{c.LAYER_YIELD:.0f}",
            "Acts on the flow of the instant",
        ),
        (
            "Creep rate at one stress",
            "1",
            f"1\\/{c.LAYER_SLOWER:.0f}",
            "Equal factors for equal steps of the change",
        ),
        (
            "Creep ductility (%)",
            f"{100 * c.BULK_DUCTILITY:.1f}",
            f"{100 * c.LAYER_DUCTILITY:.2f}",
            "Divides the creep rate of the instant",
        ),
    ]
    size, power = f"{c.homogeneous_rate(1.0):.3e}".split("e")
    return _table(
        rows,
        ("Property", "Metal", "Layer", "How the change is treated"),
        "Type 316H steel at 550 °C before and after carburisation. All values from the author's "
        f"thesis [@cakstins2020]. The metal creeps at $A sigma^n$ with $n = {c.EXPONENT}$ and "
        f"$A = {size} dot 10^({int(power)})$ per hour for $sigma$ in MPa.",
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
            "Creeps more by (%)",
            "Bound for a metal that only creeps (%)",
            "Added for the plastic flow (%)",
        ),
        "How much more a layer creeps in 250 000 hours if it is there before the load than if it "
        f"forms at once after it, in a bar under {f.results['bars above yield'][0]['tension']:.0f} "
        "MPa. The bound is the sum of the last two columns. The yield stress of the metal rises "
        "by the first column for each unit of plastic strain. The thesis gives no hardening, so "
        "these values are our choice.",
        "tbl:bars",
    )


def walls(f: Facts):
    rows = []
    for row in f.results["walls"]:
        under = f.face(row["tension"], row["support"], FORMED)
        before = f.face(row["tension"], row["support"], 0.0)
        rows.append(
            (
                f"{row['tension']:.0f}",
                "straight" if row["support"] == STRAIGHT else "bends",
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
            "MPa",
            "Wall",
            "x",
            "Usual assessment",
            "Layer before the load",
            "Layer formed under load",
            "The same, total form",
            "Left, before",
            "Left, under load",
        ),
        "The creep damage of the face of a flat wall of 3 mm with a layer of 0.25 mm after 250 "
        "000 hours under this mean stress. The wall stays straight or bends freely. $x$ is the "
        "creep strain of the wall without a layer over its elastic strain. The usual assessment "
        "divides that creep strain by the ductility of the layer. The layer forms in "
        f"{thousands(FORMED)} hours. The last two columns give the stress in MPa that is left at "
        "the face when the load is taken off.",
        "tbl:walls",
    )


def one_at_a_time(f: Facts):
    names = ("nothing", "ductility", "modulus", "yield stress", "creep rate", "all four")
    wall, tube = f.results["one property at a time"], f.tube["properties"]
    rows = [
        (
            name.capitalize(),
            _damage(wall[name][BEFORE]["damage"]),
            _damage(wall[name][UNDER]["damage"]),
            _damage(
                f.tube_course(FORMED)["damage"] if name == "all four" else tube[name]["damage"]
            ),
        )
        for name in names
    ]
    return _table(
        rows,
        (
            "What changes",
            "Wall, layer before the load",
            "Wall, layer formed under load",
            "Tube, layer formed under load",
        ),
        "The creep damage of the layer after 250 000 hours if only one property changes. The wall "
        "is straight and under 120 MPa, which is below its yield stress. The tube is that of "
        f"@sec:tube. The layer forms in {thousands(FORMED)} hours.",
        "tbl:one-at-a-time",
    )


def bounds(f: Facts):
    rows = [
        (
            f"Wall, {row['tension']:.0f} MPa, {row['support']}",
            "Before the load" if not row["formed"] else "Under load",
            _damage(row["middle run"]),
            _damage(row["worst material found"]),
            _damage(row["bound"]),
        )
        for row in f.results["known course"]
    ]
    rows += [
        (
            "Tube, flank",
            "Before the load" if not row["formed"] else "Under load",
            _damage(row["middle run"]),
            _damage(row["worst material found"]),
            _damage(row["bound"]),
        )
        for row in f.tube["bounds"]
    ]
    return _table(
        rows,
        ("Part", "Layer forms", "Usual creep rates", "Worst found", "Proved bound"),
        "The creep damage of the layer after 250 000 hours when the creep rates are open: within a "
        f"factor of {c.SCATTER:.0f} for the metal and of {c.OPEN:.0f} for the finished layer. "
        "The damage of every metal in these bands is at most the bound.",
        "tbl:bounds",
    )


def every_course(f: Facts):
    rows = [
        (
            f"{row['tension']:.0f} MPa, {row['support']}",
            _damage(row["plain and fast, least ductility"]) if row["support"] == STRAIGHT else "–",
            _damage(row["bound"]),
        )
        for row in f.results["any course"]
    ]
    return _table(
        rows,
        ("Wall", "Bound for a layer in tension", "Bound from one steady state"),
        "Bounds on the damage of the face after 250 000 hours that need no knowledge of how fast "
        "the layer forms. The first is proved for a layer that changes all at once over its depth "
        "in a wall that stays straight, the second for every course.",
        "tbl:every-course",
    )


def use(n, f: Facts):
    rows = [
        (
            "Service, and the layer forms in service",
            "The creep strain of the plain metal over the least ductility of the layer",
            "Safe in a straight section under a steady tension for a layer that changes all at "
            "once over its depth, if the layer creeps no faster than the metal does at the same "
            "stress, and the creep rate of the metal depends on its "
            f"stress alone and does not fall with it ({n.name('usual')})",
        ),
        (
            "The same, but the geometry or the loads are not simple",
            "A finite element run in the rate form, or in the total form",
            "The rate form is right if new stiffness forms free of stress. In our runs the total "
            "form gave more damage",
        ),
        (
            "The same, and the kinetics of the layer or its creep rate are not known",
            f"{n.name('damage')} if only the creep rate is open, {n.name('every-course')} if the "
            "kinetics are open too and the load, the thermal strains and the swelling are steady",
            "Proved for every rate in the band, and by the second for every course. "
            f"For the walls {sig(min(f.excess), 2)} to {sig(max(f.excess), 2)} times the worst "
            f"metal found, for the tube {sig(f.tube_excess(FORMED), 2)} times",
        ),
        (
            "A test bar that was carburised first",
            "The layer there before the load",
            "Its layer never has less stress than one that forms in the same bar under the same "
            "load, if that one changes all at once over its depth and never creeps more slowly "
            "than the finished layer, and no creep rate falls with stress "
            f"({n.name('before')})",
        ),
        (
            "A higher load than ever before, once the layer is there",
            "The added load as for a layer that was there before",
            "While the metal does not yield, the layer takes "
            "$E_L \\/ (phi E_L + (1 - phi) E_B)$ times the added stress, for a thin layer $E_L "
            "\\/ E_B$ times",
        ),
    ]
    return _table(
        rows,
        ("Case", "What to compute", "What is known about the answer"),
        "A guide for an assessor.",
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
