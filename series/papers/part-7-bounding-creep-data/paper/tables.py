"""The paper's tables. Nothing is computed here beyond ratios and rounding."""

from __future__ import annotations

import tabard as tb
from paperkit import Sources, sig

from facts import (
    AT_CORNER,
    BELOW,
    CREPT,
    EDGE,
    FAR,
    FLANK,
    QUANTITIES,
    REGIONS,
    Facts,
    over,
    thousands,
)
from part7 import carburised


def _table(rows: list[dict], caption: str, label: str):
    return tb.table(rows, caption=caption, label=label, markdown=True)


def symbols(n):
    rows = [
        (
            '$sigma$, $epsilon$, $op("dev") sigma$',
            "Stress, strain and deviator of the stress; product and magnitude of tensors in "
            "@eq:work",
        ),
        (
            "$macron(sigma)$, $dot(macron(epsilon))$, $dot(epsilon)_c$",
            "Von Mises equivalent stress, equivalent creep rate, @eq:omega, and creep rate of a "
            "bar",
        ),
        ("$u$, $v$", "Displacement, and any displacement that the supports permit"),
        (
            "$i$, $phi_i$, $Y_i$",
            "Integration point, its weight and its strain matrix, @sec:model",
        ),
        (
            '$t$, $T$, $t_"red"$',
            "Time, end of the time considered, redistribution time, @eq:redistribution",
        ),
        ("$Q$, $P$", "Load, and displacement or mean strain to be bounded, also as a unit load"),
        (
            "$k$",
            "Factor of the load $P$ in a trial solution, or of the damage term in its gap, "
            "@sec:one; in @sec:fibres a ratio of creep rates",
        ),
        ("$S_i$, $E$, $nu$", "Compliance, elastic modulus and Poisson's ratio"),
        (
            '$c$, $c^"slow"$, $c^"fast"$',
            "Creep strain in the material, in the slow and in the fast solution, @sec:two",
        ),
        (
            "$m_i$, $p$",
            "Prescribed strain, plastic strain, @sec:yield; in @fig:gap $p$ is the magnitude of a "
            "deviator, and for tubes and pipes the pressure",
        ),
        (
            "$M$, $g$, $h$",
            "Band, a set of pairs $(x, y)$ of stress and creep rate, @eq:band, its lower and its "
            "upper curve; in @eq:harm-gap $g$ is the rate of a damage measure, and in @fig:mesh "
            "$h$ is the element size",
        ),
        (
            "$A$, $n$, $F$",
            "Factor and exponent of Norton's law, and scatter factor, @sec:fe; in @sec:weak $n$ is "
            "a normal, and in @fig:dwell $F$ is a load",
        ),
        (
            "$R_(i j)$, $b_i$",
            f"Redistribution matrix, {n.name('mesh')}, and strain for a unit of the single "
            "displacement, @eq:one-parameter",
        ),
        (
            "$omega$, $epsilon_f$, $epsilon_f^min$",
            "Creep damage, @eq:omega, creep ductility and its lower limit",
        ),
        (
            "$w$, $D_w$",
            "Weight of a point in a mean, weighted damage, @eq:weak-damage; in @sec:two $w$ is the "
            "single displacement",
        ),
        (
            "$hat(sigma)$, $hat(c)$, $hat(r)$, $hat(u)$, $hat(rho)$",
            "Stress, creep strain, creep rate and displacement of the trial solution, and residual "
            "stress of its initial creep strain, @sec:one",
        ),
        (
            "$Phi$, $zeta$",
            "Gap, @eq:gap, @eq:harm-gap, and term for the plastic flow of the trial solution, "
            "@eq:plastic-cost",
        ),
        (
            "$sigma_P$, $u_P$, $f$",
            "Elastic stress and displacement under the load $P$, and $P(u_P)$; in @sec:weak $f$ is "
            "the body force",
        ),
        (
            "$cal(W)$, $cal(H)_0$, $cal(U)_0$",
            "Elastic energy of a stress, @sec:one, energy stored by hardening and energy of the "
            f"initial state, {n.name('yield')} to {n.name('locked-in')}",
        ),
        (
            "$a_i$, $b_i$, $H_i$",
            "Stress and creep strain of the adjoint solution, and slope of the creep rate with "
            "stress, @eq:backward",
        ),
        (
            "$Omega$, $Gamma_u$, $Gamma_t$, $macron(t)$",
            "Body, fixed and loaded part of its surface, and traction, @eq:strong",
        ),
        (
            "$eta$, $H$, $R$",
            "Effective stress, hardening modulus and size of the yield surface, @eq:plastic; in "
            "@sec:bars $R$ is a ratio of creep rates",
        ),
        (
            "$sigma_0$, $sigma_N$, $sigma_T$, $Z$",
            "Initial stress, mean applied stress, thermal stress, @sec:heated, and elastic "
            "follow-up factor, @eq:relaxation",
        ),
        (
            "$sigma_theta$, $sigma_r$, $sigma_z$",
            "Hoop, radial and axial stress of a tube, @fig:tube",
        ),
        (
            "$a$, $b$, $r$",
            "Inner and outer radius of a tube, and any radius, @sec:tubes; in @sec:relaxation $a$ "
            "is the delayed elastic strain",
        ),
        (
            "$phi$, $s$, $m$",
            "Area fraction of a layer, ratio of the creep rate of the bulk to that of the layer, "
            "and $s^(1\\/n)$, @sec:share",
        ),
    ]
    return _table(
        [{"Symbol": symbol, "Meaning": meaning} for symbol, meaning in rows],
        "Nomenclature.",
        "tbl:symbols",
    )


def methods():
    rows = [
        (
            "Mean data with a safety factor",
            "One analysis with the mean creep law, and a factor on stress, strain or life.",
            "It is not established that the factor covers the structure, since the scatter of the "
            "data and that of the result differ.",
        ),
        (
            "Lower-bound and upper-bound data",
            "Two analyses, with the lower and the upper curve.",
            "The actual response need not lie between the two results (@sec:two).",
        ),
        (
            "Reference stress [@boylespence1983; @webster1994]",
            "One stress for the structure, from its limit load, and test data at that stress.",
            "The result is an estimate for one creep law. The error is not bounded.",
        ),
        (
            "Energy theorems [@martin1966; @leckiemartin1967; @leckieponter1970; @ponter1974]",
            "A proved upper bound on a displacement from simple solutions.",
            "The creep law must be known.",
        ),
        (
            "Random sampling [@boyle2013]",
            "Many analyses with data drawn at random.",
            "The largest value is not determined. The result is a frequency for the materials "
            "drawn and an assumed distribution.",
        ),
        (
            "**Present work**",
            "One solution and its departure from the band.",
            "The material must remain in the band, which can only be established by tests.",
        ),
    ]
    names = ("Method", "Procedure", "Limitation")
    return _table(
        [dict(zip(names, row, strict=True)) for row in rows],
        "Methods to account for scatter in creep data.",
        "tbl:methods",
    )


def chain():
    rows = [
        (
            "Weak form of equilibrium from @eq:strong",
            "The product rule and the divergence theorem",
            "N1, N5",
        ),
        (
            "Weak form of creep damage, @eq:weak-damage",
            "Exchange of the two integrations (Fubini)",
            "N4, N6",
        ),
        (
            "Energy of the difference, @eq:weak-energy",
            "The weak form with $v = dot(z)$, and the symmetry of Hooke's law",
            "J1, J4, N2, N3",
        ),
        (
            "Gap at each point, @eq:weak-gap",
            "The actual pair of stress and creep rate lies in the band",
            "K3, K6, K7",
        ),
        ("Bound on the damage of a body", "The energy is never negative", "N3, N4"),
        (
            "Bound for every mesh and every element with positive integration weights",
            "The strain matrices of the elements in place of $epsilon(u)$",
            "K5, K9, M1",
        ),
        (
            "Yielding and hardening materials, @eq:plastic-energy",
            "Maximum plastic work, for the actual material and the trial solution",
            "P1 to P9",
        ),
    ]
    names = ("Step", "Basis", "Lean")
    return _table(
        [dict(zip(names, row, strict=True)) for row in rows],
        "Steps of the derivation from equilibrium to the bound on creep damage, with the Lean "
        "statements that prove them (Appendix A).",
        "tbl:chain",
    )


def heated_plate(f: Facts):
    rows = [
        {
            "Scatter factor of creep rate": f"{row['factor']:g}",
            "Highest/lowest yield stress": f"{row['yield stress, highest over least']:g}",
            "Largest found": sig(row["worst material found"] / row["middle run"], 3),
            "Bound": sig(row["bound"] / row["middle run"], 3),
            "Bound above largest found": excess(over(row)),
        }
        for row in f.results["real loads"]["heated plate that yields"]
    ]
    return _table(
        rows,
        "Mean creep strain of the cold face after three heating cycles with a dwell in each, "
        "normalised by that of the reference solution. The most adverse material was sought at "
        "the lowest and at the highest yield stress.",
        "tbl:plate",
    )


def excess(share: float) -> str:
    digits = 1 if share < 0.1 else 2 if share < 1 else 3
    return "< 0.1 %" if share < 0.001 else f"{sig(100 * share, digits)} %"


def close(results: dict):
    names = {
        "strain of the most stressed face": "Strain, most stressed",
        "strain of the least stressed face": "Strain, least stressed",
        "damage of the least stressed fibre": "Damage, least stressed",
        "stretch of the loaded edge": "Extension, loaded edge",
        "hoop strain at the hole": "Hoop strain, hole",
    }
    rows = []
    for model, found in results["one run"].items():
        for row in found:
            if row["factor"] < 1.1:
                continue
            unit = row["middle run"]
            rows.append(
                {
                    "Model": "Section" if model.startswith("section") else "Plate",
                    "Quantity": names[row["quantity"]],
                    "F": f"{row['factor']:g}",
                    "Fast solution": sig(row["fast run"] / unit, 3),
                    "Largest found": sig(row["worst material found"] / unit, 3),
                    "Bound, not optimised": sig(row["bound without a search"] / unit, 3),
                    "Bound": sig(row["bound"] / unit, 3),
                    "Bound above largest found": excess(over(row)),
                }
            )
    return _table(
        rows,
        "Bound from one solution for a section and a plate, normalised by the reference solution. "
        "The creep rate lies between $1 \\/ F$ and $F$ times the reference rate. The strains are "
        "at the most and the least stressed face, and the damage is that of the least stressed "
        "fibre. For the section the elastic stresses at these faces are 1.2 and 0.8 times the mean "
        "stress, and the time is that at which the mean stress, held constant, gives a creep "
        "strain equal to its elastic strain at the reference rate. The bound without optimisation "
        "is that of step 3 of @sec:recipe.",
        "tbl:close",
    )


def mesh(f: Facts):
    rows = []
    for row in f.meshes:
        checked = row.get("bounds")
        rows.append(
            {
                "Element size": sig(row["scale"], 2),
                "Elements": thousands(row["elements"]),
                "Distance from bore (µm)": sig(1000 * row["distance from the bore"], 2),
                "Elastic strain, remote (%)": f"{row['elastic'][FAR]:.5f}",
                "Hoop strain, corner (%)": f"{row['middle run'][AT_CORNER]:.4f}",
                "Creep strain, corner (%)": f"{row['middle run'][CREPT]:.4f}",
                "Bound, hoop strain (%)": f"{checked[0]['bound without a search']:.4f}"
                if checked
                else "not computed",
            }
        )
    limits = f.converged
    rows.append(
        {
            "Element size": "limit",
            "Elements": "",
            "Distance from bore (µm)": "0",
            "Elastic strain, remote (%)": f"{f.lame:.5f}",
            "Hoop strain, corner (%)": f"{limits[AT_CORNER].limit:.4f}",
            "Creep strain, corner (%)": f"{limits[CREPT].limit:.4f}",
            "Bound, hoop strain (%)": "",
        }
    )
    return _table(
        rows,
        "Results for the pipe on four meshes: reference solution after 5 000 hours, and bound for "
        "$F = 1.2$ without optimisation. The element size is normalised by that used in the "
        "analyses. The last row gives Lamé's solution for the elastic strain and the extrapolated "
        "values for the corner.",
        "tbl:mesh",
    )


def pipe(f: Facts):
    names = {
        AT_CORNER: "Hoop\u00a0strain, corner",
        CREPT: "Creep\u00a0strain, corner",
        FAR: "Hoop\u00a0strain, remote",
    }
    rows = [
        {
            "Quantity (%)": names[quantity],
            "F": f"{factor:g}",
            "Reference solution": sig(row["middle run"], 3),
            "Fast solution": sig(row["fast run"], 3),
            "Largest, CalculiX": sig(max(row["runs of CalculiX"].values()), 3),
            "Largest found": sig(row["worst material found"], 3),
            "Bound": sig(row["bound"], 3),
            "Bound, not optimised": sig(row["bound without a search"], 3),
            "Bound, CalculiX": sig(row["bound from one run of CalculiX"], 3),
        }
        for factor in (1.2, 2.0)
        for quantity in QUANTITIES
        for row in (f.row(factor, quantity),)
    ]
    return _table(
        rows,
        "Strains in the branched pipe after 5 000 hours, in percent. The last three columns are "
        "bounds: with optimisation, without optimisation (step 3 of @sec:recipe), and from one "
        "CalculiX solution for the middle of the band.",
        "tbl:pipe",
    )


def r5(n):
    rows = [
        (
            "Creep law: mean data, or an upper bound for conservatism",
            "The band is used. If the structure has a single displacement, no curve of the band "
            "decreases with stress and no stress is compressive, the upper-bound creep law is "
            f"conservative for the creep strain ({n.name('two-runs')}). If a point is in "
            "compression, the solution that is conservative for the points in tension takes the "
            "lowest creep rate at this point. The creep strain of the point in compression itself "
            "is largest in the other solution. For the damage, the load and the temperatures must "
            "also be steady, there must be no creep at zero stress, and the minimum ductility "
            f"must be used ({n.name('two-runs-damage')}). In other structures the upper-bound "
            f"creep law need not be conservative ({n.name('slower')}).",
        ),
        (
            "Stress at the assessed point, by finite elements or a reference stress",
            "A finite element solution under the same load is a trial solution for the damage "
            f"({n.name('damage')}). For a displacement it must also carry the small additional "
            f"load $k P$ ({n.name('one-run')}). If the material yields, the solution must flow at "
            "the lowest yield stress and harden as the material does, and its plastic flow adds a "
            f"term ({n.name('yield')}). A reference stress alone is not a trial solution.",
        ),
        (
            "Follow-up factor $Z$ for the relaxation in the dwell",
            "A bar with an elastic spring has a single displacement, so two solutions bound its "
            f"creep strain. In a full model $Z$ is not required, since {n.name('one-run')} "
            "includes the redistribution.",
        ),
        (
            "Creep damage, @eq:omega, with a lower bound of the ductility",
            f"{n.name('exhaustion')} bounds it over every creep law in the band. The ductility may "
            "depend on stress and strain rate above its lower bound.",
        ),
        (
            "Sensitivity: repetition of the assessment with other data",
            "The most adverse material found shows which data are adverse and at which location. "
            "The bound limits the damage for any other data in the band.",
        ),
    ]
    return _table(
        [{"Step of the assessment": step, "Present results": new} for step, new in rows],
        "Steps of a creep damage assessment according to the public descriptions of R5, and the "
        "corresponding results of this paper.",
        "tbl:r5",
    )


def open_questions(n):
    rows = [
        (
            "[@cakstins2020]: the creep rate of the layer is based on one test, and a model that "
            "covers the uncertainty of the data is required.",
            "The rate is left open within a band, and the damage is bounded for the whole band "
            "(@sec:wall). No training data are required.",
        ),
        (
            "[@cakstins2026]: for some ductility models the highest creep rate is not the most "
            "adverse in a dwell. The most adverse rate was not determined.",
            "With the lower bound of the ductility no selection is required "
            f"({n.name('exhaustion')}).",
        ),
        (
            "[@cakstins2026b]: bars in parallel, each with a known creep law.",
            "Any creep laws in a band, and any structure "
            f"({n.name('two-runs')}, {n.name('one-run')}).",
        ),
        (
            "[@cakstins2026c]: a layer that hardens in service, at a rate that is not known.",
            "The band contains every course of hardening between its curves.",
        ),
        (
            "[@cakstins2026d]: a cylinder in steady-state creep with a graded wall.",
            "The time before the steady state is included, for a component of any shape.",
        ),
        (
            "[@cakstins2026e]: cyclic loads with plastic strain.",
            f"Covered for hardening in proportion to the plastic strain ({n.name('yield')}, "
            "@sec:heated). Hardening that saturates and fatigue remain open.",
        ),
        (
            "[@cakstins2026f]: crack growth with a lower bound of the ductility.",
            "The same approach is applied here to the creep law. A bound on crack growth over a "
            "band remains open.",
        ),
    ]
    return _table(
        [{"Study and open question": before, "Present work": now} for before, now in rows],
        "Questions left open by previous studies of carburised Type 316H steel and the "
        "corresponding results of the present work.",
        "tbl:open",
    )


def wall_data():
    c = carburised
    mantissa, power = f"{c.homogeneous_rate(c.STRESS):.1e}".split("e")
    rows = [
        (
            "Creep exponent $n$",
            f"{c.EXPONENT}",
            f"{c.EXPONENT}",
        ),
        (
            "Reference creep rate at 200 MPa (per hour)",
            f"${mantissa} dot 10^({int(power)})$",
            f"{c.LAYER_SLOWER:.0f} times lower",
        ),
        (
            "Scatter factor $F$, above and below",
            f"{c.SCATTER:g} (assumed)",
            f"{c.OPEN:g} (assumed)",
        ),
        ("Modulus (GPa)", f"{c.BULK_MODULUS / 1e3:.0f}", f"{c.LAYER_MODULUS / 1e3:.0f}"),
        (
            "Minimum creep ductility (%)",
            f"{100 * c.BULK_DUCTILITY:.1f}",
            f"{100 * c.LAYER_DUCTILITY:.2f}",
        ),
        ("Thickness (mm)", f"{3 - c.LAYER:.2f}", f"{c.LAYER:g}"),
    ]
    return _table(
        [{"Property": name, "Bulk": bulk, "Layer": layer} for name, bulk, layer in rows],
        "Material data and thickness of the wall, Type 316H steel at 550 °C. All values except the "
        "scatter are from [@cakstins2020].",
        "tbl:wall-data",
    )


def wall(f: Facts):
    rows = [
        {
            "MPa": f"{row['tension']:.0f}",
            "Hours": thousands(int(row["hours"])),
            "Wall": {"stays straight": "Straight", "is free to bend": "Free"}[row["wall"]],
            "Region": {"the layer": "Layer", "the far face": "Opposite\u00a0face"}[
                row["damage of"]
            ],
            "Homogeneous assessment": sig(row["no layer, fast metal"], 3),
            "Upper-bound rates": sig(row["all fast"], 3),
            "Largest found": sig(row["worst material found"], 3),
            "Bound": sig(row["bound"], 3),
        }
        for row in f.results["carburised wall"]["rows"]
    ]
    return _table(
        rows,
        "Mean creep damage $omega$ of the layer and of the outermost 0.5 mm at the opposite face, "
        "in a wall that is constrained to remain straight or free to bend. "
        "The homogeneous assessment is for a wall without a layer, with the highest creep rate of "
        "the bulk and the ductility of the region. For values above 1, crack initiation is "
        "possible before that time.",
        "tbl:wall",
    )


def carburised_properties():
    c = carburised
    rows = [
        (
            "Modulus $E$ (GPa)",
            f"{c.BULK_MODULUS / 1e3:.0f}",
            f"{c.LAYER_MODULUS / 1e3:.0f}",
            "Compliance $S$: stresses before creep",
        ),
        (
            "Yield stress (MPa)",
            f"{c.BULK_YIELD:.0f}",
            f"{c.LAYER_YIELD:.0f}",
            "Plastic strain at first loading",
        ),
        (
            "Creep rate, relative to the bulk",
            "1",
            f"1\\/{c.LAYER_SLOWER:.0f}",
            "Band $M$: stresses after redistribution by creep",
        ),
        (
            "Creep ductility (%)",
            f"{100 * c.BULK_DUCTILITY:.1f}",
            f"{100 * c.LAYER_DUCTILITY:.2f}",
            "Damage rate only, @eq:omega",
        ),
    ]
    names = ("Property", "Bulk", "Layer", "Effect in the model")
    return _table(
        [dict(zip(names, row, strict=True)) for row in rows],
        "Properties changed by carburisation, Type 316H steel at 550 °C. Yield stresses are 0.2 % "
        "proof stresses. All values are from [@cakstins2020].",
        "tbl:properties",
    )


def one_at_a_time(f: Facts):
    names = {
        "nothing": "None",
        "modulus": "Modulus",
        "yield stress": "Yield stress",
        "creep rate": "Creep rate",
        "ductility": "Ductility",
        "all four": "All four",
        "all four, no yield": "All four, no yielding",
    }
    rows = [
        {
            "Property changed": name,
            "Layer, flank": sig(f.tube_damage(case, FLANK), 3),
            "Ratio to uncarburised": sig(f.tube_times(case, FLANK), 2),
            "Bulk below": sig(f.tube_damage(case, BELOW), 2),
            "Bulk, edge of the bores": sig(f.tube_damage(case, EDGE), 3),
            "Initial and final stress, flank (MPa)": " and ".join(
                f"{f.cases[case][f'stress at the {when}'][FLANK]:.0f}" for when in ("start", "end")
            ),
        }
        for case, name in names.items()
    ]
    return _table(
        rows,
        "Mean creep damage $omega$ in the boiler tube of @fig:tube-branch after 250 000 hours for "
        "changes of individual properties of the layer, with the reference creep rates. The "
        "stresses are regional means of the von Mises stress.",
        "tbl:one-at-a-time",
    )


def tube_bounds(f: Facts):
    rows = [
        {
            "Region": REGIONS[site],
            "Reference rates": sig(row["middle run"], 2),
            "Upper-bound rates": sig(row["all fast"], 2),
            "Largest found": sig(row["worst material found"], 2),
            "Bound, not optimised": sig(row["bound of the recipe"], 2),
            "Bound": sig(row["bound"], 2),
        }
        for site, row in f.tube_bounds.items()
    ]
    return _table(
        rows,
        "Mean creep damage in the boiler tube after 250 000 hours, for every creep rate in the "
        f"band of @tbl:wall-data. The bulk yields at {carburised.BULK_YIELD:.0f} MPa and the "
        f"layer at {carburised.LAYER_YIELD:.0f} MPa, without hardening. A damage of 1 corresponds "
        "to crack initiation.",
        "tbl:tube-bounds",
    )


def tube_dwells(f: Facts):
    rows = [
        {
            "Pressure (MPa)": f"{row['pressure'] * 12.9:.1f}",
            "Dwells": str(row["dwells"]),
            "Layer, flank": sig(row["damage"][FLANK], 3),
            "Bulk, edge of the bores": sig(row["damage"][EDGE], 3),
            "Plastic strain, edge (%)": sig(row["plastic strain, %"][EDGE], 3),
        }
        for row in f.tube_runs["dwells"]
    ]
    return _table(
        rows,
        "Mean creep damage in the boiler tube after 250 000 hours with the reference creep rates, "
        "in one dwell and in five dwells separated by four shut-downs. The plastic strain is "
        "summed over all cycles.",
        "tbl:tube-dwells",
    )


def better(results: dict):
    found = results["carburised wall"]["better data at 200 MPa"]
    names = (
        "As in @tbl:wall-data",
        "Layer known within a factor of 2",
        "Bulk known within a factor of 1.2",
        "Both",
    )
    parts = {
        where: [r for r in found if r["damage of"] == where]
        for where in ("the layer", "the far face")
    }
    rows = [
        {
            "Data": name,
            "Layer: largest found": sig(layer["worst material found"], 3),
            "Layer: bound": sig(layer["bound"], 3),
            "Opposite face: largest found": sig(far["worst material found"], 3),
            "Opposite face: bound": sig(far["bound"], 3),
        }
        for name, layer, far in zip(names, *parts.values(), strict=True)
    ]
    return _table(
        rows,
        "Effect of narrower scatter bands on the creep damage after 30 000 hours at 200 MPa in the "
        "wall that is free to bend.",
        "tbl:better",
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
        [{"Item": item, "Version or location": value} for item, value in rows],
        "Software versions and the location of the sources.",
        "tbl:versions",
    )
