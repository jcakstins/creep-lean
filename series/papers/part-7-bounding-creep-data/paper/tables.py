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
    Facts,
    over,
    thousands,
)
from part7 import carburised


def _table(rows: list[dict], caption: str, label: str):
    return tb.table(rows, caption=caption, label=label, markdown=True)


def methods():
    rows = [
        (
            "Mean data and a safety factor",
            "One run with the mean law, and a factor on stress, strain or life.",
            "Whether the factor covers the structure. Scatter in the data and in the answer "
            "differ.",
        ),
        (
            "Slow and fast data",
            "Two runs, with the lower and the upper curve.",
            "Whether the truth lies between. It need not (@sec:two).",
        ),
        (
            "Reference stress [@boylespence1983; @webster1994]",
            "One stress for the structure, from its limit load, and test data at that stress.",
            "It is an estimate for one law. The error is not bounded.",
        ),
        (
            "Energy theorems [@martin1966; @leckiemartin1967; @leckieponter1970; @ponter1974]",
            "A proved upper bound on a displacement from simple solutions.",
            "The creep law must be known.",
        ),
        (
            "Random sampling [@boyle2013]",
            "Many runs with data drawn at random.",
            "The largest value. It says how often, for the materials drawn and an assumed "
            "distribution.",
        ),
        (
            "**This paper**",
            "One run and its distance from the band.",
            "Whether the metal stays in the band. That is for tests to say.",
        ),
    ]
    names = ("Method", "What is done", "What stays open")
    return _table(
        [dict(zip(names, row, strict=True)) for row in rows],
        "Ways to deal with scatter in creep data.",
        "tbl:methods",
    )


def chain():
    rows = [
        (
            "Balance at each point, @eq:strong, gives the weak form",
            "The product rule and the divergence theorem",
            "N1, N5",
        ),
        (
            "Damage in weak form, @eq:weak-damage",
            "The order of the two integrals (Fubini)",
            "N4, N6",
        ),
        (
            "The energy of the difference, @eq:weak-energy",
            "The weak form with $v = dot(z)$, and the symmetry of Hooke's law",
            "J1, J4, N2, N3",
        ),
        (
            "The gap at each point, @eq:weak-gap",
            "The true pair of stress and creep rate lies in the band",
            "K3, K6, K7",
        ),
        ("The bound on the damage of a body", "The energy is never negative", "N3, N4"),
        (
            "The same for every mesh and element",
            "The strain matrices of the elements in place of $epsilon(u)$",
            "K5, K9, M1",
        ),
        (
            "Metal that yields and hardens, @eq:plastic-energy",
            "Maximum plastic work, for the metal and for the trial",
            "P1 to P9",
        ),
    ]
    names = ("Step", "What it uses", "Lean")
    return _table(
        [dict(zip(names, row, strict=True)) for row in rows],
        "The steps from equilibrium to the bound on creep damage, and the statements that prove "
        "them (Appendix A).",
        "tbl:chain",
    )


def heated_plate(f: Facts):
    rows = [
        {
            "Creep rates within": f"{row['factor']:g}",
            "Highest yield stress over lowest": f"{row['yield stress, highest over least']:g}",
            "Worst found": sig(row["worst material found"] / row["middle run"], 3),
            "Bound": sig(row["bound"] / row["middle run"], 3),
            "Bound over worst": excess(over(row)),
        }
        for row in f.results["real loads"]["heated plate that yields"]
    ]
    return _table(
        rows,
        "Mean creep strain of the cold face after three cycles of heating with a dwell in each, "
        "over that of the middle run. The worst material was searched for at the lowest and at the "
        "highest yield stress.",
        "tbl:plate",
    )


def excess(share: float) -> str:
    return "< 0.1 %" if share < 0.001 else f"{sig(100 * share, 1 if share < 0.1 else 2)} %"


def close(results: dict):
    names = {
        "strain of the most stressed face": "Strain, most stressed",
        "strain of the least stressed face": "Strain, least stressed",
        "damage of the least stressed fibre": "Damage, least stressed",
        "stretch of the loaded edge": "Stretch, loaded edge",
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
                    "Fast run": sig(row["fast run"] / unit, 3),
                    "Worst found": sig(row["worst material found"] / unit, 3),
                    "No search": sig(row["bound without a search"] / unit, 3),
                    "Bound": sig(row["bound"] / unit, 3),
                    "Bound over worst": excess(over(row)),
                }
            )
    return _table(
        rows,
        "The bound from one run for a section and a plate, as multiples of the middle run. The "
        "metal creeps between $1 \\/ F$ and $F$ times the middle rate. The strains are at the most "
        "and the least stressed face, the damage in the least stressed fibre. No search: the "
        "bound of step 3 of @sec:recipe.",
        "tbl:close",
    )


def mesh(f: Facts):
    rows = []
    for row in f.meshes:
        checked = row.get("bounds")
        rows.append(
            {
                "Size": sig(row["scale"], 2),
                "Elements": thousands(row["elements"]),
                "Off the bore (µm)": sig(1000 * row["distance from the bore"], 2),
                "Elastic, far (%)": f"{row['elastic'][FAR]:.5f}",
                "Hoop strain, corner (%)": f"{row['middle run'][AT_CORNER]:.4f}",
                "Creep strain, corner (%)": f"{row['middle run'][CREPT]:.4f}",
                "Bound, hoop strain (%)": f"{checked[0]['bound without a search']:.4f}"
                if checked
                else "not run",
            }
        )
    limits = f.converged
    rows.append(
        {
            "Size": "limit",
            "Elements": "",
            "Off the bore (µm)": "0",
            "Elastic, far (%)": f"{f.lame:.5f}",
            "Hoop strain, corner (%)": f"{limits[AT_CORNER].limit:.4f}",
            "Creep strain, corner (%)": f"{limits[CREPT].limit:.4f}",
            "Bound, hoop strain (%)": "",
        }
    )
    return _table(
        rows,
        "The pipe on four meshes, with the size $h$ of the elements over that of the study: "
        "middle run after 5 000 hours, and the bound for $F = 1.2$ without a search. The last row "
        "has Lamé's solution for the elastic strain and the extrapolated values for the corner.",
        "tbl:mesh",
    )


def pipe(f: Facts):
    names = {
        AT_CORNER: "Hoop strain, corner",
        CREPT: "Creep strain, corner",
        FAR: "Hoop strain, far away",
    }
    rows = [
        {
            "Quantity (%)": names[quantity],
            "F": f"{factor:g}",
            "Middle run": sig(row["middle run"], 3),
            "Fast run": sig(row["fast run"], 3),
            "Largest by CalculiX": sig(max(row["runs of CalculiX"].values()), 3),
            "Worst found": sig(row["worst material found"], 3),
            "Bound": sig(row["bound"], 3),
            "No search": sig(row["bound without a search"], 3),
            "CalculiX alone": sig(row["bound from one run of CalculiX"], 3),
        }
        for factor in (1.2, 2.0)
        for quantity in QUANTITIES
        for row in (f.row(factor, quantity),)
    ]
    return _table(
        rows,
        "The pipe with a branch after 5 000 hours, in percent strain, on the mesh of the study. "
        "The last three columns are bounds: after the search, without it (step 3 of @sec:recipe), "
        "and from one run of CalculiX with the middle of the band.",
        "tbl:pipe",
    )


def r5(n):
    rows = [
        (
            "Creep law: mean, or an upper bound to be safe",
            "Take the band. If the structure has one displacement, no curve of the band falls "
            "with stress and no stress is in compression, the fast law is safe for the creep "
            f"strain ({n.name('two-runs')}). Where a point is pushed, the run that is safe for the "
            "points in tension takes the slow law there. The pushed point itself creeps most in "
            "the other run. "
            "For the damage the load and the temperatures must be steady as well, and the "
            f"ductility the lowest ({n.name('two-runs-damage')}). In other structures the fast law "
            f"need not be safe ({n.name('slower')}).",
        ),
        (
            "Stress at the assessed point, by finite elements or a reference stress",
            "A finite element run under the same load is a trial for the damage "
            f"({n.name('damage')}). For a displacement it must carry the small extra load $k P$ as "
            f"well ({n.name('one-run')}). If the metal yields, the run must flow at the lowest "
            "yield stress and harden as the metal does, and its plastic flow counts too "
            f"({n.name('yield')}). A reference stress alone is not a trial.",
        ),
        (
            "Follow-up factor $Z$ for the relaxation in the dwell",
            "A bar with an elastic spring has one displacement, so two runs bound its creep. In a "
            f"full model $Z$ is not needed: {n.name('one-run')} contains the redistribution.",
        ),
        (
            "Creep damage, @eq:omega, with a lower bound of the ductility",
            f"{n.name('exhaustion')} bounds it over every creep law in the band. The ductility may "
            "depend on stress and rate above its lower bound.",
        ),
        (
            "Sensitivity: the assessment is repeated with other data",
            "The worst material found shows which data are bad and where. The bound says how much "
            "worse any other can be.",
        ),
    ]
    return _table(
        [{"Step of the assessment": step, "What is new here": new} for step, new in rows],
        "Steps of a creep damage assessment, as the public descriptions give them, and the results "
        "of this paper.",
        "tbl:r5",
    )


def open_questions(n):
    rows = [
        (
            "Thesis [@cakstins2020]: the creep rate of the layer rests on one test, and a model is "
            "wanted that covers the uncertainty of the data.",
            "The rate is left open in a band, and the damage is bounded for all of it "
            "(@sec:wall). No training data are needed.",
        ),
        (
            "Part I [@cakstins2026]: for some ductility models the fastest law is not the worst in "
            "a dwell. Which one is?",
            f"With the lower bound of the ductility no choice is needed ({n.name('exhaustion')}).",
        ),
        (
            "Part II [@cakstins2026b]: bars in parallel, each with a known law.",
            f"Any laws in a band, and any structure ({n.name('two-runs')}, {n.name('one-run')}).",
        ),
        (
            "Part III [@cakstins2026c]: a layer that hardens in service. How fast does it harden?",
            "The band contains every course of hardening between its curves.",
        ),
        (
            "Part IV [@cakstins2026d]: a cylinder in steady creep, with a graded wall.",
            "The time before the steady state is included, for any shape of the part.",
        ),
        (
            "Part V [@cakstins2026e]: cyclic loads with plastic strain.",
            f"Covered for hardening in proportion to the plastic strain ({n.name('yield')}, "
            "@sec:heated). Hardening that saturates, and fatigue, are open.",
        ),
        (
            "Part VI [@cakstins2026f]: crack growth with a ductility bounded from below.",
            "The same idea, now for the creep law. A bound on the growth of a crack over a band is "
            "open.",
        ),
    ]
    return _table(
        [{"What was left open": before, "What this part adds": now} for before, now in rows],
        "The earlier work and this part.",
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
            "Middle creep rate at 200 MPa (per hour)",
            f"${mantissa} dot 10^({int(power)})$",
            f"{c.LAYER_SLOWER:.0f} times less",
        ),
        (
            "Scatter $F$ either way",
            f"{c.SCATTER:g} (assumed)",
            f"{c.OPEN:g} (assumed)",
        ),
        ("Modulus (GPa)", f"{c.BULK_MODULUS / 1e3:.0f}", f"{c.LAYER_MODULUS / 1e3:.0f}"),
        (
            "Lowest creep ductility (%)",
            f"{100 * c.BULK_DUCTILITY:.1f}",
            f"{100 * c.LAYER_DUCTILITY:.2f}",
        ),
        ("Thickness (mm)", f"{3 - c.LAYER:.2f}", f"{c.LAYER:g}"),
    ]
    return _table(
        [{"": name, "Metal": metal, "Layer": layer} for name, metal, layer in rows],
        "Data of the wall, Type 316H at 550 °C, from the thesis [@cakstins2020] except for the "
        "scatter.",
        "tbl:wall-data",
    )


def wall(f: Facts):
    rows = [
        {
            "MPa": f"{row['tension']:.0f}",
            "Hours": thousands(int(row["hours"])),
            "Wall": {"stays straight": "Straight", "is free to bend": "Bends"}[row["wall"]],
            "Part": row["damage of"].removeprefix("the ").capitalize(),
            "Usual estimate": sig(row["no layer, fast metal"], 3),
            "All fast": sig(row["all fast"], 3),
            "Worst found": sig(row["worst material found"], 3),
            "Bound": sig(row["bound"], 3),
        }
        for row in f.results["carburised wall"]["rows"]
    ]
    return _table(
        rows,
        "Mean creep damage $omega$ of the layer and of the last 0.5 mm at the far face. The usual "
        "estimate is a wall of fast metal without a layer, with the ductility of the part. "
        "Values above 1 mean that a crack can start before that time.",
        "tbl:wall",
    )


def carburised_properties():
    c = carburised
    rows = [
        (
            "Modulus $E$ (GPa)",
            f"{c.BULK_MODULUS / 1e3:.0f}",
            f"{c.LAYER_MODULUS / 1e3:.0f}",
            "The compliance $S$: the stresses before creep",
        ),
        (
            "Yield stress (MPa)",
            f"{c.BULK_YIELD:.0f}",
            f"{c.LAYER_YIELD:.0f}",
            "The plastic strain of the first loading",
        ),
        (
            "Creep rate, metal = 1",
            "1",
            f"1\\/{c.LAYER_SLOWER:.0f}",
            "The band $M$: the stresses once creep has spread them",
        ),
        (
            "Creep ductility (%)",
            f"{100 * c.BULK_DUCTILITY:.1f}",
            f"{100 * c.LAYER_DUCTILITY:.2f}",
            "The rate of damage only, @eq:omega",
        ),
    ]
    names = ("Property", "Metal", "Layer", "Where it enters")
    return _table(
        [dict(zip(names, row, strict=True)) for row in rows],
        "The four properties that carburisation changes, Type 316H at 550 °C. Yield stresses are "
        "0.2 % proof stresses. All values from the thesis [@cakstins2020].",
        "tbl:properties",
    )


def one_at_a_time(f: Facts):
    names = {
        "nothing": "Nothing, all metal",
        "modulus": "Modulus",
        "yield stress": "Yield stress",
        "creep rate": "Creep rate",
        "ductility": "Ductility",
        "all four": "All four",
        "all four, no yield": "All four, but no yield",
    }
    rows = [
        {
            "Changed in the layer": name,
            "Layer, flank": sig(f.tube_damage(case, FLANK), 3),
            "over nothing": sig(f.tube_times(case, FLANK), 2),
            "Metal below": sig(f.tube_damage(case, BELOW), 2),
            "Metal, edge of the bores": sig(f.tube_damage(case, EDGE), 3),
            "Start and end stress, flank (MPa)": " and ".join(
                f"{f.cases[case][f'stress at the {when}'][FLANK]:.0f}" for when in ("start", "end")
            ),
        }
        for case, name in names.items()
    ]
    return _table(
        rows,
        "Mean creep damage $omega$ in the boiler tube of @fig:tube-branch after 250 000 hours, "
        "with the usual creep rates, if carburisation changed only one property of the layer. The "
        "stresses are means of the von Mises stress over the same region.",
        "tbl:one-at-a-time",
    )


def tube_bounds(f: Facts):
    rows = [
        {
            "Mean damage": site.capitalize(),
            "Middle run": sig(row["middle run"], 2),
            "All fast": sig(row["all fast"], 2),
            "Worst found": sig(row["worst material found"], 2),
            "Bound, no search": sig(row["bound of the recipe"], 2),
            "Bound": sig(row["bound"], 2),
        }
        for site, row in f.tube_bounds.items()
    ]
    return _table(
        rows,
        "The boiler tube after 250 000 hours, for every creep rate in the band of @tbl:wall-data. "
        f"The metal yields at {carburised.BULK_YIELD:.0f} MPa and the layer at "
        f"{carburised.LAYER_YIELD:.0f} MPa, without hardening. A damage of 1 is the start of a "
        "crack.",
        "tbl:tube-bounds",
    )


def tube_dwells(f: Facts):
    rows = [
        {
            "Pressure (MPa)": f"{row['pressure'] * 12.9:.1f}",
            "Dwells": str(row["dwells"]),
            "Layer, flank": sig(row["damage"][FLANK], 3),
            "Metal, edge of the bores": sig(row["damage"][EDGE], 3),
            "Plastic strain, edge (%)": sig(row["plastic strain, %"][EDGE], 3),
        }
        for row in f.tube_runs["dwells"]
    ]
    return _table(
        rows,
        "Mean creep damage in the boiler tube over the same 250 000 hours with the usual creep "
        "rates, in one dwell and with four shut-downs between five dwells. The plastic strain is "
        "summed over all cycles.",
        "tbl:tube-dwells",
    )


def better(results: dict):
    found = results["carburised wall"]["better data at 200 MPa"]
    names = (
        "As in @tbl:wall-data",
        "Layer known within a factor 2",
        "Metal known within a factor 1.2",
        "Both",
    )
    parts = {
        where: [r for r in found if r["damage of"] == where]
        for where in ("the layer", "the far face")
    }
    rows = [
        {
            "Data": name,
            "Layer: worst material found": sig(layer["worst material found"], 3),
            "Layer: bound": sig(layer["bound"], 3),
            "Far face: worst material found": sig(far["worst material found"], 3),
            "Far face: bound": sig(far["bound"], 3),
        }
        for name, layer, far in zip(names, *parts.values(), strict=True)
    ]
    return _table(
        rows,
        "What better data would be worth: creep damage after 30 000 hours at 200 MPa in the wall "
        "that can bend.",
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
