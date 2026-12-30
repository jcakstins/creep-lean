"""What the article takes from Part VII: its numbers, two tables and six figures.

Figures 1, 3, 5 and 6 are drawn here, so that lines and markers can be told apart without colour.
The bounds from an ordinary solution for the section, the plate and the wall, those for a smaller
region, other creep rates and the measured scatter in the pipe, those for a scatter by a factor of
11 and other creep laws of one cast are not in the paper. `trials.py` computes them.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import NamedTuple

import numpy as np
from articlekit import pipe_table
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle
from paperkit import Context, sig
from paperkit.drawing import (
    AMBER,
    BLUE,
    CUT,
    GREY,
    INK,
    SMALL,
    area,
    arrow,
    blank,
    figure,
    graph_axes,
    plot_axes,
    point_to,
    write,
)

import figures as paper_figures
import schematic
from facts import (
    AT_CORNER,
    CREPT,
    FAR,
    FLANK,
    QUANTITIES,
    facts,
    hours,
    percent,
    redistribution_time,
    span,
    thousands,
)
from part7.carburised import BULK_YIELD, LAYER, LAYER_YIELD
from part7.held_bar import CREEP_TESTS, MODULUS
from pipe import EVALUATIONS, INSIDE, OUTSIDE, PRESSURE

OWN = json.loads(Path(__file__).with_name("trials.json").read_text("utf-8"))
GROWING = Path(__file__).parents[2] / "papers" / "part-8-growing-layer" / "paper" / "results.json"
LINE = 1.4
FACTORS = (1.2, 2.0)
DAMAGE = "damage of the least stressed fibre"
HOLE = "hoop strain at the hole"
STRETCH = "stretch of the loaded edge"
CALCULIX = "bound from one run of CalculiX"
BENDS = "is free to bend"
LAYER_PART, FAR_PART = "the layer", "the far face"
SMALLER = "Creep strain, corner, 8 mm"
UNIFORM = "worst with one layer rate and one metal rate"

# The equations that the article writes with other letters than the technical paper, or that stand
# there in the text of a statement. A pair of the band is (s, r), and (x, y) in the paper.
EQUATIONS = {
    "eq:mises": r"M_i = \{(s, r) \mid r = \lambda \, \mathrm{dev}\, s, \quad \lambda \geq 0, \quad "
    r"g_i(\overline{s}) \leq \overline{r} \leq h_i(\overline{s})\} ,",
    "eq:weighted": r"D_w(T) = \sum_i \varphi_i \, w_i \, \omega_i(T) , \quad w_i \geq 0 .",
    "eq:damage-gap": r"\Phi_i^D(t) = \max_{(s, r) \in M_i(t)} \left[ (\hat{\sigma}_i - s) : "
    r"(r - \hat{r}_i) + k \, \frac{w_i \, \overline{r}}{\varepsilon_{f,i}^{\min}} \right] ,",
    "eq:scalar-gap": r"\Phi_i^D = \max_{\overline{s} \geq 0, \; g_i(\overline{s}) \leq "
    r"\overline{r} \leq h_i(\overline{s})} \left[ \left\| \sqrt{\tfrac{3}{2}} \, \overline{r} \, "
    r"\mathrm{dev}\, \hat{\sigma}_i + \sqrt{\tfrac{2}{3}} \, \overline{s} \, \hat{r}_i \right\| "
    r"- \overline{s} \, \overline{r} + k \, \frac{w_i \, \overline{r}}{\varepsilon_{f,i}^{\min}} "
    r"\right] - \hat{\sigma}_i : \hat{r}_i ,",
    "eq:damage-bound": r"D_w(T) \leq \frac{1}{k} \left[ \int_0^T \sum_i \varphi_i \, \Phi_i^D "
    r"\, dt + \mathcal{W}(\hat{\rho}) \right] .",
    "eq:displacement": r"P(u) \leq P(\hat{u}) - k f + \frac{1}{k} \left[ \int_0^T "
    r"\sum_i \varphi_i \, \Phi_i \, dt + \mathcal{W}(\hat{\rho}) \right] "
    r"- \sum_i \varphi_i \, \sigma_{P,i} : \hat{c}_i(0) .",
    "eq:two": r"c_i^{\mathrm{low}}(t) \leq c_i(t) \leq c_i^{\mathrm{up}}(t) ,",
    "eq:region": r"w \propto \left( 1 - \frac{d^2}{d_0^2} \right)^2 \quad \text{for } d < d_0 , "
    r"\quad d_0 = 16 \text{ mm} ,",
}


# ------------------------------------------------------------------------------------ the results


def _close(paper: Context, factor: float, quantity: str) -> dict:
    """The stored results for the section or the plate."""
    (row,) = (r for r in facts(paper).close if (r["factor"], r["quantity"]) == (factor, quantity))
    return row


def _ordinary(component: str) -> float:
    """The bound from an ordinary solution for the section or the plate, for a factor of 2."""
    (row,) = OWN[component]
    assert row["factor"] == 2
    return row["middle of the band"]


def _wall(paper: Context, region: str, tension: float = 200.0, support: str = BENDS) -> dict:
    """The damage of the wall by the paper, with the bounds from two ordinary solutions."""
    return _with_trials(facts(paper).wall(tension, support)[region])


def _with_trials(row: dict) -> dict:
    keys = ("tension", "hours", "wall", "damage of")
    (own,) = (r for r in OWN["wall"] if all(r[key] == row[key] for key in keys))
    return row | own


def _over_time(paper: Context, region: str) -> list[dict]:
    """The damage of the wall that is free to bend at 200 MPa, by the time."""
    rows = [r for r in paper.results["carburised wall"]["at 200 MPa over time"]]
    chosen = [r for r in rows if r["damage of"] == region] + [_wall(paper, region)]
    return sorted((_with_trials(row) for row in chosen), key=lambda row: row["hours"])


def _more(value: float, than: float) -> str:
    return percent(value / than - 1)


OF_TRIALS = "computed for this article by trials.py, with the code of the technical paper"
OF_STORED = "from the stored results of the technical paper, which does not print it"
OF_TABLE = "a share of two strains or two damages in a table of the technical paper"
NEW = {
    **{
        name: OF_TRIALS
        for name in (
            *("cast_4", "cast_3", "cast_0", "cast_laws"),
            *("creep_below", "creep_above", "corner_mises", "corner_peak"),
            *("measured_reference", "measured_fast", "measured_found"),
            *("measured_ordinary", "measured_optimised"),
            *("other_rates_12", "other_rates_2", "peak_16", "mean_8", "peak_8", "optimised_8_12"),
            *("tubes_by_ranges", "tubes_by_ranges_ok", "bore_strain", "relax_beyond"),
            *("plain_layer", "homogeneous_layer", "homogeneous_far"),
            *("decision_ordinary", "decision_low", "eleven_most"),
        )
    },
    **{
        name: OF_STORED
        for name in (
            *("heat_two", "tubes_brittle", "relax_half", "far_elastic"),
            *("relax_tests_inside", "bare_tests", "bare_inside", "bare_miss"),
        )
    },
    **{
        name: OF_TABLE
        for name in (
            *("beyond_all", "crept_ordinary_12", "crept_ordinary_2", "straight_layer"),
            *("far_missed", "layer_missed", "uniform_short", "layer_uniform_above", "fast_wall"),
            *("far_crept_ordinary", "far_crept_optimised"),
        )
    },
    "tests_low": "the lowest stress of the four creep tests, in the code of the technical paper",
    "tests_high": "the highest stress of the four creep tests, in the same place",
    **dict.fromkeys(("low_missed", "low_optimised"), "from the stored results of Part VIII"),
    "limit_tension": "from the proof stresses in the code of the technical paper",
    "modulus": "the elastic modulus in the code of the technical paper",
    "evaluations": "the number in the code of the technical paper",
}


def _cast(exponent: float) -> str:
    """The largest damage of the section for one cast with this multiple of the exponent, over that
    of the reference."""
    section = OWN["casts"]["section"]
    (row,) = (row for row in section["rows"] if row["exponent"] == exponent)
    return sig(row["value"] / section["middle run"], 3)


def _of_one_cast_in_the_pipe() -> str:
    """How many creep laws of one cast were tried for each factor. None gives a larger creep strain
    at the corner than the fast solution."""
    pipes = OWN["casts"]["pipe"]
    count, *others = {len(pipe["rows"]) for pipe in pipes}
    assert not others and [pipe["factor"] for pipe in pipes] == list(FACTORS), "so the text"
    assert all(row["value"] <= pipe["fast run"] for pipe in pipes for row in pipe["rows"])
    return str(count)


def _measured() -> dict[str, str]:
    """The creep strain at the corner of the pipe for the measured scatter."""
    row = OWN["measured"]
    keys = {
        "reference": "middle run",
        "fast": "fast run",
        "found": "worst material found",
        "ordinary": "middle of the band",
        "optimised": "bound",
    }
    return {f"measured_{name}": sig(row[key], 3) for name, key in keys.items()}


def _relaxation(paper: Context) -> dict[str, str]:
    """The relaxation tests after a reloading, with the delayed elastic strain and without it."""
    relax = paper.results["relaxation tests"]
    reloaded = relax["reloaded runs"]
    first, later = (
        [run for run in relax["runs"] if (run["creep strain before, %"] == 0) == at_first]
        for at_first in (True, False)
    )
    assert len(first) == 2, "so the text"
    own, bare = OWN["checks"]["relaxation"], [run["no delayed strain"] for run in later]
    readings = reloaded["band of the creep tests"]["readings"]
    assert own["readings"] == readings == sum(run["readings"] for run in later)

    def complete(strain: str) -> str:
        return str(sum(run[strain]["readings inside"] == run["readings"] for run in later))

    return {
        "relax_factor": sig(relax["factor of the band"], 2),
        "relax_tests": str(len(relax["runs"])),
        "reloaded": str(len(later)),
        "relax_tests_inside": complete("largest delayed strain"),
        "relax_inside": str(reloaded["band of the creep tests"]["readings inside"]),
        "relax_readings": str(readings),
        "relax_beyond": str(own["below"] + own["above"]),
        "relax_half": str(reloaded["the same with the factor 2"]["readings inside"]),
        "relax_neglected": str(reloaded["creep before the run left out"]["readings inside"]),
        "bare_tests": complete("no delayed strain"),
        "bare_inside": str(sum(run["readings inside"] for run in bare)),
        "bare_miss": sig(max(run["largest miss"] for run in bare), 2),
        "first_miss": sig(max(run["largest delayed strain"]["largest miss"] for run in first), 2),
    }


def _tubes(paper: Context) -> dict[str, str]:
    """The tests of tubes."""
    f, published = facts(paper), paper.results["published tests"]
    rows = published["strain at failure"]
    haynes, thick = rows[:2], rows[2]
    assert all(row["below the slow run"] == 0 for row in rows), "so the text"
    inside = sum(row["among the tests"] for row in haynes)
    inside_ok = sum(row["among and inside"] for row in haynes)
    outside = sum(row["number"] for row in haynes) - inside
    outside_ok = sum(row["inside the two runs"] for row in haynes) - inside_ok
    assert inside - inside_ok == 1 and thick["above the fast run"] == 2, "so the text"
    assert thick["among the tests"] == 0, "so the text"
    brittle, own = published["tubes that failed below it"], OWN["checks"]["tubes"]
    assert brittle["heat 1"] == 0, "so the text"
    return {
        "sheet_width": f.sheet_width,
        "thin_width": f.thin_tube_width,
        "tubes_inside_range": str(inside),
        "tubes_inside_ok": str(inside_ok),
        "tubes_outside_range": str(outside),
        "tubes_outside_ok": str(outside_ok),
        "tubes_by_ranges": str(own["within the ranges"]),
        "tubes_by_ranges_ok": str(own["of them in the limits"]),
        "bore_strain": percent(own["largest bore strain"]),
        "worst_inside": percent(
            max(row["greatest measured over fast run, among"] for row in haynes) - 1
        ),
        "worst_outside": f.worst_tube,
        "thick": str(thick["number"]),
        "thick_ok": str(thick["inside the two runs"]),
        "worst_thick": percent(thick["greatest measured over fast run"] - 1),
        "sheet_least": sig(100 * published["least failure strain of sheet"], 2),
        "heat_two": str(haynes[1]["number"]),
        "tubes_brittle": str(brittle["heat 2"]),
    }


def _low_loads() -> dict[str, str]:
    """The layer of the wall that is free to bend, there before loading, below the proof stress:
    the homogeneous assessment and the bound against the largest damage found, from Part VIII."""
    stored = json.loads(GROWING.read_text("utf-8"))
    assessed = {
        row["tension"]: row["plain and fast, least ductility"]
        for row in stored["any course"]
        if row["support"] == BENDS
    }
    rows = [r for r in stored["known course"] if r["support"] == BENDS and r["formed"] == 0]
    found = "worst material found"
    assert [row["tension"] for row in rows] == [100.0, 120.0], "so the text"
    return {
        "low_missed": " and ".join(percent(1 - assessed[r["tension"]] / r[found]) for r in rows),
        "low_optimised": " and ".join(percent(r["bound"] / r[found] - 1) for r in rows),
    }


def _of_the_wall(paper: Context) -> dict[str, str]:
    """The carburised wall."""
    f, found = facts(paper), "worst material found"
    straight = [
        1 - row["no layer, fast metal"] / row["all fast"]
        for tension in (160.0, 200.0, 240.0)
        for part, row in f.wall(tension, "stays straight").items()
        if part == LAYER_PART
    ]
    bends = [_with_trials(row) for row in f.bending]
    parts = {
        part: [row for row in bends if row["damage of"] == part] for part in (LAYER_PART, FAR_PART)
    }
    layer, far = (_wall(paper, part) for part in parts)
    better = {part: f.better(part) for part in parts}
    missed = {
        part: [1 - row["no layer, fast metal"] / row[found] for row in rows]
        for part, rows in parts.items()
    }
    plain = [row["middle of the band"] / row[found] for row in parts[LAYER_PART]]

    limit = ((3 - LAYER) * BULK_YIELD + LAYER * LAYER_YIELD) / 3
    return {
        "limit_tension": f"{limit:.0f}",
        "straight_layer": span(straight),
        "red_time": hours(redistribution_time(200.0)),
        "far_missed": span(missed[FAR_PART]),
        "layer_missed": span(missed[LAYER_PART]),
        "far_uniform": sig(far["slow layer, fast metal"], 3),
        "far_homogeneous": sig(far["no layer, fast metal"], 3),
        "far_measured": sig(far["measured layer, fast metal"], 3),
        "uniform_short": sig(100 * max(1 - r[UNIFORM] / r[found] for r in parts[FAR_PART]), 1),
        "layer_uniform_above": span(
            [row[UNIFORM] / row["no layer, fast metal"] - 1 for row in parts[LAYER_PART]]
        ),
        "wall_optimised": span(f.wall_excess),
        "early": percent(f.early_excess),
        "plain_layer": " to ".join(sig(edge(plain), 2) for edge in (min, max)),
        "homogeneous_layer": _trial_span(parts[LAYER_PART]),
        "homogeneous_far": _trial_span(parts[FAR_PART]),
        "decision_optimised": sig(layer["bound"], 3),
        "decision_ordinary": sig(layer["layer as the bulk"], 3),
        "decision_low": sig(_wall(paper, LAYER_PART, 160.0)["layer as the bulk"], 2),
        "better_layer_now": sig(better[LAYER_PART][0], 2),
        "better_layer_layer": sig(better[LAYER_PART][1], 2),
        "better_far_now": sig(better[FAR_PART][0], 2),
        "better_far_bulk": sig(better[FAR_PART][2], 2),
        "fast_wall": span([1 - row["all fast"] / row[found] for row in bends]),
    }


def _of_the_pipe(paper: Context) -> dict[str, str]:
    """The steam pipe with a branch."""
    f, found = facts(paper), "worst material found"
    pipe = {(factor, what): f.row(factor, what) for factor in FACTORS for what in QUANTITIES}
    region = {(row["reach"], row["factor"]): row for row in OWN["pipe"]}
    assert all(
        np.isclose(region[16.0, factor]["middle run"], pipe[factor, CREPT]["middle run"], rtol=1e-4)
        for factor in FACTORS
    ), "the new calculation repeats the reference solution of the paper"
    remote, stress = [pipe[factor, FAR] for factor in FACTORS], OWN["checks"]["pipe"]

    def above(factor: float, what: str, bound: str, without: float = 0.0) -> float:
        """The excess over the largest value found, for the strain `without` a part of it."""
        row = pipe[factor, what]
        return (row[bound] - without) / (row[found] - without) - 1

    def crept(bound: str) -> str:
        return percent(above(2.0, FAR, bound, remote[1]["elastic"]))

    def beyond(factor: float, what: str) -> float:
        """The part by which the fast solution is below the largest value found."""
        return 1 - pipe[factor, what]["fast run"] / pipe[factor, what][found]

    def peak(reach: int) -> str:
        return sig(region[reach, 1.2]["largest at a point"] / region[reach, 1.2]["middle run"], 2)

    other = {
        factor: [
            row["bound"] / region[16.0, factor]["middle of the band"]
            for row in OWN["rates"]
            if row["factor"] == factor
        ]
        for factor in FACTORS
    }
    assert all(min(x) > 1 and len(x) == 4 for x in other.values()), "so the text"
    n, ratio = f.pipe["exponent"], (OUTSIDE / INSIDE) ** (2 / f.pipe["exponent"])
    return {
        "modulus": f"{MODULUS / 1000:.0f}",
        "evaluations": str(EVALUATIONS),
        "pipe_n": f"{n:.2f}",
        "elements": f.elements,
        "unknowns": f.unknowns,
        "tests_low": str(min(CREEP_TESTS)),
        "tests_high": str(max(CREEP_TESTS)),
        "remote_stress": sig(3**0.5 / n * PRESSURE * ratio / (ratio - 1), 2),
        "corner_mises": f"{stress['elastic, mean']:.0f}",
        "corner_peak": f"{stress['elastic, highest']:.0f}",
        "creep_below": percent(stress["creep below the tests"]),
        "creep_above": percent(stress["creep above the tests"]),
        "short_hoop": sig(f.converged[AT_CORNER].short, 1),
        "short_creep": sig(f.converged[CREPT].short, 1),
        "reference_calculix": f"{f.by_calculix[AT_CORNER]:.5f}",
        "reference_own": f"{pipe[1.2, AT_CORNER]['middle run']:.5f}",
        "beyond_crept_12": _more(pipe[1.2, CREPT][found], pipe[1.2, CREPT]["fast run"]),
        "beyond_crept_2": _more(pipe[2.0, CREPT][found], pipe[2.0, CREPT]["fast run"]),
        "beyond_all": span(
            [beyond(factor, what) for factor in FACTORS for what in (AT_CORNER, CREPT)]
            + [1 - OWN["measured"]["fast run"] / OWN["measured"][found]]
        ),
        "crept_ordinary_12": percent(above(1.2, CREPT, CALCULIX)),
        "crept_ordinary_2": percent(above(2.0, CREPT, CALCULIX)),
        "crept_optimised_12": percent(above(1.2, CREPT, "bound")),
        "crept_optimised_2": percent(above(2.0, CREPT, "bound")),
        "far_elastic": span([row["elastic"] / row[found] for row in remote]),
        "far_crept_ordinary": crept(CALCULIX),
        "far_crept_optimised": crept("bound"),
        "mean_16": sig(region[16, 1.2]["middle run"], 2),
        "mean_8": sig(region[8, 1.2]["middle run"], 2),
        "peak_16": peak(16),
        "peak_8": peak(8),
        "optimised_8_12": _more(region[8, 1.2]["bound"], region[8, 1.2][found]),
        "other_rates_12": " to ".join(sig(edge(other[1.2]), 2) for edge in (min, max)),
        "other_rates_2": " to ".join(sig(edge(other[2.0]), 2) for edge in (min, max)),
    }


def numbers(paper: Context) -> dict[str, str]:
    """Every number that the draft and the checklist print, by the name it has there."""
    f, section, found = facts(paper), _close(paper, 2.0, DAMAGE), "worst material found"
    rows = _closeness(paper)
    assert all(share < 0 for row in rows for share in row.fast), "so the text"
    stretch, layer = _close(paper, 2.0, STRETCH), f.tube_bounds[FLANK]
    assert stretch["fast run"] == stretch[found], "so the text"
    assert 0.99 < layer["all fast"] / layer[found] < 1, "so the text"
    return {
        "section_damage_fast": sig(section["fast run"] / section["middle run"], 3),
        "section_damage_found": sig(section[found] / section["middle run"], 3),
        "cast_4": _cast(0.8),
        "cast_3": _cast(0.6),
        "cast_0": _cast(0.0),
        "cast_laws": _of_one_cast_in_the_pipe(),
        "tetrahedra": f.plate.split()[0],
        **_of_the_pipe(paper),
        **_measured(),
        **_tubes(paper),
        **_relaxation(paper),
        **_of_the_wall(paper),
        **_low_loads(),
        "eleven_most": percent(max(max(row.optimised) for row in rows if row.factor == "3.3")),
    }


def _trial_span(rows: list[dict]) -> str:
    """How far the bound from the ordinary solution of the wall lies above the largest found."""
    return span([row["layer as the bulk"] / row["worst material found"] - 1 for row in rows])


class Close(NamedTuple):
    """How far the fast solution and the bounds lie from the largest value found, for one row of the
    table that compares the components."""

    component: str
    quantity: str
    factor: str
    fast: list[float]
    ordinary: list[float]
    adjoint: list[float]
    optimised: list[float]


def _closeness(paper: Context) -> list[Close]:
    f = facts(paper)

    def close(names: tuple[str, str, str], rows: list[dict], ordinary: list[float]) -> Close:
        found = [row["worst material found"] for row in rows]

        def relative(values: list[float]) -> list[float]:
            return [value / most - 1 for value, most in zip(values, found, strict=True)]

        keys = ("fast run", "bound without a search", "bound")
        if "all fast" in rows[0]:
            keys = ("all fast", *keys[1:])
        fast, adjoint, optimised = ([row[key] for row in rows] for key in keys)
        return Close(*names, *map(relative, (fast, ordinary, adjoint, optimised)))

    fibre = "Damage, least stressed fibre"
    rows = [
        close(("Section", fibre, "2"), [_close(paper, 2.0, DAMAGE)], [_ordinary("section")]),
        _eleven(("Section", fibre), "section"),
    ]
    hole = [_close(paper, 2.0, HOLE)]
    rows.append(close(("Plate", "Total hoop strain, hole", "2"), hole, [_ordinary("plate")]))
    for quantity, name in (
        (AT_CORNER, "Total hoop strain, corner"),
        (CREPT, "Creep strain, corner"),
        (FAR, "Total hoop strain, remote"),
    ):
        for factor in FACTORS:
            row = f.row(factor, quantity)
            rows.append(close(("Pipe", name, f"{factor:g}"), [row], [row[CALCULIX]]))
        if quantity == CREPT:
            rows.append(_at_the_corner(name, OWN["measured"]))
            rows += [_at_the_corner(SMALLER, r) for r in OWN["pipe"] if r["reach"] == 8]
    for part, name in ((LAYER_PART, "Damage, layer"), (FAR_PART, "Damage, opposite face")):
        chosen = [_with_trials(row) for row in f.bending if row["damage of"] == part]
        rows.append(
            close(("Wall", name, "2"), chosen, [row["layer as the bulk"] for row in chosen])
        )
        rows.append(_eleven(("Wall", name), f"wall, {part}"))
    return rows


def _at_the_corner(quantity: str, row: dict) -> Close:
    """The row for one of the new calculations at the corner of the pipe."""
    fast, ordinary, adjoint, bound = (
        [row[key] / row["worst material found"] - 1] if key in row else []
        for key in ("fast run", "middle of the band", "bound without a search", "bound")
    )
    factor = f"{float(sig(row['factor'], 2)):g}"
    return Close("Pipe", quantity, factor, fast, ordinary, adjoint, bound)


def _eleven(names: tuple[str, str], component: str) -> Close:
    """The row for a scatter by a factor of 11 in all."""
    (row,) = (r for r in OWN["wide"] if r["component"] == component)
    fast, ordinary, bound = (
        [row[key] / row["worst material found"] - 1]
        for key in ("fast run", "ordinary bound", "bound")
    )
    return Close(*names, sig(11**0.5, 2), fast, ordinary, [], bound)


def _range(shares: list[float]) -> str:
    """A range of shares in percent, with a minus sign if they are negative."""
    if not shares:
        return "\u2013"
    words = span([abs(share) for share in shares])
    return f"\u2212{words.replace(' to ', ' to \u2212')}" if max(shares) < 0 else words


def tables(paper: Context) -> dict[str, str]:
    f = facts(paper)
    walls = [_with_trials(row) for row in f.bending]
    return {
        "wall": pipe_table(
            [
                "MPa",
                "Hours",
                "Region",
                "Homogeneous assessment",
                "Fast solution",
                "Largest found",
                "Ordinary bound",
                "Optimised bound",
            ],
            [
                [
                    f"{row['tension']:.0f}",
                    thousands(int(row["hours"])),
                    "Layer" if row["damage of"] == LAYER_PART else "Opposite\N{NO-BREAK SPACE}face",
                    *(
                        sig(row[key], 3)
                        for key in (
                            "no layer, fast metal",
                            "all fast",
                            "worst material found",
                            "layer as the bulk",
                            "bound",
                        )
                    ),
                ]
                for row in walls
            ],
            (6, 10, 17, 17, 11, 11, 12, 13),
        ),
        "closeness": pipe_table(
            [
                "Component",
                "Quantity",
                "$F$",
                "Fast",
                "Ordinary",
                "Adjoint",
                "Optimised",
            ],
            [
                [row.component, row.quantity, row.factor, *map(_range, row[3:])]
                for row in _closeness(paper)
            ],
            (12, 32, 6, 12, 14, 12, 14),
        ),
    }


# ------------------------------------------------------------------------------------ the figures


def overview():
    """The input of the bound, the gap at one integration point, and what the results mean."""
    fig, (tests, point, scale) = figure(0.42, (1.0, 1.0, 1.12))
    x = np.linspace(0, 1, 50)
    low, high = 0.08 + 0.62 * x, 0.32 + 0.62 * x
    tests.fill_between(x, low, high, color=CUT, linewidth=0)
    tests.plot(x, high, color=INK, linewidth=LINE)
    tests.plot(x, low, color=INK, linewidth=LINE, linestyle="--")
    stress = np.repeat(np.linspace(0.1, 0.9, 5), 3)
    place = np.random.default_rng(5).uniform(0.08, 0.92, 15)
    tests.plot(stress, 0.08 + 0.62 * stress + 0.24 * place, "o", color=BLUE, markersize=3.5)
    tests.set_xlim(0, 1.3)
    tests.set_ylim(0, 1.08)
    write(tests, 0.90, 0.97, "$h$", ha="right")
    write(tests, 0.88, 0.52, "$g$", ha="left")
    arrow(tests, (1.05, 0.70), (1.05, 0.94), head="<|-|>", size=7, width=0.8)
    write(tests, 1.09, 0.82, "$F^2$", ha="left")
    plot_axes(tests, "log stress", "log creep rate", "(a) Creep tests and band")

    s = np.linspace(0, 1.45, 200)
    slow, fast, trial = 0.28, 0.85, (1.16, 0.5)
    grid = np.linspace(0, 1.5, 3000)
    _, at, rate = max(
        ((trial[0] - g) * (f * g**3 - trial[1]), g, f * g**3) for g in grid for f in (slow, fast)
    )
    point.fill_between(s, slow * s**3, fast * s**3, color=CUT, linewidth=0)
    point.plot(s, fast * s**3, color=INK, linewidth=LINE)
    point.plot(s, slow * s**3, color=INK, linewidth=LINE, linestyle="--")
    corner = (min(at, trial[0]), min(rate, trial[1]))
    size = (abs(trial[0] - at), abs(rate - trial[1]))
    point.add_patch(Rectangle(corner, *size, facecolor="#F3D9A4", edgecolor=AMBER))
    point.plot(*trial, "o", color=BLUE, markersize=6)
    point.plot(at, rate, "o", markerfacecolor="white", markeredgecolor=AMBER, markersize=6)
    point.set_xlim(0, 1.5)
    point.set_ylim(0, 1.6)
    plot_axes(point, "stress", "creep rate", "(b) Integration point")
    point_to(point, "trial solution", trial, (0.40, 0.92))
    point_to(point, r"gap $\Phi$", (corner[0] + size[0] / 2, corner[1] + size[1] / 2), (0.36, 1.3))
    write(point, 1.10, 1.45, "$h$", ha="right")
    write(point, 1.44, 0.70, "$g$", ha="left")

    blank(scale, (0, 10), (-0.3, 10.2), "(c) Result for one region")
    scale.set_aspect("auto")
    axis = 1.9
    arrow(scale, (axis, 0), (axis, 9.8), width=0.9)
    write(scale, axis - 0.75, 5.0, "mean creep damage", rotation=90, ha="center")
    scale.add_patch(Rectangle((axis, 4.6), 0.9, 1.7, facecolor=CUT, edgecolor=GREY, linewidth=0.7))
    for height, words, dash in (
        (1.5, "reference solution", ":"),
        (3.1, "fast solution", ":"),
        (4.6, "largest value found", "--"),
        (6.3, "bound, optimised", "-"),
        (8.6, "bound, ordinary solution", "-"),
    ):
        scale.plot((axis, axis + 0.9), (height, height), color=INK, linewidth=1.2, linestyle=dash)
        write(scale, axis + 1.15, height, words, ha="left")
    write(scale, axis + 1.15, 5.45, "largest value in the band", ha="left", color=BLUE)
    return fig


POINTS = {
    "fast run": ("fast solution", dict(color=GREY, marker="D")),
    "worst material found": ("largest found", dict(color=BLUE, marker="s", mfc="white")),
    "bound": ("bound, optimised", dict(color=INK, marker="o")),
    "bound without a search": ("bound, adjoint", dict(color=AMBER, marker="^")),
    CALCULIX: ("bound, ordinary solution", dict(color=INK, marker="v", mfc="white")),
}


def pipe_bounds(paper: Context):
    """The strains in the pipe and the bounds from the three trial solutions."""
    f = facts(paper)
    titles = {
        AT_CORNER: "(a) Total hoop strain, corner",
        CREPT: "(b) Creep strain, corner",
        FAR: "(c) Total hoop strain, remote",
    }
    fig, panels = figure(0.40, (1.0, 1.0, 1.0))
    data = [("quantity", "scatter_factor", *(name for name, _ in POINTS.values()))]
    for panel, (quantity, title) in zip(panels, titles.items(), strict=True):
        rows = [f.row(factor, quantity) for factor in FACTORS]
        relative = {key: [row[key] / row["middle run"] for row in rows] for key in POINTS}
        for level, row in zip((1, 0), rows, strict=True):
            unit = row["middle run"]
            ends = row["worst material found"] / unit, row["bound"] / unit
            panel.fill_betweenx([level - 0.38, level + 0.38], *ends, color="#D5DAE1", linewidth=0)
        for (key, (_, look)), up in zip(POINTS.items(), np.linspace(0.3, -0.3, 5), strict=True):
            panel.plot(relative[key], (1 + up, up), linestyle="none", markersize=5.5, **look)
        graph_axes(panel, title, "strain / reference solution")
        panel.set_yticks([1, 0], ["$F$ = 1.2", "$F$ = 2"] if panel is panels[0] else ["", ""])
        panel.set_ylim(-0.5, 1.5)
        far = max(relative[CALCULIX])
        panel.set_xlim(1 - 0.04 * (far - 1), far + 0.07 * (far - 1))
        data += [
            (quantity, factor, *(f"{relative[key][at]:.5g}" for key in POINTS))
            for at, factor in enumerate(FACTORS)
        ]
    _legend(
        fig, [Line2D([], [], ls="", ms=5.5, label=name, **look) for name, look in POINTS.values()]
    )
    return fig, data


def _legend(fig, handles: list[Line2D]) -> None:
    fig.legend(
        handles=handles,
        loc="outside lower center",
        ncols=len(handles),
        frameon=False,
        fontsize=SMALL,
        handletextpad=0.5,
        columnspacing=1.4,
        handlelength=2.6 if handles[0].get_linestyle() != "None" else 1.0,
    )


def relaxation(paper: Context):
    """Four relaxation tests between the limits from creep tests."""
    fig, panels = figure(0.42, (1.0,) * 4)
    data = [("panel", "hours", "stress_MPa", "lower_limit_MPa", "upper_limit_MPa")]
    shown = paper.results["relaxation tests"]["shown"]
    for panel, letter, run in zip(panels, "abcd", shown, strict=True):
        low, high = run["limits"]
        panel.fill_between(run["hours"], low, high, facecolor=CUT, edgecolor=INK, linewidth=1.0)
        if run["hours held before"] == 0:
            bare = run["lower limit without delayed strain"]
            panel.plot(run["hours"], bare, color=INK, linewidth=1.1, linestyle="--")
        panel.plot(run["hours"], run["stress"], "o", color=BLUE, markersize=3.2)
        graph_axes(panel, f"({letter})", "time, h")
        panel.set_xscale("log")
        panel.set_xticks([0.001, 0.1, 10], ["0.001", "0.1", "10"])
        panel.minorticks_off()
        panel.set_xlim(4e-4, 400)
        panel.set_ylim(140, 305)
        held = run["hours held before"]
        history = f"held {held:.0f} h,\nthen fixed" if held else "fixed\nimmediately"
        words = f"prior creep\n{run['creep strain before, %']:.2f} %; {history}"
        write(panel, 0.06, 0.05, words, ha="left", va="bottom", transform=panel.transAxes)
        data += [
            (letter, *(f"{value:.6g}" for value in row))
            for row in zip(run["hours"], run["stress"], low, high, strict=True)
        ]
    panels[0].set_ylabel("stress, MPa", fontsize=SMALL + 0.5)
    for panel in panels[1:]:
        panel.tick_params(labelleft=False)
    return fig, data


CURVES = {
    "layer as the bulk": ("bound, ordinary", dict(color=AMBER, linestyle="-.", marker="^")),
    "bound": ("bound, optimised", dict(color=INK, linestyle="-", marker="o")),
    "worst material found": (
        "largest found",
        dict(color=BLUE, linestyle="--", marker="s", mfc="white"),
    ),
    "no layer, fast metal": (
        "homogeneous assessment",
        dict(color=GREY, linestyle=":", marker="D"),
    ),
}


def wall_damage(paper: Context):
    """The carburised wall that is free to bend, and its damage against time."""
    fig, (sketch, *graphs) = figure(0.46, (0.62, 1.0, 1.0))
    blank(sketch, (-2.0, 4.7), (-4.9, 4.9), "(a) Wall")
    turn, middle, half = np.linspace(-0.42, 0.42, 60), 6.8, 1.3
    centre = np.array([half - middle, 0.0])

    def at(radius: float, angle: np.ndarray | float) -> np.ndarray:
        angle = np.atleast_1d(angle)
        return centre + radius * np.column_stack([np.cos(angle), np.sin(angle)])

    inner, outer, thin = middle - half, middle + half, 0.42
    for r_in, r_out, face in ((inner, outer, CUT), (inner, inner + thin, "#8FA3BF")):
        area(sketch, np.vstack([at(r_in, turn), at(r_out, turn[::-1])]), face=face)
    for sign in (1, -1):
        ends = np.vstack(
            [at(r, 0.42 * sign + shift) for r, shift in ((inner - 0.15, 0), (outer + 0.15, 0))]
            + [at(r, 0.42 * sign + 0.04 * sign) for r in (outer + 0.15, inner - 0.15)]
        )
        area(sketch, ends, face=GREY)
        tip = at(middle, 0.46 * sign)[0]
        arrow(sketch, tuple(tip), (tip[0], tip[1] + 1.2 * sign))
    write(sketch, 1.3, 4.5, r"$\sigma_N$")
    point_to(sketch, "layer", (0.2, 0.3), (-1.2, 1.3))
    point_to(sketch, "opposite\nface", (2 * half - 0.1, 0.0), (3.9, 1.6))
    write(sketch, 0.9, -4.55, "3 mm thick,\nlayer 0.25 mm", va="top")

    data = [("region", "hours", *(name for name, _ in CURVES.values()))]
    titles = {LAYER_PART: "(b) Layer", FAR_PART: "(c) Opposite face"}
    for panel, (region, title) in zip(graphs, titles.items(), strict=True):
        rows = _over_time(paper, region)
        time = [row["hours"] / redistribution_time(200.0) for row in rows]
        found = [row["worst material found"] for row in rows]
        panel.fill_between(
            time, found, [row["bound"] for row in rows], color="#D5DAE1", linewidth=0
        )
        for key, (name, look) in CURVES.items():
            panel.plot(
                time, [row[key] for row in rows], label=name, linewidth=LINE, markersize=4.5, **look
            )
        graph_axes(panel, title, r"$t \, / \, t_{\mathrm{red}}$")
        panel.set_xlim(0, 1.03 * time[-1])
        panel.set_ylim(0, None)
        data += [(region, row["hours"], *(f"{row[key]:.5g}" for key in CURVES)) for row in rows]
    graphs[0].axhline(1, color=INK, linewidth=0.7)
    write(graphs[0], 0.06, 1.03, r"$\omega = 1$", ha="left", va="bottom")
    graphs[0].set_ylabel("mean creep damage", fontsize=SMALL + 0.5)
    handles, _ = graphs[0].get_legend_handles_labels()
    _legend(fig, handles)
    return fig, data


def figures(paper: Context) -> dict[str, object]:
    return {
        "fig-1": overview(),
        "fig-2": schematic.branch(facts(paper).shape),
        "fig-3": pipe_bounds(paper),
        "fig-4": paper_figures.tubes(paper.results),
        "fig-5": relaxation(paper),
        "fig-6": wall_damage(paper),
    }
