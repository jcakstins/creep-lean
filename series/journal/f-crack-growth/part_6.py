"""What the article takes from Part VI: its numbers, two of its tables and its drawings.

Part VI computes the driving length for a body in plane strain. The tests are bars in uniaxial
tension, so that everything that depends on the driving length is computed again here, with the
finite element results of study.json, which study.py writes: the comparison with the tests, the
penetration of the layer, the worked assessment and Figures 3, 4 and 6. With the driving length for
plane strain the same functions give the stored results of Part VI, which `predicted` checks. The
dwells are computed again because the article takes Young's modulus, as for a bar.

The graphs are drawn here, so that they can be read without colour.
"""

from __future__ import annotations

import json
import math
from dataclasses import replace
from functools import cache
from itertools import pairwise
from pathlib import Path
from typing import NamedTuple

import numpy as np
from articlekit import pipe_table
from matplotlib.patches import Rectangle
from paperkit import Context, percent_more, sig
from scipy.integrate import quad
from scipy.optimize import brentq

import look
import schematic
import tables as paper_tables
from facts import Facts
from part1 import type_316h
from part1.dwell import simulate_dwell
from part2 import precarburised_tests
from part6 import comparison, growth
from part6 import dwell as bounds
from part6.fracture import assessment_curve

STUDY = json.loads(Path(__file__).with_name("study.json").read_text("utf-8"))
SECOND = Path(__file__).parents[2] / "papers" / "part-2-two-material-creep" / "paper"
SINGLE = {(row["state"], row["n"]): row["factor"] for row in STUDY["single"]}
STRIP = {(row["state"], row["n"]): row["over_spacing"] for row in STUDY["strip"]}
N, M = STUDY["exponent"], STUDY["stress_ratio"]
D, Q = growth.COMMON_LAW
TESTS = comparison.tests()
LOADS = comparison.loads(TESTS)
NEAR, FAR = comparison.SPACINGS
BRITTLE, DUCTILE = comparison.LAYER_DUCTILITY, comparison.BULK_DUCTILITY
FIRST = comparison.FIRST_DEPTH
SPARSE = 4  # one deep crack for so many cracks, in two rows of Table 2
DWELLS = (10.0, 100.0, 1000.0, 10000.0, 100000.0)  # h
YOUNG, POISSON = type_316h.YOUNGS_MODULUS, type_316h.POISSON_RATIO
WALL = (2 * (1 - POISSON)) ** Q  # first term of the dwell in a wall over that in a bar

BAR = "computed here with the driving length for uniaxial tension of study.json"
ELEMENTS = "from the finite element results in study.json"
DWELL = "computed here with the creep law of the technical paper and Young's modulus"
WORKED = "the worked assessment of Section 7.1, computed here"
STORED = "from Eq. (extra) with the stored stresses of the technical paper"
TEST_TABLE = "from the published table of the tests, as stored in part2.precarburised_tests"
NEW = (
    dict.fromkeys(
        (
            "used_low",
            "used_high",
            "used_vanishing",
            "alone_low",
            "alone_high",
            "slope_near",
            "slope_far",
            "predicted_start",
            "mean_near",
            "mean_far",
            "scatter_near",
            "scatter_far",
            "least",
            "most",
            "below_near",
            "fe_near",
            "fe_far",
            "bare_low",
            "bare_high",
            "bare_below",
            "single_mean",
            "single_scatter",
            "single_most",
            "start_change",
            "advised_mean",
            "advised_least",
            "advised_most",
            "advised_deepest",
            "transient_mean",
            "transient_most",
            "yielded_mean",
            "stronger_from",
            "stronger_to",
            "stronger_low",
            "stronger_high",
            "low_least",
            "implied_near",
            "implied_far",
            "implied_single",
            "implied_least",
            "plane_strain",
            "too_brittle",
        ),
        BAR,
    )
    | dict.fromkeys(
        (
            "single_factor",
            "single_linear",
            "single_dwell",
            "single_exact",
            "single_plane",
            "elastic_low",
            "elastic_high",
            "deep_factor",
            "strip_error",
            "alone_error",
            "crossing",
            "miss",
            "factors",
            "near_half",
            "near_before",
            "near_last",
            "near_first",
            "near_behind",
            "near_after",
            "near_far",
            "near_growth",
            "near_bound",
            "near_spread",
            "near_depth",
            "gap4_none",
            "gap4_half",
            "domains",
            "fe_share_low",
            "fe_share_high",
        ),
        ELEMENTS,
    )
    | dict.fromkeys(
        (
            "bound_low",
            "bound_1_high",
            "bound_3_high",
            "transient_share_1",
            "transient_share_3",
            "transient_ratio",
            "wall_factor",
            "wall_double",
            "primary_part",
            "secondary_part",
        ),
        DWELL,
    )
    | dict.fromkeys(
        ("strain_low", "strain_high", "stress_low", "stress_high", "hours_high"), TEST_TABLE
    )
    | dict.fromkeys(("plastic_thick", "plastic_thin", "shallow_tests", "worst_depth"), TEST_TABLE)
    | dict.fromkeys(("state_creep", "state_yield", "state_k"), STORED)
    | dict.fromkeys(
        (
            "worked_ratio",
            "worked_load",
            "worked_sum",
            "worked_depth",
            "worked_steady",
            "worked_wall",
            "worked_strength",
            "worked_equivalent",
            "worked_k",
            "worked_kr",
            "worked_lr",
            "worked_curve",
        ),
        WORKED,
    )
    | {
        "slow_brittle": "the factor of the technical paper for a layer ductility of 0.3 %",
        "slow_ductile": "the factor of the technical paper for a layer ductility of 5 %",
        "near_ratio": "spacing of the tests over the depth of the layer in Fig. 4",
        "far_ratio": "spacing of the tests over the depth of the layer in Fig. 4",
    }
)
# Equations that the article writes with fewer symbols than the technical paper, two that are for
# another stress state or only in the article (`limits`, `equivalent`), and four in which the
# translation from the technical paper loses the power of a function, as in R(a)^q (`growth`,
# `load`, `ductility`, `total`)
EQUATIONS = {
    "eq:growth": r"\dot{a} = g(a)\,p(t)^{q}, \quad g(a) = \frac{D\,R(a)^{q}}{\varepsilon_f(a)}",
    "eq:load": r"\Lambda(t) = \int_0^t p(\tau)^{q}\,d\tau",
    "eq:ductility": r"\Lambda(a_0 \rightarrow b) = "
    r"\frac{1}{D} \int_{a_0}^{b} \frac{\varepsilon_f(x)}{R(x)^{q}}\,dx = "
    r"\frac{\overline{\varepsilon}_f}{D} \int_{a_0}^{b} \frac{dx}{R(x)^{q}}",
    "eq:total": r"\int_0^T C(t)^{q}\,dt \leq \left(\frac{\sigma_0^2}{E}\right)^{q} T^{1-q} "
    r"\left[\left(\frac{R Z}{2}\right)^{q} + \frac{R_0^{q}}{(1-q)(n+1)^{q}}\right]",
    "eq:powers": r"\frac{p_L}{p} = k^{1/n} = M, \quad "
    r"\frac{p_L}{\sigma\,\dot{\varepsilon}_L(\sigma)} = k^{1 + 1/n}",
    "eq:used": r"\frac{\varepsilon^c}{\varepsilon_f} = "
    r"\frac{\dot{\varepsilon}^{1-q}}{D\,\sigma_L^q} \int_{a_0}^{b} \frac{dx}{R(x)^q}",
    "eq:diagram": r"K_r \leq f(L_r), \quad K_r = \frac{K}{K_\mathrm{mat}}, \quad "
    r"L_r = \frac{P}{P_L}",
    "eq:limits": r"R \approx \min\left(c_n\,a,\ \frac{n}{n+1}"
    r"\left[1 - \left(\tfrac{1}{2}\right)^{1+1/n}\right] s\right)",
    "eq:equivalent": r"R \approx c_n\,a_c, \quad "
    r"a_c = \frac{\left(a + (M - 1)\,t_L\right)^2}{a}, \quad a \geq t_L",
}
ROUND = dict(markeredgecolor="white", markeredgewidth=0.6, clip_on=False)


# ------------------------------------------------------------------- growth with the driving length


class Crack(NamedTuple):
    """A crack and the material on its way. Its driving length is `factor` times the depth and at
    most `most` (mm). With `equivalent` it is `factor` times the depth a_c in the bulk. `ratio` is
    the stress of the layer over that of the bulk."""

    factor: float = SINGLE["uniaxial", N]
    most: float = math.inf
    layer: float = BRITTLE
    bulk: float = DUCTILE
    ratio: float = M
    equivalent: bool = False

    def load(self, start: float, depth: float, edge: float) -> float:
        """The growth load that takes the crack from `start` to `depth`, with a layer down to
        `edge`: the integral of ductility / (D R^q)."""

        def share(y: float, brittle: bool) -> float:  # y = ln x
            x = math.exp(y)
            length = min(self.factor * x, self.most) * (self.ratio if brittle else 1.0)
            if self.equivalent and not brittle:
                length = self.factor * (x + (self.ratio - 1) * edge) ** 2 / x
            return x / growth.COMMON_LAW.per_load(length, self.layer if brittle else self.bulk)

        turns = [x for x in (edge, self.most / self.factor) if start < x < depth]
        return sum(
            quad(share, math.log(low), math.log(high), args=(high <= edge,))[0]
            for low, high in pairwise(sorted({start, *turns, depth}))
        )

    def after(self, load: float, start: float, edge: float) -> float:
        """The depth that the crack reaches with a growth load."""

        def miss(y: float) -> float:
            return self.load(start, math.exp(y), edge) - load

        return math.exp(brentq(miss, math.log(start) + 1e-12, math.log(start) + 40))


def array(spacing: float, **options) -> Crack:
    """A crack among equals."""
    return Crack(most=STRIP["uniaxial", N] * spacing, **options)


def in_tests(crack: Crack, start: float | None = FIRST, loads=LOADS) -> np.ndarray:
    """The depth of the crack in each test, from `start` or, without it, from the interface."""
    pairs = zip(loads, TESTS.layer, strict=True)
    return np.array([crack.after(load, start or edge, edge) for load, edge in pairs])


@cache
def variants() -> dict[str, tuple[np.ndarray, ...]]:
    """The predicted depths of each model for the 23 tests. An array has two, for its spacings."""
    spacings, low = comparison.SPACINGS, type_316h.MEAN_LOWER_SHELF
    return {
        "array": tuple(in_tests(array(s)) for s in spacings),
        "array, sparse": tuple(in_tests(array(SPARSE * s)) for s in spacings),
        "array, bulk": tuple(in_tests(array(s, layer=DUCTILE)) for s in spacings),
        "array, interface": tuple(in_tests(array(s), None) for s in spacings),
        "single": (in_tests(Crack()),),
        "single, bulk": (in_tests(Crack(layer=DUCTILE)),),
        "single, interface": (in_tests(Crack(), None),),
        "single, equivalent": (in_tests(Crack(equivalent=True), None),),
        "single, equivalent, low": (in_tests(Crack(bulk=low, equivalent=True), None),),
    }


def check(f: Facts) -> None:
    """With the driving length for plane strain, the functions above give what Part VI stores."""
    plane, stored = growth.shallow_factor(N), f.tests["prediction"]
    assert np.allclose(in_tests(Crack(plane)), stored["single"])
    for spacing, depths in zip(comparison.SPACINGS, stored["crowded"], strict=True):
        assert np.allclose(in_tests(Crack(plane, growth.crowded_length(spacing, N))), depths)
    assert f.tests["low_ductility"] == type_316h.MEAN_LOWER_SHELF
    assert f.tests["count"] == len(TESTS.deepest)


def against(depth: np.ndarray) -> dict[str, float]:
    below = int((depth < TESTS.deepest).sum())
    return comparison.against(depth, TESTS.deepest) | {"below": below}


def elements(spacing: float) -> np.ndarray:
    """The depths in the tests for an array with the finite element results between the limits,
    interpolated in logarithms, in place of the smaller limit."""
    rows = [r for r in STUDY["spaced"] if (r["state"], r["n"]) == ("uniaxial", N)]
    known = sorted((r["spacing_over_depth"], r["length_over_depth"]) for r in rows)
    x, y = np.log(np.array(known)).T

    def rate(depth: np.ndarray, edge: float) -> np.ndarray:
        length = depth * np.exp(np.interp(np.log(spacing / depth), x, y))
        length = np.where(spacing / depth < known[0][0], STRIP["uniaxial", N] * spacing, length)
        inside = depth <= edge
        return (
            D * (length * 1e-3 * np.where(inside, M, 1)) ** Q / np.where(inside, BRITTLE, DUCTILE)
        )

    found = []
    for load, edge in zip(LOADS, TESTS.layer, strict=True):
        ends = np.unique(np.append(np.geomspace(FIRST, 1.0, 4000), edge))
        middle = (ends[1:] + ends[:-1]) / 2
        used = np.concatenate([[0], np.cumsum(np.diff(ends) / rate(middle, edge))])
        found.append(np.interp(load, used, ends))
    return np.array(found)


def with_transient() -> np.ndarray:
    """The growth load of each test with the transient of an elastic start, for a single crack, in
    which both driving lengths are in proportion to the depth."""
    share = growth.EDGE_CRACK / SINGLE["uniaxial", N]
    found = []
    for stress, strain, hours in zip(TESTS.stress, TESTS.strain, TESTS.hours, strict=True):
        steady, falling = stress * strain / hours, share * stress**2 / ((N + 1) * YOUNG)
        found.append(quad(lambda t, p=steady, c=falling: (p + c / t) ** Q, 0, hours, limit=200)[0])
    return np.array(found)


def implied(crack: Crack) -> np.ndarray:
    """The mean ductility of the bulk on the way of each crack that has penetrated the layer."""
    past = comparison.past_layer(TESTS)
    unit = crack._replace(bulk=1.0)
    return np.array(
        [
            (load - unit.load(FIRST, edge, edge)) / unit.load(edge, depth, edge)
            for load, edge, depth in zip(
                LOADS[past], TESTS.layer[past], TESTS.deepest[past], strict=True
            )
        ]
    )


def used(start: float) -> list[float]:
    """The creep strain over the ductility at penetration, for each test and spacing."""
    return [
        (strain / hours) ** (1 - Q)
        / (M * stress) ** Q
        * array(spacing, layer=1.0, ratio=1.0).load(start, edge, edge)
        for spacing in comparison.SPACINGS
        for strain, hours, stress, edge in zip(
            TESTS.strain, TESTS.hours, TESTS.stress, TESTS.layer, strict=True
        )
    ]


@cache
def computed_dwells(start: float, follow_up: float) -> tuple[list[float], list[float]]:
    """Dwells with the primary and secondary creep of Table 1: the stress at the end over that at
    the start, and the growth load over the bound for any creep law."""
    material = replace(type_316h.material(), modulus=YOUNG)
    relaxed, share = [], []
    for hours in DWELLS:
        run = simulate_dwell(material, start_stress=start, hours=hours, follow_up=follow_up)
        stress = (run.stress[1:] + run.stress[:-1]) / 2
        power = stress * np.diff(run.creep_strain) / np.diff(run.hours)
        bound = (start**2 / YOUNG) ** Q * hours ** (1 - Q) * bounds.any_law(follow_up, Q)
        relaxed.append(float(run.stress[-1] / start))
        share.append(growth.growth_load(power, run.hours, Q) / bound)
    return relaxed, share


# ------------------------------------------------------------------------------------- the numbers


def numbers(paper: Context) -> dict[str, str]:
    """Every number that the draft and the checklist print, by the name it has there."""
    f = Facts(paper.results)
    check(f)
    return (
        dwell_numbers(f)
        | length_numbers()
        | layer_numbers(f)
        | fracture_numbers(f)
        | test_numbers(f)
        | worked_numbers(f)
    )


def within(share: float, digits: int = 0) -> str:
    """A share in per cent, rounded up, for a sentence that says "at most" or "within"."""
    return f"{math.ceil(100 * share * 10**digits) / 10**digits:.{digits}f}"


def dwell_numbers(f: Facts) -> dict[str, str]:
    proof = f.results["fracture"]["proof_bulk"]
    (_, one), (_, three) = (computed_dwells(proof, z) for z in (1.0, 3.0))
    worst, creep = f.worst(N), f.dwell["creep_law"]
    n = f.dwell["exponent"]
    share = bounds.transient(n, Q) / bounds.any_law(1, Q) * transient_ratio(n) ** Q
    primary = creep["primary_time_exponent"] / (creep["primary_stress_exponent"] + 1)
    assert primary < 1 / (n + 1), "the text says that primary creep gives the lower coefficient"
    assert sig(1 / max(one), 2) == sig(1 / max(three), 2), "the text gives one lower limit for both"
    return {
        "bound_low": sig(1 / max(*one, *three), 2),
        "bound_1_high": sig(1 / min(one), 2),
        "bound_3_high": sig(1 / min(three), 2),
        "norton_ratio": sig(worst["ratio"], 2),
        "norton_share": sig(worst["value"] / f.dwell["any_law"], 2),
        "transient_share_1": f"{share:.1f}",
        "transient_share_3": f"{share / 3**Q:.1f}",
        "transient_ratio": sig(transient_ratio(n), 2),
        "wall_factor": sig(WALL, 3),
        "wall_double": sig(2**Q, 2),
        "primary_part": sig(primary, 2),
        "secondary_part": sig(1 / (n + 1), 2),
    }


def transient_ratio(n: float) -> float:
    """R_0 / R of a single shallow crack."""
    return growth.EDGE_CRACK / SINGLE["uniaxial", n]


def worked_numbers(f: Facts) -> dict[str, str]:
    """One case from the initial depth to fracture, in the steps of Table 3: dwells of `hours` from
    `stress` on a layer of `edge`, a section of `wall`, and the layer at its proof stress at the
    end. The draft names these values."""
    edge, wall, count, hours, stress, follow_up = 0.2, 40.0, 10, 1000.0, 150.0, 2.0
    end, n = f.results["fracture"], f.dwell["exponent"]
    assert (end["layer_mm"], n) == (edge, STUDY["dwell_exponent"]), "Section 5 has the same layer"
    steady = bounds.any_law(follow_up, Q)
    late = bounds.transient(n, Q) * transient_ratio(n) ** Q
    unit = (stress**2 / YOUNG) ** Q * hours ** (1 - Q)

    def grown(load: float, ductility: float = DUCTILE) -> float:
        crack = Crack(SINGLE["uniaxial", n], bulk=ductility, ratio=STUDY["dwell_ratio"])
        return crack._replace(equivalent=True).after(count * unit * load, edge, edge)

    depth = grown(steady + late)
    strength = end["proof_layer"] / stress

    def equivalent(ratio: float) -> float:
        return (depth + (ratio - 1) * edge) ** 2 / depth

    k = 1.1215 * stress * math.sqrt(math.pi * equivalent(strength) * 1e-3)
    toughness = min(r["toughness"] for r in end["measured"])
    load_ratio = stress / (end["proof_bulk"] * (1 - depth / wall))
    curve = assessment_curve(load_ratio, end["modulus"], end["proof_bulk"])
    assert k / toughness < curve and load_ratio < 1, "the text says that the section is acceptable"
    low = grown(steady + late, type_316h.MEAN_LOWER_SHELF)
    assert low > wall, "the text says so"
    return {
        "worked_ratio": sig(STUDY["dwell_ratio"], 3),
        "worked_load": sig(unit * (steady + late), 3),
        "worked_sum": sig(count * unit * (steady + late), 3),
        "worked_depth": sig(depth, 2),
        "worked_steady": sig(grown(steady), 2),
        "worked_wall": sig(grown(steady * WALL + late), 2),
        "worked_strength": sig(strength, 2),
        "worked_equivalent": sig(equivalent(strength), 2),
        "worked_k": sig(k, 2),
        "worked_kr": sig(k / toughness, 2),
        "worked_lr": sig(load_ratio, 2),
        "worked_curve": sig(curve, 2),
    }


def length_numbers() -> dict[str, str]:
    """The driving lengths of single and neighbouring cracks."""
    single, elastic = SINGLE["uniaxial", N], growth.EDGE_CRACK
    for n in (1.0, 3.0, 5.0, 7.0, 8.2, N, 12.0):
        assert math.isclose(SINGLE["equibiaxial", n], 2 * SINGLE["uniaxial", n], rel_tol=1e-3)
    assert math.isclose(STUDY["wider model"], single, rel_tol=0.005)
    # At one stress across the crack, the creep rate across it in plane strain over that of a bar
    plane = SINGLE["plane strain", N] * (math.sqrt(3) / 2) ** (N + 1)
    rows = [r for r in STUDY["spaced"] if r["state"] == "uniaxial"]
    length = {(r["n"], r["spacing_over_depth"]): r["length_over_depth"] for r in rows}
    limit = {(n, s): min(SINGLE["uniaxial", n], STRIP["uniaxial", n] * s) for n, s in length}
    assert all(length[key] < 1.005 * limit[key] for key in length), "an upper estimate"
    unequal = {(r["gap"], r["neighbour"]): r["length_over_depth"] for r in STUDY["unequal"]}

    def alone(depth: float, spacing: float) -> str:
        """Growth rate of a single crack over that of one in an array."""
        most = STRIP["uniaxial", N] * spacing
        return sig((single * depth / min(single * depth, most)) ** Q, 2)

    assert alone(0.2, NEAR) == alone(0.4, FAR), "the text gives one number for both"
    return {
        "single_factor": sig(single, 3),
        "single_linear": sig(SINGLE["uniaxial", 1.0], 3),
        "single_dwell": sig(SINGLE["uniaxial", 8.2], 3),
        "single_exact": sig(0.75 * elastic, 3),
        "single_plane": sig(SINGLE["plane strain", N], 3),
        "elastic_low": sig(single / elastic, 3),
        "elastic_high": sig(elastic / plane, 3),
        "factors": ", ".join(sig(SINGLE["uniaxial", n], 3) for n in (1.0, 3.0, 5.0, 7.0, 8.2, N))
        + f" and {sig(SINGLE['uniaxial', 12.0], 3)}",
        "deep_factor": sig(STRIP["uniaxial", N], 3),
        "strip_error": within(1 - length[N, 6.0] / limit[N, 6.0]),
        "alone_error": within(1 - length[N, 32.0] / single),
        "crossing": f"{single / STRIP['uniaxial', N]:.1f}",
        "miss": within(max(limit[key] / length[key] for key in length) - 1),
        "domains": within(STUDY["largest domain spread"], 1),
        "alone_low": alone(0.2, FAR),
        "alone_high": alone(0.2, NEAR),
        "power_single": sig(1 / (1 - Q), 2),
    } | {
        f"gap4_{name}": sig(unequal[2.0, neighbour], 3)
        for name, neighbour in (("none", 0.0), ("half", 0.5))
    }


def layer_numbers(f: Facts) -> dict[str, str]:
    layer, ductility = f.layer, f.results["ductility"]
    near = {row["depth_over_layer"]: row["over_uniform"] for row in STUDY["layered"]}
    for ratio, rows in (
        (M, "layered"),
        (STUDY["yield_ratio"], "layered, at yield"),
        (STUDY["dwell_ratio"], "layered, in dwells"),
    ):
        for row in STUDY[rows]:  # the driving length of Eq. (equivalent) covers the computed C*
            depth = row["depth_over_layer"]
            assert depth < 1 or row["over_uniform"] < (1 + (ratio - 1) / depth) ** 2
    inside, behind = ([near[x] for x in sorted(near) if (x < 1) == side] for side in (True, False))
    assert inside == sorted(inside) and behind == sorted(behind, reverse=True), "the text says so"
    last, first = max(x for x in near if x < 1), min(x for x in near if x > 1)
    assert (last, first) == (0.99, 1.005), "the text names these depths"
    # What the depths closer to the interface than the first computed one can change at most
    crack = Crack(equivalent=True)
    later = [
        crack.after(load, first * edge, edge) / crack.after(load, edge, edge)
        for load, edge in zip(LOADS, TESTS.layer, strict=True)
    ]
    growth_ratio, early = layer["bulk_properties_growth"], used(FIRST)
    return {
        "stress_ratio": sig(M, 3),
        "nominal": sig(layer["nominal_stress"], 2),
        "bulk_growth": sig(growth_ratio, 2),
        "nominal_growth": sig(layer["nominal_stress_growth"], 2),
        "slowing": sig(layer["slowing"], 2),
        "slowing_advised": sig(layer["slowing_advised"], 2),
        "slow_brittle": sig(ductility["bulk"] / 0.003 * growth_ratio, 2),
        "slow_ductile": sig(ductility["bulk"] / 0.05 * growth_ratio, 2),
        "near_half": percent_more(near[0.5]),
        "near_before": percent_more(near[0.95]),
        "near_last": percent_more(near[last]),
        "near_first": percent_more(near[first]),
        "near_behind": percent_more(near[1.01]),
        "near_after": percent_more(near[1.05]),
        "near_far": percent_more(near[4.0]),
        "near_growth": sig(near[last] ** Q, 2),
        "near_bound": percent_more((1 + (M - 1) / first) ** 2),
        "near_spread": within(max(r["spread"] for r in STUDY["layered"]), 1),
        "near_depth": within(max(later) - 1, 1),
        "used_low": sig(100 * min(early), 1),
        "used_high": sig(100 * max(early), 2),
        "used_vanishing": sig(100 * max(used(1e-12)), 2),
        "near_ratio": sig(NEAR / 0.144, 2),
        "far_ratio": sig(FAR / 0.144, 2),
    }


def fracture_numbers(f: Facts) -> dict[str, str]:
    end = f.results["fracture"]
    strength = end["strength_ratio"]
    assert math.isclose(strength, STUDY["yield_ratio"])
    shares = [r["share"] * r["depth_over_layer"] for r in end["layer_share"][2:]]
    along, free = (end["falling_stress_when_held"][name] for name in ("along", "free"))
    shallow = max(v for k, row in end["falling_stress"].items() if float(k) <= 0.5 for v in row)
    computed = [
        (r["over_uniform"] ** 0.5 - 1) * r["depth_over_layer"] / (ratio - 1)
        for ratio, rows in ((M, "layered"), (strength, "layered, at yield"))
        for r in STUDY[rows]
        if r["depth_over_layer"] > 1
    ]
    depth, edge = 0.25, 0.2  # mm, the example of the two equivalent depths in Section 5
    equivalent = [(depth + (ratio - 1) * edge) ** 2 / depth for ratio in (M, strength)]
    return {
        "strength": sig(strength, 2),
        "state_creep": f"{equivalent[0]:.2f}",
        "state_yield": f"{equivalent[1]:.2f}",
        "state_k": sig(math.sqrt(equivalent[1] / equivalent[0]), 3),
        "exact_low": sig(min(shares), 2),
        "exact_high": sig(max(shares), 2),
        "fe_share_low": sig(min(computed), 2),
        "fe_share_high": sig(max(computed), 2),
        "tube_shallow": sig(shallow, 2),
        "tube_deep": f"{100 * (max(end['falling_stress']['0.8']) - 1):.0f}",
        "along_5": sig(along["0.5"], 3),
        "free_5": sig(free["0.5"], 3),
        "arrest": sig(end["arrest"], 2),
        "toughness": sig(min(r["toughness"] for r in end["measured"]), 2),
    }


def test_numbers(f: Facts) -> dict[str, str]:
    t, models, data = f.tests, variants(), TESTS
    deep = t["exponent"]["deepest"]
    assert deep["strain_only"] < comparison.LIKELIHOOD_95, "strain alone is not excluded"
    thick, thin = t["line"]["thick"], t["line"]["thin"]
    near, far = (against(depth) for depth in models["array"])
    (single,) = models["single"]
    alone, advised = against(single), against(*models["single, equivalent"])
    bare = [against(depth) for name in ("array", "single") for depth in models[f"{name}, bulk"]]
    sparse = [against(depth) for depth in models["array, sparse"]]
    changes = [
        against(fixed)["mean"] / against(grown)["mean"]
        for name in ("array", "single")
        for fixed, grown in zip(models[f"{name}, interface"], models[name], strict=True)
    ]
    others = [against(d)["scatter"] for k, ds in models.items() if "sparse" not in k for d in ds]
    assert max(row["scatter"] for row in sparse) < min(others), "the text says so"
    late = against(in_tests(Crack(equivalent=True), None, with_transient()))
    yielded = Crack(ratio=STUDY["yield_ratio"], equivalent=True)
    *deeper, _ = json.loads((SECOND / "results.json").read_text("utf-8"))["published_tests"]["rows"]
    needed = [row["strength_ratio_needed"] for row in deeper]  # of the bars with the deeper layer
    stronger = [min(needed), max(needed)]
    beyond = [against(in_tests(Crack(ratio=m, equivalent=True), None))["mean"] for m in stronger]
    for spacing, now in ((NEAR, near), (FAR, far)):  # the text says that arrays hardly change
        then = [against(in_tests(array(spacing, ratio=m)))["mean"] for m in stronger]
        assert max(then) < 1.02 * now["mean"] and min(then) > 0.98 * now["mean"]
    stored = [row["mean"] for row in t["against_deepest"]["crowded"]]
    ductility = [implied(crack) for crack in (array(NEAR), array(FAR), Crack())]
    past = comparison.past_layer(data)
    rate = (data.strain / data.hours)[past]
    trends = [comparison.trend(rate, values) for values in ductility]
    assert all(abs(row["power"]) < row["error"] for row in trends), "no trend with the creep rate"
    assert single.min() > 0 and alone["below"] == advised["below"] == 0, "the text says so"
    assert (
        far["below"] == 1
        and near["least"] == (models["array"][0] / data.deepest)[data.deepest.argmax()]
    ), "the text says so"
    assert t["past_layer"] == past.sum()
    assert data.stress.min() > f.results["fracture"]["proof_bulk"], "the text says so"
    start = 0.144 - array(NEAR).load(FIRST, 0.144, 0.144) * _slope(NEAR)
    plastic = np.array(
        [test.loading_plastic_strain for c in precarburised_tests.SECTIONED for test in c.tests]
    )
    return {
        "tests": str(t["count"]),
        "past": str(past.sum()),
        "stress_low": f"{data.stress.min():.0f}",
        "stress_high": f"{data.stress.max():.0f}",
        "strain_low": f"{100 * data.strain.min():.2f}",
        "strain_high": f"{100 * data.strain.max():.1f}",
        "hours_high": f"{data.hours.max():.0f}"[:-3] + "\u00a0" + f"{data.hours.max():.0f}"[-3:],
        "plastic_thick": f"{plastic[data.thick].max():.2f}",
        "plastic_thin": f"{plastic[~data.thick].max():.1f}",
        "shallow_tests": str((data.mean <= data.deepest / 2).sum()),
        "worst_depth": sig(data.deepest.max(), 2),
        "q_deep": sig(deep["q"], 2),
        "q_deep_low": sig(deep["low"], 2),
        "q_deep_high": sig(deep["high"], 2),
        "line_start": sig(thick["start"], 2),
        "line_start_error": sig(thick["start_error"], 1),
        "line_slope": sig(1000 * thick["slope"], 2),
        "line_slope_error": sig(1000 * thick["slope_error"], 1),
        "thin_start": sig(thin["start"], 1),
        "thin_start_error": sig(thin["start_error"], 1),
        "slope_near": sig(1000 * _slope(NEAR), 2),
        "slope_far": sig(1000 * _slope(FAR), 2),
        "predicted_start": sig(start, 2),
        "mean_near": sig(near["mean"], 3),
        "mean_far": sig(far["mean"], 3),
        "scatter_near": sig(near["scatter"], 3),
        "scatter_far": sig(far["scatter"], 3),
        "least": sig(near["least"], 2),
        "most": sig(far["most"], 2),
        "below_near": str(near["below"]),
        "stored_near": sig(stored[0], 3),
        "stored_far": sig(stored[1], 3),
        "fe_near": sig(against(elements(NEAR))["mean"], 3),
        "fe_far": sig(against(elements(FAR))["mean"], 3),
        "bare_low": sig(min(r["mean"] for r in bare), 2),
        "bare_high": sig(max(r["mean"] for r in bare), 2),
        "bare_below": str(min(r["below"] for r in bare)),
        "single_mean": sig(alone["mean"], 2),
        "single_scatter": sig(alone["scatter"], 3),
        "single_most": sig(alone["most"], 2),
        "start_change": within(max(changes) - 1),
        "advised_mean": sig(advised["mean"], 2),
        "advised_least": sig(advised["least"], 2),
        "advised_most": sig(advised["most"], 2),
        "advised_deepest": sig(max(models["single, equivalent"][0]), 2),
        "transient_mean": sig(late["mean"], 2),
        "transient_most": sig(late["most"], 2),
        "yielded_mean": sig(against(in_tests(yielded, None))["mean"], 2),
        "stronger_from": f"{stronger[0]:.2f}",
        "stronger_to": f"{stronger[1]:.2f}",
        "stronger_low": sig(beyond[0], 2),
        "stronger_high": sig(beyond[1], 2),
        "low_least": sig(against(*models["single, equivalent, low"])["least"], 2),
        "rule_scatter": sig(t["baseline_scatter"]["layer_depth"], 3),
        "implied_near": sig(100 * np.median(ductility[0]), 2),
        "implied_far": sig(100 * np.median(ductility[1]), 2),
        "implied_single": sig(100 * np.median(ductility[2]), 2),
        "implied_least": sig(100 * ductility[0].min(), 2),
        "implied_rates": sig(rate.max() / rate.min(), 2),
        "plane_strain": sig(100 * 30 * ductility[0].min(), 1),
        "too_brittle": sig(ductility[0].min() / type_316h.MEAN_LOWER_SHELF, 2),
    }


def _slope(spacing: float) -> float:
    """Growth of deep equal cracks in the bulk for one unit of growth load, mm."""
    return growth.COMMON_LAW.per_load(STRIP["uniaxial", N] * spacing, DUCTILE)


# -------------------------------------------------------------------------------------- the tables


def inputs_table(f: Facts) -> str:
    """Table of the technical paper, with Young's modulus in place of the one for von Mises
    equivalents."""
    table = paper_tables.inputs(f)
    (law,) = [row for row in table.rows if str(row[0]).startswith("Creep law")]
    changed = {
        "Modulus": (
            "Modulus, for dwells and transients",
            f"$E = {YOUNG / 1000:.0f}$ GPa",
            "Young's modulus, rounded, for the stress and the strain of a bar",
        ),
        "Proof stress": ("Proof stress at 550 °C", *table.rows[5][1:]),
        "Creep law": (*law[:2], f"{law[2]}, the greater of the two rates applies"),
    }
    rows = [
        next((row for name, row in changed.items() if str(old[0]).startswith(name)), old)
        for old in table.rows
    ]
    assert sum(row is not old for row, old in zip(rows, table.rows, strict=True)) == len(changed)
    return pipe_table(list(table.columns), rows, (34, 42, 34))


def models_table(f: Facts) -> str:
    """How well each variant of the model gives the depth of the deepest cracks."""
    found, start = variants(), f"{FIRST:g} mm"
    layer, bulk, low = (
        f"{100 * value:.2g}" for value in (BRITTLE, DUCTILE, type_316h.MEAN_LOWER_SHELF)
    )
    both, edge = f"{layer} and {bulk} %", "interface"
    names = {
        "array": ("Array", both, start),
        "array, sparse": ("Array, wider", both, start),
        "array, bulk": ("Array", f"{bulk} % throughout", start),
        "single": ("Single", both, start),
        "single, bulk": ("Single", f"{bulk} % throughout", start),
        "single, interface": ("Single", f"{bulk} %", edge),
        "single, equivalent": ("Single, with $a_c$", f"{bulk} %", edge),
        "single, equivalent, low": ("Single, with $a_c$", f"{low} %", edge),
    }

    def short(value: float) -> str:
        return "over 1000" if value > 1000 else f"{value:.0f}" if value > 100 else sig(value, 2)

    rows = []
    for key, (crack, ductility, first) in names.items():
        wider = SPARSE if key == "array, sparse" else 1
        spacings = [f", {sig(wider * s, 2)} mm" for s in comparison.SPACINGS]
        for spacing, depth in zip(
            spacings if len(found[key]) == 2 else [""], found[key], strict=True
        ):
            r = against(depth)
            mean = (
                short(r["mean"]) if r["mean"] > 100 else sig(r["mean"], 2 if r["mean"] < 1 else 3)
            )
            limits = f"{short(r['least'])} to {short(r['most'])}"
            values = (mean, limits, sig(r["scatter"], 3), str(r["below"]))
            rows.append((crack + spacing, ductility, first, *values))
    rule = sig(f.tests["baseline_scatter"]["layer_depth"], 3)
    rows.append(("Fitted multiple of $t_L$", "–", "–", "1", "–", rule, "–"))
    heads = (
        "Crack and spacing",
        "Ductility",
        "Initial depth",
        "Mean ratio",
        "Range",
        "Scatter factor",
        "Tests with ratio below 1",
    )
    return pipe_table(heads, rows, (26, 18, 12, 12, 20, 10, 14))


def tables(paper: Context) -> dict[str, str]:
    f = Facts(paper.results)
    return {"inputs": inputs_table(f), "models": models_table(f)}


# ------------------------------------------------------------------------------------- the figures


def model():
    """The sketch of the technical paper, with the layer hatched so that it can be told from the
    bulk without colour."""
    fig = schematic.model()
    layer = [
        patch
        for patch in fig.axes[0].patches
        if isinstance(patch, Rectangle) and patch.get_height() == 1.8
    ]
    (drawn,) = layer
    (named,) = [
        patch for patch in fig.axes[0].get_legend().get_patches() if "layer" in patch.get_label()
    ]
    for patch in (drawn, named):
        patch.set(hatch="////", edgecolor=look.CONTEXT, linewidth=0)
    for text in fig.axes[0].texts:
        if text.get_text() in ("layer", "$t_L$"):
            text.set_bbox(dict(facecolor=look.ACCENT_LIGHT, edgecolor="none", pad=1.2))
    for text in fig.axes[0].get_legend().get_texts():
        if text.get_text() == "blue: layer":
            text.set_text("hatched: layer")
    return fig


def dwell(f: Facts):
    """Growth load of a dwell over the bound, against its relaxation: Norton creep, the bound with
    the final stress, and computed dwells."""
    fig, ax = look.figure(0.62)
    x = np.linspace(0.02, 0.9995, 800)
    looks = {
        3.0: (look.CONTEXT, "-.", "s", (0.045, 0.885)),
        5.0: (look.MUTED, "--", "D", (0.31, 0.665)),
        N: (look.ACCENT, "-", "o", (0.17, 0.21)),
    }
    ax.axhline(1, color=look.MUTED, linewidth=1.0, zorder=1)
    ax.plot(x, (1 - x**2) ** Q, color=look.MUTED, linewidth=1.3, linestyle=":")
    for n, (colour, style, marker, place) in looks.items():
        curve = bounds.norton(x, n, 1, Q) / bounds.any_law(1, Q)
        highest = [int(curve.argmax())]
        shape = dict(marker=marker, markevery=highest, markersize=7, **ROUND)
        ax.plot(x, curve, color=colour, linestyle=style, linewidth=1.8, **shape)
        ax.text(*place, f"Norton, $n = {n:g}$", color=colour)
    entries = [
        look.line("thin solid: bound, any final stress", look.MUTED, "-", 1.0),
        look.line("dotted: bound, given final stress", look.MUTED, ":", 1.3),
    ]
    proof = f.results["fracture"]["proof_bulk"]
    for follow_up, marker, word in ((1.0, "^", "filled"), (3.0, "v", "open")):
        ax.plot(
            *computed_dwells(proof, follow_up),
            linestyle="none",
            marker=marker,
            markersize=7,
            markerfacecolor="white" if word == "open" else look.MUTED,
            markeredgecolor=look.MUTED,
        )
        words = f"{word}: computed, $Z = {follow_up:g}$"
        entries.append(look.mark(words, look.MUTED, marker, empty=word == "open"))
    look.key(ax, *entries, ncols=2, columnspacing=1.5)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1.05)
    ax.set_xlabel(r"Stress at the end of the dwell ÷ initial stress, $\sigma(T)/\sigma_0$")
    ax.set_ylabel("Growth load ÷ bound of Theorem 3")
    return fig


def _plain(axis, values) -> None:
    """Plain numbers at `values` on a logarithmic axis."""
    axis.set_ticks(list(values), [f"{value:g}" for value in values])
    axis.set_ticks([], minor=True)


def driving():
    """The driving length of a single crack in three stress states, and of equal cracks against
    their spacing in uniaxial tension."""
    fig, (left, right) = look.figure(0.56, 2)
    states = (
        ("plane strain", "open square, dashed", look.MUTED, "--", "s", "white"),
        ("equibiaxial", "open triangle, dash-dotted", look.CONTEXT, "-.", "^", "white"),
        ("uniaxial", "filled circle, solid", look.ACCENT, "-", "o", look.ACCENT),
    )
    entries = []
    for state, words, colour, style, marker, face in states:
        rows = [r for r in STUDY["single"] if r["state"] == state]
        shape = dict(marker=marker, markersize=6, markerfacecolor=face, markeredgecolor=colour)
        shape |= dict(color=colour, linestyle=style, linewidth=1.5)
        (drawn,) = left.plot([r["n"] for r in rows], [r["factor"] for r in rows], **shape)
        drawn.set_label(f"{words}: {state}" + (" tension" if state != "plane strain" else ""))
        entries.insert(0, drawn)
    left.axhline(growth.EDGE_CRACK, color=look.MUTED, linewidth=1.1, linestyle=":")
    entries.append(look.line("dotted: elastic, $(K/\\sigma)^2/a$", look.MUTED, ":", 1.1))
    look.key(left, *entries)
    left.set_xlim(0, 12.8)
    left.set_ylim(0, 14)
    left.set_xlabel("Creep exponent, $n$")
    left.set_ylabel("Relative driving length, $R/a$")
    left.set_title("(a) Single crack", loc="left")
    grid = np.geomspace(0.8, 60, 300)
    looks = ((N, look.ACCENT, "-", "o", look.ACCENT), (1.0, look.MUTED, "--", "s", "white"))
    entries = []
    for exponent, colour, style, marker, face in looks:
        rows = [
            r
            for r in STUDY["spaced"]
            if (r["state"], r["n"]) == ("uniaxial", exponent)
            and (exponent == N or r["spacing_over_depth"].is_integer())  # not two at almost 8
        ]
        limit = np.minimum(SINGLE["uniaxial", exponent], STRIP["uniaxial", exponent] * grid)
        right.plot(grid, limit, color=colour, linewidth=1.5, linestyle=style)
        right.plot(
            [r["spacing_over_depth"] for r in rows],
            [r["length_over_depth"] for r in rows],
            linestyle="none",
            marker=marker,
            markersize=6,
            markerfacecolor=face,
            markeredgecolor=colour,
        )
        words = ("filled", "solid") if face != "white" else ("open", "dashed")
        shape = "circle" if marker == "o" else "square"
        entries += [
            look.mark(
                f"{words[0]} {shape}: finite elements, $n = {exponent:g}$",
                colour,
                marker,
                empty=face == "white",
            ),
            look.line(f"{words[1]}: smaller limit, $n = {exponent:g}$", colour, style, 1.5),
        ]
    look.key(right, *entries)
    right.set_xscale("log")
    right.set_yscale("log")
    right.set_xlim(0.8, 60)
    right.set_ylim(0.25, 8)
    _plain(right.xaxis, (1, 2, 4, 8, 16, 48))
    _plain(right.yaxis, (0.25, 0.5, 1, 2, 4, 8))
    right.set_xlabel("Relative spacing, $s/a$")
    right.set_title("(b) Array, uniaxial tension", loc="left")
    return fig


def depth():
    """Depth against growth load with a step in ductility, and with neighbouring cracks."""
    fig, (left, right) = look.figure(0.56, 2, sharey=True)
    edge, highest = 0.144, 3.2
    unit = Crack().load(FIRST, edge, edge)
    depths = np.unique(np.append(np.geomspace(FIRST, highest * edge, 160), edge))

    def draw(ax, crack: Crack, style: str, colour: str, width: float) -> None:
        loads = [0.0, *(crack.load(FIRST, a, edge) / unit for a in depths[1:])]
        ax.plot(loads, depths / edge, style, color=colour, linewidth=width)

    draw(left, Crack(bulk=BRITTLE / M**Q), ":", look.MUTED, 1.6)
    draw(left, Crack(), "-", look.ACCENT, 2.0)
    draw(left, Crack(layer=DUCTILE, ratio=1.0), "--", look.MUTED, 1.6)
    look.key(
        left,
        look.line("dotted: layer ductility and stress throughout", look.MUTED, ":", 1.6),
        look.line("solid: layer, then bulk", look.ACCENT),
        look.line("dashed: bulk throughout", look.MUTED, "--", 1.6),
    )
    left.set_ylabel("Relative depth, $a/t_L$")
    left.set_title("(a) Single crack", loc="left")
    draw(right, Crack(), "-", look.ACCENT, 2.0)
    draw(right, array(FAR), "-.", look.MUTED, 1.8)
    draw(right, array(NEAR), "--", look.CONTEXT, 1.8)
    look.key(
        right,
        look.line("solid: single crack", look.ACCENT),
        look.line(f"dash-dotted: array, $s = {FAR / edge:.1f}\\,t_L$", look.MUTED, "-.", 1.8),
        look.line(f"dashed: array, $s = {NEAR / edge:.1f}\\,t_L$", look.CONTEXT, "--", 1.8),
    )
    right.set_title("(b) Layer and bulk, with neighbours", loc="left")
    for ax in (left, right):
        ax.axhspan(0, 1, color=look.LAYER_SHADE, linewidth=0, zorder=0)
        ax.text(19.6, 0.06, "layer", color=look.MUTED, ha="right", va="bottom")
        ax.set_xlim(0, 20)
        ax.set_ylim(0, highest)
        ax.set_xlabel(r"Relative growth load, $\Lambda/\Lambda_L$")
    return fig


def strong(f: Facts):
    """K of a crack that has penetrated a layer of higher strength, over K without the layer."""
    fig, ax = look.figure(0.58)
    end = f.results["fracture"]
    strength = end["strength_ratio"]
    x = np.linspace(1, 4.05, 200)

    def points(rows: str) -> list[tuple[float, float]]:
        found = [(r["depth_over_layer"], r["over_uniform"] ** 0.5) for r in STUDY[rows]]
        return [(a, value) for a, value in found if a > 1]

    cases = (
        (
            strength,
            points("layered, at yield"),
            (look.ACCENT, "-", ":", "o", look.ACCENT),
            (1.62, 2.22, f"$M = {strength:.1f}$, at yield"),
        ),
        (
            M,
            points("layered"),
            (look.MUTED, "--", "-.", "s", "white"),
            (2.2, 1.205, f"$M = {M:.2f}$, in creep"),
        ),
    )
    entries = []
    for m, computed, (colour, bound, exact, marker, face), (at, high, words) in cases:
        ax.plot(x, 1 + (m - 1) / x, color=colour, linewidth=2.0, linestyle=bound)
        share = [(r["depth_over_layer"], 1 + (m - 1) * r["share"]) for r in end["layer_share"]]
        ax.plot(*zip(*share, strict=True), color=colour, linewidth=1.4, linestyle=exact)
        ax.plot(
            *zip(*computed, strict=True),
            linestyle="none",
            marker=marker,
            markersize=6,
            markerfacecolor=face,
            markeredgecolor=colour,
        )
        ax.text(at, high, words, color=colour)
        names = (
            ("solid", "dotted", "filled circle")
            if bound == "-"
            else (
                "dashed",
                "dash-dotted",
                "open square",
            )
        )
        entries += [
            look.line(f"{names[0]}: bound, $M = {sig(m, 3 if m < 2 else 2)}$", colour, bound),
            look.line(
                f"{names[1]}: exact, elastic, $M = {sig(m, 3 if m < 2 else 2)}$", colour, exact, 1.4
            ),
            look.mark(
                f"{names[2]}: finite elements, $M = {sig(m, 3 if m < 2 else 2)}$",
                colour,
                marker,
                empty=face == "white",
            ),
        ]
    look.key(ax, *entries, ncols=2, columnspacing=1.5)
    ax.set_xlim(1, 4.1)
    ax.set_ylim(0.95, 2.85)
    ax.set_xlabel("Relative depth of the crack, $a/t_L$")
    ax.set_ylabel(r"$K / (Y \sigma \sqrt{\pi a})$")
    return fig


def published_tests(f: Facts):
    """Left: predicted against measured depth. Right: depth against growth load. With the values
    of every test as rows for a data file."""
    fig, (left, right) = look.figure(0.74, 2)
    t, data, found = f.tests, TESTS, variants()
    near, far = found["array"]
    (alone,), (advised,) = found["single"], found["single, equivalent"]
    equal = np.array([0.03, 9.0])
    left.fill_between(equal, equal / 2, equal * 2, color=look.BAND, linewidth=0)
    left.plot(equal, equal, color=look.MUTED, linewidth=0.9, linestyle="--")
    across, up = (0.045, 0.55), (0.045, 3.0)
    for predicted, marker, face, size in (
        (far, "o", "white", 6),
        (near, "o", look.ACCENT, 4.6),
        (advised, "^", look.CONTEXT, 4),
    ):
        assert across[0] < data.deepest.min() and data.deepest.max() < across[1]
        assert up[0] < predicted.min() and predicted.max() < up[1], "every test is in the figure"
        left.plot(
            data.deepest,
            predicted,
            linestyle="none",
            marker=marker,
            markersize=size,
            markerfacecolor=face,
            markeredgecolor=look.ACCENT if marker == "o" else look.MUTED,
            markeredgewidth=0.9,
        )
    look.key(
        left,
        look.mark(f"filled circle: array, $s$ = {NEAR:.2g} mm", look.ACCENT),
        look.mark(f"open circle: array, $s$ = {FAR:.2g} mm", look.ACCENT, empty=True),
        look.mark("triangle: single crack, with $a_c$", look.CONTEXT, "^"),
        look.line("dashed: predicted equals measured", look.MUTED, "--", 0.9),
        look.area("shaded: within a factor of two", look.BAND),
    )
    left.set_xscale("log")
    left.set_yscale("log")
    left.set_xlim(*across)
    left.set_ylim(*up)
    _plain(left.xaxis, (0.05, 0.1, 0.2, 0.4))
    _plain(left.yaxis, (0.05, 0.1, 0.2, 0.5, 1, 2))
    left.set_xlabel("Measured depth of the deepest crack (mm)")
    left.set_ylabel("Predicted depth (mm)")
    left.set_title("(a) Predicted and measured depth", loc="left")

    unit, edge = LOADS.min(), 0.144
    for crack, style, colour, highest in (
        (array(NEAR), "-", look.ACCENT, 0.5),
        (array(FAR), "-.", look.CONTEXT, 0.6),
        (Crack(), ":", look.ACCENT, 1.0),
    ):
        depths = np.unique(np.append(np.geomspace(FIRST, highest, 120), edge))
        loads = [0.0, *(crack.load(FIRST, a, edge) / unit for a in depths[1:])]
        right.plot(loads, depths, style, color=colour, linewidth=1.7)
    fit = t["line"]["thick"]
    line = [fit["start"], fit["start"] + fit["slope"] * 8.6 * unit]
    right.plot([0, 8.6], line, color=look.MUTED, linewidth=1.1, linestyle="--")
    for chosen, marker, face in ((data.thick, "o", look.ACCENT), (~data.thick, "s", "white")):
        right.plot(
            LOADS[chosen] / unit,
            data.deepest[chosen],
            linestyle="none",
            marker=marker,
            markersize=6,
            markerfacecolor=face,
            markeredgecolor=look.ACCENT if marker == "o" else look.MUTED,
        )
    look.key(
        right,
        look.mark("filled circle: tests, 0.14 mm layers", look.ACCENT),
        look.mark("open square: tests, thinner layers", look.MUTED, "s", empty=True),
        look.line("dashed: linear fit to the circles", look.MUTED, "--", 1.1),
        look.line(f"solid: array, $s$ = {NEAR:.2g} mm", look.ACCENT, width=1.7),
        look.line(f"dash-dotted: array, $s$ = {FAR:.2g} mm", look.CONTEXT, "-.", 1.7),
        look.line("dotted: single crack", look.ACCENT, ":", 1.7),
    )
    right.set_xlim(0, 8.7)
    right.set_ylim(0, 0.8)
    right.set_xlabel(r"Relative growth load, $\Lambda/\Lambda_{\min}$")
    right.set_ylabel("Depth of the deepest crack (mm)")
    right.set_title("(b) Depth against growth load", loc="left")

    head = ("layer_mm", "stress_MPa", "creep_strain", "hours", "growth_load", "deepest_mm")
    head += ("mean_mm", "array_0.42_mm", "array_0.83_mm", "single_mm")
    head += ("single_from_interface_with_a_c_mm",)
    columns = (data.layer, data.stress, data.strain, data.hours, LOADS, data.deepest, data.mean)
    rows = zip(*columns, near, far, alone, advised, strict=True)
    return fig, [head, *(tuple(f"{value:.6g}" for value in row) for row in rows)]


def figures(paper: Context) -> dict[str, object]:
    f = Facts(paper.results)
    return {
        "fig-1": model(),
        "fig-2": dwell(f),
        "fig-3": driving(),
        "fig-4": depth(),
        "fig-5": strong(f),
        "fig-6": published_tests(f),
    }
