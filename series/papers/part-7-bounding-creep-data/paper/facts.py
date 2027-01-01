"""Numbers that more than one section quotes, each worked out once from the stored results."""

from __future__ import annotations

import json
import math
import tomllib
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from functools import cached_property
from importlib.resources import files
from itertools import combinations
from pathlib import Path

import numpy as np
from paperkit import Context, sig

from part7.calculix import Model
from part7.carburised import (
    BULK_DUCTILITY,
    BULK_MODULUS,
    EXPONENT,
    LAYER,
    LAYER_DUCTILITY,
    LAYER_SLOWER,
    OPEN,
    Wall,
    amplification,
    homogeneous_rate,
)
from part7.tube_tests import N155_THICK
from pipe import CORNER, REACH

AT_CORNER, FAR = "hoop strain at the corner", "hoop strain far from the branch"
CREPT = "accumulated creep strain at the corner"
QUANTITIES = (AT_CORNER, CREPT, FAR)
FLANK, BELOW, EDGE = (
    "layer at the flank",
    "metal below the flank",
    "metal at the edge of the bores",
)
REGIONS = {
    FLANK: "Layer at the flank",
    BELOW: "Bulk below the flank",
    EDGE: "Bulk at the edge of the bores",
}
"""The names that the paper prints for these regions."""
STRAIGHT, BENDS = "stays straight", "is free to bend"
BRITTLER = BULK_DUCTILITY / LAYER_DUCTILITY
"""The damage of the layer over that of the bulk at equal creep strain."""


def straight_rate(share: float, layer: float = amplification(LAYER_SLOWER)) -> float:
    """The creep rate of a straight wall over that of the bulk material alone, statement O1, for a
    layer with this amplification."""
    return (1 + layer / EXPONENT * share) ** -EXPONENT


def share_that_matters(layer: float, support: str, change: float = 0.1) -> float:
    """The area fraction from which a layer with this amplification changes the creep of the bulk
    by `change`: a decrease if the wall remains straight, statement O1, and an increase, as the mean
    over the farthest sixth, if it is free to bend, statement O3."""
    if support == STRAIGHT:
        return amplification(1 / (1 - change)) / layer
    return change / (1.5 * layer)


def percent(share: float) -> str:
    """A share such as 0.034 in whole percent, and with one digit below 1 %."""
    return sig(100 * share, 1) if 100 * share < 0.95 else f"{100 * share:.0f}"


def span(shares: Iterable[float]) -> str:
    """The range of some shares in percent: "2 to 11"."""
    shares = list(shares)
    low, high = percent(min(shares)), percent(max(shares))
    return low if low == high else f"{low} to {high}"


def upper(value: float, digits: int = 2) -> str:
    """A positive `value` to `digits` significant figures, rounded up: for "at most"."""
    unit = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.ceil(value / unit - 1e-9) * unit, digits)


def thousands(value: int) -> str:
    return f"{value:,}".replace(",", "\u00a0")


def over(row: dict) -> float:
    """The fraction by which the bound of this row exceeds the most adverse material found."""
    return row["bound"] / row["worst material found"] - 1


@dataclass(frozen=True)
class Limit:
    """The limit of a quantity for vanishing element size, by Richardson's extrapolation. The change
    between successive meshes decreases by the `factors`. The extrapolation uses the smallest, which
    gives the most distant limit. `short` is the difference between the limit and the mesh used in
    the analyses, in percent of the limit."""

    limit: float
    factors: list[float]
    short: float


def redistribution_time(stress: float) -> float:
    """The hours in which the bulk creeps by its elastic strain at this stress."""
    return stress / (BULK_MODULUS * homogeneous_rate(stress))


def hours(value: float) -> str:
    """A time in hours to two digits, with a space at each thousand that no line may break at."""
    return f"{float(sig(value, 2)):,.0f}".replace(",", "\N{NO-BREAK SPACE}")


@dataclass(frozen=True)
class Facts:
    results: dict
    pipe_runs: dict
    shape: dict  # of the pipe with a branch, in mm
    tube_runs: dict
    tube_shape: dict  # of the boiler tube with a branch, in mm

    # the band of the carburised layer

    layer_width = f"{round(OPEN**2, -3):.0f}"
    slowest_layer = f"1\\/{LAYER_SLOWER * OPEN:.0f}"

    # the section and the plate

    def fibre(self, exponent: int, k: float) -> str:
        """The increase of the creep rate of fibre 1 of three over the fast solution, in %."""
        (row,) = (
            r for r in self.results["three fibres"] if (r["exponent"], r["k"]) == (exponent, k)
        )
        return f"{100 * (row['creep rate over that of the fast run'] - 1):.0f}"

    @cached_property
    def close(self) -> list[dict]:
        return [row for rows in self.results["one run"].values() for row in rows]

    @property
    def close_excess(self) -> list[float]:
        return [over(row) for row in self.close]

    @property
    def least(self) -> float:
        """The largest strain found over the fast solution at the least stressed face, F = 2."""
        (row,) = (
            r
            for r in self.close
            if (r["factor"], r["quantity"]) == (2.0, "strain of the least stressed face")
        )
        return row["worst material found"] / row["fast run"]

    @property
    def plate(self) -> str:
        """The elements of the plate with a hole: "240 tetrahedra"."""
        (name,) = (name for name in self.results["one run"] if name.startswith("plate"))
        return name.split(", ")[1]

    # the pipe with a branch

    @cached_property
    def pipe_edges(self) -> tuple[float, float]:
        """The edges of its elements in mm: half of those near the corner are shorter than the
        first number, and none in the part is longer than the second."""
        solid = Model.read(files("part7") / "pipe.inp").solid
        ends = np.concatenate([solid.cells[:, pair] for pair in combinations(range(4), 2)])
        ends = solid.nodes[np.unique(np.sort(ends, axis=1), axis=0)]
        length = np.linalg.norm(ends[:, 0] - ends[:, 1], axis=1)
        near = np.linalg.norm(ends.mean(axis=1) - CORNER, axis=1) < REACH
        return float(np.median(length[near])), float(length.max())

    @property
    def pipe(self) -> dict:
        return self.pipe_runs["bounds"]

    @property
    def pipe_rate(self) -> str:
        mantissa, exponent = f"{self.pipe['rate at 240 MPa per hour']:.2e}".split("e")
        return f"${mantissa} dot 10^({int(exponent)})$"

    def row(self, factor: float, quantity: str) -> dict:
        """The results for this scatter and quantity, with the optimised bound."""
        parts = (self.pipe["rows"], self.pipe_runs["search"]["rows"])
        case = {"factor": factor, "quantity": quantity}
        rows = [r for part in parts for r in part if case.items() <= r.items()]
        assert len(rows) == len(parts)
        return {k: v for r in rows for k, v in r.items()}

    @property
    def pipe_excess(self) -> dict[float, list[float]]:
        return {
            factor: [over(self.row(factor, quantity)) for quantity in QUANTITIES]
            for factor in (1.2, 2.0)
        }

    @property
    def pipe_excess_without_search(self) -> dict[float, list[float]]:
        return {
            factor: [
                row["bound without a search"] / row["worst material found"] - 1
                for row in (self.row(factor, quantity) for quantity in QUANTITIES)
            ]
            for factor in (1.2, 2.0)
        }

    @property
    def beyond_fast(self) -> dict[float, str]:
        """The excess of the largest strain found over the fast solution at the corner, in %."""
        rows = {factor: self.row(factor, AT_CORNER) for factor in (1.2, 2.0)}
        return {f: percent(r["worst material found"] / r["fast run"] - 1) for f, r in rows.items()}

    @property
    def by_calculix(self) -> dict[str, float]:
        found = self.pipe["middle run by CalculiX"]
        return {quantity: values["error removed"] for quantity, values in found.items()}

    # its meshes, from coarse to fine

    @property
    def meshes(self) -> list[dict]:
        return self.pipe_runs["meshes"]["rows"]

    @property
    def lame(self) -> float:
        return self.pipe_runs["meshes"]["by the equations of Lame"]

    @property
    def study_mesh(self) -> dict:
        (row,) = (row for row in self.meshes if row["scale"] == 1.0)
        return row

    @property
    def elements(self) -> str:
        return thousands(self.study_mesh["elements"])

    @property
    def unknowns(self) -> str:
        return thousands(self.study_mesh["unknown displacements"])

    @property
    def volume_error(self) -> str:
        return sig(1e6 * abs(self.study_mesh["volume"] / self.meshes[-1]["volume"] - 1), 1)

    @cached_property
    def converged(self) -> dict[str, Limit]:
        limits = {}
        for quantity in (AT_CORNER, CREPT):
            values = np.array([row["middle run"][quantity] for row in self.meshes])
            changes = np.diff(values)
            factors = changes[:-1] / changes[1:]
            assert min(factors) > 1, f"{quantity} does not settle on the finer meshes"
            limit = values[-1] + changes[-1] / (min(factors) - 1)
            short = 100 * (1 - self.study_mesh["middle run"][quantity] / limit)
            limits[quantity] = Limit(float(limit), [float(x) for x in factors], float(short))
        return limits

    @property
    def far_moves(self) -> str:
        """The difference of the strain remote from the branch between the meshes, in %."""
        values = [row["middle run"][FAR] for row in self.meshes]
        return sig(100 * (max(values) / min(values) - 1), 1)

    @property
    def rise(self) -> str:
        """The increase of the corner strain from the mesh in use to the finest mesh, in %."""
        fine, study = (row["middle run"][AT_CORNER] for row in (self.meshes[-1], self.study_mesh))
        return sig(100 * (fine / study - 1), 1)

    @property
    def ratio_moves(self) -> str:
        """The change of bound over reference solution between the meshes, in %, rounded up."""
        moves = []
        for index, quantity in enumerate((AT_CORNER, CREPT)):
            ratios = [
                row["bounds"][index]["bound without a search"] / row["middle run"][quantity]
                for row in self.meshes
                if "bounds" in row
            ]
            moves.append(100 * (max(ratios) / min(ratios) - 1))
        return f"{np.ceil(10 * max(moves)) / 10:.1f}"

    # the carburised wall

    def wall(self, tension: float, support: str) -> dict[str, dict]:
        """The rows of the wall under this tension, by the part whose damage they give."""
        rows = self.results["carburised wall"]["rows"]
        return {r["damage of"]: r for r in rows if (r["tension"], r["wall"]) == (tension, support)}

    @property
    def bending(self) -> list[dict]:
        rows = self.results["carburised wall"]["rows"]
        return [row for row in rows if row["wall"] == "is free to bend"]

    @property
    def wall_excess(self) -> list[float]:
        return [over(row) for row in self.bending]

    @property
    def wall_missed(self) -> list[float]:
        """The fraction by which the homogeneous assessment, a wall without a layer with the highest
        creep rate and the ductility of the region, is below the most adverse material found."""
        return [1 - r["no layer, fast metal"] / r["worst material found"] for r in self.bending]

    @property
    def wall_case(self) -> str:
        """The wall, the stresses and the times of these rows, the highest stress for the shortest
        time."""
        stresses = [row["tension"] for row in self.bending]
        times = [int(row["hours"]) for row in self.bending]
        return (
            f"{Wall(0.0, straight=False).thickness:g} mm wall with a layer of {LAYER:g} mm, free "
            f"to bend, at {min(stresses):.0f} to {max(stresses):.0f} MPa for "
            f"{thousands(max(times))} to {thousands(min(times))} hours"
        )

    def thin_layer(self, tension: float, layer: str) -> dict:
        """The damage of a thin layer by the solution of the wall and from the strain of the bulk
        alone, for a layer that creeps "as fast as the bulk" or at the "measured rate"."""
        case = {"tension": tension, "layer": layer}
        rows = self.results["carburised wall"]["a thin layer after the bulk"]
        (row,) = (r for r in rows if case.items() <= r.items())
        return row

    @property
    def far_missed(self) -> str:
        """The excess of the damage at the opposite face over the homogeneous assessment, in %, for
        the measured creep rate of the layer and the highest creep rate of the bulk."""
        row = self.wall(200.0, "is free to bend")["the far face"]
        return percent(row["measured layer, fast metal"] / row["no layer, fast metal"] - 1)

    @property
    def early_excess(self) -> float:
        rows = self.results["carburised wall"]["at 200 MPa over time"]
        return max(over(row) for row in rows if row["hours"] == 1000)

    def better(self, where: str) -> list[float]:
        """The bounds for the present data, for a narrower band of the layer, and of the bulk."""
        rows = self.results["carburised wall"]["better data at 200 MPa"]
        return [row["bound"] for row in rows if row["damage of"] == where]

    # at which share of a wall a layer matters

    @property
    def shares(self) -> dict:
        return self.results["carburised wall"]["by area share"]

    def share_row(self, share: float, support: str, hours: float, layer: str = "all") -> dict:
        case = {"wall": support, "hours": hours, "layer": layer}
        (row,) = (
            r for r in self.shares["rows"] if case.items() <= r.items() and r["share"] == share
        )
        return row

    @property
    def bulk_threshold(self) -> dict[str, float]:
        return self.shares["share at which the damage of the metal changes by 10 %"]

    @property
    def layer_threshold(self) -> dict[str, float]:
        return self.shares["share above which the layer has less damage than metal alone"]

    @property
    def bars(self) -> list[dict]:
        return self.results["carburised bars"]

    @property
    def bar_groups(self) -> tuple[dict, list[dict], dict]:
        """The hollow bar, the solid bars with the deeper layer, and the one with the thinner."""
        hollow, *solid, thin = self.bars
        return hollow, solid, thin

    @property
    def shares_that_matter(self) -> dict[str, list[float]]:
        """The area fractions from which a layer changes the creep of the bulk by 10 %, one for each
        bar except that with the thinner layer."""
        hollow, solid, _ = self.bar_groups
        layers = [bar["amplification of the layer"] for bar in (hollow, *solid)]
        return {
            support: [share_that_matters(layer, support) for layer in layers]
            for support in (STRAIGHT, BENDS)
        }

    # loads that come and go

    @property
    def dwell_spread(self) -> dict[str, float]:
        """The ratio of the creep strains for the highest and the lowest creep rate in a dwell from
        200 MPa, by support."""
        strains = self.results["real loads"]["one dwell"]["creep strain at 200 MPa, %"]
        return {name: fast[-1] / slow[-1] for name, (slow, _, fast) in strains.items()}

    def fixed_length_spread(self, stress: float) -> float:
        """The same for a bar at a fixed length from another stress."""
        dwell = self.results["real loads"]["one dwell"]
        return dwell["fast over slow"]["Z = 1"][dwell["stress at the start"].index(stress)]

    @property
    def relaxation_spread(self) -> tuple[float, float]:
        """The same for the relaxation tests of the steel X20Cr13, the smallest and the largest over
        the tests. The creep strain is the decrease of the stress over the modulus."""
        spreads = []
        for run in self.relaxation["runs"]:
            low, high = run["no delayed strain"]["last limits"]
            spreads.append((run["first stress"] - low) / (run["first stress"] - high))
        return min(spreads), max(spreads)

    @property
    def heated_plates(self) -> tuple[list[float], dict[float, float]]:
        """The fraction by which the bound exceeds the most adverse material found: for a known
        yield stress, and by the difference between its limits."""
        rows = self.results["real loads"]["heated plate that yields"]
        spread = [round(row["yield stress, highest over least"] - 1, 2) for row in rows]
        known = [over(row) for row, wide in zip(rows, spread, strict=True) if not wide]
        return known, {wide: over(r) for r, wide in zip(rows, spread, strict=True) if wide}

    def heated_rows(self, dwells: int) -> list[tuple[str, dict]]:
        """The parts of the carburised wall and their rows, with a thermal stress."""
        rows = self.results["real loads"]["heated carburised wall"]
        return [(row["damage of"], row) for row in rows if row["dwells"] == dwells]

    # the boiler tube with a branch

    @property
    def cases(self) -> dict[str, dict]:
        """The solutions with individual property changes of the layer."""
        return self.tube_runs["properties"]

    def tube_damage(self, case: str, site: str) -> float:
        return self.cases[case]["damage"][site]

    def tube_times(self, case: str, site: str) -> float:
        """The damage of a region over that of the tube without carburisation."""
        return self.tube_damage(case, site) / self.tube_damage("nothing", site)

    @property
    def depths(self) -> list[dict]:
        return self.tube_runs["depths"]

    def tube_creep(self, row: dict, site: str) -> float:
        """The creep strain with a layer of this depth over that without one."""
        harm = row["with"]["damage"][site] / row["without"]["damage"][site]
        return harm / BRITTLER if site == FLANK else harm

    def depth_where(self, ratio: Callable[[dict], float]) -> float:
        """The depth of the layer in mm at which this ratio, which falls with the depth, is one, by
        interpolation of its logarithm."""
        logs = [np.log(ratio(row)) for row in self.depths]
        assert logs[0] > 0 > logs[-1] and np.all(np.diff(logs) < 0)
        return float(np.interp(0, logs[::-1], [row["depth"] for row in self.depths][::-1]))

    @property
    def critical_depth(self) -> float:
        """Up to this depth the layer at the flank has more damage than the edge of the bores."""
        return self.depth_where(lambda r: r["with"]["damage"][FLANK] / r["with"]["damage"][EDGE])

    @property
    def harmless_depth(self) -> float:
        """From this depth on the layer has less damage than uncarburised material."""
        return self.depth_where(
            lambda r: r["with"]["damage"][FLANK] / r["without"]["damage"][FLANK]
        )

    @property
    def tube_bounds(self) -> dict[str, dict]:
        """The bounds on the damage of the layer at the flank and of the edge of the bores."""
        return self.tube_runs["bounds"]

    def dwells(self, pressure: float, count: int) -> dict:
        """The boiler tube at this multiple of the service pressure, for this number of dwells."""
        case = {"pressure": pressure, "dwells": count}
        (row,) = (r for r in self.tube_runs["dwells"] if case.items() <= r.items())
        return row

    @property
    def tube_by_calculix(self) -> dict[str, float]:
        """The damage without yielding by CalculiX. The error of its backward Euler steps is
        proportional to their size, so twice the finer solution less the coarser one removes it."""
        coarse, fine = self.tube_runs["calculix"]["damage without yield"].values()
        return {site: 2 * fine[site] - coarse[site] for site in fine}

    @property
    def tube_meshes(self) -> list[dict]:
        return self.tube_runs["meshes"]

    @property
    def time_step_change(self) -> str:
        """By how much finer time steps change the damage of a region of the boiler tube at the
        most, in %, rounded up to one digit."""
        usual, *finer = self.tube_runs["steps"].values()
        most = max(abs(row[site] / usual[site] - 1) for row in finer for site in usual)
        unit = 10 ** np.floor(np.log10(100 * most))
        return f"{np.ceil(100 * most / unit) * unit:g}"

    # published tests

    @property
    def tubes(self) -> list[dict]:
        return self.results["published tests"]["strain at failure"]

    @property
    def thick_ratio(self) -> float:
        """The outside over the inside diameter of the thick tubes of N-155."""
        return float(N155_THICK.ratio[0])

    @property
    def thick_exponent(self) -> float:
        return self.results["published tests"]["N-155, band from thin tubes"]["exponent"]

    @property
    def worst_tube(self) -> str:
        return sig(max(row["greatest measured over fast run"] for row in self.tubes), 2)

    @property
    def sheet_width(self) -> str:
        """The upper curve of the band of the Haynes 25 sheet over the lower one."""
        ratios = self.tubes[0]["each tube"]["slow run over fast run"]
        return f"{1 / float(np.mean(ratios)):.0f}"

    @property
    def thin_tube_width(self) -> str:
        """The same for the band of the thin tubes of N-155."""
        ratios = self.tubes[2]["each tube"]["slow run over fast run"]
        return sig(1 / float(np.mean(ratios)), 2)

    @property
    def relaxation(self) -> dict:
        return self.results["relaxation tests"]


def facts(paper: Context) -> Facts:
    here, meshes = Path(__file__).parent, paper.sources.folder / "numerics" / "mesh"
    runs = [json.loads((here / f"{name}.json").read_text("utf-8")) for name in ("pipe", "tube")]
    shapes = [tomllib.loads((meshes / f"{x}.toml").read_text("utf-8")) for x in ("pipe", "tube")]
    return Facts(paper.results, runs[0], shapes[0], runs[1], shapes[1])
