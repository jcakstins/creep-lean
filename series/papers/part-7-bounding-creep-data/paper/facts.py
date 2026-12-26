"""Numbers that more than one section quotes, each worked out once from the stored results."""

from __future__ import annotations

import json
import tomllib
from collections.abc import Iterable
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path

import numpy as np
from paperkit import Context, sig

from part7.carburised import LAYER_SLOWER, OPEN
from part7.tube_tests import N155_THICK

AT_CORNER, FAR = "hoop strain at the corner", "hoop strain far from the branch"
CREPT = "accumulated creep strain at the corner"
QUANTITIES = (AT_CORNER, CREPT, FAR)


def percent(share: float) -> str:
    """A share such as 0.034 in whole percent, and with one digit below 1 %."""
    return sig(100 * share, 1) if 100 * share < 0.95 else f"{100 * share:.0f}"


def span(shares: Iterable[float]) -> str:
    """The range of some shares in percent: "2 to 11"."""
    shares = list(shares)
    low, high = percent(min(shares)), percent(max(shares))
    return low if low == high else f"{low} to {high}"


def thousands(value: int) -> str:
    return f"{value:,}".replace(",", " ")


def over(row: dict) -> float:
    """By what share the bound of this row exceeds a material that exists."""
    return row["bound"] / row["worst material found"] - 1


@dataclass(frozen=True)
class Limit:
    """What a quantity tends to for ever smaller elements, by Richardson's extrapolation. Each finer
    mesh changes the quantity less, by the `factors`. The extrapolation takes the smallest, which
    puts the limit farthest away. `short` says by what part of it, in percent, the mesh of the study
    falls short."""

    limit: float
    factors: list[float]
    short: float


@dataclass(frozen=True)
class Facts:
    results: dict
    pipe_runs: dict
    shape: dict  # of the pipe with a branch, in mm

    # the band of the carburised layer

    layer_width = f"{round(OPEN**2, -3):.0f}"
    slowest_layer = f"1\\/{LAYER_SLOWER * OPEN:.0f}"

    # the section and the plate

    def fibre(self, exponent: int, k: float) -> str:
        """How much more the first of three fibres creeps than in the fast run, in percent."""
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
        """The worst material over the fast run at the least stressed face, for the factor 2."""
        (row,) = (
            r
            for r in self.close
            if (r["factor"], r["quantity"]) == (2.0, "strain of the least stressed face")
        )
        return row["worst material found"] / row["fast run"]

    # the pipe with a branch

    @property
    def pipe(self) -> dict:
        return self.pipe_runs["bounds"]

    @property
    def pipe_rate(self) -> str:
        mantissa, exponent = f"{self.pipe['rate at 240 MPa per hour']:.2e}".split("e")
        return f"${mantissa} dot 10^({int(exponent)})$"

    def row(self, factor: float, quantity: str) -> dict:
        """What was found for this scatter and quantity, with the bound that the search gave."""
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
        """By how many percent the worst material exceeds the fast run at the corner."""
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
        """By how much the strain far from the branch differs between the meshes, in %."""
        values = [row["middle run"][FAR] for row in self.meshes]
        return sig(100 * (max(values) / min(values) - 1), 1)

    @property
    def rise(self) -> str:
        """By how much the corner strain rises from the mesh of the study to the finest, in %."""
        fine, study = (row["middle run"][AT_CORNER] for row in (self.meshes[-1], self.study_mesh))
        return sig(100 * (fine / study - 1), 1)

    @property
    def ratio_moves(self) -> str:
        """How far bound over middle run moves over the meshes, in %, rounded up."""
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
        """By what share the usual estimate, a wall of fast metal without a layer and the ductility
        of the part, is below a material that exists."""
        return [1 - r["no layer, fast metal"] / r["worst material found"] for r in self.bending]

    @property
    def far_missed(self) -> str:
        """By how many percent the damage at the far face exceeds the usual estimate, when the layer
        creeps as measured and the metal is fast."""
        row = self.wall(200.0, "is free to bend")["the far face"]
        return percent(row["measured layer, fast metal"] / row["no layer, fast metal"] - 1)

    @property
    def early_excess(self) -> float:
        rows = self.results["carburised wall"]["at 200 MPa over time"]
        return max(over(row) for row in rows if row["hours"] == 1000)

    def better(self, where: str) -> list[float]:
        """The bounds with the data at hand, with better data of the layer, and of the metal."""
        rows = self.results["carburised wall"]["better data at 200 MPa"]
        return [row["bound"] for row in rows if row["damage of"] == where]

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
        """The fast curve of the sheet of Haynes 25 over its slow one."""
        ratios = self.tubes[0]["each tube"]["slow run over fast run"]
        return f"{1 / float(np.mean(ratios)):.0f}"

    @property
    def relaxation(self) -> dict:
        return self.results["relaxation tests"]


def facts(paper: Context) -> Facts:
    stored = Path(__file__).with_name("pipe.json").read_text(encoding="utf-8")
    shape = paper.sources.folder / "numerics" / "mesh" / "branch.toml"
    return Facts(
        paper.results, json.loads(stored), tomllib.loads(shape.read_text(encoding="utf-8"))
    )
