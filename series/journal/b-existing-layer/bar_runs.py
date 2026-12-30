"""The section of a uniform layer and a bulk that yields, for the straight wall of the boiler steel
and for the test bars, and the creep strain of the test cast in cycles with dwells of given length.
It writes bar_runs.json next to this file.

uv run --locked python b-existing-layer/bar_runs.py    # a few seconds

No technical paper has these cases. Layer and bulk keep one strain, and the load is constant. The
tensile curve of the bulk is assumed, because neither source of the material data gives one: elastic
up to the 0.2 % proof stress with a straight line above it, or a smooth curve through the proof
stress. The layer is elastic up to its proof stress and perfectly plastic there."""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from part1 import dwell, type_316h
from part1.materials import Material
from part5 import cyclic
from part7 import carburised as c
from part8.bars import Bars

TARGET = Path(__file__).with_suffix(".json")
PAPERS = Path(__file__).resolve().parents[2] / "papers"
HARDENING = (2e3, 5e3, 20e3)  # MPa per unit of plastic strain, assumed
LOADS = (100.0, 120.0, 140.0, 160.0, 200.0)  # MPa, of the wall
TIMES = (30_000.0, 100_000.0, 250_000.0)  # hours, of the wall
WALL = c.LAYER / 3.0  # the area fraction of the layer in a wall of 3 mm
SWEEP = np.arange(80.0, 200.5, 2.5)  # MPa, of the wall in the figure
BAR = 240.0  # MPa, of the bar in the figure
DWELLS = (1_000.0, 10_000.0)  # hours
STIFFEST = 1.52  # the highest modulus ratio reported for the layer
SMOOTH = (5.0, 8.0, 12.0)  # exponents of the smooth tensile curve, assumed
PRIMARY = (1e-4, 5e-4, 2e-3)  # primary creep strains at the mean stress, assumed
FADES = 300.0  # hours, the time constant of the primary creep, assumed


@dataclass(frozen=True)
class Line:
    """A tensile curve: elastic up to `proof` in MPa, then a straight line. `hardening` in MPa is
    the increase of the yield stress per unit of plastic strain."""

    proof: float
    hardening: float

    def plastic(self, stress: float) -> float:
        """The plastic strain on first loading to this stress."""
        return max(stress - self.proof, 0.0) / self.hardening

    def gain(self, stress: float) -> float:
        """How much plastic strain a rise of the stress adds, per MPa."""
        return 1 / self.hardening if stress >= self.proof else 0.0


@dataclass(frozen=True)
class Smooth:
    """A tensile curve without an elastic part. The plastic strain is 0.2 % at `proof` in MPa and
    grows with the stress to the power `exponent`."""

    proof: float
    exponent: float

    def plastic(self, stress: float) -> float:
        """The plastic strain on first loading to this stress."""
        return 0.002 * (stress / self.proof) ** self.exponent

    def gain(self, stress: float) -> float:
        """How much plastic strain a rise of the stress adds, per MPa."""
        return self.exponent * self.plastic(stress) / stress


@dataclass(frozen=True)
class Section:
    """Layer and bulk side by side. Stresses and moduli are in MPa, rates per hour. The bulk creeps
    at `rate` times the stress to the power `exponent`, the layer `slower` times more slowly."""

    load: float
    share: float
    curve: Line | Smooth
    slower: float
    exponent: float = c.EXPONENT
    rate: float = c.RATE / c.STRESS**c.EXPONENT
    bulk_modulus: float = c.BULK_MODULUS
    layer_modulus: float = c.LAYER_MODULUS
    layer_yield: float = c.LAYER_YIELD

    def bulk(self, stress: float) -> float:
        """The stress of the bulk beside a layer with this stress."""
        return (self.load - self.share * stress) / (1 - self.share)

    def creep(self, stress: float) -> float:
        """The creep rate of the bulk material."""
        return self.rate * stress**self.exponent

    @property
    def compliance(self) -> float:
        """K of Theorem 3."""
        return 1 / self.layer_modulus + self.share / (1 - self.share) / self.bulk_modulus

    @property
    def start(self) -> float:
        """The stress of the layer when the load has been applied."""

        def apart(stress: float) -> float:
            bulk = self.bulk(stress)
            return stress / self.layer_modulus - bulk / self.bulk_modulus - self.curve.plastic(bulk)

        most = self.layer_yield
        return most if apart(most) < 0 else brentq(apart, 0, most, xtol=1e-12)

    @property
    def steady(self) -> float:
        """The stress of the layer in the steady state, if it does not yield."""
        ratio = self.slower ** (1 / self.exponent)
        return ratio * self.load / (1 + self.share * (ratio - 1))

    @property
    def shed(self) -> float:
        """The second term of the bound of Theorem 3, K times the stress that the layer loses."""
        return self.compliance * max(self.start - self.steady, 0.0)

    @property
    def flow(self) -> float:
        """The third term of the bound. It is zero if the layer starts at or below its steady-state
        stress, because the bulk is then unloaded."""
        if self.start <= self.steady:
            return 0.0
        return self.curve.plastic(self.load) - self.curve.plastic(self.bulk(self.start))

    def history(self, hours: np.ndarray, *, yields_again: bool = True) -> np.ndarray:
        """The stress of the layer and its creep strain at these times after loading. The stress
        moves to its steady state from one side, so that the bulk is on its tensile curve whenever
        its stress rises."""

        def rates(_time: float, now: np.ndarray) -> tuple[float, float]:
            stress = now[0]
            bulk = self.bulk(stress)
            creep = self.creep(stress) / self.slower
            faster = self.creep(bulk) - creep
            if faster > 0 and stress >= self.layer_yield:
                return 0.0, creep
            gain = self.curve.gain(bulk) if yields_again and faster < 0 else 0.0
            more = self.share / (1 - self.share) * gain
            return faster / (self.compliance + more), creep

        first = (self.start, 0.0)
        span = (0.0, hours[-1])
        found = solve_ivp(rates, span, first, "LSODA", hours, rtol=1e-10, atol=1e-14)
        assert found.success
        return found.y


def wall(load: float, hardening: float, slower: float = c.LAYER_SLOWER) -> Section:
    """The straight wall of the boiler steel."""
    return Section(load, WALL, Line(c.BULK_YIELD, hardening), slower)


def rows_of(section: Section, times: tuple[float, ...]) -> list[dict]:
    """The section of the boiler steel after each of the times, checked against Theorem 3. The
    corrected assessment adds the whole plastic strain of the tensile curve at the mean stress."""
    hours = np.array([0.0, *times])
    creep = section.history(hours)[1]
    alone = section.creep(section.load) * hours
    most = alone + section.shed + section.flow
    added = section.shed + section.curve.plastic(section.load)
    assert np.all(creep <= most * (1 + 1e-9))
    return [
        {
            "load": section.load,
            "hours": time,
            "ratio at the start": section.start / section.bulk(section.start),
            "assessment": without / c.LAYER_DUCTILITY,
            "damage": strain / c.LAYER_DUCTILITY,
            "bound": limit / c.LAYER_DUCTILITY,
            "corrected": (without + added) / c.LAYER_DUCTILITY,
        }
        for time, without, strain, limit in list(zip(hours, alone, creep, most, strict=True))[1:]
    ]


def wall_rows(load: float, hardening: float, slower: float, times: tuple[float, ...]) -> list[dict]:
    """The straight wall after each of the times. The measured creep rate of the layer is checked
    against the program of the technical paper."""
    rows = rows_of(wall(load, hardening, slower), times)
    if slower == c.LAYER_SLOWER:
        other = Bars(load, WALL, hardening).run(np.array([0.0, *times]), before=True).creep[1:]
        assert np.allclose([row["damage"] for row in rows], other / c.LAYER_DUCTILITY, rtol=1e-5)
    return [row | {"hardening": hardening, "slower": slower} for row in rows]


def smooth_rows(load: float, exponent: float, slower: float, times: tuple[float, ...]) -> list:
    """The straight wall whose bulk has a smooth tensile curve through its proof stress."""
    section = Section(load, WALL, Smooth(c.BULK_YIELD, exponent), slower)
    return [row | {"curve": exponent, "slower": slower} for row in rows_of(section, times)]


def primary(strain: float, hours: float) -> dict:
    """The straight wall at 120 MPa, whose bulk does not yield, if layer and bulk also have the same
    primary creep at equal stress. It is `strain` at the mean stress, depends on stress as the
    steady creep does and fades with time."""
    section = wall(LOADS[1], HARDENING[0])

    def fading(time: float, stress: float) -> float:
        return strain / FADES * np.exp(-time / FADES) * (stress / section.load) ** section.exponent

    def rates(time: float, now: np.ndarray) -> tuple[float, float]:
        stress = now[0]
        bulk = section.bulk(stress)
        creep = section.creep(stress) / section.slower + fading(time, stress)
        faster = section.creep(bulk) + fading(time, bulk) - creep
        return faster / section.compliance, creep

    found = solve_ivp(rates, (0.0, hours), (section.start, 0.0), "LSODA", rtol=1e-10, atol=1e-14)
    assert found.success
    assert max(section.bulk(stress) for stress in found.y[0]) < c.BULK_YIELD
    alone = section.creep(section.load) * hours + strain * (1 - np.exp(-hours / FADES))
    return {"strain": strain, "ratio": float(found.y[1, -1] / alone)}


def stored(folder: str) -> dict:
    """The results of a technical paper."""
    (path,) = PAPERS.glob(f"{folder}*/paper/results.json")
    return json.loads(path.read_text("utf-8"))


class Cast:
    """The test cast: creep of the tests without a layer, proof stresses, layers of the bars."""

    def __init__(self) -> None:
        tests = stored("part-2-")["published_tests"]
        cycles = stored("part-5-")
        *deep, shallow = tests["rows"]
        self.exponent = tests["fitted_exponent"]
        self.rate = 3600 * tests["fitted_coefficient_per_second"]
        self.modulus = tests["modulus_as_received"]
        self.stiffness = cycles["stiffness_ratio"]
        self.yields = tests["proof_stress_as_received"], tests["layer_proof_stress"]
        self.shares = deep[0]["layer_share"], shallow["layer_share"]
        needed = [row["strength_ratio_needed"] for row in deep]
        self.strengths = c.LAYER_SLOWER ** (1 / self.exponent), min(needed), max(needed)
        self.loads = sorted({row["load"] for row in stored("part-2-")["cases"]["rows"]})

    def bar(self, load: float, share: float, strength: float, hardening: float) -> Section:
        moduli = self.modulus, self.stiffness * self.modulus
        slower = strength**self.exponent
        soft, hard = self.yields
        curve = Line(soft, hardening)
        return Section(load, share, curve, slower, self.exponent, self.rate, *moduli, hard)


def bars(cast: Cast) -> list[dict]:
    """What the assessment misses in the bars of the tests, as creep strain in %."""
    hours = np.array([0.0, *np.geomspace(1e-2, 1e7, 3000)])
    rows = []
    for load in cast.loads:
        for share in cast.shares:
            for strength in cast.strengths:
                for hardening in HARDENING:
                    section = cast.bar(load, share, strength, hardening)
                    missed = np.max(section.history(hours)[1] - section.creep(load) * hours)
                    assert missed <= (section.shed + section.flow) * (1 + 1e-9)
                    rows.append(
                        {
                            "load": load,
                            "share": share,
                            "strength": strength,
                            "hardening": hardening,
                            "shed": 100 * section.shed,
                            "flow": 100 * section.flow,
                            "missed": 100 * missed,
                        }
                    )
    return rows


def strained(section: Section, hours: float) -> float:
    """The strain of the bar since loading, over the creep strain without a layer."""
    stress, creep = section.history(np.array([0.0, hours]))[:, 1]
    strain = creep - (section.start - stress) / section.layer_modulus
    return strain / (section.creep(section.load) * hours)


def one_bar(cast: Cast) -> dict:
    """The bar of the figure: the stresses, and the creep strain of the layer in % for each slope of
    the hardening and for a bulk that does not yield in the dwell. All of them start alike, because
    the layer is at its proof stress."""
    hours = np.unique([0.0, *np.geomspace(1.0, 2e4, 200), 12_000.0])
    sections = [cast.bar(BAR, cast.shares[0], cast.strengths[1], slope) for slope in HARDENING]
    assert len({section.start for section in sections}) == 1
    runs = {
        f"{slope:g}": section.history(hours)
        for slope, section in zip(HARDENING, sections, strict=True)
    }
    runs["none"] = sections[0].history(hours, yields_again=False)
    alone = 100 * sections[0].creep(BAR) * hours
    late = c.LAYER_DUCTILITY / sections[0].creep(BAR)

    def longer(strength: float, slope: float) -> float:
        return strained(cast.bar(BAR, cast.shares[0], strength, slope), 100.0) - 1

    def early(strength: float, slope: float) -> float:
        run = cast.bar(BAR, cast.shares[0], strength, slope).history(np.array([0.0, late]))
        return run[1, -1] - c.LAYER_DUCTILITY

    between = 1.05, 3.0  # both differences fall with the creep strength ratio and change sign once
    return {
        "hours": hours.tolist(),
        "without a layer": alone.tolist(),
        "ductility reached without a layer": late,
        "strain after 100 h": [strained(section, 100.0) for section in sections],
        "strength ratio for the strain without a layer after 100 h": [
            brentq(longer, *between, args=(slope,)) for slope in HARDENING
        ],
        "strength ratio for the ductility at the assessed time": [
            brentq(early, *between, args=(slope,)) for slope in HARDENING
        ],
        "layer at the start": sections[0].start,
        "bulk at the start": sections[0].bulk(sections[0].start),
        "layer in the steady state": sections[0].steady,
        "bulk in the steady state": sections[0].bulk(sections[0].steady),
        "stress": {name: run[0].tolist() for name, run in runs.items()},
        "creep": {name: (100 * run[1]).tolist() for name, run in runs.items()},
        "ductility reached": {
            name: float(np.interp(c.LAYER_DUCTILITY, run[1], hours)) for name, run in runs.items()
        },
    }


def cycles(cast: Cast) -> dict:
    """The steady cycle of the bulk and of the surface of the layer, for dwells in hours."""
    size, hard = cast.yields
    strain = 100 * size / cast.modulus  # the yield strain of the bulk in %
    unit = 1 / (cast.modulus * cast.rate * size ** (cast.exponent - 1))  # hours
    slower = cast.strengths[0] ** cast.exponent
    both = {
        "bulk": cyclic.Slices(1.0, 1.0, 1.0, cast.exponent),
        "surface": cyclic.Slices(hard / size, cast.stiffness, slower, cast.exponent),
    }
    rows = [
        {
            "hours": hours,
            "range": wide,
            **{
                name: strain * float(cyclic.steady_creep(what, wide, hours / unit))
                for name, what in both.items()
            },
        }
        for hours in DWELLS
        for wide in (3.0, 6.0)
    ]
    path = {}
    for name, what in both.items():
        run = cyclic.cycle_slices(what, 3.0, DWELLS[1] / unit, 200)
        ends = [0, -1]
        path[name] = {
            "yield": float(what.yield_stress),
            "stiffness": float(what.stiffness),
            **{key: getattr(run, key)[ends].tolist() for key in ("start", "end", "bottom")},
        }
    first = cyclic.cycle_slices(both["surface"], 3.0, DWELLS[1] / unit, 1).creep[0]
    return {
        "rows": rows,
        "loops": {"strain_range": 3.0, "slices": [path["bulk"], path["surface"]]},
        "first dwell of the surface": strain * float(first),
    }


def with_primary_creep(cast: Cast) -> list[dict]:
    """The creep strain of the bulk in a dwell that starts at its yield stress, with the mean creep
    law of the first technical paper, whose primary creep starts anew."""
    law = Material(cast.modulus, type_316h.creep_law(), type_316h.ductility())
    return [
        {
            "hours": hours,
            "bulk": 100
            * dwell.simulate_dwell(
                law, start_stress=cast.yields[0], hours=hours, follow_up=1
            ).total_creep_strain,
        }
        for hours in DWELLS
    ]


def thin_layer() -> None:
    """The allowance of a thin layer that the article prints is the limit for a small share."""
    names = "P phi tau rho E_L E_B"
    load, share, first, later, layer, bulk = sp.symbols(names, positive=True)

    def stress(ratio: sp.Symbol) -> sp.Expr:
        return ratio * load / (1 + share * (ratio - 1))

    lost = stress(first) - stress(later)
    allowance = (1 / layer + share / (1 - share) / bulk) * lost
    assert sp.simplify(sp.limit(allowance, share, 0) - load * (first - later) / layer) == 0


def main() -> None:
    thin_layer()
    cast = Cast()
    strength = c.LAYER_SLOWER ** (1 / c.EXPONENT)
    stiffness = c.LAYER_MODULUS / c.BULK_MODULUS
    stiff = Section(
        LOADS[1],
        WALL,
        Line(c.BULK_YIELD, HARDENING[0]),
        c.LAYER_SLOWER,
        layer_modulus=STIFFEST * c.BULK_MODULUS,
    )
    found = {
        "wall": [
            row
            for slower in (c.LAYER_SLOWER, 1.0)
            for load in LOADS
            for hardening in HARDENING
            for row in wall_rows(load, hardening, slower, TIMES)
        ],
        "sweep": [
            row
            for hardening in HARDENING
            for load in SWEEP
            for row in wall_rows(float(load), hardening, c.LAYER_SLOWER, TIMES[1:2])
        ],
        "smooth": [
            row
            for exponent in SMOOTH
            for load in LOADS[:2]
            for slower in (c.LAYER_SLOWER, 1.0)
            for row in smooth_rows(load, exponent, slower, TIMES)
        ],
        "smooth sweep": [
            row
            for load in SWEEP
            for row in smooth_rows(float(load), SMOOTH[1], c.LAYER_SLOWER, TIMES[1:2])
        ],
        "primary": [primary(strain, TIMES[1]) for strain in PRIMARY],
        "stiffest": rows_of(stiff, TIMES),
        "load at which the bulk of the wall yields": c.BULK_YIELD * (1 + WALL * (stiffness - 1)),
        "plastic strain on loading for a ratio of rho, %": 100
        * (strength / stiffness - 1)
        * c.BULK_YIELD
        / c.BULK_MODULUS,
        "bars": bars(cast),
        "bar": one_bar(cast),
        "cycles": cycles(cast) | {"with primary creep": with_primary_creep(cast)},
    }
    TARGET.write_text(json.dumps(found, indent=1) + "\n", encoding="utf-8")
    print(f"wrote {TARGET.name}")


if __name__ == "__main__":
    main()
