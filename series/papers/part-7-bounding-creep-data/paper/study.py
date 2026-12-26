"""The numerical study of Part VII. It writes results.json next to this file.

uv run python ../paper/study.py           # from numerics/: rewrite results.json
uv run python ../paper/study.py --check   # compare with the stored results
"""

from __future__ import annotations

import argparse
import itertools
import json
from dataclasses import replace
from pathlib import Path

import numpy as np

from part7.held_bar import Relaxation, limits, relaxations, steel_band, steel_delayed
from part7.materials import Band
from part7.one_run import OneRun, on_section
from part7.runs import history, worst_material
from part7.solid import plate_with_hole
from part7.structure import Structure, bars, fixed_axis_beam, section, tube
from part7.tube_tests import (
    HAYNES_HEAT_1,
    HAYNES_HEAT_2,
    HAYNES_SHEET,
    N155_THICK,
    N155_THIN,
    Tubes,
)
from part7.tubes import CreepBand, among, bore_strain, bore_stress, fit_band, fit_band_to_tubes

TARGET = Path(__file__).resolve().parent / "results.json"
RADIUS = np.linspace(1.05, 1.95, 10)
STRUCTURES = {
    "bars": bars(np.array([0.05, 0.15, 0.3, 0.5])),
    "fixed-axis beam": fixed_axis_beam(np.linspace(0, 1, 9), np.full(9, 1 / 9)),
    "tube": tube(RADIUS, np.full(10, 0.1)),
}
DEPTH = np.linspace(-1, 1, 6)
SHARE = np.full(6, 1 / 6)


def nominal(structure: Structure) -> np.ndarray:
    """The load that a unit stress at every point balances."""
    return (structure.modes.T * structure.weight) @ np.ones(len(structure.weight))


def two_runs() -> list[dict]:
    """Materials without a law against the two runs, and what the runs say about stress."""
    rng, rows = np.random.default_rng(2026), []
    times = np.linspace(0, 8, 41)
    band = Band(5, 2)
    for name, structure in STRUCTURES.items():
        unit = nominal(structure)
        for loading, factor in (("steady", lambda _t: 1.0), ("reversing", lambda t: np.cos(2 * t))):

            def load(time: float, unit=unit, factor=factor) -> np.ndarray:
                return unit * factor(time)

            slow = history(structure, load, band.slow, times)
            fast = history(structure, load, band.fast, times)
            runs = np.array(
                [
                    history(structure, load, band.hidden(len(structure.weight), rng), times)
                    for _ in range(20)
                ]
            )
            inside = np.all((runs >= slow - 1e-7) & (runs <= fast + 1e-7), axis=(1, 2))
            assert inside.all(), "a material left the two runs: B1 or the code is wrong"
            # the stress that the two runs guarantee at the end, against the stresses that occur
            elastic, taken = structure.elastic_stress(load(times[-1])), structure.redistribution
            low = elastic + taken @ slow[-1] - fast[-1]
            high = elastic + taken @ fast[-1] - slow[-1]
            stress = elastic + runs[:, -1] @ structure.coupling.T
            rows.append(
                {
                    "structure": name,
                    "load": loading,
                    "materials": len(runs),
                    "inside": int(inside.sum()),
                    "strain slow, last point": slow[-1, -1],
                    "strain fast, last point": fast[-1, -1],
                    "strain found, last point": [runs[:, -1, -1].min(), runs[:, -1, -1].max()],
                    "stress guaranteed, last point": [low[-1], high[-1]],
                    "stress found, last point": [stress[:, -1].min(), stress[:, -1].max()],
                }
            )
    return rows


def sections() -> dict:
    """Random sections that can stretch and bend: how many pass the test for two runs."""
    rng = np.random.default_rng(1)
    three = [
        section(rng.uniform(-1, 1, k), 10 ** rng.uniform(-3, 0, k)).two_runs_suffice()
        for k in rng.integers(3, 9, 2000)
    ]
    assert not any(three), "a section with three depths passed: E1 or the code is wrong"
    return {"sections with three or more depths": len(three), "that two runs bound": sum(three)}


def three_fibres() -> list[dict]:
    """Three equal fibres in tension, free to bend, the last `k` times as fast as the others. The
    steady state has the stresses 1 + x, 1 - 2x, 1 + x with (1 + k)(1 + x)^n = 2 (1 - 2x)^n."""
    three, rows = section(np.array([-1.0, 0, 1]), np.ones(3)), []
    for exponent, k in itertools.product((1, 5, 10), (0.5, 0.25, 0.0)):
        root = (2 / (1 + k)) ** (1 / exponent)
        steady = (1 + (root - 1) / (1 + 2 * root)) ** exponent
        rate = Band(exponent, 2).scaled(np.array([1, 1, k]))
        creep = history(three, lambda _t: np.array([3.0, 0]), rate, np.array([0.0, 40.0, 50.0]))
        measured = (creep[2, 0] - creep[1, 0]) / 10
        assert abs(measured / steady - 1) < 1e-4
        rows.append({"exponent": exponent, "k": k, "creep rate over that of the fast run": steady})
    return rows


def worst() -> list[dict]:
    """A section in tension with some bending: the fast run against the worst materials found."""
    structure, load, rows = section(DEPTH, SHARE), np.array([1.0, 0.1]), []
    for factor, time in itertools.product((1.2, 1.5, 2.0), (0.3, 1.0)):
        band, ends = Band(5, factor), np.array([0.0, time])
        fast = history(structure, lambda _t: load, band.fast, ends)[-1]
        mixtures = np.array(
            [
                history(structure, lambda _t: load, band.scaled(np.array(m)), ends)[-1]
                for m in itertools.product((factor, 1 / factor), repeat=len(DEPTH))
            ]
        ).max(axis=0)
        for point, where in ((0, "least stressed fibre"), (5, "most stressed fibre")):
            search = worst_material(structure, load, band, point, time, steps=200)
            assert search >= mixtures[point] * (1 - 1e-3)
            rows.append(
                {
                    "factor": factor,
                    "time": time,
                    "point": where,
                    "fast run": fast[point],
                    "worst of all 64 mixtures": mixtures[point],
                    "worst found by the adjoint": search,
                }
            )
    return rows


def one_run_row(one: OneRun, factor: float, where: str, evaluations: int) -> dict:
    """The bound from one trial run against the middle and the fast run and the worst material that
    forward and backward runs find."""
    even = np.ones((len(one.times) - 1, len(one.weight)))
    bad = one.worst()
    recipe = one.recipe(bad)
    return {
        "factor": factor,
        "displacement": where,
        "middle run": one.displacement(one.forward(even)[-1]),
        "fast run": one.displacement(one.forward(factor * even)[-1]),
        "worst material found": bad.displacement,
        "bound without a search": recipe.bound,
        "bound": one.search(bad, recipe, evaluations).bound,
    }


def one_run() -> dict:
    structure, times = section(DEPTH, SHARE), np.linspace(0, 1, 101)
    load = np.array([1.0, 0]) + (structure.modes.T * structure.weight) @ (0.2 * DEPTH)
    loads, on_faces = np.tile(load, (len(times), 1)), []
    for factor, (face, where) in itertools.product(
        (1.02, 1.1, 1.5, 2.0), ((1, "most stressed face"), (-1, "least stressed face"))
    ):
        one = on_section(structure, loads, np.array([1.0, face]), Band(5, factor), times)
        on_faces.append(one_run_row(one, factor, where, 300))
    solid, unit = plate_with_hole(8, 5)
    load, times, in_plate = 0.6 * unit, np.linspace(0, 1, 31) ** 1.5, []
    hoop = solid.strain[np.argmax(solid.stress(load)[:, 1]), 1]
    for factor, (where, direction) in itertools.product(
        (1.2, 2.0), (("loaded edge", unit), ("hoop strain at the hole", hoop))
    ):
        one = solid.one_run(load, direction, Band(5, factor), times, 16)
        in_plate.append(one_run_row(one, factor, where, 60))
    return {
        "section of six fibres": on_faces,
        "plate with a hole, 240 tetrahedra": in_plate,
    }


def relaxation_tests() -> dict:
    """The measured stress of two bars of steel, held at a fixed length 15 times, against the limits
    that creep tests of other bars give (L1 to L3)."""
    band, rows = steel_band(), []
    runs = relaxations(270) + relaxations(300)
    delayed = {
        "no delayed strain": None,
        "mean delayed strain": steel_delayed(np.nanmean),
        "largest delayed strain": steel_delayed(np.nanmax),
    }

    def outside(run: Relaxation, low: np.ndarray, high: np.ndarray) -> np.ndarray:
        return np.maximum(np.maximum(low - run.stress, run.stress - high), 0)[1:]

    for run in runs:
        row = {
            "run": run.name,
            "creep strain before, %": run.crept,
            "first stress": run.stress[0],
            "last stress": run.stress[-1],
            "hours": run.time[-1],
            "readings": len(run.time) - 1,
        }
        for name, strain in delayed.items():
            low, middle, high = limits(run, band, strain)
            away = outside(run, low, high)
            row[name] = {
                "readings inside": int((away < 0.01).sum()),
                "largest miss": away.max(),
                "last limits": [low[-1], high[-1]],
                "mean error of the middle": np.abs(middle - run.stress)[1:].mean(),
            }
        rows.append(row)
    # would the comparison notice a wrong band?
    reloaded = [run for run in runs if run.reload]
    strain, checks = delayed["largest delayed strain"], {}
    for name, other, past in (
        ("band of the creep tests", band, True),
        ("the same with the factor 2", replace(band, factor=2.0), True),
        ("creep before the run left out", band, False),
    ):
        misses = []
        for run in reloaded:
            low, _, high = limits(run if past else run._replace(crept=0.0), other, strain)
            misses.append(outside(run, low, high))
        checks[name] = {
            "readings inside": int(sum((m < 0.01).sum() for m in misses)),
            "readings": int(sum(len(m) for m in misses)),
            "largest miss": max(m.max() for m in misses),
        }
    return {"factor of the band": band.factor, "runs": rows, "reloaded runs": checks}


def band_as_dict(band: CreepBand) -> dict:
    return {"exponent": band.exponent, "times the fit": [band.low, band.high]}


def against_tests(
    name: str, tubes: Tubes, band: CreepBand, temperature: np.ndarray, stress: np.ndarray
) -> dict:
    """The bore strain that each tube had at failure against its slow run and its fast run. `among`
    are the tubes whose temperature and bore stress lie among the tests that gave the band."""
    at_bore = bore_stress(tubes, band.exponent)
    count = range(len(tubes.life))
    slow = np.array([bore_strain(tubes, i, band, band.low) for i in count])
    fast = np.array([bore_strain(tubes, i, band, band.high) for i in count])
    measured = tubes.bore_strain
    inside = (measured >= slow) & (measured <= fast)
    covered = among(tubes, at_bore, temperature, stress)
    return {
        "tubes": name,
        "number": len(measured),
        "inside the two runs": int(inside.sum()),
        "among the tests": int(covered.sum()),
        "among and inside": int((covered & inside).sum()),
        "below the slow run": int((measured < slow).sum()),
        "above the fast run": int((measured > fast).sum()),
        "greatest measured over fast run, among": (measured / fast)[covered].max(initial=0),
        "greatest measured over fast run": (measured / fast).max(),
    }


def matched_heats() -> list[dict]:
    """The two heats of Haynes 25 at the same temperature and pressure. Life is failure strain over
    creep rate, so the ratio of the lives is the product of the other two ratios."""
    rows = []
    conditions = [
        set(zip(h.temperature, h.pressure, strict=True)) for h in (HAYNES_HEAT_1, HAYNES_HEAT_2)
    ]
    for temperature, pressure in sorted(conditions[0] & conditions[1]):
        life, rate, strain = [], [], []
        for heat in (HAYNES_HEAT_1, HAYNES_HEAT_2):
            same_test = (heat.temperature == temperature) & (heat.pressure == pressure)
            life.append(np.log(heat.life[same_test]).mean())
            strain.append(np.log(heat.bore_strain[same_test]).mean())
            rate.append(strain[-1] - life[-1])
        rows.append(
            {
                "temperature K": temperature,
                "pressure MPa": pressure,
                "life, heat 1 over heat 2": np.exp(life[0] - life[1]),
                "creep rate, heat 2 over heat 1": np.exp(rate[1] - rate[0]),
                "failure strain, heat 1 over heat 2": np.exp(strain[0] - strain[1]),
            }
        )
    return rows


def published_tests() -> dict:
    """Two alloys: the band from one set of tests, the two runs, and the tubes of another set."""
    sheet = HAYNES_SHEET
    haynes = fit_band(sheet.temperature, sheet.stress, sheet.rate)
    thin = fit_band_to_tubes(N155_THIN)
    least = sheet.strain.min()
    return {
        "Haynes 25, band from sheet": band_as_dict(haynes),
        "N-155, band from thin tubes": band_as_dict(thin),
        "strain at failure": [
            against_tests(name, heat, haynes, sheet.temperature, sheet.stress)
            for name, heat in (
                ("Haynes 25, heat 1", HAYNES_HEAT_1),
                ("Haynes 25, heat 2", HAYNES_HEAT_2),
            )
        ]
        + [
            against_tests(
                "N-155, thick tubes",
                N155_THICK,
                thin,
                N155_THIN.temperature,
                bore_stress(N155_THIN, thin.exponent),
            )
        ],
        "least failure strain of sheet": least,
        "tubes that failed below it": {
            "heat 1": int((HAYNES_HEAT_1.bore_strain < least).sum()),
            "heat 2": int((HAYNES_HEAT_2.bore_strain < least).sum()),
        },
        "two heats of Haynes 25, same test": matched_heats(),
    }


def study() -> dict:
    return {
        "two runs": two_runs(),
        "sections": sections(),
        "three fibres": three_fibres(),
        "worst material": worst(),
        "one run": one_run(),
        "relaxation tests": relaxation_tests(),
        "published tests": published_tests(),
    }


def same(stored: object, fresh: object, tolerance: float = 1e-5) -> bool:
    """Whether two results agree. A searched bound depends on where the search stops, so on the
    machine: it may differ by 1 %, as every value of it is a bound."""
    if isinstance(stored, dict) and isinstance(fresh, dict):
        return stored.keys() == fresh.keys() and all(
            same(stored[k], fresh[k], 1e-2 if k == "bound" else tolerance) for k in stored
        )
    if isinstance(stored, list) and isinstance(fresh, list):
        return len(stored) == len(fresh) and all(map(same, stored, fresh))
    if isinstance(stored, float) and isinstance(fresh, float):
        return bool(np.isclose(stored, fresh, rtol=tolerance, atol=1e-7))
    return stored == fresh


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="compare, do not write")
    # numpy numbers become plain ones, as they are after reading the file
    results = json.loads(json.dumps(study(), default=float))
    if parser.parse_args().check:
        if not same(json.loads(TARGET.read_text(encoding="utf-8")), results):
            raise SystemExit("results.json does not match a fresh run")
        print("results.json matches a fresh run")
    else:
        TARGET.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        print(f"wrote {TARGET}")


if __name__ == "__main__":
    main()
