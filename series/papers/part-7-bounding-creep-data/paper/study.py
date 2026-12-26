"""The numerical study of Part VII. It writes results.json next to this file.

uv run python ../paper/study.py           # from numerics/: rewrite results.json
uv run python ../paper/study.py --check   # compare with the stored results
"""

from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path

import numpy as np

from part7.materials import Band
from part7.runs import history, worst_material
from part7.structure import Structure, bars, fixed_axis_beam, section, tube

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


def study() -> dict:
    return {
        "two runs": two_runs(),
        "sections": sections(),
        "three fibres": three_fibres(),
        "worst material": worst(),
    }


def same(stored: object, fresh: object) -> bool:
    if isinstance(stored, dict) and isinstance(fresh, dict):
        return stored.keys() == fresh.keys() and all(same(stored[k], fresh[k]) for k in stored)
    if isinstance(stored, list) and isinstance(fresh, list):
        return len(stored) == len(fresh) and all(map(same, stored, fresh))
    if isinstance(stored, float) and isinstance(fresh, float):
        return bool(np.isclose(stored, fresh, rtol=1e-5, atol=1e-7))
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
