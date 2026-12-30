"""Driving lengths for the stress state of the tests, and what they change in the comparison.

The technical paper computes the driving length for a body in plane strain. A tensile specimen is in
uniaxial tension: its strain rate along the front of a long, shallow crack is minus half of that
across the crack. This file solves the same crack problems for that state, and for equal strain
rates in both directions, as in a wall under a thermal stress. Run it from `series/journal`:

    uv run --locked python f-crack-growth/study.py
"""

import json
from pathlib import Path

from part2.precarburised_tests import PROOF_STRESS_AS_RECEIVED, PROOF_STRESS_LAYER
from part6.comparison import CREEP_EXPONENT as N
from part6.comparison import STRESS_RATIO
from part6.crack_fe import Crack, solve

TARGET = Path(__file__).with_name("study.json")
STATES = {"uniaxial": -0.5, "plane strain": 0.0, "equibiaxial": 1.0}
EXPONENTS = (1.0, 3.0, 5.0, 7.0, 8.2, N, 12.0)
HALF_SPACINGS = (0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0)
BEFORE = (0.05, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.95, 0.99)  # depth over that of the layer
BEHIND = (1.005, 1.01, 1.05, 1.1, 1.25, 1.5, 2.0, 3.0, 4.0)  # nearer, C* depends on the domain
YIELD_RATIO = PROOF_STRESS_LAYER / PROOF_STRESS_AS_RECEIVED
DWELL_EXPONENT = 8.2  # of the secondary creep in the law for dwells
NEIGHBOURS = (0.0, 0.25, 0.5, 0.75, 0.9, 1.0)


def strip_limit(n: float, along: float) -> float:
    """Driving length of deep equal cracks over their spacing. Far ahead of the cracks both strain
    rates do work. In the strip between two cracks only that along the front does, as in a bar."""
    square = 4 / 3 * (1 + along + along**2)  # of the equivalent strain rate, over that across
    across = 2 / 3 * (2 + along) * square ** ((1 / n - 1) / 2)
    return n / (n + 1) * (square ** ((1 + 1 / n) / 2) - abs(along) ** (1 + 1 / n)) / across


def spaced(n: float, half: float, along: float) -> float:
    """Driving length over depth in an array of equal cracks with the spacing `2 * half`."""
    return solve(Crack(n, half, max(8.0, min(40.0, 8 * half)), along=along)).driving_force


def layered(n: float, ratio: float, depths: tuple[float, ...], alone: float) -> list[dict]:
    """C* of a single crack in a layer with `ratio` times the stress of the bulk, over that of the
    same crack without the layer, in uniaxial tension, and how much C* varies between domains."""
    rows = []
    for x in depths:
        found = solve(Crack(n, 40, 40, 1 / x, ratio, along=-0.5))
        over = found.driving_force / alone
        rows.append({"depth_over_layer": x, "over_uniform": over, "spread": found.spread})
    return rows


def study() -> dict:
    found: dict = {"exponent": N, "stress_ratio": STRESS_RATIO, "states": STATES}
    found["single"] = [
        {"state": name, "n": n, "factor": solve(Crack(n, 40, 40, along=along)).driving_force}
        for name, along in STATES.items()
        for n in EXPONENTS
    ]
    found["wider model"] = solve(Crack(N, 80, 80, along=-0.5)).driving_force
    found["strip"] = [
        {"state": name, "n": n, "over_spacing": strip_limit(n, along)}
        for name, along in STATES.items()
        for n in EXPONENTS
    ]
    single = {(row["state"], row["n"]): row["factor"] for row in found["single"]}
    found["spaced"] = [
        {
            "state": name,
            "n": n,
            "spacing_over_depth": 2 * half,
            "length_over_depth": spaced(n, half, STATES[name]),
        }
        for name, n in (("uniaxial", N), ("uniaxial", 1.0), ("equibiaxial", N))
        # The last spacing is that at which the limits for shallow and deep cracks are equal
        for half in (*HALF_SPACINGS, single[name, n] / strip_limit(n, STATES[name]) / 2)
    ]
    alone = single["uniaxial", N]
    found["layered"] = layered(N, STRESS_RATIO, BEFORE + BEHIND, alone)
    found["yield_ratio"] = YIELD_RATIO
    found["layered, at yield"] = layered(N, YIELD_RATIO, BEHIND, alone)
    # The same ratio of the creep rates at one stress, with the exponent of the law for dwells
    ratio = STRESS_RATIO ** (N / DWELL_EXPONENT)
    found |= {"dwell_exponent": DWELL_EXPONENT, "dwell_ratio": ratio}
    found["layered, in dwells"] = layered(
        DWELL_EXPONENT, ratio, BEHIND, single["uniaxial", DWELL_EXPONENT]
    )
    found["unequal"] = [
        {
            "gap": h,
            "neighbour": b,
            "length_over_depth": solve(Crack(N, h, 30, neighbour=b, along=-0.5)).driving_force,
        }
        for h in (2.0, 4.0)
        for b in NEIGHBOURS
    ]
    found["largest domain spread"] = max(
        solve(Crack(n, 40, 40, along=along)).spread for along in STATES.values() for n in EXPONENTS
    )
    return found


if __name__ == "__main__":
    TARGET.write_text(json.dumps(study(), indent=1) + "\n", encoding="utf-8")
