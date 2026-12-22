"""The numerical study of Part VI. It writes results.json next to this file.

    uv run python ../paper/study.py           # from numerics/: rewrite results.json
    uv run python ../paper/study.py --check   # compare with the stored results

About half a minute on four processors: the finite element cases run in parallel.
"""

from __future__ import annotations

import argparse
import json
import math
import os
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from pathlib import Path

import numpy as np

from part1 import type_316h
from part1.dwell import simulate_dwell
from part2 import precarburised_tests
from part6 import comparison, dwell
from part6.comparison import (
    BULK_DUCTILITY,
    CREEP_EXPONENT,
    FIRST_DEPTH,
    LAYER_DUCTILITY,
    SPACINGS,
    STRESS_RATIO,
)
from part6.crack_fe import Crack, Solution, solve
from part6.growth import (
    EDGE_CRACK,
    GrowthLaw,
    Zone,
    crowded_length,
    depth_after,
    driving_length,
    growth_load,
    shallow_factor,
)

TARGET = Path(__file__).resolve().parent / "results.json"
N = CREEP_EXPONENT
LAW = GrowthLaw()
Q = LAW.exponent

EXPONENTS = (1.0, 3.0, 5.0, 7.0, N, 12.0)
HALF_SPACINGS = (0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0)
LAYER_DEPTHS = (0.05, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.95)
BULK_DEPTHS = (1.05, 1.1, 1.25, 1.5, 2.0, 3.0, 4.0)
NEIGHBOURS = (0.0, 0.25, 0.5, 0.75, 0.9, 1.0)

SINGLE = {n: Crack(n, 40, 40) for n in EXPONENTS}
WIDER = Crack(N, 80, 80)
SPACED = {(n, h): Crack(n, h, max(8.0, min(40.0, 8 * h))) for n in (1.0, N) for h in HALF_SPACINGS}
LAYERED = {x: Crack(N, 40, 40, 1 / x, STRESS_RATIO) for x in LAYER_DEPTHS + BULK_DEPTHS}
UNEQUAL = {(h, b): Crack(N, h, 30, neighbour=b) for h in (2.0, 4.0) for b in NEIGHBOURS}


def cracks(solved: dict[Crack, Solution]) -> dict:
    """Driving lengths by finite elements, with the closed limits beside them."""

    def length(crack: Crack) -> float:
        return float(solved[crack].driving_force)

    alone = length(SINGLE[N])
    return {
        "reference_factor": EDGE_CRACK,
        "single": [
            {"n": n, "factor": length(c), "fit": shallow_factor(n)} for n, c in SINGLE.items()
        ],
        "wider_model": length(WIDER),
        "spaced": [
            {
                "n": n,
                "spacing_over_depth": 2 * h,
                "length_over_depth": length(c),
                "bound": driving_length(1, n, 2 * h),
            }
            for (n, h), c in SPACED.items()
        ],
        "layered": [
            {
                "depth_over_layer": x,
                "over_uniform": length(c) / alone,
                "over_bulk": length(c) / alone * (STRESS_RATIO if x < 1 else 1),
            }
            for x, c in LAYERED.items()
        ],
        "unequal": [
            {"gap": h, "neighbour": b, "length_over_depth": length(c)}
            for (h, b), c in UNEQUAL.items()
        ],
        "largest_domain_spread": max(float(s.spread) for s in solved.values()),
    }


def one_dwell() -> dict:
    """The growth load of a dwell: published creep law, Norton creep and the bounds."""
    full = type_316h.material()
    secondary = replace(full, creep=type_316h.secondary_creep_law())
    start = 300.0
    rows = []
    for follow_up in (1.0, 3.0):
        for hours in (10.0, 100.0, 1000.0, 10000.0, 100000.0):
            row = {"follow_up": follow_up, "hours": hours}
            for name, material in (("full", full), ("secondary", secondary)):
                run = simulate_dwell(material, start_stress=start, hours=hours, follow_up=follow_up)
                power = (
                    (run.stress[1:] + run.stress[:-1])
                    / 2
                    * np.diff(run.creep_strain)
                    / np.diff(run.hours)
                )
                scale = (start**2 / material.modulus) ** Q * hours ** (1 - Q)
                row[name] = growth_load(power, run.hours, Q) / scale
                row[f"{name}_relaxed_to"] = float(run.stress[-1] / start)
            rows.append(row)
    worst = [
        {"n": n, "ratio": r, "value": v}
        for n in (3.0, 5.0, N, 12.0)
        for r, v in [dwell.norton_worst(n, 1, Q)]
    ]
    hours, depth = 1000.0, 0.25
    scale = (start**2 / full.modulus) ** Q * hours ** (1 - Q)
    exponent = type_316h.secondary_creep_exponent()
    step = LAW.per_load(shallow_factor(exponent) * depth, BULK_DUCTILITY) * scale
    return {
        "start_stress": start,
        "modulus": full.modulus,
        "exponent": exponent,
        "rows": rows,
        "worst": worst,
        "any_law": dwell.any_law(1, Q),
        "transient": dwell.transient(exponent, Q),
        "example": {
            "hours": hours,
            "depth": depth,
            "any_law_mm": step * dwell.any_law(1, Q),
            "norton_mm": step * dwell.norton_worst(exponent, 1, Q)[1],
            # The transient is set by the elastic field, so it takes the elastic driving length
            "transient_mm": step
            * dwell.transient(exponent, Q)
            * (EDGE_CRACK / shallow_factor(exponent)) ** Q,
        },
    }


def spread(values: np.ndarray) -> float:
    """The scatter factor of positive numbers: the exponential of their logarithms' deviation."""
    return float(np.exp(np.log(values).std()))


def prediction_curves() -> dict:
    """Depth against growth load for two of the layers, for the figure."""
    load = np.concatenate([[1e-4, 1e-3, 1e-2], np.linspace(0.05, 14.0, 60)])
    curves = []
    for layer in (0.073, 0.144):
        zones = [Zone(layer, LAYER_DUCTILITY, STRESS_RATIO), Zone(math.inf, BULK_DUCTILITY)]
        for name, spacing in (("single", math.inf), ("crowded", SPACINGS[0])):
            depth = [depth_after(x, FIRST_DEPTH, zones, N, spacing) for x in load]
            curves.append({"layer": layer, "spacing": name, "depth": depth})
    return {"load": load.tolist(), "rows": curves}


def sensitivity(data: comparison.Tests) -> dict:
    """How the comparison with the deepest cracks changes with each assumed number."""

    def rows(name: str, values: tuple[float, ...]) -> list[dict]:
        return [
            {
                "value": value,
                "against": [
                    comparison.against(comparison.predict(data, s, **{name: value}), data.deepest)
                    for s in SPACINGS
                ],
            }
            for value in values
        ]

    return {
        "bulk": rows("bulk", (0.05, 0.1, 0.15, 0.21, 0.3, 0.4)),
        "layer": rows("layer", (0.003, 0.005, 0.01, 0.02, 0.05)),
        "start": rows("start", (0.002, 0.005, 0.01, 0.02, 0.04)),
    }


def interrupted_tests() -> dict:
    data = comparison.tests()
    single = comparison.predict(data, math.inf)
    crowded = [comparison.predict(data, s) for s in SPACINGS]
    lower_shelf = type_316h.MEAN_LOWER_SHELF
    return {
        "count": len(data.strain),
        "past_layer": int((data.deepest > data.layer).sum()),
        "loads": comparison.loads(data).tolist(),
        "thick": data.thick.tolist(),
        "deepest": data.deepest.tolist(),
        "condition": data.condition.tolist(),
        "layer": data.layer.tolist(),
        "exponent": {
            "deepest": comparison.fitted_exponent(data.deepest, data),
            "mean": comparison.fitted_exponent(data.mean, data),
        },
        "line": {
            name: comparison.straight_line(data.deepest[chosen], comparison.loads(data)[chosen])
            for name, chosen in (("thick", data.thick), ("thin", ~data.thick))
        },
        "predicted_line": [
            comparison.straight_line(p[data.thick], comparison.loads(data)[data.thick])
            for p in crowded
        ],
        "sensitivity": sensitivity(data),
        "spacings": list(SPACINGS),
        "curves": prediction_curves(),
        "prediction": {"single": single.tolist(), "crowded": [p.tolist() for p in crowded]},
        "against_deepest": {
            "single": comparison.against(single, data.deepest),
            "crowded": [comparison.against(p, data.deepest) for p in crowded],
            "single_uniform_layer": comparison.against(
                comparison.predict(data, math.inf, LAYER_DUCTILITY, LAYER_DUCTILITY), data.deepest
            ),
            "crowded_uniform_bulk": [
                comparison.against(
                    comparison.predict(data, s, BULK_DUCTILITY, BULK_DUCTILITY), data.deepest
                )
                for s in SPACINGS
            ],
            "crowded_low_ductility": [
                comparison.against(
                    comparison.predict(data, s, LAYER_DUCTILITY, lower_shelf), data.deepest
                )
                for s in SPACINGS
            ],
        },
        "against_mean": [comparison.against(p, data.mean) for p in crowded],
        "low_ductility": lower_shelf,
        # What a rule without fracture mechanics would leave unexplained
        "baseline_scatter": {
            "one_depth": spread(data.deepest),
            "layer_depth": spread(data.deepest / data.layer),
            "root_of_load": spread(data.deepest / np.sqrt(comparison.loads(data))),
        },
    }


def load_ratio() -> dict:
    """Error of a load ratio that takes the bulk yield stress for the whole wall."""
    strength, layer = (
        precarburised_tests.PROOF_STRESS_LAYER / precarburised_tests.PROOF_STRESS_AS_RECEIVED,
        0.2,
    )
    return {
        "strength_ratio": strength,
        "layer_mm": layer,
        "walls": [
            {"wall_mm": wall, "excess": (strength - 1) * layer / wall}
            for wall in (2.0, 5.0, 10.0, 25.0)
        ],
    }


def layer_rules() -> dict:
    """What the choice of properties does to C*, and what happens at the edge of the layer."""
    data = comparison.tests()
    rate = data.strain / data.hours
    edge = data.layer
    crossing = []
    for spacing in SPACINGS:
        stress = STRESS_RATIO * data.stress
        turn = min(crowded_length(spacing, N) / shallow_factor(N), 1e9)
        shallow = np.minimum(edge, turn)
        start = np.minimum(FIRST_DEPTH, shallow)
        near = (shallow ** (1 - Q) - start ** (1 - Q)) / (1 - Q) / shallow_factor(N) ** Q
        far = np.maximum(edge - turn, 0) / crowded_length(spacing, N) ** Q
        integral = (near + far) / 1e-3**Q
        used = rate ** (1 - Q) / (LAW.coefficient * stress**Q) * integral  # statement L5
        crossing.append({"spacing": spacing, "least": float(used.min()), "most": float(used.max())})
    growth = STRESS_RATIO**Q
    return {
        "stress_ratio": STRESS_RATIO,
        "bulk_properties": STRESS_RATIO,
        "nominal_stress": STRESS_RATIO ** (1 + N),
        "bulk_properties_growth": growth,
        "nominal_stress_growth": STRESS_RATIO ** ((1 + N) * Q),
        "slowing": BULK_DUCTILITY / LAYER_DUCTILITY * growth,
        "slowing_advised": 3.5 * growth,
        "used_ductility_at_edge": crossing,
        "single_over_crowded": [
            {
                "depth": depth,
                "ratios": [
                    float((shallow_factor(N) * depth / driving_length(depth, N, s)) ** Q)
                    for s in SPACINGS
                ],
            }
            for depth in (0.05, 0.1, 0.2, 0.4)
        ],
    }


def study() -> dict:
    os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")  # one thread for each worker process
    problems = list(
        dict.fromkeys(
            [*SINGLE.values(), WIDER, *SPACED.values(), *LAYERED.values(), *UNEQUAL.values()]
        )
    )
    with ProcessPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
        solved = dict(zip(problems, pool.map(solve, problems), strict=True))
    return {
        "exponent": N,
        "law": {"coefficient": LAW.coefficient, "exponent": Q},
        "ductility": {"layer": LAYER_DUCTILITY, "bulk": BULK_DUCTILITY},
        "first_depth": FIRST_DEPTH,
        "cracks": cracks(solved),
        "dwell": one_dwell(),
        "layer": layer_rules(),
        "tests": interrupted_tests(),
        "fracture": load_ratio(),
    }


def differences(new: object, old: object, where: str = "") -> list[str]:
    """Where two results differ by more than the last digits, which depend on the processor."""
    if isinstance(new, dict) and isinstance(old, dict) and new.keys() == old.keys():
        return [d for k in new for d in differences(new[k], old[k], f"{where}/{k}")]
    if isinstance(new, list) and isinstance(old, list) and len(new) == len(old):
        pairs = enumerate(zip(new, old, strict=True))
        return [d for i, (a, b) in pairs for d in differences(a, b, f"{where}/{i}")]
    if isinstance(new, float) and isinstance(old, float):
        tolerance = 0.2 if "spread" in where else 1e-4
        return [] if math.isclose(new, old, rel_tol=tolerance) else [f"{where}: {old} is now {new}"]
    return [] if new == old else [f"{where}: {old} is now {new}"]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="compare, do not write")
    check = parser.parse_args().check
    results = json.loads(json.dumps(study()))
    if check:
        found = differences(results, json.loads(TARGET.read_text(encoding="utf-8")))
        if found:
            raise SystemExit("results.json does not match a fresh run:\n" + "\n".join(found))
        print("results.json matches a fresh run")
    else:
        TARGET.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
        print(f"wrote {TARGET}")


if __name__ == "__main__":
    main()
