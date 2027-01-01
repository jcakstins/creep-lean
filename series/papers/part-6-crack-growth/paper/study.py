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
from scipy.optimize import brentq

from part1 import type_316h
from part1.dwell import simulate_dwell
from part2 import precarburised_tests
from part6 import comparison, dwell, fracture, toughness
from part6.comparison import (
    BULK_DUCTILITY,
    CREEP_EXPONENT,
    FIRST_DEPTH,
    LAYER_DUCTILITY,
    SLOWER,
    SPACINGS,
    STRESS_RATIO,
)
from part6.crack_fe import Crack, Solution, solve
from part6.growth import (
    EDGE_CRACK,
    EXPONENT_POWER,
    GrowthLaw,
    Zone,
    crowded_length,
    depth_after,
    driving_length,
    growth_load,
    lost_life,
    shallow_factor,
    used_ductility,
)

TARGET = Path(__file__).resolve().parent / "results.json"
N = CREEP_EXPONENT
LAW = GrowthLaw()
Q = LAW.exponent

EXPONENTS = (1.0, 3.0, 5.0, 7.0, N, 12.0)
HALF_SPACINGS = (0.5, 1.0, 2.0, 3.0, 4.0, 6.0, 8.0, 12.0, 16.0, 24.0)
# Half the spacing at which the two limits of the driving length cross, for each exponent
CROSSING = {n: shallow_factor(n) / crowded_length(2, n) for n in (1.0, N)}
LAYER_DEPTHS = (0.05, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.95)
BULK_DEPTHS = (1.05, 1.1, 1.25, 1.5, 2.0, 3.0, 4.0)
NEIGHBOURS = (0.0, 0.25, 0.5, 0.75, 0.9, 1.0)

SINGLE = {n: Crack(n, 40, 40) for n in EXPONENTS}
WIDER = Crack(N, 80, 80)
SPACED = {
    (n, h): Crack(n, h, max(8.0, min(40.0, 8 * h)))
    for n, crossing in CROSSING.items()
    for h in sorted((*HALF_SPACINGS, crossing))
}
LAYERED = {x: Crack(N, 40, 40, 1 / x, STRESS_RATIO) for x in LAYER_DEPTHS + BULK_DEPTHS}
UNEQUAL = {(h, b): Crack(N, h, 30, neighbour=b) for h in (2.0, 4.0) for b in NEIGHBOURS}

# A layer as strong as measured at 550 °C
YIELD_RATIO = precarburised_tests.PROOF_STRESS_LAYER / precarburised_tests.PROOF_STRESS_AS_RECEIVED
STRONG_DEPTHS = (1.05, 1.25, 1.5, 2.5, 4.0)
STRONG = {x: Crack(N, 40, 40, 1 / x, YIELD_RATIO) for x in STRONG_DEPTHS}
MODULUS, LAYER_MM = precarburised_tests.MODULUS_AS_RECEIVED, 0.2
STRESSES = (1 / 3, 1 / 2, 2 / 3)  # over the proof stress
WALLS = np.geomspace(0.5, 20, 60)  # over the greatest wall for collapse
WALL_EXAMPLES = (2.0, 4.0)
TUBE_RADIUS = 10.5  # mean radius over the wall, for an inner radius of ten walls
HARDENED = 1.5  # proof stress of a bulk that has hardened in service, over the new steel
START = 0.01  # depth of the crack at the start over the wall, for the life lost by fracture
SHARE_DEPTHS = (1.0, 1.02, 1.05, 1.1, 1.2, 1.35, 1.5, 1.75, 2.0, 2.5, 3.0, 4.0)


def cracks(solved: dict[Crack, Solution]) -> dict:
    """Driving lengths by finite elements, with the closed limits beside them."""

    def length(crack: Crack) -> float:
        return float(solved[crack].driving_force)

    alone = length(SINGLE[N])
    return {
        "reference_factor": EDGE_CRACK,
        "exponent_power": EXPONENT_POWER,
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


def creep_law() -> dict[str, float]:
    """The published creep law, as the strain after t hours in primary creep, C1·t^C2·stress^n1,
    and the rate of secondary creep, C·stress^n. Read back from Part I's model of it."""
    primary, secondary = type_316h.primary_creep_law(), type_316h.secondary_creep_law()
    over_strain, hardening, exponent = type_316h.creep_exponents()
    time = 1 / (1 + hardening)
    return {
        "primary": (primary.rate(1.0, 1.0) / time) ** time,
        "primary_time_exponent": time,
        "primary_stress_exponent": over_strain * time,
        "secondary": secondary.rate(1.0),
        "secondary_stress_exponent": exponent,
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
    relaxing = step * dwell.any_law(1, Q)
    # The transient is set by the elastic field, so it takes the elastic driving length
    transient = step * dwell.transient(exponent, Q) * (EDGE_CRACK / shallow_factor(exponent)) ** Q
    # Both driving lengths are in proportion to the depth, so both terms grow with it as L1 says
    load = (relaxing + transient) / LAW.per_load(shallow_factor(exponent) * depth, BULK_DUCTILITY)
    grown = depth_after(load, depth, [Zone(math.inf, BULK_DUCTILITY)], exponent, law=LAW)
    return {
        "start_stress": start,
        "modulus": full.modulus,
        "youngs_modulus": type_316h.YOUNGS_MODULUS,
        "poisson_ratio": type_316h.POISSON_RATIO,
        "creep_law": creep_law(),
        "exponent": exponent,
        "rows": rows,
        "worst": worst,
        "any_law": dwell.any_law(1, Q),
        "transient": dwell.transient(exponent, Q),
        "example": {
            "hours": hours,
            "depth": depth,
            "any_law_mm": relaxing,
            "norton_mm": step * dwell.norton_worst(exponent, 1, Q)[1],
            "transient_mm": transient,
            "growing_mm": grown - depth,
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


def implied(data: comparison.Tests) -> dict:
    """The bulk ductility that each crack past the layer implies, with nothing assumed for it."""
    rate = (data.strain / data.hours)[comparison.past_layer(data)]
    rows = []
    for spacing in SPACINGS:
        for layer in (0.0, LAYER_DUCTILITY, 0.05):
            values = comparison.implied_ductility(data, spacing, layer)
            low, median, high = np.quantile(values, (0.25, 0.5, 0.75)).tolist()
            rows.append(
                {
                    "spacing": spacing,
                    "layer": layer,
                    "values": values.tolist(),
                    "median": median,
                    "quartiles": [low, high],
                    "least": float(values.min()),
                    "trend": comparison.trend(rate, values),
                }
            )
    return {"rate": rate.tolist(), "rows": rows}


def one_crack_fitted(data: comparison.Tests) -> dict:
    """The bulk ductility at which one crack without neighbours, behind a brittle layer, has the
    right size on average, and how much its depths then scatter about the measured ones."""

    def found(bulk: float) -> dict[str, float]:
        return comparison.against(comparison.predict(data, math.inf, bulk=bulk), data.deepest)

    bulk = brentq(lambda x: found(x)["mean"] - 1, BULK_DUCTILITY, 5.0)
    return {"bulk_ductility": bulk} | found(bulk)


def interrupted_tests() -> dict:
    data = comparison.tests()
    single = comparison.predict(data, math.inf)
    crowded = [comparison.predict(data, s) for s in SPACINGS]
    lower_shelf = type_316h.MEAN_LOWER_SHELF
    return {
        "count": len(data.strain),
        "past_layer": int(comparison.past_layer(data).sum()),
        "implied": implied(data),
        "loads": comparison.loads(data).tolist(),
        "thick": data.thick.tolist(),
        "deepest": data.deepest.tolist(),
        "condition": data.condition.tolist(),
        "layer": data.layer.tolist(),
        "highest_stress": float(data.stress.max()),
        "exponent": {
            "deepest": comparison.fitted_exponent(data.deepest, data),
            "mean": comparison.fitted_exponent(data.mean, data),
        },
        "line": {
            name: comparison.straight_line(data.deepest[chosen], comparison.loads(data)[chosen])
            for name, chosen in (("thick", data.thick), ("thin", ~data.thick))
        },
        "line_by_exponent": [
            {"q": q}
            | comparison.straight_line(
                data.deepest[data.thick], comparison.loads(data, q)[data.thick]
            )
            for q in (0.1, 0.25, 0.5, 0.75, 1.0)
        ],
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
            "single_fitted": one_crack_fitted(data),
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


def fracture_results(solved: dict[Crack, Solution]) -> dict:
    """The layer's part in K, and when fracture comes before the collapse of the ligament."""
    bulk = precarburised_tests.PROOF_STRESS_AS_RECEIVED
    hard = precarburised_tests.PROOF_STRESS_LAYER
    strength = hard / bulk
    extra = fracture.layer_delta(strength, LAYER_MM)
    alone = solved[SINGLE[N]].driving_force
    held = {
        "round": fracture.held_round(TUBE_RADIUS),
        "along": fracture.held_along(TUBE_RADIUS),
    }
    factors = {"wall": fracture.tube_factor} | {
        f"wall_{name}": fracture.long_factor(length) for name, length in held.items()
    }

    def limits(j: float) -> dict[str, float]:
        k = fracture.toughness_from_j(j, MODULUS)
        return {
            "j": j,
            "toughness": k,
            "wall_with_layer": fracture.wall_for_collapse(k, MODULUS, bulk, extra),
        } | {
            name: fracture.wall_for_collapse(k, MODULUS, bulk, factor=factor)
            for name, factor in factors.items()
        }

    def worst(name: str) -> dict[str, float]:
        value, depth = fracture.greatest(factors[name])
        return {"value": float(value), "depth": float(depth)}

    def critical(wall: float, stress: float) -> float:
        """The critical depth over the wall, for a wall given over the greatest for collapse."""
        k = fracture.toughness_for_collapse(1.0, MODULUS, bulk)
        return fracture.critical_depth(wall, stress * bulk, k, MODULUS, bulk) / wall

    return {
        "proof_bulk": bulk,
        "proof_layer": hard,
        "strength_ratio": strength,
        "modulus_gpa": MODULUS / 1000,
        "layer_mm": LAYER_MM,
        "extra_mm": extra,
        "curve_at_yield": fracture.assessment_curve(1.0, MODULUS, bulk),
        "layer_share": [
            {"depth_over_layer": x, "share": fracture.layer_share(1 / x)} for x in SHARE_DEPTHS
        ],
        "strong_layer": [
            {"depth_over_layer": x, "over_bulk": solved[c].driving_force / alone}
            for x, c in STRONG.items()
        ],
        "falling_stress": {str(k): fracture.falling_stress(k) for k in fracture.TUBE},
        "falling_stress_when_held": {
            name: {str(x): fracture.falling_stress_when_held(x, length) for x in (0.3, 0.5, 0.6)}
            for name, length in (held | {"free": math.inf}).items()
        },
        "measured": [row._asdict() | limits(row.j) for row in toughness.MEASURED],
        "cautious": limits(toughness.CAUTIOUS),
        "hardened": {
            "factor": HARDENED,
            **{
                name: fracture.wall_for_collapse(
                    fracture.toughness_from_j(toughness.CAUTIOUS, MODULUS),
                    MODULUS,
                    HARDENED * bulk,
                    factor=factor,
                )
                for name, factor in factors.items()
            },
        },
        "worst": {name: worst(name) for name in factors},
        "held": held,
        "critical": {
            "walls": WALLS.tolist(),
            "stresses": list(STRESSES),
            "depths": [[critical(float(w), s) for w in WALLS] for s in STRESSES],
        },
        "lost": {
            "start": START,
            "stress": STRESSES[1],
            "walls": [
                {"wall": float(w)}
                | lost_life(critical(float(w), STRESSES[1]), 1 - STRESSES[1], START)
                for w in WALLS
            ],
            "examples": [
                {
                    "wall": w,
                    "depths": [critical(w, s) for s in STRESSES],
                    **lost_life(critical(w, STRESSES[1]), 1 - STRESSES[1], START),
                }
                for w in WALL_EXAMPLES
            ],
        },
        "arrest": fracture.toughness_for_arrest(LAYER_MM, hard),
        "life": {"start": LAYER_MM, "critical": 5.0} | lost_life(2.5, 5.0, LAYER_MM),
    }


def layer_rules() -> dict:
    """What the choice of properties does to C*, and what happens at the edge of the layer."""
    data = comparison.tests()
    crossing = []
    for spacing in SPACINGS:
        used = [
            used_ductility(rate, STRESS_RATIO * stress, FIRST_DEPTH, edge, N, spacing)
            for rate, stress, edge in zip(
                data.strain / data.hours, data.stress, data.layer, strict=True
            )
        ]
        crossing.append({"spacing": spacing, "least": float(min(used)), "most": float(max(used))})
    growth = STRESS_RATIO**Q
    return {
        "slower": SLOWER,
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
            [
                *STRONG.values(),
                *SINGLE.values(),
                WIDER,
                *SPACED.values(),
                *LAYERED.values(),
                *UNEQUAL.values(),
            ]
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
        "fracture": fracture_results(solved),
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
