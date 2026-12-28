"""Creep damage in a carburised cylinder under pressure: the numerical study. It writes
results.json next to this file.

    uv run python ../paper/study.py           # rewrite results.json
    uv run python ../paper/study.py --check   # compare with the stored

The wall has the published carburised layers of `part2.precarburised_tests` on
its outer surface, with a creep strength proportional to hardness and three assumed shapes of
the hardness profile, as in Parts II and III. The tube sizes are illustrative: one wall
thickness and three ratios of outer to inner radius. No test on a pressurised carburised tube
was available, so nothing here is compared with one.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

import numpy as np

from part1 import type_316h
from part2 import SHAPES, HardnessProfile
from part2 import carburised_316h as earlier
from part2 import precarburised_tests as tests
from part3 import spindler_factor
from part4 import (
    PUBLISHED,
    creep_cylinder,
    diffusion_factors,
    outer_layer_rings,
    ring_weights,
    spindler_free_surface,
    steady_cylinder,
    surface_strain,
)

HERE = Path(__file__).resolve().parent
LAYER_STUDY = HERE.parents[1] / "part-3-layer-damage" / "paper" / "results.json"

WALL = 3.0  # mm, illustrative
RADIUS_RATIOS = (1.1, 1.25, 1.5)  # outer over inner
POISSON = 0.3  # assumed
LAYER_RINGS, BULK_RINGS = 400, 200
WALL_SHOWN = 3.0  # carburised depths below the surface drawn in the figure
SPINDLER = {
    "ductility depends on rate": type_316h.MULTIAXIAL_DUCTILITY_RATE_DEPENDENT,
    "ductility does not depend on rate": type_316h.MULTIAXIAL_DUCTILITY_RATE_INDEPENDENT,
    "Rice and Tracey": type_316h.MULTIAXIAL_DUCTILITY_RICE_TRACEY,
}
SMDE = type_316h.cast_bq_stress_modified_ductility(550)
REFERENCE_STRESS = 100.0  # MPa: von Mises stress at the surface of the tube without a layer


def as_received_fit() -> tuple[float, float]:
    """Norton fit to the published rates of the High Mn cast as received: the exponent and
    the coefficient per hour."""
    stress, rate = np.array(tests.AS_RECEIVED).T
    exponent, intercept = np.polyfit(np.log(stress), np.log(rate), 1)
    return float(exponent), math.exp(float(intercept)) * 3600.0


N, BULK_COEFFICIENT = as_received_fit()
# every published factor at the free surface of a tube
SURFACE_FACTOR = {name: spindler_free_surface(p, q) for name, (p, q) in SPINDLER.items()} | {
    name: factor(1.0 / math.sqrt(3.0), N) for name, factor in PUBLISHED.items()
}


def _radii(ratio: float) -> tuple[float, float]:
    inner = WALL / (ratio - 1.0)
    return inner, inner + WALL


def _profile(condition: tests.Sectioned, shape: str) -> HardnessProfile:
    return HardnessProfile(
        condition.hardness_ratio, condition.carburised_depth, shape, tests.DEPTH_THRESHOLD
    )


def _exponential_factors(steady, radius: float) -> dict:
    return {
        name: float(
            spindler_factor(steady.principal_ratio(radius), steady.triaxiality(radius), p, q)
        )
        for name, (p, q) in SPINDLER.items()
    }


def _factors(steady, radius: float) -> dict:
    """Every published factor at a radius where the triaxiality is positive."""
    triaxiality = float(steady.triaxiality(radius))
    others = {name: factor(triaxiality, N) for name, factor in PUBLISHED.items()}
    return _exponential_factors(steady, radius) | others


def steady_state() -> dict:
    """The steady state with each published layer on each tube: what the layer does to the
    creep rate, to the stress at the surface and at the bore, and to the triaxiality."""
    rows = []
    for ratio, condition in itertools.product(RADIUS_RATIOS, tests.SECTIONED):
        inner, outer = _radii(ratio)
        by_shape = {}
        for shape in SHAPES:
            profile = _profile(condition, shape)
            edges, ratios, layer = outer_layer_rings(inner, outer, profile, LAYER_RINGS, BULK_RINGS)
            weights = ring_weights(edges, N)
            thickness = np.diff(edges)
            plain = steady_cylinder(edges, np.ones_like(ratios), N, 1.0)
            graded = steady_cylinder(edges, ratios, N, 1.0)
            mean = float(weights[layer] @ ratios[layer] / weights[layer].sum())
            by_thickness = float(thickness[layer] @ ratios[layer] / thickness[layer].sum())
            whole = float(weights @ ratios / weights.sum())
            at_depth = outer - condition.carburised_depth
            by_shape[shape] = {
                "mean_strength": mean,
                "mean_strength_by_thickness": by_thickness,
                "layer_share": float(weights[layer].sum() / weights.sum()),
                "layer_share_by_thickness": float(thickness[layer].sum() / WALL),
                "rate_reduction": whole**N,
                "surface_over_uniform": float(ratios[-1] / mean),
                "surface_stress_over_plain": float(
                    graded.equivalent(outer) / plain.equivalent(outer)
                ),
                "bore_stress_over_plain": float(graded.equivalent(inner) / plain.equivalent(inner)),
                "bore_triaxiality": float(graded.triaxiality(inner)),
                "bore_factor": _exponential_factors(graded, inner),
                "depth_triaxiality": float(graded.triaxiality(at_depth)),
                "depth_triaxiality_plain": float(plain.triaxiality(at_depth)),
                "depth_factor": _factors(graded, at_depth),
                "damage_rate_over_uniform": float((ratios[-1] / mean) ** SMDE.stress_exponent),
                "surface_time_over_plain": whole**N / earlier.DUCTILITY_REDUCTION,
                # damage rate at the surface over that at the bore, for a ductility of the
                # layer lower than the bulk's by the earlier factor
                "surface_over_bore_damage": {
                    name: earlier.DUCTILITY_REDUCTION
                    / ratio**2
                    * factor
                    / spindler_free_surface(*SPINDLER[name])
                    for name, factor in _exponential_factors(graded, inner).items()
                },
            }
        edges = np.array([inner, outer])
        plain = steady_cylinder(edges, np.ones(1), N, 1.0)
        rows.append(
            {
                "radius_ratio": ratio,
                "inner_radius": inner,
                "outer_radius": outer,
                "condition": condition.name,
                "carburised_depth": condition.carburised_depth,
                "bore_over_surface_rate": ratio**2,
                "bore_triaxiality_plain": float(plain.triaxiality(inner)),
                "bore_factor_plain": _exponential_factors(plain, inner),
                # the same without a layer and with one ductility through the wall
                "surface_over_bore_damage_plain": {
                    name: factor / ratio**2 / spindler_free_surface(*SPINDLER[name])
                    for name, factor in _exponential_factors(plain, inner).items()
                },
                "by_shape": by_shape,
            }
        )
    triaxiality, principal_ratio = 1.0 / math.sqrt(3.0), 2.0 / math.sqrt(3.0)
    return {
        "surface_triaxiality": triaxiality,
        "surface_principal_ratio": principal_ratio,
        "surface_factor": SURFACE_FACTOR,
        # what each form gives in uniaxial tension
        "uniaxial_factor": {
            name: float(spindler_factor(1.0, 1.0 / 3.0, p, q)) for name, (p, q) in SPINDLER.items()
        }
        | {name: factor(1.0 / 3.0, N) for name, factor in PUBLISHED.items()},
        # left out of the prediction
        "diffusion_factor": list(diffusion_factors(principal_ratio, triaxiality)),
        "spindler": {name: list(pq) for name, pq in SPINDLER.items()},
        "stress_exponent": SMDE.stress_exponent,
        "ductility_reduction": earlier.DUCTILITY_REDUCTION,
        "rows": rows,
    }


def through_the_wall() -> dict:
    """The von Mises stress through the wall as a ratio to the tube without a layer at the
    same depth, for the figure: the middle tube with the heavier High Mn layer, as the graded
    layer (error-function profile) and as its equivalent uniform layer. Triaxiality and
    Spindler's factor are stored as their largest departure from the tube without a layer."""
    condition = tests.SECTIONED[-1]
    inner, outer = _radii(RADIUS_RATIOS[1])
    edges, ratios, layer = outer_layer_rings(
        inner, outer, _profile(condition, "erfc"), LAYER_RINGS, BULK_RINGS
    )
    weights = ring_weights(edges, N)
    mean = float(weights[layer] @ ratios[layer] / weights[layer].sum())
    plain = steady_cylinder(edges, np.ones_like(ratios), N, 1.0)
    cases = {
        "graded": steady_cylinder(edges, ratios, N, 1.0),
        "uniform": steady_cylinder(edges, np.where(layer, mean, ratios), N, 1.0),
    }
    depth = np.unique(
        np.concatenate(
            (
                np.linspace(0.0, WALL_SHOWN * condition.carburised_depth, 241),
                np.linspace(WALL_SHOWN * condition.carburised_depth, WALL, 60),
            )
        )
    )
    # each ring has one strength, so a depth on an edge is read just inside its ring
    radius = np.clip(outer - depth, inner, np.nextafter(outer, inner))
    p, q = SPINDLER["ductility does not depend on rate"]

    def factor(steady) -> np.ndarray:
        return spindler_factor(steady.principal_ratio(radius), steady.triaxiality(radius), p, q)

    def departure(ratio: np.ndarray) -> float:
        return float(np.abs(ratio - 1.0).max())

    return {
        "condition": condition.name,
        "radius_ratio": RADIUS_RATIOS[1],
        "inner_radius": inner,
        "outer_radius": outer,
        "carburised_depth": condition.carburised_depth,
        "depths_shown": WALL_SHOWN,
        "depth_over_carburised": (depth / condition.carburised_depth).tolist(),
        "stress_over_plain": {
            name: (steady.equivalent(radius) / plain.equivalent(radius)).tolist()
            for name, steady in cases.items()
        },
        # these two stay so close to the tube without a layer that they are not drawn
        "largest_departure": {
            "triaxiality": max(
                departure(steady.triaxiality(radius) / plain.triaxiality(radius))
                for steady in cases.values()
            ),
            "factor": max(departure(factor(steady) / factor(plain)) for steady in cases.values()),
        },
    }


def cracking_in_a_tube() -> dict:
    """What the effective ductility read from the uniaxial tests in Part III would give in a
    tube, if a published factor holds in the layer: the hoop creep strain of the outer surface
    at which the mean crack reaches the carburised depth. An inference; no tube test was
    available to compare it with."""
    cracking = json.loads(LAYER_STUDY.read_text(encoding="utf-8"))["cracking_against_strain"]
    rows = []
    for row in cracking["rows"]:
        if len(row["tests"]) < 6:
            continue
        depth, uniaxial = row["carburised_depth"], row["strain_at_carburised_depth"]
        for ratio in RADIUS_RATIOS:
            _, outer = _radii(ratio)
            # statement C4b puts each factor at the depth at or above its value at the free
            # surface, which is used here
            rows.append(
                {
                    "condition": row["condition"],
                    "radius_ratio": ratio,
                    "uniaxial_strain": uniaxial,
                    "strain_over_ductility": surface_strain(outer, depth, 1.0),
                    "hoop_strain": {
                        name: surface_strain(outer, depth, factor * uniaxial)
                        for name, factor in SURFACE_FACTOR.items()
                    },
                }
            )
    return {"rows": rows}


def before_the_steady_state() -> dict:
    """The time before the steady state, by the solver: a uniform layer of the published depth
    on the outer surface, present at loading or hardening under the held pressure. Pressure is
    set so that the tube without a layer has the reference von Mises stress at its surface in
    the steady state. Strains scale with that stress. The layer has the modulus of the bulk, or
    that of the carburised steel. In a layer that forms under pressure the higher modulus is there
    just after loading, free of stress; one that rises with the strength lies between the two."""
    depth = tests.CONDITIONS[0].carburised_depth
    modulus = tests.MODULUS_AS_RECEIVED
    rows = []
    for ratio, (strength, stiffness) in itertools.product(
        RADIUS_RATIOS,
        ((1.0, 1.0), *itertools.product((1.75, 2.0, 2.27), (1.0, earlier.MODULUS_RATIO))),
    ):
        inner, outer = _radii(ratio)
        edges = np.concatenate(
            (np.linspace(inner, outer - depth, 31), np.linspace(outer - depth, outer, 13)[1:])
        )
        layer = np.arange(len(edges) - 1) >= 30
        unit = BULK_COEFFICIENT ** (-1.0 / N)
        plain = steady_cylinder(edges, unit * np.ones(len(layer)), N, 1.0)
        pressure = REFERENCE_STRESS / float(plain.equivalent(outer))
        final = np.where(layer, strength, 1.0)
        steady = steady_cylinder(edges, unit * final, N, pressure)
        surface_rate = float(steady.equivalent_rate(outer))
        moduli = modulus * np.where(layer, stiffness, 1.0)
        cases = {}
        modes = [("pre-carburised", 0.0)]  # with one modulus also the layer that forms at once
        if stiffness > 1.0:
            modes.append(("at_once", 0.0))
        if strength > 1.0:
            modes += [("over_0.1_%", 1e-3), ("over_1_%", 1e-2)]
        for label, strain in modes:
            span = strain / surface_rate

            def coefficients(hours: float, span=span, final=final, layer=layer) -> np.ndarray:
                done = 1.0 if span == 0.0 else min(hours / span, 1.0)
                now = np.where(layer, 1.0 + (final - 1.0) * done, 1.0)
                return BULK_COEFFICIENT * now**-N

            history = creep_cylinder(
                edges,
                moduli,
                POISSON,
                N,
                coefficients,
                pressure,
                0.0,
                span + 0.03 / surface_rate,
                loading_modulus=None if label == "pre-carburised" else modulus,
            )
            moved = history.displacement[-1]
            hoop_gain = (moved - moved[0]) / outer
            middle = history.middle[-1]
            recorded = 2.0 / math.sqrt(3.0) * hoop_gain * (outer / middle) ** 2
            lag = recorded - history.equivalent_creep_strain[-1]
            creep_lag = (
                2.0 / math.sqrt(3.0) * history.hoop_creep_strain[-1]
                - history.equivalent_creep_strain[-1]
            )
            bore = (
                history.equivalent_creep_strain[0]
                - 2.0 / math.sqrt(3.0) * hoop_gain * (outer / history.middle[0]) ** 2
            )
            cases[label] = {
                "surface_lag_end": float(lag[-1]),
                "surface_lag_end_against_creep_strain": float(creep_lag[-1]),
                "surface_lag_least": float(lag.min()),
                "surface_lag_largest": float(lag.max()),
                "bore_lead_end": float(bore[-1]),
                "surface_triaxiality_least": float(history.triaxiality[-1].min()),
                "surface_triaxiality_largest": float(history.triaxiality[-1].max()),
                "surface_stress_start": float(history.equivalent[-1, 0]),
                "surface_stress_end": float(history.equivalent[-1, -1]),
                "surface_stress_never_falls": bool(
                    np.all(np.diff(history.equivalent[-1]) >= -1e-6)
                ),
                "elastic_scale": float(
                    (history.equivalent[-1, -1] - history.equivalent[-1, 0]) / moduli[-1]
                ),
                "steady_stress_error": float(
                    np.abs(
                        history.equivalent[:, -1] / steady.equivalent(history.middle) - 1.0
                    ).max()
                ),
            }
            if stiffness == 1.0 or label != "pre-carburised":  # one modulus during loading
                # Lamé's solution of the elastic tube with closed ends
                elastic = math.sqrt(3.0) * pressure * (inner * outer / history.middle) ** 2
                elastic /= outer**2 - inner**2
                cases[label]["elastic_stress_error"] = float(
                    np.abs(history.equivalent[:, 0] / elastic - 1.0).max()
                )
        rows.append(
            {
                "radius_ratio": ratio,
                "strength_ratio": strength,
                "modulus_ratio": stiffness,
                "pressure": pressure,
                "surface_steady_stress": float(steady.equivalent(history.middle[-1])),
                "cases": cases,
            }
        )
    return {"depth": depth, "reference_stress": REFERENCE_STRESS, "poisson": POISSON, "rows": rows}


def reading_from_loading() -> dict:
    """The prediction for a tube that is not in its steady state from the start: the strain of
    the outer surface at which the damage at the carburised depth, added up from loading with
    the lowest published factor, reaches one. The layer is uniform and there at loading, with the
    modulus of the carburised steel. The
    factor is that of the stress state at the depth, and for comparison the one at the free
    surface, which the prediction uses."""
    name, (p, q) = min(SPINDLER.items(), key=lambda item: spindler_free_surface(*item[1]))
    strength = 2.27
    rows = []
    for row in cracking_in_a_tube()["rows"]:
        inner, outer = _radii(row["radius_ratio"])
        condition = next(c for c in tests.SECTIONED if c.name == row["condition"])
        start = outer - condition.carburised_depth
        edges = np.concatenate((np.linspace(inner, start, 61), np.linspace(start, outer, 41)[1:]))
        strengths = np.where(np.arange(len(edges) - 1) >= 60, strength, 1.0)
        unit = BULK_COEFFICIENT ** (-1.0 / N)
        plain = steady_cylinder(edges, unit * np.ones(len(strengths)), N, 1.0)
        pressure = REFERENCE_STRESS / float(plain.equivalent(outer))
        steady = steady_cylinder(edges, unit * strengths, N, pressure)
        hours = 0.03 / float(steady.equivalent_rate(outer))
        history = creep_cylinder(
            edges,
            tests.MODULUS_AS_RECEIVED * np.where(strengths > 1.0, earlier.MODULUS_RATIO, 1.0),
            POISSON,
            N,
            BULK_COEFFICIENT * strengths**-N,
            pressure,
            0.0,
            hours,
        )
        ring = 60  # the innermost ring of the layer
        factor = spindler_factor(history.principal_ratio[ring], history.triaxiality[ring], p, q)
        strain = history.equivalent_creep_strain[ring]
        steps = np.diff(strain) * (1.0 / factor[1:] + 1.0 / factor[:-1]) / 2.0
        damage = np.concatenate(([0.0], np.cumsum(steps))) / (row["uniaxial_strain"] / 100.0)
        assert damage[-1] > 1.0
        at_the_surface = 100.0 * strain / (spindler_free_surface(p, q) * row["uniaxial_strain"])
        assert at_the_surface[-1] > 1.0
        moved = history.displacement[-1]
        rows.append(
            {
                "condition": row["condition"],
                "radius_ratio": row["radius_ratio"],
                "steady_from_the_start": row["hoop_strain"][name],
                "hoop_creep_strain": 100.0
                * float(np.interp(1.0, damage, history.hoop_creep_strain[-1])),
                "hoop_creep_strain_with_the_surface_factor": 100.0
                * float(np.interp(1.0, at_the_surface, history.hoop_creep_strain[-1])),
                "diameter": 100.0 * float(np.interp(1.0, damage, (moved - moved[0]) / outer)),
            }
        )
    return {"factor": name, "strength_ratio": strength, "rows": rows}


def run() -> dict:
    return {
        "steady_state": steady_state(),
        "through_the_wall": through_the_wall(),
        "cracking_in_a_tube": cracking_in_a_tube(),
        "before_the_steady_state": before_the_steady_state(),
        "reading_from_loading": reading_from_loading(),
        "wall": WALL,
        "creep_exponent": N,
        "modulus": tests.MODULUS_AS_RECEIVED,
        "modulus_ratio": earlier.MODULUS_RATIO,
    }


def _differences(stored, fresh, path: str = "") -> list[str]:
    if isinstance(stored, dict) and isinstance(fresh, dict):
        if stored.keys() != fresh.keys():
            return [f"{path}: keys differ"]
        return [d for key in stored for d in _differences(stored[key], fresh[key], f"{path}/{key}")]
    if isinstance(stored, list) and isinstance(fresh, list):
        if len(stored) != len(fresh):
            return [f"{path}: lengths differ"]
        pairs = zip(stored, fresh, strict=True)
        return [d for i, (a, b) in enumerate(pairs) for d in _differences(a, b, f"{path}[{i}]")]
    if isinstance(stored, float) or isinstance(fresh, float):
        # The absolute tolerance is for the solver's own residuals, which are about 1e-6 and
        # differ in their third figure from one machine to another.
        close = math.isclose(stored, fresh, rel_tol=1e-6, abs_tol=1e-8)
        return [] if close else [f"{path}: {stored} stored, {fresh} now"]
    return [] if stored == fresh else [f"{path}: {stored!r} stored, {fresh!r} now"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--check", action="store_true", help="compare with the stored results")
    options = parser.parse_args()
    fresh = json.loads(json.dumps(run()))
    target = HERE / "results.json"
    if options.check:
        problems = _differences(json.loads(target.read_text(encoding="utf-8")), fresh)
        if problems:
            raise SystemExit("results.json differs from a fresh run:\n" + "\n".join(problems[:20]))
        print("results.json matches a fresh run")
    else:
        target.write_text(json.dumps(fresh, indent=1) + "\n", encoding="utf-8")
        print(f"wrote {target}")
