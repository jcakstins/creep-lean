"""Creep damage through a carburised layer: the numerical study. It writes results.json next
to this file.

    uv run python ../paper/study.py           # rewrite results.json
    uv run python ../paper/study.py --check   # compare with the stored

The data are the interrupted and sectioned creep tests at 550 °C on pre-carburised Type 316H
steel in `part2.precarburised_tests`. In the bars-in-parallel model every slice
of the section has the creep strain of the specimen, to within a fixed allowance (statements
D1 and D2). The depth to which a specimen has cracked at a given creep strain is then read
as the depth at which the creep ductility equals that strain: an *effective* ductility,
because a crack that has started at the surface concentrates stress ahead of itself, which
the model leaves out.
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.stats import spearmanr

from part1 import type_316h
from part2 import (
    SHAPES,
    HardnessProfile,
    norton_steady,
    round_bar_parts,
    round_bar_slices,
    uniform_layer,
)
from part2 import carburised_316h as earlier
from part2 import precarburised_tests as tests
from part3 import (
    creep_round_bar,
    harden_under_load,
    load_round_bar,
    round_bar_rings,
    spindler_factor,
)

HERE = Path(__file__).resolve().parent
SLICES = 400
SAME_STRAIN = 0.03  # % creep strain: tests this close were interrupted at the same target
POISSON = 0.3  # assumed
LAYER_RINGS, CORE_RINGS = 40, 20
STRONGER = 1.2  # a tensile curve with which the bar flows about as little as the least of the tests
PROOF_RATIO = tests.PROOF_STRESS_LAYER / tests.PROOF_STRESS_AS_RECEIVED
SPINDLER = {
    "ductility depends on rate": type_316h.MULTIAXIAL_DUCTILITY_RATE_DEPENDENT,
    "ductility does not depend on rate": type_316h.MULTIAXIAL_DUCTILITY_RATE_INDEPENDENT,
    "Rice and Tracey": type_316h.MULTIAXIAL_DUCTILITY_RICE_TRACEY,
}


def as_received_fit() -> tuple[float, float]:
    """Norton fit to the published rates of the High Mn cast as received: the exponent and
    the coefficient per hour."""
    stress, rate = np.array(tests.AS_RECEIVED).T
    exponent, intercept = np.polyfit(np.log(stress), np.log(rate), 1)
    return float(exponent), math.exp(float(intercept)) * 3600.0


N, BULK_COEFFICIENT = as_received_fit()
SMDE = type_316h.cast_bq_stress_modified_ductility(550)  # published for another cast of 316H


def _line(x: np.ndarray, y: np.ndarray) -> tuple[float, float]:
    slope, intercept = np.polyfit(x, y, 1)
    return float(slope), float(intercept)


def cracking_against_strain() -> dict:
    """Depth of cracking against creep strain, test by test, and what it says if the cracked
    depth is where the ductility equals the creep strain."""
    rows = []
    for condition in tests.SECTIONED:
        strain = np.array([t.creep_strain for t in condition.tests])
        depth = np.array([t.mean_crack for t in condition.tests])
        hours = np.array([t.hours for t in condition.tests])
        slope, intercept = _line(depth, strain)
        same_strain = []
        for a, b in itertools.combinations(condition.tests, 2):
            if abs(a.creep_strain - b.creep_strain) <= SAME_STRAIN:
                fast, slow = sorted((a, b), key=lambda t: t.hours)
                same_strain.append(
                    {
                        "creep_strain": 0.5 * (a.creep_strain + b.creep_strain),
                        "stresses": [fast.stress, slow.stress],
                        "hours": [fast.hours, slow.hours],
                        "rate_ratio": (fast.creep_strain / fast.hours)
                        / (slow.creep_strain / slow.hours),
                        "depth_ratio": slow.mean_crack / fast.mean_crack,
                    }
                )
        rows.append(
            {
                "condition": condition.name,
                "carburised_depth": condition.carburised_depth,
                "tests": [
                    {
                        "stress": t.stress,
                        "creep_strain": t.creep_strain,
                        "loading_plastic_strain": t.loading_plastic_strain,
                        "hours": t.hours,
                        "mean_crack": t.mean_crack,
                        "crack_scatter": t.crack_scatter,
                        "deepest_crack": t.deepest_crack,
                        "mean_crack_over_depth": t.mean_crack / condition.carburised_depth,
                    }
                    for t in condition.tests
                ],
                # creep strain (%) = intercept + slope * mean crack depth (mm)
                "strain_per_depth": slope,
                "strain_at_surface": intercept,
                "strain_at_carburised_depth": intercept + slope * condition.carburised_depth,
                "rank_correlation_with_strain": float(spearmanr(depth, strain)[0]),
                "rank_correlation_with_hours": float(spearmanr(depth, hours)[0]),
                "rank_correlation_with_loading_strain": float(
                    spearmanr(depth, [t.loading_plastic_strain for t in condition.tests])[0]
                ),
                "same_strain_pairs": same_strain,
            }
        )
    pairs = [pair for row in rows for pair in row["same_strain_pairs"]]
    return {
        "rows": rows,
        "largest_rate_ratio": max(pair["rate_ratio"] for pair in pairs),
        "depth_ratios": sorted(pair["depth_ratio"] for pair in pairs),
        "smallest_strain_with_cracks": min(
            t.creep_strain for c in tests.SECTIONED for t in c.tests
        ),
    }


def _profile(condition: tests.Sectioned, shape: str) -> HardnessProfile:
    return HardnessProfile(
        condition.hardness_ratio, condition.carburised_depth, shape, tests.DEPTH_THRESHOLD
    )


def stress_modified_ductility() -> dict:
    """The published stress-modified ductility of another cast, evaluated at the local stress
    of the layer with nothing fitted: creep strength proportional to hardness, three assumed
    profile shapes, and the average creep rate of each test."""
    by_shape = {}
    for shape in SHAPES:
        ratios, rates, exponents = [], [], {}
        for condition in tests.SECTIONED:
            profile = _profile(condition, shape)
            shares, strengths = round_bar_slices(tests.SPECIMEN_DIAMETER, profile, SLICES)
            mean_strength = float(shares @ strengths)
            local, strain = [], []
            for test in condition.tests:
                rate = test.creep_strain / 100.0 / test.hours
                strength = float(profile.ratio(test.mean_crack))
                stress = test.stress / mean_strength * strength
                predicted = (
                    SMDE.coefficient * rate**SMDE.rate_exponent * stress ** (-SMDE.stress_exponent)
                )
                ratios.append(test.creep_strain / 100.0 / predicted)
                rates.append(rate)
                local.append(strength)
                strain.append(test.creep_strain)
            # the exponent m in strain ~ strength^(-m) at the depth of cracking
            exponents[condition.name] = -_line(np.log(local), np.log(strain))[0]
        logs = np.log(ratios)
        by_shape[shape] = {
            "observed_over_predicted_median": float(np.exp(np.median(logs))),
            "observed_over_predicted_range": [float(min(ratios)), float(max(ratios))],
            "scatter_factor": float(np.exp(logs.std())),
            # slope of log(observed / predicted) against log(average creep rate)
            "trend_with_rate": _line(np.log(rates), logs)[0],
            "stress_exponent_from_cracking": exponents,
        }
    return {
        "rate_exponent": SMDE.rate_exponent,
        "stress_exponent": SMDE.stress_exponent,
        "by_shape": by_shape,
    }


def uniform_layer_damage() -> dict:
    """What a uniform layer with the mean strength understates at the surface, if the creep
    strength follows the hardness and the ductility falls with stress (statement D5). The strength
    at the surface is that of the peak hardness, not that of the first slice."""
    rows = []
    for condition in tests.SECTIONED:
        peak_over_mean = []
        for shape in SHAPES:
            (shares, strengths), _ = round_bar_parts(
                tests.SPECIMEN_DIAMETER, _profile(condition, shape), SLICES
            )
            mean = uniform_layer(shares, strengths, N).mean_strength
            peak_over_mean.append(condition.hardness_ratio / mean)
        rows.append(
            {
                "condition": condition.name,
                "surface_over_mean_strength": peak_over_mean,
                "damage_rate_factor": [r**SMDE.stress_exponent for r in peak_over_mean],
            }
        )
    return {"stress_exponent": SMDE.stress_exponent, "rows": rows}


# The load (MPa) and creep strength ratio of the case whose history the paper draws.
SHOWN = (240.0, 2.0)


def carburised_in_service() -> dict:
    """A layer that hardens while the section is under load, against a specimen carburised
    first and loaded after. Loaded while alike, the layer starts at the mean stress and gains
    stress as it hardens, so by statement D1 its creep strain is below the specimen's. The
    layers are the two of the High Mn cast. Each case is solved for a layer that keeps the modulus
    of the bulk, as in statements S1 and S2, and for one whose modulus rises to that of the
    carburised steel in step with its strength."""
    modulus = tests.MODULUS_AS_RECEIVED
    rows = []
    curves = {}
    for condition, load, strength in itertools.product(
        tests.CONDITIONS, (100.0, 240.0), (1.75, 2.0, 2.27)
    ):
        share = tests.layer_share(condition.carburised_depth)
        shares = np.array([1.0 - share, share])
        final = BULK_COEFFICIENT * np.array([1.0, strength**-N])
        steady = norton_steady(load, shares, final, N)
        bound = (steady[1] - load) / modulus
        steady_rate = float(final[0] * steady[0] ** N)
        lags, stiffer = {}, {}
        for (label, strains), (kind, ratio) in itertools.product(
            (("at_once", 0.0), ("over_0.1_%", 1e-3), ("over_1_%", 1e-2)),
            ((lags, 1.0), (stiffer, earlier.MODULUS_RATIO)),
        ):
            hardening_hours = strains / steady_rate  # the specimen creeps about this far in it

            def formed(hours: float, span=hardening_hours) -> float:
                """The share of the change of the layer's properties that is complete."""
                return float(hours > 0.0) if span == 0.0 else min(hours / span, 1.0)

            def coefficients(hours: float, formed=formed, target=strength) -> np.ndarray:
                strength_now = 1.0 + (target - 1.0) * formed(hours)
                return BULK_COEFFICIENT * np.array([1.0, strength_now**-N])

            def moduli(hours: float, formed=formed, ratio=ratio) -> np.ndarray:
                return modulus * np.array([1.0, 1.0 + (ratio - 1.0) * formed(hours)])

            history = harden_under_load(
                load, shares, moduli, N, coefficients, hardening_hours + 0.03 / steady_rate
            )
            gained = history.total_strain - history.total_strain[0]
            lag = gained - history.creep_strain[1]
            kind[label] = {
                "largest": float(lag.max()),
                "least": float(lag.min()),
                "final": float(lag[-1]),
            }
            if ratio > 1.0 and (condition, load, strength) == (tests.CONDITIONS[0], *SHOWN):
                # one case kept as a curve for the figure: about eighty points of it
                kept = np.unique(np.linspace(0, len(gained) - 1, 80).round().astype(int))
                curves[label] = {
                    "specimen_creep_strain": gained[kept].tolist(),
                    "lag": lag[kept].tolist(),
                }
        rows.append(
            {
                "layer_share": share,
                "load": load,
                "strength_ratio": strength,
                "layer_steady_stress": float(steady[1]),
                "lag_bound": float(bound),
                "lag": lags,
                "lag_with_layer_modulus": stiffer,
            }
        )
    share = tests.layer_share(tests.CONDITIONS[0].carburised_depth)
    shown = {"layer_share": share, "load": SHOWN[0], "strength_ratio": SHOWN[1], "curves": curves}
    return {"rows": rows, "shown": shown}


def _sideways(history, load: float, steady: np.ndarray, surface_modulus: float) -> dict:
    """What the radial and hoop stresses of one dwell amount to, at the surface and on the
    axis. Triaxialities and damage are ratios to uniaxial tension."""
    stress = np.stack((history.radial, history.hoop, history.axial))
    triaxiality = 3.0 * stress.mean(axis=0) / history.equivalent
    principal = stress.max(axis=0) / history.equivalent
    worst = int(np.argmin(history.hoop[-1]))
    carried = history.axial[-1, worst] - history.axial[0, worst]
    factors, damage = {}, {}
    for name, (p, q) in SPINDLER.items():
        factor = spindler_factor(principal, stress.mean(axis=0) / history.equivalent, p, q)
        factors[name] = {
            "surface_highest": float(factor[-1].max()),
            "axis_lowest": float(factor[0].min()),
        }
        # ductility exhaustion with the factor, over the same without it, at the end
        spent = np.trapezoid(1.0 / factor, history.equivalent_creep_strain, axis=1)
        damage[name] = {
            "surface": float(spent[-1] / history.axial_creep_strain[-1, -1]),
            "axis": float(spent[0] / history.axial_creep_strain[0, -1]),
        }
    return {
        "surface_hoop_lowest": float(history.hoop[-1, worst]),
        "surface_hoop_highest": float(history.hoop[-1].max()),
        "hoop_over_axial_carried": float(history.hoop[-1, worst] / carried),
        "axis_radial_highest": float(history.radial[0].max()),
        "surface_triaxiality_lowest": float(triaxiality[-1].min()),
        "axis_triaxiality_highest": float(triaxiality[0].max()),
        "surface_mises_over_axial_highest": float(
            (history.equivalent[-1] / history.axial[-1]).max()
        ),
        # the sideways term in the elastic axial strain of the surface slice, as a strain
        "sideways_strain": float(
            POISSON * np.abs(history.radial[-1] + history.hoop[-1]).max() / surface_modulus
        ),
        "factor": factors,
        "damage_over_uniaxial": damage,
        "surface_hoop_at_end": float(history.hoop[-1, -1]),
        "surface_axial_at_end_over_steady": float(history.axial[-1, -1] / steady[-1]),
    }


def sideways_stress() -> dict:
    """Radial and hoop stress in the round test bar, which bars in parallel leave out. The
    published layers on the 7 mm bar, graded by hardness, held at one load until the specimen
    has crept `dwell_strain`. The ways to the start of the dwell: loaded elastically; loaded
    plastically with a tensile strength that follows hardness, or that reaches the published
    ratio of proof stresses at the surface; and loaded while alike, the layer hardening
    after. In plastic loading every ring flows by the rule of von Mises. The core follows the
    tensile curve of the bulk, and a harder ring carries its tensile strength times the stress
    of that curve at the same plastic strain. With the curve as published the bar flows by more
    than one per cent. Some of the published tests flowed by a few tenths of a per cent, so
    both plastic cases are solved again with every stress of the curve `STRONGER` times as high.
    The modulus rises with hardness to that of the carburised steel. In the layer that forms under
    load it has this value just after loading, free of stress."""
    load, dwell_strain, hardening_strain = 240.0, 0.015, 1e-3
    radius = 0.5 * tests.SPECIMEN_DIAMETER
    rows = []
    for condition, shape in itertools.product(tests.SECTIONED, SHAPES):
        edges, ratios = round_bar_rings(radius, _profile(condition, shape), LAYER_RINGS, CORE_RINGS)
        shares = np.diff(edges**2) / radius**2
        final = BULK_COEFFICIENT * ratios**-N
        steady = norton_steady(load, shares, final, N)
        steady_rate = float(final[0] * steady[0] ** N)
        hours = dwell_strain / steady_rate
        hardened = (ratios - 1.0) / (condition.hardness_ratio - 1.0)  # one at the surface
        moduli = tests.MODULUS_AS_RECEIVED * (1.0 + (earlier.MODULUS_RATIO - 1.0) * hardened)
        cases = {}

        def solve(
            coefficients,
            plastic=None,
            loading_modulus=None,
            hours=hours,
            edges=edges,
            steady=steady,
            moduli=moduli,
        ) -> dict:
            history = creep_round_bar(
                edges, moduli, POISSON, N, coefficients, load, hours, plastic, loading_modulus
            )
            return _sideways(history, load, steady, float(moduli[-1]))

        cases["loaded elastically"] = solve(final)
        for (name, surface), raised in itertools.product(
            (
                ("loaded plastically, tensile strength as hardness", condition.hardness_ratio),
                ("loaded plastically, published proof stresses", PROOF_RATIO),
            ),
            (1.0, STRONGER),
        ):
            if raised > 1.0:
                name += ", stronger curve"
            tensile = 1.0 + (surface - 1.0) * hardened
            curve = earlier.BULK_TENSILE
            plastic = load_round_bar(
                edges, moduli, POISSON, raised * curve.strength * tensile, curve.exponent, load
            )
            cases[name] = solve(final, plastic)
            cases[name]["surface_plastic_strain"] = -float(plastic[-1].sum())
            cases[name]["axis_plastic_strain"] = -float(plastic[0].sum())
        span = hardening_strain / steady_rate

        def hardening(time: float, span=span, ratios=ratios) -> np.ndarray:
            done = min(time / span, 1.0)
            return BULK_COEFFICIENT * (1.0 + (ratios - 1.0) * done) ** -N

        cases["hardened under load"] = solve(hardening, loading_modulus=tests.MODULUS_AS_RECEIVED)
        rows.append(
            {
                "condition": condition.name,
                "shape": shape,
                "surface_steady_stress": float(steady[-1]),
                "axis_steady_stress": float(steady[0]),
                "cases": cases,
            }
        )
    return {
        "load": load,
        "poisson": POISSON,
        "dwell_strain": dwell_strain,
        "hardening_strain": hardening_strain,
        "stronger_curve": STRONGER,
        "published_loading_strain": [
            test.loading_plastic_strain
            for condition in tests.SECTIONED
            for test in condition.tests
            if test.stress == load
        ],
        "thin_layer_ratio": -(1.0 - 2.0 * POISSON) / (2.0 - POISSON),
        "rows": rows,
    }


def run() -> dict:
    return {
        "cracking_against_strain": cracking_against_strain(),
        "stress_modified_ductility": stress_modified_ductility(),
        "uniform_layer_damage": uniform_layer_damage(),
        "carburised_in_service": carburised_in_service(),
        "sideways_stress": sideways_stress(),
        "earlier_values": {
            "layer_ductility": earlier.LAYER_DUCTILITY,
            "ductility_reduction": earlier.DUCTILITY_REDUCTION,
        },
        "creep_exponent": N,
        "modulus": tests.MODULUS_AS_RECEIVED,
        "modulus_ratio": earlier.MODULUS_RATIO,
        "carburised_steel": {
            "layer_modulus": earlier.LAYER_MODULUS,
            "bulk_modulus": earlier.BULK_MODULUS,
        },
        "tests": sum(len(condition.tests) for condition in tests.SECTIONED),
    }


SIDEWAYS = (
    "surface_hoop_lowest",
    "surface_hoop_highest",
    "surface_hoop_at_end",
    "axis_radial_highest",
)
SIDEWAYS_ERROR = 1e-5
"""In MPa. These stresses are what is left when parts of some hundred MPa cancel. The solver knows
each part to about 1e-9 of itself, and what is left no better, however small it is."""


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
        error = SIDEWAYS_ERROR if path.endswith(SIDEWAYS) else 1e-12
        close = math.isclose(stored, fresh, rel_tol=1e-6, abs_tol=error)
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
