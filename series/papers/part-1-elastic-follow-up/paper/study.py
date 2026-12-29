"""The numerical experiments of the Topic 1 paper: how large are the proved effects for a
realistic material, and do the conclusions hold in the cases that no theorem covers?

Every number in the paper's tables and figures comes from `results.json`, which this script
writes. `paper.py` only typesets it.

    python study.py            # run every experiment and rewrite results.json (about 4 minutes)
    python study.py --check    # run them and fail if results.json no longer matches

The material is mean Type 316H at 550 °C from public data (`part1.type_316h`). This
is an illustration of the model, not an assessment of any component.
"""

from __future__ import annotations

import json
import math
import sys
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from itertools import combinations, pairwise, product
from pathlib import Path
from statistics import median

from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar

from part1 import (
    ConstrainedDuctility,
    CreepLaw,
    Ductility,
    Material,
    Segment,
    SeriesBar,
    constrained_master_curve,
    constrained_reference_damage,
    critical_constraint,
    damage_bound,
    longest_useful_dwell,
    master_curve,
    monotone_constraint,
    reference_damage,
    simulate_dwell,
    triaxiality_sensitivity,
    turning_points,
    type_316h,
    worst_relaxation_ratio,
)

RESULTS = Path(__file__).with_name("results.json")

MATERIAL = type_316h.material(550)
FOLLOW_UPS = (1.0, 1.5, 2.0, 3.0, 5.0, 10.0, math.inf)

# Creep-rate multipliers that span the scatter of creep rates from cast to cast. Published
# probabilistic R5 assessments use a scatter of 0.3805 in log10 of the creep strain rate
# (Zentuti et al. 2020, Table 1). Read as a standard deviation, two of them are a factor of
# 5.8 either way, which the band below covers.
CREEP_RATE_FACTORS = (0.17, 0.3, 0.5, 1.0, 2.0, 3.0, 6.0)

# A much wider range, used where the question is "whatever the creep rate": 0.01 to 1000.
WIDE_CREEP_RATE_FACTORS = tuple(10.0 ** (k / 4) for k in range(-8, 13))

PRIMARY_STRESS = 60.0  # MPa, a representative primary (pressure) stress
CARRIED_IN_STRAIN = 0.01  # creep strain from earlier dwells, enough to exhaust primary creep


def damage(material: Material, **conditions: float) -> float:
    """Creep damage of one dwell."""
    return simulate_dwell(material, **conditions).total_damage


def follow_up_scan() -> dict:
    """Does a larger follow-up factor always give at least as much damage per dwell?

    Lean proves it without strain hardening, and with strain hardening when there is no
    primary load (statement G11a, which covers this creep law and these ductilities). With
    both it is false in general (G10), and `follow_up_long_dwells` looks for the exceptions.
    """
    rows = []
    for stress_exponent, start_stress, hours, primary_stress, prior_strain, factor in product(
        (0.0, 1.0, 2.0),
        (150.0, 200.0, 300.0, 400.0),
        (500.0, 10000.0),
        (0.0, PRIMARY_STRESS, 100.0),
        (0.0, CARRIED_IN_STRAIN),
        (CREEP_RATE_FACTORS[0], 1.0, CREEP_RATE_FACTORS[-1]),
    ):
        material = replace(
            MATERIAL, ductility=type_316h.ductility(stress_exponent=stress_exponent)
        ).with_creep_scaled(factor)
        damages = [
            damage(
                material,
                start_stress=start_stress,
                hours=hours,
                follow_up=follow_up,
                primary_stress=primary_stress,
                prior_creep_strain=prior_strain,
            )
            for follow_up in FOLLOW_UPS
        ]
        rows.append(
            {
                "ductility_stress_exponent": stress_exponent,
                "start_stress": start_stress,
                "hours": hours,
                "primary_stress": primary_stress,
                "prior_creep_strain": prior_strain,
                "creep_rate_factor": factor,
                "damage": damages,
            }
        )
    step_ratios = [
        later / earlier
        for row in rows
        for earlier, later in zip(row["damage"], row["damage"][1:], strict=False)
    ]
    # Statement E11: without strain hardening and without a primary load, damage grows at most
    # in proportion to the follow-up factor. Does that survive strain hardening alone? Growth
    # above 1 means it does not. The dwells with a primary load would mix the two conditions.
    unloaded = [row for row in rows if row["primary_stress"] == 0]
    restarted = [row["damage"] for row in unloaded if row["prior_creep_strain"] == 0]
    carried = [row["damage"] for row in unloaded if row["prior_creep_strain"] > 0]
    return {
        "follow_ups": FOLLOW_UPS,
        "cases": len(rows),
        "non_decreasing": sum(row["damage"] == sorted(row["damage"]) for row in rows),
        "smallest_step_ratio": min(step_ratios),
        "proportional_growth": {
            "primary_creep_restarted": _exceedance(restarted),
            "creep_strain_carried_in": _exceedance(carried),
        },
        "rows": rows,
    }


def follow_up_long_dwells() -> dict:
    """How much can the damage fall as the follow-up factor rises, with a primary load and
    strain hardening together? Dwells of three to thirty years, with the public creep law and
    the ductility with shelves, and with the primary branch of that law on its own and the
    ductility without shelves."""
    primary_only = replace(
        MATERIAL,
        creep=type_316h.primary_creep_law(550),
        ductility=MATERIAL.ductility.without_shelves(),
    )
    public = [
        replace(MATERIAL, ductility=type_316h.ductility(stress_exponent=m1)).with_creep_scaled(k)
        for m1 in (0.0, 1.0, 2.0)
        for k in (CREEP_RATE_FACTORS[0], 1.0, CREEP_RATE_FACTORS[-1])
    ]
    return {
        "follow_ups": FOLLOW_UPS,
        "public_law": _falls(public),
        "primary_branch": _falls([primary_only]),
    }


def counterexample() -> dict:
    """The case of statement G10 in the dwell solver: a creep rate stress^2 / strain, a primary
    stress of 1 and a ductility equal to the creep rate between 1 and 100. Lean proves that the
    damage is at least 19 with a follow-up factor of 1 and less than 15 with 10."""
    # the creep curve strain = (2 time)^(1/2) * stress has this creep rate
    material = Material(
        100.0,
        CreepLaw.from_creep_curve(math.sqrt(2.0), 1.0, 0.5),
        Ductility(1.0, 1.0, lower_shelf=1.0, upper_shelf=100.0),
    )
    follow_ups = (1.0, 10.0)
    damages = [
        damage(material, start_stress=201.0, hours=240.0, follow_up=follow_up, primary_stress=1.0)
        for follow_up in follow_ups
    ]
    assert damages[0] >= 19.0
    assert damages[1] < 15.0
    return {"follow_ups": follow_ups, "damage": damages}


def creep_law_exponents() -> list[dict]:
    """The exponents of the public creep law at each temperature of its table. The theorems on
    strain hardening (G11, G11a, G12b) need 1 <= secondary <= primary and hardening >= 0."""
    rows = []
    for temperature in type_316h.TEMPERATURES:
        primary, hardening, secondary = type_316h.creep_exponents(temperature)
        assert 1.0 <= secondary <= primary
        assert hardening >= 0.0
        rows.append(
            {
                "temperature": temperature,
                "primary_stress_exponent": primary,
                "strain_exponent": hardening,
                "secondary_stress_exponent": secondary,
            }
        )
    return rows


def _falls(materials: list[Material]) -> dict:
    """The cases in which the damage falls between two follow-up factors, and the largest
    fall as a ratio of the later damage to the earlier."""
    rows = []
    for material, start_stress, hours, primary_stress in product(
        materials,
        (150.0, 200.0, 300.0, 400.0),
        (30000.0, 100000.0, 300000.0),
        (PRIMARY_STRESS, 100.0, 150.0),
    ):
        damages = [
            damage(
                material,
                start_stress=start_stress,
                hours=hours,
                follow_up=follow_up,
                primary_stress=primary_stress,
            )
            for follow_up in FOLLOW_UPS
        ]
        rows.append(
            {
                "ductility_stress_exponent": material.ductility.stress_exponent,
                "start_stress": start_stress,
                "hours": hours,
                "primary_stress": primary_stress,
                "damage": damages,
                "lowest_over_earlier": min(
                    later / earlier for earlier, later in combinations(damages, 2)
                ),
                "no_relaxation_over_largest": damages[-1] / max(damages[:-1]),
            }
        )
    worst = min(rows, key=lambda row: row["lowest_over_earlier"])
    return {
        "cases": len(rows),
        "falling": sum(row["lowest_over_earlier"] < 1 - 1e-6 for row in rows),
        "worst": worst,
        "smallest_no_relaxation_over_largest": min(
            row["no_relaxation_over_largest"] for row in rows
        ),
    }


def _exceedance(cases: list[list[float]]) -> dict:
    """(Growth in damage) / (growth in follow-up factor) between finite follow-up factors, at
    most 1 when the damage grows no faster than in proportion: its largest value between
    successive factors and between any two, and the number of `cases` in which it exceeds 1.
    A case holds the damage for every factor."""
    steps, ranges = [], []
    for damages in cases:
        finite = [(z, d) for z, d in zip(FOLLOW_UPS, damages, strict=True) if not math.isinf(z)]
        steps.append(max((d2 / d1) / (z2 / z1) for (z1, d1), (z2, d2) in pairwise(finite)))
        ranges.append(max((d2 / d1) / (z2 / z1) for (z1, d1), (z2, d2) in combinations(finite, 2)))
    return {
        "cases": len(cases),
        "above_proportional": sum(step > 1 + 1e-9 for step in steps),
        "largest_growth_over_proportional": max(steps),
        "largest_growth_over_proportional_in_the_range": max(ranges),
    }


def follow_up_benefit() -> dict:
    """What is a lower follow-up factor worth? Damage per dwell for each factor.

    The creep strain of each dwell is kept too: the creep law's source gives it as valid up
    to 1 % strain, so the paper has to say which entries go beyond that.
    """
    rows = []
    for start_stress, hours in product(
        (150.0, 200.0, 250.0, 300.0, 400.0), (500.0, 1500.0, 10000.0)
    ):
        dwells = [
            simulate_dwell(
                MATERIAL,
                start_stress=start_stress,
                hours=hours,
                follow_up=follow_up,
                primary_stress=PRIMARY_STRESS,
            )
            for follow_up in FOLLOW_UPS
        ]
        rows.append(
            {
                "start_stress": start_stress,
                "hours": hours,
                "damage": [dwell.total_damage for dwell in dwells],
                "creep_strain": [dwell.total_creep_strain for dwell in dwells],
                "end_stress": [dwell.end_stress for dwell in dwells],
            }
        )
    return {"follow_ups": FOLLOW_UPS, "primary_stress": PRIMARY_STRESS, "rows": rows}


def creep_scatter() -> dict:
    """Is the fastest-creeping cast the worst case for damage per dwell?

    Faster creep relaxes the stress sooner, which shortens the time at high stress but puts
    more creep strain into the dwell. Which wins depends on the ductility curve.
    """
    mean = type_316h.ductility()
    variants = {
        "primary creep restarted": {},
        "with primary load": {"primary_stress": PRIMARY_STRESS},
        "creep strain carried in": {"prior_creep_strain": CARRIED_IN_STRAIN},
        "lower-bound ductility": {
            "ductility": type_316h.ductility(lower_shelf=type_316h.LOWER_BOUND_LOWER_SHELF)
        },
        "knee 10 times lower": {
            "ductility": type_316h.ductility(knee_rate=type_316h.KNEE_RATE / 10)
        },
        "knee 100 times lower": {
            "ductility": type_316h.ductility(knee_rate=type_316h.KNEE_RATE / 100)
        },
        "no shelves": {"ductility": mean.without_shelves()},
    }
    result = {"creep_rate_factors": CREEP_RATE_FACTORS, "variants": {}}
    for name, changes in variants.items():
        changes = dict(changes)
        material = replace(MATERIAL, ductility=changes.pop("ductility", mean))
        rows = []
        for start_stress, hours, follow_up in product(
            (150.0, 200.0, 250.0, 300.0, 400.0), (500.0, 1500.0, 10000.0), (1.0, 3.0)
        ):
            conditions = dict(
                start_stress=start_stress, hours=hours, follow_up=follow_up, **changes
            )
            damages = [
                damage(material.with_creep_scaled(factor), **conditions)
                for factor in CREEP_RATE_FACTORS
            ]
            mean_dwell = simulate_dwell(material, **conditions)
            rows.append(
                {
                    "start_stress": start_stress,
                    "hours": hours,
                    "follow_up": follow_up,
                    "damage": damages,
                    "worst_over_fastest": max(damages) / damages[-1],
                    "worst_factor": CREEP_RATE_FACTORS[damages.index(max(damages))],
                    "end_over_start_stress": mean_dwell.end_stress / start_stress,
                    "rate_dependent_share": mean_dwell.total_rate_dependent_damage
                    / mean_dwell.total_damage,
                }
            )
        result["variants"][name] = rows
    return result


def sensitivity_identity() -> list[dict]:
    """Check the identity that explains the creep-scatter results. With D the damage per
    dwell and A the creep-rate factor,

        A dD/dA = hours * (damage rate at the end) - (ductility slope) * (rate-dependent damage).

    Lean proves it for Norton creep and a ductility without shelves (statement F1), where
    all of the damage is rate-dependent.
    """
    cases = [
        ("300 MPa, 1500 h, Z = 3", MATERIAL, dict(start_stress=300.0, hours=1500.0, follow_up=3.0)),
        (
            "300 MPa, 1500 h, Z = 1, primary load",
            MATERIAL,
            dict(start_stress=300.0, hours=1500.0, follow_up=1.0, primary_stress=PRIMARY_STRESS),
        ),
        (
            "400 MPa, 10000 h, Z = 1, stress-dependent ductility",
            replace(MATERIAL, ductility=type_316h.ductility(stress_exponent=1.0)),
            dict(start_stress=400.0, hours=10000.0, follow_up=1.0),
        ),
    ]
    step = 1e-3
    rows = []
    for label, material, conditions in cases:
        for factor in (0.5, 1.0, 3.0):
            faster = damage(material.with_creep_scaled(factor * (1 + step)), **conditions)
            slower = damage(material.with_creep_scaled(factor * (1 - step)), **conditions)
            dwell = simulate_dwell(material.with_creep_scaled(factor), **conditions)
            rows.append(
                {
                    "case": label,
                    "creep_rate_factor": factor,
                    "finite_difference": (faster - slower) / (2 * step),
                    "identity": conditions["hours"] * dwell.end_damage_rate
                    - material.ductility.rate_exponent * dwell.total_rate_dependent_damage,
                }
            )
    return rows


def master_curve_study() -> dict:
    """Statements F9 to F12 in numbers: the master curve of dwell damage, the worst-case
    relaxation ratio, and the bound on dwell damage that needs no creep coefficient.

    The closed forms are proved for Norton creep, a power-law ductility, constant follow-up
    and no primary load. The dwell solver knows nothing of them, so the first three parts are
    checks. The last part compares the bound with the full 316H model, which has primary
    creep and which no theorem covers.
    """
    exponent = type_316h.secondary_creep_exponent(550)
    shelved = MATERIAL.ductility
    power_law = shelved.without_shelves()
    norton = replace(MATERIAL, creep=type_316h.secondary_creep_law(550), ductility=power_law)
    worst = worst_relaxation_ratio(exponent, power_law)
    peak = master_curve(worst, exponent, power_law)

    def on_curve(material: Material, conditions: dict, factor: float) -> dict:
        """One dwell as a point on the axes of the master curve."""
        dwell = simulate_dwell(material.with_creep_scaled(factor), **conditions)
        reference = reference_damage(material.modulus, power_law, **conditions)
        return conditions | {
            "creep_rate_factor": factor,
            "relaxation_ratio": dwell.end_stress / conditions["start_stress"],
            "damage_over_reference": dwell.total_damage / reference,
        }

    grid = [
        dict(start_stress=start_stress, hours=hours, follow_up=follow_up)
        for follow_up, start_stress, hours in product(
            (1.0, 3.0, 10.0), (200.0, 300.0, 400.0), (500.0, 1500.0, 10000.0)
        )
    ]
    factors = (CREEP_RATE_FACTORS[0], 1.0, CREEP_RATE_FACTORS[-1])
    norton_points = [on_curve(norton, c, f) for c, f in product(grid, factors)]
    full_points = [on_curve(MATERIAL, c, f) for c, f in product(grid, factors)]

    # The creep-rate factor that gives the most damage, found by searching with the solver.
    search = []
    for start_stress, follow_up in product((300.0, 400.0), (1.0, 3.0)):
        conditions = dict(start_stress=start_stress, hours=1500.0, follow_up=follow_up)
        found = minimize_scalar(
            lambda log_factor, c=conditions: (
                -damage(norton.with_creep_scaled(10.0**log_factor), **c)
            ),
            bounds=(-3.0, 9.0),
            method="bounded",
            options={"xatol": 1e-7},
        )
        search.append(on_curve(norton, conditions, 10.0**found.x))

    ratios = [k / 200 for k in range(4, 200)]
    return {
        "creep_exponent": exponent,
        "rate_exponent": power_law.rate_exponent,
        "worst_relaxation_ratio": worst,
        "peak": peak,
        # the range of relaxation ratios over which the curve is within 10 % of its peak
        "plateau": [
            brentq(lambda x: master_curve(x, exponent, power_law) - 0.9 * peak, 1e-3, worst),
            brentq(lambda x: master_curve(x, exponent, power_law) - 0.9 * peak, worst, 0.999),
        ],
        "exponents": [
            {
                "creep_exponent": n,
                "rate_exponent": n1,
                "stress_exponent": m1,
                "worst_relaxation_ratio": worst_relaxation_ratio(n, variant),
                "peak": master_curve(worst_relaxation_ratio(n, variant), n, variant),
            }
            for n, (n1, m1) in product(
                (5.0, exponent, 10.0), ((0.28, 0.0), (0.28, 1.0), (0.5, 0.0))
            )
            for variant in [replace(power_law, rate_exponent=n1, stress_exponent=m1)]
        ],
        "curve": {
            "relaxation_ratio": ratios,
            "damage_over_reference": [master_curve(x, exponent, power_law) for x in ratios],
        },
        "norton_points": norton_points,
        "largest_gap_from_curve": max(
            abs(
                point["damage_over_reference"]
                / master_curve(point["relaxation_ratio"], exponent, power_law)
                - 1
            )
            for point in norton_points
        ),
        "full_model_points": full_points,
        "solver_search": search,
        "bound": _bound_study(exponent),
    }


def _bound_study(exponent: float) -> dict:
    """The bound that needs no creep coefficient against computed damage, over a wide range
    of creep rates. Norton creep with the shelved ductility is the case the theorems cover.
    The full law (primary creep restarted, or carried in) is covered by no theorem."""
    shelved = MATERIAL.ductility
    strain_free = dict(prior_creep_strain=0.0)
    models = {
        "Norton creep": (replace(MATERIAL, creep=type_316h.secondary_creep_law(550)), strain_free),
        "full law, primary creep restarted": (MATERIAL, strain_free),
        "full law, creep strain carried in": (
            MATERIAL,
            dict(prior_creep_strain=CARRIED_IN_STRAIN),
        ),
    }
    rows = []
    for (name, (material, extra)), follow_up, start_stress, hours in product(
        models.items(),
        (1.0, 3.0, 10.0),
        (150.0, 200.0, 250.0, 300.0, 400.0),
        (500.0, 1500.0, 10000.0),
    ):
        conditions = dict(start_stress=start_stress, hours=hours, follow_up=follow_up)
        damages = {
            factor: damage(material.with_creep_scaled(factor), **conditions, **extra)
            for factor in WIDE_CREEP_RATE_FACTORS
        }
        rows.append(
            conditions
            | {
                "model": name,
                "mean_law_damage": damages[1.0],
                "largest_damage": max(damages.values()),
                "bound": damage_bound(material.modulus, shelved, exponent, **conditions),
                "lower_shelf_estimate": follow_up
                * start_stress
                / (material.modulus * shelved.lower_shelf),
                "no_relaxation_damage": damage(
                    material, **(conditions | {"follow_up": math.inf}), **extra
                ),
            }
        )
    return {
        "creep_rate_factors": WIDE_CREEP_RATE_FACTORS,
        "rows": rows,
        "summary": {
            name: {
                "cases": len(mine),
                "above_bound": sum(r["largest_damage"] > r["bound"] for r in mine),
                "largest_damage_over_bound": max(r["largest_damage"] / r["bound"] for r in mine),
            }
            for name in models
            for mine in [[r for r in rows if r["model"] == name]]
        },
    }


# Ranges of the ductility constants, each varied on its own about the curve read from the
# published plot. The knee is the creep rate at which the curve leaves its lower shelf. The
# largest exponents reach the published stress-modified fit for cast BQ (0.84 and 4.3).
DUCTILITY_RANGES = {
    "rate exponent": (0.1, 0.2, 0.4, 0.5, 0.7, 0.85),
    "stress exponent": (1.0, 2.0, 4.0),
    "knee rate": tuple(type_316h.KNEE_RATE * factor for factor in (0.01, 0.1, 10.0, 100.0)),
    "lower shelf": (type_316h.LOWER_BOUND_LOWER_SHELF, 0.05),
    "upper shelf": (0.1, 0.2, math.inf),
}

# Creep-rate multipliers for the sweep: every half decade from 0.01 to 1000, and the band
# of cast-to-cast scatter.
SWEEP_CREEP_RATE_FACTORS = tuple(
    sorted({10.0 ** (k / 2) for k in range(-4, 7)} | set(CREEP_RATE_FACTORS))
)


def ductility_ranges() -> dict:
    """Which conclusions depend on the ductility constants, which are not public for 316H?

    Each constant is varied on its own over a wide range. For every variant the full creep
    law (primary creep restarted, which no theorem covers) is run over a grid of dwells and
    creep rates, and three conclusions are tested: that damage does not fall as the follow-up
    factor rises, that the bound without a creep coefficient holds, and how far the worst
    creep rate in the scatter band exceeds the fastest. The peak of the master curve and the
    worst-case relaxation ratio depend on the exponents alone and are tabulated too.
    """
    exponent = type_316h.secondary_creep_exponent(550)
    base = MATERIAL.ductility
    variants = [("published curve", None, base)]
    for value in DUCTILITY_RANGES["rate exponent"]:
        variants.append(("rate exponent", value, type_316h.ductility(rate_exponent=value)))
    for value in DUCTILITY_RANGES["stress exponent"]:
        variants.append(("stress exponent", value, type_316h.ductility(stress_exponent=value)))
    for value in DUCTILITY_RANGES["knee rate"]:
        variants.append(("knee rate", value, type_316h.ductility(knee_rate=value)))
    for value in DUCTILITY_RANGES["lower shelf"]:
        # the shelf alone: the rising part of the curve stays where it is
        variants.append(("lower shelf", value, replace(base, lower_shelf=value)))
    for value in DUCTILITY_RANGES["upper shelf"]:
        variants.append(("upper shelf", value, replace(base, upper_shelf=value)))
    # The published mean fits for cast BQ (Spindler 2006). The stress-modified fit has no
    # shelves; the third variant gives it the shelves of the same cast's rate-only fit.
    rate_fit = type_316h.cast_bq_rate_ductility()
    stress_modified_fit = type_316h.cast_bq_stress_modified_ductility(550)
    variants += [
        ("cast BQ, rate only", None, rate_fit),
        ("cast BQ, stress-modified", None, stress_modified_fit),
        (
            "cast BQ, stress-modified, shelved",
            None,
            replace(
                stress_modified_fit,
                lower_shelf=rate_fit.lower_shelf,
                upper_shelf=rate_fit.upper_shelf,
            ),
        ),
    ]

    dwells = list(product((200.0, 300.0, 400.0), (500.0, 1500.0, 10000.0)))
    follow_ups = (1.0, 3.0, 10.0)
    slowest, fastest = CREEP_RATE_FACTORS[0], CREEP_RATE_FACTORS[-1]
    rows = []
    for constant, value, ductility in variants:
        material = replace(MATERIAL, ductility=ductility)
        step_ratios, over_bound, over_fastest, bound_over_shelf = [], [], [], []
        for start_stress, hours in dwells:
            by_follow_up = []
            for follow_up in follow_ups:
                conditions = dict(start_stress=start_stress, hours=hours, follow_up=follow_up)
                damages = {
                    factor: damage(material.with_creep_scaled(factor), **conditions)
                    for factor in SWEEP_CREEP_RATE_FACTORS
                }
                by_follow_up.append(damages)
                bound = damage_bound(material.modulus, ductility, exponent, **conditions)
                over_bound.append(max(damages.values()) / bound)
                if ductility.lower_shelf > 0.0:
                    bound_over_shelf.append(
                        bound
                        * material.modulus
                        * ductility.lower_shelf
                        / (follow_up * start_stress)
                    )
                in_band = [d for f, d in damages.items() if slowest <= f <= fastest]
                over_fastest.append(max(in_band) / damages[fastest])
            step_ratios += [
                larger[factor] / smaller[factor]
                for smaller, larger in pairwise(by_follow_up)
                for factor in SWEEP_CREEP_RATE_FACTORS
            ]
        worst = worst_relaxation_ratio(exponent, ductility)
        peak = master_curve(worst, exponent, ductility)
        rows.append(
            {
                "constant": constant,
                "value": value,
                "rate_exponent": ductility.rate_exponent,
                "stress_exponent": ductility.stress_exponent,
                "lower_shelf": ductility.lower_shelf,
                "upper_shelf": ductility.upper_shelf,
                "worst_relaxation_ratio": worst,
                "peak": peak,
                # the rate-dependent bound is below the lower-shelf estimate when the
                # ductility at the reference rate is more than this multiple of the shelf
                "ductility_over_shelf_needed": peak
                / (1.0 - ductility.lower_shelf / ductility.upper_shelf),
                # without a lower shelf there is no lower-shelf estimate to compare with
                "longest_useful_dwell": longest_useful_dwell(
                    material.modulus, ductility, exponent, start_stress=300.0, follow_up=3.0
                )
                if ductility.lower_shelf > 0.0
                else None,
                "follow_up_steps": len(step_ratios),
                "decreasing_steps": sum(ratio < 1.0 for ratio in step_ratios),
                "smallest_step_ratio": min(step_ratios),
                "cases": len(over_bound),
                "above_bound": sum(ratio > 1.0 for ratio in over_bound),
                "largest_damage_over_bound": max(over_bound),
                "smallest_bound_over_lower_shelf_estimate": min(bound_over_shelf, default=None),
                "largest_worst_over_fastest": max(over_fastest),
            }
        )

    rate_exponents = [k / 50 for k in range(1, 50)]  # 0.02 to 0.98
    return {
        "creep_exponent": exponent,
        "creep_rate_factors": SWEEP_CREEP_RATE_FACTORS,
        "scatter_band": [slowest, fastest],
        "follow_ups": follow_ups,
        "dwells": [{"start_stress": s, "hours": h} for s, h in dwells],
        "knee_rate": type_316h.KNEE_RATE,
        "variants": rows,
        "exponent_map": {
            "rate_exponent": rate_exponents,
            "lines": [
                {
                    "creep_exponent": n,
                    "stress_exponent": m1,
                    "worst_relaxation_ratio": [
                        worst_relaxation_ratio(n, variant) for variant in line
                    ],
                    "peak": [
                        master_curve(worst_relaxation_ratio(n, variant), n, variant)
                        for variant in line
                    ],
                }
                for n, m1 in ((5.0, 0.0), (exponent, 0.0), (11.0, 0.0), (exponent, 1.0))
                for line in [
                    [
                        replace(base, rate_exponent=n1, stress_exponent=m1).without_shelves()
                        for n1 in rate_exponents
                    ]
                ]
            ],
        },
    }


# Stress relaxation tests on ex-service Type 316H held at constant strain, so with a follow-up
# factor of 1: (test, temperature in °C, stress at the start in MPa, stress at the end in MPa,
# duration in hours), from Wang et al. 2016, Table 3. Test 8, at 600 °C, is left out because
# the creep law used here has no coefficients for that temperature.
RELAXATION_TESTS = (
    (1, 475, 219.0, 187.0, 2301.0),
    (2, 475, 171.0, 152.0, 2156.0),
    (3, 500, 229.0, 182.8, 1083.0),
    (4, 500, 210.2, 174.6, 1086.0),
    (5, 500, 171.2, 138.6, 2089.0),
    (6, 550, 230.0, 95.2, 34900.0),
    (7, 550, 125.0, 107.0, 10121.0),
)
MODULUS_RANGE = (145e3, 175e3)  # MPa: how far the result moves with Young's modulus


def relaxation_tests() -> dict:
    """Does the creep model reproduce measured stress relaxation?

    The tests are uniaxial, so the modulus is Young's modulus, and each is a first loading,
    so primary creep starts from zero creep strain. Nothing is fitted: the creep law is the
    published mean law. The run with the secondary (Norton) branch alone shows how much of
    the measured relaxation is primary creep.
    """
    rows = []
    for test, temperature, start_stress, end_stress, hours in RELAXATION_TESTS:
        held = dict(start_stress=start_stress, hours=hours, follow_up=1.0)

        def end_of(creep: CreepLaw, modulus: float = type_316h.YOUNGS_MODULUS, held=held) -> float:
            return simulate_dwell(Material(modulus, creep, MATERIAL.ductility), **held).end_stress

        full_law = type_316h.creep_law(temperature)
        rows.append(
            {
                "test": test,
                "temperature": temperature,
                "start_stress": start_stress,
                "hours": hours,
                "measured_end_stress": end_stress,
                "model_end_stress": end_of(full_law),
                "model_end_stress_modulus_range": [end_of(full_law, e) for e in MODULUS_RANGE],
                "secondary_creep_only_end_stress": end_of(
                    type_316h.secondary_creep_law(temperature)
                ),
            }
        )
    return {
        "modulus": type_316h.YOUNGS_MODULUS,
        "modulus_range": MODULUS_RANGE,
        "rows": rows,
    }


# Relaxation tests with elastic follow-up on ex-service, laboratory-aged Type 316H at 550 °C:
# (test, true stress at the start in MPa, true stress at the end in MPa, duration in hours,
# measured follow-up factor, elastic-plastic strain on loading in per cent), from Wang et al.
# 2018, Table 3.
FOLLOW_UP_TESTS = (
    ("EFU 1", 357.0, 181.0, 860.0, 1.6, 9.67),
    ("EFU 2", 349.0, 222.5, 703.0, 4.7, 6.19),
    ("EFU 3", 351.0, 254.0, 1030.0, 22.5, 6.6),
    ("CS 1", 253.5, 139.5, 1050.0, 1.0, 1.4),
    ("EFU 4", 255.0, 148.0, 1132.0, 1.5, 2.69),
    ("EFU 5", 264.0, 215.5, 17.0, 1.4, 3.42),
    ("EFU 6", 254.0, 213.0, 2092.0, 21.5, 2.38),
    ("EFU 7", 235.0, 125.0, 2613.0, 1.2, 1.86),
    ("EFU 8", 233.0, 162.8, 1795.0, 4.7, 1.14),
    ("EFU 9", 233.0, 192.5, 1918.0, 23.0, 0.934),
    ("EFU 10", 208.0, 157.0, 2162.0, 5.0, 0.52),
)

# The same paper reports how much more stress remained after 1000 h with a follow-up factor
# of 21 than with 1.2: about 60, 70 and 90 MPa from 235, 255 and 355 MPa.
FOLLOW_UP_EFFECT_AT_1000_H = ((235.0, 60.0), (255.0, 70.0), (355.0, 90.0))


def follow_up_tests() -> dict:
    """Does the dwell model reproduce measured relaxation when there is elastic follow-up?

    As in `relaxation_tests`, the tests are uniaxial and first loadings, and nothing is
    fitted: the creep law is the published mean law for 316H, not a law for this aged
    material, and the follow-up factor is the measured one. The plastic strain on loading,
    which the model ignores, is kept with each row.
    """
    full_law = type_316h.creep_law(550)

    def end_of(creep: CreepLaw, modulus: float = type_316h.YOUNGS_MODULUS, **held: float) -> float:
        return simulate_dwell(Material(modulus, creep, MATERIAL.ductility), **held).end_stress

    rows = []
    for test, start_stress, end_stress, hours, follow_up, loading_strain in FOLLOW_UP_TESTS:
        held = dict(start_stress=start_stress, hours=hours, follow_up=follow_up)
        rows.append(
            {
                "test": test,
                "start_stress": start_stress,
                "hours": hours,
                "follow_up": follow_up,
                "loading_strain_percent": loading_strain,
                "measured_end_stress": end_stress,
                "model_end_stress": end_of(full_law, **held),
                "model_end_stress_modulus_range": [
                    end_of(full_law, e, **held) for e in MODULUS_RANGE
                ],
                "secondary_creep_only_end_stress": end_of(
                    type_316h.secondary_creep_law(550), **held
                ),
            }
        )
    effect = []
    for start_stress, measured in FOLLOW_UP_EFFECT_AT_1000_H:
        low, high = (
            end_of(full_law, start_stress=start_stress, hours=1000.0, follow_up=follow_up)
            for follow_up in (1.2, 21.0)
        )
        effect.append(
            {
                "start_stress": start_stress,
                "measured_difference": measured,
                "model_end_stress_low_follow_up": low,
                "model_end_stress_high_follow_up": high,
                "model_difference": high - low,
            }
        )
    return {
        "modulus": type_316h.YOUNGS_MODULUS,
        "rows": rows,
        "effect_at_1000_h": {"follow_ups": [1.2, 21.0], "rows": effect},
    }


# Creep-fatigue tests on Type 316H cast BQ at 570 °C, from Spindler 2006, Table 1:
# (test, dwell in hours, stress at the start of the dwell in MPa, cycles to failure N25%,
# follow-up factor, B' and b/Z in 1/s of the fit to the recorded relaxation, fatigue damage at
# failure, fatigue plus creep damage at failure by the stress-modified method). The fit is
#   stress drop = start stress * B' * ln((b/Z) * t + 1),  t in seconds,
# to one recorded cycle of each test, usually near mid-life.
CREEP_FATIGUE_TESTS = (
    ("H76", 3.0, 436.0, 43, 1.33, 0.0312, 0.1568, 0.134, 0.711),
    ("H77", 10.0, 433.0, 42, 1.33, 0.0307, 1.0000, 0.131, 1.026),
    ("H79", 0.25, 456.0, 139, 1.33, 0.0189, 7.0990, 0.397, 0.740),
    ("H81", 0.25, 452.0, 136, 1.33, 0.0257, 0.5147, 0.316, 0.679),
    ("H97", 3.0, 405.0, 74, 1.33, 0.0320, 0.1099, 0.126, 0.868),
    ("H85", 1.5, 325.0, 194, 1.33, 0.0215, 1.2107, 0.139, 0.566),
    ("H82", 1.0, 342.0, 219, 1.33, 0.0203, 0.6228, 0.134, 0.638),
    ("T3/70", 2.0, 337.0, 121, 1.0, 0.0140, 0.3688, 0.056, 0.555),
    ("T3/72", 10.0, 312.0, 76, 1.0, 0.0222, 0.0856, 0.036, 0.733),
    ("H95", 1.5, 378.0, 200, 1.33, 0.0271, 0.1078, 0.085, 1.094),
    ("H96", 2.0, 389.0, 336, 1.33, 0.0167, 0.2711, 0.143, 2.832),
    ("H78", 0.5, 329.0, 710, 1.33, 0.0109, 2.3280, 0.146, 1.037),
    ("R1/9", 24.0, 239.0, 185, 1.10, 0.0210, 0.3347, 0.028, 0.903),
    ("S4/7", 47.5, 230.0, 241, 1.0, 0.0263, 0.4867, 0.027, 1.169),
    ("H167", 5.0, 297.0, 687, 1.0, 0.0214, 0.5884, 0.077, 2.597),
    ("S4/6", 23.33, 249.0, 195, 1.0, 0.0301, 5.03e-3, 0.021, 1.445),
    ("S1/6", 15.0, 207.0, 356, 1.0, 0.0467, 0.0208, 0.039, 0.474),
    ("S4/8", 0.5, 288.0, 580, 1.0, 0.0125, 2.4611, 0.060, 0.434),
    ("T2/45", 1.0, 278.0, 725, 1.0, 0.0103, 1.4877, 0.075, 0.810),
    ("T2/36", 1.0, 321.0, 306, 1.0, 0.0145, 0.4319, 0.032, 0.616),
    ("H154", 2.0, 266.0, 566, 1.0, 0.0209, 0.0483, 0.059, 0.907),
    ("S1/2", 10.0, 240.0, 439, 1.0, 0.0186, 0.0945, 0.046, 1.394),
    ("H178", 1.0, 297.0, 916, 1.0, 0.0262, 0.0325, 0.088, 1.403),
    ("H159", 2.0, 248.0, 752, 1.0, 0.0330, 0.0266, 0.072, 0.801),
    ("T2/60", 0.5, 183.0, 12700, 1.0, 5.40e-3, 1.0537, 0.045, 1.221),
    ("S2/3", 1.0, 202.0, 5400, 1.0, 6.69e-3, 1.6151, 0.019, 1.370),
)
CAST_BQ_CREEP_EXPONENT = 6.1  # the Norton exponent that Spindler 2006 gives for the cast


def creep_fatigue_replot() -> dict:
    """Do published creep-fatigue tests fall on the master curve?

    Each test gives two dwell damages. `recorded` is the paper's own stress-modified damage
    per dwell, calculated from the test's recorded relaxation. `at_failure` is the damage a
    dwell must have done if the test failed at a total damage of one. Both are divided by the
    reference damage, which needs only the start stress, the dwell length and the follow-up
    factor. The paper does not state its Young's modulus; with the value used here its
    totals are recomputed (`recomputed_over_published`) to within one per cent.

    The recorded relaxation is logarithmic in time. Norton creep with exponent n relaxes as
    x^(1-n) = 1 + c t, which for large n is x = 1 - ln(1 + c t) / (n - 1), so a record with
    constant B' has, for a small stress drop, the shape of Norton creep with n = 1 + 1/B': the
    `implied_exponent`.
    """
    modulus = type_316h.YOUNGS_MODULUS
    ductility = type_316h.cast_bq_stress_modified_ductility(570)  # rate per hour, stress in MPa
    rows = []
    for (
        test,
        hours,
        start_stress,
        cycles,
        follow_up,
        b,
        rate,
        fatigue,
        total,
    ) in CREEP_FATIGUE_TESTS:
        per_hour = rate * 3600.0
        extent = math.log(per_hour * hours + 1.0)
        strain = follow_up * start_stress / modulus

        def damage_per_u(u: float, b=b, per_hour=per_hour, strain=strain, s0=start_stress):
            # In u = ln(rate * t + 1) the recorded stress falls in a straight line.
            creep_rate = strain * b * per_hour * math.exp(-u)
            return (
                creep_rate / ductility.at(creep_rate, s0 * (1.0 - b * u)) * math.exp(u) / per_hour
            )

        reference = reference_damage(
            modulus, ductility, start_stress=start_stress, hours=hours, follow_up=follow_up
        )
        ratio, implied = 1.0 - b * extent, 1.0 + 1.0 / b
        recorded = (total - fatigue) / cycles
        rows.append(
            {
                "test": test,
                "start_stress": start_stress,
                "hours": hours,
                "follow_up": follow_up,
                "relaxation_ratio": ratio,
                "implied_exponent": implied,
                "damage_per_dwell": recorded,
                "recomputed_over_published": (
                    fatigue + cycles * quad(damage_per_u, 0.0, extent, limit=200)[0]
                )
                / total,
                "recorded_over_reference": recorded / reference,
                "at_failure_over_reference": (1.0 - fatigue) / cycles / reference,
                "curve_at_paper_exponent": master_curve(ratio, CAST_BQ_CREEP_EXPONENT, ductility),
                "curve_at_implied_exponent": master_curve(ratio, implied, ductility),
            }
        )
    typical = median(row["implied_exponent"] for row in rows)
    worst = worst_relaxation_ratio(CAST_BQ_CREEP_EXPONENT, ductility)
    ratios = [0.6 + 0.001 * step for step in range(400)]
    return {
        "temperature": 570,
        "modulus": modulus,
        "creep_exponent": CAST_BQ_CREEP_EXPONENT,
        "worst_relaxation_ratio": worst,
        "peak": master_curve(worst, CAST_BQ_CREEP_EXPONENT, ductility),
        "median_implied_exponent": typical,
        "curve": {
            "relaxation_ratio": ratios,
            "paper_exponent": [master_curve(x, CAST_BQ_CREEP_EXPONENT, ductility) for x in ratios],
            "median_implied_exponent": [master_curve(x, typical, ductility) for x in ratios],
        },
        "rows": rows,
    }


def constraint_study() -> dict:
    """Statements H1 to H4 in numbers: the dwell when part of the mean stress is held in
    place while the equivalent stress relaxes, and the multiaxial ductility falls with the
    ratio of the two.

    The mean stress enters through one number, the constraint ratio: the sensitivity of the
    multiaxial ductility times the held mean stress over the start stress. For two sets of
    ductility exponents this records the constrained master curve, the constraint ratio from
    which a faster creep law always adds damage (the proved sufficient value and the
    numerical critical value), and a check of both against the dwell solver, which knows
    nothing of the closed forms.
    """
    sensitivities = {
        "spindler_rate_dependent": triaxiality_sensitivity(
            *type_316h.MULTIAXIAL_DUCTILITY_RATE_DEPENDENT
        ),
        "spindler_rate_independent": triaxiality_sensitivity(
            *type_316h.MULTIAXIAL_DUCTILITY_RATE_INDEPENDENT
        ),
        "rice_tracey": triaxiality_sensitivity(*type_316h.MULTIAXIAL_DUCTILITY_RICE_TRACEY),
    }
    sensitivity = sensitivities["spindler_rate_dependent"]
    # Constraint ratios to tabulate. The last two hold the whole mean stress of a uniaxial
    # stress (one third of the equivalent stress) and of an equal biaxial stress (two thirds).
    levels = (0.0, 0.1, 0.2, 0.5, 1.0, sensitivity / 3.0, 2.0 * sensitivity / 3.0)
    conditions = dict(start_stress=300.0, hours=1500.0, follow_up=3.0)
    modulus = MATERIAL.modulus
    ratios = [k / 200 for k in range(40, 200)]

    def coefficient_for(ratio: float, exponent: float) -> float:
        """The Norton coefficient that relaxes the stress to `ratio` of its start value."""
        strain = conditions["follow_up"] * conditions["start_stress"] / modulus
        return (
            strain
            * conditions["start_stress"] ** -exponent
            * (ratio ** (1.0 - exponent) - 1.0)
            / ((exponent - 1.0) * conditions["hours"])
        )

    def solver(ratio: float, exponent: float, ductility: Ductility, constraint: float) -> float:
        """Damage of the dwell that relaxes to `ratio`, over its reference damage, from the
        dwell solver."""
        held = ConstrainedDuctility(ductility, constraint * conditions["start_stress"])
        material = Material(
            modulus, CreepLaw.norton(coefficient_for(ratio, exponent), exponent), held
        )
        reference = constrained_reference_damage(
            modulus, ductility, constraint=constraint, **conditions
        )
        return simulate_dwell(material, **conditions).total_damage / reference

    def rises_throughout(exponent: float, ductility: Ductility, constraint: float) -> bool:
        """Whether, in the solver, every faster creep law gives more damage, for creep
        coefficients that relax the stress to between 97 % and 10 % of its start value."""
        damages = [
            solver(ratio, exponent, ductility, constraint)
            for ratio in (k / 100 for k in range(97, 9, -3))
        ]
        return all(slow < fast for slow, fast in pairwise(damages))

    def case(name: str, exponent: float, ductility: Ductility) -> dict:
        ductility = ductility.without_shelves()
        proved = monotone_constraint(ductility)
        critical = critical_constraint(exponent, ductility)
        worst = worst_relaxation_ratio(exponent, ductility)
        rows = []
        for constraint in levels:
            turns = turning_points(exponent, ductility, constraint, smallest_ratio=1e-3)
            row = {
                "constraint": constraint,
                "held_mean_stress_over_start_stress": constraint / sensitivity,
                "turning_points": turns,
                "curve": {
                    str(x): constrained_master_curve(x, exponent, ductility, constraint)
                    for x in (0.8, 0.6, 0.4, 0.2)
                },
            }
            if len(turns) == 2:
                # Below its local minimum the curve climbs back above its local maximum.
                # This is the relaxation ratio at which it does.
                maximum = constrained_master_curve(turns[0], exponent, ductility, constraint)
                row["local_maximum"] = maximum
                row["passes_local_maximum_below"] = brentq(
                    lambda x, a=constraint, top=maximum: (
                        constrained_master_curve(x, exponent, ductility, a) - top
                    ),
                    max(1e-3, constraint / 500.0),
                    turns[1],
                )
            rows.append(row)
        gaps = [
            abs(
                solver(x, exponent, ductility, constraint)
                / constrained_master_curve(x, exponent, ductility, constraint)
                - 1.0
            )
            for constraint in levels
            for x in (0.9, 0.7, 0.5)
        ]
        return {
            "name": name,
            "creep_exponent": exponent,
            "rate_exponent": ductility.rate_exponent,
            "stress_exponent": ductility.stress_exponent,
            "worst_relaxation_ratio": worst,
            "peak": master_curve(worst, exponent, ductility),
            "proved_constraint": proved,
            "critical_constraint": critical,
            # the same two thresholds as a held mean stress over the start stress
            "held_mean_stress": {
                key: {"proved": proved / value, "critical": critical / value}
                for key, value in sensitivities.items()
            },
            "rows": rows,
            "largest_solver_gap": max(gaps),
            "solver_points": len(gaps),
            "solver_rises_throughout": {
                "unconstrained": rises_throughout(exponent, ductility, 0.0),
                "below_critical": rises_throughout(exponent, ductility, 0.9 * critical),
                "above_critical": rises_throughout(exponent, ductility, 1.1 * critical),
                "proved": rises_throughout(exponent, ductility, proved),
            },
            "curves": [
                {
                    "constraint": constraint,
                    "relaxation_ratio": ratios,
                    "value": [
                        constrained_master_curve(x, exponent, ductility, constraint) for x in ratios
                    ],
                }
                for constraint in levels
            ],
        }

    def principal_stress_variant(exponent: float, ductility: Ductility) -> list[dict]:
        """A sensitivity that no theorem covers. The closed forms take the stress dependence
        of the ductility at the equivalent stress; public notes say that R5 takes it at the
        maximum principal stress, which a held mean stress keeps from relaxing. For a
        uniaxial stress with the mean stress `held` (as a fraction of the start stress) held
        in place, the maximum principal stress is (1 - held) * equivalent stress + held *
        start stress. This records where the damage curve turns under each convention."""
        n, n1, m1 = exponent, ductility.rate_exponent, ductility.stress_exponent

        def curve(x: float, held: float, at_principal: bool) -> float:
            """Dwell damage over reference damage, divided by exp(a * (1/x - 1)) so that it
            stays finite; the factor is restored in the comparison of neighbours below."""
            a = sensitivity * held
            integral, _ = quad(
                lambda s: (
                    s ** (-n * n1)
                    * ((1.0 - held) * s + held if at_principal else s) ** m1
                    * math.exp(a * (1.0 / s - 1.0 / x))
                ),
                x,
                1.0,
                limit=200,
            )
            return ((x ** (1.0 - n) - 1.0) / (n - 1.0)) ** -n1 * integral

        def turns(held: float, at_principal: bool) -> list[float]:
            a = sensitivity * held
            grid = [k / 500 for k in range(499, 14, -1)]
            logs = [math.log(curve(x, held, at_principal)) + a / x for x in grid]
            steps = [after - before for before, after in pairwise(logs)]
            return [
                grid[k + 1]
                for k, (first, second) in enumerate(pairwise(steps))
                if first * second < 0.0
            ]

        return [
            {
                "held_mean_stress_over_start_stress": held,
                "constraint": sensitivity * held,
                "turning_points_equivalent_stress": turns(held, False),
                "turning_points_principal_stress": turns(held, True),
            }
            for held in (0.0, 0.1, 0.2, 1.0 / 3.0)
        ]

    stress_modified = type_316h.cast_bq_stress_modified_ductility(550)
    return {
        "conditions": conditions,
        "sensitivities": sensitivities,
        "principal_stress_variant": principal_stress_variant(
            CAST_BQ_CREEP_EXPONENT, stress_modified
        ),
        "cases": [
            case("rate", type_316h.secondary_creep_exponent(550), MATERIAL.ductility),
            case("stress_modified", CAST_BQ_CREEP_EXPONENT, stress_modified),
        ],
    }


def stepped_bar() -> list[dict]:
    """Where does a follow-up factor come from, and when is one number enough?

    A gauge length in series with a thicker shank, held at fixed overall length. With an
    elastic shank the dwell model with the factor given by the geometry must reproduce the
    bar. With a shank of the same steel, which creeps too, no single factor is exact.
    """
    steel = Material(type_316h.YOUNGS_MODULUS, MATERIAL.creep, MATERIAL.ductility)  # uniaxial
    elastic = Material.elastic(type_316h.YOUNGS_MODULUS)
    gauge = Segment(length=10.0, area=1.0, material=steel)
    held = dict(start_stress=300.0, hours=1500.0)
    rows = []
    for shank_length in (20.0, 40.0, 80.0, 180.0):
        elastic_bar = SeriesBar(gauge, Segment(shank_length, 2.0, elastic))
        creeping_bar = SeriesBar(gauge, Segment(shank_length, 2.0, steel))
        follow_up = elastic_bar.follow_up()
        point = simulate_dwell(steel, follow_up=follow_up, **held)
        with_elastic_shank = elastic_bar.simulate_dwell(**held)[0]
        with_creeping_shank = creeping_bar.simulate_dwell(**held)[0]
        rows.append(
            {
                "shank_length": shank_length,
                "follow_up_from_geometry": follow_up,
                "dwell_model_damage": point.total_damage,
                "bar_damage_elastic_shank": with_elastic_shank.total_damage,
                "bar_damage_creeping_shank": with_creeping_shank.total_damage,
                # the follow-up factor the gauge actually experienced: creep strain over the
                # elastic strain it lost
                "effective_follow_up_creeping_shank": steel.modulus
                * with_creeping_shank.total_creep_strain
                / (held["start_stress"] - with_creeping_shank.end_stress),
            }
        )
    return rows


def curves() -> dict:
    """Sampled curves for the paper's figures."""
    relaxation = []
    for follow_up in (1.0, 3.0, 10.0, math.inf):
        dwell = simulate_dwell(
            MATERIAL,
            start_stress=300.0,
            hours=1500.0,
            follow_up=follow_up,
            primary_stress=PRIMARY_STRESS,
        )
        relaxation.append(
            {
                "follow_up": follow_up,
                "hours": dwell.hours.tolist(),
                "stress": dwell.stress.tolist(),
                "damage": dwell.damage.tolist(),
            }
        )
    fine_follow_ups = [10 ** (k / 16) for k in range(25)]  # 1 to about 32
    damage_against_follow_up = [
        {
            "start_stress": start_stress,
            "follow_up": fine_follow_ups,
            "damage": [
                damage(
                    MATERIAL,
                    start_stress=start_stress,
                    hours=1500.0,
                    follow_up=follow_up,
                    primary_stress=PRIMARY_STRESS,
                )
                for follow_up in fine_follow_ups
            ],
        }
        for start_stress in (150.0, 200.0, 300.0, 400.0)
    ]
    fine_factors = [10 ** (k / 20 - 1) for k in range(41)]  # 0.1 to 10
    damage_against_creep_rate = [
        {
            "start_stress": start_stress,
            "follow_up": follow_up,
            "creep_rate_factor": fine_factors,
            "damage": [
                damage(
                    MATERIAL.with_creep_scaled(factor),
                    start_stress=start_stress,
                    hours=1500.0,
                    follow_up=follow_up,
                )
                for factor in fine_factors
            ],
        }
        for start_stress, follow_up in ((200.0, 3.0), (300.0, 3.0), (400.0, 3.0), (400.0, 1.0))
    ]
    return {
        "relaxation": relaxation,
        "damage_against_follow_up": damage_against_follow_up,
        "damage_against_creep_rate": damage_against_creep_rate,
    }


EXPERIMENTS = {
    "follow_up_scan": follow_up_scan,
    "follow_up_long_dwells": follow_up_long_dwells,
    "counterexample": counterexample,
    "creep_law_exponents": creep_law_exponents,
    "follow_up_benefit": follow_up_benefit,
    "creep_scatter": creep_scatter,
    "sensitivity_identity": sensitivity_identity,
    "master_curve": master_curve_study,
    "ductility_ranges": ductility_ranges,
    "relaxation_tests": relaxation_tests,
    "follow_up_tests": follow_up_tests,
    "creep_fatigue_replot": creep_fatigue_replot,
    "constraint": constraint_study,
    "stepped_bar": stepped_bar,
    "curves": curves,
}


def run() -> dict:
    """Run every experiment, each in its own process."""
    with ProcessPoolExecutor() as pool:
        running = {name: pool.submit(experiment) for name, experiment in EXPERIMENTS.items()}
        return _plain({name: future.result() for name, future in running.items()})


def _plain(value: object) -> object:
    """`value` as JSON can hold it: floats to nine significant figures (so that the file
    does not change with the last bits of a platform's arithmetic) and infinity as "inf"."""
    if isinstance(value, dict):
        return {key: _plain(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_plain(item) for item in value]
    if isinstance(value, float):
        return "inf" if math.isinf(value) else float(f"{value:.9g}")
    return value


def _json(value: object, indent: str = "") -> str:
    """`value` as JSON text, one row of numbers to a line so that a change shows up as a
    changed row in a diff."""
    inner = indent + " "
    if isinstance(value, dict):
        items = [f"{inner}{json.dumps(key)}: {_json(item, inner)}" for key, item in value.items()]
        return "{\n" + ",\n".join(items) + f"\n{indent}}}"
    if isinstance(value, list) and any(isinstance(item, (dict, list)) for item in value):
        return "[\n" + ",\n".join(inner + _json(item, inner) for item in value) + f"\n{indent}]"
    return json.dumps(value)


def _differences(stored: object, fresh: object, where: str = "results") -> list[str]:
    """Places where `fresh` is not `stored`, numbers compared to one part in a million."""
    if isinstance(stored, dict) and isinstance(fresh, dict) and stored.keys() == fresh.keys():
        return [
            d for key in stored for d in _differences(stored[key], fresh[key], f"{where}.{key}")
        ]
    if isinstance(stored, list) and isinstance(fresh, list) and len(stored) == len(fresh):
        return [
            d
            for i, (a, b) in enumerate(zip(stored, fresh, strict=True))
            for d in _differences(a, b, f"{where}[{i}]")
        ]
    if isinstance(stored, float) and isinstance(fresh, float):
        return [] if math.isclose(stored, fresh, rel_tol=1e-6, abs_tol=1e-12) else [where]
    return [] if stored == fresh else [where]


if __name__ == "__main__":
    fresh = run()
    if "--check" in sys.argv:
        stored = json.loads(RESULTS.read_text(encoding="utf-8"))
        changed = _differences(stored, fresh)
        if changed:
            sys.exit(f"{RESULTS.name} does not match a fresh run at: " + ", ".join(changed[:10]))
        print(f"{RESULTS.name} matches a fresh run")
    else:
        RESULTS.write_text(_json(fresh) + "\n", encoding="utf-8")
        print(f"wrote {RESULTS.name}")
