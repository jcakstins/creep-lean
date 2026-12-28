"""The numerical study of the two-bar paper. It writes results.json next to this file; the
paper is typeset from that file and from nothing else.

    uv run python ../paper/study.py           # rewrite results.json
    uv run python ../paper/study.py --check   # compare with the stored

Every case is carburised Type 316H steel at 550 °C with the published values of
`part2.precarburised_tests`: bar 1 is the bulk and bar 2 the carburised layer.
The bulk creeps by Norton's law fitted to the published rates of the cast as received. What
these tests do not give is a ratio, and is varied:

    creep strength ratio    the layer's stress over the bulk's at one creep rate
    tensile ratio           the layer's stress over the bulk's when loading ends
    modulus ratio           the layer's Young's modulus over the bulk's, from
                            `part2.carburised_316h`
"""

from __future__ import annotations

import argparse
import itertools
import json
import math
from pathlib import Path

import numpy as np

from part1 import CreepLaw, Ductility, Material, simulate_dwell
from part2 import (
    SHAPES,
    Bar,
    Bars,
    HardnessProfile,
    TwoBar,
    norton_steady,
    norton_steady_stresses,
    over_strains,
    power_needed,
    rate_reduction,
    round_bar_parts,
    round_bar_slices,
    strain_per_time_constant,
    strength_ratio_needed,
    tensile_ratio_needed,
    uniform_layer,
)
from part2 import carburised_316h as earlier
from part2 import precarburised_tests as tests

HERE = Path(__file__).resolve().parent
LOADS = (200.0, 240.0, 296.0)  # mean stress in MPa: the range of the published carburised tests
TIME_CONSTANTS = 40.0  # each case is run for this many time constants of the approach
SLICES = 400  # rings that a graded layer is cut into for sums over the section
SLICES_SOLVED = 12  # rings when the slices are integrated in time
# The layer's modulus over that of the bulk: the values of the thesis, which every case has, and
# with the modulus of the bulk and the limits of the range in the thesis for comparison.
MODULUS_RATIO = earlier.MODULUS_RATIO
MODULUS_RATIOS = (
    1.0,
    earlier.LAYER_MODULUS_RANGE[0] / earlier.BULK_MODULUS,
    MODULUS_RATIO,
    earlier.LAYER_MODULUS_RANGE[1] / earlier.BULK_MODULUS,
)
# Creep strain of the specimen at which the published tests report cracks as deep as the
# carburised layer; used as the strain at which the layer stops carrying its share.
CRACKING_STRAIN = 0.005
_NO_DAMAGE = Ductility.constant(1.0)  # damage is not used in this study


def as_received_fit() -> tuple[float, float]:
    """Norton fit to the published rates of the High Mn cast as received: the exponent, and
    the logarithm of the coefficient per second."""
    stress, rate = np.array(tests.AS_RECEIVED).T
    exponent, intercept = np.polyfit(np.log(stress), np.log(rate), 1)
    return float(exponent), float(intercept)


N, _LOG_COEFFICIENT = as_received_fit()
BULK_COEFFICIENT = math.exp(_LOG_COEFFICIENT) * 3600.0  # per hour
BULK_MODULUS = tests.MODULUS_AS_RECEIVED
CONDITION_SHARES = tuple(tests.layer_share(c.carburised_depth) for c in tests.CONDITIONS)
PROOF_RATIO = tests.PROOF_STRESS_LAYER / tests.PROOF_STRESS_AS_RECEIVED
# The one creep strength ratio for the layer found in earlier work: from a single hollow
# specimen, through the thesis (see `carburised_316h`).
EARLIER_STRENGTH_RATIO = earlier.CREEP_RATE_REDUCTION ** (1.0 / earlier.CREEP_EXPONENT)


def coefficients(strength_ratio: float) -> tuple[float, float]:
    return (BULK_COEFFICIENT, BULK_COEFFICIENT * strength_ratio ** (-N))


def carburised(share: float, strength_ratio: float, modulus_ratio: float = MODULUS_RATIO) -> TwoBar:
    bulk = Material(BULK_MODULUS, CreepLaw.norton(BULK_COEFFICIENT, N), _NO_DAMAGE)
    layer = Material(
        BULK_MODULUS * modulus_ratio,
        CreepLaw.norton(coefficients(strength_ratio)[1], N),
        _NO_DAMAGE,
    )
    return TwoBar(Bar(bulk, 1.0 - share), Bar(layer, share))


def start_of_dwell(
    structure: TwoBar, load: float, tensile_ratio: float
) -> tuple[tuple[float, float], float]:
    """Stresses when loading ends with the layer at `tensile_ratio` times the stress of the
    bulk, and the mismatch strain that this start corresponds to."""
    bulk, layer = structure.bars
    bulk_stress = load / (bulk.share + layer.share * tensile_ratio)
    layer_stress = tensile_ratio * bulk_stress
    mismatch = bulk_stress / bulk.material.modulus - layer_stress / layer.material.modulus
    return (bulk_stress, layer_stress), mismatch


def measured_reduction(condition: tests.Condition, load: float, rate: float) -> float:
    """Creep rate as received over the rate of a carburised test, at the same stress."""
    if condition is tests.LOW_MN_CONDITION:  # one test as received; exponent borrowed
        at, as_received = tests.LOW_MN_AS_RECEIVED
        return as_received * (load / at) ** N / rate
    return math.exp(_LOG_COEFFICIENT) * load**N / rate


def published_tests() -> dict:
    """The published minimum creep rates of pre-carburised specimens, read through the
    two-bar steady state with a uniform layer of the measured depth: how much stronger in
    creep than the bulk the layer must be. The exponent and coefficient of the bulk are
    fitted to the published rates of the same cast as received; nothing else is fitted."""
    stress, rate = np.array(tests.AS_RECEIVED).T
    scatter = np.exp(np.log(rate) - (_LOG_COEFFICIENT + N * np.log(stress)))
    rows = []
    for condition, share in zip(tests.CONDITIONS, CONDITION_SHARES, strict=True):
        shares = (1.0 - share, share)
        for load, measured in condition.tests:
            reduction = measured_reduction(condition, load, measured)
            ratio = strength_ratio_needed(share, reduction, N)
            bulk_needed = load / reduction ** (1.0 / N)
            at_proof = (load - shares[1] * tests.PROOF_STRESS_LAYER) / shares[0]
            rows.append(
                {
                    "condition": condition.name,
                    "carburised_depth": condition.carburised_depth,
                    "hardness_ratio": condition.hardness_ratio,
                    "layer_share": share,
                    "stress": load,
                    "measured_rate_per_second": measured,
                    "measured_reduction": reduction,
                    "strength_ratio_needed": ratio,
                    "creep_rate_ratio_needed": ratio**N,
                    "layer_stress_needed": ratio * bulk_needed,
                    "reduction_with_layer_at_proof": (load / at_proof) ** N,
                    "reduction_with_earlier_ratio": (shares[0] + shares[1] * EARLIER_STRENGTH_RATIO)
                    ** N,
                }
            )
    # The tensile ratio that the specimens' own proof stresses imply, if the bulk is unchanged
    # by the treatment
    deep, share = tests.CONDITIONS[0], CONDITION_SHARES[0]
    specimen_proof = [row[1] for row in deep.loading]

    def tensile_ratio(proof: float) -> float:
        return tensile_ratio_needed(share, proof, tests.PROOF_STRESS_AS_RECEIVED)

    return {
        "fitted_exponent": N,
        "fitted_coefficient_per_second": math.exp(_LOG_COEFFICIENT),
        "as_received_tests": len(tests.AS_RECEIVED),
        "as_received_scatter": [float(scatter.min()), float(scatter.max())],
        "modulus_as_received": BULK_MODULUS,
        "proof_stress_as_received": tests.PROOF_STRESS_AS_RECEIVED,
        "layer_proof_stress": tests.PROOF_STRESS_LAYER,
        "proof_stress_ratio": PROOF_RATIO,
        "specimen_proof_stress": {
            "condition": deep.name,
            "measured": [min(specimen_proof), max(specimen_proof)],
            "measured_mean": float(np.mean(specimen_proof)),
            "tensile_ratio": tensile_ratio(float(np.mean(specimen_proof))),
            "tensile_ratio_range": [
                tensile_ratio(min(specimen_proof)),
                tensile_ratio(max(specimen_proof)),
            ],
        },
        "earlier_value": {
            "creep_rate_ratio": earlier.CREEP_RATE_REDUCTION,
            "exponent": earlier.CREEP_EXPONENT,
            "strength_ratio": EARLIER_STRENGTH_RATIO,
            "specimen_layer_share": earlier.SPECIMEN_LAYER_SHARE,
            "specimen_reduction": earlier.SPECIMEN_RATE_REDUCTION,
            "solid_specimen_layer_share": earlier.SOLID_SPECIMEN_LAYER_SHARE,
        },
        "rows": rows,
    }


def strength_ratios() -> tuple[float, float, float]:
    """The creep strength ratios that the cases are run for: the earlier value, and the
    lowest and highest that the published tests on the deeper layer need."""
    deep = tests.CONDITIONS[0]
    needed = [
        strength_ratio_needed(CONDITION_SHARES[0], measured_reduction(deep, *test), N)
        for test in deep.tests
    ]
    return (EARLIER_STRENGTH_RATIO, min(needed), max(needed))


def elastic() -> dict:
    """Elastic loading: the ratio of the moduli against the creep strength ratio, which is
    the ratio of moduli that would leave nothing to redistribute."""
    share, load = CONDITION_SHARES[0], 240.0
    rows = []
    for modulus_ratio in MODULUS_RATIOS:
        for ratio in strength_ratios():
            structure = carburised(share, ratio, modulus_ratio)
            start = structure.stresses(load, (0.0, 0.0))
            steady = norton_steady_stresses(load, (1.0 - share, share), coefficients(ratio), N)
            over = structure.follow_up() / structure.second.material.modulus
            rows.append(
                {
                    "modulus_ratio": modulus_ratio,
                    "strength_ratio": ratio,
                    "start_over_steady_layer": start[1] / steady[1],
                    "layer_over_strain": over * (start[1] - steady[1]),
                }
            )
    return {"layer_share": share, "load": load, "rows": rows}


def _case(load: float, share: float, tensile_ratio: float, strength_ratio: float) -> dict:
    shares = (1.0 - share, share)
    structure = carburised(share, strength_ratio)
    start, mismatch = start_of_dwell(structure, load, tensile_ratio)
    steady = norton_steady_stresses(load, shares, coefficients(strength_ratio), N)
    steady_rate = BULK_COEFFICIENT * steady[0] ** N
    moduli = tuple(bar.material.modulus for bar in structure.bars)
    per_constant = strain_per_time_constant(load, shares, moduli, coefficients(strength_ratio), N)
    time_constant = per_constant / steady_rate
    history = structure.simulate(load, TIME_CONSTANTS * time_constant, mismatch)
    line = steady_rate * history.hours
    sheds = 1 if start[1] >= steady[1] else 0  # the bar that starts above its steady stress
    allowance = structure.follow_up(sheds) / moduli[sheds] * (start[sheds] - steady[sheds])
    excess = history.creep_strain - line  # creep strain beyond the steady-state line
    # The rate of the common total strain is the stiffness-weighted mean of the two creep
    # rates (differentiate the reduction). Its lowest value is what a test would report as
    # the minimum creep rate.
    a_bulk, a_layer = coefficients(strength_ratio)
    weights = np.multiply(shares, moduli) / np.dot(shares, moduli)
    total_rate = weights[0] * a_bulk * history.stress[0] ** N + weights[1] * a_layer * (
        history.stress[1] ** N
    )
    lowest_so_far = np.minimum.accumulate(total_rate) / steady_rate
    # The proved bounds, at every sampled instant. S1: the stresses move one way and do not pass
    # the steady state.
    slack, slack_stress, gains = 1e-12, 1e-6, 1 - sheds
    shed, gained = history.stress[sheds], history.stress[gains]
    assert np.all(np.diff(shed) <= slack_stress) and np.all(np.diff(gained) >= -slack_stress)
    assert np.all(shed >= steady[sheds] - slack_stress)
    assert np.all(gained <= steady[gains] + slack_stress)
    # S2: the creep strains against the follow-up strain of the stress change so far
    so_far = structure.follow_up(sheds) / moduli[sheds] * (start[sheds] - shed)
    assert np.all(so_far <= allowance + slack)
    assert np.all(excess[sheds] >= -slack) and np.all(excess[sheds] <= so_far + slack)
    assert np.all(excess[gains] <= slack) and np.all(excess[gains] >= -so_far - slack)
    # S3, S4, S8 and S9: the single-point equation for each bar bounds its stress and its creep
    # strain (the integral of a rate that rises with stress), from above for the bar that sheds
    # and from below for the bar that gains
    for bar, side in ((sheds, 1.0), (gains, -1.0)):
        stress, creep, _ = structure.single_point(
            bar, start[bar], steady[bar], float(history.hours[-1])
        )
        assert np.all(side * (stress - history.stress[bar]) >= -slack_stress)
        assert np.all(side * (creep - history.creep_strain[bar]) >= -slack)
    # When the layer's creep strain reaches the cracking strain, against the steady estimate
    steady_time = CRACKING_STRAIN / steady_rate
    long_run = structure.simulate(load, 2.0 * steady_time, mismatch)
    assert long_run.creep_strain[1, -1] > CRACKING_STRAIN
    reached = float(np.interp(CRACKING_STRAIN, long_run.creep_strain[1], long_run.hours))
    signed = allowance if sheds == 1 else -allowance
    return {
        "load": load,
        "layer_share": share,
        "tensile_ratio": tensile_ratio,
        "strength_ratio": strength_ratio,
        "start_stresses": start,
        "steady_stresses": steady,
        "steady_rate": steady_rate,
        "time_constant": time_constant,
        "layer_sheds": bool(sheds == 1),
        "allowance": allowance,
        "layer_over_strain": signed,  # the allowance with its sign: positive if the layer sheds
        "thin_layer_estimate": load * (tensile_ratio - strength_ratio) / moduli[1],
        "layer_excess_strain": float(excess[1, -1]),
        "lowest_strain_rate_over_steady": float(total_rate.min() / steady_rate),
        "lowest_rate_after": {  # in a test that ends after so many time constants
            f"{x:g}": float(np.interp(x * time_constant, history.hours, lowest_so_far))
            for x in (0.1, 1.0)
        },
        "time_to_cracking_strain_over_steady": reached / steady_time,
        "bound_on_that_ratio": 1.0 - signed / CRACKING_STRAIN,
    }


def _over_strain(
    load: float, share: float, tensile_ratio: float, strength_ratio: float, modulus_ratio: float
) -> float:
    """The allowance of the layer with its sign: positive if the layer sheds stress."""
    structure = carburised(share, strength_ratio, modulus_ratio)
    start, _ = start_of_dwell(structure, load, tensile_ratio)
    steady = norton_steady_stresses(load, (1.0 - share, share), coefficients(strength_ratio), N)
    return structure.follow_up() / structure.second.material.modulus * (start[1] - steady[1])


def _over_strain_range(
    layer_shares: tuple[float, ...], tensile_ratios: tuple[float, ...], modulus_ratio: float
) -> list[float]:
    """The range of the layer's allowance over the loads and the strength ratios that the tests
    need, for the layers and tensile ratios given."""
    over = [
        _over_strain(load, share, tensile_ratio, ratio, modulus_ratio)
        for share in layer_shares
        for load in LOADS
        for tensile_ratio in tensile_ratios
        for ratio in strength_ratios()[1:]
    ]
    return [min(over), max(over)]


def single_specimens() -> dict:
    """The tensile ratios that the single specimens with the deeper layer give, and the range of
    the layer's allowance over them."""
    tensile = published_tests()["specimen_proof_stress"]["tensile_ratio_range"]
    over = _over_strain_range(CONDITION_SHARES[:1], tensile, MODULUS_RATIO)
    return {"tensile_ratios": tensile, "over_strain": over}


def other_moduli(tensile_ratios: tuple[float, ...]) -> list[dict]:
    """The range of the layer's allowance in the cases, for each modulus of the layer."""
    return [
        {
            "modulus_ratio": modulus_ratio,
            "over_strain": _over_strain_range(CONDITION_SHARES, tensile_ratios, modulus_ratio),
        }
        for modulus_ratio in MODULUS_RATIOS
    ]


def cases() -> dict:
    tensile = (2.0, PROOF_RATIO)
    rows = [
        _case(load, share, tensile_ratio, ratio)
        for share in CONDITION_SHARES
        for load in LOADS
        for tensile_ratio in tensile
        for ratio in strength_ratios()
    ]
    return {
        "time_constants_run": TIME_CONSTANTS,
        "cracking_strain": CRACKING_STRAIN,
        "tensile_ratios": tensile,
        "strength_ratios": strength_ratios(),
        "modulus_ratio": MODULUS_RATIO,
        "single_specimens": single_specimens(),
        "other_moduli": other_moduli(tensile),
        "rows": rows,
    }


def history_for_figure() -> dict:
    """One case in full for the figure: the deeper published layer at 240 MPa, with the
    tensile ratio of the proof stresses and the lowest creep strength ratio that the tests
    need, and the single-point upper bound of statement S3 alongside."""
    load, share = 240.0, CONDITION_SHARES[0]
    tensile_ratio, ratio = PROOF_RATIO, strength_ratios()[1]
    shares = (1.0 - share, share)
    structure = carburised(share, ratio)
    start, mismatch = start_of_dwell(structure, load, tensile_ratio)
    steady = norton_steady_stresses(load, shares, coefficients(ratio), N)
    steady_rate = BULK_COEFFICIENT * steady[0] ** N
    moduli = tuple(bar.material.modulus for bar in structure.bars)
    per_constant = strain_per_time_constant(load, shares, moduli, coefficients(ratio), N)
    hours = TIME_CONSTANTS * per_constant / steady_rate
    history = structure.simulate(load, hours, mismatch)
    single = simulate_dwell(
        structure.second.material,
        start_stress=float(history.stress[1, 0]),
        hours=hours,
        follow_up=structure.follow_up(),
        primary_stress=steady[1],
    )
    assert np.all(history.stress[1] <= single.stress + 1e-9)  # statement S3
    allowance = structure.follow_up() / moduli[1] * (start[1] - steady[1])
    return {
        "load": load,
        "layer_share": share,
        "tensile_ratio": tensile_ratio,
        "strength_ratio": ratio,
        "steady_stresses": steady,
        "steady_rate": steady_rate,
        "time_constant": per_constant / steady_rate,
        "allowance": allowance,
        "hours": history.hours.tolist(),
        "stress": history.stress.tolist(),
        "creep_strain": history.creep_strain.tolist(),
        "single_point_stress": single.stress.tolist(),
        "single_point_creep_strain": single.creep_strain.tolist(),
        "largest_gap_to_single_point": float(np.max(single.stress - history.stress[1])),
    }


def displacement_control() -> dict:
    """No load: the stresses come from a mismatch strain alone (statements N4, N5). The damage
    of the layer against how fast its partner creeps, with a rate-dependent ductility."""
    rate_exponent = 0.28
    ductility = Ductility(coefficient=0.5, rate_exponent=rate_exponent)
    a_bulk, a_layer = coefficients(2.0)
    shares, hours, mismatch = (0.5, 0.5), 1e4, -1.5e-3
    layer = Material(BULK_MODULUS * MODULUS_RATIO, CreepLaw.norton(a_layer, N), ductility)
    rows = []
    for partner_factor in (0.0, 1.0, 10.0, 100.0, 1000.0):
        creep = CreepLaw.norton(a_bulk * partner_factor, N) if partner_factor else CreepLaw(())
        structure = TwoBar(
            Bar(Material(BULK_MODULUS, creep, ductility), shares[0]), Bar(layer, shares[1])
        )
        history = structure.simulate(0.0, hours, mismatch)
        effective = a_layer + a_bulk * partner_factor * (shares[1] / shares[0]) ** N
        single = simulate_dwell(
            Material(layer.modulus, CreepLaw.norton(effective, N), ductility),
            start_stress=float(history.stress[1, 0]),
            hours=hours,
            follow_up=structure.follow_up(),
        )
        closed = (a_layer / effective) ** (1.0 - rate_exponent) * single.total_damage
        rows.append(
            {
                "partner_creep_factor": partner_factor,
                "start_stress": float(history.stress[1, 0]),
                "end_stress": float(history.stress[1, -1]),
                "layer_damage": float(history.damage[1, -1]),
                "closed_form_damage": closed,
                "layer_creep_strain": float(history.creep_strain[1, -1]),
            }
        )
    damages = [row["layer_damage"] for row in rows]
    assert all(later < earlier_ for earlier_, later in itertools.pairwise(damages))
    return {"hours": hours, "mismatch": mismatch, "rate_exponent": rate_exponent, "rows": rows}


def _slices(condition: tests.Condition, shape: str, count: int) -> tuple[np.ndarray, np.ndarray]:
    profile = HardnessProfile(
        condition.hardness_ratio, condition.carburised_depth, shape, tests.DEPTH_THRESHOLD
    )
    return round_bar_slices(tests.SPECIMEN_DIAMETER, profile, count)


def graded_layer() -> dict:
    """The published tests against a layer whose strength falls with depth as its hardness
    does. Hypothesis: the stress needed for a given creep rate is proportional to the local
    hardness. Nothing is fitted; the profile shape between the two published hardness values
    is varied."""
    rows = []
    for condition in (*tests.CONDITIONS, tests.LOW_MN_CONDITION):
        measured = [measured_reduction(condition, *test) for test in condition.tests]
        share = tests.layer_share(condition.carburised_depth)
        uniform = [strength_ratio_needed(share, m, N) for m in measured]
        by_shape = {}
        for shape in SHAPES:
            shares, ratios = _slices(condition, shape, SLICES)
            powers = [power_needed(shares, ratios, N, m) for m in measured]
            by_shape[shape] = {
                "mean_hardness_excess": float(shares @ ratios - 1.0),
                "reduction": rate_reduction(shares, ratios, N),
                "power_needed": [min(powers), max(powers)],
            }
        rows.append(
            {
                "condition": condition.name,
                "hardness_ratio": condition.hardness_ratio,
                "carburised_depth": condition.carburised_depth,
                "tests": len(measured),
                "measured_reduction": [min(measured), max(measured)],
                "uniform_strength_ratio_needed": [min(uniform), max(uniform)],
                "by_shape": by_shape,
            }
        )
    return {"fitted_exponent": N, "slices": SLICES, "rows": rows}


def uniform_or_graded() -> dict:
    """What replacing a graded layer by a uniform one keeps and loses (statements G1 to G4),
    for the published conditions with the creep strength of each slice proportional to its
    hardness. The layer is the metal down to the published depth. The rest of the section
    keeps its own slices, so every difference in a row comes from the layer alone."""
    rows = []
    for condition in (*tests.CONDITIONS, tests.LOW_MN_CONDITION):
        by_shape = {}
        for shape in SHAPES:
            profile = HardnessProfile(
                condition.hardness_ratio, condition.carburised_depth, shape, tests.DEPTH_THRESHOLD
            )
            (shares, ratios), (rest_shares, rest_ratios) = round_bar_parts(
                tests.SPECIMEN_DIAMETER, profile, SLICES
            )
            layer = uniform_layer(shares, ratios, N)
            rest = float(rest_shares @ rest_ratios)
            strengths = {
                "mean_strength": layer.mean_strength,
                "mean_coefficient": layer.from_mean_coefficient,
                "mean_reduction": layer.from_mean_reduction,
            }
            by_shape[shape] = {
                "layer_share": layer.share,
                "strength": strengths,
                "creep_rate_ratio": {key: value**N for key, value in strengths.items()},
                "reduction": {
                    key: float((layer.share * value + rest) ** N)
                    for key, value in strengths.items()
                },
                "reduction_graded": rate_reduction(
                    np.concatenate([shares, rest_shares]),
                    np.concatenate([ratios, rest_ratios]),
                    N,
                ),
                "surface_stress_over_uniform": condition.hardness_ratio / layer.mean_strength,
            }
        rows.append(
            {
                "condition": condition.name,
                "carburised_depth": condition.carburised_depth,
                "hardness_ratio": condition.hardness_ratio,
                "by_shape": by_shape,
            }
        )
    return {"exponent": N, "slices": SLICES, "rows": rows}


def graded_loading() -> dict:
    """Loading and the transient for the more heavily carburised condition, with the layer
    cut into slices. The creep strength of each slice follows its hardness. Its stress when
    loading ends is a multiple of the core's that rises with hardness in the same way, up to
    `surface_tensile_ratio` at the surface: equal to the hardness ratio there if tensile
    strength follows hardness too, or the ratio of the published proof stresses. Its modulus
    rises with hardness in the same way, up to `MODULUS_RATIO` times that of the core."""
    condition, load = tests.CONDITIONS[0], 240.0
    shares, ratios = _slices(condition, "erfc", SLICES_SOLVED)
    proof = []
    for other in tests.CONDITIONS:
        mean = float(np.dot(*_slices(other, "erfc", SLICES)))
        measured = [row[1] for row in other.loading]
        proof.append(
            {
                "condition": other.name,
                "graded": mean * tests.PROOF_STRESS_AS_RECEIVED,
                "measured": [min(measured), max(measured)],
                "measured_mean": float(np.mean(measured)),
            }
        )
    creep_coefficients = BULK_COEFFICIENT * ratios ** (-N)
    hardened = (ratios - 1.0) / (condition.hardness_ratio - 1.0)  # one at the surface
    moduli = BULK_MODULUS * (1.0 + (MODULUS_RATIO - 1.0) * hardened)
    structure = Bars(
        tuple(
            Bar(Material(modulus, CreepLaw.norton(a, N), _NO_DAMAGE), s)
            for modulus, a, s in zip(moduli, creep_coefficients, shares, strict=True)
        )
    )
    steady = norton_steady(load, shares, creep_coefficients, N)
    steady_rate = float(creep_coefficients[-1] * steady[-1] ** N)
    rows = []
    for surface_tensile_ratio in (condition.hardness_ratio, PROOF_RATIO):
        tensile = 1.0 + (surface_tensile_ratio - 1.0) * hardened
        start = load * tensile / (shares @ tensile)
        over = over_strains(start, steady, structure.moduli)
        spread = float(over.max() - over.min())
        row = {
            "surface_tensile_ratio": surface_tensile_ratio,
            "surface_start_stress": float(start[0]),
            "surface_steady_stress": float(steady[0]),
            "spread": spread,
        }
        if spread > 1e-9:
            mismatch = -start / structure.moduli  # only differences between bars matter
            history = structure.simulate(load, 40.0 * spread / steady_rate, mismatch)
            line = steady_rate * history.hours
            excess = history.creep_strain - line
            total = history.total_strain - history.total_strain[0] - line
            slack = 1e-12
            # statements M1, M2 and M3 at every sampled instant
            assert np.all(excess >= (over - over.max())[:, None] - slack)
            assert np.all(excess <= (over - over.min())[:, None] + slack)
            assert np.all(total >= -over.max() - slack) and np.all(total <= -over.min() + slack)
            band = structure.moduli[:, None] * spread
            assert np.all(np.abs(history.stress - steady[:, None]) <= band + 1e-6)
            # A stress that moves one way stays between its first and last values. How far
            # each slice's stress goes beyond both, in MPa.
            ends = np.sort(history.stress[:, [0, -1]], axis=1)
            beyond = np.maximum(
                history.stress.max(axis=1) - ends[:, 1], ends[:, 0] - history.stress.min(axis=1)
            )
            row |= {
                "largest_departure_from_line": float(np.abs(excess).max()),
                "largest_total_strain_departure": float(np.abs(total).max()),
                "end_stress_error": float(np.abs(history.stress[:, -1] / steady - 1.0).max()),
                "slices_whose_stress_turns": int(np.sum(beyond > 1e-3)),
                "largest_stress_beyond_its_ends": float(beyond.max()),
            }
        rows.append(row)
    return {
        "proof_stress": proof,
        "proof_stress_as_received": tests.PROOF_STRESS_AS_RECEIVED,
        "condition": condition.name,
        "load": load,
        "slices": SLICES_SOLVED,
        "rows": rows,
    }


def run() -> dict:
    return {
        "published_tests": published_tests(),
        "elastic": elastic(),
        "cases": cases(),
        "history": history_for_figure(),
        "displacement_control": displacement_control(),
        "graded_layer": graded_layer(),
        "graded_loading": graded_loading(),
        "uniform_or_graded": uniform_or_graded(),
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
        close = math.isclose(stored, fresh, rel_tol=1e-6, abs_tol=1e-12)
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
