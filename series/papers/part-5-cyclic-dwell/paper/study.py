"""A carburised layer under cyclic loading with dwells: the numerical study. It writes
results.json next to this file.

    uv run python ../paper/study.py           # rewrite results.json
    uv run python ../paper/study.py --check   # compare with the stored

Everything is dimensionless, as in `part5.cyclic`: stress in units of the bulk
yield stress, strain in bulk yield strains, so that every number is a ratio to the homogeneous
section. Four numbers describe the steel: the Norton exponent of the cast as received, the
factor by which the layer creeps more slowly, the ratio of the proof stresses of the layer
and the bulk, and the ratio of their moduli. The creep strength and the modulus of a slice are
taken to rise linearly with its yield stress, from the bulk's to the layer's. That rule is an
assumption.
"""

from __future__ import annotations

import argparse
import json
import math
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

from part2 import carburised_316h
from part2 import precarburised_tests as tests
from part5 import cyclic

HERE = Path(__file__).resolve().parent

RATE_FACTOR = carburised_316h.CREEP_RATE_REDUCTION  # the layer creeps this much more slowly
SURFACE_YIELD = tests.PROOF_STRESS_LAYER / tests.PROOF_STRESS_AS_RECEIVED
STIFFNESS = carburised_316h.LAYER_MODULUS / carburised_316h.BULK_MODULUS
STIFFNESS_RANGE = tuple(
    modulus / carburised_316h.BULK_MODULUS for modulus in carburised_316h.LAYER_MODULUS_RANGE
)
RELAXED = (0.9, 0.7)  # the bulk's stress at the end of a dwell from yield: two dwell lengths
RANGES = (1.5, 3.0, 4.0, 6.0)  # strain range in bulk yield strains
CYCLES = 20000
SECTION_CYCLES = 100
LAYER_FRACTION = 0.05
SECTION_YIELDS = np.array([1.0, *np.linspace(1.3, SURFACE_YIELD, 5)])
TRANSIENT_CYCLES = 2000
LOOP_CYCLES = 200
# The hardening law: the stress at first yield over the saturated strength, and the rate at which
# the back stress saturates, per bulk yield strain. Both are assumed.
FIRST_YIELD, RECOVERY_RATE, HARDENING_CYCLES = 0.6, 2.0, 600


def exponent() -> float:
    """Norton exponent of the published rates of the High Mn cast as received, as in
    Parts III and IV."""
    stress, rate = np.array(tests.AS_RECEIVED).T
    return float(np.polyfit(np.log(stress), np.log(rate), 1)[0])


N = exponent()
Q = RATE_FACTOR ** (1 / N)  # creep strength of the layer over the bulk's
BULK = cyclic.bulk(N)


def dwell_length(relaxed: float) -> float:
    """The dwell in which the bulk relaxes from its yield stress to `relaxed` times it."""
    return (relaxed ** (1 - N) - 1) / (N - 1)


def surface(stiffness: float) -> cyclic.Slices:
    """The slice at the surface of a layer with a given stiffness."""
    return cyclic.Slices(SURFACE_YIELD, stiffness, RATE_FACTOR, N)


def graded(yield_stress) -> cyclic.Slices:
    """Slices of the layer. Assumed: modulus and creep strength rise linearly with the yield
    stress, from one in the bulk to their values at the surface. The factor on the creep rate is
    the creep strength to the power n."""
    yield_stress = np.asarray(yield_stress, dtype=float)
    depth = (yield_stress - 1) / (SURFACE_YIELD - 1)  # zero in the bulk, one at the surface
    return cyclic.Slices(yield_stress, 1 + (STIFFNESS - 1) * depth, (1 + (Q - 1) * depth) ** N, N)


def one_dwell() -> dict:
    """The slice at the surface against the bulk, both in one strain-controlled dwell, the bulk
    from its yield stress and the slice from a given start stress."""
    layer, rows = surface(STIFFNESS), []
    for start in (1.0, 1.2, STIFFNESS, Q, 1.6, 2.0, SURFACE_YIELD):
        ratios = []
        for relaxed in (0.99, *RELAXED, 0.5):
            time = dwell_length(relaxed)
            ratio = cyclic.dwell_creep(layer, start, time) / cyclic.dwell_creep(BULK, 1.0, time)
            ratios.append({"bulk_relaxed_to": relaxed, "creep_over_bulk": float(ratio)})
        # At a start stress of Q the rates meet at time zero. Rounding gives that zero either
        # sign, depending on the processor, so a time this small counts as zero.
        crossover = cyclic.rate_crossover_time(layer, start, 1.0)
        if abs(crossover) < 1e-12:
            crossover = 0.0
        rows.append(
            {
                "start_over_bulk": float(start),
                "ratios": ratios,
                # the bulk's stress, over its yield stress, when the creep rates meet
                "bulk_stress_at_rate_crossover": (
                    float(cyclic.relax(BULK, 1.0, crossover)) if crossover >= 0 else None
                ),
            }
        )
    return {"rows": rows}


def steady_ratio(slices: cyclic.Slices, strain_range: float, time: float):
    """Creep strain per steady cycle of slices over the bulk's."""
    return cyclic.steady_creep(slices, strain_range, time) / cyclic.steady_creep(
        BULK, strain_range, time
    )


def cycle() -> dict:
    """Slices of every hardness under strain control: the steady cycle from the closed forms,
    and the cycle-by-cycle solver at a few hardnesses."""
    fine = np.linspace(1.0, 3.0, 81)
    few = np.array([1.0, 1.25, 1.5, 1.75, 2.0, 2.25, 2.5, SURFACE_YIELD, 3.0])
    rows = []
    for strain_range in RANGES:
        time = dwell_length(RELAXED[1])
        history = cyclic.cycle_slices(graded(few), strain_range, time, CYCLES)
        rows.append(
            {
                "strain_range": strain_range,
                "steady_start": cyclic.steady_start(graded(fine), strain_range).tolist(),
                "steady_creep_over_bulk": {
                    f"{relaxed}": steady_ratio(
                        graded(fine), strain_range, dwell_length(relaxed)
                    ).tolist()
                    for relaxed in RELAXED
                },
                "solver_start": history.start[-1].tolist(),
                "solver_creep_over_bulk": (history.creep[-1] / history.creep[-1, 0]).tolist(),
                "solver_plastic_tension": history.plastic_tension[-1].tolist(),
                "solver_plastic_compression": history.plastic_compression[-1].tolist(),
                "solver_mean_stress": ((history.start[-1] + history.bottom[-1]) / 2).tolist(),
            }
        )
    return {
        "yields": fine.tolist(),
        "stiffness": graded(fine).stiffness.tolist(),
        "solver_yields": few.tolist(),
        "cycles": CYCLES,
        "rows": rows,
    }


def until_compressive_yield(history: cyclic.SliceCycles) -> dict:
    """The cycles and the creep strain before a slice first yields in compression."""
    first = int(np.flatnonzero(history.plastic_compression > 0)[0])
    return {
        "cycles_before_compressive_yield": first,
        "creep_before_compressive_yield": float(history.creep[: first + 1].sum()),
    }


def transient() -> dict:
    """The surface slice from its first dwell on."""
    rows = []
    time = dwell_length(RELAXED[1])
    for strain_range in (2.5, 3.0):
        history, about_zero = (
            cyclic.cycle_slices(
                surface(STIFFNESS), strain_range, time, TRANSIENT_CYCLES, first_loading=share
            )
            for share in (1.0, 0.5)
        )
        bulk = float(cyclic.steady_creep(BULK, strain_range, time))
        behind = history.creep <= bulk
        first_behind = int(np.flatnonzero(behind)[0])
        assert behind[first_behind:].all(), "once behind the bulk, the slice stays behind"
        rows.append(
            {
                "strain_range": strain_range,
                "first_start": float(history.start[0]),
                "steady_start": float(cyclic.steady_start(surface(STIFFNESS), strain_range)),
                "first_creep": float(history.creep[0]),
                "first_creep_over_bulk": float(history.creep[0] / bulk),
                "last_creep_over_bulk": float(history.creep[-1] / bulk),
                "cycles_ahead_of_bulk": first_behind,
                "creep_ahead_of_bulk": float(history.creep[:first_behind].sum()),
                **until_compressive_yield(history),
                "bulk_creep_per_cycle": bulk,
                "about_zero_strain": {
                    "first_start": float(about_zero.start[0]),
                    "first_creep_over_bulk": float(about_zero.creep[0] / bulk),
                    **until_compressive_yield(about_zero),
                },
            }
        )
    return {"cycles": TRANSIENT_CYCLES, "bulk_relaxed_to": RELAXED[1], "rows": rows}


def loops() -> dict:
    """The first cycles and the steady cycle of the bulk and of the surface slice of the
    layer, for the schematic that opens the paper."""
    strain_range, time = 3.0, dwell_length(RELAXED[1])
    slices = []
    for slice_ in (BULK, surface(STIFFNESS)):
        history = cyclic.cycle_slices(slice_, strain_range, time, LOOP_CYCLES)
        slices.append(
            {
                "yield": slice_.yield_stress,
                "stiffness": slice_.stiffness,
                "start": history.start.tolist(),
                "end": history.end.tolist(),
                "bottom": history.bottom.tolist(),
                "steady_start": float(cyclic.steady_start(slice_, strain_range)),
            }
        )
    return {"strain_range": strain_range, "bulk_relaxed_to": RELAXED[1], "slices": slices}


def region_map() -> dict:
    """For slices of every hardness: the two strain ranges of statement K6, and between them the
    one at which the slice has the creep strain of the bulk per steady cycle, for the two dwell
    lengths."""
    yields = np.linspace(1.0, 3.0, 81)  # the first is the bulk itself
    behind, ahead = cyclic.changing_ranges(graded(yields))
    # the bulk yields both ways from a range of two on, and a harder slice gets ahead later
    assert behind[0] == ahead[0] == 2.0
    assert np.all(np.diff(behind) > 0) and np.all(np.diff(ahead) > 0)

    def equal(yield_stress: float, low: float, high: float, time: float) -> float:
        slice_ = graded(yield_stress)
        return brentq(lambda r: math.log(steady_ratio(slice_, r, time)), low, high, xtol=1e-12)

    return {
        "yields": yields.tolist(),
        "behind_up_to": behind.tolist(),
        "ahead_from": ahead.tolist(),
        "equal_at": {
            f"{relaxed}": [
                equal(*slice_, dwell_length(relaxed))
                for slice_ in zip(yields, behind, ahead, strict=True)
            ]
            for relaxed in RELAXED
        },
    }


def follow_up_run(factor: float, strain_range: float) -> dict:
    """A graded layer on a bulk, cycled with structural follow-up. The strain range is that of the
    section on loading, from its lowest strain to the start of the dwell, whatever the follow-up
    factor. In the dwell the strain of the section grows on top of it."""
    slices, time = graded(SECTION_YIELDS), dwell_length(RELAXED[1])
    fractions = np.array([1 - LAYER_FRACTION, *[LAYER_FRACTION / 5] * 5])
    section = cyclic.Section(slices, fractions, factor)
    residual = excess = 0.0
    for _ in range(SECTION_CYCLES):
        section.load(strain_range)
        plastic = section.plastic
        start, end, creep = section.dwell(time)
        inelastic = creep + section.plastic - plastic
        drop = float(fractions @ (start - end)) / section.mean_modulus
        identity = (factor - 1) * drop + (start - end) / slices.stiffness
        residual = max(residual, float(np.abs(inelastic - identity).max()))
        ahead = inelastic - section.weights @ inelastic
        excess = max(excess, float((ahead / (start / slices.stiffness)).max()))
        growth, flow = section.strain - strain_range, section.plastic - plastic
        section.load(0.0)
    return {
        "follow_up": factor,
        "strain_range": strain_range,
        "start": start.tolist(),
        "end": end.tolist(),
        "steady_start": cyclic.steady_start(slices, strain_range).tolist(),
        "creep_over_bulk": (creep / creep[0]).tolist(),
        "bulk_creep": float(creep[0]),
        "plastic_in_dwell": flow.tolist(),
        # creep and plastic strain of the dwell over the elastic strain that the slice loses in it
        "own_follow_up": (inelastic / ((start - end) / slices.stiffness)).tolist(),
        "strain_growth_in_dwell": float(growth),
        "identity_residual": residual,
        "largest_excess_over_start_strain": excess,
    }


def follow_up() -> dict:
    """The section without and with follow-up at two strain ranges, one process for each run."""
    runs = [(factor, strain_range) for factor in (1.0, 3.0) for strain_range in (3.0, 6.0)]
    with ProcessPoolExecutor() as pool:
        rows = list(pool.map(follow_up_run, *zip(*runs, strict=True)))
    return {
        "yields": SECTION_YIELDS.tolist(),
        "layer_fraction": LAYER_FRACTION,
        "cycles": SECTION_CYCLES,
        "rows": rows,
    }


def hardening_law() -> dict:
    return {"first_yield": FIRST_YIELD, "rate": RECOVERY_RATE}


def hardening() -> dict:
    """The start-of-dwell stress with a hardening law in place of perfect plasticity, and what it
    does to the strain range at which the surface of the layer overtakes the bulk."""
    yields = np.array([1.0, 1.5, 2.0, 2.5, 3.0])
    time = dwell_length(RELAXED[1])
    rows = []
    for strain_range in (3.0, 4.0):
        start = cyclic.hardening_start(
            graded(yields), strain_range, time, HARDENING_CYCLES, **hardening_law()
        )
        rows.append(
            {
                "strain_range": strain_range,
                "start": start.tolist(),
                "perfectly_plastic": cyclic.steady_start(graded(yields), strain_range).tolist(),
            }
        )
    return {
        "yields": yields.tolist(),
        "cycles": HARDENING_CYCLES,
        **hardening_law(),
        "rows": rows,
        "surface_overtakes_at": {
            f"{relaxed}": surface_overtakes(dwell_length(relaxed)) for relaxed in RELAXED
        },
    }


def surface_overtakes(time: float) -> dict:
    """The strain range at which the surface has the creep strain of the bulk per cycle, with
    perfect plasticity and with the hardening law."""
    pair = cyclic.Slices(  # one row for the bulk and one for the surface, a column a strain range
        *(np.array([[1.0], [value]]) for value in (SURFACE_YIELD, STIFFNESS, RATE_FACTOR)), N
    )
    laws = {
        "perfectly_plastic": partial(cyclic.steady_start, pair),
        "hardening": partial(
            cyclic.hardening_start, pair, dwell=time, cycles=HARDENING_CYCLES, **hardening_law()
        ),
    }

    def lead(start, strain_range):
        """The creep strain of the surface less that of the bulk."""
        bulk, layer = cyclic.dwell_creep(pair, start(strain_range=strain_range), time)
        return layer - bulk

    ranges = np.linspace(2.0, 4.0, 201)
    found = {}
    for law, start in laws.items():
        ahead = lead(start, ranges) >= 0
        first = int(np.argmax(ahead))
        assert first > 0 and ahead[first:].all(), "the surface overtakes the bulk once"
        found[law] = brentq(
            lambda r, start=start: lead(start, r).item(), ranges[first - 1], ranges[first]
        )
    return found


def steel() -> dict:
    """The stresses and the modulus of one cast, and the strain ranges that they give."""
    bulk, layer, modulus = (
        tests.PROOF_STRESS_AS_RECEIVED,
        tests.PROOF_STRESS_LAYER,
        tests.MODULUS_AS_RECEIVED,
    )
    return {
        "bulk_proof": bulk,
        "layer_proof": layer,
        "modulus": modulus,
        "yield_strain": bulk / modulus,
        "bulk_yields_both_ways": 2.0,  # strain ranges, in bulk yield strains
        "surface_yields_both_ways": 2 * SURFACE_YIELD / STIFFNESS,
    }


def stiffness() -> dict:
    """What the stiffness of the layer does at its surface: for the modulus of the bulk, for the
    ratio of moduli of the thesis and for both ends of its range. The strain ranges are those of
    statement K6: up to the first the surface is behind the bulk for every dwell length, from the
    second on it is ahead for every dwell length. Between them the length decides."""
    rows = []
    lengths = [dwell_length(relaxed) for relaxed in (0.9999, 0.99, *RELAXED, 0.5, 0.2, 0.02)]
    for ratio in (1.0, STIFFNESS_RANGE[0], STIFFNESS, STIFFNESS_RANGE[1]):
        slice_ = surface(ratio)
        behind, ahead = cyclic.changing_ranges(slice_)
        assert all(steady_ratio(slice_, 0.999 * behind, time) <= 1 for time in lengths)
        assert all(steady_ratio(slice_, 1.001 * ahead, time) >= 1 for time in lengths)
        between = [steady_ratio(slice_, (behind + ahead) / 2, time) for time in lengths]
        assert (between[0] - 1) * (between[-1] - 1) < 0, "between the two the length decides"
        rows.append(
            {
                "ratio": ratio,
                "surface_behind_up_to": float(behind),
                "surface_ahead_from": float(ahead),
                "at_strain_range": [
                    {
                        "strain_range": strain_range,
                        "steady_start": float(cyclic.steady_start(slice_, strain_range)),
                        "creep_over_bulk": {
                            f"{relaxed}": float(
                                steady_ratio(slice_, strain_range, dwell_length(relaxed))
                            )
                            for relaxed in RELAXED
                        },
                    }
                    for strain_range in RANGES[1:]
                ],
            }
        )
    return {"rows": rows}


def run() -> dict:
    return {
        "exponent": N,
        "rate_factor": RATE_FACTOR,
        "strength_ratio": Q,
        "surface_yield": SURFACE_YIELD,
        "stiffness_ratio": STIFFNESS,
        "dwell_lengths": {f"{relaxed}": dwell_length(relaxed) for relaxed in RELAXED},
        "one_dwell": one_dwell(),
        "cycle": cycle(),
        "transient": transient(),
        "loops": loops(),
        "map": region_map(),
        "follow_up": follow_up(),
        "hardening": hardening(),
        "steel": steel(),
        "stiffness": stiffness(),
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
    if None not in (stored, fresh) and (isinstance(stored, float) or isinstance(fresh, float)):
        # The absolute tolerance is for the solver's own residuals, which differ in their
        # last figures from one machine to another.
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
