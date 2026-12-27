"""A carburised layer under cyclic loading with dwells: the numerical study. It writes
results.json next to this file.

    uv run python ../paper/study.py           # rewrite results.json
    uv run python ../paper/study.py --check   # compare with the stored

Everything is dimensionless, as in `part5.cyclic`: stress in units of the bulk
yield stress, strain in bulk yield strains, so that every number is a ratio to the homogeneous
section. Three numbers come from tests: the Norton exponent of the cast as received, the
factor by which the layer creeps more slowly, and the ratio of the proof stresses of the layer
and the bulk. The creep strength of a slice is taken to rise linearly with its yield
stress, from the bulk's to the layer's. That rule is an assumption.
"""

from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import numpy as np

from part2 import carburised_316h
from part2 import precarburised_tests as tests
from part5 import cyclic

HERE = Path(__file__).resolve().parent

RATE_FACTOR = carburised_316h.CREEP_RATE_REDUCTION  # the layer creeps this much more slowly
SURFACE_YIELD = tests.PROOF_STRESS_LAYER / tests.PROOF_STRESS_AS_RECEIVED
RELAXED = (0.9, 0.7)  # the bulk's stress at the end of a dwell from yield: two dwell lengths
RANGES = (1.5, 3.0, 4.0, 6.0)  # strain range in bulk yield strains
CYCLES = 20000
SECTION_CYCLES = 100
LAYER_FRACTION = 0.05
TRANSIENT_CYCLES = 2000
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


def dwell_length(relaxed: float) -> float:
    """The dwell in which the bulk relaxes from its yield stress to `relaxed` times it."""
    return (relaxed ** (1 - N) - 1) / (N - 1)


def creep_factor(yield_stress):
    """Assumed: creep strength rises linearly with the yield stress, from one in the bulk
    to Q at the surface. The factor on the creep rate is the strength to the power n."""
    strength = 1 + (Q - 1) * (np.asarray(yield_stress, dtype=float) - 1) / (SURFACE_YIELD - 1)
    return strength**N


def one_dwell() -> dict:
    """A slice that creeps RATE_FACTOR times more slowly against the bulk, both in one
    strain-controlled dwell, the bulk from its yield stress."""
    rows = []
    for start in (1.0, 1.2, Q, 1.6, 2.0, SURFACE_YIELD):
        ratios = []
        for relaxed in (0.99, *RELAXED, 0.5):
            time = dwell_length(relaxed)
            layer = start - cyclic.relax(start, time, RATE_FACTOR, N)
            bulk = 1.0 - cyclic.relax(1.0, time, 1.0, N)
            ratios.append({"bulk_relaxed_to": relaxed, "creep_over_bulk": float(layer / bulk)})
        # At a start stress of Q the rates meet at time zero. Rounding gives that zero either
        # sign, depending on the processor, so a time this small counts as zero.
        crossover = cyclic.rate_crossover_time(start, 1.0, RATE_FACTOR, N)
        if abs(crossover) < 1e-12:
            crossover = 0.0
        rows.append(
            {
                "start_over_bulk": float(start),
                "ratios": ratios,
                # the bulk's stress, over its yield stress, when the creep rates meet
                "bulk_stress_at_rate_crossover": (
                    float(cyclic.relax(1.0, crossover, 1.0, N)) if crossover >= 0 else None
                ),
            }
        )
    return {"rows": rows}


def steady_ratio(yield_stress, strain_range: float, time: float):
    bulk = cyclic.steady_creep(1.0, 1.0, strain_range, time, N)
    return (
        cyclic.steady_creep(yield_stress, creep_factor(yield_stress), strain_range, time, N) / bulk
    )


def cycle() -> dict:
    """Slices of every hardness under strain control: the steady cycle from the closed forms,
    and the cycle-by-cycle solver at a few hardnesses."""
    fine = np.linspace(1.0, 3.0, 81)
    few = np.array([1.0, 1.25, 1.5, 1.75, 2.0, 2.25, 2.5, SURFACE_YIELD, 3.0])
    rows = []
    for strain_range in RANGES:
        time = dwell_length(RELAXED[1])
        history = cyclic.cycle_slices(few, creep_factor(few), strain_range, time, CYCLES, N)
        rows.append(
            {
                "strain_range": strain_range,
                "steady_start": cyclic.steady_start(fine, strain_range).tolist(),
                "steady_creep_over_bulk": {
                    f"{relaxed}": steady_ratio(fine, strain_range, dwell_length(relaxed)).tolist()
                    for relaxed in RELAXED
                },
                "solver_start": history.start[-1].tolist(),
                "solver_creep_over_bulk": (history.creep[-1] / history.creep[-1, 0]).tolist(),
                "solver_first_start": history.start[0].tolist(),
                "solver_total_creep": history.creep.sum(axis=0).tolist(),
                "solver_plastic_tension": history.plastic_tension[-1].tolist(),
                "solver_plastic_compression": history.plastic_compression[-1].tolist(),
                "solver_mean_stress": ((history.start[-1] + history.bottom[-1]) / 2).tolist(),
            }
        )
    return {"yields": fine.tolist(), "solver_yields": few.tolist(), "cycles": CYCLES, "rows": rows}


def transient() -> dict:
    """The surface slice from its first dwell until it starts a dwell no higher than the bulk."""
    rows = []
    time = dwell_length(RELAXED[1])
    for strain_range in (3.0, 3.5):
        history = cyclic.cycle_slices(
            [SURFACE_YIELD], [RATE_FACTOR], strain_range, time, TRANSIENT_CYCLES, N
        )
        bulk = cyclic.steady_creep(1.0, 1.0, strain_range, time, N)
        start = history.start[:, 0]
        below = int(np.flatnonzero(start <= 1.0 + 1e-9)[0])  # cycles before it is at the bulk's
        rows.append(
            {
                "strain_range": strain_range,
                "first_start": float(start[0]),
                "steady_start": float(cyclic.steady_start(SURFACE_YIELD, strain_range)),
                "first_creep": float(history.creep[0, 0]),
                "first_creep_over_bulk": float(history.creep[0, 0] / bulk),
                "cycles_above_bulk": below,
                "creep_above_bulk": float(history.creep[:below, 0].sum()),
                "bulk_creep_per_cycle": float(bulk),
                "creep_after_all_cycles": float(history.creep[:, 0].sum()),
            }
        )
    return {"cycles": TRANSIENT_CYCLES, "bulk_relaxed_to": RELAXED[1], "rows": rows}


def loops() -> dict:
    """The first cycles and the steady cycle of the bulk and of the surface slice of the
    layer, for the schematic that opens the paper."""
    strain_range, time = 4.0, dwell_length(RELAXED[1])
    slices = []
    for yield_stress, factor in ((1.0, 1.0), (SURFACE_YIELD, RATE_FACTOR)):
        history = cyclic.cycle_slices([yield_stress], [factor], strain_range, time, 50, N)
        slices.append(
            {
                "yield": yield_stress,
                "start": history.start[:, 0].tolist(),
                "drop": history.creep[:, 0].tolist(),
                "bottom": history.bottom[:, 0].tolist(),
                "steady_start": float(cyclic.steady_start(yield_stress, strain_range)),
            }
        )
    return {"strain_range": strain_range, "bulk_relaxed_to": RELAXED[1], "slices": slices}


def region_map() -> dict:
    """Steady creep strain per cycle of a slice over the bulk's, on a grid of strain range
    and yield stress, for the two dwell lengths."""
    ranges = np.linspace(1.2, 7.0, 117)
    yields = np.linspace(1.0, 3.0, 81)
    grids = {
        f"{relaxed}": [steady_ratio(yields, r, dwell_length(relaxed)).tolist() for r in ranges]
        for relaxed in RELAXED
    }
    return {"ranges": ranges.tolist(), "yields": yields.tolist(), "creep_over_bulk": grids}


def follow_up() -> dict:
    """A graded layer on a bulk, cycled with structural follow-up. The strain range is that of the
    section on loading, from its lowest strain to the start of the dwell, whatever the follow-up
    factor. In the dwell the strain of the section grows on top of it."""
    yields = np.array([1.0, *np.linspace(1.3, SURFACE_YIELD, 5)])
    fractions = np.array([1 - LAYER_FRACTION, *[LAYER_FRACTION / 5] * 5])
    time = dwell_length(RELAXED[1])
    rows = []
    for factor in (1.0, 3.0):
        for strain_range in (3.0, 6.0):
            section = cyclic.Section(fractions, yields, creep_factor(yields), N, factor)
            residual = excess = 0.0
            for _ in range(SECTION_CYCLES):
                section.load(strain_range)
                plastic = section.plastic
                start, end, creep = section.dwell(time)
                inelastic = creep + section.plastic - plastic
                drop = float(fractions @ (start - end))
                identity = (factor - 1) * drop + (start - end)
                residual = max(residual, float(np.abs(inelastic - identity).max()))
                excess = max(excess, float(((inelastic - fractions @ inelastic) / start).max()))
                growth, flow = section.strain - strain_range, section.plastic - plastic
                section.load(0.0)
            rows.append(
                {
                    "follow_up": factor,
                    "strain_range": strain_range,
                    "start": start.tolist(),
                    "end": end.tolist(),
                    "steady_start": cyclic.steady_start(yields, strain_range).tolist(),
                    "creep_over_bulk": (creep / creep[0]).tolist(),
                    "bulk_creep": float(creep[0]),
                    "plastic_in_dwell": flow.tolist(),
                    "strain_growth_in_dwell": float(growth),
                    "identity_residual": residual,
                    "largest_excess_over_start_strain": excess,
                }
            )
    return {
        "yields": yields.tolist(),
        "layer_fraction": LAYER_FRACTION,
        "cycles": SECTION_CYCLES,
        "rows": rows,
    }


def hardening() -> dict:
    """The start-of-dwell stress with a hardening law in place of perfect plasticity."""
    yields = np.array([1.0, 1.5, 2.0, 2.5, 3.0])
    time = dwell_length(RELAXED[1])
    law = {"first_yield": FIRST_YIELD, "rate": RECOVERY_RATE}
    rows = []
    for strain_range in (3.0, 4.0):
        start = cyclic.hardening_start(
            yields, creep_factor(yields), strain_range, time, HARDENING_CYCLES, N, **law, steps=200
        )
        rows.append(
            {
                "strain_range": strain_range,
                "start": start.tolist(),
                "perfectly_plastic": cyclic.steady_start(yields, strain_range).tolist(),
            }
        )
    return {"yields": yields.tolist(), "cycles": HARDENING_CYCLES, **law, "rows": rows}


def steel() -> dict:
    """The strain ranges that the published proof stresses and modulus of one cast give."""
    bulk, layer, modulus = (
        tests.PROOF_STRESS_AS_RECEIVED,
        tests.PROOF_STRESS_LAYER,
        tests.MODULUS_AS_RECEIVED,
    )
    return {
        "bulk_proof": bulk,
        "layer_proof": layer,
        "modulus": modulus,
        "bulk_yields_both_ways": 2 * bulk / modulus,  # strain range, as a fraction
        "surface_no_higher_than_bulk": (layer + bulk) / modulus,
        "surface_ahead_for_any_dwell": (layer + Q * bulk) / modulus,
        "surface_yields_both_ways": 2 * layer / modulus,
        "stiffer_layer": stiffer_layer(layer, bulk, modulus),
    }


def stiffer_layer(layer: float, bulk: float, modulus: float) -> dict:
    """The same strain ranges for a layer m times as stiff, with the moduli of the thesis. With
    its stresses divided by m the layer is a slice with the modulus of the bulk, the yield
    stress over m and a creep rate k / m^n times lower, and statement K6 applies to that
    slice. The two sides are asserted for dwells of many lengths."""
    m = carburised_316h.LAYER_MODULUS / carburised_316h.BULK_MODULUS
    assert 1 < m < Q, "the layer is stiffer by less than its creep strength"
    behind, ahead = (layer / m + bulk) / modulus, (layer + Q * bulk) / (m * modulus)
    yield_stress, creep_factor = SURFACE_YIELD / m, RATE_FACTOR / m**N
    for strain_range, side in ((0.999 * behind, -1), (1.001 * ahead, 1)):
        elastic = strain_range * modulus / bulk
        assert 2 < elastic < 2 * yield_stress, "the bulk yields in both directions, the surface not"
        for relaxed in (0.999, 0.99, *RELAXED, 0.5, 0.2, 0.02):
            time = dwell_length(relaxed)
            creep = cyclic.steady_creep(yield_stress, creep_factor, elastic, time, N)
            assert side * (creep - (1.0 - relaxed)) >= 0
    return {
        "ratio": m,
        "surface_no_higher_than_bulk": behind,
        "surface_ahead_for_any_dwell": ahead,
    }


def run() -> dict:
    return {
        "exponent": N,
        "rate_factor": RATE_FACTOR,
        "strength_ratio": Q,
        "surface_yield": SURFACE_YIELD,
        "dwell_lengths": {f"{relaxed}": dwell_length(relaxed) for relaxed in RELAXED},
        "one_dwell": one_dwell(),
        "cycle": cycle(),
        "transient": transient(),
        "loops": loops(),
        "map": region_map(),
        "follow_up": follow_up(),
        "hardening": hardening(),
        "steel": steel(),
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
