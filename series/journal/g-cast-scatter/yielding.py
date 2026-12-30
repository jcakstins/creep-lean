"""The scatter of the damage if the component yields, if the yield stress differs between casts, and
for other creep laws. The technical paper excludes yielding. It writes yielding.json next to this
file.

uv run --locked python g-cast-scatter/yielding.py         # ten minutes on two cores
uv run --locked python g-cast-scatter/yielding.py casts   # then the yield stresses, a minute
uv run --locked python g-cast-scatter/yielding.py check   # then the tube by a second method

The structures and the solver are those of the technical papers. All stresses are over the reference
stress and all times over the redistribution time. The exponents of the creep rate `n` and of the
life `m`, the shape and the load over the limit load are then the only inputs. The metal is
perfectly plastic and yields on loading and during creep. The yield stress is the same in all casts,
except in `yield_stresses`.
"""

from __future__ import annotations

import json
import math
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from scipy.optimize import brentq

from part7.materials import Band
from part7.one_run import OneRun, on_section
from part7.structure import tube
from part7.yielding import Metal
from part9 import steel
from part9.cases import curved_plate
from part9.component import PointDamage, damage_history
from part9.population import scatter

TARGET = Path(__file__).with_suffix(".json")
TIMES = (0.1, 1.0, 10.0)
LOADS = (0.0, 0.3, *(round(0.05 * k, 2) for k in range(7, 20)), 0.97)
"""The load over the limit load. With the load 0 nothing yields."""
SHARED = (0.4, 0.5, 0.6, 0.7, 0.8)
"""The loads at which the yield stress differs between the casts, over the limit load for the
geometric mean of their yield stresses."""
DRAWS = 5000
FIRST, PER_DECADE = 1e-7, 30
RINGS, MESH = 20, (12, 8)
SHARE = np.sqrt(3) / 2  # the equivalent stress over the hoop stress less the radial one
RATES, RATIOS = (6.0, 8.0, 9.70335, 12.0), (0.56, 0.62, 0.70, 0.7786, 0.85)
"""Exponents of the creep rate, and exponents of the life over them."""


def casts() -> np.ndarray:
    """The ratios of the life and of the ductility of the 18 casts."""
    life, rate = steel.cast_factors()
    return np.column_stack([life, life * rate])


def cast_807() -> tuple[float, float]:
    """The life ratio and the ductility ratio of the cast 807. Its factor on the creep rate is
    misprinted, so the creep rate is the geometric mean of its tests at 593 °C."""
    (life,) = (float(row["life"]) for row in steel.table("laws") if row["cast"] == "807")
    rates = [math.log(bar.rate_ratio) for bar in steel.bars() if bar.cast == "807"]
    return life, life * math.exp(np.mean(rates))


def grid() -> np.ndarray:
    life, ductility = cast_807()
    end = 1.01 * TIMES[-1] * max(steel.cast_factors()[1].max(), ductility / life)
    steps = 1 + round(PER_DECADE * np.log10(end / FIRST))
    return np.concatenate([[0], np.geomspace(FIRST, end, steps)])


def metal(load: float, unit: float) -> Metal | None:
    return Metal(1 / load / unit, 1 / load / unit) if load else None


def the_tube(load: float, rate: float = steel.RATE_EXPONENT) -> tuple[OneRun, float, int]:
    """The tube, twice as wide outside as inside, with a reference stress of 1 and a creep rate of 1
    at this stress. The stress of a point is the hoop stress less the radial one, over 4/3 E."""
    width = 1 / RINGS
    radius = 1 + width * (np.arange(RINGS) + 0.5)
    pressure = 2 * np.log(2) / np.sqrt(3)
    times = grid()
    law = Band(rate, 1.0, middle=SHARE ** (rate + 1) * (4 / 3) ** rate)
    loads = np.full((len(times), 1), pressure / (4 / 3))
    unit = SHARE * 4 / 3
    body = tube(radius, np.full(RINGS, width))
    return on_section(body, loads, law, times, metal=metal(load, unit)), unit, 0


def the_plate(load: float) -> tuple[OneRun, float, int]:
    """The plate with a hole. The tension is 2/3 of the reference stress."""
    solid, tension = curved_plate(*MESH)
    law = Band(steel.RATE_EXPONENT, 1.0)
    one = solid.one_run(tension * 2 / 3, law, grid(), metal=metal(load, 1.0))
    first = np.linalg.norm(one.elastic[0] @ one.flow.projector, axis=-1)
    return one, 1.0, int(np.argmax(first))


BODIES = {"tube": the_tube, "plate": the_plate}


def history(one: OneRun, unit: float, point: int, speed: float = 1.0) -> tuple:
    """The equivalent stress at the point, and the plastic strain on loading and at the end."""
    run = one.forward(np.full((len(one.steps), len(one.weight)), speed))
    active = (one.elastic + one.relax(run.creep + run.plastic)) @ one.flow.projector
    stress = unit * one.flow.scale * np.linalg.norm(active, axis=-1)[:, point]
    return stress, *(np.linalg.norm(run.plastic[k, point]) for k in (0, -1))


def damage(one: OneRun, stress: np.ndarray, life: float = steel.LIFE_EXPONENT) -> PointDamage:
    """The damage without a constant factor, which changes no scatter."""
    return PointDamage(one.times[1:], damage_history(one.times, stress, lambda s: s**-life))


def at_load(name: str, load: float) -> dict:
    """The damage at each time of the grid, with what the text says of the analysis."""
    one, unit, point = BODIES[name](load)
    stress, first, last = history(one, unit, point)
    found = damage(one, stress)
    mean = found.damage / found.times
    return {
        "load over limit load": load,
        "first stress": float(stress[0]),
        "plastic strain on loading, over the elastic strain at the reference stress": float(first),
        "plastic strain at the end": float(last),
        "largest rise of the mean damage rate in a step": float(np.max(mean[1:] / mean[:-1] - 1)),
        "damage": [float(f"{value:.7g}") for value in found.damage],
    }


def stored(name: str, load: float, rows: dict) -> PointDamage:
    """The damage at any load up to the highest one, from the stored curves. Between two loads the
    logarithm of the damage is interpolated."""
    loads = np.array([row["load over limit load"] for row in rows[name]])
    curves = np.log([row["damage"] for row in rows[name]])
    above = min(int(np.searchsorted(loads, load)), len(loads) - 1)
    if load > loads[above]:
        raise ValueError(f"no analysis at {load}")
    if above == 0:
        return PointDamage(np.array(rows["times"]), np.exp(curves[0]))
    share = (load - loads[above - 1]) / (loads[above] - loads[above - 1])
    curve = (1 - share) * curves[above - 1] + share * curves[above]
    return PointDamage(np.array(rows["times"]), np.exp(curve))


def solved(name: str, load: float) -> PointDamage:
    one, unit, point = BODIES[name](load)
    return damage(one, history(one, unit, point)[0])


def yield_stresses(name: str, load: float, at) -> list[dict]:
    """The scatter of the 18 casts at one load if their yield stresses differ as much as their
    strengths in creep, which are the powers 1/m of their lives. `at` gives the damage of the
    reference material at a load over the limit load. The yield stress is proportional to the
    strength of the cast, or every order of the same yield stresses is as likely as any other."""
    life, ductility = casts().T
    strength = life ** (1 / steel.LIFE_EXPONENT)
    strength /= math.exp(np.mean(np.log(strength)))
    factor = np.maximum(1 / life, 1 / ductility)
    curves, mean = [at(name, load / own) for own in strength], at(name, load)
    higher = at(name, load / 1.5)
    draw, rows = np.random.default_rng(1), []
    orders = [draw.permutation(len(life)) for _ in range(DRAWS)]
    for time in TIMES[:2]:
        # the row is the cast that gives the yield stress, the column the one that gives the rest
        every = np.log([curve.cast(time, life, ductility) for curve in curves])
        reference = mean.at(time)
        same = np.log(mean.cast(time, life, ductility))
        drawn = [float(np.std(every[order, np.arange(len(life))])) for order in orders]
        over = np.exp(every) / (factor * reference)
        rows.append(
            {
                "load over limit load": load,
                "time": time,
                "one yield stress": float(np.std(same)),
                "proportional": float(np.std(np.diag(every))),
                "unrelated, mean": float(np.mean(drawn)),
                "unrelated, 95 %": [float(v) for v in np.percentile(drawn, [2.5, 97.5])],
                "damage over the scatter factor, proportional": float(np.max(np.diag(over))),
                "damage over the scatter factor, any pairing": float(np.max(over)),
                "damage at 1.5 times the yield stress": float(higher.at(time) / reference),
            }
        )
    return rows


def scaling(name: str, load: float) -> dict:
    """The damage from analyses of the slowest and the fastest cast of their own, with yielding,
    against that from the one analysis of the reference metal."""
    one, unit, point = BODIES[name](load)
    reference, apart = damage(one, history(one, unit, point)[0]), []
    rate = steel.cast_factors()[1]
    for life, ductility in casts()[[rate.argmin(), rate.argmax()]]:
        own = damage(one, history(one, unit, point, ductility / life)[0])
        apart += [
            float(own.at(time) / life / reference.cast(time, life, ductility) - 1) for time in TIMES
        ]
    return {"body": name, "load over limit load": load, "largest difference": max(map(abs, apart))}


def exponents(rate: float) -> list[dict]:
    """The tube without yielding for other exponents, if each cast has one strength. The strengths
    scatter as those of the 18 casts, from their lives."""
    one, unit, point = the_tube(0.0, rate)
    stress = history(one, unit, point)[0]
    strength = steel.cast_factors()[0] ** (1 / steel.LIFE_EXPONENT)
    rows = []
    for ratio in RATIOS:
        life = ratio * rate
        found = damage(one, stress, life)
        ratios = np.column_stack([strength**life, strength ** (life - rate)])
        size = np.std(np.log(ratios[:, 0]))
        # the fastest cast may go beyond the end of the analysis for the highest exponents
        reached = [time for time in TIMES if time * np.max(strength**-rate) <= one.times[-1]]
        rows.append(
            {
                "rate exponent": rate,
                "life over rate exponent": ratio,
                "times": reached,
                "weights": [float(found.weight_of_life(time)) for time in reached],
                "deviation over that of the life": [
                    scatter(found, time, ratios)["deviation"] / size for time in reached
                ],
            }
        )
    return rows


def tube_by_hoop_strain(load: float) -> list[float]:
    """The scatter in the tube by a second method that shares no code with the solver. The material
    is incompressible, so that the equivalent strain is a constant over the square of the radius.
    The constant follows at each time from equilibrium, with the stress cut off at the yield stress.
    Midpoint steps, strains over the elastic strain at the reference stress."""
    radius = 1 + (np.arange(RINGS) + 0.5) / RINGS
    lever, pressure = 2 / np.sqrt(3) / radius / RINGS, 2 * np.log(2) / np.sqrt(3)
    rate, top = steel.RATE_EXPONENT, 1 / load

    def balance(creep: np.ndarray, plastic: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        def carried(hoop: float) -> np.ndarray:
            return np.minimum(hoop / radius**2 - creep - plastic, top)

        hoop = brentq(lambda x: lever @ carried(x) - pressure, 0, 1e4, xtol=1e-13)
        stress = carried(hoop)
        return stress, plastic + np.maximum(hoop / radius**2 - creep - plastic - stress, 0)

    creep = np.zeros(RINGS)
    stress, plastic = balance(creep, creep)
    times, bore = [0.0], [stress[0]]
    while times[-1] < grid()[-1]:
        step = min(0.02 / (rate * stress.max() ** (rate - 1)), 0.02 * max(times[-1], 1e-9) + 1e-9)
        middle, _ = balance(creep + step / 2 * stress**rate, plastic)
        creep = creep + step * middle**rate
        stress, plastic = balance(creep, plastic)
        times.append(times[-1] + step)
        bore.append(stress[0])
    times, harm = np.array(times), np.array(bore) ** steel.LIFE_EXPONENT
    grown = np.concatenate([[0], np.cumsum((harm[1:] + harm[:-1]) / 2 * np.diff(times))])
    life, ductility = casts().T
    return [
        float(np.std(np.log(np.interp(time * ductility / life, times, grown) / ductility)))
        for time in TIMES
    ]


def check() -> None:
    """Adds the largest difference between the two methods to the stored results."""
    found, loads = json.loads(TARGET.read_text("utf-8")), (0.7, 0.9)
    first = [
        [scatter(stored("tube", load, found), time, casts())["deviation"] for time in TIMES]
        for load in loads
    ]
    with ProcessPoolExecutor(2) as pool:
        second = list(pool.map(tube_by_hoop_strain, loads))
    apart = np.array(second) / np.array(first) - 1
    found["second method"] = {"loads": loads, "largest difference": float(np.abs(apart).max())}
    save(found)
    print(found["second method"])


def between_casts() -> None:
    """Adds the study of the yield stresses. The tube is analysed at each load. The plate is read
    between the stored loads, and the tube says how much that changes."""
    found = json.loads(TARGET.read_text("utf-8"))

    def read(name: str, load: float) -> PointDamage:
        return stored(name, load, found)

    analysed = [row for load in SHARED for row in yield_stresses("tube", load, solved)]
    also_read = [row for load in SHARED for row in yield_stresses("tube", load, read)]
    keys = ("one yield stress", "proportional", "unrelated, mean")
    found["yield stresses"] = {
        "tube": analysed,
        "plate": [row for load in SHARED for row in yield_stresses("plate", load, read)],
        "largest error of reading between the loads": max(
            abs(b[key] / a[key] - 1)
            for a, b in zip(analysed, also_read, strict=True)
            for key in keys
        ),
    }
    save(found)


def save(found: dict) -> None:
    text = json.dumps(found, indent=1)
    lines = re.sub(r"(?<=[\d,\[])\n\s+(?=[-\d\]])", " ", text)
    TARGET.write_text(lines + "\n", encoding="utf-8")


def main() -> None:
    with ProcessPoolExecutor(2) as pool:
        loads = {n: [pool.submit(at_load, n, v) for v in LOADS] for n in BODIES}
        checks = [pool.submit(scaling, "tube", v) for v in (0.7, 0.9)]
        checks.append(pool.submit(scaling, "plate", 0.7))
        others = [pool.submit(exponents, rate) for rate in RATES]
        found = {"times": [float(f"{t:.7g}") for t in grid()[1:]]}
        found |= {name: [job.result() for job in jobs] for name, jobs in loads.items()}
        found["scaling"] = [job.result() for job in checks]
        found["exponents"] = [row for job in others for row in job.result()]
    save(found)
    print(f"wrote {TARGET.name}")


if __name__ == "__main__":
    {"casts": between_casts, "check": check}.get(sys.argv[-1], main)()
