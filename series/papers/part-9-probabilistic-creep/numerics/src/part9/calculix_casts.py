"""Every cast of the plate with a hole in one model of CalculiX, the open finite element program.

The model holds a plate for each cast. Each plate has the creep constant of its cast, and all plates
follow the same increments of time. A model with a single cast would not show how the damage goes
with the cast, because the unit of its time could take up the creep constant."""

from __future__ import annotations

import numpy as np

from part7.calculix import Law, Model, read_blocks
from part7.materials import Band
from part7.solid import DEVIATOR, Solid

from . import steel
from .cases import MODULUS, curved_plate
from .component import damage_history

FIRST, GROWTH, LONGEST = 1e-6, 1.4, 0.6
"""The first increment, the ratio of one to the one before it, and the longest, over the
redistribution time of the fastest cast. With longer increments CalculiX diverges."""
APART = 20.0
"""The distance between two plates, in radii of the hole. They share no node."""


def input_file(solid: Solid, load: np.ndarray) -> str:
    """The input file of CalculiX for this mesh, held on its planes of symmetry."""
    held = np.setdiff1d(np.arange(solid.nodes.size), solid.free)
    lines = ["*NODE, NSET=ALL"]
    lines += [f"{i + 1}, " + ", ".join(f"{x:.12g}" for x in at) for i, at in enumerate(solid.nodes)]
    lines.append("*ELEMENT, TYPE=C3D10, ELSET=ALL")
    lines += [f"{i + 1}, " + ", ".join(map(str, cell + 1)) for i, cell in enumerate(solid.cells)]
    lines += ["*BOUNDARY", *(f"{i // 3 + 1}, {i % 3 + 1}" for i in held)]
    lines += ["*MATERIAL, NAME=STEEL", "*ELASTIC", f"{MODULUS}, 0.3"]
    lines += ["*SOLID SECTION, ELSET=ALL, MATERIAL=STEEL", "*STEP", "*STATIC", "*CLOAD"]
    pairs = zip(solid.free, load, strict=True)
    lines += [f"{i // 3 + 1}, {i % 3 + 1}, {force:.12g}" for i, force in pairs if force]
    return "\n".join([*lines, "*END STEP"])


def increments(shown: np.ndarray, fastest: float) -> np.ndarray:
    """The times from zero to the last of those shown, with all of them among it. Times are over the
    redistribution time, and the fastest cast creeps `fastest` times as fast as the reference."""
    times = [0.0, FIRST / fastest]
    while times[-1] < shown[-1]:
        times.append(times[-1] + min((GROWTH - 1) * times[-1], LONGEST / fastest))
    return np.unique(np.concatenate([np.array(times)[np.array(times) < shown[-1]], shown]))


def damage_of_each(
    casts: np.ndarray,
    stress: float,
    point: int,
    times: np.ndarray,
    mesh: tuple[int, int],
    parts: int,
) -> np.ndarray:
    """The damage of every cast at an integration point of its plate, at each of the `times` in h
    after the first. The plates are under this tension in MPa. A cast has the ratios of the life and
    of the ductility to those of the reference metal.

    CalculiX goes from each time to the next in this many `parts`."""
    plate, unit = curved_plate(*mesh)
    nodes, number = len(plate.nodes), len(casts)
    several = Solid(
        np.concatenate([plate.nodes + np.array([APART * i, 0, 0]) for i in range(number)]),
        np.concatenate([plate.cells + nodes * i for i in range(number)]),
        np.concatenate([plate.free + 3 * nodes * i for i in range(number)]),
    )
    model = Model(tuple(read_blocks(input_file(several, np.tile(stress * unit, number)))))
    law = Law(Band(steel.RATE_EXPONENT, 1.0), steel.mean_rate(stress) / 100, stress)
    life, ductility = casts.T
    run = model.creep_run(law, np.repeat(ductility / life, len(plate.cells)), times, parts)
    states = zip(run.displacements, run.creep, strict=True)
    active = np.array([several.stress(*state) for state in states]) @ DEVIATOR
    size = MODULUS * np.sqrt(1.5) * np.linalg.norm(active, axis=-1)
    histories = size.reshape(len(times), number, -1)[:, :, point].T
    damage = [damage_history(times, history, steel.mean_life) for history in histories]
    return np.array(damage) / life[:, None]


def without_step_error(one: np.ndarray, two: np.ndarray) -> np.ndarray:
    """The damage from the runs with one part and with two. The error of backward Euler halves with
    the length of the increments, so this removes it."""
    return 2 * two - one
