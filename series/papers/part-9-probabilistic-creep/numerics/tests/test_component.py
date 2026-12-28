"""The component model against closed forms and against analyses of single casts."""

import numpy as np
import pytest

from part7.calculix import Law, Model, read_blocks
from part7.materials import Band
from part7.one_run import on_section
from part7.solid import DEVIATOR, Solid, plate_with_hole
from part7.structure import bars, tube
from part9 import cases, steel
from part9.component import PointDamage, damage_history, equivalent_stress, metal

N, M = 9.0, 7.0
LIFE = 2.0
"""The life in a test at the stress 1."""


def life(stress):
    return LIFE * stress**-M


def test_held_bar():
    """A bar that a stiff partner holds at a fixed length: `1 / s**(n - 1)` grows evenly, and the
    damage has a closed form."""
    times = np.concatenate([[0], np.geomspace(1e-6, 1e2, 800)])
    stiff = bars(np.array([1e-9, 1.0]))
    one = on_section(
        stiff,
        np.zeros((len(times), 1)),
        metal(N, 1, 1),
        times,
        mismatch=np.tile([-1.0, 0.0], (len(times), 1)),
    )
    stress = equivalent_stress(one)[:, 0]
    exact = (1 + (N - 1) * times) ** (-1 / (N - 1))
    assert stress == pytest.approx(exact, rel=1e-6)
    damage = damage_history(times, stress, life)
    rest = (N - 1 - M) / (N - 1)
    closed = ((1 + (N - 1) * times[1:]) ** rest - 1) / (LIFE * (N - 1) * rest)
    assert damage == pytest.approx(closed, rel=1e-4)


def test_scaling_of_one_analysis():
    """Ten casts, each with an analysis of its own, against the scaling (`damage_of_cast`)."""
    radius = np.linspace(1.05, 1.95, 10)
    times = np.concatenate([[0], np.geomspace(1e-6, 1, 600)])
    load = np.tile([0.4], (len(times), 1))
    one = on_section(tube(radius, np.full(10, 0.1)), load, metal(N, 1, 1), times)
    stress = equivalent_stress(one)
    rng = np.random.default_rng(3)
    for k, y in np.exp(rng.normal(0, 0.8, (10, 2))):
        own = equivalent_stress(one, speed=y / k)
        for point in (0, 9):
            reference = PointDamage(times[1:], damage_history(times, stress[:, point], life))
            damage = damage_history(times, own[:, point], life) / k
            time = 0.02
            assert reference.cast(time, k, y) == pytest.approx(
                PointDamage(times[1:], damage).at(time), rel=1e-3
            )


def test_redistribution_time_by_hand():
    """At 120 MPa the steel creeps 1.59e-6 per hour, and the elastic strain is 8e-4. The plate is
    three hole radii wide on each side, so two thirds of it carry the load at the hole."""
    assert cases.redistribution_time(120.0) == pytest.approx(503, rel=5e-3)
    assert cases.CASES["plate with a hole"].reference_stress() == pytest.approx(105)
    assert cases.CASES["tube wall"].reference_stress() == pytest.approx(93.7, rel=1e-3)
    assert cases.CASES["held bar"].reference_stress(0.5) == pytest.approx(100)


def test_scatter_at_another_load():
    """The damage of casts in a tube at two pressures, at the same time over the redistribution
    time, differs by one factor (`same_scatter`)."""
    component, casts = cases.CASES["tube wall"], np.exp([[0, 0], [1, -0.4], [-1.2, 0.3], [0, 1]])
    for relative in (0.05, 2.0):
        found = []
        for level in (0.6, 1.3):
            unit = component.redistribution_time(level)
            point = component.case(240, 20 * unit, 5, level=level).damage()
            found.append(point.cast(relative * unit, *casts.T))
        ratio = found[1] / found[0]
        assert ratio == pytest.approx(np.full(4, ratio[0]), rel=1e-3)


def test_weights_of_a_power_of_time():
    times = np.geomspace(1, 100, 50)
    point = PointDamage(times, 0.1 * times**0.3)
    assert point.mean_rate_falls
    assert point.weight_of_life(np.array([0.5, 7.0])) == pytest.approx([1, 0.3])
    assert point.cast(5.0, 2.0, 1.5) == pytest.approx(0.1 * (0.75 * 5) ** 0.3 / 1.5)
    assert not PointDamage(times, times**1.2).mean_rate_falls


def test_a_time_after_the_analysis_is_refused():
    point = PointDamage(np.array([1.0, 2.0]), np.array([0.1, 0.2]))
    with pytest.raises(ValueError, match="ends at 2"):
        point.at(2.1)


def test_damage_history_by_hand():
    """The life in a test is one over the stress here. The damage rate falls evenly from 3 to 1 in
    the first step, then stays at 1, then falls as 1 / t from the time 5 to the time 10."""
    history = damage_history(
        np.array([0.0, 2, 5, 10]), np.array([3.0, 1, 1, 0.5]), lambda stress: 1 / stress
    )
    np.testing.assert_allclose(history, [4, 7, 7 + 5 * np.log(2)])


def deck(solid, load) -> str:
    """The input file of CalculiX for this mesh, held on its planes of symmetry."""
    held = np.setdiff1d(np.arange(solid.nodes.size), solid.free)
    lines = ["*NODE, NSET=ALL"]
    lines += [f"{i + 1}, " + ", ".join(f"{x:.12g}" for x in at) for i, at in enumerate(solid.nodes)]
    lines.append("*ELEMENT, TYPE=C3D10, ELSET=ALL")
    lines += [f"{i + 1}, " + ", ".join(map(str, cell + 1)) for i, cell in enumerate(solid.cells)]
    lines += ["*BOUNDARY", *(f"{i // 3 + 1}, {i % 3 + 1}" for i in held)]
    lines += ["*MATERIAL, NAME=STEEL", "*ELASTIC", f"{cases.MODULUS}, 0.3"]
    lines += ["*SOLID SECTION, ELSET=ALL, MATERIAL=STEEL", "*STEP", "*STATIC", "*CLOAD"]
    pairs = zip(solid.free, load, strict=True)
    lines += [f"{i // 3 + 1}, {i % 3 + 1}, {force:.12g}" for i, force in pairs if force]
    return "\n".join([*lines, "*END STEP"])


def test_every_cast_in_calculix():
    """One model with a plate for each of the 18 casts. All plates follow the same clock, and each
    creeps with the constant of its own cast, so CalculiX knows nothing of the scaling. The model
    reads the damage of every cast from the analysis of the reference metal (`damage_of_cast`)."""
    life, speed = steel.cast_factors()
    component, casts = cases.CASES["plate with a hole"], np.column_stack([life, life * speed])
    plate, unit_load = cases.curved_plate(3, 2)
    size, number = len(plate.nodes), len(casts)
    several = Solid(
        np.concatenate([plate.nodes + np.array([20.0 * i, 0, 0]) for i in range(number)]),
        np.concatenate([plate.cells + size * i for i in range(number)]),
        np.concatenate([plate.free + plate.nodes.size * i for i in range(number)]),
    )
    load = np.tile(component.load * unit_load, number)
    model = Model(tuple(read_blocks(deck(several, load))))
    unit, shown = component.redistribution_time(), np.array([0.1, 1.0])
    law = Law(Band(steel.RATE_EXPONENT, 1.0), steel.mean_rate(100.0) / 100, 100.0)
    # in the fastest cast a step lasts at most 0.4 redistribution times, or CalculiX diverges
    early, late = np.geomspace(2e-5, 0.3, 44), np.arange(0.35, 1, 0.07)
    grid = unit * np.unique(np.concatenate([[0], early, late, shown]))
    case = component.case(400, 20 * unit, 3, 2)

    def in_calculix(parts: int) -> np.ndarray:
        run = model.creep_run(law, np.repeat(speed, len(plate.cells)), grid, parts)
        strains = zip(run.displacements, run.creep, strict=True)
        stress = cases.MODULUS * np.array([several.stress(*pair) for pair in strains])
        size = np.sqrt(1.5) * np.linalg.norm(stress @ DEVIATOR, axis=-1)
        points = size.reshape(len(grid), number, -1)[:, :, case.point]
        own = [damage_history(grid, point, steel.mean_life) for point in points.T]
        return (np.array(own) / life[:, None])[:, np.searchsorted(grid, shown * unit) - 1]

    # the error of backward Euler halves with the step, so this removes it
    found = 2 * in_calculix(2) - in_calculix(1)
    for time, damage in zip(shown * unit, found.T, strict=True):
        ours = case.damage().cast(time, *casts.T)
        assert ours == pytest.approx(damage, rel=1e-3)
        assert np.std(np.log(ours)) == pytest.approx(np.std(np.log(damage)), rel=1e-3)


def test_the_plate_carries_its_load_and_its_mesh_converges():
    """A quarter of the plate has the area 9 - pi / 4 and carries the tension on the width 3, both
    times the thickness 0.4. With twice the elements in each direction the highest elastic stress
    changes less than a third as much as with linear elements."""
    peaks = {}
    for around, across in ((8, 5), (16, 10)):
        for kind, (solid, unit) in {
            "linear": plate_with_hole(around, across),
            "quadratic": cases.curved_plate(around, across),
        }.items():
            assert unit.sum() == pytest.approx(3 * 0.4)
            stress = solid.stress(solid.displacements(unit)) @ DEVIATOR
            peaks[kind, around] = np.sqrt(1.5) * np.linalg.norm(stress, axis=-1).max()
    assert solid.volume.sum() == pytest.approx((9 - np.pi / 4) * 0.4, rel=1e-6)
    change = {kind: peaks[kind, 16] / peaks[kind, 8] - 1 for kind in ("linear", "quadratic")}
    assert 0 < change["quadratic"] < change["linear"] / 3
