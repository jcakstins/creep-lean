"""Part VII: the test for two runs, the two runs, and the worst allowed material."""

import itertools

import numpy as np
import pytest

from part7.materials import Band
from part7.runs import history, worst_material
from part7.structure import Structure, bars, fixed_axis_beam, section, tube

RADIUS = np.linspace(1.05, 1.95, 7)
DEPTH = np.linspace(-1, 1, 6)
SHARE = np.full(6, 1 / 6)

ONE_DISPLACEMENT = {
    "bars": bars(np.array([0.1, 0.2, 0.3, 0.4])),
    "fixed-axis beam": fixed_axis_beam(np.linspace(0, 1, 6), SHARE),
    "tube": tube(RADIUS, np.full(7, 0.15)),
}


def steady(value: np.ndarray):
    return lambda _time: value


@pytest.mark.parametrize(
    "structure", [*ONE_DISPLACEMENT.values(), section(DEPTH, SHARE)], ids=[*ONE_DISPLACEMENT, "s"]
)
def test_redistribution_is_a_projection_symmetric_in_energy(structure: Structure):
    matrix = structure.redistribution
    np.testing.assert_allclose(matrix @ matrix, matrix, atol=1e-12)
    energy = structure.weight[:, None] * matrix
    np.testing.assert_allclose(energy, energy.T, atol=1e-12)


def test_the_test_for_two_runs_agrees_with_trying_every_choice_of_directions():
    rng = np.random.default_rng(5)
    answers = []
    for trial in range(300):
        points = int(rng.integers(2, 6))
        modes = rng.normal(size=(points, int(rng.integers(1, 3))))
        if trial % 3 == 0:  # two independent groups of points, one displacement each
            modes = np.abs(modes[:, :1]) * np.eye(2)[np.arange(points) % 2]
        structure = Structure(rng.uniform(0.1, 1, points), modes)
        matrix = structure.redistribution
        signs = (np.array(s) for s in itertools.product((1.0, -1.0), repeat=points))
        expected = any(np.min(np.outer(s, s) * matrix) >= -1e-12 for s in signs)
        assert structure.two_runs_suffice() == expected
        answers.append(expected)
    assert 50 < sum(answers) < 250  # both answers occur often


@pytest.mark.parametrize(
    ("structure", "expected"),
    [
        *[pytest.param(s, True, id=name) for name, s in ONE_DISPLACEMENT.items()],
        pytest.param(section(np.array([-1.0, 1, 1, -1]), np.ones(4)), True, id="two depths"),
        pytest.param(section(np.array([-1.0, 0, 1]), np.ones(3)), False, id="three depths"),
        pytest.param(section(DEPTH, SHARE), False, id="six depths"),
    ],
)
def test_which_structures_two_runs_bound(structure: Structure, expected: bool):
    assert structure.two_runs_suffice() == expected


@pytest.mark.parametrize("name", ONE_DISPLACEMENT)
def test_two_runs_bound_materials_without_a_law_under_a_reversing_load(name: str):
    structure = ONE_DISPLACEMENT[name]
    band, rng = Band(5, 2), np.random.default_rng(7)
    full = (structure.modes.T * structure.weight) @ np.ones(len(structure.weight))
    times = np.linspace(0, 6, 31)

    def load(time: float) -> np.ndarray:
        return full * np.sin(2 * time) * 1.2

    slow = history(structure, load, band.slow, times)
    fast = history(structure, load, band.fast, times)
    for _ in range(4):
        creep = history(structure, load, band.hidden(len(structure.weight), rng), times)
        assert np.all(creep >= slow - 1e-7)
        assert np.all(creep <= fast + 1e-7)
        # B3: the stresses of the two runs, widened by the gap in creep strain, hold the stress
        stress, stress_slow, stress_fast = (c @ structure.coupling.T for c in (creep, slow, fast))
        assert np.all(stress >= stress_slow - (fast - slow) - 1e-7)
        assert np.all(stress <= stress_fast + (fast - slow) + 1e-7)


@pytest.mark.parametrize("k", [0.0, 0.25, 0.5])
def test_three_fibres_follow_the_closed_form(k: float):
    three = section(np.array([-1.0, 0, 1]), np.ones(3))
    times = np.linspace(0, 10, 21)
    rates = Band(1, 2).scaled(np.array([1, 1, k]))
    creep = history(three, steady(np.array([3.0, 0])), rates, times)
    rate = (5 + k) / 6
    extra = (1 - k) / (5 + k) * (times - (1 - np.exp(-rate * times)) / rate)
    np.testing.assert_allclose(creep[:, 0], times + extra, atol=1e-6)
    assert np.all(creep[1:, 0] > times[1:])


def test_the_search_finds_at_least_the_worst_fast_and_slow_mixture():
    structure, band = section(DEPTH, SHARE), Band(5, 1.5)
    load = np.array([1.0, 0.1])
    corners = [
        history(structure, steady(load), band.scaled(np.array(m)), np.array([0.0, 1.0]))[-1, 0]
        for m in itertools.product((1.5, 1 / 1.5), repeat=6)
    ]
    fast = history(structure, steady(load), band.fast, np.array([0.0, 1.0]))[-1, 0]
    assert max(corners) > 1.05 * fast
    assert worst_material(structure, load, band, 0, 1.0) >= max(corners) * (1 - 1e-4)
