"""The solid whose modulus grows, on a mesh of a few cubes."""

from itertools import permutations

import numpy as np
import pytest

from part7.materials import Band
from part7.one_run import Flow
from part7.solid import DEVIATOR, Solid
from part7.yielding import Metal
from part8.growing import Growing
from part8.solid import Stage

SOFT = 0.75


def blocks(count: int, *, modulus: np.ndarray | float = 1.0, poisson: float = 0.3) -> Solid:
    """A bar of cubes along x, six tetrahedra in each. One end is held along x, and one corner line
    keeps it from moving sideways and turning. `modulus` is that of each cube."""
    axes = np.eye(3)
    corners = np.array(
        [
            np.cumsum([np.zeros(3), *(axes[a] for a in order)], axis=0)
            for order in permutations(range(3))
        ]
    )
    turned = np.linalg.det(corners[:, 1:] - corners[:, :1]) < 0
    corners[turned] = corners[turned][:, [0, 1, 3, 2]]
    every = np.concatenate([corners + k * axes[0] for k in range(count)])
    nodes, cells = np.unique(every.reshape(-1, 3), axis=0, return_inverse=True)
    held = np.stack([nodes[:, 0] == 0, nodes[:, 1] == 0, nodes[:, 2] == 0], 1)
    per_cube = np.broadcast_to(modulus, count)
    return Solid(nodes, cells.reshape(-1, 4), ~held.ravel(), poisson, np.repeat(per_cube, 6))


def pull(solid: Solid, stress: float) -> np.ndarray:
    """The load of a uniform tension along x."""
    along = np.zeros((len(solid.volume), 6))
    along[:, 0] = stress
    return solid.forces(along)


@pytest.fixture
def stage() -> Stage:
    """Three cubes, of which the middle one has only three quarters of its last modulus."""
    solid = blocks(3)
    return Stage(solid, solid.at_points(np.repeat([1.0, SOFT, 1.0], 6)))


def test_the_modulus_of_the_instant_gives_the_answer_of_a_solid_with_that_modulus(stage):
    """The conjugate gradients against the factors of a solid that is written out with the modulus
    of the instant."""
    rng = np.random.default_rng(3)
    there = blocks(3, modulus=np.array([1.0, SOFT, 1.0]))
    load = rng.normal(size=stage.finished.free.sum())
    strain = 1e-3 * rng.normal(size=(len(stage.weight), 6))
    np.testing.assert_allclose(stage.loaded(load), there.stress(there.displacements(load)), 1e-7)
    np.testing.assert_allclose(stage.relax(strain), there.relax(strain), atol=1e-11)
    stress = rng.normal(size=strain.shape)
    np.testing.assert_allclose(stage.compliance(stress), there.compliance(stress), 1e-12)


def test_a_bar_stretches_by_the_stress_over_the_modulus_of_the_instant():
    """Without contraction to the side the stress is the same in all three cubes."""
    solid = blocks(3, poisson=0.0)
    stage = Stage(solid, solid.at_points(np.repeat([1.0, SOFT, 1.0], 6)))
    moved = stage.displacements(pull(stage.finished, 0.01))
    every = np.zeros(stage.finished.free.size)
    every[stage.finished.free] = moved
    at_end = every.reshape(-1, 3)[stage.finished.nodes[:, 0] == 3, 0]
    np.testing.assert_allclose(at_end, 0.01 * (2 + 1 / SOFT), rtol=1e-6)
    np.testing.assert_allclose(stage.loaded(pull(stage.finished, 0.01))[:, 0], 0.01, rtol=1e-6)


def test_no_metal_in_the_band_passes_the_bound_for_a_solid_that_yields():
    """W18: a bar of two cubes. Its upper half hardens under a load that rises, the metal below
    flows, and the creep rates are open."""
    solid = blocks(2)
    upper = solid.points[:, 1] > 0.5
    degrees = np.linspace(0, 1, 5)
    load = pull(solid, 1.0)
    load = load + 0.3 * np.abs(load).max() * np.sin(np.arange(load.size))
    limits = 1.0 + np.outer(degrees, upper)
    question = Growing(
        times=np.linspace(0, 40.0, 6),
        loads=np.outer(np.linspace(0.6, 1.0, 6), load),
        bodies=[Stage(solid, SOFT + (1 - SOFT) * degree * upper) for degree in degrees],
        flows=[Flow(Band(4.0, np.full(len(upper), 1.5), 1.0), DEVIATOR, np.sqrt(1.5))] * 5,
        harm=np.array([0.01 * (1 + degree * upper) for degree in degrees]),
        metals=[Metal(limit, limit) for limit in limits],
    )
    path = question.forward()
    assert path.plastic.any()
    trial = question.recipe(path, question.backward(path))
    rng = np.random.default_rng(4)
    found = [question.worst()[0]]
    for _ in range(5):
        multiplier = 1.5 ** rng.uniform(-1, 1, (5, len(upper)))
        found.append(question.value(question.forward(multiplier)))
    assert max(found) < trial.bound < 5 * max(found)
