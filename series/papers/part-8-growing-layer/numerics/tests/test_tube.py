"""What the model of the boiler tube is made of. Its runs take hours and are not repeated here."""

import numpy as np
import pytest

from part7.carburised import (
    BULK_DUCTILITY,
    BULK_MODULUS,
    BULK_YIELD,
    LAYER,
    LAYER_DUCTILITY,
    LAYER_MODULUS,
    LAYER_YIELD,
    STRESS,
)
from part7.regions import in_layer
from part8.growing import Growing, Path
from part8.layer import Course
from part8.tube import Tube, model

OUTER_RADIUS = 25.4  # mm
FORMED = 2000.0  # hours, after ten hours of loading


@pytest.fixture(scope="module")
def tube() -> Tube:
    return Tube(Course(FORMED, begins=10.0))


@pytest.fixture(scope="module")
def question(tube) -> Growing:
    return tube.question(np.array([0.0, 10.0, 500.0, 2500.0, 5000.0]), np.array([0, 1, 1, 1, 1]))


def test_the_depth_of_a_point_is_measured_from_the_outer_surface(tube):
    below, points = tube.below, tube.finished.points
    x, y, z = points[np.isfinite(below)].T
    away = z > 45  # clear of the branch, whose radius is 19 mm
    assert away.sum() > 100
    depth = OUTER_RADIUS - np.hypot(x, y)[away]
    np.testing.assert_allclose(below[np.isfinite(below)][away], depth, atol=0.01 * LAYER)
    np.testing.assert_array_equal(np.isfinite(below), in_layer(model()))


def test_the_tube_begins_as_one_metal_and_ends_with_the_finished_layer(tube, question):
    layer, first, last = in_layer(model()), question.bodies[0], question.bodies[-1]
    whole = tube.finished.at_points(tube.finished.modulus) * LAYER_MODULUS
    np.testing.assert_allclose(first.ratio * whole, BULK_MODULUS)
    np.testing.assert_allclose(last.ratio * whole, np.where(layer, LAYER_MODULUS, BULK_MODULUS))
    np.testing.assert_allclose(question.metals[0].least * STRESS, BULK_YIELD)
    np.testing.assert_allclose(
        question.metals[-1].least * STRESS, np.where(layer, LAYER_YIELD, BULK_YIELD)
    )


def test_the_harm_is_a_mean_over_the_layer_at_the_flank(tube, question):
    """One unit of creep everywhere does the damage of one over the ductility."""
    layer = in_layer(model())
    for harm, ductility in (
        (question.harm[0], BULK_DUCTILITY),
        (question.harm[-1], LAYER_DUCTILITY),
    ):
        assert float(question.weight @ harm) == pytest.approx(tube.strain / ductility)
        assert not harm[~layer].any()


def test_the_stress_at_the_flank_is_that_of_von_mises_in_mpa(tube, question):
    stress = np.zeros((1, len(question.weight), 6))
    stress[..., 0], stress[..., 3] = 0.5, 0.2 * np.sqrt(2)  # a tension and a shear, over 200 MPa
    found = tube.stress_at_flank(Path(stress, stress[:0], stress[:0]))
    assert found == pytest.approx([100 * np.sqrt(1 + 3 * 0.4**2)])
