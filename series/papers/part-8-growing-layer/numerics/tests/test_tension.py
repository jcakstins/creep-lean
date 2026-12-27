"""The theorems for a layer in tension (`lean/Part8/Layer.lean`) against runs of a straight wall
whose layer forms on a random course."""

import numpy as np
import pytest

from part7.carburised import (
    BULK_MODULUS,
    LAYER_DUCTILITY,
    STRESS,
    homogeneous_rate,
)
from part8.bars import Bars
from part8.growing import Path
from part8.layer import ALL, Course, hours_of
from part8.wall import Strip

LIFE = 250000.0
TENSION = 125.0
ROUNDING = 1e-9


def gained(strip: Strip, path: Path) -> np.ndarray:
    """The strain that the section gains at each time, from the metal farthest from the layer."""
    stress = STRESS * path.stress[:, -1, 0]
    return strip.creep(path, -1) + (stress - stress[0]) / BULK_MODULUS


@pytest.fixture(params=range(5))
def course(request) -> Course:
    rng = np.random.default_rng(request.param)
    return Course(LIFE ** rng.uniform(0.5, 1.2), front=rng.uniform(0.01, 0.3))


def test_a_layer_of_one_stress_stays_between_its_two_limits_and_lags_behind(course):
    """W10 to W13. The layer is one slice, so it has one stress, as in the theorems."""
    strip = Strip(course, TENSION, slices=(1, 6))
    hours = hours_of(course, LIFE)
    question = strip.question(hours, strip.face())
    path = question.forward()
    stress, crept, strain = STRESS * path.stress[:, 0, 0], strip.creep(path), gained(strip, path)
    steady = Bars(TENSION, 0.25 / 3, 1.0).steady
    assert np.all(stress >= TENSION * (1 - ROUNDING))
    assert np.all(stress <= steady * (1 + ROUNDING))
    lag = strain - crept
    most = (steady - TENSION) / BULK_MODULUS
    modulus = np.array([strip.course.state(strip.below, hour).modulus[0] for hour in hours])
    assert np.all(lag >= (stress - TENSION) / modulus - ROUNDING)
    assert np.all(lag <= most + ROUNDING)
    assert np.all(strain <= hours * homogeneous_rate(TENSION) + ROUNDING)
    assert question.value(path) <= strain[-1] / LAYER_DUCTILITY + ROUNDING


def test_a_layer_that_was_there_before_the_load_creeps_no_more_than_the_plain_metal():
    """W26."""
    course = Course(0.0)
    strip, hours = Strip(course, TENSION, slices=(1, 6)), hours_of(course, 100 * LIFE)
    path = strip.question(hours, strip.face()).forward()
    crept, strain = strip.creep(path), gained(strip, path)
    assert np.all(np.diff(path.stress[:, 0, 0]) >= -ROUNDING)
    assert np.all(crept <= strain + ROUNDING)
    assert np.all(strain <= hours * homogeneous_rate(TENSION) * (1 + ROUNDING))


def test_no_layer_creeps_more_than_the_fastest_metal_would_without_it(course):
    """W24: at each time the metal and the layer creep at any rate of their bands, whose fastest is
    twice the usual one of the metal. The layer may creep faster than the metal beside it."""
    strip = Strip(course, TENSION, slices=(1, 6), scatter=(2.0, 44.0))
    hours, rng = hours_of(course, LIFE), np.random.default_rng(7)
    question = strip.question(hours, strip.face())
    layer, metal = (
        np.array([flow.band.factor[at] for flow in question.flows])[:, None] for at in (0, -1)
    )
    for _ in range(5):
        by_layer, by_metal = (f ** rng.uniform(-1, 1, f.shape) for f in (layer, metal))
        path = question.forward(np.where(strip.in_layer, by_layer, by_metal))
        assert np.all(strip.creep(path) <= 2 * hours * homogeneous_rate(TENSION) + ROUNDING)


def test_the_face_of_a_layer_that_grows_inwards_creeps_least(course):
    """W16: one modulus, and a creep law of its own at each depth."""
    grown = Course(course.formed, front=course.front, changed=ALL - {"modulus", "yield stress"})
    strip, hours = Strip(grown, TENSION), hours_of(grown, LIFE)
    path = strip.question(hours, strip.face()).forward()
    crept = np.array([strip.creep(path, k) for k in range(len(strip.below))])
    stress = STRESS * path.stress[..., 0]
    assert np.all(crept[0] <= crept + ROUNDING)
    assert np.all(stress >= 0)
    assert np.all(stress[:, 0] >= TENSION * (1 - ROUNDING))
    assert np.all(stress[:, -1] <= TENSION * (1 + ROUNDING))
    assert np.all(crept[0] <= gained(strip, path) + ROUNDING)
    assert np.all(gained(strip, path) <= hours * homogeneous_rate(TENSION) + ROUNDING)
