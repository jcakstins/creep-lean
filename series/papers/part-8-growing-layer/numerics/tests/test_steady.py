"""One steady state that bounds the damage for every course of the change."""

import numpy as np
import pytest

from part7.carburised import LAYER_DUCTILITY, homogeneous_rate
from part8.layer import Course, hours_of
from part8.steady import every_course
from part8.wall import Strip

LIFE = 250000.0
BANDS = (2.0, 44.0)


@pytest.mark.parametrize("straight", [True, False])
def test_no_course_of_the_change_and_no_metal_in_the_bands_passes_the_bound(straight):
    slices = (4, 8)
    strip = Strip(Course(0.0), 120.0, straight, slices=slices, scatter=BANDS)
    most = every_course(strip, LIFE, strip.face()).bound
    rng, found = np.random.default_rng(6), []
    drawn = [(LIFE ** rng.uniform(0.3, 1), LIFE * rng.uniform(0, 0.8)) for _ in range(6)]
    for formed, begins in ((300.0, 0.0), (LIFE, 0.0), *drawn):
        course = Course(formed, begins=begins)
        grown = Strip(course, 120.0, straight, slices=slices, scatter=BANDS)
        question = grown.question(hours_of(course, LIFE, 12, 10), grown.face())
        found += [question.value(question.forward()), question.worst()[0]]
    assert max(found) < most


def test_the_steady_stress_balances_the_load():
    strip = Strip(Course(0.0), 100.0, slices=(4, 8), scatter=BANDS)
    best = every_course(strip, LIFE, strip.face())
    weight = strip.section(Course(np.inf).state(strip.below, 0.0)).weight
    assert float(weight @ best.stress[:, 0]) * 200 == pytest.approx(100.0, rel=1e-9)


def test_the_bound_is_no_less_than_the_fastest_plain_metal_allows():
    """The face may stay plain metal for ever and still have the least ductility: the bound covers
    that case too."""
    strip = Strip(Course(0.0), 100.0, slices=(4, 8), scatter=BANDS)
    least = BANDS[0] * homogeneous_rate(100.0) * LIFE / LAYER_DUCTILITY
    assert every_course(strip, LIFE, strip.face()).bound > least


def test_the_bound_is_exact_for_the_mean_damage_of_a_straight_wall():
    """`steady_bar`: with the mean over the whole wall every slice is a bar under the dead load,
    and the bound is the damage of the fastest metal itself."""
    strip = Strip(Course(0.0), 120.0, slices=(4, 8), scatter=BANDS)
    fastest = BANDS[0] * homogeneous_rate(120.0) * LIFE / LAYER_DUCTILITY
    found = every_course(strip, LIFE, np.ones(len(strip.below))).bound
    assert found == pytest.approx(fastest, rel=1e-4)
    assert found >= fastest * (1 - 1e-9)
