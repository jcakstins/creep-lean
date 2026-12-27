"""The limit of a thin layer, against the wall and against hand calculation."""

import numpy as np
import pytest

from part7.carburised import (
    BULK_MODULUS,
    EXPONENT,
    LAYER_MODULUS,
    LAYER_SLOWER,
    homogeneous_rate,
)
from part8 import thin
from part8.layer import ALL, Course, hours_of
from part8.wall import Strip

LIFE = 250000.0


@pytest.mark.parametrize("start", [1.0, thin.STIFFER], ids=["under load", "before the load"])
def test_the_layer_first_creeps_at_the_rate_of_its_first_stress(start):
    crept = np.array([1e-6])
    assert thin.creep(crept, start) / crept == pytest.approx(
        start**EXPONENT / LAYER_SLOWER, rel=1e-4
    )


def test_in_the_end_the_two_layers_differ_by_the_difference_of_two_elastic_strains():
    crept = np.array([200.0])
    apart = thin.creep(crept, thin.STIFFER) - thin.creep(crept, 1.0)
    assert apart == pytest.approx(1 - BULK_MODULUS / LAYER_MODULUS, rel=1e-6)
    assert thin.stress(crept, 1.0) == pytest.approx(thin.steady_stress(), rel=1e-6)


@pytest.mark.parametrize(
    ("formed", "start"), [(0.0, thin.STIFFER), (10.0, 1.0)], ids=["before the load", "under load"]
)
def test_a_wall_with_a_very_thin_layer_follows_the_limit(formed, start):
    tension = 110.0
    course = Course(formed, depth=0.001, changed=ALL - {"yield stress"}, front=1e-5)
    strip = Strip(course, tension, slices=(4, 8))
    hours = hours_of(course, LIFE, 40, 60)
    found = strip.creep(strip.question(hours, strip.face()).forward())[-1]
    elastic = tension / BULK_MODULUS
    crept = homogeneous_rate(tension) * LIFE / elastic
    assert found == pytest.approx(elastic * thin.creep(np.array([crept]), start)[0], rel=0.01)
