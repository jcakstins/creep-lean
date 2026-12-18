import numpy as np
import pytest

from creep_numerics import (
    CreepLaw,
    Ductility,
    Material,
    Segment,
    SeriesBar,
    simulate_dwell,
    type_316h,
)

MODULUS = 160e3
CREEPING = Material(MODULUS, type_316h.creep_law(550), type_316h.ductility())
ELASTIC = Material.elastic(MODULUS)


def test_follow_up_of_a_stepped_bar_by_hand():
    # A 10 mm gauge of 1 mm² in series with 40 mm of 2 mm², same modulus. Compliances are in
    # the ratio 10/1 : 40/2 = 10 : 20, so the gauge sees (10 + 20)/10 = 3 and the shank 1.5.
    bar = SeriesBar(Segment(10.0, 1.0, CREEPING), Segment(40.0, 2.0, ELASTIC))
    assert bar.follow_up(0) == pytest.approx(3.0)
    assert bar.follow_up(1) == pytest.approx(1.5)


def test_a_uniform_bar_has_no_follow_up():
    assert SeriesBar(Segment(25.0, 4.0, CREEPING)).follow_up() == pytest.approx(1.0)


def test_a_softer_neighbour_gives_more_follow_up():
    soft = Material.elastic(MODULUS / 2)
    # the same shank at half the modulus stores twice the stretch: 1 + 2 * 20/10
    bar = SeriesBar(Segment(10.0, 1.0, CREEPING), Segment(40.0, 2.0, soft))
    assert bar.follow_up(0) == pytest.approx(5.0)


def test_bar_with_an_elastic_shank_is_the_dwell_model_with_its_follow_up_factor():
    # Two routes to the same answer. The bar solves equilibrium and compatibility of the two
    # segments. The dwell model solves the relaxation equation with a follow-up factor.
    bar = SeriesBar(Segment(10.0, 1.0, CREEPING), Segment(40.0, 2.0, ELASTIC))
    gauge, shank = bar.simulate_dwell(start_stress=300.0, hours=1500.0)
    point = simulate_dwell(CREEPING, start_stress=300.0, hours=1500.0, follow_up=bar.follow_up())
    assert gauge.end_stress == pytest.approx(point.end_stress, rel=1e-7)
    assert gauge.total_creep_strain == pytest.approx(point.total_creep_strain, rel=1e-7)
    assert gauge.total_damage == pytest.approx(point.total_damage, rel=1e-7)
    assert shank.total_creep_strain == 0.0
    assert shank.total_damage == 0.0


def test_segments_carry_the_same_force_throughout():
    bar = SeriesBar(Segment(10.0, 1.0, CREEPING), Segment(40.0, 2.0, CREEPING))
    gauge, shank = bar.simulate_dwell(start_stress=300.0, hours=1500.0)
    assert gauge.stress[0] == pytest.approx(300.0)
    np.testing.assert_allclose(gauge.stress * 1.0, shank.stress * 2.0, rtol=1e-12)


def test_a_shank_that_creeps_relaxes_the_gauge_further():
    # Steady creep with a low stress exponent, so that the shank at half the stress creeps
    # enough to matter.
    material = Material(MODULUS, CreepLaw.norton(1e-9, 2.0), Ductility.constant(0.02))
    elastic_shank = SeriesBar(Segment(10.0, 1.0, material), Segment(40.0, 2.0, ELASTIC))
    creeping_shank = SeriesBar(Segment(10.0, 1.0, material), Segment(40.0, 2.0, material))
    held = dict(start_stress=300.0, hours=1500.0)
    assert (
        creeping_shank.simulate_dwell(**held)[0].end_stress
        < elastic_shank.simulate_dwell(**held)[0].end_stress
    )


def test_a_bar_needs_segments_and_a_tensile_start():
    with pytest.raises(ValueError, match="at least one segment"):
        SeriesBar()
    with pytest.raises(ValueError, match="must be positive"):
        SeriesBar(Segment(10.0, 1.0, CREEPING)).simulate_dwell(start_stress=0.0, hours=10.0)
