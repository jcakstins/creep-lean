"""A layered section cycled with a tensile dwell: the solvers against the proved statements
F, H and K of `CyclicDwell.lean`."""

import numpy as np
import pytest

from part5 import cyclic

N = 9.0
Q = 22.0 ** (1 / N)  # creep strength ratio of a slice that creeps 22 times more slowly


def graded_section(follow_up: float) -> cyclic.Section:
    yields = np.array([1.0, 1.3, 1.7, 2.1, 2.5, 2.9])
    fractions = np.array([0.95, 0.01, 0.01, 0.01, 0.01, 0.01])
    strength = 1 + (Q - 1) * (yields - 1) / 1.9
    return cyclic.Section(fractions, yields, strength**N, N, follow_up)


@pytest.mark.parametrize("follow_up", [1.0, 3.0, 8.0])
def test_creep_strain_of_a_slice_in_a_dwell_with_follow_up(follow_up: float) -> None:
    section = graded_section(follow_up)
    section.ramp(4.0 * (1 + (follow_up - 1) * 0.5))
    start, end, creep = section.dwell(2.0)
    phi = section.fractions
    drop = float(phi @ (start - end))
    # F1: follow-up strain of the section plus the slice's own elastic drop
    assert creep == pytest.approx((follow_up - 1) * drop + (start - end), abs=1e-12)
    # F2: the mean creep strain obeys the single-point relation
    assert float(phi @ creep) == pytest.approx(follow_up * drop, rel=1e-9)
    # F4 and F5: bounds that need no creep law
    assert np.all(creep <= (follow_up - 1) * float(phi @ start) + start + 1e-12)
    assert np.all(creep - float(phi @ creep) <= start + 1e-12)


def test_a_slow_slice_gains_stress_in_a_dwell_with_follow_up() -> None:
    section = cyclic.Section([0.5, 0.5], [1.0, 3.0], [1.0, 1e6], N, follow_up=3.0)
    section.ramp(2.0)
    start, end, _ = section.dwell(1.0)
    assert end[0] < start[0]
    assert end[1] > start[1]  # F8: it creeps at less than (1 - 1/Z) of the mean rate


@pytest.mark.parametrize("dwell", [0.01, 1.0, 1e3])
def test_layer_against_bulk_in_a_strain_controlled_dwell(dwell: float) -> None:
    bulk = 1.0 - cyclic.relax(1.0, dwell, 1.0, N)
    more = Q * 1.02 - cyclic.relax(Q * 1.02, dwell, 22.0, N)
    less = 0.98 - cyclic.relax(0.98, dwell, 22.0, N)
    assert more >= bulk  # H1a: it starts above k^(1/n) times the bulk
    assert less <= bulk  # H2: it starts no higher than the bulk


@pytest.mark.parametrize("factor", [1.5, 2.5])
@pytest.mark.parametrize("dwell", [0.1, 10.0, 1e4])
def test_a_slice_harder_by_one_factor_follows_the_scaled_curve(factor: float, dwell: float) -> None:
    hard = factor * 1.0 - cyclic.relax(factor, dwell, factor**N, N)
    bulk_scaled = 1.0 - cyclic.relax(1.0, dwell / factor, 1.0, N)
    bulk = 1.0 - cyclic.relax(1.0, dwell, 1.0, N)
    assert hard == pytest.approx(factor * bulk_scaled)  # H3
    assert bulk <= hard <= factor * bulk  # H3a


def test_the_crossover_time_is_where_the_creep_rates_meet() -> None:
    start, k = 1.2, 22.0
    time = cyclic.rate_crossover_time(start, 1.0, k, N)
    assert time > 0
    layer = cyclic.relax(start, time, k, N)
    bulk = cyclic.relax(1.0, time, 1.0, N)
    assert layer**N / k == pytest.approx(bulk**N)
    assert cyclic.rate_crossover_time(Q * 1.01, 1.0, k, N) < 0


def test_the_start_of_dwell_stress_tends_to_the_steady_value() -> None:
    yields = np.array([1.0, 1.4, 1.6, 2.0, 2.4])
    history = cyclic.cycle_slices(yields, yields**N, 3.0, 5.0, 4000, N)
    # K1: a slice with a yield stress up to half the range restarts at yield. K3: a harder
    # one falls to the range less its yield stress.
    assert history.start[-1] == pytest.approx(cyclic.steady_start(yields, 3.0), abs=2e-3)
    assert np.all(np.diff(history.start[1:], axis=0) <= 1e-12)  # it does not rise
    # K5: in the steady cycle of a harder slice the compressive plastic strain is the creep
    hard = yields > 1.5
    assert history.plastic_compression[-1][hard] == pytest.approx(history.creep[-1][hard], abs=1e-9)
    assert np.all(history.plastic_tension[-1][hard] == 0.0)


def test_a_slice_that_never_yields_in_compression_pays_its_creep_strain_once() -> None:
    history = cyclic.cycle_slices([3.5], [1.0], 3.0, 50.0, 2000, N)
    assert np.all(history.plastic_compression == 0.0)
    assert history.creep.sum() <= history.start[0, 0]  # K4
    assert history.creep.sum() == pytest.approx(
        history.start[0, 0] - history.start[-1, 0], abs=1e-3
    )


def test_the_cycle_of_the_section_agrees_with_the_slice_map_under_strain_control() -> None:
    section = graded_section(1.0)
    for _ in range(20):
        section.ramp(3.0)
        start, _, creep = section.dwell(2.0)
        section.ramp(0.0)
    slices = cyclic.cycle_slices(section.yield_stress, section.creep_factor, 3.0, 2.0, 20, N)
    assert start == pytest.approx(slices.start[-1], abs=1e-7)
    assert creep == pytest.approx(slices.creep[-1], abs=1e-7)
