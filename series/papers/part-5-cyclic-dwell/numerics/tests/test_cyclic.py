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


def plastic_path(strain: np.ndarray, start: float, yield_stress: float) -> tuple[float, float]:
    """Stress and change of plastic strain of a perfectly plastic slice of modulus one, followed
    along `strain` in small steps."""
    stress, plastic = start, 0.0
    for increment in np.diff(strain):
        trial = stress + increment
        excess = np.sign(trial) * max(abs(trial) - yield_stress, 0.0)
        stress, plastic = trial - excess, plastic + excess
    return stress, plastic


@pytest.mark.parametrize("yield_stress", [0.8, 1.4, 1.6, 2.2, 3.5])
@pytest.mark.parametrize("drop", [0.0, 0.3, 0.7])
def test_unloading_and_reloading_of_a_perfectly_plastic_slice(
    yield_stress: float, drop: float
) -> None:
    stress_range, start = 3.0, min(yield_stress, 3.0)
    down = np.linspace(stress_range, 0.0, 4001)
    low, _ = plastic_path(down, start - drop, yield_stress)
    top, _ = plastic_path(down[::-1], low, yield_stress)
    # K0b, K1 and K2: the path in small steps ends where the map says
    if 2 * yield_stress <= stress_range:
        assert top == pytest.approx(yield_stress)
    else:
        assert top == pytest.approx(max(start - drop, stress_range - yield_stress))


def test_creep_strain_is_undone_in_compression_in_the_steady_cycle() -> None:
    yield_stress, stress_range, drop = 2.0, 3.0, 0.4
    down = np.linspace(stress_range, 0.0, 4001)
    low, compression = plastic_path(down, stress_range - yield_stress - drop, yield_stress)
    top, tension = plastic_path(down[::-1], low, yield_stress)
    assert (low, top) == pytest.approx((-yield_stress, stress_range - yield_stress))  # K5a
    assert compression == pytest.approx(-drop)
    assert tension == 0.0


@pytest.mark.parametrize("follow_up", [1.0, 3.0])
def test_a_homogeneous_section_is_the_single_point_dwell(follow_up: float) -> None:
    section = cyclic.Section([0.2, 0.8], [1.0, 1.0], [1.0, 1.0], N, follow_up)
    section.ramp(1.0)
    start, end, creep = section.dwell(5.0)
    expected = (start[0] ** (1 - N) + (N - 1) * 5.0 / follow_up) ** (1 / (1 - N))
    assert end == pytest.approx(np.full(2, expected), rel=1e-6)  # F0a
    assert creep == pytest.approx(follow_up * (start - end), rel=1e-6)


def test_the_creep_strain_crosses_after_the_creep_rate() -> None:
    start, k = 1.2, 22.0

    def ahead(time: float) -> float:
        layer = start - cyclic.relax(start, time, k, N)
        return float(layer - (1.0 - cyclic.relax(1.0, time, 1.0, N)))

    crossing = cyclic.rate_crossover_time(start, 1.0, k, N)
    assert all(ahead(time) < 0 for time in np.linspace(0.01, 1.0, 50) * crossing)  # H4b
    assert ahead(1e12 * crossing) > 0  # H4c


@pytest.mark.parametrize("dwell", [0.01, 1.0, 1e3])
def test_where_the_layer_is_ahead_of_the_bulk_in_the_steady_cycle(dwell: float) -> None:
    yields = np.linspace(1.0, 4.0, 61)
    for stress_range in np.linspace(0.5, 7.0, 27):
        layer = cyclic.steady_creep(yields, 22.0, stress_range, dwell, N)
        bulk = cyclic.steady_creep(1.0, 1.0, stress_range, dwell, N)
        behind = (stress_range <= 2) | (yields >= stress_range - 1)
        ahead = (stress_range >= 2) & (yields >= Q) & (yields <= stress_range - Q)
        assert np.all(layer[behind] <= bulk + 1e-12)  # K6
        assert np.all(layer[ahead] >= bulk - 1e-12)
        # K3d: no slice starts above half the range
        assert np.all(cyclic.steady_start(yields, stress_range) <= stress_range / 2)
