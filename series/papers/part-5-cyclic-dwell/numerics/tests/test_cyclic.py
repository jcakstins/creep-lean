"""A layered section cycled with a tensile dwell: the solvers against the proved statements
F, H and K of `CyclicDwell.lean`."""

import numpy as np
import pytest
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from part5 import cyclic

N = 9.0
Q = 22.0 ** (1 / N)  # creep strength ratio of a slice that creeps 22 times more slowly


def graded_section(follow_up: float) -> cyclic.Section:
    yields = np.array([1.0, 1.3, 1.7, 2.1, 2.5, 2.9])
    fractions = np.array([0.95, 0.01, 0.01, 0.01, 0.01, 0.01])
    strength = 1 + (Q - 1) * (yields - 1) / 1.9
    return cyclic.Section(fractions, yields, strength**N, N, follow_up)


def stress_after(section: cyclic.Section, start: np.ndarray, time: float) -> np.ndarray:
    """The stresses at the end of a dwell without yielding by a second route: the stress rate of
    every slice (F6) in place of its creep strain."""

    def rate(_, stress):
        return cyclic.stress_rates(
            stress, section.fractions, section.creep_factor, section.exponent, section.follow_up
        )

    return solve_ivp(rate, (0.0, time), start, method="LSODA", rtol=1e-11, atol=1e-13).y[:, -1]


@pytest.mark.parametrize("follow_up", [1.0, 3.0, 8.0])
@pytest.mark.parametrize("strain", [2.0, 6.0])
def test_creep_strain_of_a_slice_in_a_dwell_with_follow_up(follow_up: float, strain: float) -> None:
    section = graded_section(follow_up)
    section.load(strain)
    section.load(strain - 0.5)  # below yield, where no slice yields in the dwell
    start, end, creep = section.dwell(2.0)
    phi = section.fractions
    expected = stress_after(section, start, 2.0)
    assert np.all(np.maximum(start, expected) < section.yield_stress)
    assert end == pytest.approx(expected, abs=1e-8)
    drop = float(phi @ (start - expected))
    # F1: follow-up strain of the section plus the slice's own elastic drop
    assert creep == pytest.approx((follow_up - 1) * drop + (start - expected), abs=1e-7)
    # F2: the mean creep strain obeys the single-point relation
    assert float(phi @ creep) == pytest.approx(follow_up * drop, abs=1e-7)
    # F4 and F5: bounds that need no creep law
    assert np.all(creep <= (follow_up - 1) * float(phi @ start) + start + 1e-9)
    assert np.all(creep - float(phi @ creep) <= start + 1e-9)
    # F5a: the same bound as a share of the mean creep strain
    assert np.all(creep / float(phi @ creep) - 1 <= start / (follow_up * drop) + 1e-9)


def small_steps(section: cyclic.Section, time: float, steps: int) -> tuple[np.ndarray, np.ndarray]:
    """The stresses and the creep strains at the end of a dwell by a third route: small steps, with
    the strain of the section found in each from the fixed ends and the yield stress of every
    slice."""
    phi, held = section.fractions, section.follow_up - 1.0
    creep, plastic, strain, stress = (
        section.creep,
        section.plastic,
        section.strain,
        section.stress(),
    )
    ends = strain + held * float(phi @ stress)
    for step in np.diff(time * np.linspace(0.0, 1.0, steps + 1) ** 4):
        creep = creep + step * stress**section.exponent / section.creep_factor
        trial = -plastic - creep

        def gap(e, trial=trial):
            return e + held * float(phi @ cyclic.clamp(section.yield_stress, e + trial)) - ends

        strain = brentq(gap, strain - 1.0, strain + 1.0, xtol=1e-14)
        stress = cyclic.clamp(section.yield_stress, strain + trial)
        plastic = strain - creep - stress
    return stress, creep


@pytest.mark.parametrize("follow_up", [3.0, 8.0])
def test_a_slice_at_its_yield_stress_also_yields_in_a_dwell_with_follow_up(
    follow_up: float,
) -> None:
    section, other = graded_section(follow_up), graded_section(follow_up)
    section.load(3.0)
    other.load(3.0)
    plastic, phi = section.plastic, section.fractions
    start, end, creep = section.dwell(2.0)
    stress, crept = small_steps(other, 2.0, 4000)
    assert end == pytest.approx(stress, abs=4e-4)
    assert creep == pytest.approx(crept, abs=4e-4)
    flow = section.plastic - plastic
    assert flow[0] > 0.03  # the bulk yields, because harder slices creep faster at first
    assert np.all(flow >= -1e-9)
    # F1a: F1, F2 and F5 hold for the creep strain and the plastic strain together
    drop = float(phi @ (start - end))
    inelastic = creep + flow
    assert inelastic == pytest.approx((follow_up - 1) * drop + (start - end), abs=1e-9)
    assert float(phi @ inelastic) == pytest.approx(follow_up * drop, abs=1e-9)
    assert np.all(inelastic - float(phi @ inelastic) <= start)


def test_a_slow_slice_gains_stress_in_a_dwell_with_follow_up() -> None:
    section = cyclic.Section([0.5, 0.5], [1.0, 3.0], [1.0, 1e6], N, follow_up=3.0)
    section.load(1.0)
    start, end, _ = section.dwell(1.0)
    assert end[0] < start[0]
    assert end[1] > start[1]  # F8: it creeps at less than (1 - 1/Z) of the mean rate


@pytest.mark.parametrize("follow_up", [1.0, 3.0])
def test_the_steady_start_of_dwell_stress_does_not_depend_on_the_follow_up(
    follow_up: float,
) -> None:
    yields = np.array([1.0, 1.3, 1.7, 2.0, 2.3])
    section = cyclic.Section([0.96, 0.01, 0.01, 0.01, 0.01], yields, yields**N, N, follow_up)
    for _ in range(100):
        section.load(3.0)
        start, _, _ = section.dwell(50.0)
        section.load(0.0)
    # K0c and K3e: the yield stress, or the range less the yield stress of a harder slice
    assert start == pytest.approx([1.0, 1.3, 1.3, 1.0, 0.7], abs=1e-6)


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


@pytest.mark.parametrize("dwell", [0.01, 1.0, 100.0])
def test_a_slice_that_is_stiffer_by_no_more_than_its_creep_strength_is_ahead(dwell: float) -> None:
    def creep(start: float, modulus: float, k: float) -> float:
        # time is in units of 1/(E_B A), so a slice of modulus E relaxes E times faster
        return float(start - cyclic.relax(start, modulus * dwell, k, N)) / modulus

    bulk = creep(1.0, 1.0, 1.0)
    assert creep(Q, 0.999 * Q, 22.0) >= bulk  # H1a: E_L <= k^(1/n) E_B
    assert creep(1.0, 1.3, 1.0) < bulk  # and with a stiffer slice than that it fails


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
        section.load(3.0)
        start, _, creep = section.dwell(2.0)
        section.load(0.0)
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


def hardening_start(saturated: float, stress_range: float, cycles: int, rate: float) -> float:
    """The top of the cycle with the hardening law and a creep that is too slow to matter."""
    top = cyclic.hardening_start(
        saturated, 1e30, stress_range, 1.0, cycles, N, first_yield=0.6, rate=rate, steps=4000
    )
    return float(top[0])


def test_the_hardening_law_on_first_loading_and_in_the_stable_loop() -> None:
    h, stress_range, rate = 1.5, 4.0, 2.0

    def first(plastic: float) -> float:  # back stress 0.4 h (1 - exp(-rate p)) after p
        return 0.6 * h + 0.4 * h * (1 - np.exp(-rate * plastic))

    def stable(plastic: float) -> float:  # its amplitude in a symmetric loop of width p
        return 0.6 * h + 0.4 * h * np.tanh(rate * plastic / 2)

    p = brentq(lambda p: first(p) + p - stress_range, 0.0, stress_range)
    assert hardening_start(h, stress_range, 1, rate) == pytest.approx(first(p), abs=1e-3)
    p = brentq(lambda p: 2 * stable(p) + p - stress_range, 0.0, stress_range)
    assert hardening_start(h, stress_range, 40, rate) == pytest.approx(stable(p), abs=1e-3)


def test_the_hardening_law_tends_to_perfect_plasticity_when_it_saturates_at_once() -> None:
    assert hardening_start(1.5, 4.0, 10, 100.0) == pytest.approx(1.5, abs=1e-3)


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
    section.load(1.0)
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


@pytest.mark.parametrize("stiffness", [1.0, 1.15, 1.31, 1.4])
@pytest.mark.parametrize("dwell", [1e-4, 0.1, 10.0, 1e6])
def test_where_a_stiffer_layer_is_ahead_of_the_bulk(stiffness: float, dwell: float) -> None:
    """The layer cycled with its own modulus, without the change of stresses that the paper uses."""
    yield_stress = 2.73
    behind, ahead = yield_stress / stiffness + 1.0, (yield_stress + Q) / stiffness
    for strain_range, side in ((0.999 * behind, -1), (1.001 * ahead, 1)):
        stress = 0.0
        for _ in range(3000):
            start = min(stress + stiffness * strain_range, yield_stress)
            end = float(cyclic.relax(start, stiffness * dwell, 22.0, N))
            stress = max(end - stiffness * strain_range, -yield_stress)
        bulk = 1.0 - float(cyclic.relax(1.0, dwell, 1.0, N))
        assert side * ((start - end) / stiffness - bulk) >= -1e-9
