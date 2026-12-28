"""A layered section cycled with a tensile dwell: the solvers against the proved statements
F, H and K of `lean/Part5`. The slices differ in yield stress, in creep strength and in modulus."""

import numpy as np
import pytest
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from part5 import cyclic

N = 9.0
Q = 22.0 ** (1 / N)  # creep strength ratio of a slice that creeps 22 times more slowly
BULK = cyclic.bulk(N)
STIFFNESSES = (0.8, 1.0, 1.15, 1.31, Q, 1.6)  # below, at and above the modulus and the strength


def layer(yield_stress=np.inf, stiffness=1.31, creep_factor=22.0) -> cyclic.Slices:
    return cyclic.Slices(yield_stress, stiffness, creep_factor, N)


def graded_section(follow_up: float) -> cyclic.Section:
    yields = np.array([1.0, 1.3, 1.7, 2.1, 2.5, 2.9])
    depth = (yields - 1) / 1.9
    slices = cyclic.Slices(yields, 1 + 0.31 * depth, (1 + (Q - 1) * depth) ** N, N)
    return cyclic.Section(slices, [0.75, 0.05, 0.05, 0.05, 0.05, 0.05], follow_up)


def stress_after(section: cyclic.Section, start: np.ndarray, time: float) -> np.ndarray:
    """The stresses at the end of a dwell without yielding by a second route: the stress rate of
    every slice (F6) in place of its creep strain."""

    def rate(_, stress):
        return cyclic.stress_rates(section.slices, stress, section.fractions, section.follow_up)

    return solve_ivp(rate, (0.0, time), start, method="LSODA", rtol=1e-11, atol=1e-13).y[:, -1]


@pytest.mark.parametrize("follow_up", [1.0, 3.0, 8.0])
@pytest.mark.parametrize("strain", [2.0, 6.0])
def test_creep_strain_of_a_slice_in_a_dwell_with_follow_up(follow_up: float, strain: float) -> None:
    section = graded_section(follow_up)
    section.load(strain)
    section.load(strain - 0.5)  # below yield, where no slice yields in the dwell
    start, end, creep = section.dwell(2.0)
    phi, moduli = section.fractions, section.slices.stiffness
    expected = stress_after(section, start, 2.0)
    assert np.all(np.maximum(start, expected) < section.slices.yield_stress)
    assert end == pytest.approx(expected, abs=1e-8)
    mean_modulus = float(phi @ moduli)
    drop = float(phi @ (start - expected)) / mean_modulus
    mean_creep = float((phi * moduli) @ creep) / mean_modulus
    # F1: follow-up strain of the section plus the slice's own elastic drop
    assert creep == pytest.approx((follow_up - 1) * drop + (start - expected) / moduli, abs=1e-7)
    # F2: the mean creep strain obeys the single-point relation
    assert mean_creep == pytest.approx(follow_up * drop, abs=1e-7)
    # F4 and F5: bounds that need no creep law
    most = (follow_up - 1) * float(phi @ start) / mean_modulus + start / moduli
    assert np.all(creep <= most + 1e-9)
    assert np.all(creep - mean_creep <= start / moduli + 1e-9)
    # F5a: the same bound as a share of the mean creep strain
    assert np.all(creep / mean_creep - 1 <= start / moduli / (follow_up * drop) + 1e-9)


def small_steps(section: cyclic.Section, time: float, steps: int) -> tuple[np.ndarray, np.ndarray]:
    """The stresses and the creep strains at the end of a dwell by a third route: small steps, with
    the strain of the section found in each from the fixed ends and the yield stress of every
    slice."""
    phi, slices = section.fractions, section.slices
    moduli, limit = slices.stiffness, slices.yield_stress
    compliance = (section.follow_up - 1.0) / float(phi @ moduli)
    creep, plastic, strain, stress = (
        section.creep,
        section.plastic,
        section.strain,
        section.stress(),
    )
    ends = strain + compliance * float(phi @ stress)
    for step in np.diff(time * np.linspace(0.0, 1.0, steps + 1) ** 4):
        creep = creep + step * stress**slices.exponent / slices.creep_factor
        trial = -plastic - creep

        def gap(e, trial=trial):
            return e + compliance * float(phi @ cyclic.clamp(limit, moduli * (e + trial))) - ends

        strain = brentq(gap, strain - 1.0, strain + 1.0, xtol=1e-14)
        stress = cyclic.clamp(limit, moduli * (strain + trial))
        plastic = strain - creep - stress / moduli
    return stress, creep


@pytest.mark.parametrize("follow_up", [3.0, 8.0])
def test_a_slice_at_its_yield_stress_also_yields_in_a_dwell_with_follow_up(
    follow_up: float,
) -> None:
    section, other = graded_section(follow_up), graded_section(follow_up)
    section.load(3.0)
    other.load(3.0)
    plastic, moduli = section.plastic, section.slices.stiffness
    start, end, creep = section.dwell(2.0)
    stress, crept = small_steps(other, 2.0, 4000)
    assert end == pytest.approx(stress, abs=4e-4)
    assert creep == pytest.approx(crept, abs=4e-4)
    flow = section.plastic - plastic
    assert flow[0] > 0.03  # the bulk yields, because harder slices creep faster at first
    assert np.all(flow >= -1e-9)
    # F1a: F1, F2 and F5 hold for the creep strain and the plastic strain together
    share = section.fractions * moduli / float(section.fractions @ moduli)
    drop = float(share @ ((start - end) / moduli))
    inelastic = creep + flow
    assert inelastic == pytest.approx((follow_up - 1) * drop + (start - end) / moduli, abs=1e-9)
    assert float(share @ inelastic) == pytest.approx(follow_up * drop, abs=1e-9)
    assert np.all(inelastic - float(share @ inelastic) <= start / moduli)


@pytest.mark.parametrize("follow_up", [3.0, 8.0])
def test_a_dwell_in_parts_is_the_dwell_in_one(follow_up: float) -> None:
    """The ends stay where they are, so an interruption changes nothing. The slices stop to yield at
    different times, and the plastic strains depend on when."""
    whole, parts = graded_section(follow_up), graded_section(follow_up)
    whole.load(3.0)
    parts.load(3.0)
    whole.dwell(2.0)
    for time in (0.001, 0.05, 1.949):
        parts.dwell(time)
    assert whole.plastic[0] > 0.2
    assert parts.plastic == pytest.approx(whole.plastic, abs=1e-9)
    assert parts.creep == pytest.approx(whole.creep, abs=1e-9)


def test_a_slow_slice_gains_stress_in_a_dwell_with_follow_up() -> None:
    slices = cyclic.Slices(np.array([1.0, 3.0]), np.array([1.0, 1.31]), np.array([1.0, 1e6]), N)
    section = cyclic.Section(slices, [0.5, 0.5], follow_up=3.0)
    section.load(1.0)
    start, end, _ = section.dwell(1.0)
    assert end[0] < start[0]
    assert end[1] > start[1]  # F8: it creeps at less than (1 - 1/Z) of the mean rate


@pytest.mark.parametrize("follow_up", [1.0, 3.0])
def test_the_steady_start_of_dwell_stress_does_not_depend_on_the_follow_up(
    follow_up: float,
) -> None:
    yields = np.array([1.0, 1.3, 1.7, 2.0, 2.3])
    moduli = np.array([1.0, 1.0, 1.1, 1.0, 1.2])
    slices = cyclic.Slices(yields, moduli, yields**N, N)
    section = cyclic.Section(slices, [0.96, 0.01, 0.01, 0.01, 0.01], follow_up)
    for _ in range(100):
        section.load(3.0)
        start, _, _ = section.dwell(50.0)
        section.load(0.0)
    # K0c and K3e: the yield stress, or the elastic stress range of the slice less a higher one
    assert start == pytest.approx([1.0, 1.3, 1.6, 1.0, 1.3], abs=1e-6)


@pytest.mark.parametrize("dwell", [0.01, 1.0, 1e3])
def test_layer_against_bulk_in_a_strain_controlled_dwell(dwell: float) -> None:
    bulk = cyclic.dwell_creep(BULK, 1.0, dwell)
    assert cyclic.dwell_creep(layer(), Q * 1.02, dwell) >= bulk  # H1a: from k^(1/n) times the bulk
    assert cyclic.dwell_creep(layer(), 0.98, dwell) <= bulk  # H2: from no higher than the bulk


@pytest.mark.parametrize("stiffness", STIFFNESSES)
def test_the_start_that_puts_a_slice_ahead_in_every_dwell_or_behind_in_every_dwell(
    stiffness: float,
) -> None:
    slice_, lengths = layer(stiffness=stiffness), np.logspace(-9, 60, 70)
    bulk = cyclic.dwell_creep(BULK, 1.0, lengths)
    behind, ahead = min(stiffness, Q), max(stiffness, Q)
    # H5: at least the elastic strain and the creep rate of the bulk at the start, or at most both
    assert np.all(cyclic.dwell_creep(slice_, 1.0001 * ahead, lengths) >= bulk)
    assert np.all(cyclic.dwell_creep(slice_, 0.9999 * behind, lengths) <= bulk)
    if stiffness == Q:
        return
    # H5a: from between the two, the creep rate decides a short dwell and the elastic strain a long
    middle = (behind + ahead) / 2
    lead = cyclic.dwell_creep(slice_, middle, lengths) - bulk
    assert np.sign(lead[0]) == np.sign(middle - Q)
    assert np.sign(lead[-1]) == np.sign(middle - stiffness)


@pytest.mark.parametrize("factor", [1.5, 2.5])
@pytest.mark.parametrize("dwell", [0.1, 10.0, 1e4])
def test_a_slice_harder_by_one_factor_follows_the_scaled_curve(factor: float, dwell: float) -> None:
    slice_ = layer(stiffness=1.0, creep_factor=factor**N)
    hard = cyclic.dwell_creep(slice_, factor, dwell)
    bulk = cyclic.dwell_creep(BULK, 1.0, dwell)
    # H3
    assert hard == pytest.approx(factor * cyclic.dwell_creep(BULK, 1.0, dwell / factor))
    assert bulk <= hard <= factor * bulk  # H3a


@pytest.mark.parametrize("stiffness", [0.8, 1.0, 1.31])
def test_the_crossover_time_is_where_the_creep_rates_meet(stiffness: float) -> None:
    slice_ = layer(stiffness=stiffness)
    time = cyclic.rate_crossover_time(slice_, 1.2, 1.0)
    assert time > 0
    rates = (
        cyclic.creep_rate(slices, cyclic.relax(slices, start, time))
        for slices, start in ((slice_, 1.2), (BULK, 1.0))
    )
    assert next(rates) == pytest.approx(next(rates))
    assert cyclic.rate_crossover_time(slice_, Q * 1.01, 1.0) < 0


@pytest.mark.parametrize("dwell", [0.01, 1.0, 100.0])
def test_a_slice_that_is_stiffer_by_no_more_than_its_creep_strength_is_ahead(dwell: float) -> None:
    bulk = cyclic.dwell_creep(BULK, 1.0, dwell)
    # H1a: E_L <= k^(1/n) E_B
    assert cyclic.dwell_creep(layer(stiffness=0.999 * Q), Q, dwell) >= bulk
    # and with a stiffer slice than that it fails
    assert cyclic.dwell_creep(layer(stiffness=1.3, creep_factor=1.0), 1.0, dwell) < bulk


def test_the_start_of_dwell_stress_tends_to_the_steady_value() -> None:
    yields = np.array([1.0, 1.4, 1.6, 2.0, 2.4])
    moduli = np.array([1.0, 1.0, 1.0, 1.1, 1.2])
    slices = cyclic.Slices(yields, moduli, yields**N, N)
    history = cyclic.cycle_slices(slices, 3.0, 5.0, 4000)
    # K1: a slice with a yield stress up to half its elastic stress range restarts at yield. K3: a
    # harder one falls to the range less its yield stress.
    assert history.start[-1] == pytest.approx([1.0, 1.4, 1.4, 1.3, 1.2], abs=2e-3)
    assert history.start[-1] == pytest.approx(cyclic.steady_start(slices, 3.0), abs=2e-3)
    assert np.all(np.diff(history.start[1:], axis=0) <= 1e-12)  # it does not rise
    # K5: in the steady cycle of a harder slice the compressive plastic strain is the creep
    hard = yields > 1.5
    assert history.plastic_compression[-1][hard] == pytest.approx(history.creep[-1][hard], abs=1e-9)
    assert np.all(history.plastic_tension[-1][hard] == 0.0)


def test_a_slice_that_never_yields_in_compression_pays_its_creep_strain_once() -> None:
    slice_ = layer(yield_stress=3.5, stiffness=1.1, creep_factor=1.0)
    history = cyclic.cycle_slices(slice_, 3.0, 50.0, 2000)
    assert np.all(history.plastic_compression == 0.0)
    assert history.creep.sum() <= history.start[0] / 1.1  # K4
    assert history.creep.sum() == pytest.approx(
        (history.start[0] - history.start[-1]) / 1.1, abs=1e-3
    )


def test_the_cycle_of_the_section_agrees_with_the_slice_map_under_strain_control() -> None:
    section = graded_section(1.0)
    for _ in range(20):
        section.load(3.0)
        start, _, creep = section.dwell(2.0)
        section.load(0.0)
    slices = cyclic.cycle_slices(section.slices, 3.0, 2.0, 20)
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


def hardening_start(
    saturated: float, stiffness: float, strain_range: float, cycles: int, rate: float
) -> float:
    """The top of the cycle with the hardening law and a creep that is too slow to matter."""
    slices = layer(saturated, stiffness, creep_factor=1e30)
    return float(
        cyclic.hardening_start(slices, strain_range, 1.0, cycles, first_yield=0.6, rate=rate)
    )


@pytest.mark.parametrize("stiffness", [1.0, 1.31])
def test_the_hardening_law_on_first_loading_and_in_the_stable_loop(stiffness: float) -> None:
    h, strain_range, rate = 1.5, 4.0, 2.0

    def first(plastic: float) -> float:  # back stress 0.4 h (1 - exp(-rate p)) after p
        return 0.6 * h + 0.4 * h * (1 - np.exp(-rate * plastic))

    def stable(plastic: float) -> float:  # its amplitude in a symmetric loop of width p
        return 0.6 * h + 0.4 * h * np.tanh(rate * plastic / 2)

    p = brentq(lambda p: first(p) / stiffness + p - strain_range, 0.0, strain_range)
    top = hardening_start(h, stiffness, strain_range, 1, rate)
    assert top == pytest.approx(first(p), abs=1e-9)
    p = brentq(lambda p: 2 * stable(p) / stiffness + p - strain_range, 0.0, strain_range)
    top = hardening_start(h, stiffness, strain_range, 40, rate)
    assert top == pytest.approx(stable(p), abs=1e-9)


def small_hardening_steps(slices, strain_range, dwell, cycles, first_yield, rate, steps):
    """The start of the last dwell when the law, da = rate (room dp - a |dp|), is followed in
    `steps` equal strain steps a leg, each with the resistance at its start."""
    size, room = first_yield * slices.yield_stress, (1 - first_yield) * slices.yield_stress
    stress = back = top = 0.0
    for _ in range(cycles):
        for direction in (1.0, -1.0):
            for _ in range(steps):
                stress += direction * slices.stiffness * strain_range / steps
                over = direction * (stress - back) - size
                if over > 0:
                    slope = rate * (room - direction * back)
                    plastic = over / (slices.stiffness + slope)
                    stress -= direction * slices.stiffness * plastic
                    back += direction * slope * plastic
            if direction > 0:
                top, stress = stress, float(cyclic.relax(slices, stress, dwell))
    return top


@pytest.mark.parametrize("strain_range", [0.5, 2.5, 3.0])
@pytest.mark.parametrize("saturated", [1.0, 2.7])
def test_the_hardening_law_agrees_with_small_steps(saturated: float, strain_range: float) -> None:
    law = {"first_yield": 0.6, "rate": 2.0}
    slices = layer(saturated, 1.31, creep_factor=22.0)
    top = cyclic.hardening_start(slices, strain_range, 5.0, 6, **law)
    coarse, fine = (
        small_hardening_steps(slices, strain_range, 5.0, 6, **law, steps=steps)
        for steps in (1000, 2000)
    )
    assert top == pytest.approx(2 * fine - coarse, abs=1e-5)  # the error falls as one over steps


def test_the_hardening_law_takes_a_strain_range_for_each_column() -> None:
    law = {"first_yield": 0.6, "rate": 2.0}
    pair = cyclic.Slices(np.array([[1.0], [2.7]]), np.array([[1.0], [1.31]]), 22.0, N)
    together = cyclic.hardening_start(pair, np.array([2.0, 3.0]), 1.0, 20, **law)
    for column, strain_range in enumerate((2.0, 3.0)):
        alone = cyclic.hardening_start(pair, strain_range, 1.0, 20, **law)
        assert together[:, column] == pytest.approx(alone[:, 0])


def test_the_hardening_law_tends_to_perfect_plasticity_when_it_saturates_at_once() -> None:
    assert hardening_start(1.5, 1.31, 4.0, 10, 100.0) == pytest.approx(1.5, abs=1e-9)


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
    twice = cyclic.Slices(np.ones(2), np.ones(2), np.ones(2), N)
    section = cyclic.Section(twice, [0.2, 0.8], follow_up)
    section.load(1.0)
    start, end, creep = section.dwell(5.0)
    expected = (start[0] ** (1 - N) + (N - 1) * 5.0 / follow_up) ** (1 / (1 - N))
    assert end == pytest.approx(np.full(2, expected), rel=1e-6)  # F0a
    assert creep == pytest.approx(follow_up * (start - end), rel=1e-6)


@pytest.mark.parametrize(("stiffness", "start"), [(1.0, 1.2), (1.31, 1.37)])
def test_the_creep_strain_crosses_after_the_creep_rate(stiffness: float, start: float) -> None:
    slice_ = layer(stiffness=stiffness)

    def ahead(time):
        return cyclic.dwell_creep(slice_, start, time) - cyclic.dwell_creep(BULK, 1.0, time)

    crossing = cyclic.rate_crossover_time(slice_, start, 1.0)
    assert np.all(ahead(np.linspace(0.01, 1.0, 50) * crossing) < 0)  # H4b
    assert ahead(1e12 * crossing) > 0  # H4c


def settled_creep(slice_: cyclic.Slices, strain_range: float, dwell: float) -> float:
    """The creep strain per cycle of a slice from the start-of-dwell stress that repeats."""
    start = float(cyclic.steady_start(slice_, strain_range))
    end = float(cyclic.relax(slice_, start, dwell))
    elastic, limit = slice_.stiffness * strain_range, slice_.yield_stress
    bottom = max(end - elastic, -limit)
    assert min(bottom + elastic, limit) == pytest.approx(start, abs=1e-12)
    return (start - end) / slice_.stiffness


@pytest.mark.parametrize("stiffness", STIFFNESSES)
@pytest.mark.parametrize("dwell", [1e-4, 0.1, 10.0, 1e6])
def test_where_the_layer_is_ahead_of_the_bulk_in_the_steady_cycle(
    stiffness: float, dwell: float
) -> None:
    yield_stress = 2.73
    slice_ = layer(yield_stress, stiffness)
    behind = (yield_stress + min(stiffness, Q)) / stiffness
    ahead = (yield_stress + max(stiffness, Q)) / stiffness
    assert cyclic.changing_ranges(slice_) == pytest.approx((behind, ahead))
    # K6: up to the first range the slice is behind, from the second on it is ahead
    for strain_range in (1.5, 2.0, (2 + behind) / 2, 0.999 * behind):
        bulk = settled_creep(BULK, strain_range, dwell)
        assert settled_creep(slice_, strain_range, dwell) <= bulk + 1e-9
    for strain_range in (1.001 * ahead, 1.3 * ahead):
        bulk = settled_creep(BULK, strain_range, dwell)
        assert settled_creep(slice_, strain_range, dwell) >= bulk - 1e-9


@pytest.mark.parametrize("stiffness", [1.0, 1.12, 1.31, 1.52])
def test_between_the_two_strain_ranges_the_length_of_the_dwell_decides(stiffness: float) -> None:
    slice_ = layer(2.73, stiffness)
    behind, ahead = cyclic.changing_ranges(slice_)
    for share in (0.1, 0.5, 0.9):  # K6a
        strain_range = behind + share * (ahead - behind)
        short, long = (
            settled_creep(slice_, strain_range, dwell) / settled_creep(BULK, strain_range, dwell)
            for dwell in (1e-4, 1e12)
        )
        assert min(short, long) < 1 < max(short, long)
        # a slice that is stiffer than it is strong in creep starts with the higher creep rate
        assert (short > 1) == (stiffness > Q)


@pytest.mark.parametrize("stiffness", [1.0, 1.31])
def test_the_first_dwell_after_a_loading_through_part_of_the_range(stiffness: float) -> None:
    slice_ = layer(2.73, stiffness, creep_factor=22.0)
    for strain_range in (3.0, 5.0):
        whole, half = (
            cyclic.cycle_slices(slice_, strain_range, 5.0, 3000, first_loading=share)
            for share in (1.0, 0.5)
        )
        assert whole.start[0] == min(2.73, stiffness * strain_range)
        assert half.start[0] == pytest.approx(min(2.73, stiffness * strain_range / 2))
        assert half.start[-1] == pytest.approx(whole.start[-1])


def test_no_slice_starts_above_half_its_elastic_stress_range() -> None:
    yields = np.linspace(1.0, 4.0, 61)
    for strain_range in np.linspace(0.5, 7.0, 27):
        start = cyclic.steady_start(layer(yields), strain_range)
        assert np.all(start <= 1.31 * strain_range / 2)  # K3d
