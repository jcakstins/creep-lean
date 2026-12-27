"""Part VII: the stress of a bar held at a fixed length (statements L), and the steel tests."""

import numpy as np
import pytest
from scipy.integrate import solve_ivp

from part7.held_bar import (
    CREEP_TESTS,
    MODULUS,
    Delayed,
    Hardening,
    Relaxation,
    contraction,
    creep_curve,
    fit_hardening,
    fit_parts,
    histories,
    limits,
    relaxations,
    relaxed,
    steel_band,
    steel_delayed,
)

LEVELS = np.geomspace(0.02, 1, 18)
TIME = np.geomspace(1e-3, 50, 60)


def held(first: float, crept: float = 0.2, reload: float = 0.0, hold: float = 0.0) -> Relaxation:
    return Relaxation("made up", TIME, np.full(60, first), crept, reload, hold, first)


def test_without_hardening_the_limits_are_the_known_solution():
    # Norton creep at the rate A s^n, in % per hour, relaxes to
    # (s0^(1-n) + (n - 1) A E t / 100)^(1 / (1 - n))
    n, rate, factor = 8.0, 1e-3, 2.0
    band = Hardening(LEVELS, np.full(18, n), np.full(18, np.log(rate)), factor)
    found = limits(held(270.0), band)
    for stress, times in zip(found, (factor, 1, 1 / factor), strict=True):
        a = times * rate / Hardening.REFERENCE**n
        known = (270.0 ** (1 - n) + (n - 1) * a * MODULUS / 100 * TIME) ** (1 / (1 - n))
        np.testing.assert_allclose(stress, known, rtol=1e-5)


def test_the_fit_finds_a_law_that_made_the_curves():
    # from c' = A s^n c^-m the strain is ((m + 1) A s^n t)^(1 / (m + 1))
    n, m, time = 10.0, 1.6, np.geomspace(1e-3, 1e5, 400)
    curves = {
        s: np.array([time, (2.6 * 1e-4 * (s / 240) ** n * time) ** (1 / 2.6)]) for s in CREEP_TESTS
    }
    band = fit_hardening(curves, LEVELS)
    assert band.factor == pytest.approx(1, abs=1e-3)
    np.testing.assert_allclose(band.exponents, n, rtol=1e-3)
    for strain in (0.005, 0.03, 0.4):
        assert band.middle(200, strain) == pytest.approx(
            1e-4 * (200 / 240) ** n * strain**-m, rel=0.02
        )


@pytest.mark.parametrize("stress", [180.0, 240.0, 300.0])
def test_the_edges_of_the_steel_band_never_rise_with_strain(stress: float):
    # L1 and L2 ask for it, though the creep of this steel speeds up again after 0.4 %
    band, strain = steel_band(), np.linspace(0.05, 0.95, 60)
    fast = [band.fast(stress, c, 1.0) for c in strain]
    slow = [band.slow(stress, c, 0.05) for c in strain]
    middle = np.array([band.middle(stress, c) for c in strain])
    assert np.all(np.diff(fast) <= 1e-15)
    assert np.all(np.diff(slow) <= 1e-15)
    assert np.all(middle * band.factor <= np.array(fast) * (1 + 1e-12))
    assert np.all(middle / band.factor >= np.array(slow) * (1 - 1e-12))


@pytest.mark.parametrize("hold", [0.0, 5.0])
def test_no_material_with_delayed_strain_leaves_the_limits(hold: float):
    band, rng = steel_band(), np.random.default_rng(3)
    compliance, constant = np.array([5e-5, 5e-5]), np.array([0.05, 1.0])  # %/MPa and h

    def in_a_creep_test(time: np.ndarray) -> np.ndarray:
        return (1 - np.exp(-np.asarray(time)[..., None] / constant)) @ compliance

    fine = np.geomspace(1e-5, 100, 4000)
    first, reload = 290.0, 100.0
    run = held(first, 0.2, reload, hold)
    found = limits(run, band, Delayed(fine, in_a_creep_test(fine)))
    began = compliance * reload * (1 - np.exp(-hold / constant))
    for _ in range(6):
        speed, shift = rng.uniform(0.2, 1.5), rng.uniform(0, 6)

        def change(time: float, state: np.ndarray, speed=speed, shift=shift) -> np.ndarray:
            stress = first - MODULUS / 100 * (state[0] + state[1:].sum() - began.sum())
            place = np.sin(speed * np.log(time + 0.01) + shift)  # moves between the edges
            rate = band.factor**place * band.middle(stress, 0.2 + state[0])
            return np.array(
                [rate, *((compliance * (stress - first + reload) - state[1:]) / constant)]
            )

        state = solve_ivp(change, (0, 50), [0, *began], "LSODA", TIME, rtol=1e-9, atol=1e-12).y
        stress = first - MODULUS / 100 * (state[0] + state[1:].sum(axis=0) - began.sum())
        assert np.all(np.diff(stress) <= 1e-6)  # L3 is for a stress that does not rise
        assert np.all(stress >= found.low - 0.02)
        assert np.all(stress <= found.high + 0.02)


def test_a_slow_steel_whose_delayed_strain_comes_back_stays_below_the_upper_limit():
    # the slowest creep that the band allows, and the mean delayed strain of the steel with all that
    # the bar went through before. Held for hours at the reload, the bar has gained most of it. As
    # the stress falls, some comes back, and the stress ends above what creep alone would leave.
    band, parts = steel_band(), fit_parts(steel_delayed(np.nanmean))
    most, above = steel_delayed(np.nanmax), 0
    times, measured = np.geomspace(1e-3, 40, 50), steel_delayed(np.nanmean)
    fitted = (1 - np.exp(-times[:, None] / parts.delay)) @ parts.gain
    np.testing.assert_allclose(fitted, measured(times), atol=0.03 * measured(40))
    for first in (270, 300):
        runs = relaxations(first)
        for run, (_, begun) in list(zip(runs, histories(runs, parts), strict=True))[1:]:

            def slowest(stress: float, strain: float, start=run.crept) -> float:
                return band.slow(stress, strain, start)

            stress = relaxed(run, slowest, parts, begun)
            creep_alone = limits(run, band).high
            assert np.all(np.diff(stress) <= 1e-6)
            assert np.all(stress <= limits(run, band, most).high + 0.02)
            above += stress[-1] > creep_alone[-1] + 1
    assert above >= 2


def test_the_steel_data_are_read_as_published():
    # the paper of the same laboratory gives 2.1e-3 %/h as the least rate of the test at 270 MPa,
    # and a contraction of 0.06 to 0.07 % in about 50 hours after it
    time, strain = creep_curve(270)
    late = strain > 0.8
    assert np.polyfit(time[late], strain[late], 1)[0] == pytest.approx(2.1e-3, rel=0.05)
    assert 0.06 <= contraction(270)[1][-1] <= 0.07
    runs = relaxations(270) + relaxations(300)
    assert len(runs) == 15
    assert max(run.highest for run in runs) < 301
    for run in runs:
        assert np.all(np.diff(run.time) > 0)
        assert np.all(np.diff(run.stress) < 0)  # so L3 applies, and no copied row is left
