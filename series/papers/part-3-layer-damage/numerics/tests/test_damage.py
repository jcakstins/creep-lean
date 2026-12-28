"""Creep damage in each bar against the proved statements of Part D, and a layer that hardens
under load against the solver for fixed properties."""

import numpy as np
import pytest

from part1 import CreepLaw, Ductility, Material
from part2 import (
    Bar,
    Bars,
    norton_steady,
    over_strains,
)
from part2 import carburised_316h as steel
from part3 import (
    creep_strain_from_measured,
    harden_under_load,
    smde_ductility,
    smde_steady_damage_rates,
    strain_damage,
)

N = steel.CREEP_EXPONENT
SHARES = np.array([0.6, 0.2, 0.15, 0.05])
MODULI = np.array([157e3, 170e3, 190e3, 205e3])
SLOWER = np.array([1.0, 3.0, 40.0, 500.0])
COEFFICIENTS = steel.BULK_CREEP_COEFFICIENT / SLOWER
MISMATCH = (0.0, 2e-4, 5e-4, 1.2e-3)
STRESS, HOURS = 220.0, 3e5


def bars() -> Bars:
    ductility = Ductility.constant(0.05)
    return Bars(
        tuple(
            Bar(Material(modulus, CreepLaw.norton(coefficient, N), ductility), share)
            for share, modulus, coefficient in zip(SHARES, MODULI, COEFFICIENTS, strict=True)
        )
    )


def test_the_specimen_strain_gives_the_creep_strain_of_every_bar() -> None:
    """Statement D1."""
    history = bars().simulate(STRESS, HOURS, MISMATCH)
    from_measured = creep_strain_from_measured(history, MODULI)
    assert from_measured == pytest.approx(history.creep_strain, rel=1e-7, abs=1e-12)


def test_the_specimen_strain_is_within_the_allowance_of_every_bar() -> None:
    """Statement D2."""
    history = bars().simulate(STRESS, HOURS, MISMATCH)
    steady = norton_steady(STRESS, SHARES, COEFFICIENTS, N)
    start = over_strains(history.stress[:, 0], steady, MODULI)
    allowance = start.max() - start.min()
    gained = history.total_strain - history.total_strain[0]
    apart = np.abs(history.creep_strain - gained[None, :] - start[:, None])
    assert apart.max() <= allowance * (1.0 + 1e-9)
    assert apart.max() > 0.5 * allowance  # the bound is not idle


def test_bars_reach_unit_damage_in_the_order_of_their_ductilities() -> None:
    """Statement D3: ductilities further apart than twice the allowance fix the order."""
    history = bars().simulate(STRESS, HOURS, MISMATCH)
    steady = norton_steady(STRESS, SHARES, COEFFICIENTS, N)
    start = over_strains(history.stress[:, 0], steady, MODULI)
    step = 2.0 * (start.max() - start.min())
    ductilities = step * np.array([4.0, 2.0, 3.0, 1.0])  # the strongest bar is the least ductile
    damage = strain_damage(history, ductilities)
    assert damage[:, -1].min() > 1.0
    first = [int(np.argmax(row >= 1.0)) for row in damage]
    assert [int(i) for i in np.argsort(first, kind="stable")] == [3, 1, 2, 0]


def test_steady_damage_rates_with_the_stress_modified_ductility() -> None:
    """Statement D4, against the definition of the damage rate."""
    n1, m1 = 0.8366, 4.334
    constants = np.array([3.0e9, 2.0e9, 4.0e9, 1.0e9])
    strengths = COEFFICIENTS ** (-1.0 / N)
    reference = STRESS / (SHARES @ strengths)
    rates = smde_steady_damage_rates(reference, strengths, constants, N, n1, m1)
    stress = norton_steady(STRESS, SHARES, COEFFICIENTS, N)
    creep_rate = COEFFICIENTS * stress**N
    direct = [
        rate / smde_ductility(c, n1, m1, rate, s)
        for c, rate, s in zip(constants, creep_rate, stress, strict=True)
    ]
    assert rates == pytest.approx(direct, rel=1e-10)
    ratio = rates / rates[0]
    assert ratio == pytest.approx((strengths / strengths[0]) ** m1 * constants[0] / constants)


def test_properties_that_do_not_change_give_the_fixed_solver() -> None:
    history = bars().simulate(STRESS, HOURS)
    hardened = harden_under_load(STRESS, SHARES, MODULI, N, lambda _: COEFFICIENTS, HOURS)
    assert hardened.stress == pytest.approx(history.stress, rel=1e-6)
    assert hardened.creep_strain == pytest.approx(history.creep_strain, rel=1e-5, abs=1e-12)


def test_a_layer_that_hardens_under_load_creeps_less_than_the_specimen() -> None:
    """Loaded while alike, then the layer hardens: it gains stress, so by D1 its creep strain
    is below the specimen's, by no more than its steady stress above the start stress, over
    its modulus."""
    shares, moduli = np.array([0.92, 0.08]), np.array([150e3, 150e3])
    final = steel.BULK_CREEP_COEFFICIENT * np.array([1.0, 2.0**-N])

    def coefficients(hours: float) -> np.ndarray:
        strength = 1.0 + min(hours / 2e4, 1.0)  # the layer's strength ratio rises from 1 to 2
        return steel.BULK_CREEP_COEFFICIENT * np.array([1.0, strength**-N])

    history = harden_under_load(STRESS, shares, moduli, N, coefficients, 4e5)
    gained = history.total_strain - history.total_strain[0]
    lag = gained - history.creep_strain[1]
    steady = norton_steady(STRESS, shares, final, N)
    assert lag.min() >= -1e-12
    assert lag.max() <= (steady[1] - STRESS) / moduli[1] * (1.0 + 1e-6)
    assert lag[-1] == pytest.approx((steady[1] - STRESS) / moduli[1], rel=1e-3)


def test_a_layer_that_also_gains_stiffness_lags_less() -> None:
    """The stress of a layer that forms under load does not depend on its modulus once steady, and
    its lag is between the stress gained over the final modulus and over the first one
    (Theorem 10 of the paper on a growing layer). If the modulus has its final value from the
    start of the dwell the lag is the former."""
    shares, first, ratio = np.array([0.92, 0.08]), 150e3, 1.31

    def grown(hours: float, span: float) -> float:
        return float(hours > 0.0) if span == 0.0 else min(hours / span, 1.0)

    lags = []
    for span in (0.0, 2e4, 1e5):

        def coefficients(hours: float, span=span) -> np.ndarray:
            return steel.BULK_CREEP_COEFFICIENT * np.array([1.0, (1.0 + grown(hours, span)) ** -N])

        def moduli(hours: float, span=span) -> np.ndarray:
            return first * np.array([1.0, 1.0 + (ratio - 1.0) * grown(hours, span)])

        history = harden_under_load(STRESS, shares, moduli, N, coefficients, 6e5)
        gained = history.total_strain - history.total_strain[0]
        lag = gained - history.creep_strain[1]
        stress = history.stress[1] - STRESS
        now = np.array([moduli(hours)[1] for hours in history.hours])
        assert history.stress[:, 0] == pytest.approx([STRESS, STRESS])
        assert shares @ history.stress == pytest.approx(np.full(len(lag), STRESS))
        assert np.all(lag >= stress / now - 1e-9) and np.all(lag <= stress / first + 1e-9)
        final = 2.0 * STRESS / (1.0 + shares[1])
        assert history.stress[1, -1] == pytest.approx(final, rel=1e-3)
        lags.append(lag[-1] * first / stress[-1])
    assert lags[0] == pytest.approx(1.0 / ratio, rel=1e-6)
    assert 1.0 / ratio < lags[1] < lags[2] < 1.0


def test_a_layer_that_hardens_and_softens_again_stays_within_the_bounds() -> None:
    """Statements S1 and S2 hold for any course of the hardening, not only a steady rise."""
    shares, moduli, ratio = np.array([0.8, 0.2]), np.array([150e3, 150e3]), 2.5

    def coefficients(hours: float) -> np.ndarray:
        strength = 1.0 + (ratio - 1.0) * np.sin(hours / 3e3) ** 2
        return steel.BULK_CREEP_COEFFICIENT * np.array([1.0, strength**-N])

    history = harden_under_load(STRESS, shares, moduli, N, coefficients, 3e4)
    final = ratio * STRESS / (1.0 + shares[1] * (ratio - 1.0))
    layer = history.stress[1]
    assert np.any(np.diff(layer) < -1.0)  # the stress does turn back
    assert layer.min() >= STRESS * (1.0 - 1e-6) and layer.max() <= final * (1.0 + 1e-6)
    lag = history.total_strain - history.total_strain[0] - history.creep_strain[1]
    assert lag.min() >= -1e-9
    assert lag.max() <= (final - STRESS) / moduli[1] * (1.0 + 1e-6)


def test_a_slice_that_hardens_later_leads_until_then() -> None:
    """A layer that hardens from the face inwards: the inner half stays soft for a time. It then
    sheds stress as the bulk does, so its creep strain exceeds what the section has gained."""
    shares, moduli = np.array([0.9, 0.05, 0.05]), np.full(3, 150e3)
    waits = 1e5

    def coefficients(hours: float) -> np.ndarray:
        inner = 2.0 if hours > waits else 1.0
        return steel.BULK_CREEP_COEFFICIENT * np.array([1.0, inner**-N, 2.0**-N])

    history = harden_under_load(STRESS, shares, moduli, N, coefficients, 6e5)
    lead = history.creep_strain[1:] - (history.total_strain - history.total_strain[0])
    soft = (history.hours > 0.0) & (history.hours < waits)
    assert np.all(lead[0, soft] > 0.0) and lead[0].max() > 1e-6
    assert lead[0, -1] < 0.0 and np.all(lead[1] <= 1e-12)


def test_a_layer_hard_before_loading_leads_the_specimen() -> None:
    """Statement S3: the excess rises to the start over-strain of the layer."""
    shares, moduli = np.array([0.9, 0.1]), np.array([150e3, 150e3])
    coefficients = steel.BULK_CREEP_COEFFICIENT * np.array([1.0, 1.75**-N])
    ductility = Ductility.constant(0.05)
    section = Bars(
        tuple(
            Bar(Material(modulus, CreepLaw.norton(coefficient, N), ductility), share)
            for share, modulus, coefficient in zip(shares, moduli, coefficients, strict=True)
        )
    )
    history = section.simulate(STRESS, 3e5, (0.0, -2e-3))
    steady = norton_steady(STRESS, shares, coefficients, N)
    over_strain = (history.stress[1, 0] - steady[1]) / moduli[1]
    assert over_strain > 0.0
    excess = history.creep_strain[1] - (history.total_strain - history.total_strain[0])
    assert np.all(np.diff(excess) >= -1e-9)
    assert excess.max() <= over_strain * (1.0 + 1e-6)
    assert excess[-1] == pytest.approx(over_strain, rel=1e-2)


def test_a_layer_hard_before_loading_creeps_more_than_one_that_hardens() -> None:
    """Statement S4: two sections with one finished layer under one load, compared at equal gains of
    strain."""
    shares, moduli, ratio = np.array([0.9, 0.1]), np.array([150e3, 150e3]), 1.75
    final = steel.BULK_CREEP_COEFFICIENT * np.array([1.0, ratio**-N])
    ductility = Ductility.constant(0.05)
    section = Bars(
        tuple(
            Bar(Material(modulus, CreepLaw.norton(coefficient, N), ductility), share)
            for share, modulus, coefficient in zip(shares, moduli, final, strict=True)
        )
    )
    before = section.simulate(STRESS, 3e5, (0.0, -2e-3))
    assert before.stress[1, 0] > norton_steady(STRESS, shares, final, N)[1]

    def coefficients(hours: float) -> np.ndarray:
        strength = 1.0 + (ratio - 1.0) * min(hours / 2e4, 1.0)
        return steel.BULK_CREEP_COEFFICIENT * np.array([1.0, strength**-N])

    under = harden_under_load(STRESS, shares, moduli, N, coefficients, 3e5)
    gains = [history.total_strain - history.total_strain[0] for history in (before, under)]
    strain = np.linspace(0.0, min(gain[-1] for gain in gains), 200)
    layers = [
        np.interp(strain, gain, history.creep_strain[1])
        for gain, history in zip(gains, (before, under), strict=True)
    ]
    more = layers[0] - layers[1]
    bound = (before.stress[1, 0] - STRESS) / moduli[1]
    assert more.min() >= -1e-9 and more.max() <= bound * (1.0 + 1e-6)
    assert more[-1] == pytest.approx(bound, rel=2e-2)  # the bound is approached


def test_the_uniform_layer_in_a_section_misstates_only_the_layer() -> None:
    """Statement D6: bulk and creep rate unchanged, damage rate off by the strength ratio."""
    n1, m1, constant = 0.8366, 4.334, 3.0e9
    strengths = COEFFICIENTS ** (-1.0 / N)
    layer = SHARES[1:].sum()
    mean = SHARES[1:] @ strengths[1:] / layer
    graded = norton_steady(STRESS, SHARES, COEFFICIENTS, N)
    uniform = norton_steady(STRESS, [SHARES[0], layer], [COEFFICIENTS[0], mean**-N], N)
    assert uniform[0] == pytest.approx(graded[0])
    assert graded[1:] / uniform[1] == pytest.approx(strengths[1:] / mean)
    rate = COEFFICIENTS[0] * graded[0] ** N
    damage = [rate / smde_ductility(constant, n1, m1, rate, s) for s in (*graded[1:], uniform[1])]
    assert np.array(damage[:-1]) / damage[-1] == pytest.approx((strengths[1:] / mean) ** m1)
