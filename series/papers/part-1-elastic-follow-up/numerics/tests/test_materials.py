import math

import pytest

from part1 import NO_CREEP, CreepLaw, Ductility, Material, effective_modulus, type_316h


@pytest.mark.parametrize(
    ("coefficient", "stress_exponent", "time_exponent"),
    [
        pytest.param(1e-17, 5.0, 1.0, id="steady creep"),
        pytest.param(2.96e-14, 4.18, 0.42131, id="primary creep"),
    ],
)
def test_rate_is_the_slope_of_the_creep_curve(coefficient, stress_exponent, time_exponent):
    law = CreepLaw.from_creep_curve(coefficient, stress_exponent, time_exponent)
    stress, hours = 200.0, 100.0
    strain = coefficient * stress**stress_exponent * hours**time_exponent
    slope = time_exponent * strain / hours  # d/dt of c * stress^p * t^q
    assert law.rate(stress, strain) == pytest.approx(slope, rel=1e-12)


def test_norton_rate_by_hand():
    # 1e-20 * 200^5 = 1e-20 * 3.2e11
    assert CreepLaw.norton(1e-20, 5.0).rate(200.0) == pytest.approx(3.2e-9, rel=1e-12)


@pytest.mark.parametrize("stress", [0.0, -50.0], ids=["zero", "compressive"])
def test_no_creep_without_tensile_stress(stress):
    assert CreepLaw.norton(1e-20, 5.0).rate(stress) == 0.0


def test_primary_creep_rate_is_finite_at_zero_strain_and_falls_with_strain():
    law = CreepLaw.from_creep_curve(2.96e-14, 4.18, 0.42131)
    at_zero = law.rate(300.0, 0.0)
    assert math.isfinite(at_zero)
    assert at_zero > law.rate(300.0, 1e-6) > law.rate(300.0, 1e-3) > 0.0


def test_fastest_of_takes_the_larger_rate():
    slow_then_fast = CreepLaw.fastest_of(CreepLaw.norton(1e-10, 1.0), CreepLaw.norton(1e-12, 2.0))
    assert slow_then_fast.rate(10.0) == pytest.approx(1e-9)  # 1e-9 against 1e-10
    assert slow_then_fast.rate(1000.0) == pytest.approx(1e-6)  # 1e-7 against 1e-6


def test_scaled_multiplies_every_rate():
    law = CreepLaw.fastest_of(
        CreepLaw.from_creep_curve(2.96e-14, 4.18, 0.42131), CreepLaw.norton(5.28e-26, 8.2)
    )
    for strain in (1e-5, 1e-1):  # primary creep governs the first, secondary the second
        assert law.scaled(3.0).rate(300.0, strain) == pytest.approx(3.0 * law.rate(300.0, strain))


def test_no_creep_never_creeps():
    assert NO_CREEP.rate(500.0, 0.01) == 0.0


@pytest.mark.parametrize(
    "build",
    [
        pytest.param(lambda: CreepLaw.norton(0.0, 5.0), id="zero coefficient"),
        pytest.param(lambda: CreepLaw.from_creep_curve(1e-12, 4.0, 0.0), id="time exponent 0"),
        pytest.param(lambda: CreepLaw.from_creep_curve(1e-12, 4.0, 1.5), id="time exponent 1.5"),
        pytest.param(lambda: CreepLaw.norton(1e-20, 5.0).scaled(0.0), id="scale factor 0"),
    ],
)
def test_creep_law_rejects_values_that_are_not_physical(build):
    with pytest.raises(ValueError, match="must be"):
        build()


KNEE = 1e-5
CURVE = Ductility.from_knee(lower_shelf=0.023, knee_rate=KNEE, rate_exponent=0.28, upper_shelf=0.40)


@pytest.mark.parametrize(
    ("rate", "ductility", "rate_dependent"),
    [
        pytest.param(KNEE / 100.0, 0.023, False, id="below the knee: lower shelf"),
        pytest.param(1.01 * KNEE, 0.023 * 1.00279, True, id="just past the knee: rising"),
        pytest.param(10.0 * KNEE, 0.023 * 1.90546, True, id="a decade up: 10^0.28 higher"),
        pytest.param(1e6 * KNEE, 0.40, False, id="far above: upper shelf"),
    ],
)
def test_ductility_curve_read_from_its_knee(rate, ductility, rate_dependent):
    assert CURVE.at(rate, 300.0) == pytest.approx(ductility, rel=1e-5)
    assert CURVE.is_rate_dependent(rate, 300.0) is rate_dependent


def test_stress_dependent_ductility_halves_when_the_stress_doubles():
    curve = Ductility.from_knee(
        lower_shelf=0.023,
        knee_rate=KNEE,
        rate_exponent=0.28,
        stress_exponent=1.0,
        knee_stress=300.0,
    )
    # two decades above the knee: 0.023 * 10^0.56 = 0.083508 at 300 MPa, half that at 600 MPa
    assert curve.at(100.0 * KNEE, 300.0) == pytest.approx(0.083508, rel=1e-5)
    assert curve.at(100.0 * KNEE, 600.0) == pytest.approx(0.041754, rel=1e-5)


def test_constant_ductility_ignores_rate_and_stress():
    flat = Ductility.constant(0.05)
    assert flat.at(1e-9, 100.0) == flat.at(1e-2, 400.0) == 0.05
    assert not flat.is_rate_dependent(1e-5, 300.0)


def test_damage_rate_is_creep_rate_over_ductility():
    material = Material(180e3, CreepLaw.norton(1e-20, 5.0), Ductility.constant(0.02))
    rates = material.rates(200.0, 0.0)
    assert rates.creep == pytest.approx(3.2e-9, rel=1e-12)
    assert rates.damage == pytest.approx(1.6e-7, rel=1e-12)  # 3.2e-9 / 0.02
    assert rates.rate_dependent_damage == 0.0


def test_elastic_material_neither_creeps_nor_is_damaged():
    assert Material.elastic(180e3).rates(400.0, 0.0) == (0.0, 0.0, 0.0)


def test_effective_modulus_by_hand():
    # 3 * 160000 / (2 * 1.3)
    assert effective_modulus(160e3, 0.3) == pytest.approx(184615.3846, rel=1e-9)


def test_316h_creep_law_follows_the_published_primary_then_secondary_form():
    law = type_316h.creep_law(550)
    # After 100 h at 200 MPa the published primary curve gives this strain (as a fraction),
    # and its slope there is C2 * strain / t.
    strain = 2.96e-14 * 100.0**0.42131 * 200.0**4.18
    assert law.rate(200.0, strain) == pytest.approx(0.42131 * strain / 100.0, rel=1e-9)
    # At 5 % strain primary creep is exhausted and the secondary rate C * stress^n governs.
    assert law.rate(200.0, 0.05) == pytest.approx(5.28e-26 * 200.0**8.2, rel=1e-12)


@pytest.mark.parametrize("temperature", type_316h.TEMPERATURES)
def test_316h_creep_law_is_one_that_the_theorems_with_hardening_cover(temperature):
    # Statements G11, G11a and G12b: the larger of A * stress^n / strain^m and B * stress^k
    # with A, B > 0, m >= 0 and 1 <= k <= n. The exponents are read off as slopes.
    primary = type_316h.primary_creep_law(temperature)
    secondary = type_316h.secondary_creep_law(temperature)
    double = math.log(2.0)
    n = math.log(primary.rate(400.0, 0.01) / primary.rate(200.0, 0.01)) / double
    m = math.log(primary.rate(200.0, 0.01) / primary.rate(200.0, 0.02)) / double
    k = math.log(secondary.rate(400.0, 0.01) / secondary.rate(200.0, 0.01)) / double
    assert (n, m, k) == pytest.approx(type_316h.creep_exponents(temperature), rel=1e-12)
    assert m > 0.0
    assert 1.0 <= k <= n
    assert secondary.rate(200.0, 0.01) == pytest.approx(secondary.rate(200.0, 0.5))
    law = type_316h.creep_law(temperature)
    A, B = primary.rate(1.0, 1.0), secondary.rate(1.0, 1.0)
    for stress in (60.0, 150.0, 400.0):
        for strain in (1e-5, 1e-3, 1e-1):
            larger = max(A * stress**n / strain**m, B * stress**k)
            assert law.rate(stress, strain) == pytest.approx(larger, rel=1e-9)


def test_316h_has_no_law_between_the_tabulated_temperatures():
    with pytest.raises(ValueError, match="540"):
        type_316h.creep_law(540)


@pytest.mark.parametrize(
    ("rate", "ductility"),
    [
        pytest.param(1e-6, 0.0604, id="lower shelf"),
        pytest.param(1e-2, 1.0496 * 1e-2**0.3258, id="between the shelves"),
        pytest.param(1.0, 0.5, id="upper shelf"),
    ],
)
def test_cast_bq_rate_ductility_is_the_published_fit(rate, ductility):
    assert type_316h.cast_bq_rate_ductility().at(rate, 250.0) == pytest.approx(ductility)


def test_cast_bq_stress_modified_ductility_by_hand():
    # At 570 °C (843.15 K), 250 MPa and 1e-4 per hour:
    # exp(7.1065 + 18748 / 843.15) * 1e-4^0.8366 * 250^-4.334 = 0.1009
    by_hand = math.exp(7.1065 + 18748.0 / 843.15) * 1e-4**0.8366 * 250.0**-4.334
    ductility = type_316h.cast_bq_stress_modified_ductility(570)
    assert by_hand == pytest.approx(0.1009, rel=2e-3)
    assert ductility.at(1e-4, 250.0) == pytest.approx(by_hand, rel=1e-12)
    assert (ductility.lower_shelf, ductility.upper_shelf) == (0.0, math.inf)
