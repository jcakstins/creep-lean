"""Part VII: tubes with real units against published formulas, and the published tests."""

import numpy as np
import pytest

from part7.structure import Structure
from part7.tube_tests import (
    HAYNES_HEAT_1,
    HAYNES_HEAT_2,
    HAYNES_SHEET,
    N155_THICK,
    N155_THIN,
    Tubes,
)
from part7.tubes import (
    among,
    bore_strain,
    bore_stress,
    fit_band,
    fit_band_to_tubes,
    steady_stress,
)


def test_haynes_tubes_match_what_the_report_derives_from_the_same_measurements():
    # Table III of NASA TM X-2346, specimens 1, 13, 14 and 66
    strain = [HAYNES_HEAT_1.bore_strain[i] for i in (0, 12)]
    strain += [HAYNES_HEAT_2.bore_strain[i] for i in (0, 52)]
    np.testing.assert_allclose(strain, [0.05794, 0.07376, 0.03489, 0.03774], rtol=1e-3)
    # with the report's own stress exponents, 4.80 for specimen 1 and 2.20 for specimen 66
    assert bore_stress(HAYNES_HEAT_1, 4.80)[0] == pytest.approx(59.45, rel=1e-3)
    assert bore_stress(HAYNES_HEAT_2, 2.20)[52] == pytest.approx(53.66, rel=1e-3)


def test_sheet_rates_match_the_report():
    # Table IV of NASA TM X-2346, first and last row
    np.testing.assert_allclose(HAYNES_SHEET.rate[[0, -1]], [0.1404e-4, 0.8421e-2], rtol=1e-3)
    assert [len(x.life) for x in (HAYNES_SHEET, HAYNES_HEAT_1, HAYNES_HEAT_2)] == [40, 13, 53]


def test_n155_tubes_match_the_report():
    # Table II of NASA TN D-5195, samples 3, 7 and 25: equivalent bore strain rate per hour
    rate = N155_THIN.bore_strain / N155_THIN.life
    np.testing.assert_allclose(rate[[2, 6]], [87.5e-6, 44.5e-6], rtol=5e-3)
    assert N155_THICK.bore_strain[4] / N155_THICK.life[4] == pytest.approx(72.4e-6, rel=5e-3)


def test_the_fit_recovers_a_law_and_its_scatter():
    temperature = np.repeat([1100.0, 1150, 1200], 4)
    stress = np.tile([40.0, 60, 80, 100], 3)
    scatter = np.array([2, 0.5, 0.5, 2, 1, 1, 1, 1, 0.5, 2, 2, 0.5])  # orthogonal to the fit
    rate = 1e9 * stress**5 * np.exp(-60000 / temperature) * scatter
    band = fit_band(temperature, stress, rate)
    assert band.exponent == pytest.approx(5, abs=0.02)
    assert band.activation == pytest.approx(60000, rel=1e-6)
    assert [band.low, band.high] == pytest.approx([0.5, 2], rel=0.02)


def test_the_stresses_of_an_elastic_tube_are_those_of_lame():
    # b = 2 a: the hoop stress is 5/3 of the pressure at the bore and 2/3 outside
    hoop, _, radial = steady_stress(2.0, 1.0, np.array([1.0, 2.0]))
    np.testing.assert_allclose(hoop, [5 / 3, 2 / 3])
    np.testing.assert_allclose(radial, [-1, 0], atol=1e-15)


@pytest.mark.parametrize("exponent", [1.0, 3.6, 6.3])
def test_the_steady_stresses_balance_the_pressure_and_give_the_bore_stress(exponent: float):
    tubes = N155_THICK
    radius = np.linspace(1, tubes.ratio[0], 2001)
    hoop, axial, radial = steady_stress(tubes.ratio[0], exponent, radius)
    np.testing.assert_allclose(radial[[0, -1]], [-1, 0], atol=1e-14)
    slope = np.gradient(radial, radius, edge_order=2)
    np.testing.assert_allclose(slope, (hoop - radial) / radius, rtol=1e-5)
    sides = (hoop - radial, hoop - axial, axial - radial)
    equivalent = np.sqrt(sum(side[0] ** 2 for side in sides) / 2)
    expected = bore_stress(tubes, exponent)[0] / tubes.pressure[0]
    assert equivalent == pytest.approx(expected, rel=1e-12)


@pytest.mark.parametrize("index", [0, 5, 12])
def test_a_long_run_settles_at_the_steady_rate_of_the_formula(index: int):
    band = fit_band(HAYNES_SHEET.temperature, HAYNES_SHEET.stress, HAYNES_SHEET.rate)
    twice = Tubes(*(a.copy() for a in HAYNES_HEAT_1))
    twice.life[index] *= 2
    first = bore_strain(HAYNES_HEAT_1, index, band, 1.0)
    second = bore_strain(twice, index, band, 1.0)
    stress = bore_stress(HAYNES_HEAT_1, band.exponent)[index]
    steady = band.mean(HAYNES_HEAT_1.temperature[index], stress) * HAYNES_HEAT_1.life[index]
    assert second - first == pytest.approx(steady, rel=1e-3)


def test_the_assumed_modulus_does_not_matter():
    band = fit_band(HAYNES_SHEET.temperature, HAYNES_SHEET.stress, HAYNES_SHEET.rate)
    for tubes, count in ((HAYNES_HEAT_1, 13), (HAYNES_HEAT_2, 53)):
        for index in range(0, count, 6):
            half, twice = (bore_strain(tubes, index, band, band.high, e) for e in (75e3, 300e3))
            assert half == pytest.approx(twice, rel=0.01)


def test_tubes_among_the_tests():
    tubes = Tubes(np.array([1150.0, 1150, 1300]), *np.ones((4, 3)))
    temperature = np.array([1100.0, 1100, 1200, 1200])
    inside = among(tubes, np.array([50.0, 20, 50]), temperature, np.array([40.0, 80, 40, 80]))
    assert inside.tolist() == [True, False, False]


def test_the_published_tubes_against_the_two_runs():
    band = fit_band(HAYNES_SHEET.temperature, HAYNES_SHEET.stress, HAYNES_SHEET.rate)
    for heat in (HAYNES_HEAT_1, HAYNES_HEAT_2):
        stress = bore_stress(heat, band.exponent)
        covered = among(heat, stress, HAYNES_SHEET.temperature, HAYNES_SHEET.stress)
        for index in np.flatnonzero(covered):
            measured = heat.bore_strain[index]
            assert measured >= bore_strain(heat, index, band, band.low)
            # one tube of 38 crept 3 % more than the fast run
            assert measured <= 1.031 * bore_strain(heat, index, band, band.high)
    thin = fit_band_to_tubes(N155_THIN)
    outside = [
        index
        for index in range(len(N155_THICK.life))
        if N155_THICK.bore_strain[index] > bore_strain(N155_THICK, index, thin, thin.high)
    ]
    assert N155_THICK.temperature[outside].tolist() == [1234, 1234]  # hotter than any thin tube


def test_a_solid_in_three_dimensions_has_the_form_of_the_paper():
    """Statement I1 against an ordinary finite element solution: a cube of six tetrahedra, clamped
    at one face, pulled at the other, with random creep strains in every element."""
    rng = np.random.default_rng(3)
    corners = np.array([[x, y, z] for x in (0, 1) for y in (0, 1) for z in (0, 1)], float)
    corners = corners + rng.uniform(-0.1, 0.1, corners.shape)
    elements = [[0, 1, 3, 7], [0, 3, 2, 7], [0, 2, 6, 7], [0, 6, 4, 7], [0, 4, 5, 7], [0, 5, 1, 7]]
    shear, bulk = 3.0, 7.0
    # stress and strain as xx, yy, zz, yz, xz, xy with engineering shear strains
    volume_change = np.array([1.0, 1, 1, 0, 0, 0])
    hooke = np.diag([2 * shear] * 3 + [shear] * 3) + (bulk - 2 / 3 * shear) * np.outer(
        volume_change, volume_change
    )
    strain_of, volumes = [], []
    for element in elements:
        shape = np.linalg.inv(np.column_stack([np.ones(4), corners[element]]))[1:]
        matrix = np.zeros((6, 24))
        for node, (dx, dy, dz) in zip(element, shape.T, strict=True):
            matrix[:, 3 * node : 3 * node + 3] = [
                [dx, 0, 0],
                [0, dy, 0],
                [0, 0, dz],
                [0, dz, dy],
                [dz, 0, dx],
                [dy, dx, 0],
            ]
        strain_of.append(matrix[:, 12:])  # nodes 0 to 3, the face x = 0, are clamped
        volumes.append(abs(np.linalg.det(corners[element][1:] - corners[element][0])) / 6)
    load = rng.normal(size=12)
    creep = rng.normal(size=(6, 6))

    # the ordinary solution: creep strains enter as initial strains
    stiffness = sum(v * b.T @ hooke @ b for v, b in zip(volumes, strain_of, strict=True))
    push = sum(v * b.T @ hooke @ c for v, b, c in zip(volumes, strain_of, creep, strict=True))
    moved = np.linalg.solve(stiffness, load + push)
    expected = np.concatenate(
        [hooke @ (b @ moved - c) for b, c in zip(strain_of, creep, strict=True)]
    )

    # the form of the paper: six entries for each element, the volume change and five shears, each
    # with one modulus. `mandel` turns engineering strains into components of equal weight,
    # and `split` is a rotation of those.
    mandel = np.diag([1, 1, 1] + [1 / np.sqrt(2)] * 3)
    split = np.linalg.qr(np.column_stack([volume_change, np.eye(6)[:, [0, 1, 3, 4, 5]]]))[0].T
    modulus = np.tile([3 * bulk] + [2 * shear] * 5, 6)
    modes = np.concatenate([split @ mandel @ b for b in strain_of])
    parts = np.concatenate([split @ mandel @ c for c in creep])
    structure = Structure(modulus * np.repeat(volumes, 6), modes)
    stress = modulus * (structure.elastic_stress(load) + structure.redistribution @ parts - parts)
    back = stress.reshape(6, 6) @ split @ mandel  # the stress components of each element
    np.testing.assert_allclose(back.ravel(), expected, atol=1e-10)
