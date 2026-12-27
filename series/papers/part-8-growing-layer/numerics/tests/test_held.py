"""How a finite element program treats a modulus that grows under stress."""

import pytest

from part8.held import SOFT, STIFF, STRETCH, stresses


def test_calculix_multiplies_the_new_modulus_by_the_whole_elastic_strain():
    before, after = stresses(forms_free_of_stress=False)
    assert before == pytest.approx(SOFT * STRETCH, rel=1e-6)
    assert after == pytest.approx(STIFF * STRETCH, rel=1e-6)


def test_the_formation_strain_keeps_the_stress_in_calculix():
    before, after = stresses(forms_free_of_stress=True)
    assert after == pytest.approx(before, rel=1e-6)
