"""A test bar above the yield stress of its metal, against the bound for metal that flows again."""

import numpy as np
import pytest

from part7.carburised import BULK_MODULUS, BULK_YIELD, LAYER_MODULUS
from part8.bars import Bars

HOURS = np.concatenate([[0.0], np.geomspace(1e-3, 2.5e5, 300)])


@pytest.mark.parametrize("tension", [150.0, 200.0, 230.0])
@pytest.mark.parametrize("hardening", [2000.0, 20000.0])
def test_the_metal_that_flows_again_adds_no_more_than_it_had_still_to_flow(tension, hardening):
    """W25."""
    bars = Bars(tension, 1 / 12, hardening)
    before, under = bars.run(HOURS, before=True), bars.run(HOURS, before=False)
    apart = np.max(before.creep - under.creep)
    assert np.all(under.stress <= before.stress + 1e-6)
    assert apart <= bars.elastic + bars.still_to_flow
    assert np.max(before.plastic) - before.plastic[0] <= bars.still_to_flow + 1e-12


def test_plastic_flow_can_take_the_layer_past_the_bound_for_a_metal_that_only_creeps():
    bars = Bars(200.0, 1 / 12, 2000.0)
    before, under = bars.run(HOURS, before=True), bars.run(HOURS, before=False)
    assert np.max(before.creep - under.creep) > 3 * bars.elastic


def test_below_the_yield_stress_the_bars_start_with_one_elastic_strain():
    """Eq. for a layer that is there before the load, and s (1 / E_B - 1 / E_L) for the bound."""
    share, tension = 0.2, 0.8 * BULK_YIELD
    bars = Bars(tension, share, 5000.0)
    stiff = share * LAYER_MODULUS + (1 - share) * BULK_MODULUS
    assert bars.start == pytest.approx(LAYER_MODULUS / stiff * tension, rel=1e-10)
    assert bars.elastic == pytest.approx(
        bars.steady * (1 / BULK_MODULUS - 1 / LAYER_MODULUS), rel=1e-10
    )
    assert bars.still_to_flow == 0


def test_the_metal_stays_on_its_hardening_line_while_it_flows():
    bars = Bars(200.0, 1 / 12, 5000.0)
    end = bars.run(HOURS, before=True)
    metal = bars.metal(end.stress[-1])
    assert metal == pytest.approx(BULK_YIELD + 5000.0 * end.plastic[-1], rel=1e-5)
    assert end.plastic[-1] > end.plastic[0]
