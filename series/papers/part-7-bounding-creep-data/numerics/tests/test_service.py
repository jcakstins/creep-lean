"""Part VII: service in dwells, and one dwell of a bar (statements Q2 and Q4)."""

import numpy as np
import pytest

from part7.materials import Band
from part7.one_run import on_section
from part7.service import dwell_creep, service
from part7.structure import Structure

STEEL = {"exponent": 5.0, "modulus": 1000.0}


def test_loads_come_on_stay_and_go_off():
    times, share = service(3, 100.0, moving=2.0, steps=(4, 5))
    assert times[0] == 0
    assert times[-1] == pytest.approx(3 * 102 + 2 * 2)
    assert np.all(np.diff(times) > 0)
    on = np.diff(times)[(share[1:] == 1) & (share[:-1] == 1)]
    assert on.sum() == pytest.approx(300)
    assert (share == 0).sum() == 3
    assert np.abs(np.diff(share)).max() == pytest.approx(0.25)


def test_a_dead_load_creeps_at_one_rate():
    creep = dwell_creep(100, np.array([0, 10]), 1e-3, follow_up=np.inf, **STEEL)
    assert creep == pytest.approx([0, 0.01])


@pytest.mark.parametrize("follow_up", [1.0, 3.0])
def test_a_held_bar_creeps_as_two_bars_in_a_row(follow_up: float):
    """An elastic bar of `follow_up` - 1 times the length holds the first one."""
    stress, rate, hours = 100.0, 1e-3, np.linspace(0, 1, 401) ** 3 * 200
    # the creep strain, and with it the stress, in units in which the pair has the modulus 1
    stiffness = STEEL["modulus"] / follow_up
    held = Structure(np.array([1.0]), np.zeros((1, 0)))
    one = on_section(
        held,
        np.zeros((len(hours), 0)),
        Band(STEEL["exponent"], 1.0, rate * stiffness / stress),
        hours,
        mismatch=np.full((len(hours), 1), -1.0),
        harm=np.array([stress / stiffness]),
    )
    exact = dwell_creep(stress, hours, rate, follow_up=follow_up, **STEEL)
    assert one.run(1.0).value == pytest.approx(exact[-1], rel=1e-4)


def test_fast_creep_is_the_same_dwell_sooner():
    """Q4, and Q2: the work of the stress on the creep is less than the energy at the start."""
    hours = np.linspace(0, 500, 20001)
    slow = dwell_creep(100, 4 * hours, 1e-3, follow_up=2.0, **STEEL)
    fast = dwell_creep(100, hours, 4e-3, follow_up=2.0, **STEEL)
    assert fast == pytest.approx(slow)
    stress = 100 - STEEL["modulus"] / 2 * fast
    work = np.sum((stress[1:] + stress[:-1]) / 2 * np.diff(fast))
    energy = 2 * np.array([100, stress[-1]]) ** 2 / STEEL["modulus"] / 2  # at the start and the end
    assert work == pytest.approx(energy[0] - energy[1], rel=1e-5)
