"""Part III: creep damage through a carburised layer on a test bar.

    damage      creep damage in each bar, and a layer that hardens under load
    round_bar   a round bar with a layer, with its radial and hoop stresses
    rings       the solver for concentric rings behind it
    multiaxial  Spindler's factor from uniaxial to multiaxial ductility

Units: stress in MPa, time in hours, strain as a fraction, temperature in °C, length in mm.
"""

from .damage import (
    creep_strain_from_measured,
    harden_under_load,
    smde_ductility,
    smde_steady_damage_rates,
    strain_damage,
)
from .multiaxial import (
    spindler_factor,
)
from .rings import (
    RingHistory,
    creep_rings,
    plastic_loading,
)
from .round_bar import (
    creep_round_bar,
    load_round_bar,
    round_bar_rings,
)

__all__ = [
    "RingHistory",
    "creep_rings",
    "creep_round_bar",
    "creep_strain_from_measured",
    "harden_under_load",
    "load_round_bar",
    "plastic_loading",
    "round_bar_rings",
    "smde_ductility",
    "smde_steady_damage_rates",
    "spindler_factor",
    "strain_damage",
]
