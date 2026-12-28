"""A wall of Type 316H steel at 550 °C with a carburised layer on one face, whose creep rates are
only known to lie in a band.

The values are those of J. Cakstins, "Effect of a pressurised CO2 environment on deformation and
failure behaviour of Type 316H steel under creep conditions", PhD thesis, University of
Manchester, 2020 (cited below as the thesis), as Part II of the series lists them. The thesis
takes the layer's creep rate from one creep test and asks for a model that covers the
uncertainty. `Wall` takes a factor of scatter for the metal and one for the layer about these
values, and inside them the rate may change with depth and time in any way."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np
from scipy.integrate import solve_ivp

from .materials import Band
from .one_run import OneRun, on_section
from .structure import Structure
from .yielding import Metal

EXPONENT = 10.18  # thesis Eq. 5.1
RATE = 8.876e-35 * 3600 * 200**EXPONENT  # per hour at 200 MPa, thesis Eq. 5.1
STRESS = 200.0  # MPa
LAYER_SLOWER = 22.0  # thesis Eq. 2.33, from one test
BULK_MODULUS, LAYER_MODULUS = 157e3, 205e3  # MPa, thesis Eq. 4.8 and Section 2.2.4
BULK_DUCTILITY, LAYER_DUCTILITY = 0.026, 0.0075  # lower bounds, thesis Section 3.5
BULK_YIELD, LAYER_YIELD = 131.0, 400.0  # MPa, 0.2 % proof stresses, thesis Section 2.2.4
LAYER = 0.25  # mm, thesis Section 2.2.4
POISSON, EXPANSION = 0.3, 18e-6  # Poisson's ratio and the thermal strain per °C, assumed
HOLLOW_BAR = (3.0, 3.5)  # mm, the radii of the bar of that one test, thesis Section 2.2.4
HOLLOW_BAR_SLOWER = 6.4  # its creep rate under the metal's, at 260 MPa, thesis Section 2.2.4
SCATTER = 2.0  # of the metal below the layer, assumed
OPEN = LAYER_SLOWER * SCATTER
"""The scatter of the layer that lets it creep at any rate from that of the fastest metal down to as
far below the measured value. A layer that forms during service is one of these materials."""


def homogeneous_rate(stress: float) -> float:
    """The creep rate per hour of the metal below the layer, by the law of the thesis."""
    return RATE * (stress / STRESS) ** EXPONENT


def layer_from_bulk_strain(tension: float, hours: float, bulk: float, layer: float) -> float:
    """The creep strain of a thin layer that is calculated after the bulk: the bulk creeps at the
    steady tension in MPa as if it had no layer, and the layer follows its total strain, with its
    own modulus and creep law. `bulk` and `layer` are the creep rates of the two over the usual one
    of the bulk at the same stress."""
    strain_rate = bulk * homogeneous_rate(tension)

    def creep_rate(_: float, creep: np.ndarray, total: np.ndarray) -> np.ndarray:
        return layer * homogeneous_rate(LAYER_MODULUS * (total - creep))

    found = solve_ivp(
        lambda t, creep: creep_rate(t, creep, tension / BULK_MODULUS + strain_rate * t),
        (0, hours),
        [0.0],
        method="LSODA",
        rtol=1e-9,
        atol=1e-13,
    )
    return float(found.y[0, -1])


def temperature_difference(stress: float) -> float:
    """The difference in °C between the faces of a plate that can stretch but not bend, for this
    elastic stress in MPa at its faces: 2 (1 - nu) stress / (E alpha)."""
    return 2 * (1 - POISSON) * stress / (BULK_MODULUS * EXPANSION)


def amplification(slower: float, exponent: float = EXPONENT) -> float:
    """n (m - 1) of statements O1 and O3 of `lean/Part7/Layer.lean`: how strongly a thin layer that
    creeps this many times slower than the metal acts on a wall."""
    return exponent * (slower ** (1 / exponent) - 1)


@dataclass(frozen=True)
class Wall:
    """A strip of the wall of unit width under a tension in MPa. It stays straight, as the wall
    of a tube does under an axial load, or it is free to bend. `scatter` is the factor either way
    on the creep rate of the metal below the layer, `layer_scatter` that on the layer, whose middle
    is `layer_slower` times slower."""

    tension: float
    straight: bool
    scatter: float = SCATTER
    layer_scatter: float = OPEN
    thickness: float = 3.0
    slices: tuple[int, int] = (4, 20)  # in the layer and below it
    layer_modulus: float = LAYER_MODULUS
    layer_slower: float = LAYER_SLOWER

    @property
    def depth(self) -> np.ndarray:
        """The middle of each slice, in mm below the carburised face."""
        layer, below = self.slices
        edges = np.concatenate(
            [np.linspace(0, LAYER, layer + 1), np.linspace(LAYER, self.thickness, below + 1)[1:]]
        )
        return (edges[1:] + edges[:-1]) / 2

    @property
    def share(self) -> np.ndarray:
        layer, below = self.slices
        parts = [np.full(layer, LAYER / layer), np.full(below, (self.thickness - LAYER) / below)]
        return np.concatenate(parts) / self.thickness

    @property
    def in_layer(self) -> np.ndarray:
        return self.depth < LAYER

    @property
    def stiffness(self) -> np.ndarray:
        """The modulus in units of that of the metal below the layer."""
        return np.where(self.in_layer, self.layer_modulus / BULK_MODULUS, 1.0)

    @property
    def ductility(self) -> np.ndarray:
        return np.where(self.in_layer, LAYER_DUCTILITY, BULK_DUCTILITY)

    def structure(self) -> Structure:
        """The section in the variables stress / sqrt(modulus) and strain * sqrt(modulus), in
        which every slice has the modulus 1 and work is unchanged."""
        modes = [np.ones_like(self.depth), 1 - 2 * self.depth / self.thickness]
        shapes = np.column_stack(modes[:1] if self.straight else modes)
        return Structure(self.share, np.sqrt(self.stiffness)[:, None] * shapes)

    def band(self) -> Band:
        middle = np.where(self.in_layer, 1 / self.layer_slower, 1.0)
        return Band(
            EXPONENT,
            np.where(self.in_layer, self.layer_scatter, self.scatter),
            middle * self.stiffness ** ((EXPONENT + 1) / 2),
        )

    def damage(
        self,
        where: np.ndarray,
        times: np.ndarray,
        *,
        share: np.ndarray | float = 1.0,
        thermal: float = 0.0,
        yields: bool = False,
    ) -> OneRun:
        """The question: the mean creep damage of these slices after the last of the times, in
        hours. The tension and the thermal stress are there by their `share` at each time.
        `thermal` is the elastic stress in MPa that a temperature difference across the wall gives
        to the carburised face of a straight wall without a layer, and with the other sign to the
        other face. The metal and the layer yield at their usual stresses, or not at all."""
        unit, root = STRESS / BULK_MODULUS, np.sqrt(self.stiffness)
        load = np.zeros(1 if self.straight else 2)
        load[0] = self.tension / STRESS
        harm = where / (self.share @ where) * unit / root / self.ductility
        share = np.broadcast_to(share, len(times))
        limits = np.where(self.in_layer, LAYER_YIELD, BULK_YIELD) / STRESS / root
        return on_section(
            self.structure(),
            np.outer(share, load),
            self.band(),
            times * RATE / unit,
            harm=harm,
            metal=Metal(limits, limits) if yields else None,
            mismatch=np.outer(
                share, -thermal / STRESS * (1 - 2 * self.depth / self.thickness) * root
            ),
        )
