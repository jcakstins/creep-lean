"""Published creep tests of bars with a carburised layer, and what they say about the layer.

The solid bars are from C. Eaton-Mckay, K. Yan, M. D. Callaghan and E. Jimenez-Melero, "Creep
performance of carburized 316H stainless steel at 550 °C", Journal of Nuclear Materials 558 (2022)
153329, doi:10.1016/j.jnucmat.2021.153329, read in the authors' accepted manuscript for Part II of
the series: minimum creep rates of its "High Mn" cast from its Table 4, depths from its Table 2.
Tests whose layer cracked on loading are left out. The hollow bar is the one test of the thesis that
`carburised` cites."""

from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from .carburised import EXPONENT, HOLLOW_BAR, HOLLOW_BAR_SLOWER, LAYER, amplification

DIAMETER = 7.0  # mm, of the solid bars

AS_RECEIVED = (
    (230.0, 1.4e-10),
    (240.0, 1.3e-10),
    (240.0, 1.6e-10),
    (260.0, 5.4e-10),
    (270.0, 6.9e-10),
    (280.0, 8.1e-10),
    (280.0, 6.2e-10),
    (300.0, 1.4e-9),
    (320.0, 3.7e-9),
    (320.0, 2.3e-9),
    (320.0, 2.7e-9),
    (320.0, 3.8e-9),
)
"""Bars without a layer: the stress in MPa and the lowest creep rate per second."""

CARBURISED = {
    0.138: (
        (200.0, 1.7e-11),
        (220.0, 4.2e-11),
        (240.0, 8.2e-11),
        (275.0, 2.7e-10),
        (296.0, 6.9e-10),
    ),
    0.034: ((240.0, 6.3e-11),),
}
"""The same for bars with layers of these depths in mm, to where the hardness is 1.2 times that
below."""


@dataclass(frozen=True)
class Bar:
    """A test: how much of the section was layer, how many times slower the bar crept than the metal
    alone, and the creep exponent of the metal."""

    name: str
    share: float
    slower: float
    exponent: float

    @property
    def layer_amplification(self) -> float:
        """The n (m - 1) of the layer, if the bar crept as statement O1 of `lean/Part7/Layer.lean`
        says: that of the bar over the share."""
        return amplification(self.slower, self.exponent) / self.share


def share_of_ring(outside: float, depth: float, inside: float = 0.0) -> float:
    """The share of a layer on the outside in the section of a round bar or tube, from radii."""
    return (outside**2 - (outside - depth) ** 2) / (outside**2 - inside**2)


def published_bars() -> list[Bar]:
    """All the tests. The metal of the solid bars creeps by the power law through the tests of bars
    without a layer."""
    stress, rate = np.log(np.array(AS_RECEIVED)).T
    exponent, constant = np.polyfit(stress, rate, 1)
    inside, outside = HOLLOW_BAR
    hollow = Bar("hollow", share_of_ring(outside, LAYER, inside), HOLLOW_BAR_SLOWER, EXPONENT)
    solid = [
        Bar(
            "solid",
            share_of_ring(DIAMETER / 2, depth),
            float(np.exp(constant + exponent * np.log(load)) / measured),
            float(exponent),
        )
        for depth, tests in CARBURISED.items()
        for load, measured in tests
    ]
    return [hollow, *solid]
