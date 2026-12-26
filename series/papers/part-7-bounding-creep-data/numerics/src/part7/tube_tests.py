"""Published creep tests of tubes under internal pressure, and of sheet, by NASA.

Haynes 25: K. H. Gumto, "Creep-rupture tests of internally pressurized Haynes alloy no. 25 tubes",
NASA TM X-2346 (1971), https://ntrs.nasa.gov/citations/19710022667. Tubes of two heats: its Table
II. Sheet: its Table IV, which collects tests from two earlier reports on other heats.

N-155: R. E. Morris, "Creep-rupture data for welded N-155 tubes", NASA TN D-5195 (1969),
https://ntrs.nasa.gov/citations/19690014353, Table II, the tests at constant temperature. The two
tube sizes came from different heats. Two tubes without a measured strain are left out.

The tables were read from scans by eye. For Haynes 25 every row was checked against the strains and
rates that the report derives from it: all agree to 0.1 %. In the N-155 table three printed rates
differ from strain over life by 7 to 9 %; the strains and lives are used here.

Every test ran to failure. The one strain that was measured is the strain at failure, so a creep
rate from these tests is an average over the whole life. Both reports reduce their data in this way.
"""

from __future__ import annotations

from typing import NamedTuple

import numpy as np

_MPA_PER_KSI = 6.894757


class Tubes(NamedTuple):
    """Tube tests, one array entry for each tube."""

    temperature: np.ndarray  # K
    pressure: np.ndarray  # MPa
    life: np.ndarray  # h
    ratio: np.ndarray  # outside over inside diameter
    outside_strain: np.ndarray  # growth of the outside diameter at failure

    @property
    def bore_strain(self) -> np.ndarray:
        """The equivalent creep strain at the bore at failure: `2 / sqrt(3)` times the hoop strain,
        which is `ratio**2` times that at the outside (`H1` in `lean/Part7/Tube.lean`)."""
        return 2 / np.sqrt(3) * self.ratio**2 * self.outside_strain


class Tension(NamedTuple):
    """Tensile creep tests, one array entry for each specimen."""

    temperature: np.ndarray  # K
    stress: np.ndarray  # MPa
    life: np.ndarray  # h
    strain: np.ndarray  # at failure

    @property
    def rate(self) -> np.ndarray:
        """Strain at failure over life, per hour."""
        return self.strain / self.life


# temperature K, pressure ksi, life h, outside diameter in before and after, wall in
_HAYNES_HEAT_1 = (
    (1144.3, 1.40, 2173, 0.3781, 0.3923, 0.0255),
    (1144.3, 1.40, 2279, 0.3781, 0.3926, 0.0253),
    (1172.0, 0.90, 2412, 0.3780, 0.3919, 0.0252),
    (1199.8, 0.60, 4609, 0.3780, 0.3972, 0.0250),
    (1199.8, 0.60, 4084, 0.3781, 0.3916, 0.0251),
    (1199.8, 0.80, 1826, 0.3780, 0.3900, 0.0249),
    (1199.8, 0.80, 2056, 0.3784, 0.3944, 0.0251),
    (1199.8, 0.90, 1063, 0.3784, 0.3946, 0.0251),
    (1199.8, 0.90, 1082, 0.3784, 0.3942, 0.0251),
    (1199.8, 1.00, 769, 0.3781, 0.3944, 0.0252),
    (1199.8, 1.00, 770, 0.3780, 0.3955, 0.0253),
    (1199.8, 1.20, 434, 0.3783, 0.4033, 0.0250),
    (1199.8, 1.20, 385, 0.3783, 0.3965, 0.0250),
)
_HAYNES_HEAT_2 = (
    (1098.7, 1.80, 1063, 0.3784, 0.3870, 0.0251),
    (1098.7, 1.80, 957, 0.3787, 0.3855, 0.0251),
    (1098.7, 1.80, 1025, 0.3785, 0.3872, 0.0252),
    (1098.7, 1.80, 962, 0.3782, 0.3843, 0.0251),
    (1122.0, 1.80, 582, 0.3791, 0.3888, 0.0250),
    (1122.0, 1.80, 513, 0.3787, 0.3867, 0.0249),
    (1122.0, 1.50, 1160, 0.3792, 0.3854, 0.0249),
    (1122.0, 1.50, 1047, 0.3790, 0.3863, 0.0249),
    (1133.1, 1.50, 581, 0.3790, 0.3883, 0.0252),
    (1133.1, 1.50, 464, 0.3786, 0.3874, 0.0251),
    (1133.1, 1.80, 264, 0.3785, 0.3892, 0.0251),
    (1133.1, 1.80, 297, 0.3786, 0.3891, 0.0251),
    (1138.7, 1.20, 921, 0.3785, 0.3859, 0.0253),
    (1138.7, 1.20, 900, 0.3785, 0.3866, 0.0252),
    (1144.3, 1.30, 498, 0.3784, 0.3873, 0.0250),
    (1144.3, 1.30, 478, 0.3783, 0.3875, 0.0251),
    (1144.3, 1.40, 469, 0.3785, 0.3876, 0.0249),
    (1144.3, 1.40, 419, 0.3785, 0.3847, 0.0251),
    (1144.3, 1.40, 506, 0.3786, 0.3879, 0.0250),
    (1144.3, 1.40, 520, 0.3781, 0.3868, 0.0248),
    (1144.3, 1.40, 479, 0.3788, 0.3864, 0.0250),
    (1144.3, 1.40, 550, 0.3781, 0.3866, 0.0249),
    (1144.3, 1.60, 292, 0.3785, 0.3884, 0.0250),
    (1144.3, 1.60, 312, 0.3788, 0.3865, 0.0251),
    (1149.8, 1.00, 936, 0.3786, 0.3884, 0.0250),
    (1149.8, 1.00, 1308, 0.3785, 0.3855, 0.0250),
    (1149.8, 1.80, 187, 0.3792, 0.3905, 0.0250),
    (1149.8, 1.80, 215, 0.3786, 0.3895, 0.0250),
    (1160.9, 1.20, 1080, 0.3784, 0.3891, 0.0251),
    (1160.9, 1.20, 1105, 0.3784, 0.3873, 0.0250),
    (1160.9, 1.50, 192, 0.3785, 0.3890, 0.0252),
    (1160.9, 1.50, 200, 0.3784, 0.3907, 0.0250),
    (1172.0, 0.80, 946, 0.3789, 0.3865, 0.0248),
    (1172.0, 0.80, 730, 0.3786, 0.3865, 0.0251),
    (1172.0, 0.80, 1305, 0.3788, 0.3851, 0.0250),
    (1172.0, 0.80, 1185, 0.3790, 0.3856, 0.0249),
    (1172.0, 0.90, 653, 0.3784, 0.3865, 0.0252),
    (1172.0, 0.90, 716, 0.3783, 0.3872, 0.0253),
    (1172.0, 0.90, 737, 0.3782, 0.3862, 0.0255),
    (1172.0, 1.00, 400, 0.3787, 0.3872, 0.0251),
    (1172.0, 1.00, 430, 0.3785, 0.3857, 0.0250),
    (1172.0, 1.20, 368, 0.3786, 0.3864, 0.0249),
    (1172.0, 1.20, 347, 0.3787, 0.3891, 0.0250),
    (1188.7, 0.80, 476, 0.3784, 0.3864, 0.0250),
    (1188.7, 0.80, 484, 0.3785, 0.3868, 0.0250),
    (1188.7, 0.80, 454, 0.3787, 0.3873, 0.0251),
    (1188.7, 0.80, 478, 0.3785, 0.3869, 0.0251),
    (1199.8, 0.90, 340, 0.3781, 0.3899, 0.0250),
    (1199.8, 0.90, 315, 0.3784, 0.3875, 0.0250),
    (1199.8, 1.00, 196, 0.3785, 0.3882, 0.0249),
    (1199.8, 1.00, 186, 0.3786, 0.3876, 0.0250),
    (1199.8, 1.20, 144, 0.3786, 0.3881, 0.0248),
    (1199.8, 1.20, 148, 0.3783, 0.3876, 0.0251),
)
# temperature K, stress ksi, life h, strain at failure
_HAYNES_SHEET = (
    (1088.7, 14, 2850, 0.04),
    (1088.7, 18, 389, 0.15),
    (1088.7, 18, 324, 0.11),
    (1088.7, 19, 431, 0.2),
    (1088.7, 21.5, 269, 0.17),
    (1088.7, 24, 109, 0.17),
    (1144.3, 8, 1671, 0.06),
    (1144.3, 10, 582, 0.1),
    (1144.3, 12, 506, 0.076),
    (1144.3, 14, 186, 0.1),
    (1144.3, 15, 139, 0.19),
    (1144.3, 18, 52, 0.175),
    (1199.8, 6, 569, 0.06),
    (1199.8, 8, 283, 0.13),
    (1199.8, 10, 123, 0.13),
    (1199.8, 12, 76, 0.1),
    (1255.4, 4, 686, 0.04),
    (1255.4, 5, 269, 0.04),
    (1255.4, 6, 198, 0.07),
    (1088.7, 20, 438, 0.15),
    (1088.7, 25, 128, 0.21),
    (1088.7, 35, 9, 0.28),
    (1172.0, 10, 324, 0.06),
    (1172.0, 15, 36, 0.16),
    (1172.0, 20, 11, 0.2),
    (1172.0, 25, 2, 0.24),
    (1088.7, 15, 752, 0.05),
    (1088.7, 20, 90, 0.06),
    (1088.7, 25, 20, 0.075),
    (1088.7, 30, 5, 0.105),
    (1255.4, 5, 420, 0.035),
    (1255.4, 6, 165, 0.04),
    (1255.4, 8, 30, 0.09),
    (1255.4, 10, 12, 0.09),
    (1255.4, 13, 2, 0.135),
    (1255.4, 4.5, 970, 0.25),
    (1088.7, 24, 57, 0.12),
    (1088.7, 24, 25, 0.17),
    (1088.7, 24, 58, 0.13),
    (1088.7, 24, 38, 0.32),
)
# temperature K, pressure MPa, life h, growth of the outside diameter in %
_N155_THIN = (  # outside diameter 0.375 in, wall 0.025 in
    (1144, 7.61, 410, 5.85),
    (1144, 7.61, 385, 5.05),
    (1152, 5.52, 1047, 5.98),
    (1152, 5.52, 1003, 5.04),
    (1152, 5.52, 1068, 6.12),
    (1152, 5.52, 1017, 5.51),
    (1061, 12.41, 1857, 5.38),
    (1061, 12.41, 1762, 6.70),
    (1061, 12.41, 1619, 4.76),
    (1222, 3.10, 420, 4.87),
    (1153, 5.52, 1060, 4.21),
    (1153, 5.52, 1094, 6.32),
    (1153, 7.58, 280, 8.02),
    (1153, 7.58, 282, 5.40),
    (1214, 3.25, 545, 3.78),
    (1214, 3.25, 581, 6.65),
    (1214, 4.94, 140, 3.89),
    (1214, 4.94, 147, 5.61),
)
_N155_THICK = (  # outside diameter 0.250 in, wall 0.048 in
    (1178, 12.41, 1223, 2.78),
    (1178, 12.41, 1137, 2.79),
    (1178, 12.41, 1121, 2.75),
    (1178, 12.41, 1246, 2.67),
    (1214, 8.14, 1381, 3.30),
    (1214, 8.14, 1347, 3.18),
    (1214, 8.14, 1360, 3.06),
    (1234, 8.14, 590, 3.38),
    (1234, 8.14, 623, 3.54),
    (1234, 12.41, 138, 2.47),
    (1234, 12.41, 157, 2.90),
)


def _haynes(rows: tuple) -> Tubes:
    temperature, pressure, life, before, after, wall = np.array(rows).T
    ratio = before / (before - 2 * wall)
    return Tubes(temperature, pressure * _MPA_PER_KSI, life, ratio, after / before - 1)


def _n155(rows: tuple, outside: float, wall: float) -> Tubes:
    temperature, pressure, life, percent = np.array(rows).T
    ratio = np.full(len(rows), outside / (outside - 2 * wall))
    return Tubes(temperature, pressure, life, ratio, percent / 100)


def _haynes_sheet() -> Tension:
    temperature, stress, life, strain = np.array(_HAYNES_SHEET).T
    return Tension(temperature, stress * _MPA_PER_KSI, life, strain)


HAYNES_SHEET = _haynes_sheet()
HAYNES_HEAT_1 = _haynes(_HAYNES_HEAT_1)  # heat L1-1592
HAYNES_HEAT_2 = _haynes(_HAYNES_HEAT_2)  # heat L3-1637
N155_THIN = _n155(_N155_THIN, 0.375, 0.025)
N155_THICK = _n155(_N155_THICK, 0.250, 0.048)
