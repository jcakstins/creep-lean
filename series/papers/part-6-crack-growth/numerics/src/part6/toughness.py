"""Measured toughness of Type 316 steel and of similar steels and welds.

Each value is the J integral at the start of tearing, in kJ/m². The Hanford report gives it at an
offset of 0.15 mm and the tests on the steam header at 0.2 mm.
"""

from typing import NamedTuple


class Measured(NamedTuple):
    material: str
    state: str
    test_temperature: int  # °C, 20 for room temperature
    j: float
    source: str


# Huang (1995), Table 3: compact specimens of 7.6 mm (316 and 16-8-2) and 25.4 mm (308), tested at
# the temperature at which they were aged. Mehmanparast and Davies (2018), Section 6: side-grooved
# compact specimens of 25 mm from a steam header after service. The last two were first compressed
# by 8 % at room temperature.
MEASURED = (
    Measured("Type 316 pipe", "new", 482, 549, "huang1995"),
    Measured("Type 316 pipe", "aged 100 000 h", 482, 395, "huang1995"),
    Measured("16-8-2 weld", "aged 100 000 h", 482, 114, "huang1995"),
    Measured("Type 308 weld", "aged 100 000 h", 427, 103, "huang1995"),
    Measured("Type 316H header", "after service", 20, 250, "mehmanparast2018"),
    Measured("Type 316H header", "crept by 5 %", 20, 160, "mehmanparast2018"),
    Measured("Type 316H header", "crept crack tip", 20, 30, "mehmanparast2018"),
)

LOWEST = min(row.j for row in MEASURED)
# The lowest value was measured at room temperature. Half of it is taken as an estimate for 550 °C.
CAUTIOUS = LOWEST / 2
