"""What a finite element program does when a modulus grows under stress: one cube in CalculiX
(https://www.calculix.de), stretched to 100 MPa and then held while its modulus grows by 30 %.

CalculiX, like Abaqus, multiplies the modulus of the instant by the whole elastic strain. A user can
still have stiffness that forms free of stress: the strain f of `symbolic/stiffness.py`, which here
is an expansion that comes with the modulus."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

import numpy as np

SOFT, STIFF, POISSON = 100000.0, 130000.0, 0.3  # MPa, MPa
STRETCH = 0.001


def _cube(formation_strain: float) -> str:
    """The input file. The temperature 0 stands for the metal before, 1 for the metal after."""
    corners = [
        (0, 0, 0),
        (1, 0, 0),
        (1, 1, 0),
        (0, 1, 0),
        (0, 0, 1),
        (1, 0, 1),
        (1, 1, 1),
        (0, 1, 1),
    ]
    nodes = "\n".join(f"{k}, {x}, {y}, {z}" for k, (x, y, z) in enumerate(corners, 1))
    sides = -POISSON * formation_strain
    return f"""*NODE, NSET=ALL
{nodes}
*ELEMENT, TYPE=C3D8, ELSET=CUBE
1, 1, 2, 3, 4, 5, 6, 7, 8
*NSET, NSET=LEFT
1, 4, 5, 8
*NSET, NSET=RIGHT
2, 3, 6, 7
*NSET, NSET=FRONT
1, 2, 5, 6
*NSET, NSET=BASE
1, 2, 3, 4
*MATERIAL, NAME=METAL
*ELASTIC
{SOFT}, {POISSON}, 0
{STIFF}, {POISSON}, 1
*EXPANSION, TYPE=ORTHO, ZERO=0
{formation_strain:.12g}, {sides:.12g}, {sides:.12g}
*SOLID SECTION, ELSET=CUBE, MATERIAL=METAL
*INITIAL CONDITIONS, TYPE=TEMPERATURE
ALL, 0
*BOUNDARY
LEFT, 1
FRONT, 2
BASE, 3
*STEP
*STATIC
*BOUNDARY
RIGHT, 1, 1, {STRETCH}
*TEMPERATURE
ALL, 0
*EL PRINT, ELSET=CUBE
S
*END STEP
*STEP
*STATIC
*TEMPERATURE
ALL, 1
*EL PRINT, ELSET=CUBE
S
*END STEP
"""


def stresses(*, forms_free_of_stress: bool) -> tuple[float, float]:
    """The stress of the cube in MPa before and after its modulus grows, from CalculiX."""
    formation = (1 / SOFT - 1 / STIFF) * SOFT * STRETCH if forms_free_of_stress else 0.0
    with tempfile.TemporaryDirectory() as folder:
        Path(folder, "job.inp").write_text(_cube(formation), encoding="ascii")
        subprocess.run(["ccx", "job"], cwd=folder, check=True, capture_output=True, timeout=60)
        printed = Path(folder, "job.dat").read_text(encoding="ascii")
    # a line for an integration point: the element, which is 1, the point, and the stresses
    before, after = (
        np.mean(
            [float(line.split()[2]) for line in table.splitlines() if line.split()[:1] == ["1"]]
        )
        for table in printed.split("stresses")[1:]
    )
    return float(before), float(after)
