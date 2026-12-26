"""The one-run bound for a model in an input file of CalculiX (https://www.calculix.de), the open
finite element program. Its files have the form of those of Abaqus.

CalculiX computes the elastic stresses under the load. The rest needs only the mesh, because the
bound holds for the very equations that CalculiX solves: the same strain-displacement matrices,
integration points and Hooke's law. CalculiX can then run any material of the band by itself, and no
such run may pass the bound.

Nodes, elements, sets, supports and loads go back to CalculiX as they stand in the file. What this
module reads from them it checks: the elastic displacements must come out as in CalculiX. The file
may have several materials, each on its own set of elements, such as a layer or a weld.

Units are those of the input file, for example N, mm, MPa and h."""

from __future__ import annotations

import itertools
import os
import re
import subprocess
import tempfile
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from functools import cached_property
from pathlib import Path
from typing import NamedTuple

import numpy as np

from .materials import Band
from .one_run import OneRun
from .solid import DEVIATOR, Solid

NORTON_CONSTANT = 1e-10
"""The least constant of Norton's law in a creep run, by the choice of the unit of time. CalculiX
2.21 takes any constant below 1e-20 as 1e-20, without a warning (`incplas_lin.f`, line 104), and in
MPa and h many steels have less."""

LONGEST_NUMBER = 20
"""The characters of a number that CalculiX 2.21 reads. It drops the rest without a warning, and
with it an exponent: 6.123233995736766e-17 becomes 0.61."""

TIGHT = ("*CONTROLS, PARAMETERS=FIELD", "1e-6, 1e-6, , , 1e-6")
"""How well the forces of each increment of a run with creep or yield must balance, as a share of
them, and how little the last correction may change. By itself CalculiX stops at 0.5 % and 1 %."""

_MESH = {"NODE", "ELEMENT", "NSET", "ELSET", "SURFACE"}
_LOADS = {"CLOAD", "DLOAD", "DSLOAD"}
_REPLACED = {"HEADING", "MATERIAL", "ELASTIC", "SOLID SECTION", "STEP", "STATIC", "END STEP"}
_OUTPUT = {"NODE PRINT", "EL PRINT", "NODE FILE", "EL FILE", "NODE OUTPUT", "ELEMENT OUTPUT"}
# CalculiX lists the shears as xy, xz, yz
_ORDER, _SHEAR = [0, 1, 2, 5, 4, 3], np.array([1, 1, 1, *[np.sqrt(2)] * 3])
_TITLE = re.compile(r"^ (displacements|stresses|strains) \(.*\) *for set \S+ and time +(\S+)$")
_LONG = re.compile(rf"(?=[-+.\dDE]{{{LONGEST_NUMBER + 1},}}$)[-+.]?\d")
_HEADING = re.compile(r"^\s*(S T E P +\d+|INCREMENT +\d+)?\s*$")


class Block(NamedTuple):
    """A keyword of an input file with its options, the entries of its data lines, and its text."""

    keyword: str
    options: dict[str, str]
    lines: list[list[str]]
    text: list[str]

    def rows(self, length: int) -> np.ndarray:
        """The entries as a table, whose rows may go over several lines of the file."""
        return np.array([entry for line in self.lines for entry in line]).reshape(-1, length)


def _number(value: float) -> str:
    """The number with 12 digits, which is at most 19 characters."""
    return f"{value:.12g}"


def read_blocks(text: str) -> list[Block]:
    blocks: list[Block] = []
    for line in text.splitlines():
        if line.startswith("**") or not line.strip():
            continue
        parts = [part.strip().upper() for part in line.split(",")]
        if line.startswith("*"):
            pairs = (option.partition("=") for option in parts[1:] if option)
            options = {key.strip(): value.strip() for key, _, value in pairs}
            blocks.append(Block(parts[0][1:], options, [], [line]))
        else:
            blocks[-1].lines.append([part for part in parts if part])
            blocks[-1].text.append(line)
    return blocks


class Law(NamedTuple):
    """Von Mises creep with scatter. In the middle of the band an element creeps at `rate` times the
    `middle` of `band` at the equivalent stress `stress`. The exponent is that of `band`, and so is
    the factor. Middle and factor are one number for all integration points or one for each."""

    band: Band
    rate: float
    stress: float


class History(NamedTuple):
    """A creep run of CalculiX: at each time the displacements that no support holds and the creep
    strains at the integration points."""

    displacements: np.ndarray
    creep: np.ndarray


class Printed(NamedTuple):
    """What CalculiX prints at one time. Displacements are those that no support holds."""

    time: float
    displacements: np.ndarray
    stress: np.ndarray
    strain: np.ndarray


@dataclass(frozen=True)
class Model:
    """An input file with one elastic step: tetrahedra of isotropic materials, supports that hold
    nodes at zero, and a steady load. A file with anything else is refused."""

    blocks: tuple[Block, ...]

    def __post_init__(self) -> None:
        known = _MESH | _LOADS | _REPLACED | _OUTPUT | {"BOUNDARY"}
        if unknown := {block.keyword for block in self.blocks} - known:
            raise ValueError(f"the bound does not cover the keywords {sorted(unknown)}")
        if [set(block.options) - {"INC"} for block in self._all("STEP")] != [set()]:
            raise ValueError("the file must have one step, of small strains")
        for block in self._all("BOUNDARY", "ELASTIC", *_MESH, *_LOADS):
            for entry in (entry for line in block.lines for entry in line):
                if _LONG.match(entry):
                    raise ValueError(f"CalculiX would not read all characters of {entry}")
        for block in self._all("BOUNDARY", *_LOADS):
            if block.options:
                raise ValueError(f"supports and loads must be steady: {block.text[0]}")

    @classmethod
    def read(cls, path: Path) -> Model:
        return cls(tuple(read_blocks(path.read_text(encoding="utf-8"))))

    def _all(self, *keywords: str) -> list[Block]:
        return [block for block in self.blocks if block.keyword in keywords]

    @cached_property
    def elastic(self) -> np.ndarray:
        """The modulus and Poisson's ratio of each element."""
        materials: dict[str, list[float]] = {}
        name = ""
        for block in self._all("MATERIAL", "ELASTIC"):
            if block.keyword == "MATERIAL":
                name = block.options["NAME"]
            elif [len(line) for line in block.lines] != [2] or name in materials:
                raise ValueError("a material must be isotropic and the same at all temperatures")
            else:
                materials[name] = [float(entry) for entry in block.lines[0]]
        found = np.full((len(self._elements), 2), np.nan)
        for block in self._all("SOLID SECTION"):
            found[self.element_set(block.options["ELSET"])] = materials[block.options["MATERIAL"]]
        if np.isnan(found).any():
            raise ValueError("an element has no material")
        return found

    @property
    def modulus(self) -> float:
        """The largest modulus in the file, the unit of the stresses of `solid`."""
        return float(self.elastic[:, 0].max())

    @cached_property
    def _elements(self) -> np.ndarray:
        """The number of each element and those of its nodes, in the order of the elements."""
        kinds = {block.options["TYPE"] for block in self._all("ELEMENT")}
        if kinds not in ({"C3D4"}, {"C3D10"}):
            raise ValueError(f"the elements must be all C3D4 or all C3D10, not {sorted(kinds)}")
        length = int(kinds.pop()[3:]) + 1
        table = np.concatenate([block.rows(length) for block in self._all("ELEMENT")]).astype(int)
        return table[np.argsort(table[:, 0])]

    @cached_property
    def _nodes(self) -> np.ndarray:
        """The numbers of the nodes that belong to elements."""
        return np.unique(self._elements[:, 1:])

    def _set(self, name: str, of: str) -> list[int]:
        """The numbers of the nodes (`of` is NODE) or the elements (ELEMENT) in a set, or the
        number itself."""
        if name.isdigit():
            return [int(name)]
        found: list[int] = []
        kind = {"NODE": "NSET", "ELEMENT": "ELSET"}[of]
        for block in self._all(of, kind):
            if block.options.get(kind) != name:
                continue
            if block.keyword == of:
                length = 4 if of == "NODE" else self._elements.shape[1]
                found += block.rows(length)[:, 0].astype(int).tolist()
            elif "GENERATE" in block.options:
                for first, last, *step in block.lines:
                    found += range(int(first), int(last) + 1, int(*step or [1]))
            else:
                found += [i for line in block.lines for entry in line for i in self._set(entry, of)]
        if not found:
            raise ValueError(f"no set of {of.lower()}s has the name {name}")
        return found

    def element_set(self, name: str) -> np.ndarray:
        """Whether each element is in this set."""
        return np.isin(self._elements[:, 0], self._set(name.upper(), "ELEMENT"))

    @cached_property
    def solid(self) -> Solid:
        rows = np.concatenate([block.rows(4) for block in self._all("NODE")]).astype(float)
        place = {int(row[0]): row[1:] for row in rows}
        held = np.zeros((len(self._nodes), 3), dtype=bool)
        for line in (line for block in self._all("BOUNDARY") for line in block.lines):
            name, first, last, value = [*line, *[line[1], "0"][len(line) - 2 :]]
            if float(value):
                raise ValueError(f"a support must hold its nodes at zero: {line}")
            nodes = np.isin(self._nodes, self._set(name, "NODE"))
            held[nodes, int(first) - 1 : int(last)] = True
        return Solid(
            np.array([place[number] for number in self._nodes.tolist()]),
            np.searchsorted(self._nodes, self._elements[:, 1:]),
            np.flatnonzero(~held),
            self.elastic[:, 1],
            self.elastic[:, 0] / self.modulus,
        )

    def _run(
        self, steps: Iterable[Sequence[str]], laws: Iterable[str] = itertools.repeat("")
    ) -> list[Printed]:
        """Runs CalculiX on this mesh with these supports. `laws` has the cards of each element for
        creep or yield."""
        deck = [line for block in self._all(*_MESH, "BOUNDARY") for line in block.text]
        deck += ["*NSET, NSET=PART7", *map(str, self._nodes)]
        numbers = self._elements[:, 0].tolist()
        deck += ["*ELSET, ELSET=PART7", *map(str, numbers)]
        materials: dict[tuple[str, str], list[str]] = {}
        for number, elastic, law in zip(numbers, self.elastic, laws, strict=False):
            card = "\n".join(["*ELASTIC", ", ".join(map(_number, elastic))])
            materials.setdefault((card, law), []).append(str(number))
        for count, (cards, elements) in enumerate(materials.items()):
            name = f"PART7-{count}"
            deck += [f"*ELSET, ELSET={name}", *elements, f"*MATERIAL, NAME={name}"]
            deck += [*filter(None, cards), f"*SOLID SECTION, ELSET={name}, MATERIAL={name}"]
        for step in steps:
            deck += ["*STEP, INC=1000000", *step]
            deck += ["*NODE PRINT, NSET=PART7, FREQUENCY=1000000", "U"]
            deck += ["*EL PRINT, ELSET=PART7, FREQUENCY=1000000", "S, E", "*END STEP"]
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "job.inp").write_text("\n".join([*deck, ""]), encoding="utf-8")
            done = subprocess.run(
                ["ccx", "job"],
                cwd=folder,
                env={**os.environ, "OMP_NUM_THREADS": "1"},  # the same digits on every machine
                capture_output=True,
                text=True,
                check=False,
            )
            if done.returncode:
                errors = re.findall(r"^ \*ERROR.*(?:\n .*){0,2}", done.stdout, re.MULTILINE)
                raise RuntimeError("\n".join(["CalculiX stopped:", *errors[:3]]))
            return self._read((Path(folder) / "job.dat").read_text(encoding="utf-8"))

    def _read(self, text: str) -> list[Printed]:
        """The tables that CalculiX printed, three at each time."""
        tables: list[tuple[str, float, list[list[str]]]] = []
        for line in text.splitlines():
            if title := _TITLE.match(line):
                tables.append((title[1], float(title[2]), []))
            elif not _HEADING.match(line):
                tables[-1][2].append(line.split())
        points = len(self.solid.volume) // len(self._elements)
        places = {
            "displacements": self._nodes[:, None],
            "stresses": np.stack(
                [
                    np.repeat(self._elements[:, 0], points),
                    np.tile(np.arange(1, points + 1), len(self._elements)),
                ],
                axis=1,
            ),
        }
        places["strains"] = places["stresses"]
        values = []
        for quantity, _, lines in tables:
            table, place = np.array(lines, dtype=float), places[quantity]
            if not np.array_equal(table[:, : place.shape[1]], place):
                raise RuntimeError(f"CalculiX did not print the {quantity} of the whole model")
            table = table[:, place.shape[1] :]
            whole = quantity == "displacements"
            values.append(table.ravel()[self.solid.free] if whole else table[:, _ORDER] * _SHEAR)
        if [table[0] for table in tables] != list(places) * (len(tables) // 3):
            raise RuntimeError("CalculiX printed other tables than it was asked for")
        return [Printed(tables[i][1], *values[i : i + 3]) for i in range(0, len(tables), 3)]

    def _load_cards(self) -> list[str]:
        return [line for block in self._all(*_LOADS) for line in block.text]

    @cached_property
    def load(self) -> np.ndarray:
        """The load on each displacement that is free, which the elastic stresses of CalculiX
        balance. The displacements that follow from it here must be those of CalculiX."""
        (found,) = self._run([["*STATIC", *self._load_cards()]])
        load = self.solid.forces(found.stress)
        ours = self.solid.displacements(load) / self.modulus
        if np.abs(ours - found.displacements).max() > 1e-5 * np.abs(found.displacements).max():
            raise ValueError("CalculiX sees something in this file that this module does not")
        return load

    def one_run(
        self,
        law: Law,
        times: np.ndarray,
        *,
        direction: np.ndarray | None = None,
        harm: np.ndarray | None = None,
        yields: float | np.ndarray = np.inf,
    ) -> OneRun:
        """How far a displacement or the creep damage can go for any material in the band, as in
        `Solid.one_run`, with the yield stress in the units of the file. In the answer stresses are
        in units of `law.stress`, and strains and displacements in units of `strain_unit(law)`."""
        scaled = np.asarray(times) * law.rate / self.strain_unit(law)
        load = self.load / law.stress
        return self.solid.one_run(
            load,
            law.band,
            scaled,
            direction=direction,
            harm=harm,
            yields=np.asarray(yields) / law.stress,
        )

    def strain_unit(self, law: Law) -> float:
        return law.stress / self.modulus

    def plastic_run(self, yields: np.ndarray, parts: int) -> np.ndarray:
        """The plastic strain by CalculiX alone after the load has grown in `parts` equal steps.
        Each element yields at its own von Mises stress and does not harden."""
        step = [*TIGHT, "*STATIC, DIRECT", f"{1 / parts:g}, 1.", *self._load_cards()]
        (found,) = self._run([step], [f"*PLASTIC\n{_number(limit)}, 0." for limit in yields])
        return (found.strain - self.solid.compliance(found.stress) / self.modulus) @ DEVIATOR

    def creep_run(
        self,
        law: Law,
        multiplier: np.ndarray,
        times: np.ndarray,
        parts: int,
        extra: np.ndarray | None = None,
    ) -> History:
        """A creep run by CalculiX alone. Each element creeps `multiplier` times as fast as the
        middle of its band. The load comes on at once, and with it the forces `extra`, one for each
        displacement that is free. `times` start at 0.

        CalculiX goes from each time to the next in `parts` equal increments, by backward Euler, so
        its error halves when `parts` doubles. Its tolerance CETOL for increments of its own choice
        compares two rates, and does not control that error."""
        middle = np.broadcast_to(law.band.middle, len(self.solid.volume))
        middle = middle.reshape(len(self._elements), -1)
        if np.any(middle != middle[:, :1]):
            raise ValueError("in CalculiX an element has one creep law")
        speed = multiplier * middle[:, 0]
        slowest = speed.min() * law.rate / law.stress**law.band.exponent
        unit = slowest / NORTON_CONSTANT  # of the time in the file, as a time of the run
        loads = self._load_cards()
        if extra is not None:
            loads.append("*CLOAD")
            for place, force in zip(self.solid.free, extra, strict=True):
                if force:
                    loads.append(f"{self._nodes[place // 3]}, {place % 3 + 1}, {_number(force)}")
        run_times = np.asarray(times) * unit
        before = run_times[-1] / 100  # the elastic step takes some time too
        steps = [["*STATIC", f"{_number(before)}, {_number(before)}", *loads]]
        for length in np.diff(run_times):
            increments = f"{_number(length / parts)}, {_number(length)}"
            steps.append([*TIGHT, "*VISCO, DIRECT, CETOL=1", increments])
        constants, exponent = NORTON_CONSTANT * speed / speed.min(), _number(law.band.exponent)
        laws = [f"*CREEP, LAW=NORTON\n{_number(c)}, {exponent}, 0." for c in constants]
        found = self._run(steps, laws)
        reached = np.array([printed.time for printed in found]) - before
        if len(found) != len(times) or np.abs(reached - run_times).max() > 1e-5 * run_times[-1]:
            raise RuntimeError(f"CalculiX printed the times {reached / unit}, not {times}")
        creep = [p.strain - self.solid.compliance(p.stress) / self.modulus for p in found]
        return History(
            np.array([printed.displacements for printed in found]), np.array(creep) @ DEVIATOR
        )
