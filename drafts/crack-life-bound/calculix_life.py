"""A least time for crack growth, from input files of CalculiX (https://www.calculix.de).

    python calculix_life.py start.inp=0 longer.inp=0.5 longest.inp=1 \\
        --growth 0.01 --exponent 0.85 --front 2 --copies 2

Each file is the same body under the same load with the cracks at one stage. The number after `=` is
the cracked area that was added since the first file. For each file the program encloses the creep
power from both sides (creep_power.py). Theorem 2 of README.md then gives the least time to reach
each area in steady creep. With `--redistribution`, Theorem 6 gives the least time from loading.

Areas, `--front` (an upper value of the length of all crack fronts together) and the creep power are
those of the whole component. `--copies` says how many times the model fits into it, for example 2
when the model is one half. The growth law is `speed <= growth * (C*)^exponent`. All units are those
of the files.

The files may have CPS, CPE or CAX elements with 3, 4, 6 or 8 nodes, one material with Norton creep,
supports in x and y, sides that move as one (*EQUATION with two terms), forces on such sides, and
pressure. Other keywords are refused. If `ccx` is installed, it computes each file with a linear
material, and a second file made from what this program understood. The two must agree. """

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterable
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, replace
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal
from functools import cached_property
from pathlib import Path
from typing import NamedTuple

import numpy as np
from crack_life import in_steps
from creep_power import PLANE_STRAIN, PLANE_STRESS, REVOLUTION, Body, Bounds, _find_sides, enclose
from scipy.sparse import coo_array
from scipy.sparse.csgraph import connected_components

FAMILY = {"CPS": PLANE_STRESS, "CPE": PLANE_STRAIN, "CAX": REVOLUTION}
IGNORED = {"HEADING", "NODE PRINT", "EL PRINT", "NODE FILE", "EL FILE", "NODE OUTPUT", "CONTROLS"}
IGNORED |= {"ELEMENT OUTPUT", "TIME POINTS", "DENSITY", "ELASTIC", "END STEP", "STATIC", "VISCO"}
READ = {"NODE", "ELEMENT", "NSET", "ELSET", "SURFACE", "MATERIAL", "CREEP", "SOLID SECTION"}
READ |= {"BOUNDARY", "EQUATION", "CLOAD", "DLOAD", "DSLOAD", "STEP"}
POISSON = 0.49999  # of the linear run, near constant volume
SAME = 1e-5  # places that are nearer than this share of the size of the body are the same,
SHORT = 1e-2  # and nearer than this share of the shortest outer side
SLACK = 3e-3  # what this may change, as a share of the rise of the creep power
SMALLEST = 1e-20
"""CalculiX 2.21 takes any creep constant below this as this, without a warning."""


LIMITS = """
The least time holds for steady creep under this load if
- the component is as in the first file at the start,
- all new cracked area is swept by fronts of cracks that are there from the start: no crack appears,
  and no strip that is left breaks at once,
- no other cracks with the same added area have a higher creep power than the upper value above,
- the fronts together are never longer than --front, and none grows faster than the growth law,
- the cracks stay open, and no load acts on their faces,
- the planes on which a support is gone are planes of symmetry of the component."""
EARLY = """The least time with early creep holds if also
- no front grows faster than the growth law with C(t) in place of C*, and C(t) is not above that of
  R5 for the redistribution time that was given,
- the body does not yield when it is loaded, and the load is constant from then on,
- there is no primary creep. If there is, its rate must be that of secondary creep times one factor
  for the whole body, which is never below 1. The printed value is then not a time, but the time in
  which secondary creep gives as much creep strain. The cracks can be faster.
The redistribution time counts secondary creep only."""


class Block(NamedTuple):
    """A keyword of an input file with its options and the entries of its data lines."""

    keyword: str
    options: dict[str, str]
    lines: list[list[str]]


def read_blocks(text: str) -> list[Block]:
    blocks: list[Block] = []
    for line in text.splitlines():
        if line.startswith("**") or not line.strip():
            continue
        parts = [part.strip().upper() for part in line.split(",")]
        if line.startswith("*"):
            pairs = (option.partition("=") for option in parts[1:] if option)
            options = {key.strip(): value.strip() for key, _, value in pairs}
            blocks.append(Block(parts[0][1:], options, []))
        elif blocks:
            while parts and not parts[-1]:
                parts.pop()
            if parts:
                blocks[-1].lines.append(parts)
    return blocks


def real(text: str) -> float:
    """A number as Fortran writes it, for example 1.D0."""
    return float(text.replace("D", "E"))


@dataclass(frozen=True)
class Model:
    """What an input file says. Whatever the program does not know is refused."""

    blocks: tuple[Block, ...]

    @classmethod
    def read(cls, path: Path) -> Model:
        model = cls(tuple(read_blocks(path.read_text(encoding="utf-8"))))
        if unknown := {block.keyword for block in model.blocks} - READ - IGNORED:
            raise ValueError(f"the program does not know the keywords {sorted(unknown)}")
        for block in model._all(*READ - {"BOUNDARY"}):
            if any("" in line for line in block.lines):
                raise ValueError(f"an entry of *{block.keyword} is empty")
        for block in model._all("BOUNDARY", "CLOAD", "DLOAD", "DSLOAD", "EQUATION"):
            again = {"BOUNDARY": {"MOD"}, "EQUATION": set()}.get(block.keyword, {"MOD", "NEW"})
            if block.options.keys() - {"OP"} or not {*block.options.values()} <= again:
                raise ValueError(
                    f"supports and loads must be steady: {block.keyword} {block.options}"
                )
            if block.options and not block.lines:
                raise ValueError(f"*{block.keyword} takes all loads away")
        for block in model._all("STEP"):
            if "NLGEOM" in block.options and block.options["NLGEOM"] != "NO":
                raise ValueError("the strains must be small: NLGEOM")
        return model

    def _all(self, *keywords: str) -> list[Block]:
        return [block for block in self.blocks if block.keyword in keywords]

    def _set(self, name: str, of: str) -> list[int]:
        """The numbers of the nodes or elements in a set, or the number itself."""
        if name.isdigit():
            return [int(name)]
        kind, found = {"NODE": "NSET", "ELEMENT": "ELSET"}[of], []
        for block in self._all(of, kind):
            if block.options.get(kind) != name:
                continue
            if block.keyword == of:
                found += [entries[0] for entries in self._records(block)]
            elif "GENERATE" in block.options:
                for first, last, *step in block.lines:
                    found += range(int(first), int(last) + 1, int(*step or [1]))
            else:
                found += [i for line in block.lines for entry in line for i in self._set(entry, of)]
        if not found:
            raise ValueError(f"no set of {of.lower()}s has the name {name}")
        return found

    @staticmethod
    def _records(block: Block) -> list[list[int]]:
        """The numbers of an *ELEMENT block, one list for each element however the lines break, or
        the first number of each line of a *NODE block."""
        if block.keyword == "NODE":
            return [[int(line[0])] for line in block.lines]
        count = int(re.sub(r"R$", "", block.options["TYPE"])[3:])
        entries = [int(entry) for line in block.lines for entry in line]
        if len(entries) % (count + 1):
            raise ValueError(f"an element of type {block.options['TYPE']} has too few nodes")
        return np.reshape(entries, (-1, count + 1)).tolist()

    @cached_property
    def kind(self) -> str:
        names = {re.sub(r"R?$", "", block.options["TYPE"]) for block in self._all("ELEMENT")}
        known = {family + str(count) for family in FAMILY for count in (3, 4, 6, 8)}
        if not names <= known or len({name[:3] for name in names}) != 1:
            raise ValueError(
                f"the elements must be all CPS, all CPE or all CAX, not {sorted(names)}"
            )
        return FAMILY[names.pop()[:3]]

    @cached_property
    def creep(self) -> tuple[float, float]:
        """The constant and the exponent of Norton's law."""
        laws, sections = self._all("CREEP"), self._all("SOLID SECTION")
        if len(self._all("MATERIAL")) != 1 or len(laws) != 1 or len(laws[0].lines) != 1:
            raise ValueError("the body must have one material, with one line of creep constants")
        if laws[0].options.get("LAW", "NORTON") != "NORTON":
            raise ValueError("the creep law must be that of Norton")
        constant, exponent, *rest = map(real, laws[0].lines[0])
        if any(rest[:1]):
            raise ValueError("creep must be steady: the exponent of the time must be 0")
        covered = {i for block in sections for i in self._set(block.options["ELSET"], "ELEMENT")}
        if covered != set(self.elements):
            raise ValueError("an element has no material")
        return constant, exponent

    @cached_property
    def thickness(self) -> float:
        lines = [line for block in self._all("SOLID SECTION") for line in block.lines or [["1"]]]
        values = {real(line[0]) for line in lines}
        if self.kind == REVOLUTION:
            return 1.0
        if len(values) != 1:
            raise ValueError("the thickness must be the same everywhere")
        return values.pop()

    @cached_property
    def nodes(self) -> dict[int, tuple[float, float]]:
        lines = [line for block in self._all("NODE") for line in block.lines]
        if any(len(line) > 3 and real(line[3]) for line in lines):
            raise ValueError("the nodes must lie in the plane z = 0")
        return {int(line[0]): (real(line[1]), real(line[2])) for line in lines}

    @cached_property
    def elements(self) -> dict[int, list[int]]:
        """The nodes around each element, corners and middles in turn."""
        found = {}
        for block in self._all("ELEMENT"):
            for number, *nodes in self._records(block):
                if number in found:
                    raise ValueError(f"two elements have the number {number}")
                count = len(nodes)
                if count > 4:
                    pairs = zip(nodes[: count // 2], nodes[count // 2 :], strict=True)
                    nodes = [i for pair in pairs for i in pair]
                if missing := set(nodes) - self.nodes.keys():
                    raise ValueError(f"element {number} has nodes without a place: {missing}")
                found[number] = nodes
        return found

    def _face(self, element: int, label: str) -> list[tuple[int, int]]:
        """The straight pieces of a side of an element. Side 1 goes from corner 1 to corner 2."""
        if element not in self.elements:
            raise ValueError(f"a pressure acts on element {element}, which does not exist")
        around = self.elements[element]
        step = 2 if len(around) > 4 else 1
        if not re.fullmatch(r"[PS][1-4]", label) or int(label[1]) * step > len(around):
            raise ValueError(f"only pressure on a side of an element is known, not {label}")
        first = (int(label[1]) - 1) * step
        return [(around[first + k], around[(first + k + 1) % len(around)]) for k in range(step)]

    @cached_property
    def loads(self) -> tuple[dict[tuple[int, int], float], dict[tuple[int, int], float]]:
        """The force on each node and direction, and the pressure on each piece of a side. Steps
        that come later may only repeat the loads."""
        surfaces = {block.options["NAME"]: block for block in self._all("SURFACE")}
        steps: list[tuple[dict, dict]] = [({}, {})]
        for block in self.blocks:
            force, pressure = steps[-1]
            if block.keyword == "STEP":
                steps.append(({}, {}))
            elif block.keyword == "CLOAD":
                for name, direction, value in block.lines:
                    for node in self._set(name, "NODE"):
                        self._add(force, (node, int(direction) - 1), real(value))
            elif block.keyword in ("DLOAD", "DSLOAD"):
                for name, label, *values in block.lines:
                    if len(values) != 1:
                        raise ValueError(f"only pressure on faces of elements is known: {label}")
                    faces = [[name, label]]
                    if block.keyword == "DSLOAD":
                        if (
                            label != "P"
                            or surfaces[name].options.get("TYPE", "ELEMENT") != "ELEMENT"
                        ):
                            raise ValueError(f"only pressure on faces of elements is known: {name}")
                        faces = surfaces[name].lines
                    for elements, side in faces:
                        for element in self._set(elements, "ELEMENT"):
                            for piece in self._face(element, side):
                                self._add(pressure, piece, real(values[0]))
        if steps[0] != ({}, {}):
            raise ValueError("a load stands before the first step")
        used = [step for step in steps if step[0] or step[1]]
        if not used:
            raise ValueError("the body has no load")
        if any(step != used[0] for step in used):
            raise ValueError("the load changes from one step to another")
        return used[0]

    @staticmethod
    def _add(loads: dict, key: tuple[int, int], value: float) -> None:
        if key in loads:
            raise ValueError(f"two loads act at the same place {key}")
        loads[key] = value

    @cached_property
    def _moving(self) -> tuple[set[tuple[int, int]], dict[tuple[int, int], int], int]:
        """Nodes and directions that are held, the group of those that move as one, and the number
        of groups."""
        loaded = False
        for block in self.blocks:
            if loaded and block.keyword in ("BOUNDARY", "EQUATION"):
                raise ValueError("the supports change after the load")
            loaded = loaded or block.keyword == "END STEP"
        held = set()
        for line in (line for block in self._all("BOUNDARY") for line in block.lines):
            first, last = int(line[1]), int((line[2:3] or [""])[0] or line[1])
            if len(line) > 3 and real(line[3] or "0"):
                raise ValueError(f"a support must hold its nodes at zero: {line}")
            held |= {(i, d - 1) for i in self._set(line[0], "NODE") for d in range(first, last + 1)}
        above: dict[tuple[int, int], tuple[int, int]] = {}

        def top(key: tuple[int, int]) -> tuple[int, int]:
            while above.setdefault(key, key) != key:
                key = above[key]
            return key

        for block in self._all("EQUATION"):
            entries = [entry for line in block.lines for entry in line]
            while entries:
                count, terms = int(entries[0]), entries[1:7]
                a, b = (
                    [(int(terms[k]), int(terms[k + 1]) - 1) for k in (0, 3)]
                    if count == 2
                    else (0, 0)
                )
                alike = count == 2 and a[1] == b[1] and a[1] < 2
                if not alike or real(terms[2]) != -real(terms[5]):
                    raise ValueError("an equation may only say that two nodes move alike")
                above[top(a)] = top(b)
                entries = entries[7:]
        stopped = {top(key) for key in above if key in held}
        held |= {key for key in above if top(key) in stopped}
        tops = sorted({top(key) for key in above} - stopped)
        groups = {key: tops.index(top(key)) for key in above if key not in held}
        return held, groups, len(tops)

    @cached_property
    def _middles(self) -> dict[int, tuple[int, int]]:
        """The corners next to each node that is only ever the middle of one and the same side. A
        crack one side long has two middles between the same corners. They are not in here."""
        found: dict[int, set[tuple[int, int]]] = {}
        between: dict[tuple[int, int], set[int]] = {}
        corners = set()
        for around in self.elements.values():
            step = 2 if len(around) > 4 else 1
            corners.update(around[::step])
            for k in range(1, len(around), 2) if step == 2 else ():
                a, b = sorted((around[k - 1], around[(k + 1) % len(around)]))
                found.setdefault(around[k], set()).add((a, b))
                between.setdefault((a, b), set()).add(around[k])
        return {
            middle: next(iter(pairs))
            for middle, pairs in found.items()
            if middle not in corners and len(pairs) == 1 and len(between[next(iter(pairs))]) == 1
        }

    @cached_property
    def _needed(self) -> set[int]:
        """The corners, and the middles that bend a side or where supports or loads change."""
        needed = {i for around in self.elements.values() for i in around}
        held, groups, _ = self._moving
        pressures = self.loads[1]
        for middle, (a, b) in self._middles.items():
            p, m, q = (np.array(self.nodes[i]) for i in (a, middle, b))
            along, off = q - p, m - p
            bend = abs(along[0] * off[1] - along[1] * off[0]) / (along @ along)
            alike = all(
                ((i, d) in held, groups.get((i, d)))
                == ((middle, d) in held, groups.get((middle, d)))
                for i in (a, b)
                for d in range(2)
            )
            press = [
                pressures.get((i, j), pressures.get((j, i))) for i, j in ((a, middle), (middle, b))
            ]
            if bend < 1e-9 and alike and press[0] == press[1]:
                needed.remove(middle)
        return needed

    def _whole_sides(self, pressures: dict[tuple[int, int], float]) -> dict[tuple[int, int], float]:
        """The pressures on the sides of the triangles, where a middle that is not needed is left
        out."""
        found = {}
        for (i, j), pressure in pressures.items():
            a = i if i in self._needed else next(k for k in self._middles[i] if k != j)
            b = j if j in self._needed else next(k for k in self._middles[j] if k != i)
            found[a, b] = pressure
        return found

    def _pieces(self, i: int, j: int) -> list[frozenset[int]]:
        """A side of a triangle as the pieces that the elements have there."""
        for middle in self._left_out.get(frozenset((i, j)), []):
            return [frozenset((i, middle)), frozenset((middle, j))]
        return [frozenset((i, j))]

    @cached_property
    def _left_out(self) -> dict[frozenset[int], list[int]]:
        return {
            frozenset(pair): [middle]
            for middle, pair in self._middles.items()
            if middle not in self._needed
        }

    @cached_property
    def _outer(self) -> set[frozenset[int]]:
        """The pieces of sides that belong to one element only: the surface and the crack faces."""
        count: dict[frozenset[int], int] = {}
        for around in self.elements.values():
            for pair in zip(around, around[1:] + around[:1], strict=True):
                count[frozenset(pair)] = count.get(frozenset(pair), 0) + 1
        if max(count.values()) > 2:
            raise ValueError("three elements meet at one side")
        return {piece for piece, times in count.items() if times == 1}

    def _check_surface(self, names: list[list[int]]) -> None:
        """No crack may be lost and none may appear where the elements become triangles. No node may
        lie on the side of an element that does not have it."""
        reach = SAME * float(np.ptp(np.array([*self.nodes.values()]), axis=0).max())
        ends = np.array([sorted(piece) for piece in self._outer])
        some = np.unique(ends)
        place = np.array([self.nodes[i] for i in some.tolist()])
        for i, j in ends.tolist():
            a, b = np.array(self.nodes[i]), np.array(self.nodes[j])
            size = np.linalg.norm(b - a)
            along, off = (b - a) / size, place - a
            share = off @ along / size
            far = np.abs(off[:, 0] * along[1] - off[:, 1] * along[0])
            on = (share > 1e-3) & (share < 1 - 1e-3) & (far <= max(1e-4 * size, reach))
            if on.any():
                raise ValueError(
                    f"node {some[on][0]} lies on the side of an element from node {i} to node {j} "
                    "that does not have it. The body or a crack would be open there. The two faces "
                    "of a crack need nodes at the same places"
                )
        if {piece for i, j in names for piece in self._pieces(i, j)} != self._outer:
            raise ValueError("the surface of the body was not read correctly")

    @cached_property
    def body(self) -> Body:
        """The body for creep_power.py, with thickness 1. Its sides are straight between the
        nodes."""
        used = sorted(self._needed)
        place = {number: k for k, number in enumerate(used)}
        nodes, centres, triangles = [self.nodes[i] for i in used], [], []
        needed = self._needed
        for number, whole in self.elements.items():
            around = [i for i in whole if i in needed]
            corners = np.array([self.nodes[i] for i in around])
            centre = np.mean([self.nodes[i] for i in whole[:: 2 if len(whole) > 4 else 1]], axis=0)
            a, b = corners - centre, np.roll(corners, -1, axis=0) - centre
            area = a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0]
            if area.min() <= 1e-9 * np.abs(area).max():
                raise ValueError(f"element {number} is folded, collapsed or numbered clockwise")
            last = len(used) + len(centres)
            centres.append(centre)
            pairs = zip(around, around[1:] + around[:1], strict=True)
            triangles += [(place[i], place[j], last) for i, j in pairs]
        points, table = np.array([*nodes, *centres]), np.array(triangles)
        if self.kind == REVOLUTION and points[:, 0].min() <= 0:
            raise ValueError("a body of revolution must not reach the axis")
        every, count = _find_sides(table)
        outer_side = np.bincount(count.ravel()) == 1
        sides = every[outer_side]
        pairs = np.full((len(every), 2), -1)
        for side, triangle in zip(count.ravel(), np.repeat(np.arange(len(table)), 3), strict=True):
            pairs[side, int(pairs[side, 0] >= 0)] = triangle
        inside = pairs[~outer_side]
        links = coo_array((np.ones(len(inside)), inside.T), shape=(len(table), len(table)))
        if connected_components(links, directed=False)[0] > 1:
            raise ValueError("the body is in more than one piece")
        held_nodes, groups, number = self._moving
        forces, pressures = self.loads

        numbers = np.array([*used, *range(-len(centres), 0)])
        names = numbers[sides]
        self._check_surface(names.tolist())
        held, group = np.zeros(sides.shape, dtype=bool), np.full(sides.shape, -1)
        for k, (i, j) in enumerate(names.tolist()):
            for d in range(2):
                held[k, d] = {(i, d), (j, d)} <= held_nodes
                if groups.get((i, d), -1) == groups.get((j, d), -2):
                    group[k, d] = groups[i, d]
        along = {(i, d) for d in range(2) for i in names[held[:, d]].ravel().tolist()}
        for i, j in numbers[every[~outer_side]].tolist():
            for d in range(2):
                ends = {(i, d), (j, d)}
                if ends <= held_nodes and not ends <= along:
                    raise ValueError(
                        f"nodes {i} and {j} are held on a line inside the body. Supports must "
                        "be on its outer sides, or on single nodes"
                    )
        covered = {(i, d) for d in range(2) for i in names[group[:, d] >= 0].ravel().tolist()}
        plain = set(self._middles) - self._needed
        real_nodes = {i for around in self.elements.values() for i in around}
        tied = {(i, d) for i, d in groups if d < 2 and i in real_nodes - plain}
        if left := tied - covered:
            raise ValueError(
                f"nodes that move as one must lie along an outer side: {sorted(left)[:3]}"
            )

        traction, outer = (
            np.zeros(sides.shape),
            {frozenset(pair): k for k, pair in enumerate(names.tolist())},
        )
        for (i, j), pressure in self._whole_sides(pressures).items():
            if frozenset((i, j)) not in outer:
                raise ValueError(f"pressure acts inside the body, between nodes {i} and {j}")
            a, b = np.array(self.nodes[i]), np.array(self.nodes[j])
            outward = np.array([b[1] - a[1], a[0] - b[0]]) / np.linalg.norm(b - a)
            traction[outer[frozenset((i, j))]] = -pressure * outward
        ends = points[sides]
        size = np.linalg.norm(ends[:, 1] - ends[:, 0], axis=1)
        if self.kind == REVOLUTION:
            size = size * np.pi * ends[:, :, 0].sum(axis=1)
        total, direction = np.zeros(number), np.zeros(number)
        for (_, d), g in groups.items():
            direction[g] = d
        for d in range(2):
            tied = group[:, d] >= 0
            np.add.at(total, group[tied, d], traction[tied, d] * size[tied])
        for (node, d), force in forces.items():
            if (node, d) in groups:
                total[groups[node, d]] += force / self.thickness
            elif (node, d) not in held_nodes:
                raise ValueError(
                    f"a force on node {node} alone needs an unlimited creep power. Use *DLOAD, "
                    "or let the loaded side move as one with *EQUATION"
                )
        if empty := set(range(number)) - set(group.ravel().tolist()):
            raise ValueError(f"{len(empty)} equations between nodes that belong to no element")
        single = [(place[i], d) for i, d in sorted(held_nodes) if i in place and d < 2]
        return Body(
            self.kind,
            points,
            table,
            sides,
            held,
            group,
            traction,
            np.stack([direction, total], axis=1),
            np.array(single, dtype=int).reshape(-1, 2),
        )

    @cached_property
    def bend(self) -> float:
        """How far the middle of a curved side is from the straight line, as a share of the side."""
        worst = 0.0
        for around in (around for around in self.elements.values() if len(around) > 4):
            p = np.array([self.nodes[i] for i in around])
            a, m, b = p[::2], p[1::2], np.roll(p[::2], -1, axis=0)
            along, off = b - a, m - a
            cross = np.abs(along[:, 0] * off[:, 1] - along[:, 1] * off[:, 0])
            worst = max(worst, float((cross / (along**2).sum(axis=1)).max()))
        return worst

    def bounds(
        self, exponent: float | None = None, share: float = 0.01, most: int = 20000
    ) -> Bounds:
        """The creep power of the model from both sides, or for another exponent and the constant
        1."""
        constant, n = (1.0, exponent) if exponent else self.creep
        body = self.body
        length = float(np.ptp(body.nodes, axis=0).max())
        flat = self.kind != REVOLUTION
        area = length if flat else length**2
        stress = max(np.abs(body.traction).max(), np.abs(body.forces[:, 1]).max(initial=0) / area)
        forces = body.forces / [1, stress * area]
        scaled = replace(
            body, nodes=body.nodes / length, traction=body.traction / stress, forces=forces
        )
        found = enclose(scaled, n, share, most)
        unit = constant * stress ** (n + 1) * length * area * (self.thickness if flat else 1)
        return found._replace(lower=found.lower * unit, upper=found.upper * unit)

    def as_in_file(self, path: Path, poisson: float = POISSON) -> list[str]:
        """The file with a linear material, up to its first step with loads. Nothing here depends on
        how this program understands supports, loads and sets."""
        dropped = IGNORED - {"HEADING"} | {"CREEP", "STEP"}
        steps, first = 0, 0
        for block in self.blocks:
            steps += block.keyword == "STEP"
            if block.keyword in ("CLOAD", "DLOAD", "DSLOAD") and block.lines:
                first = steps
                break
        before, inside, steps, word = [], [], 0, ""
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("*") and not line.startswith("**"):
                word = line.split(",")[0].strip().upper()[1:]
                steps += word == "STEP"
                if word == "MATERIAL":
                    before += [line, "*ELASTIC", f"1., {poisson}"]
                    continue
            if word not in dropped and steps <= first:
                (inside if steps else before).append(line)
        return self._linear(before, inside)

    def _linear(self, before: list[str], inside: list[str]) -> list[str]:
        whole = ["*ELSET, ELSET=WHOLE-BODY", *map(str, self.elements)]
        wanted = ["*EL PRINT, ELSET=WHOLE-BODY, TOTALS=ONLY", "ELSE", "*END STEP", ""]
        return [*before, *whole, "*STEP", "*STATIC", *inside, *wanted]

    def as_understood(self) -> list[str]:
        """An input file made from what creep_power.py gets, with the elements of the file."""
        types = {
            number: block.options["TYPE"]
            for block in self._all("ELEMENT")
            for number, *_ in self._records(block)
        }
        before = ["*NODE", *(f"{i}, {x:.15g}, {y:.15g}" for i, (x, y) in self.nodes.items())]
        for number, around in self.elements.items():
            order = around if len(around) <= 4 else around[::2] + around[1::2]
            before += [f"*ELEMENT, TYPE={types[number]}", ", ".join(map(str, [number, *order]))]
        used = sorted(self._needed)
        names = np.array([*used, *range(-(len(self.body.nodes) - len(used)), 0)])
        faces = {
            frozenset(piece): f"{number}, P{k + 1}"
            for number, around in self.elements.items()
            for k in range(len(around) // (2 if len(around) > 4 else 1))
            for piece in self._face(number, f"P{k + 1}")
        }
        held, tied = {(int(names[i]), int(d)) for i, d in self.body.points}, {}
        pressed, own = {}, np.zeros(len(self.body.forces))
        ends = self.body.nodes[self.body.sides]
        for k, (i, j) in enumerate(names[self.body.sides].tolist()):
            pieces = self._pieces(i, j)
            nodes = sorted(frozenset().union(*pieces))
            across = ends[k, 1] - ends[k, 0]
            length = float(np.linalg.norm(across))
            area = length * (np.pi * ends[k, :, 0].sum() if self.kind == REVOLUTION else 1)
            for d in range(2):
                if self.body.held[k, d]:
                    held |= {(node, d) for node in nodes}
                if (g := self.body.group[k, d]) >= 0:
                    tied |= {(node, d): g for node in nodes}
                    own[g] += self.body.traction[k, d] * area
            size = float(np.linalg.norm(self.body.traction[k]))
            if size:
                centre = np.mean([self.nodes[n] for n in self._owner[pieces[0]]], axis=0)
                inward = centre - ends[k].mean(axis=0)
                sign = 1 if self.body.traction[k] @ inward > 0 else -1
                pressed |= {faces[piece]: sign * size for piece in pieces}
        held -= set(tied)
        before += ["*BOUNDARY", *(f"{i}, {d + 1}, {d + 1}" for i, d in sorted(held))]
        inside = []
        for g, (direction, total) in enumerate(self.body.forces.tolist()):
            first, *others = sorted(node for (node, _), h in tied.items() if h == g)
            d = int(direction) + 1
            before += ["*EQUATION"] if others else []
            before += [f"2\n{node}, {d}, 1., {first}, {d}, -1." for node in others]
            force = (total - own[g]) * self.thickness
            inside += ["*CLOAD", f"{first}, {d}, {force:.15g}"]
        inside += ["*DLOAD", *(f"{f}, {p:.15g}" for f, p in pressed.items())] if pressed else []
        before += ["*MATERIAL, NAME=LINEAR", "*ELASTIC", f"1., {POISSON}"]
        before += ["*ELSET, ELSET=ALL-OF-IT", *map(str, self.elements)]
        before += ["*SOLID SECTION, ELSET=ALL-OF-IT, MATERIAL=LINEAR", f"{self.thickness:.15g}"]
        return self._linear(before, inside)

    @cached_property
    def _owner(self) -> dict[frozenset[int], list[int]]:
        """An element at each piece of a side."""
        return {
            frozenset(pair): around
            for around in self.elements.values()
            for pair in zip(around, around[1:] + around[:1], strict=True)
        }

    def energy(self, deck: list[str]) -> float:
        """The elastic energy that CalculiX finds, for modulus 1 and nearly constant volume. It is
        the creep power for the exponent 1 and the constant 1, computed by CalculiX alone."""
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "job.inp").write_text("\n".join(deck), encoding="utf-8")
            done = subprocess.run(
                ["ccx", "job"], cwd=folder, capture_output=True, text=True, check=False
            )
            data = Path(folder) / "job.dat"
            printed = data.read_text(encoding="utf-8") if data.exists() else ""
        found = re.findall(r"total internal energy.*\s+(\S+)", printed)
        if not found:
            raise RuntimeError(
                "CalculiX stopped: " + " ".join(re.findall(r"\*ERROR.*", done.stdout)[:2])
            )
        return float(found[-1]) * (180 if self.kind == REVOLUTION else 1)  # it computes 2 degrees


def check_reading(model: Model, path: Path) -> str:
    """Two linear runs of CalculiX: the file itself, and a file made from what this program
    understood. They must have the same energy. And the energy must not be above the upper value of
    this program. It may be below the lower value: the elements of the file are too stiff."""
    itself, understood = model.energy(model.as_in_file(path)), model.energy(model.as_understood())
    if not abs(itself - understood) < 1e-5 * itself:
        raise ValueError(
            f"CalculiX sees something in {path.name} that this program does not. For linear "
            f"material the file has the energy {itself:.6g}. With the body, supports and loads as "
            f"read here it is {understood:.6g}"
        )
    ours = model.bounds(1.0, 0.01, 4000)
    if itself > 1.03 * ours.upper:  # pressure from all sides still changes the volume
        closer = model.energy(model.as_in_file(path, (POISSON + 0.5) / 2))
        if 2 * closer - itself > 1.03 * ours.upper:
            raise ValueError(
                f"for linear material CalculiX finds the energy {itself:.4g} in {path.name}, above "
                f"the upper value {ours.upper:.4g} of this program. A coarse mesh with reduced "
                "integration can be the reason"
            )
    far = " It is far below, as with a very coarse mesh." if itself < 0.7 * ours.lower else ""
    return (
        f"read as CalculiX reads it. Linear energy {itself:.4g} there, {ours.lower:.4g} to "
        f"{ours.upper:.4g} here.{far}"
    )


class Piece(NamedTuple):
    """A part of a side, from one distance along it to another, that lies on another side, and how
    far it is from there in the mean."""

    side: int
    other: int
    start: float
    stop: float
    off: float = 0.0


class Surface(NamedTuple):
    """The outer sides of a model: ends, outward normal, held directions, group of the sides that
    move as one or -1, and pressure."""

    ends: np.ndarray
    normal: np.ndarray
    held: np.ndarray
    group: np.ndarray
    pressure: np.ndarray
    wide: float  # the thickness, or 0 for a body of revolution
    reach: float  # places nearer than this are the same
    volume: float

    @classmethod
    def of(cls, model: Model) -> Surface:
        body = model.body
        ends = body.nodes[body.sides]
        across = ends[:, 1] - ends[:, 0]
        length = np.linalg.norm(across, axis=1)
        normal = np.column_stack([across[:, 1], -across[:, 0]]) / length[:, None]
        sides, number = _find_sides(body.triangles)
        third = np.zeros((len(sides), 2))
        middle = body.nodes[body.triangles].mean(axis=1)
        third[number.ravel()] = np.repeat(middle, 3, axis=0)
        inner = third[np.bincount(number.ravel()) == 1] - ends.mean(axis=1)
        normal *= -np.sign((normal * inner).sum(axis=1))[:, None]
        reach = min(SAME * float(np.ptp(body.nodes, axis=0).max()), SHORT * float(length.min()))
        wide = 0.0 if model.kind == REVOLUTION else model.thickness
        pressure = -(body.traction * normal).sum(axis=1)
        corners = body.nodes[body.triangles]
        a, b = (corners[:, k] - corners[:, 0] for k in (1, 2))
        flat = np.abs(a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0]) / 2
        volume = float((flat * (wide or 2 * np.pi * middle[:, 0])).sum())
        return cls(ends, normal, body.held, body.group, pressure, wide, reach, volume)

    def area(self, side: int, start: float, stop: float) -> float:
        """The area of a part of a side in the model."""
        a, b = self.ends[side]
        middle = a + (b - a) * (start + stop) / 2 / np.linalg.norm(b - a)
        return (stop - start) * (self.wide or 2 * np.pi * float(middle[0]))

    def free(self, side: int) -> bool:
        return not (self.held[side].any() or (self.group[side] >= 0).any() or self.pressure[side])

    def symmetric(self, side: int) -> bool:
        """Whether a side is held as on a plane of symmetry: only across it. In a body of revolution
        such a plane is normal to the axis."""
        across = np.abs(self.normal[side]) > 1 - 1e-9
        alike = across.any() and (self.held[side] == across).all()
        alike = alike and (self.wide or across[1]) and (self.group[side] < 0).all()
        return bool(alike and not self.pressure[side])

    def plane(self, side: int) -> tuple[int, float]:
        """The direction across a side that is parallel to an axis, and its place there."""
        d = int(np.argmax(np.abs(self.normal[side])))
        return d, float(self.ends[side, :, d].mean())

    def on(self, other: Surface, turn: int = 1) -> tuple[list[Piece], list[Piece]]:
        """The parts of the sides here that lie on sides there with the same outward normal, or for
        turn = -1 with the opposite one, and the parts that lie on none."""
        found, bare = [], []
        for i, (a, b) in enumerate(self.ends):
            size = float(np.linalg.norm(b - a))
            along = (b - a) / size
            s = (other.ends - a) @ along
            h = (other.ends - a) @ self.normal[i]
            low, high = np.maximum(s.min(axis=1), 0), np.minimum(s.max(axis=1), size)
            near = turn * (other.normal @ self.normal[i]) > 0
            near &= high - low > 4 * self.reach
            slope = (h[:, 1] - h[:, 0]) / np.where(near, s[:, 1] - s[:, 0], 1)
            off = [np.abs(h[:, 0] + slope * (x - s[:, 0])) for x in (low, high)]
            near &= np.maximum(*off) <= self.reach
            end = 0.0
            for j in sorted(np.flatnonzero(near), key=lambda j: low[j]):
                if low[j] < end - 4 * self.reach:
                    raise ValueError("two outer sides lie on each other and point the same way")
                if low[j] > end + 4 * self.reach:
                    bare.append(Piece(i, -1, end, float(low[j])))
                away = float(off[0][j] + off[1][j]) / 2
                found.append(Piece(i, int(j), float(low[j]), float(high[j]), away))
                end = float(high[j])
            if size > end + 4 * self.reach:
                bare.append(Piece(i, -1, end, size))
        return found, bare

    def inner_cracks(self) -> float:
        """The area of the cracks in the model whose two faces lie on each other."""
        return sum(self.area(p.side, p.start, p.stop) for p in self.on(self, -1)[0]) / 2

    def no_pressure_near(self, sides: Iterable[int]) -> None:
        """A pressure beside the mouth of a crack would act in the crack too."""
        loaded = self.ends[self.pressure > 0].reshape(-1, 2)
        for side in sides:
            away = np.linalg.norm(self.ends[side][:, None] - loaded, axis=2)
            if (away <= 4 * self.reach).any():
                raise ValueError(
                    "a crack begins at a side under pressure. The pressure would act on the faces "
                    "of the crack too, and this program does not know such cracks"
                )


def open_faces(surface: Surface) -> None:
    """No load and no support may act on two sides that lie on each other."""
    faces = {piece.side for piece in surface.on(surface, -1)[0]}
    if any(not surface.free(side) for side in faces):
        raise ValueError("a load or a support acts on the face of a crack")
    surface.no_pressure_near(faces)


def compare(
    first: Surface, later: Surface
) -> tuple[float, dict[int, int], dict[tuple[int, float], float], float]:
    """The area of the crack faces that the later stage has more, which group of sides that move as
    one is which, the part of the area on each plane of symmetry, and the volume between the
    surfaces. All other parts of the surfaces must be equal."""
    if first.on(later)[1]:
        raise ValueError(
            "an outer side of the first file is missing in a later file, or lies elsewhere. "
            f"Places are the same if they are nearer than {later.reach:.2g}. The nodes need enough "
            "digits, and curved sides need the same nodes in all files"
        )
    new, partner, planes, between = 0.0, {}, {}, 0.0
    highest = max(np.abs(first.pressure).max(), np.abs(later.pressure).max())
    found, bare = later.on(first)
    for side, old, start, stop, away in found:
        between += away * later.area(side, start, stop)
        if first.symmetric(old) and later.free(side):
            area, plane = later.area(side, start, stop), first.plane(old)
            plane = next((p for p in planes if same_plane(p, plane, first.reach)), plane)
            planes[plane] = planes.get(plane, 0.0) + area
            new += area
            continue
        if (later.held[side] != first.held[old]).any():
            raise ValueError("the files differ in the supports, not only by cracks")
        if abs(later.pressure[side] - first.pressure[old]) > 1e-9 * highest:
            raise ValueError("the files differ in the pressure, not only by cracks without load")
        for mine, its in zip(later.group[side].tolist(), first.group[old].tolist(), strict=True):
            if (mine < 0) != (its < 0) or partner.setdefault(mine, its) != its:
                raise ValueError("the files differ in the sides that move as one")
    partner.pop(-1, None)
    if len(set(partner.values())) != len(partner):
        raise ValueError("the files differ in the sides that move as one")
    for d, place in planes:
        for surface in (first, later):
            level = np.abs(surface.ends[:, :, d] - place).max(axis=1) <= 4 * surface.reach
            level = np.flatnonzero(level)
            if any(not (surface.free(k) or surface.symmetric(k)) for k in level):
                raise ValueError(
                    f"a load or another support acts on the plane {'xy'[d]} = {place:.6g}, on "
                    "which a crack grows"
                )
            surface.no_pressure_near(k for k in level if surface.free(k))
    faces, _ = later.on(later, -1)
    fresh: dict[int, list[Piece]] = {}
    for piece in bare:
        fresh.setdefault(piece.side, []).append(piece)
    for side, _, start, stop, _ in bare:
        covered = 0.0
        for p in (p for p in faces if p.side == side and p.stop > start and p.start < stop):
            # the opposite face must be new too
            a, b = later.ends[side]
            c, d = later.ends[p.other]
            along, across = (b - a) / np.linalg.norm(b - a), (d - c) / np.linalg.norm(d - c)
            low, high = max(start, p.start), min(stop, p.stop)
            here = sorted(float((a + x * along - c) @ across) for x in (low, high))
            for q in fresh.get(p.other, []):
                covered += max(0.0, min(here[1], q.stop) - max(here[0], q.start))
        if not later.free(side) or covered < stop - start - 8 * later.reach:
            raise ValueError(
                "a later file has an outer side that the first file does not have, and that is not "
                "one of the two faces of a crack without load"
            )
        new += later.area(side, start, stop)
    return new, partner, planes, between


def same_plane(one: tuple[int, float], other: tuple[int, float], reach: float) -> bool:
    return one[0] == other[0] and abs(one[1] - other[1]) <= 4 * reach


def single_forces(model: Model) -> np.ndarray:
    """The forces on the sides that move as one, without the pressure there, and their rounding."""
    body = model.body
    ends = body.nodes[body.sides]
    size = np.linalg.norm(ends[:, 1] - ends[:, 0], axis=1)
    if model.kind == REVOLUTION:
        size = size * np.pi * ends[:, :, 0].sum(axis=1)
    force, room = body.forces[:, 1].copy(), 1e-9 * np.abs(body.forces[:, 1])
    for d in range(2):
        tied = body.group[:, d] >= 0
        pressed = body.traction[tied, d] * size[tied]
        np.add.at(force, body.group[tied, d], -pressed)
        np.add.at(room, body.group[tied, d], 1e-9 * np.abs(pressed))
    return np.column_stack([force, room])


def same_component(
    models: list[Model], area: np.ndarray, copies: float
) -> tuple[np.ndarray, list[str], np.ndarray]:
    """The stages must be one body under one load and with the same supports, but for the cracks.
    The areas must be those of the cracks in the files. They are returned, with what is taken as a
    plane of symmetry, and with the volume between the surfaces as a share of the body."""
    first = models[0]
    surface, grown, said, off, known = Surface.of(first), [0.0], [], [0.0], []
    open_faces(surface)
    forces = single_forces(first)
    for model, added in zip(models[1:], area[1:], strict=True):
        if (model.kind, model.creep, model.thickness) != (first.kind, first.creep, first.thickness):
            raise ValueError("the files differ in the kind of body, the creep law or the thickness")
        later = Surface.of(model)
        open_faces(later)
        new, partner, planes, between = compare(surface, later)
        known += [p for p in planes if not any(same_plane(p, k, surface.reach) for k in known)]
        where = " and ".join(
            f"by {part * copies / 2:.6g} on the plane {'xy'[d]} = {round(place, 9):g}"
            for (d, place), part in sorted(planes.items())
        )
        if len({d for d, _ in known}) < len(known):
            raise ValueError(
                f"supports are gone {where}, on two parallel planes over all files. No body has "
                "two parallel planes of symmetry"
            )
        if copies < 2 ** len(known):
            raise ValueError(
                f"supports are gone {where}. The program takes this as a crack on a plane of "
                f"symmetry. The files have {len(known)} of them, so the component has more than "
                f"{copies:g} times the model"
            )
        ours, its = model.body.forces, first.body.forces
        if not len(partner) == len(ours) == len(its):
            raise ValueError("the files differ in the sides that move as one")
        own = single_forces(model)
        for mine, old in partner.items():
            (force, room), (its_force, its_room) = own[mine], forces[old]
            if ours[mine, 0] != its[old, 0] or abs(force - its_force) > room + its_room:
                raise ValueError("the files differ in the forces on the sides that move as one")
        found = new * copies / 2
        if abs(found - added) > 2e-3 * abs(added):
            raise ValueError(
                f"the cracks in the files grow by the area {found:.6g}, not by {added:.6g}. (Each "
                "crack has two faces, and --copies counts the models in the whole component.)"
                + (f" Of this, supports are gone {where}" if where else "")
            )
        grown.append(found)
        said.append(where)
        off.append(between / later.volume)
    return np.array(grown), said, np.array(off)


def down(value: float, digits: int = 4) -> str:
    """So many digits, never rounded up."""
    unit = Decimal(1).scaleb(Decimal(value).adjusted() + 1 - digits)
    return f"{float((Decimal(value) / unit).to_integral_value(ROUND_FLOOR) * unit):.{digits}g}"


def up(value: float, digits: int = 4) -> str:
    unit = Decimal(1).scaleb(Decimal(value).adjusted() + 1 - digits)
    return f"{float((Decimal(value) / unit).to_integral_value(ROUND_CEILING) * unit):.{digits}g}"


def early(least: float, redistribution: float, exponent: float) -> float:
    """Theorem 6: the least time with early creep, from the one for steady creep. It is
    (r^m + t^m)^(1/m) - r with m = 1 / (1 - exponent), written so that nothing small is lost."""
    power, share = 1 / (1 - exponent), least / redistribution
    if share <= 1:
        return redistribution * float(np.expm1(np.log1p(share**power) / power))
    return least * float(np.exp(np.log1p(share**-power) / power)) - redistribution


def stage(path: Path, share: float, most: int, check: bool) -> tuple[str, Bounds]:
    model = Model.read(path)
    return check_reading(model, path) if check else "", model.bounds(share=share, most=most)


def main(arguments: list[str] | None = None) -> None:
    text = (__doc__ or "").split("\n\n")
    parser = argparse.ArgumentParser(description=text[0], epilog="\n\n".join(text[2:]))
    parser.formatter_class = argparse.RawDescriptionHelpFormatter
    parser.add_argument(
        "stages", nargs="+", metavar="FILE=AREA", help="input file = added cracked area"
    )
    parser.add_argument("--growth", type=float, required=True, help="constant of the growth law")
    parser.add_argument("--exponent", type=float, required=True, help="exponent of the growth law")
    parser.add_argument(
        "--front", type=float, required=True, help="most length of all crack fronts"
    )
    parser.add_argument("--copies", type=float, required=True, help="models in the whole component")
    parser.add_argument(
        "--redistribution",
        type=float,
        help="redistribution time in secondary creep, for a least time that includes early creep",
    )
    parser.add_argument(
        "--gap", type=float, default=0.01, help="aim for the distance of the two values"
    )
    parser.add_argument(
        "--most", type=int, default=20000, help="triangles at which the program stops"
    )
    parser.add_argument("--no-check", action="store_true", help="do not run CalculiX")
    given = parser.parse_args(arguments)
    paths, areas = zip(*(stage.rsplit("=", 1) for stage in given.stages), strict=True)
    paths, area = [Path(path) for path in paths], np.array(areas, dtype=float)
    if len(area) < 2 or area[0] or not (np.diff(area) > 0).all():
        parser.error("the areas must begin with 0 and rise")
    law = [given.growth, given.exponent, given.front, given.copies]
    if min(law) <= 0 or not np.isfinite([*law, *area]).all():
        parser.error("the growth law, the front and the copies must be above 0 and finite")

    late = given.redistribution
    if late is not None and not (0 < late < np.inf and given.exponent < 1):
        parser.error("early creep needs a redistribution time above 0 and an exponent below 1")

    models = [Model.read(path) for path in paths]
    area, planes, off = same_component(models, area, given.copies)
    if (np.diff(area) <= 0).any():
        raise ValueError("the areas of the cracks in the files do not rise")
    constant, n = models[0].creep
    if late is not None and given.exponent > n / (n + 1):
        raise ValueError(
            "early creep is only covered for a growth law with an exponent up to "
            f"{down(n / (n + 1), 3)}"
        )
    print(f"{models[0].kind}, creep rate {constant:g} * stress^{n:g}")
    inner = Surface.of(models[0]).inner_cracks() * given.copies
    print(
        f"The first file has cracks of the area {inner:.4g}, without those on planes of symmetry."
    )
    if constant < SMALLEST:
        print(
            f"Note: CalculiX 2.21 takes the creep constant as {SMALLEST:g}. This program does not."
        )
    if (bend := max(model.bend for model in models)) > 1e-3:
        print(
            f"Note: curved sides are taken as straight between the nodes. They bend by {bend:.1%}."
        )
    for path, where in zip(paths[1:], planes, strict=True):
        if where:
            print(f"Taken as crack growth: in {path.name} the support is gone {where}.")
    check = not given.no_check and shutil.which("ccx") is not None
    if not check:
        print("Note: CalculiX did not check how the files were read.")
    count = len(paths)
    with ProcessPoolExecutor(min(count, os.cpu_count() or 1)) as pool:
        options = ([given.gap] * count, [given.most] * count, [check] * count)
        found = list(pool.map(stage, paths, *options))
    for path, (said, _) in zip(paths, found, strict=True):
        if said:
            print(f"{path.name}: {said}")

    lower = np.array([bounds.lower for _, bounds in found]) * given.copies
    upper = np.array([bounds.upper for _, bounds in found]) * given.copies
    print(
        f"\n{'file':24} {'added area':>12} {'creep power, from':>18} {'to':>12} {'least time':>12}"
        + (f" {'with early creep':>17}" if late is not None else "")
    )
    for k, path in enumerate(paths):
        if k and upper[k] <= lower[:k].max():
            raise ValueError(f"the creep power falls at {path.name}, so its cracks are not longer")
        if k and n * upper[k] * off[k] > SLACK * (upper[k] - lower[0]):
            raise ValueError(
                f"the body in {path.name} is not exactly that of the first file. Between the outer "
                f"sides lie {off[k]:.2g} of the volume. This can change the creep power by more "
                f"than {SLACK:.1%} of its rise. Give the places of the nodes more digits"
            )
        time, more = "-", "-"
        if k:
            power = np.array([lower[0], *upper[1 : k + 1]])
            least = in_steps(area[: k + 1], power, given.front, given.exponent) / given.growth
            time = down(least)
            more = down(early(least, late, given.exponent)) if late is not None else "-"
        values = f"{down(lower[k], 5):>18} {up(upper[k], 5):>12}"
        more = f" {more:>17}" if late is not None else ""
        print(f"{path.name:24} {area[k]:12.5g} {values} {time:>12}{more}")
    if (wide := (1 - lower / upper).max()) > given.gap:
        print(f"Note: the two values are still {wide:.1%} apart. More triangles (--most) help.")
    if late is not None and least < late:
        print(
            "Note: the least time in steady creep is below the redistribution time. The "
            "cracks may grow to the end in early creep. R5 uses its formula only for slow growth."
        )
    print(LIMITS)
    if late is None:
        print("Early creep and elastic strains are left out: cracks grow faster at the start.")
    else:
        print(EARLY)
    print("Damage away from the cracks is left out. See README.md.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, OSError) as problem:
        sys.exit(f"Refused: {problem}")
