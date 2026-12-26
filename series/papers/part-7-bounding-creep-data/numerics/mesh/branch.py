# /// script
# requires-python = ">=3.13"
# dependencies = ["gmsh==4.13.1", "numpy>=2.3"]
# ///
"""Writes a CalculiX model of a tube with a branch, whose shape and load are in a file next to this
one. `pipe` is a thick steam pipe, `tube` a thin boiler tube with a carburised layer outside.

uv run --script mesh/branch.py pipe                    # writes src/part7/pipe.inp for the study
uv run --script mesh/branch.py tube 0.7 1.0 other.inp  # elements of 0.7 the size, a layer of 1 mm

The studies in `paper/` make families of meshes with the second form. Only this script needs the
mesh generator gmsh.

A quarter of the part, cut by the planes y = 0 and z = 0. Lengths in mm, stresses in MPa. The
pressure is on the inside. The far ends of tube and branch carry the pull of closed ends.

A layer is a sheet of thin elements. The rest of the wall, whose outer surface is the true one moved
inwards by the depth of the layer, is meshed first. Then each face on it grows outwards along the
normals of the surface."""

import argparse
import tomllib
from pathlib import Path
from typing import NamedTuple

import gmsh
import numpy as np

FACES = ((0, 1, 2), (0, 3, 1), (1, 3, 2), (2, 3, 0))  # P1 to P4 of a tetrahedron in CalculiX
EDGES = ((0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3))  # that the mid-side nodes 5 to 10 are on
CLOSE = 1e-3


class Mesh(NamedTuple):
    nodes: np.ndarray
    cells: np.ndarray
    in_layer: np.ndarray


class Part:
    """A tube along z with a branch along x. `depth` is that of the layer."""

    def __init__(self, shape: dict, depth: float) -> None:
        self.shape, self.depth = shape, depth
        self.pipe, self.branch = shape["pipe"], shape["branch"]
        self.length, self.end = self.pipe["half_length"], self.branch["end"]

    def build(self) -> None:
        """The wall below the layer. A rounded corner between two surfaces that move inwards by some
        depth has a radius that is larger by that depth."""
        model = gmsh.model.occ
        outside, side = self.pipe["outside"] - self.depth, self.branch["outside"] - self.depth
        pipe = (3, model.addCylinder(0, 0, -self.length, 0, 0, 2 * self.length, outside))
        branch = (3, model.addCylinder(0, 0, 0, self.end, 0, 0, side))
        ((_, both),), _ = model.fuse([pipe], [branch])
        model.synchronize()
        low = np.sqrt(outside**2 - side**2) - 1
        corner = entities(1, [low, -side - 1, -side - 1], [outside + 1, side + 1, side + 1])
        model.fillet([both], corner, [self.shape["fillet"] + self.depth])
        bores = [
            (3, model.addCylinder(0, 0, -self.length, 0, 0, 2 * self.length, self.pipe["inside"])),
            (3, model.addCylinder(0, 0, 0, self.end, 0, 0, self.branch["inside"])),
        ]
        hollow, _ = model.cut([(3, both)], bores)
        quarter = (
            3,
            model.addBox(-2 * self.end, 0, 0, 4 * self.end, 2 * self.end, 2 * self.length),
        )
        model.intersect(hollow, [quarter])
        model.synchronize()

    def mesh(self, scale: float) -> Mesh:
        """Elements of 10 nodes, small at the edge where the two bores meet and at the rounded
        corner outside."""
        field, sizes = gmsh.model.mesh.field, self.shape["elements"]
        inside, side = self.pipe["inside"], self.branch["inside"] + 0.1
        outside, foot = self.pipe["outside"], self.branch["outside"] + self.shape["fillet"]
        low = np.sqrt(inside**2 - side**2) - 1
        crotch = entities(1, [low, -0.1, -0.1], [inside + 0.1, side, side])
        low = np.sqrt(outside**2 - foot**2) - 1
        high = [outside + self.shape["fillet"] + 2, foot + 1, foot + 1]
        rounded = entities(2, [low, -foot, -foot], high)
        near = []
        for kind, tags, reach in (("Curves", crotch, "inside"), ("Surfaces", rounded, "outside")):
            distance, size = field.add("Distance"), field.add("Threshold")
            field.setNumbers(distance, f"{kind}List", tags)
            field.setNumber(distance, "Sampling", 60)
            field.setNumber(size, "InField", distance)
            field.setNumber(size, "SizeMin", sizes["fine"] * scale)
            field.setNumber(size, "SizeMax", sizes["coarse"] * scale)
            field.setNumber(size, "DistMin", sizes[f"fine_{reach}"])
            field.setNumber(size, "DistMax", sizes["reach"])
            near.append(size)
        least = field.add("Min")
        field.setNumbers(least, "FieldsList", near)
        field.setAsBackgroundMesh(least)
        for name in ("ExtendFromBoundary", "FromPoints", "FromCurvature"):
            gmsh.option.setNumber(f"Mesh.MeshSize{name}", 0)
        gmsh.model.mesh.generate(3)
        gmsh.model.mesh.optimize("Netgen")
        gmsh.model.mesh.setOrder(2)
        gmsh.model.mesh.optimize("HighOrder")
        tags, places, _ = gmsh.model.mesh.getNodes()
        _, _, (corners,) = gmsh.model.mesh.getElements(3)
        # gmsh has the last two mid-side nodes the other way round
        cells = corners.reshape(-1, 10)[:, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8]]
        used, cells = np.unique(cells, return_inverse=True)
        order = np.argsort(tags)
        nodes = places.reshape(-1, 3)[order[np.searchsorted(tags[order], used)]]
        cells = cells.reshape(-1, 10)
        wall = Mesh(nodes, cells, np.zeros(len(cells), dtype=bool))
        if self.depth:
            wall = self.with_layer(wall, used)
        return wall._replace(nodes=wall.nodes.round(6))

    def with_layer(self, wall: Mesh, tags: np.ndarray) -> Mesh:
        """The mesh with the layer on it, one element of three tetrahedra deep over each face.
        `tags` are the numbers of the nodes in gmsh."""
        faces, normals = [], np.zeros_like(wall.nodes)
        for _, surface in gmsh.model.getEntities(2):
            numbers, _, at = gmsh.model.mesh.getNodes(2, surface, includeBoundary=True)
            rows = np.searchsorted(tags, numbers)
            if not self.is_outer(wall.nodes[rows]):
                continue
            normal = gmsh.model.getNormal(surface, at).reshape(-1, 3)
            normal *= np.sign(np.sum(normal * self.outwards(wall.nodes[rows]), axis=1))[:, None]
            set_before = normals[rows].any(axis=1)
            if np.any(np.abs(normals[rows][set_before] - normal[set_before]) > 1e-4):
                raise RuntimeError("the outer surface has an edge")
            normals[rows] = normal
            _, _, (corners,) = gmsh.model.mesh.getElements(2, surface)
            faces.append(np.searchsorted(tags, corners.reshape(-1, 6)))
        faces = np.concatenate(faces)
        on, faces = np.unique(faces, return_inverse=True)
        faces, place = faces.reshape(-1, 6), wall.nodes[on]
        normal = np.where(np.abs(place) < CLOSE, 0, normals[on])  # the cuts stay flat
        normal[place[:, 2] > self.length - CLOSE, 2] = 0
        normal[place[:, 0] > self.end - CLOSE, 0] = 0
        normal /= np.linalg.norm(normal, axis=1, keepdims=True)
        # three levels of nodes: on the wall, half way up and on the outer surface
        level = np.stack([on, *(len(wall.nodes) + np.arange(2 * len(on)).reshape(2, -1))])
        nodes = [wall.nodes, place + self.depth / 2 * normal, place + self.depth * normal]
        middle = {frozenset(pair): 3 + k for k, pair in enumerate(((0, 1), (1, 2), (2, 0)))}
        cells = []
        for face in faces:
            order = np.argsort(face[:3])  # neighbours cut the side between them the same way
            low = [(int(corner), 0) for corner in order]
            high = [(int(corner), 2) for corner in order]
            for cell in ([*low, high[2]], [*low[:2], *high[1:]], [low[0], *high]):
                x = [nodes_at(level, nodes, face, corner) for corner in cell]
                if np.linalg.det([x[1] - x[0], x[2] - x[0], x[3] - x[0]]) < 0:
                    cell[0], cell[1] = cell[1], cell[0]
                row = [level[up, face[corner]] for corner, up in cell]
                for a, b in EDGES:
                    (p, up), (q, down) = cell[a], cell[b]
                    between = p if p == q else middle[frozenset((p, q))]
                    row.append(level[(up + down) // 2, face[between]])
                cells.append(row)
        in_layer = np.concatenate([wall.in_layer, np.ones(len(cells), dtype=bool)])
        return Mesh(np.concatenate(nodes), np.concatenate([wall.cells, cells]), in_layer)

    def is_outer(self, places: np.ndarray) -> bool:
        """Whether these nodes of one surface lie on the outside, and not in a bore or a cut."""
        x, y, z = places.T
        elsewhere = (
            np.hypot(x, y) - self.pipe["inside"],
            np.hypot(y, z) - self.branch["inside"],
            *(y, z, z - self.length, x - self.end),
        )
        return not any(np.abs(away).max() < CLOSE for away in elsewhere)

    def outwards(self, places: np.ndarray) -> np.ndarray:
        """A direction that points out of the wall, at places near its outer surface."""
        x, y, z = places.T
        of_pipe, of_branch = np.stack([x, y, 0 * z], axis=1), np.stack([0 * x, y, z], axis=1)
        return np.where((x > self.pipe["outside"])[:, None], of_branch, of_pipe + of_branch)

    def pull(self, of: dict) -> float:
        """The tension in the wall of a closed tube."""
        inside, outside = of["inside"], of["outside"]
        return self.shape["pressure"] * inside**2 / (outside**2 - inside**2)

    def deck(self, mesh: Mesh, title: str) -> list[str]:
        (x, y, z), cells = mesh.nodes.T, mesh.cells
        pipe, branch, pressure = np.hypot(x, y), np.hypot(y, z), self.shape["pressure"]
        pressures = {
            "bore of the pipe": (np.abs(pipe - self.pipe["inside"]) < CLOSE, pressure),
            "bore of the branch": (
                (np.abs(branch - self.branch["inside"]) < CLOSE) & (x > 0),
                pressure,
            ),
            "end of the pipe": (z > self.length - CLOSE, -self.pull(self.pipe)),
            "end of the branch": (x > self.end - CLOSE, -self.pull(self.branch)),
        }
        back = np.argmin(np.linalg.norm(mesh.nodes - [-self.pipe["outside"], 0, 0], axis=1))
        lines = [f"** Written by mesh/branch.py {title}", "*NODE, NSET=ALL"]
        lines += [f"{i}, {a:.10g}, {b:.10g}, {c:.10g}" for i, (a, b, c) in enumerate(mesh.nodes, 1)]
        materials = {"STEEL": (~mesh.in_layer, "metal"), "LAYER": (mesh.in_layer, "layer")}
        for name, (own, _) in materials.items():
            if own.any():
                lines.append(f"*ELEMENT, TYPE=C3D10, ELSET={name}")
                lines += [
                    ", ".join(map(str, [i + 1, *(cells[i] + 1)])) for i in np.flatnonzero(own)
                ]
        for name, held in (("Y0", np.abs(y) < CLOSE), ("Z0", np.abs(z) < CLOSE)):
            lines += [f"*NSET, NSET={name}", *(str(i + 1) for i in np.flatnonzero(held))]
        lines += ["*BOUNDARY", "Y0, 2", "Z0, 3", f"{back + 1}, 1"]
        for name, (own, key) in materials.items():
            if own.any():
                modulus, poisson = (self.shape[key][of] for of in ("modulus", "poisson"))
                lines += [f"*MATERIAL, NAME={name}", "*ELASTIC", f"{modulus:g}, {poisson:g}"]
                lines += [f"*SOLID SECTION, ELSET={name}, MATERIAL={name}"]
        lines += ["*STEP", "*STATIC"]
        for name, (on, value) in pressures.items():
            lines += [f"** {name}", "*DLOAD"]
            for face, corners in enumerate(FACES, 1):
                for cell in np.flatnonzero(on[cells[:, corners]].all(axis=1)):
                    lines.append(f"{cell + 1}, P{face}, {value:.10g}")
        return [*lines, "*END STEP", ""]


def nodes_at(level: np.ndarray, nodes: list, face: np.ndarray, corner: tuple) -> np.ndarray:
    """The place of a corner of a face at one of the three levels."""
    which, up = corner
    return nodes[up][face[which]] if up else nodes[0][level[0, face[which]]]


def entities(kind: int, low: list[float], high: list[float]) -> list[int]:
    """The edges (1) or surfaces (2) that lie in a box."""
    found = [tag for _, tag in gmsh.model.getEntitiesInBoundingBox(*low, *high, kind)]
    if not found:
        raise RuntimeError("nothing in the box")
    return found


def main() -> None:
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("name", choices=("pipe", "tube"))
    parser.add_argument("scale", type=float, nargs="?", default=1.0)
    parser.add_argument("layer", type=float, nargs="?")
    parser.add_argument("target", type=Path, nargs="?")
    asked = parser.parse_args()
    shape = tomllib.loads((here / f"{asked.name}.toml").read_text(encoding="utf-8"))
    depth = shape["layer"]["depth"] if asked.layer is None else asked.layer
    target = asked.target or here.parent / "src" / "part7" / f"{asked.name}.inp"
    gmsh.initialize()
    gmsh.option.setNumber("General.Terminal", 0)
    part = Part(shape, depth)
    part.build()
    mesh = part.mesh(asked.scale)
    gmsh.finalize()
    title = f"{asked.name} {asked.scale:g} {depth:g}"
    target.write_text("\n".join(part.deck(mesh, title)), encoding="utf-8")
    print(f"{len(mesh.nodes)} nodes, {len(mesh.cells)} elements in {target.name}")


if __name__ == "__main__":
    main()
