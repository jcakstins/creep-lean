# /// script
# requires-python = ">=3.13"
# dependencies = ["gmsh==4.13.1", "numpy>=2.3"]
# ///
"""Writes `src/part7/branch.inp`, the CalculiX model of a steam pipe with a branch:

uv run --script mesh/branch.py                    # the model of the study
uv run --script mesh/branch.py 0.5 finer.inp      # the same with elements of half the size

`paper/pipe.py` makes a family of meshes with the second form. Only this script needs the
mesh generator gmsh.

A quarter of the part, cut by the planes y = 0 and z = 0. Lengths in mm, stresses in MPa. The
pressure is on the inside. The far ends of pipe and branch carry the pull of closed ends."""

import sys
import tomllib
from pathlib import Path

import gmsh
import numpy as np

SHAPE = tomllib.loads((Path(__file__).parent / "branch.toml").read_text(encoding="utf-8"))
PIPE, BRANCH, FILLET = SHAPE["pipe"], SHAPE["branch"], SHAPE["fillet"]
COARSE, FINE = 28.0, 4.0  # the edges of the largest and the smallest elements
REACH = 140.0  # how far from a small element the largest ones start
PRESSURE, MODULUS, POISSON = 30.0, 183000.0, 0.3
FACES = ((0, 1, 2), (0, 3, 1), (1, 3, 2), (2, 3, 0))  # P1 to P4 of a tetrahedron in CalculiX


def shape() -> None:
    model = gmsh.model.occ
    length, end = PIPE["half_length"], BRANCH["end"]
    pipe = (3, model.addCylinder(0, 0, -length, 0, 0, 2 * length, PIPE["outside"]))
    branch = (3, model.addCylinder(0, 0, 0, end, 0, 0, BRANCH["outside"]))
    ((_, both),), _ = model.fuse([pipe], [branch])
    model.synchronize()
    side = BRANCH["outside"] + 1
    model.fillet([both], edges([85, -side, -side], [PIPE["outside"] + 1, side, side]), [FILLET])
    bores = [
        (3, model.addCylinder(0, 0, -length, 0, 0, 2 * length, PIPE["inside"])),
        (3, model.addCylinder(0, 0, 0, end, 0, 0, BRANCH["inside"])),
    ]
    hollow, _ = model.cut([(3, both)], bores)
    quarter = (3, model.addBox(-2 * end, 0, 0, 4 * end, 2 * end, 2 * length))
    model.intersect(hollow, [quarter])
    model.synchronize()


def edges(low: list[float], high: list[float]) -> list[int]:
    """The edges that lie in a box."""
    return entities(1, low, high)


def entities(kind: int, low: list[float], high: list[float]) -> list[int]:
    found = [tag for _, tag in gmsh.model.getEntitiesInBoundingBox(*low, *high, kind)]
    if not found:
        raise RuntimeError("nothing in the box")
    return found


def small_near(kind: str, tags: list[int], reach: float, scale: float) -> int:
    """Elements of the smallest size up to `reach` from these curves or surfaces, and larger ones
    further away."""
    field = gmsh.model.mesh.field
    distance, size = field.add("Distance"), field.add("Threshold")
    field.setNumbers(distance, kind, tags)
    field.setNumber(distance, "Sampling", 60)
    sizes = {"SizeMin": FINE * scale, "SizeMax": COARSE * scale, "DistMin": reach, "DistMax": REACH}
    for name, value in {"InField": distance, **sizes}.items():
        field.setNumber(size, name, value)
    return size


def mesh(scale: float) -> tuple[np.ndarray, np.ndarray]:
    """Nodes and elements of 10 nodes, small at the edge where the two bores meet and at the
    rounded corner outside."""
    field, side = gmsh.model.mesh.field, BRANCH["inside"] + 0.1
    crotch = edges([60, -0.1, -0.1], [PIPE["inside"] + 0.1, side, side])
    rounded = entities(2, [85, -1, -4], [110, 50, 54])
    least = field.add("Min")
    sizes = [
        small_near("CurvesList", crotch, 14, scale),
        small_near("SurfacesList", rounded, 3, scale),
    ]
    field.setNumbers(least, "FieldsList", sizes)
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
    rows = order[np.searchsorted(tags[order], used)]
    return places.reshape(-1, 3)[rows].round(6), cells.reshape(-1, 10)


def pull(inside: float, outside: float) -> float:
    """The tension in the wall of a closed tube."""
    return PRESSURE * inside**2 / (outside**2 - inside**2)


def deck(nodes: np.ndarray, cells: np.ndarray) -> list[str]:
    x, y, z = nodes.T
    close = 1e-3
    pipe, branch = np.hypot(x, y), np.hypot(y, z)
    pressures = {
        "bore of the pipe": (np.abs(pipe - PIPE["inside"]) < close, PRESSURE),
        "bore of the branch": ((np.abs(branch - BRANCH["inside"]) < close) & (x > 0), PRESSURE),
        "end of the pipe": (
            z > PIPE["half_length"] - close,
            -pull(PIPE["inside"], PIPE["outside"]),
        ),
        "end of the branch": (
            x > BRANCH["end"] - close,
            -pull(BRANCH["inside"], BRANCH["outside"]),
        ),
    }
    back = np.argmin(np.linalg.norm(nodes - [-PIPE["outside"], 0, 0], axis=1))
    lines = ["** Written by mesh/branch.py", "*NODE, NSET=ALL"]
    lines += [f"{i}, {a:.10g}, {b:.10g}, {c:.10g}" for i, (a, b, c) in enumerate(nodes, 1)]
    lines.append("*ELEMENT, TYPE=C3D10, ELSET=ALL")
    lines += [", ".join(map(str, [i, *(cell + 1)])) for i, cell in enumerate(cells, 1)]
    for name, held in (("Y0", np.abs(y) < close), ("Z0", np.abs(z) < close)):
        lines += [f"*NSET, NSET={name}", *(str(i + 1) for i in np.flatnonzero(held))]
    lines += ["*BOUNDARY", "Y0, 2", "Z0, 3", f"{back + 1}, 1"]
    lines += ["*MATERIAL, NAME=STEEL", "*ELASTIC", f"{MODULUS:g}, {POISSON:g}"]
    lines += ["*SOLID SECTION, ELSET=ALL, MATERIAL=STEEL", "*STEP", "*STATIC"]
    for name, (on, pressure) in pressures.items():
        lines += [f"** {name}", "*DLOAD"]
        for face, corners in enumerate(FACES, 1):
            for cell in np.flatnonzero(on[cells[:, corners]].all(axis=1)):
                lines.append(f"{cell + 1}, P{face}, {pressure:.10g}")
    return [*lines, "*END STEP", ""]


def main() -> None:
    source = Path(__file__).resolve().parents[1] / "src" / "part7" / "branch.inp"
    scale, target = (float(sys.argv[1]), Path(sys.argv[2])) if sys.argv[1:] else (1.0, source)
    gmsh.initialize()
    gmsh.option.setNumber("General.Terminal", 0)
    shape()
    nodes, cells = mesh(scale)
    gmsh.finalize()
    target.write_text("\n".join(deck(nodes, cells)), encoding="utf-8")
    print(f"{len(nodes)} nodes, {len(cells)} elements in {target.name}")


if __name__ == "__main__":
    main()
