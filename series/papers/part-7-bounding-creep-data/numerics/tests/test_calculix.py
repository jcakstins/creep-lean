"""Part VII: the one-run bound for an input file of CalculiX, and CalculiX's own creep runs."""

from importlib.resources import files

import numpy as np
import pytest

from part7.calculix import Law, Model, read_blocks
from part7.materials import Band
from part7.solid import Solid, hoop_strain, plate_with_hole
from part7.yielding import Metal

MODULUS = 183000.0
# a steel in MPa and h: the constant of Norton's law is 2e-24, less than CalculiX accepts
STEEL = Law(Band(7.82, 1.5), 8.06e-6, 240.0)


def deck(solid: Solid, load: np.ndarray) -> str:
    """An input file for this mesh with gaps in the numbers, sets, and rows over two lines. Elements
    with another modulus get a material of their own."""
    held = np.setdiff1d(np.arange(solid.nodes.size), solid.free)
    sides = [held[held % 3 == axis] // 3 * 10 + 7 for axis in range(3)]
    lines = ["*Heading", "a plate with a hole", "** a comment", "*Node, nset=Every"]
    for number, place in enumerate(solid.nodes):
        lines.append(", ".join([str(10 * number + 7), *(f"{x:.12g}" for x in place)]))
    lines.append(f"*Element, type=C3D{solid.cells.shape[1]}, elset=Every")
    for number, cell in reversed(list(enumerate(10 * solid.cells + 7))):
        lines += [f"{3 * number + 5}, {cell[0]}, {cell[1]},", ", ".join(map(str, cell[2:]))]
    lines += ["*Nset, nset=Left", *map(str, sides[0]), "*Nset, nset=Sides", "Left"]
    lines += ["*Nset, nset=Low", *map(str, sides[1]), "*Boundary", "Sides, 1", "low, 2, 2"]
    lines += [f"{node}, 3, 3, 0." for node in sides[2]]
    lines += ["*Material, name=steel", "*Elastic", f"{MODULUS}, 0.3"]
    lines.append("*Solid section, elset=Every, material=steel")
    if (other := np.flatnonzero(np.broadcast_to(solid.modulus, len(solid.cells)) != 1)).size:
        lines += ["*Elset, elset=Layer", *map(str, 3 * other + 5), "*Material, name=layer"]
        lines += ["*Elastic", f"{MODULUS * solid.modulus[other[0]]}, 0.3"]
        lines.append("*Solid section, elset=Layer, material=layer")
    lines += ["*Step", "*Static", "*Cload"]
    for place, force in zip(solid.free, load, strict=True):
        if force:
            lines.append(f"{10 * (place // 3) + 7}, {place % 3 + 1}, {force:.12g}")
    return "\n".join([*lines, "*Node file", "U", "*End step"])


def model(text: str) -> Model:
    return Model(tuple(read_blocks(text)))


def plate() -> tuple[Solid, np.ndarray, Model]:
    solid, unit = plate_with_hole(3, 2)
    return solid, 150 * unit, model(deck(solid, (150 * unit).tolist()))


def test_a_file_is_read_as_calculix_reads_it():
    solid, load, read = plate()
    np.testing.assert_allclose(read.solid.nodes, solid.nodes, atol=1e-11)
    np.testing.assert_array_equal(read.solid.cells, solid.cells)
    np.testing.assert_array_equal(read.solid.free, solid.free)
    np.testing.assert_allclose(read.load, load, atol=1e-4 * load.max())


def test_quadratic_elements_under_pressure_match_calculix():
    pipe = Model.read(files("part7") / "pipe.inp")
    forces = np.zeros(pipe.solid.nodes.size)
    forces[pipe.solid.free] = pipe.load
    end = pipe.solid.nodes[:, 2] > 219.9
    # by hand: the end of half a pipe carries 30 MPa on half a circle of radius 80
    assert forces[2::3][end].sum() == pytest.approx(30 * np.pi / 2 * 80**2, rel=1e-3)


@pytest.mark.parametrize(
    ("old", "new", "message"),
    [
        pytest.param("*Cload", "*Temperature\n7, 20.\n*Cload", "TEMPERATURE", id="another load"),
        pytest.param("*Cload", "*Cload, amplitude=A", "steady", id="a load that changes"),
        pytest.param("low, 2, 2", "low, 2, 2, 0.1", "zero", id="a support that moves"),
        pytest.param("low, 2, 2", "high, 2, 2", "HIGH", id="a set without nodes"),
        pytest.param("*Step", "*Step, nlgeom", "small strains", id="large strains"),
        pytest.param("183000.0, 0.3", "183000.0, 0.3, 20.", "isotropic", id="temperatures"),
        pytest.param("183000.0, 0.3", "1.83000000000000000e+05, 0.3", "characters", id="long"),
        pytest.param("type=C3D4", "type=C3D8", "C3D8", id="other elements"),
        pytest.param("section, elset=Every", "section, elset=5", "no material", id="no material"),
    ],
)
def test_a_file_that_the_bound_does_not_cover_is_refused(old: str, new: str, message: str):
    solid, unit = plate_with_hole(3, 2)
    text = deck(solid, unit.tolist())
    assert text.count(old) == 1
    with pytest.raises(ValueError, match=message):
        assert model(text.replace(old, new)).solid


def test_a_bar_creeps_in_calculix_as_by_hand():
    # a cube of six tetrahedra under a uniform tension of 200 MPa has one stress
    corners = np.array([[x, y, z] for z in (0, 1) for y in (0, 1) for x in (0, 1)], dtype=float)
    paths = ((1, 3), (3, 2), (2, 6), (6, 4), (4, 5), (5, 1))
    cells = np.array([[0, a, b, 7] for a, b in paths])
    held = [3 * np.flatnonzero(corners[:, axis] == 0) + axis for axis in range(3)]
    free = np.setdiff1d(np.arange(24), np.concatenate(held))
    cube = Solid(corners, cells, free)
    pull = np.zeros(24)
    for cell in cells:
        face = cell[corners[cell, 0] == 1]
        if len(face) == 3:
            pull[3 * face] += 200 / 6
    bar = model(deck(cube, pull[free].tolist()))
    stretch = cube.mean_strain(np.ones(6, dtype=bool), np.array([1.0, 0, 0]))
    times = np.array([0.0, 100, 1000])
    for multiplier in (1.0, 1 / 1.5):
        run = bar.creep_run(STEEL, np.full(6, multiplier), times, 1)
        creep = multiplier * 8.06e-6 * (200 / 240) ** 7.82 * times
        # CalculiX solves for the creep of an increment to one part in 10,000
        np.testing.assert_allclose(run.displacements @ stretch, 200 / MODULUS + creep, rtol=1e-4)
        np.testing.assert_allclose(run.creep[:, 0, 0], creep, rtol=1e-4, atol=1e-9)
        np.testing.assert_allclose(run.creep[:, 0, 1], -run.creep[:, 0, 0] / 2, atol=1e-9)


def test_calculix_and_the_model_solve_the_same_creep_problem():
    solid, _, read = plate()
    times, hoop = 2000 * np.linspace(0, 1, 9) ** 3, hoop_strain(solid)
    multiplier = np.random.default_rng(3).choice([1 / 1.5, 1, 1.5], len(solid.cells))
    one = read.one_run(STEEL, times, direction=hoop)
    ours = one.forward(np.tile(multiplier, (8, 1))).creep * read.strain_unit(STEEL)
    ends = [read.creep_run(STEEL, multiplier, times, parts).creep for parts in (4, 8)]
    errors = [np.linalg.norm(end - ours) / np.linalg.norm(ours) for end in ends]
    assert errors[1] < 0.6 * errors[0] < 0.01
    # backward Euler has an error in proportion to the increment, which two runs remove
    better = np.linalg.norm(2 * ends[1] - ends[0] - ours) / np.linalg.norm(ours)
    assert better < 0.1 * errors[1]


def layered_plate() -> Model:
    """The plate with a hole, with a second metal of 0.6 times the modulus in half of its elements,
    and the elements of that metal."""
    solid, unit = plate_with_hole(4, 3)
    soft = np.arange(len(solid.cells)) % 2 == 0
    solid = Solid(solid.nodes, solid.cells, solid.free, modulus=np.where(soft, 0.6, 1.0))
    return model(deck(solid, (150 * unit).tolist()))


def test_two_metals_creep_in_calculix_as_in_the_model():
    read = layered_plate()
    slow = np.where(read.element_set("layer"), 0.1, 1.0)
    law = Law(Band(7.82, 1.5, read.solid.at_points(slow)), 8.06e-6, 240.0)
    times = 2000 * np.linspace(0, 1, 9) ** 3
    ours = read.one_run(law, times).forward(np.ones((8, len(slow)))).creep * read.strain_unit(law)
    ends = [read.creep_run(law, np.ones(len(slow)), times, parts).creep for parts in (4, 8)]
    better = np.linalg.norm(2 * ends[1] - ends[0] - ours) / np.linalg.norm(ours)
    assert better < 1e-3


def test_two_metals_yield_in_calculix_as_in_the_model():
    read = layered_plate()
    limits = np.where(read.element_set("layer"), 170.0, 240.0)
    yields, share = read.solid.at_points(limits), np.linspace(0, 1, 5)
    no_creep, metal = Band(5, 1.0, 1e-30), Metal(yields, yields)
    one = read.solid.one_run(np.outer(share, read.load), no_creep, share, metal=metal)
    ours = one.run(1.0).plastic[-1]
    theirs = read.plastic_run(limits, 4) * read.modulus
    assert np.any(theirs, axis=1).sum() > 10
    assert np.linalg.norm(ours - theirs) < 0.01 * np.linalg.norm(theirs)


def test_no_run_of_calculix_passes_the_bound():
    solid, _, read = plate()
    times, hoop = 2000 * np.linspace(0, 1, 17) ** 3, hoop_strain(solid)
    one, unit = read.one_run(STEEL, times, direction=hoop), read.strain_unit(STEEL)
    middle = one.run(1.0)
    # one run of CalculiX under a little more than the load is enough for a bound
    extra = 0.03 * one.even_extra
    trial = read.creep_run(STEEL, np.ones(len(solid.cells)), times, 2, extra * STEEL.stress * hoop)
    bounds = [one.recipe(middle).bound, one.bound(extra, trial.creep / unit)[0]]
    fast = one.raises(middle).reshape(16, len(solid.cells)).mean(axis=0) > 0.5
    rng, found = np.random.default_rng(5), []
    for multiplier in (
        np.full(len(solid.cells), 1.5),
        np.where(fast, 1.5, 1 / 1.5),
        *(1.5 ** rng.uniform(-1, 1, (3, len(solid.cells)))),
    ):
        run = read.creep_run(STEEL, multiplier, times, 4)
        found.append(run.displacements[-1] @ hoop / unit)
    assert middle.value < max(found) <= min(bounds)
    assert min(bounds) < 1.5 * max(found)
