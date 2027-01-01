"""Tests of creep_power.py and calculix_life.py. Run `pytest` in this folder.
Those at the end need `ccx`."""

from __future__ import annotations

import re
import shutil
import subprocess
from itertools import pairwise
from pathlib import Path

import creep_power
import numpy as np
import pytest
from calculix_life import (
    EARLY,
    LIMITS,
    Model,
    Surface,
    check_reading,
    down,
    early,
    main,
    read_blocks,
    same_component,
    up,
)
from crack_life import in_steps
from creep_power import (
    PLANE_STRAIN,
    PLANE_STRESS,
    REVOLUTION,
    Stresses,
    Velocities,
    corner_rule,
    split,
)
from example import deck
from scipy.integrate import quad

needs_calculix = pytest.mark.skipif(not shutil.which("ccx"), reason="CalculiX is not installed")
LONG = np.linspace(0, 0.5, 6)


def read(folder: Path, text: str) -> Model:
    path = folder / "model.inp"
    path.write_text(text, encoding="utf-8")
    return Model.read(path)


def plate(kind: str = "CPS8R", crack: float = 0.0, n: float = 3, cells: int = 10, **more) -> str:
    """Half of a plate of width 1 under the mean stress 1, with a crack in the middle."""
    return deck(
        kind,
        np.linspace(0, 1, cells + 1),
        LONG,
        lambda x: abs(x - 0.5) < crack / 2 - 1e-9,
        1,
        n,
        1.0,
        **more,
    )


def tube(kind: str, n: float, pressure: float, force: float) -> str:
    return deck(kind, np.linspace(1, 2, 7), LONG, lambda x: False, 1, n, force, pressure=pressure)


def tube_power(n: float) -> float:
    """A long tube with radii 1 and 2, height 0.5 and closed ends under the pressure 1, without
    axial strain. The exact solution for Norton creep is in every textbook."""
    factor = 3**0.5 / (n * (2 ** (2 / n) - 1))
    power = quad(lambda r: (factor * (2 / r) ** (2 / n)) ** (n + 1) * 2 * np.pi * r * 0.5, 1, 2)[0]
    return power / (n + 1)


@pytest.mark.parametrize("n", [1, 3, 10.18])
@pytest.mark.parametrize("kind", ["CPS3", "CPS4", "CPS6", "CPS8R", "CPE4", "CPE8", "CAX4", "CAX8R"])
def test_a_bar_has_its_exact_power(tmp_path, kind, n):
    ring = kind.startswith("CAX")
    x = np.linspace(1, 2, 4) if ring else np.linspace(0, 1, 4)
    force = 3 * np.pi if ring else 1.0
    found = read(tmp_path, deck(kind, x, LONG, lambda x: False, 1, n, force)).bounds()
    shape = (3**0.5 / 2) ** (n + 1) if kind.startswith("CPE") else 1
    exact = 0.5 * force / (n + 1) * shape
    assert found.lower <= exact * (1 + 1e-9)
    assert found.upper >= exact * (1 - 1e-9)
    assert found.upper < 1.01 * found.lower
    assert found.imbalance < 1e-10


@pytest.mark.parametrize(("n", "crack"), [(3, 0.4), (10, 0.2)])
def test_a_cracked_bar_in_plane_strain_lies_between_its_estimates(tmp_path, n, crack):
    """`le_creepPower_walled` and `creepPower_walled_le`: the estimates of Theorem 4 times c."""
    c = (3**0.5 / 2) ** (n + 1)
    found = read(tmp_path, plate("CPE8", crack, n)).bounds()
    start, cracked = (c * 0.5 / ((n + 1) * area**n) for area in (1, 1 - crack))
    assert start <= found.upper
    assert found.lower <= cracked


def test_the_start_needs_the_factor_if_a_part_of_the_bar_is_hindered():
    """A bundle of wires with A = D = S = n = q = 1, section, length and load 1. A tenth of the
    wires lies between walls and is cut. At the same rate such a wire carries 4/3 of the stress."""

    def power(area):
        return 1 / (2 * area)

    def reserve(cut):
        return 0.9 + 4 / 3 * (0.1 - cut)

    true = quad(lambda cut: 1 / (4 / 3 / (2 * reserve(cut) ** 2)), 0, 0.1)[0]
    without = 0.1**2 / (power(0.9) - power(1))
    with_factor = 0.1**2 / (power(0.9) - 3 / 4 * power(1))
    assert (round(without, 3), round(true, 3), round(with_factor, 3)) == (0.18, 0.14, 0.055)


@pytest.mark.parametrize("n", [3, 10])
def test_a_tube_under_pressure_has_its_exact_power(tmp_path, n):
    found = read(tmp_path, tube("CAX8R", n, 1.0, np.pi)).bounds(
        share=0.005
    )  # closed: force p pi 1^2
    assert found.lower <= tube_power(n) <= found.upper < 1.005 * found.lower + 1e-9


@pytest.mark.parametrize("family", ["CPS", "CPE"])
def test_two_meshes_enclose_the_same_number(tmp_path, family):
    first = read(tmp_path, plate(f"{family}4", 0.6)).bounds()
    second = read(tmp_path, plate(f"{family}6", 0.6, cells=20)).bounds()
    assert max(first.lower, second.lower) <= min(first.upper, second.upper)
    for found in (first, second):
        assert found.lower > 0.99 * found.upper
        if family == "CPS":  # by another program, which takes C* from the slope of the creep power
            assert found.lower < 1.486 / 2 < found.upper


@pytest.mark.parametrize("kind", ["CPS4", "CPE4", "CAX4"])
def test_any_iterate_is_safe(tmp_path, kind):
    """Fields far from the best ones must still enclose, or the bounds hold only by good luck."""
    rng = np.random.default_rng(1)
    text = tube(kind, 3, 1.0, np.pi) if kind == "CAX4" else plate(kind, 0.4)
    model = read(tmp_path, text)
    known, body = model.bounds(), split(model.body)
    stress, speed = Stresses(body), Velocities(body)
    s, v = stress.best(3), speed.best(3)
    for size in (0.01, 0.1, 0.5):
        noise = np.einsum(
            "eij,ej->ei", stress.base, rng.normal(size=(len(s), stress.base.shape[2]))
        )
        other = stress.balance(s + size * np.abs(s).max() * noise)
        assert stress.imbalance(other) < 1e-10 * np.abs(other).max()
        assert stress.power(other, 3, 8).sum() >= known.lower
        moved = v + size * np.abs(v).max() * (speed.allowed @ rng.normal(size=speed.count))
        moved = speed.keep_volume(moved)
        assert speed.volume_rate(moved) < 1e-10
        assert speed.least_power(moved, 3) <= known.upper


@pytest.mark.parametrize("kind", ["CPS4", "CPE4", "CAX4"])
def test_the_fields_balance_the_loads_by_virtual_power(tmp_path, kind):
    """The power of a balanced stress in any allowed velocity field is the power of the loads."""
    rng = np.random.default_rng(2)
    text = tube(kind, 3, 1.0, np.pi) if kind == "CAX4" else plate(kind, 0.4)
    body = split(read(tmp_path, text).body)
    stress, speed = Stresses(body), Velocities(body)
    s = stress.best(3)
    points, weight = np.array([[1, 4, 1], [1, 1, 4], [4, 1, 1]]) / 6, np.ones(3) / 3
    for _ in range(3):
        free = rng.normal(size=speed.count)
        field = np.einsum("epci,ei->epc", stress._at(points)[0], s)
        at, measure = speed._at(points)
        rate = np.einsum("epci,ei->epc", at, (speed.allowed @ free)[speed.unknown])
        power = np.einsum("epc,epc,ep,p,e->", field, rate, measure, weight, stress.area)
        # in a body of revolution the integrand has 1/r, and the rule with three points is not exact
        assert power == pytest.approx(speed.load @ free, rel=3e-3 if kind == "CAX4" else 1e-9)


def test_the_corner_rule_is_never_low():
    rng = np.random.default_rng(3)
    fine, share = corner_rule(60)
    for parts in (1, 2, 3, 8):
        points, weight = corner_rule(parts)
        assert weight.sum() == pytest.approx(1)
        for _ in range(50):
            corners, power = rng.normal(size=(3, 3)), rng.uniform(1, 12)
            exact = (np.linalg.norm(fine @ corners, axis=1) ** power) @ share
            rule = (np.linalg.norm(points @ corners, axis=1) ** power) @ weight
            assert rule >= exact * (1 - 1e-3 if parts == 8 else 1 - 1e-4)


@pytest.mark.parametrize("kind", ["CPS8R", "CPE4", "CAX8R"])
@pytest.mark.parametrize("units", [(1000.0, 1.0, 1.0), (1.0, 250.0, 1.0), (1.0, 1.0, 1e-35)])
def test_units_do_not_matter(tmp_path, kind, units):
    long, high, slow = units
    n, ring = 3, kind.startswith("CAX")
    x = np.linspace(1, 2, 5) if ring else np.linspace(0, 1, 5)

    def power(a: float, b: float, c: float) -> float:
        force = b * a ** (2 if ring else 1)
        text = deck(
            kind, x * a, LONG * a, lambda x: x < 1.3 * a if ring else x < 0.3 * a, c, n, force
        )
        return read(tmp_path, text).bounds(share=0.05).upper

    change = slow * high ** (n + 1) * long ** (3 if ring else 2)
    # rounding decides which of two equal triangles is halved first
    assert power(*units) == pytest.approx(change * power(1, 1, 1), rel=2e-3)


def test_the_guaranteed_time_is_below_the_life(tmp_path, capsys):
    """Another program, with another mesh and C* from the slope of the creep power, found the life
    0.2135 for this plate."""
    stages = []
    for k in range(6):
        path = tmp_path / f"{k}.inp"
        path.write_text(plate(crack=0.1 + 0.1 * k), encoding="utf-8")
        stages.append(f"{path}={k / 10}")
    law = ["--growth", "1", "--exponent", "0.85", "--front", "2", "--copies", "2", "--no-check"]
    main([*stages, *law])
    time = float(re.findall(r"^5\.inp.* (\S+)$", capsys.readouterr().out, re.MULTILINE)[0])
    assert 0.19 < time < 0.2135
    main([*stages, "--growth", "2", *law[2:]])
    assert (
        re.findall(r"^5\.inp.* (\S+)$", capsys.readouterr().out, re.MULTILINE)[0]
        == f"{time / 2:.4g}"
    )


@needs_calculix
@pytest.mark.parametrize("kind", ["CPS3", "CPS4", "CPS6", "CPS8R", "CPE4", "CPE8", "CAX4", "CAX8R"])
def test_calculix_reads_the_file_in_the_same_way(tmp_path, kind):
    text = (
        tube(kind, 3, 1.0, 9.0)
        if kind.startswith("CAX")
        else plate(kind, 0.2, pressure=0.7, thick=0.2)
    )
    check_reading(read(tmp_path, text), tmp_path / "model.inp")


MISREAD = {
    "force": lambda t: re.sub(r"(\*CLOAD\n\d+, 2, )1\b", r"\g<1>1.001", t),
    "support": lambda t: t.replace("LIGAMENT, 2, 2", "LIGAMENT, 1, 2"),
    "pressure": lambda t: t.replace(", P4, 0.7", ", P4, 0.701"),
    "place of the pressure": lambda t: t.replace("\n1, P4, 0.7", ""),
    "tie": lambda t: re.sub(r"2\n(\d+), 2, 1\., (\d+), 2, -1\.\n\*BOUNDARY", "*BOUNDARY", t),
}


@needs_calculix
@pytest.mark.parametrize("fault", MISREAD)
def test_the_check_finds_a_misread_file(tmp_path, fault):
    """`understood` stands for a program that reads the file `text` wrongly."""
    text = plate(crack=0.2, pressure=0.7)
    assert MISREAD[fault](text) != text
    understood = read(tmp_path, MISREAD[fault](text))
    (tmp_path / "model.inp").write_text(text, encoding="utf-8")
    with pytest.raises(ValueError, match="CalculiX sees something"):
        check_reading(understood, tmp_path / "model.inp")


@needs_calculix
def test_supports_in_the_step_are_read(tmp_path):
    text = plate(crack=0.2)
    moved = text.replace("LIGAMENT, 2, 2\n", "").replace(
        "*CLOAD", "*BOUNDARY\nLIGAMENT, 2, 2\n*CLOAD"
    )
    model = read(tmp_path, moved)
    check_reading(model, tmp_path / "model.inp")
    assert model.bounds(share=0.05) == read(tmp_path, text).bounds(share=0.05)


@needs_calculix
def test_calculix_accepts_a_reference_node(tmp_path):
    text = with_a_reference_node(plate(crack=0.2))
    check_reading(read(tmp_path, text), tmp_path / "model.inp")


@needs_calculix
@pytest.mark.parametrize("kind", ["CPS3", "CPS4", "CPS6", "CPS8"])
def test_the_sides_have_the_numbers_of_calculix(tmp_path, kind):
    """The check writes its file with the same numbers of sides that this program reads. So the
    numbers are tested here: a pressure on side k, as this program understands it, is written as
    forces on nodes."""
    count = int(kind[3])
    corners = np.array([(0, 0), (1, 0.1), (1.3, 0.9), (0.2, 1.4)])[: 3 if count in (3, 6) else 4]
    around = [*corners, *(corners + np.roll(corners, -1, axis=0)) / 2] if count > 4 else corners
    lines = ["*NODE", *(f"{k + 1}, {x}, {y}" for k, (x, y) in enumerate(around))]
    lines += [f"*ELEMENT, TYPE={kind}, ELSET=BODY", ", ".join(map(str, range(1, count + 2)))]
    lines[-1] = "1, " + ", ".join(map(str, range(1, count + 1)))
    lines += ["*BOUNDARY", "1, 1, 2", "2, 2, 2", "*MATERIAL, NAME=LINEAR", "*ELASTIC", "1., 0.3"]
    lines += ["*SOLID SECTION, ELSET=BODY, MATERIAL=LINEAR", "1.", "*STEP", "*STATIC"]
    last = ["*EL PRINT, ELSET=BODY, TOTALS=ONLY", "ELSE", "*END STEP", ""]
    model, found = read(tmp_path, plate(kind)), []
    model = Model((*read_blocks("\n".join(lines)),))
    for side in range(1, len(corners) + 1):
        pieces = model._face(1, f"P{side}")
        nodes = [pieces[0][0], *(b for _, b in pieces)]
        a, b = (np.array(model.nodes[nodes[k]]) for k in (0, -1))
        push = 0.7 * np.array([a[1] - b[1], b[0] - a[0]])
        shares = [1 / 6, 4 / 6, 1 / 6] if count > 4 else [1 / 2, 1 / 2]
        forces = [f"{i}, {d + 1}, {share * push[d]:.15g}"
                  for i, share in zip(nodes, shares, strict=True) for d in range(2)]  # fmt: skip
        one = model.energy([*lines, "*DLOAD", f"1, P{side}, 0.7", *last])
        two = model.energy([*lines, "*CLOAD", *forces, *last])
        assert one == pytest.approx(two, rel=1e-5)
        found.append(one)
    assert min(abs(a / b - 1) for a in found for b in found if a is not b) > 1e-3


@needs_calculix
def test_a_body_that_can_hardly_change_its_shape(tmp_path):
    """In plane strain between two walls. Nearly all energy is that of the change of volume."""
    text = plate("CPE8", crack=0.2, pressure=0.99)
    check_reading(read(tmp_path, text), tmp_path / "model.inp")


@needs_calculix
def test_a_coarse_mesh_is_not_refused(tmp_path):
    text = deck("CPE4", np.linspace(0, 1, 5), LONG[::5], lambda x: x < 0.4, 1, 3, 1.0)
    check_reading(read(tmp_path, text), tmp_path / "model.inp")


@needs_calculix
def test_a_creep_run_of_calculix_approaches_from_below(tmp_path):
    """The displacement rate of a plain creep run gives a creep power below the upper value. With
    ten elements across the plate it is about a sixth too low."""
    text = plate(crack=0.4, thick=0.01, modulus=1e5)
    model = read(tmp_path, text)
    top = int(re.search(r"\*CLOAD\n(\d+)", text)[1])
    run = text.replace("*STEP\n*STATIC", "*STEP\n*STATIC\n1e-9, 1e-9") + (
        "*STEP, INC=2000\n*VISCO, CETOL=1e-3\n1e-9, 6e-4, 1e-14, 6e-5\n"
        "*NODE PRINT, NSET=TOP\nU\n*END STEP\n"
    )
    (tmp_path / "run.inp").write_text(run, encoding="utf-8")
    subprocess.run(["ccx", "run"], cwd=tmp_path, check=True, capture_output=True, timeout=300)
    printed = (tmp_path / "run.dat").read_text(encoding="utf-8")
    times = [float(t) for t in re.findall(r"time\s+(\S+)", printed)]
    height = [float(u) for u in re.findall(rf"^\s+{top}\s+\S+\s+(\S+)", printed, re.MULTILINE)]
    middle = int(np.searchsorted(times, 0.6 * times[-1]))
    rate = (height[-1] - height[middle]) / (times[-1] - times[middle])
    found = model.bounds()
    assert 0.75 * found.lower < 0.01 * rate / 4 < found.upper


@pytest.mark.parametrize(
    ("old", "new", "said"),
    [
        ("*STEP\n", "*STEP, NLGEOM\n", "small"),
        ("TYPE=CPS8R", "TYPE=C3D8", "elements must be"),
        ("LIGAMENT, 2, 2\n", "LIGAMENT, 2, 2, 0.1\n", "at zero"),
        (", 3, 0.\n*SOLID", ", 3, -0.5\n*SOLID", "steady"),
        ("*CLOAD\n", "*CLOAD, AMPLITUDE=A1\n", "steady"),
        ("*CLOAD\n", "*DLOAD\nBODY, GRAV, 9.8, 0., -1., 0.\n*CLOAD\n", "only pressure"),
        ("*CLOAD\n", "*CLOAD\n40, 1, 0.5\n", "alone"),
        (
            "*END STEP\n",
            "*END STEP\n*STEP\n*VISCO\n1., 1.\n*CLOAD\n1, 2, 3.\n*END STEP\n",
            "changes",
        ),
        ("*CLOAD\n", "*CLOAD, OP=NEW\n*CLOAD\n", "takes all loads away"),
        ("*BOUNDARY\n", "*BOUNDARY, OP=NEW\n", "steady"),
        ("ELSET=BODY\n1, 1, ", "ELSET=BODY\n1, 9999, ", "without a place"),
        ("ELSET=BODY\n1, 1, ", "ELSET=BODY\n1, , ", "is empty"),
        ("*MATERIAL", "*PLASTIC\n200., 0.\n*MATERIAL", "PLASTIC"),
        ("*BOUNDARY\n", "*RIGID BODY, NSET=TOP, REF NODE=1\n*BOUNDARY\n", "RIGID BODY"),
        (", 2, -1.\n", ", 2, -2.\n", "move alike"),
        ("LIGAMENT, 2, 2\n", "", "balances|no load|support"),
    ],
)
def test_what_is_not_known_is_refused(tmp_path, old, new, said):
    text = plate(crack=0.2)
    assert old in text
    with pytest.raises(ValueError, match=said):
        read(tmp_path, text.replace(old, new)).bounds()


def double(kind: str, cut: tuple[float, float]) -> str:
    """The whole plate, 1 wide and 1 high, whose lower half and upper half share their nodes on the
    middle line but for those strictly between the two ends of the crack."""
    text = plate(kind, crack=cut[1] - cut[0], n=10, cells=5)
    nodes = {int(a): (float(x), float(y)) for a, x, y in re.findall(r"^(\d+), (\S+), (\S+)$",
             text.split("*ELEMENT")[0], re.MULTILINE)}  # fmt: skip
    elements = [list(map(int, line.split(","))) for line in
                re.search(r"ELSET=BODY\n([^*]*)", text)[1].split("\n")[:-1]]  # fmt: skip
    shift, top, first = len(nodes), {k for k, p in nodes.items() if p[1] == 0.5}, len(elements)
    shared = {k for k, p in nodes.items() if p[1] == 0 and not cut[0] < p[0] < cut[1]}
    other = {k: k if k in shared else k + shift for k in nodes}
    lines = ["*NODE", *(f"{k}, {x}, {y}" for k, (x, y) in nodes.items())]
    lines += [f"{other[k]}, {x}, {-y}" for k, (x, y) in nodes.items() if k not in shared]
    lines += [f"*ELEMENT, TYPE={kind}, ELSET=BODY", *(", ".join(map(str, e)) for e in elements)]
    for number, *around in elements:  # the mirror image turns the other way round
        a, b, c, d, *middles = (other[k] for k in around)
        e, f, g, h = middles
        lines.append(", ".join(map(str, [number + first, d, c, b, a, g, f, e, h])))
    lead, *rest = sorted(top)
    lines += ["*EQUATION", *(f"2\n{k}, 2, 1., {lead}, 2, -1." for k in rest), "*BOUNDARY"]
    lines += [f"{other[k]}, 2, 2" for k in sorted(top)] + [f"{other[lead]}, 1, 1"]
    return (
        "\n".join(lines)
        + "\n*MATERIAL"
        + text.split("*MATERIAL")[1].replace(
            re.search(r"\*CLOAD\n(\d+)", text)[0], f"*CLOAD\n{lead}"
        )
    )


def test_a_crack_one_side_long_stays_open(tmp_path):
    """Its two faces have the same corners and differ only in the nodes in the middle."""
    whole = read(tmp_path, double("CPS8", (0.4, 0.6))).bounds()
    half = read(tmp_path, plate("CPS8", crack=0.2, n=10)).bounds()
    assert max(whole.lower, 2 * half.lower) < min(whole.upper, 2 * half.upper)
    assert whole.upper < 1.02 * 2 * half.lower


def test_a_support_on_a_line_inside_is_refused(tmp_path):
    text = plate("CPS4").replace("LIGAMENT, 2, 2\n", "LIGAMENT, 2, 2\n26, 1, 1\n27, 1, 1\n")
    with pytest.raises(ValueError, match="line inside the body"):
        read(tmp_path, text).bounds()


def test_a_node_on_the_side_of_another_element_is_refused(tmp_path):
    """Two CPS4 elements beside one CPS8 element, or the other way round."""
    text = plate("CPS8")
    line = re.search(r"^2(, \d+){8}$", text, re.MULTILINE)[0]
    a, b, c, d, e, _, g, _ = map(int, line.split(",")[1:])
    parts = f"2, {a}, {e}, {g}, {d}\n102, {e}, {b}, {c}, {g}"
    text = text.replace(line + "\n", "").replace(
        "*NSET, NSET=LIGAMENT", f"*ELEMENT, TYPE=CPS4, ELSET=BODY\n{parts}\n*NSET, NSET=LIGAMENT"
    )
    with pytest.raises(ValueError, match="on the side of an element"):
        read(tmp_path, text).bounds()


def test_two_nodes_on_the_side_of_another_element_are_refused(tmp_path):
    """Three elements in the lower row are joined to one element of the upper row."""
    x = [0, 1, 2, 3, 6]
    lines = ["*NODE", *(f"{k + 1}, {v}, 0" for k, v in enumerate(x))]
    lines += [f"{k + 11}, {v}, 1" for k, v in enumerate(x)]
    lines += ["21, 0, 2", "24, 3, 2", "25, 6, 2", "*ELEMENT, TYPE=CPS4, ELSET=BODY"]
    lines += [f"{k}, {k}, {k + 1}, {k + 11}, {k + 10}" for k in range(1, 5)]
    lines += ["5, 11, 14, 24, 21", "6, 14, 15, 25, 24", "*BOUNDARY"]
    lines += [f"{k}, 2, 2" for k in range(1, 6)] + ["1, 1, 1", "*MATERIAL, NAME=A", "*CREEP"]
    lines += ["1, 3, 0", "*SOLID SECTION, ELSET=BODY, MATERIAL=A", "1", "*STEP", "*STATIC"]
    text = "\n".join([*lines, "*DLOAD", "5, P3, -1", "6, P3, -1", "*END STEP", ""])
    with pytest.raises(ValueError, match="on the side of an element"):
        read(tmp_path, text).bounds()


def test_a_set_of_elements_with_long_lines(tmp_path):
    """The number that begins a second line is a node and not an element."""
    text = plate("CPS8", pressure=0.5)
    broken = re.sub(r"^(\d+(?:, \d+){7}), (\d+)$", r"\1,\n\2", text, flags=re.MULTILINE)
    assert broken != text
    one, two = read(tmp_path, text), read(tmp_path, broken)
    assert one._set("BODY", "ELEMENT") == two._set("BODY", "ELEMENT") == list(one.elements)
    assert one.loads == two.loads


def test_two_pieces_are_refused(tmp_path):
    text = plate("CPS4")
    extra = "*NODE\n901, 5, 0\n902, 6, 0\n903, 6, 1\n904, 5, 1\n"
    text = extra + text.replace("*NSET, NSET=LIG", "900, 901, 902, 903, 904\n*NSET, NSET=LIG")
    with pytest.raises(ValueError, match="more than one piece"):
        read(tmp_path, text).bounds()


def test_printed_values_are_never_on_the_unsafe_side():
    rng = np.random.default_rng(5)
    for value in [*(10 ** rng.uniform(-30, 30, 2000)).tolist(), 1.0, 0.1, 9.9999999, 99999.5]:
        for digits in (4, 5):
            assert float(down(value, digits)) <= value <= float(up(value, digits))
            assert (
                float(up(value, digits)) - float(down(value, digits)) < 10.0 ** (2 - digits) * value
            )


LAW = ["--growth", "1", "--exponent", "0.85", "--front", "2", "--copies", "2", "--no-check"]


def patches(ends: tuple[float, ...], sizes: tuple[float, float], how: str, **more) -> str:
    """The plate with two patches of its upper side that carry a pressure or move as one."""
    x = np.unique(np.round([*np.linspace(0, 1, 11), *ends], 9))
    tip = more.pop("tip", 0.2)
    text = deck("CPS8R", x, LONG, lambda r: r < tip - 1e-9, 1, 3, 1.0, **more)
    top = [int(k) for k in re.search(r"NSET=TOP\n([\d\n]+)\*", text)[1].split()]
    place = {k: float(re.search(rf"^{k}, (\S+),", text, re.MULTILINE)[1]) for k in top}
    text = re.sub(r"\*EQUATION\n(2\n.*\n)+", "", text)
    ties, forces, faces, last = [], [], [], len(x) - 1
    for (a, b), size in zip((ends[:2], ends[2:]), sizes, strict=True):
        lead, *rest = [k for k in top if a - 1e-9 < place[k] < b + 1e-9]
        ties += [f"2\n{k}, 2, 1., {lead}, 2, -1.\n" for k in rest]
        forces.append(f"{lead}, 2, {size}\n")
        inside = [k for k in range(last) if a - 1e-9 < (x[k] + x[k + 1]) / 2 < b]
        faces += [f"{(len(LONG) - 2) * last + k + 1}, P3, {-size}\n" for k in inside]
    if how == "pressure":
        return re.sub(r"\*CLOAD\n.*\n", "*DLOAD\n" + "".join(faces), text)
    text = re.sub(r"\*CLOAD\n.*\n", "*CLOAD\n" + "".join(forces), text)
    return text.replace("*BOUNDARY\n", "*EQUATION\n" + "".join(ties) + "*BOUNDARY\n")


WHERE = (0.1, 0.4, 0.6, 0.9)
OTHERS = {
    "two forces change places": ("tie", WHERE, (0.7, 1.0), "forces"),
    "a force is a little higher": ("tie", WHERE, (1.0, 0.700001), "forces"),
    "a loaded side is a little shorter": ("tie", (0.1, 0.3995, 0.6, 0.9), (1.0, 0.7), "as one"),
    "a pressure is a little lower": ("pressure", WHERE, (1.0, 0.699999), "pressure"),
    "a pressure is gone": ("pressure", WHERE, (1.0, 0.0), "pressure"),
    "a pressure acts on less": ("pressure", (0.1, 0.4, 0.6, 0.8995), (1.0, 0.7), "pressure"),
    "a pressure acts elsewhere": ("pressure", (0.05, 0.35, 0.6, 0.9), (1.0, 0.7), "pressure"),
}


@pytest.mark.parametrize("change", OTHERS)
def test_another_load_is_no_later_stage(tmp_path, change):
    how, ends, sizes, said = OTHERS[change]
    first = read(tmp_path, patches(WHERE, (1.0, 0.7), how))
    same = read(tmp_path, patches(WHERE, (1.0, 0.7), how, tip=0.3))
    assert same_component([first, same], np.array([0, 0.1]), 2)[0] == pytest.approx([0, 0.1])
    other = read(tmp_path, patches(ends, sizes, how, tip=0.3))
    with pytest.raises(ValueError, match=said):
        same_component([first, other], np.array([0, 0.1]), 2)


def test_stages_of_other_components_are_refused(tmp_path):
    base = tmp_path / "a.inp"
    base.write_text(plate(crack=0.2), encoding="utf-8")
    side = "".join(f"{node}, 1, 1\n" for node in (22, 33, 54))  # of the nodes with x = 0
    wide = [deck("CPS8R", np.linspace(0, w, 11), LONG, lambda x: 0.31 < x < 0.69, 1, 3, 1.0)
            for w in (1.1, 1.0001)]  # fmt: skip
    others = {
        "creep law": [plate(crack=0.4, n=5)],
        "lies elsewhere": wide,
        "forces": [plate(crack=0.4).replace(", 2, 1\n*END", ", 2, 1.1\n*END")],
        "cracks without load": [plate(crack=0.4).replace("*CLOAD", "*DLOAD\n5, P1, 0.5\n*CLOAD")],
        "in the supports": [
            plate(crack=0.4).replace("*BOUNDARY\n", "*BOUNDARY\n" + side),
            plate(crack=0.0),
        ],
        "not by 0.2": [plate(crack=0.5)],
    }
    path = tmp_path / "b.inp"
    for said, texts in others.items():
        for text in texts:
            path.write_text(text, encoding="utf-8")
            with pytest.raises(ValueError, match=said):
                main([f"{base}=0", f"{path}=0.2", *LAW])


def test_the_area_is_that_of_the_files(tmp_path, capsys):
    paths = [tmp_path / "a.inp", tmp_path / "b.inp"]
    for path, crack in zip(paths, (0.2, 0.4), strict=True):
        path.write_text(plate(crack=crack), encoding="utf-8")
    said = []
    for typed in ("0.2", "0.2003"):
        main([f"{paths[0]}=0", f"{paths[1]}={typed}", *LAW])
        said.append(capsys.readouterr().out)
    assert said[0] == said[1]
    for typed in ("nan", "inf"):
        with pytest.raises(SystemExit):
            main([f"{paths[0]}=0", f"{paths[1]}={typed}", *LAW])


def test_cracks_inside_are_measured_and_must_not_move(tmp_path):
    """Between the nodes the cracks here lie between, their faces are free sides inside."""
    first, longer, moved = (
        read(tmp_path, double("CPS8", cut)) for cut in ((0.4, 0.6), (0.2, 0.6), (0.6, 0.8))
    )
    assert Surface.of(first).inner_cracks() == pytest.approx(0.2)
    assert same_component([first, longer], np.array([0, 0.2]), 1)[0] == pytest.approx([0, 0.2])
    with pytest.raises(ValueError, match="missing in a later file"):
        same_component([first, moved], np.array([0, 0.2]), 1)


def test_a_support_must_not_go_by_half(tmp_path):
    first = read(tmp_path, plate(crack=0.2).replace("LIGAMENT, 2, 2", "LIGAMENT, 1, 2"))
    with pytest.raises(ValueError, match="differ in the supports"):
        same_component([first, read(tmp_path, plate(crack=0.4))], np.array([0, 0.2]), 2)


def test_a_free_slanted_side_is_no_plane_of_symmetry(tmp_path):
    text = plate(crack=0.2)
    nodes, rest = text.split("*ELEMENT", 1)
    nodes = re.sub(r"^(\d+), 1, (\S+)$", lambda m: f"{m[1]}, {1 + float(m[2]) / 5:.12g}, {m[2]}",
                   nodes, flags=re.MULTILINE)  # fmt: skip
    slanted = nodes + "*ELEMENT" + rest
    first = read(tmp_path, slanted)
    assert same_component([first, first], np.array([0, 0.0]), 2)[0] == pytest.approx([0, 0])


@pytest.mark.parametrize(
    ("old", "new"),
    [
        ("*CLOAD\n", "*CLOAD, OP=NEW\n"),
        ("*BOUNDARY\nLIGAMENT, 2, 2\n", "*BOUNDARY, OP=MOD\nLIGAMENT, 2, , 0\n"),
        ("\n1, 3, 0.\n", "\n1.D0, 3., 0.\n"),
    ],
)
def test_other_ways_to_write_the_same(tmp_path, old, new):
    text = plate(crack=0.2)
    assert old in text
    one, two = (read(tmp_path, t).bounds(share=0.05) for t in (text, text.replace(old, new)))
    assert one == two


def with_a_reference_node(text: str) -> str:
    """A node that belongs to no element carries the force."""
    lead = re.search(r"\*CLOAD\n(\d+), 2, ", text)[1]
    text = text.replace(f"*CLOAD\n{lead}, 2", "*CLOAD\n9000, 2")
    text = text.replace(
        "*EQUATION\n", f"*NODE\n9000, 0.5, 3.\n*EQUATION\n2\n{lead}, 2, 1., 9000, 2, -1.\n"
    )
    return text


def test_a_reference_node_may_carry_the_force(tmp_path):
    text = plate(crack=0.2)
    one, two = (read(tmp_path, t).bounds(share=0.05) for t in (text, with_a_reference_node(text)))
    assert one == two


def test_refinement_keeps_the_body(tmp_path):
    body = read(tmp_path, plate(crack=0.4)).body
    body = creep_power.replace(
        body, triangles=creep_power.longest_first(body.nodes, body.triangles)
    )
    rng = np.random.default_rng(4)
    area, load = creep_power._areas(body.nodes, body.triangles)[0].sum(), len(body.sides)
    for _ in range(4):
        body, _ = creep_power.refine(body, rng.choice(len(body.triangles), 20, replace=False), 2)
        assert creep_power._areas(body.nodes, body.triangles)[0].sum() == pytest.approx(area)
        _, number = creep_power._find_sides(body.triangles)
        assert np.bincount(number.ravel()).max() == 2
        assert (np.bincount(number.ravel()) == 1).sum() == len(body.sides) >= load
    assert {PLANE_STRESS, PLANE_STRAIN, REVOLUTION} == set(creep_power._STRESS)


def held_side(crack: float, free: float, unit: float = 1.0, lean: float = 0.0) -> str:
    """The plate in units so small, with its left side held in x above the height `free`."""
    text = deck("CPS8R", np.linspace(0, unit, 11), LONG * unit,
                lambda x: abs(x / unit - 0.5) < crack / 2 - 1e-9, 1, 3, unit)  # fmt: skip
    nodes, rest = text.split("*ELEMENT", 1)
    left = re.findall(r"^(\d+), 0, (\S+)$", nodes, re.MULTILINE)
    for node, y in left:
        nodes = nodes.replace(f"\n{node}, 0,", f"\n{node}, {-lean * float(y):.12g},")
    held = "".join(f"{node}, 1, 1\n" for node, y in left if float(y) > free * unit - 1e-9)
    return (nodes + "*ELEMENT" + rest).replace("LIGAMENT, 2, 2\n", "LIGAMENT, 2, 2\n" + held)


@pytest.mark.parametrize("unit", [1.0, 3e4, 1e13])
def test_a_lost_support_is_no_crack_growth_on_one_plane(tmp_path, unit):
    """The left side is held in x. When a part of it comes free, that is not hidden in the area,
    and the planes stay two in any unit of length."""
    stages = [read(tmp_path, held_side(*k, unit)) for k in ((0.2, 0.0), (0.4, 0.3))]
    for typed in (0.2, 0.5):
        with pytest.raises(ValueError, match=r"on the plane x = .* and by .* on the plane y = 0"):
            same_component(stages, np.array([0, typed * unit]), 2)


def test_the_planes_of_all_files_count(tmp_path):
    """One file has its new crack on one plane, and the next on another."""
    stages = [read(tmp_path, held_side(*k)) for k in ((0.2, 0.0), (0.3, 0.0), (0.2, 0.3))]
    area = np.array([0, 0.1, 0.3])
    assert same_component(stages[:2], area[:2], 2)[0] == pytest.approx(area[:2])
    with pytest.raises(ValueError, match=r"have 2 of them.* more than 2 times"):
        same_component(stages, area, 2)
    assert same_component(stages, 2 * area, 4)[0] == pytest.approx(2 * area)


def test_two_parallel_planes_are_not_both_of_symmetry(tmp_path):
    """The upper side is held in y too, and lets go in its left half."""
    stages = []
    for crack, free in ((0.2, 0.0), (0.4, 0.5)):
        text = deck("CPS8R", np.linspace(0, 1, 11), LONG,
                    lambda x, a=crack: abs(x - 0.5) < a / 2 - 1e-9, 1, 3, 1.0,
                    pressure=-1.0)  # fmt: skip
        text = re.sub(r"\*CLOAD\n.*\n", "", re.sub(r"\*EQUATION\n(2\n.*\n)+", "", text))
        place = re.findall(r"^(\d+), (\S+), 0.5$", text.split("*ELEMENT")[0], re.MULTILINE)
        top = "".join(f"{node}, 2, 2\n" for node, x in place if float(x) > free - 1e-9)
        stages.append(read(tmp_path, text.replace("LIGAMENT, 2, 2\n", "LIGAMENT, 2, 2\n" + top)))
    for copies in (2, 4):
        with pytest.raises(ValueError, match="two parallel planes"):
            same_component(stages, np.array([0, 0.7 * copies / 2]), copies)


def test_a_plane_of_symmetry_is_exactly_parallel_to_an_axis(tmp_path):
    stages = [read(tmp_path, held_side(*k, lean=1e-3)) for k in ((0.2, 0.0), (0.4, 0.3))]
    with pytest.raises(ValueError, match="differ in the supports"):
        same_component(stages, np.array([0, 1.0]), 4)


def test_a_side_under_pressure_is_no_plane_of_symmetry(tmp_path):
    first, later = (read(tmp_path, plate(crack=crack)) for crack in (0.2, 0.4))
    side = Surface.of(first)
    first.body.traction[side.held.any(axis=1) & (abs(side.ends[..., 0].mean(1) - 0.5) < 0.2)] = 0, 1
    with pytest.raises(ValueError, match="differ in the supports"):
        same_component([first, later], np.array([0, 0.2]), 2)


def test_only_a_plane_across_the_axis_is_one_of_symmetry_in_a_tube(tmp_path):
    """The outside of the tube is held radially, and lets go."""
    text = tube("CAX8R", 3, 1.0, 1.0)
    place = re.findall(r"^(\d+), 2, (\S+)$", text.split("*ELEMENT")[0], re.MULTILINE)
    first, later = (
        read(tmp_path, text.replace("LIGAMENT, 2, 2\n", "LIGAMENT, 2, 2\n" + "".join(
            f"{node}, 1, 1\n" for node, y in place if float(y) > free - 1e-9)))
        for free in (0.0, 0.3)
    )  # fmt: skip
    with pytest.raises(ValueError, match="differ in the supports"):
        same_component([first, later], np.array([0, 1.2 * np.pi]), 4)


@pytest.mark.parametrize("loaded", [0, 1])
def test_a_load_on_a_crack_face_is_refused(tmp_path, loaded):
    inner = [read(tmp_path, double("CPS8", cut)) for cut in ((0.4, 0.6), (0.2, 0.6))]
    side = Surface.of(inner[loaded])
    face = side.on(side, -1)[0][0].side
    inner[loaded].body.traction[face] = [0, 0.5]
    with pytest.raises(ValueError, match="acts on the face of a crack"):
        same_component(inner, np.array([0, 0.2]), 1)
    pressed = plate(crack=0.2).replace("*CLOAD", "*DLOAD\n5, P1, 0.5\n*CLOAD")
    longer = plate(crack=0.4).replace("*CLOAD", "*DLOAD\n5, P1, 0.5\n*CLOAD")
    with pytest.raises(ValueError, match="which a crack grows"):
        same_component([read(tmp_path, t) for t in (pressed, longer)], np.array([0, 0.2]), 2)


def test_a_crack_from_a_side_under_pressure_is_refused(tmp_path):
    """The pressure inside the tube would act in the crack. One from the outside is known."""

    def ring(low: float, high: float) -> Model:
        x = np.linspace(1, 2, 11)
        cracked = (
            (lambda r: low - 1e-9 < r < high - 1e-9) if low == 1 else (lambda r: r > low + 1e-9)
        )
        return read(tmp_path, deck("CAX8R", x, LONG, cracked, 1, 3, 1.0, pressure=1.0))

    area = np.array([0, np.pi * (1.8**2 - 1.6**2)])
    assert same_component([ring(1.8, 2), ring(1.6, 2)], area, 2)[0] == pytest.approx(area)
    with pytest.raises(ValueError, match="begins at a side under pressure"):
        same_component([ring(1, 1.2), ring(1, 1.4)], np.array([0, np.pi * (1.4**2 - 1.2**2)]), 2)
    inner = [double("CPS8", (-0.1, tip)) for tip in (0.2, 0.4)]
    stages = [read(tmp_path, text) for text in inner]
    assert same_component(stages, np.array([0, 0.2]), 1)[0] == pytest.approx([0, 0.2])
    loaded = [text.replace("*CLOAD", "*DLOAD\n1, P4, 1.\n*CLOAD") for text in inner]
    with pytest.raises(ValueError, match="begins at a side under pressure"):
        same_component([read(tmp_path, text) for text in loaded], np.array([0, 0.2]), 1)


@pytest.mark.parametrize("gap", [0, 1e-10, 1e-7, 8e-6])
def test_a_crack_that_is_drawn_a_little_open_is_a_crack(tmp_path, gap):
    """Its mouth is open by the gap, and its new part is closed."""

    def inside(tip: float, load: str) -> Model:
        text = double("CPS8", (-0.1, tip)).replace("*CLOAD", load + "*CLOAD")
        return read(tmp_path, re.sub(r"^(\d+), (\S+), -0.0$", lambda m: (
            f"{m[1]}, {m[2]}, {-gap * max(0, 1 - float(m[2]) / 0.2):.15g}"
        ), text, flags=re.MULTILINE))  # fmt: skip

    def half(tip: float, load: str) -> Model:
        text = deck("CPS4", np.linspace(0, 1, 11), LONG, lambda x: x < tip - 1e-9, 1, 3, 1.0)
        nodes, rest = text.replace("*CLOAD", load + "*CLOAD").split("*ELEMENT", 1)
        nodes = re.sub(r"^(\d+), (\S+), 0$", lambda m: (
            f"{m[1]}, {m[2]}, {gap * max(0, 1 - float(m[2]) / 0.2):.15g}"
        ), nodes, flags=re.MULTILINE)  # fmt: skip
        return read(tmp_path, nodes + "*ELEMENT" + rest)

    for body, copies in ((inside, 1), (half, 2)):
        stages = [body(tip, "") for tip in (0.2, 0.4)]
        assert same_component(stages, np.array([0, 0.2]), copies)[0] == pytest.approx([0, 0.2])
        stages = [body(tip, "*DLOAD\n1, P4, 0.5\n") for tip in (0.2, 0.4)]
        with pytest.raises(ValueError, match="begins at a side under pressure"):
            same_component(stages, np.array([0, 0.2]), copies)
        stages = [body(tip, "*DLOAD\n1, P1, 0.5\n") for tip in (0.2, 0.4)]
        with pytest.raises(ValueError, match=r"acts on the (face|plane)"):
            same_component(stages, np.array([0, 0.2]), copies)
    assert Surface.of(inside(0.2, "")).inner_cracks() == pytest.approx(0.2)
    side = Surface.of(inside(0.2, "*DLOAD\n1, P4, 0.5\n"))
    side.ends[side.pressure > 0] += gap / 2  # a tiny bevel lies between the two
    with pytest.raises(ValueError, match="begins at a side under pressure"):
        side.no_pressure_near({piece.side for piece in side.cracks()})


def test_a_slender_body_is_compared_as_closely(tmp_path):
    """The wall is a little thicker in the later file, and the body 2000 times as long as wide."""
    long = np.array([0, 0.1, 0.3, 1, 5, 20, 100, 500, 2000.0])
    first, same, *others = (
        read(tmp_path, deck("CPS4", np.linspace(0, wide, 11), long,
                            lambda x, a=wide * tip: x < a - 1e-9, 1, 10, 1.0))
        for wide, tip in ((1.0, 0.1), (1.0, 0.2), (1.000001, 0.2), (1.00001, 0.2), (1.02, 0.2))
    )  # fmt: skip
    assert same_component([first, same], np.array([0, 0.1]), 2)[0] == pytest.approx([0, 0.1])
    for other in others:
        with pytest.raises(ValueError, match="lies elsewhere"):
            same_component([first, other], np.array([0, 0.1]), 2)


@pytest.mark.parametrize("how", ["pressure", "tie"])
def test_the_edge_of_a_load_in_a_long_body_is_compared_as_closely(tmp_path, how):
    """The load ends 0.0001 further left in the later file. The length of the body has no part in
    the comparison that would hide this."""
    stages = []
    for tip, end in ((0.2, 0.4), (0.3, 0.4), (0.3, 0.3999)):
        text = patches((0.1, end, 0.6, 0.9), (1.0, 0.7), how, tip=tip)
        nodes, rest = text.split("*ELEMENT", 1)
        nodes = re.sub(r"^(\d+, \S+), 0.5$", r"\1, 500", nodes, flags=re.MULTILINE)
        nodes = re.sub(r"^(\d+, \S+), 0.45$", r"\1, 250.2", nodes, flags=re.MULTILINE)
        stages.append(read(tmp_path, nodes + "*ELEMENT" + rest))
        assert np.ptp(stages[-1].body.nodes[:, 1]) == 500
    first, same, other = stages
    assert same_component([first, same], np.array([0, 0.1]), 2)[0] == pytest.approx([0, 0.1])
    with pytest.raises(ValueError, match="differ in the"):
        same_component([first, other], np.array([0, 0.1]), 2)


def test_a_crack_that_is_a_little_shorter_is_refused(tmp_path):
    """One of the two tips has gone back by 0.0001, in a body 500 long."""
    long = np.array([0, 0.1, 0.3, 1, 5, 20, 100, 500.0])
    first, later = (
        read(tmp_path, deck("CPS4", np.unique([*np.linspace(0, 1, 11), low, high]), long,
                            lambda x, a=low, b=high: a + 1e-9 < x < b - 1e-9, 1, 10, 1.0))
        for low, high in ((0.2, 0.4), (0.2001, 0.5))
    )  # fmt: skip
    with pytest.raises(ValueError, match="differ in the supports"):
        same_component([first, later], np.array([0, 0.1]), 2)


def test_no_body_lies_on_both_sides_of_a_plane_of_symmetry(tmp_path):
    """A step whose lower side is held, and lets go by a part. The rest of the body hangs below."""
    first, later = (read(tmp_path, held_step(free)) for free in (0.0, 0.3))
    with pytest.raises(ValueError, match="on both sides"):
        same_component([first, later], np.array([0, 0.3]), 2)


def held_step(free: float) -> str:
    """A plate with 0 < y < 0.5 and, for x > 0.5, also with y below 0. It is held on the line y = 0
    for x between `free` and 0.5."""
    grid, nodes, elements = np.linspace(0, 1, 11), {}, []
    for j in range(-3, 5):
        for i in range(5 if j < 0 else 0, 10):
            corners = [(i, j), (i + 1, j), (i + 1, j + 1), (i, j + 1)]
            elements.append([nodes.setdefault(c, len(nodes) + 1) for c in corners])
    held = [k for (i, j), k in nodes.items() if j == 0 and free - 1e-9 < grid[i] < 0.5 + 1e-9]
    top = [k for (_, j), k in nodes.items() if j == 5]
    lines = ["*NODE", *(f"{k}, {i / 10}, {j / 10}" for (i, j), k in nodes.items())]
    lines += ["*ELEMENT, TYPE=CPS4, ELSET=BODY"]
    lines += [", ".join(map(str, [k + 1, *around])) for k, around in enumerate(elements)]
    lines += ["*EQUATION", *(f"2\n{k}, 2, 1., {top[0]}, 2, -1." for k in top[1:])]
    lines += ["*BOUNDARY", *(f"{k}, 2, 2" for k in held), f"{held[-1]}, 1, 1"]
    lines += ["*MATERIAL, NAME=STEEL", "*CREEP, LAW=NORTON", "1, 3, 0."]
    lines += ["*SOLID SECTION, ELSET=BODY, MATERIAL=STEEL", "1.", "*STEP", "*STATIC", "*CLOAD"]
    return "\n".join([*lines, f"{top[0]}, 2, 1.", "*END STEP", ""])


def test_a_slanted_side_needs_the_same_nodes_or_many_digits(tmp_path):
    """Small elements beside the crack do not matter."""

    def stage(tip: float, digits: int, cells: int = 5) -> Model:
        x = np.unique([*np.linspace(0, 1, 6), tip, tip - 1e-3, tip + 1e-3])
        y = np.unique([*np.linspace(0, 0.5, cells + 1), 1e-3])
        nodes, rest = deck("CPS4", x, y, lambda r: r < tip - 1e-9, 1, 3, 1.0).split("*ELEMENT", 1)
        nodes = re.sub(r"^(\d+), (\S+), (\S+)$", lambda m: (
            f"{m[1]}, {float(m[2]) * (1 + float(m[3]) / 7):.{digits}g}, {float(m[3]):.{digits}g}"
        ), nodes, flags=re.MULTILINE)  # fmt: skip
        return read(tmp_path, nodes + "*ELEMENT" + rest)

    area = np.array([0, 0.2])
    for first, later in (
        (stage(0.2, 6), stage(0.4, 6)),
        (stage(0.2, 15), stage(0.4, 15, cells=7)),
    ):
        assert same_component([first, later], area, 2)[0] == pytest.approx(area)
    for digits in (6, 10):
        with pytest.raises(ValueError, match="the same nodes or places with 14 digits"):
            same_component([stage(0.2, digits), stage(0.4, digits, cells=7)], area, 2)


def test_small_elements_in_a_long_body_are_accepted(tmp_path):
    long, x = np.array([0, 2e-3, 0.1, 1, 20, 500.0]), np.array([0, 0.098, 0.1, 0.102, 0.104, 1])
    first, later = (
        read(tmp_path, deck("CPS4", x, long, lambda r, a=tip: r < a - 1e-9, 1, 3, 1.0))
        for tip in (0.1, 0.102)
    )
    assert same_component([first, later], np.array([0, 0.002]), 2)[0] == pytest.approx([0, 0.002])


def test_a_small_error_in_the_places_does_not_stop_the_program(tmp_path):
    rng = np.random.default_rng(0)
    nodes, rest = plate("CPS8", crack=0.2).split("*ELEMENT", 1)
    nodes = re.sub(
        r"^(\d+, \S+), 0$",
        lambda m: f"{m[1]}, {1e-7 * rng.uniform(-1, 1):.12g}",
        nodes,
        flags=re.MULTILINE,
    )
    exact = read(tmp_path, plate("CPS8", crack=0.2)).bounds(share=0.02)
    found = read(tmp_path, nodes + "*ELEMENT" + rest).bounds(share=0.02)
    assert found.upper > exact.lower
    assert found.lower < exact.upper


def test_a_force_that_nearly_cancels_a_pressure_is_compared(tmp_path):
    """What is left of the two is known only to the rounding of the pressure."""
    stages = []
    for crack, cells in ((0.2, 10), (0.4, 30)):
        text = plate(crack=crack, cells=cells)
        count = len(read(tmp_path, text).elements)
        top = "".join(f"{count - k}, P3, 100000\n" for k in range(cells))
        text = text.replace("*CLOAD\n", f"*DLOAD\n{top}*CLOAD\n")
        stages.append(read(tmp_path, re.sub(r"(\*CLOAD\n\d+, 2, ).*", r"\g<1>100000.0001", text)))
    assert same_component(stages, np.array([0, 0.2]), 2)[0] == pytest.approx([0, 0.2])


def test_loads_without_a_body_are_refused(tmp_path):
    with pytest.raises(ValueError, match="does not exist"):
        _ = read(tmp_path, plate().replace("*CLOAD", "*DLOAD\n999, P1, 1.\n*CLOAD")).body
    more = plate().replace("*NODE, NSET=ALL\n", "*NODE, NSET=ALL\n901, 5, 5\n902, 6, 5\n")
    with pytest.raises(ValueError, match="belong to no element"):
        _ = read(
            tmp_path, more.replace("*EQUATION\n", "*EQUATION\n2\n901, 2, 1., 902, 2, -1.\n")
        ).body


@needs_calculix
def test_a_high_pressure_from_all_sides_is_not_refused(tmp_path):
    """The volume of the linear run then changes a little, which costs energy."""
    text = tube("CAX8", 3, 100.0, -100 * np.pi * 3 + 6)
    model = read(tmp_path, text)
    outside = [k for k in range(1, len(model.elements) + 1)
               if max(model.nodes[i][0] for i in model.elements[k]) > 2 - 1e-9]  # fmt: skip
    text = text.replace("*DLOAD\n", "*DLOAD\n" + "".join(f"{k}, P2, 100.\n" for k in outside))
    path = tmp_path / "model.inp"
    assert "read as CalculiX" in check_reading(read(tmp_path, text), path)


@pytest.mark.parametrize("exponent", [0.3, 0.75, 0.85])
@pytest.mark.parametrize("share", [1e-3, 0.3, 1.0, 40.0, 1e6])
def test_early_creep_takes_what_the_integral_says(exponent, share):
    """The steady time is the integral of (C(t)/C*)^q over the time with early creep, for C(t) by
    the formula of R5."""
    late = 7.0
    time = early(share * late, late, exponent)
    power = 1 / (1 - exponent)

    def grown(u):  # t = u^power takes the singular start away
        t = u**power / late
        return (-np.expm1(-power * np.log1p(t))) ** -exponent * power * u ** (power - 1)

    ends = pairwise(np.linspace(0, time ** (1 / power), 40))
    steady = sum(quad(grown, a, b, epsrel=1e-8)[0] for a, b in ends)
    assert steady == pytest.approx(share * late, rel=1e-6)
    assert share * late - late <= time * (1 + 1e-12) <= share * late * (1 + 1e-12)


def test_what_is_printed(tmp_path, capsys):
    """The times are those of the theorems, never rounded up, and the conditions stand below."""
    paths = [tmp_path / "a.inp", tmp_path / "b.inp"]
    for path, crack in zip(paths, (0.2, 0.4), strict=True):
        path.write_text(plate(crack=crack, n=10), encoding="utf-8")
    stages = [f"{paths[0]}=0", f"{paths[1]}=0.2"]
    first, later = (Model.read(path).bounds() for path in paths)
    power = 2 * np.array([first.lower, later.upper])
    least = in_steps(np.array([0, 0.2]), power, 2, 0.85)
    for late in (None, least / 3, 2 * least):
        main([*stages, *LAW, *([] if late is None else ["--redistribution", repr(late)])])
        said = capsys.readouterr().out
        last = re.search(r"^b\.inp +(\S+) +(\S+) +(\S+) +(\S+)(?: +(\S+))?$", said, re.MULTILINE)
        assert last[4] == down(least)
        assert LIMITS in said
        if late is None:
            assert "Early creep and elastic strains are left out" in said
            continue
        assert last[5] == down(early(least, late, 0.85))
        assert float(last[5]) > least - late
        assert EARLY in said
        assert ("may grow to the end in early creep" in said) == (late > least)
    with pytest.raises(SystemExit):
        main([*stages, *LAW, "--redistribution", "0"])
    for path, crack in zip(paths, (0.2, 0.4), strict=True):
        path.write_text(plate(crack=crack, n=10.18), encoding="utf-8")
    law = [*LAW[:3], "0.911", *LAW[4:]]
    with pytest.raises(ValueError, match=r"only covered .* up to 0\.91$"):
        main([*stages, *law, "--redistribution", "0.001"])
