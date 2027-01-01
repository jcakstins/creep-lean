"""Does an increase of the load act on a crack tip at most like a first loading? Calculation for the
page open-life.

A half disc of radius 1 in anti-plane shear has a crack along one half of its diameter. The shear
modulus is 1 and the creep rate is the stress to the power n. Shear tractions act on the rim. They
are chosen either without a stress intensity factor (K = 0) or with the field of a stress intensity
factor alone (K > 0). In both cases C* is above zero. The displacement is linear in triangles of a
mesh in the logarithm of the radius and the angle, and the creep strain is integrated in time with
the midpoint rule.

C(t) is the integral of Goldman and Hutchinson over rings at small radii. It is calculated for a
first loading to the factor 1 and for an increase from 0.9 to 1 after creep for the time 2, at equal
times after the last change of the load.

    uv run data/open-load-increase.py        writes the marked table of pages/open-life.html
"""

from pathlib import Path

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sl

PAGE = Path(__file__).resolve().parents[1] / "pages/open-life.html"
EXPONENT, INNER, TIMES = 3.0, 1e-4, (0.01, 0.03, 0.1, 0.3, 1.0, 3.0)
RINGS = ((1e-3, 3e-3), (3e-3, 1e-2), (1e-2, 3e-2))
COARSE, FINE = (60, 24), (120, 48)  # cells along the radius and around the tip
CASES = {"first loading": [(1.0, None)], "increase": [(0.9, 2.0), (1.0, None)]}


def without_k(a):
    return 2 * np.sin(1.5 * a) + 1.5 * np.sin(2.5 * a)


def with_k(a):
    return np.sin(0.5 * a)


LOADS = {"K = 0": without_k, "K > 0": with_k}


class Body:
    """The half disc with its mesh, stiffness and load. `traction` is a function of the angle."""

    def __init__(self, across, around, traction, free_of_k, exponent):
        self.exponent = exponent
        s = np.linspace(np.log(INNER), 0, across + 1)  # logarithm of the radius
        a = np.linspace(0, np.pi, around + 1)  # angle from the line ahead of the crack
        number = np.arange((across + 1) * (around + 1)).reshape(across + 1, around + 1)
        place = np.stack(np.meshgrid(s, a, indexing="ij"), -1).reshape(-1, 2)
        self.count = len(place)
        self.elements(place, self.triangles(number))
        # no displacement on the line ahead of the crack
        self.free = np.flatnonzero(place[:, 1] > 1e-12)
        stiff = sum(b.T @ sp.diags(self.area) @ b for b in self.grad).tocsc()
        self.solver = sl.splu(stiff[self.free][:, self.free])
        weight = np.full(around + 1, a[1])
        weight[[0, -1]] /= 2
        rim, mode = traction(a), np.sin(0.5 * a)
        if free_of_k:  # the sum over the mesh is made exactly free of K, like the integral
            rim = rim - mode * (rim @ (mode * weight)) / (mode @ (mode * weight))
        self.load = np.zeros(self.count)
        self.load[number[-1]] = rim * weight

    @staticmethod
    def triangles(number):
        """Corners of the triangles. The diagonal alternates from cell to cell."""
        corner = [number[:-1, :-1], number[1:, :-1], number[1:, 1:], number[:-1, 1:]]
        corner = np.stack(corner, -1)
        odd = np.add.outer(*map(np.arange, corner.shape[:2])).ravel() % 2 == 1
        corner = corner.reshape(-1, 4)
        halves = ([0, 1, 2], [0, 1, 3]), ([0, 2, 3], [1, 2, 3])
        return np.concatenate(
            [part for p, q in halves for part in (corner[odd][:, p], corner[~odd][:, q])]
        )

    def elements(self, place, triangles):
        """Area, derivatives of the displacement, radius and angle of each triangle."""
        x = place[triangles]
        d, e = x[:, 1] - x[:, 0], x[:, 2] - x[:, 0]
        double = d[:, 0] * e[:, 1] - d[:, 1] * e[:, 0]
        self.area = double / 2
        rows, turn = np.repeat(np.arange(len(x)), 3), [[1, 2, 0], [2, 0, 1]]
        slope = [
            (x[:, turn[0], 1] - x[:, turn[1], 1]) / double[:, None],
            (x[:, turn[1], 0] - x[:, turn[0], 0]) / double[:, None],
        ]
        self.grad = [
            sp.csr_matrix((v.ravel(), (rows, triangles.ravel())), (len(x), self.count))
            for v in slope
        ]
        self.radius, self.angle = np.exp(x[:, :, 0].mean(1)), x[:, :, 1].mean(1)

    def displacement(self, strain, factor=0.0):
        """Derivatives of the displacement for given creep strains, which are multiplied by the
        radius, and a factor on the tractions."""
        inner = (b.T @ (self.area * g) for b, g in zip(self.grad, strain, strict=True))
        force = factor * self.load + sum(inner)
        w = np.zeros(self.count)
        w[self.free] = self.solver.solve(force[self.free])
        return [b @ w for b in self.grad]

    def stress(self, strain, factor):
        tau = [w - g for w, g in zip(self.displacement(strain, factor), strain, strict=True)]
        size = np.hypot(*tau) / self.radius
        return tau, size, size ** (self.exponent - 1)

    def tip(self, strain, factor):
        """C(t) on each ring, the mean over the radii of the ring."""
        tau, size, flow = self.stress(strain, factor)
        rate = self.displacement([flow * t for t in tau])
        along = (rate[0] * np.cos(self.angle) - rate[1] * np.sin(self.angle)) / self.radius
        power = self.exponent / (self.exponent + 1) * size ** (self.exponent + 1)
        density = self.radius * power * np.cos(self.angle) - tau[0] * along
        rings = [(self.radius > low) & (self.radius < high) for low, high in RINGS]
        return [float(2 * np.pi * np.average(density[r], weights=self.area[r])) for r in rings]

    def history(self, loads):
        """C(t) at the times TIMES after the last change. `loads` are pairs of factor and
        duration."""
        strain, out = [np.zeros(len(self.area))] * 2, []
        for number, (factor, duration) in enumerate(loads):
            last, time = number == len(loads) - 1, 0.0
            for end in TIMES if last else (duration,):
                while time < end - 1e-12:
                    tau, _, flow = self.stress(strain, factor)
                    step = min(0.5 / (self.exponent * flow.max()), end - time)
                    tau, _, flow = self.stress(forward(strain, tau, flow, step / 2), factor)
                    strain, time = forward(strain, tau, flow, step), time + step
                if last:
                    out.append(self.tip(strain, factor))
        return np.array(out)


def forward(strain, tau, flow, step):
    """The creep strains after a step in time at constant stress."""
    return [g + step * flow * t for g, t in zip(strain, tau, strict=True)]


def check():
    """For the exponent 1 and the field of a stress intensity factor alone, C* is K^2 / (2 G) as in
    an elastic body, here pi."""
    values = Body(*FINE, LOADS["K > 0"], False, 1.0).history([(1.0, None)])
    assert abs(values / np.pi - 1).max() < 1e-3


def calculate(mesh):
    """C(t) for each load and case, time and ring."""
    found = []
    for name, traction in LOADS.items():
        body = Body(*mesh, traction, name == "K = 0", EXPONENT)
        for case, loads in CASES.items():
            found.append(body.history(loads))
            print(name, mesh, case, found[-1].round(4).tolist())
    return np.array(found)


def cell(v):
    return f'<td class="n">{v:.1f}</td>' if v >= 1 else f'<td class="n">{v:.3f}</td>'


def table(coarse, fine):
    """The rows for the second ring, and the note below the table."""
    lines = []
    for time, values in zip(TIMES, fine[:, :, 1].T, strict=True):
        lines.append(f'<tr><td class="n">{time:g}</td>{"".join(map(cell, values))}</tr>')
    mesh_error = 100 * abs(coarse / fine - 1).max()
    ring_error = 100 * abs(fine / fine[:, :, 1:2] - 1).max()
    (low, high), elements = RINGS[1], 2 * FINE[0] * FINE[1]
    note = (
        f"{elements} triangles. $C(t)$ is the mean over the radii {low:g} to {high:g}. A mesh with "
        f"a quarter of the triangles changes the values by at most {mesh_error:.0f} %, and the "
        f"rings next to this one by at most {ring_error:.0f} %."
    )
    return "\n".join([*lines, "</tbody></table></div>", f'<p class="note">{note}</p>'])


def main():
    check()
    text = table(calculate(COARSE), calculate(FINE))
    page = PAGE.read_text(encoding="utf-8")
    mark, end = "<!-- load increase -->\n", "\n<!-- end of load increase -->"
    before, after = page.split(mark)[0], page.split(end)[1]
    PAGE.write_text(f"{before}{mark}{text}{end}{after}", encoding="utf-8")


if __name__ == "__main__":
    main()
