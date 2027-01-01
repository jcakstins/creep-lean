"""Energy flux of the field with a strip of high stress, and a check of the constant C(q).

The flux per unit angle is the one of the theorem `strip_density` in CrackTipEnergyNotes/Strip.lean.
C(q) is compared with the definition `creepConstant` in CrackTipEnergyNotes/PowerField.lean.
Run: uv run data/crack-tip-energy-strip.py
"""

import json
from pathlib import Path

import numpy as np
from scipy.integrate import dblquad, quad
from scipy.special import beta

HERE = Path(__file__).parent
N, A, B = 4, 0.38, 0.18
LIMIT = 400  # intervals of a quadrature


def flux(r):
    """Elastic part and creep part of the flux on the circle of radius r < 1/4, from the integral
    over the angle."""

    def elastic(t):
        return r ** (1 - 2 * A) * np.cos(t) ** 3 / 2

    def creep(d):  # d = pi - t, the angle from the crack face
        y = r * np.sin(d)

        def behind(w):  # u = -y sinh w spreads the peak of the creep rate close to the tip
            return (y * np.cosh(w)) ** (1 - N * A) * np.tanh(w) ** N

        end = np.arcsinh(np.cos(d) / np.sin(d))
        return quad(behind, 0, end, limit=LIMIT)[0] + y ** (-N * B) / (2 * (N + 1))

    def crept(w):  # d = w^4 removes the singularity on the crack face
        return r ** (1 - A) * np.cos(w**4) ** 2 * creep(w**4) * 4 * w**3

    return (
        2 * quad(elastic, 0, np.pi / 2)[0],
        2 * quad(crept, 1e-9, (np.pi / 2) ** 0.25, limit=LIMIT)[0],
    )


def parts():
    """The numbers c1, c2 of the creep part c1 r^(2-(N+1)A) + c2 r^(1-A-N B), by another way.

    c1: the integral over the angle and the line, written over the quarter disc of the points
    (u, sin d) in polar coordinates (m^(1/(2-N A)), f), where the integrand has no peak.
    c2: a beta function.
    """
    power = 2 - N * A

    def disc(f, m):
        return np.sqrt(1 - (m ** (1 / power) * np.sin(f)) ** 2) * np.cos(f) ** N / power

    first = 2 * dblquad(disc, 0, 1, 0, np.pi / 2, epsabs=1e-11)[0]
    return first, beta(1.5, (1 - N * B) / 2) / (2 * (N + 1))


def constant(q):
    """C(q) after its definition: integral over the angle and along the line."""

    def line(d):  # d = pi - t
        s = np.sin(d)

        def along(w):
            return (s * np.cosh(w)) ** (1 - q) * np.sin(np.arctan2(1, np.sinh(w)) / 2)

        return quad(along, np.arcsinh(-np.cos(d) / s), 60 / (q - 1), limit=LIMIT)[0]

    m = 2 / (2 - q)

    def angle(w):  # pi - t = w^m removes the singularity on the crack face
        return np.cos(w**m / 2) * line(w**m) * m * w ** (m - 1)

    return 2 * quad(angle, 1e-3 ** (1 / m) * 1e-3, np.pi ** (1 / m), limit=LIMIT)[0]


def check_constant():
    """C(q) of crack-tip-energy-family.json against the definition. The file has four digits."""
    for q, c in json.loads((HERE / "crack-tip-energy-family.json").read_text()):
        if 1.15 < q < 1.96 and round(q * 20) % 3 == 1:
            d = constant(q)
            print(f"C({q}) = {c:.4f}, from the definition {d:.4f}")
            assert abs(d / c - 1) < 1e-3


def check_parts(radii):
    """The quadrature of the flux against the powers of the radius."""
    c1, c2 = parts()
    p1, p2 = 2 - (N + 1) * A, 1 - A - N * B
    for r in radii:
        elastic, creep = flux(r)
        assert abs(creep / (c1 * r**p1 + c2 * r**p2) - 1) < 1e-6, (r, creep)
        assert abs(elastic / (2 / 3 * r ** (1 - 2 * A)) - 1) < 1e-9, (r, elastic)
    formula = f"{c1:.6g} r^{p1:.2f} + {c2:.6g} r^{p2:.2f}"
    print(f"creep part = {formula}, and the quadrature agrees to 1e-6")


def main():
    radii = 10.0 ** -np.arange(1, 17)
    check_constant()
    check_parts(radii)
    rows = []
    for r in radii:
        elastic, creep = (float(f"{v:.5g}") for v in flux(r))
        bound = np.pi / 20 * r**-0.1
        print(f"{r:.0e}  elastic {elastic:.4g}  creep {creep:.4g}  lower bound {bound:.4g}")
        assert elastic + creep > bound
        rows.append([float(f"{r:.0e}"), elastic, creep])
    text = json.dumps(rows, separators=(",", ":"))
    (HERE / "crack-tip-energy-strip.json").write_text(text + "\n")


if __name__ == "__main__":
    main()
