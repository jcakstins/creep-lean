"""Numbers of Section 2.2: the energy flux of the field with a strip of high stress, and a check of the constant C(q).

The flux per unit angle is the one of the theorem `strip_density` in CrackTipEnergyNotes.lean. C(q) is compared with the
definition `creepConstant` of the same file. Run: python crack-tip-energy-strip.py
"""
import json
from pathlib import Path
import numpy as np
from scipy.integrate import dblquad, quad
from scipy.special import beta

HERE = Path(__file__).parent
N, A, B = 4, 0.38, 0.18


def flux(r):
    """elastic part and creep part of the flux on the circle of radius r < 1/4, from the integral over the angle"""
    def creep(d):  # d = pi - t, the angle from the crack face
        y = r * np.sin(d)
        # the substitution u = -y sinh w spreads the peak of the creep rate close to the tip
        behind = quad(lambda w: (y * np.cosh(w)) ** (1 - N * A) * np.tanh(w) ** N, 0, np.arcsinh(np.cos(d) / np.sin(d)), limit=400)[0]
        return behind + y ** (-N * B) / (2 * (N + 1))
    elastic = 2 * quad(lambda t: r ** (1 - 2 * A) * np.cos(t) ** 3 / 2, 0, np.pi / 2)[0]
    # the substitution d = w^4 removes the singularity on the crack face
    crept = 2 * quad(lambda w: r ** (1 - A) * np.cos(w ** 4) ** 2 * creep(w ** 4) * 4 * w ** 3, 1e-9, (np.pi / 2) ** 0.25, limit=400)[0]
    return elastic, crept


def parts():
    """the numbers c1, c2 of the creep part c1 r^(2-(N+1)A) + c2 r^(1-A-N B), by another way.

    c1: the integral over the angle and the line, written over the quarter disc of the points (u, sin d) in polar
    coordinates (m^(1/(2-N A)), f), where the integrand has no peak. c2: a beta function.
    """
    g = lambda f, m: np.sqrt(1 - (m ** (1 / (2 - N * A)) * np.sin(f)) ** 2) * np.cos(f) ** N / (2 - N * A)
    return 2 * dblquad(g, 0, 1, 0, np.pi / 2, epsabs=1e-11)[0], beta(1.5, (1 - N * B) / 2) / (2 * (N + 1))


def constant(q):
    """C(q) after its definition: integral over the angle and along the line"""
    def line(d):  # d = pi - t
        s = np.sin(d)
        f = lambda w: (s * np.cosh(w)) ** (1 - q) * np.sin(np.arctan2(1, np.sinh(w)) / 2)
        return quad(f, np.arcsinh(-np.cos(d) / s), 60 / (q - 1), limit=400)[0]
    m = 2 / (2 - q)  # pi - t = w^m removes the singularity on the crack face
    return 2 * quad(lambda w: np.cos(w ** m / 2) * line(w ** m) * m * w ** (m - 1), 1e-3 ** (1 / m) * 1e-3, np.pi ** (1 / m), limit=400)[0]


if __name__ == "__main__":
    for q, c in json.loads((HERE / "crack-tip-energy-family.json").read_text()):
        if 1.15 < q < 1.96 and round(q * 20) % 3 == 1:
            d = constant(q)
            print(f"C({q}) = {c:.4f}, from the definition {d:.4f}")
            assert abs(d / c - 1) < 1e-3  # the file has four digits
    c1, c2 = parts()
    for r in 10.0 ** -np.arange(1, 17):
        (e, c), d = flux(r), c1 * r ** (2 - (N + 1) * A) + c2 * r ** (1 - A - N * B)
        assert abs(c / d - 1) < 1e-6 and abs(e / (2 / 3 * r ** (1 - 2 * A)) - 1) < 1e-9, (r, e, c, d)  # error of the quadrature
    print(f"creep part = {c1:.6g} r^{2 - (N + 1) * A:.2f} + {c2:.6g} r^{1 - A - N * B:.2f}, and the quadrature agrees to 1e-6")
    rows = [[float(f'{r:.0e}'), *map(lambda v: float(f"{v:.5g}"), flux(r))] for r in 10.0 ** -np.arange(1, 17)]
    for r, e, c in rows:
        print(f"{r:.0e}  elastic {e:.4g}  creep {c:.4g}  lower bound {np.pi / 20 * r ** -0.1:.4g}")
        assert e + c > np.pi / 20 * r ** -0.1
    (HERE / "crack-tip-energy-strip.json").write_text(json.dumps(rows, separators=(",", ":")) + "\n")
