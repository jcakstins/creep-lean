"""Numerical sanity checks for the Lean statements of Part I (lean/Part1/*.lean).

Each check is labelled with the ID of the Lean statement it tests (A4, B0, ..., R3), and the
script fails if a statement of ../statements.md has no check.
A check can only find a counterexample; it cannot prove anything. Statements that Lean has
proved need no numerical support. They are checked anyway: a failure would mean the Lean
definitions do not say what this script (and the reader) think they say.

Every numbered statement is proved in Lean. The counterexample for a general strain-hardening
law (G7) is evaluated here in exact arithmetic.

This file is deliberately self-contained: it uses only the Python standard library and its own
integrators, and does not import the `part1` package. A mistake in the package can
then not hide a mistake here, and the other way round. Units are normalised (E = 1,
sigma0 = 1) unless stated.

Run with any Python 3:   python3 checks/statements.py
The exit status is non-zero if any check fails.
"""
import bisect
import math
import random
import re
from fractions import Fraction
from pathlib import Path

random.seed(1)
RESULTS = []


def check(sid, name, ok, detail=""):
    RESULTS.append((sid, ok))
    print(f"{'PASS' if ok else 'FAIL'}  {sid:4s} {name}" + (f"  [{detail}]" if detail else ""))


# ----------------------------------------------------------------------------- models
def norton(A, n):
    return lambda s: A * s**n if s >= 0 else -A * (-s)**n


def norton_relax(E, A, n, Z, s0, t):
    return (s0**(1 - n) + (n - 1) * (E * A / Z) * t) ** (1 / (1 - n))


def smde(C, n1, m1):
    return lambda rate, s: C * rate**n1 * s**(-m1)


def smde_shelved(C, n1, m1, eL, eU):
    raw = smde(C, n1, m1)
    return lambda rate, s: max(eL, min(eU, raw(rate, s)))


def smde_r5(C, n1, m1, eL, C2, m2):
    """Form quoted from R5 V2/3 Issue 3 Rev 002 in public notes (Lean: smdeR5)."""
    raw = smde(C, n1, m1)
    return lambda rate, s: max(raw(rate, s), min(eL, C2 * s**(-m2)))


def damage_rate(ef, f):
    return lambda s: f(s) / ef(f(s), s) if s > 0 else 0.0


def damage_closed(E, A, n, Z, s0, T, C, n1, m1):
    """Lean statements E2 (q != 0) and E3 (q = 0). Both are proved in Lean."""
    q = 1 + m1 - n * n1
    sh = norton_relax(E, A, n, Z, s0, T)
    if abs(q) < 1e-12:
        return Z / (E * C * A**n1) * math.log(s0 / sh)
    return Z / (E * C * A**n1) * (s0**q - sh**q) / q


def damage_def(E, A, n, Z, s0, T, C, n1, m1, N=40000):
    """The definition nortonSmdeDamage by direct quadrature in time (graded mesh), without
    the closed forms E2/E3."""
    g = damage_rate(smde(C, n1, m1), norton(A, n))
    ts = [T * (i / N) ** 3 for i in range(N + 1)]
    vs = [g(norton_relax(E, A, n, Z, s0, t)) for t in ts]
    return sum((ts[i + 1] - ts[i]) * (vs[i + 1] + vs[i]) / 2 for i in range(N))


def elasticity(x, n, n1, m1):
    """T * (end-of-dwell damage rate) / (damage per dwell), as a function of x = sigma_h/sigma0."""
    q = 1 + m1 - n * n1
    if abs(q) < 1e-12:
        return (1 - x**(n - 1)) / ((n - 1) * (-math.log(x)))
    return q * x**q * (1 - x**(n - 1)) / ((n - 1) * (1 - x**q))


def xstar(n, n1, m1):
    """Root of elasticity(x) = n1 on (0, 1) (statement F5)."""
    lo, hi = 1e-12, 1 - 1e-12
    for _ in range(200):
        mid = (lo + hi) / 2
        if elasticity(mid, n, n1, m1) < n1:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# ----------------------------------------------------------------------------- integrators
def rk4(rhs, y0, T, steps=4000):
    h = T / steps
    t, y, out = 0.0, y0, [(0.0, y0)]
    for _ in range(steps):
        k1 = rhs(t, y)
        k2 = rhs(t + h / 2, y + h / 2 * k1)
        k3 = rhs(t + h / 2, y + h / 2 * k2)
        k4 = rhs(t + h, y + h * k3)
        y += h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        t += h
        out.append((t, y))
    return out


def dwell(E, Zfun, f, s0, T, steps=4000):
    return rk4(lambda t, s: -(E / Zfun(t)) * f(s), s0, T, steps)


def floor_dwell(E, Z, f, ss, s0, T, steps=4000):
    """Relaxation with primary load (Lean: IsFloorDwell)."""
    return rk4(lambda t, s: -(E / Z) * (f(s) - f(ss)), s0, T, steps)


def integrate(traj, g):
    ts = [t for t, _ in traj]
    vs = [g(s) for _, s in traj]
    return sum((ts[i + 1] - ts[i]) * (vs[i + 1] + vs[i]) / 2 for i in range(len(ts) - 1))


def simpson(f, lo, hi, N=20000):
    h = (hi - lo) / N
    return h / 3 * (f(lo) + f(hi) + 4 * sum(f(lo + (2 * i + 1) * h) for i in range(N // 2))
                    + 2 * sum(f(lo + 2 * i * h) for i in range(1, N // 2)))


def nondecreasing(xs, tol=1e-12):
    return all(a <= b + tol * max(1.0, abs(b)) for a, b in zip(xs, xs[1:]))


def below(tr1, tr2, tol=1e-9):
    return all(a[1] <= b[1] + tol for a, b in zip(tr1, tr2))


E, s0 = 1.0, 1.0


# ============================================================================= Comparison
def piecewise_linear(start, slopes):
    """Values at the integers of the function with these slopes between them."""
    values = [start]
    for slope in slopes:
        values.append(values[-1] + slope)
    return values


def check_comparison() -> None:
    """O1, O2: the comparison principle."""
    print("--- Comparison principle")
    # random pairs in whole numbers, so that nothing is rounded: whenever the condition holds, so must
    # the conclusion. A segment meets "u' <= v' wherever u > v" if its slopes are in order or u is
    # nowhere above v on it.
    held, above = 0, 0
    broken = []
    for trial in range(20000):
        du, dv = ([random.randint(-3, 3) for _ in range(4)] for _ in range(2))
        u, v = piecewise_linear(-random.randint(0, 3), du), piecewise_linear(0, dv)
        condition = all(p <= q or max(u[i] - v[i], u[i + 1] - v[i + 1]) <= 0 for i, (p, q) in enumerate(zip(du, dv)))
        conclusion = all(a <= b for a, b in zip(u, v))
        held += condition
        above += not conclusion
        if condition and not conclusion:
            broken.append((u, v))
    check("O1", "u' <= v' wherever u > v, from u <= v at the start: u never passes v (20000 random pairs)",
          not broken and held > 1000 and above > 1000, f"condition met by {held}, u above v in {above}")
    # powers of time, whose derivative at the start can be infinite: nothing is asked of it there. With
    # exponents at least 0.1 apart, two powers cross after the time 1e-10, well inside the times tried
    held, above, broken = 0, 0, []
    times = [10 ** (-30 + 30 * k / 300) for k in range(301)]
    for trial in range(3000):
        p, q, a, b = random.uniform(0.2, 2), random.uniform(0.2, 2), random.uniform(0.2, 1.5), random.uniform(0.2, 1.5)
        if abs(a - b) < 0.1:
            b = a
        pairs = [(p * x**a, q * x**b, a * p * x ** (a - 1), b * q * x ** (b - 1)) for x in times]
        condition = all(du <= dv for u, v, du, dv in pairs if u > v)
        conclusion = all(u <= v for u, v, _, _ in pairs)
        held += condition
        above += not conclusion
        if condition and not conclusion:
            broken.append((p, q, a, b))
    check("O2", "the same with an infinite rate at the start: powers of time (3000 random pairs)",
          not broken and held > 300 and above > 300, f"condition met by {held}, u above v in {above}")


# ============================================================================= Part A
def implicit_euler(E_, Zfun, f, s0_, T, steps=20000):
    """The dwell by a second method: s + h (E/Z) f(s) = s_old, solved by bisection."""
    h, s, out = T / steps, s0_, [(0.0, s0_)]
    for i in range(steps):
        rate, lo, hi = h * E_ / Zfun((i + 1) * h), min(s, 0.0) - 1.0, s
        for _ in range(45):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if mid + rate * f(mid) > s else (mid, hi)
        s = (lo + hi) / 2
        out.append(((i + 1) * h, s))
    return out


def picard(E_, Zfun, f, seq, s0_, T, steps=4000, rounds=80):
    """The construction in the proof of A7: iterate s(t) = s0 - integral of (E/Z) f(s), with the law held
    at its end values outside [seq, s0]. Returns the last history and the last change."""
    h = T / steps
    cut = lambda s: f(min(max(s, seq), s0_))
    s, change = [s0_] * (steps + 1), math.inf
    for _ in range(rounds):
        rate = [E_ / Zfun(i * h) * cut(x) for i, x in enumerate(s)]
        new = [s0_]
        for a, b in zip(rate, rate[1:]):
            new.append(new[-1] - h * (a + b) / 2)
        change, s = max(abs(a - b) for a, b in zip(s, new)), new
    return s, change


def check_one_dwell() -> None:
    """A1 to A7b: one dwell exists, is unique, stays in its bounds, and is known for Norton creep."""
    print("--- Part A: basic facts")
    for (A, n, Z, T) in [(1, 8, 1, 2.0), (1, 5, 3, 10.0), (0.3, 10.18, 2, 50.0)]:
        traj = dwell(E, lambda t: Z, norton(A, n), s0, T, 20000)
        err = max(abs(s - norton_relax(E, A, n, Z, s0, t)) for t, s in traj)
        check("A4", f"Norton closed form solves the dwell ODE (n={n}, Z={Z})", err < 1e-7, f"max err {err:.1e}")
        check("A2", f"stress stays in [0, s0] and never increases (n={n})",
              all(0 <= s <= s0 for _, s in traj) and all(b[1] <= a[1] for a, b in zip(traj, traj[1:])))
    f = norton(1, 8)
    traj = dwell(E, lambda t: 3.0, f, s0, 5.0, 20000)
    eps = integrate(traj, f)
    check("A3", "creep strain = Z (s0 - s(T)) / E", abs(eps - 3.0 * (s0 - traj[-1][1]) / E) < 1e-6,
          f"{eps:.6f} vs {3.0 * (s0 - traj[-1][1]):.6f}")

    # sqrt(s) has an infinite slope at zero, which this dwell reaches at the time 2
    for name, f, T in [("Norton n=8", norton(1, 8), 5.0), ("square root of the stress", lambda s: math.sqrt(max(s, 0.0)), 3.0)]:
        one, two = dwell(E, lambda t: 1.0, f, s0, T, 3000), implicit_euler(E, lambda t: 1.0, f, s0, T, 3000)
        gap = max(abs(a[1] - b[1]) for a, b in zip(one, two))
        check("A1", f"two methods of integration find one history ({name})", gap < 2e-3, f"largest gap {gap:.1e}")
        near = dwell(E, lambda t: 1.0, f, s0 - 1e-6, T, 3000)
        check("A1", f"two histories never move apart ({name})",
              nondecreasing([b[1] - a[1] for a, b in zip(one, near)], 1e-15))
    # not idle: for a law that falls with stress, -sqrt(s), both 0 and t^2/4 are dwells from zero
    check("A1", "and a law that falls with stress can have two histories",
          all(abs(x / 2 - math.sqrt(x * x / 4)) < 1e-15 for x in (0.0, 0.5, 2.0)))
    for name, f, seq in [("(s - 0.4)^3", lambda s: (s - 0.4) ** 3, 0.4), ("sinh(3 (s + 0.5))", lambda s: math.sinh(3 * (s + 0.5)), -0.5)]:
        traj = dwell(E, lambda t: 1.5 + math.sin(3 * t), f, s0, 30.0, 20000)
        check("A2b", f"law {name}, zero at {seq}: the stress stays in [{seq}, 1] and never increases",
              all(seq <= s <= s0 for _, s in traj) and all(b[1] <= a[1] for a, b in zip(traj, traj[1:])), f"ends at {traj[-1][1]:.4f}")
    for n in (0.3, 1, 8):
        f = norton(0.7, n)
        points = [k / 100 for k in range(-200, 201)]
        jumps = [max(abs(f(p + h) - f(p)) for p in points) for h in (1e-3, 1e-6, 1e-9)]
        check("A5", f"Norton is non-decreasing, continuous and zero at zero (n={n})",
              nondecreasing([f(p) for p in points], 0.0) and f(0.0) == 0.0 and jumps[0] > 5 * jumps[1] > 25 * jumps[2] > 0,
              "largest change over 1e-3, 1e-6, 1e-9: " + ", ".join(f"{j:.1e}" for j in jumps))
        check("A6", f"and strictly increasing for A > 0 (n={n})", all(f(a) < f(b) for a, b in zip(points, points[1:])))

    wave = lambda t: 2.0 + math.sin(5 * t)
    for sid, name, f, seq, Zf in [
            ("A7", "sinh(4 (s - 0.2)), Z varies in time", lambda s: math.sinh(4 * (s - 0.2)), 0.2, wave),
            ("A7", "(s + 0.3)^3, Z varies in time", lambda s: (s + 0.3) ** 3, -0.3, wave),
            ("A7a", "sinh(4 s) less its value at a primary stress of 0.5", lambda s: math.sinh(4 * s) - math.sinh(2.0), 0.5, lambda t: 3.0),
            ("A7b", "Norton n=1, Z varies in time", norton(1.0, 1), 0.0, wave),
            ("A7b", "Norton n=1.5, Z varies in time", norton(1.0, 1.5), 0.0, wave),
            ("A7b", "Norton n=8 with a primary stress of 0.6", lambda s: norton(1.0, 8)(s) - 0.6**8, 0.6, lambda t: 2.0)]:
        s, change = picard(E, Zf, f, seq, s0, 2.0)
        other = dwell(E, Zf, f, s0, 2.0, 4000)      # the trapezium rule above is good to about 3e-6 here
        gap = max(abs(a - b[1]) for a, b in zip(s, other))
        check(sid, f"a history exists: the iteration of the proof settles, stays in [{seq}, 1] and solves the equation ({name})",
              change < 1e-12 and all(seq <= x <= s0 for x in s) and gap < 1e-5, f"last change {change:.0e}, gap to RK4 {gap:.0e}")


# ============================================================================= Part B
def check_order_of_dwells() -> None:
    """B0 to B4: the order of two dwells, and a larger follow-up factor."""
    print("--- Part B: monotonicity")
    T = 10.0
    for trial in range(4):
        # dwell 1: lower Z(t), lower start stress, faster law (k >= 1) -> lower stress (B0)
        k2 = [random.uniform(1.0, 5.0) for _ in range(20)]
        k1 = [random.uniform(0.6, 1.0) * z for z in k2]
        Z1 = lambda t, k=k1: k[min(int(t / T * 19.999), 19)]
        Z2 = lambda t, k=k2: k[min(int(t / T * 19.999), 19)]
        s01, s02, kf = random.uniform(0.4, 1.0), 1.0, random.uniform(1.0, 3.0)
        base = norton(1.0, random.choice([5, 8, 10.18]))
        tr1 = dwell(E, Z1, lambda s: kf * base(s), s01, T, 20000)
        tr2 = dwell(E, Z2, base, s02, T, 20000)
        check("B0", f"master lemma, random case #{trial + 1} (law x{kf:.2f}, s0 {s01:.2f} vs 1)", below(tr1, tr2))
    for (n, n1, m1) in [(8, 0.3, 0.5), (5, 0.0, 0.0), (10.18, 0.5, 1.0)]:
        f, g = norton(1.0, n), damage_rate(smde(0.1, n1, m1), norton(1.0, n))
        Zs = [1, 1.5, 2, 3, 5, 10]
        trajs = [dwell(E, lambda t, Z=Z: Z, f, s0, 20.0, 8000) for Z in Zs]
        check("B1", f"stress monotone in Z (n={n})", all(below(a, b, 1e-12) for a, b in zip(trajs, trajs[1:])))
        strain = [integrate(tr, f) for tr in trajs]
        check("B3", f"creep strain per dwell monotone in Z (n={n})", nondecreasing(strain),
              ", ".join(f"{x:.3f}" for x in strain))
        dmg = [integrate(tr, g) for tr in trajs]
        check("B4", f"SMDE damage monotone in Z, p = {n * (1 - n1) + m1:.2f} >= 0", nondecreasing(dmg),
              ", ".join(f"{x:.4g}" for x in dmg))
    # a discontinuous (step) damage rate: B2 needs monotonicity only, not continuity
    step = lambda s: 1.0 if s >= 0.7 else 0.2
    trajs = [dwell(E, lambda t, Z=Z: Z, norton(1.0, 8), s0, 20.0, 8000) for Z in [1, 2, 4, 8]]
    vals = [integrate(tr, step) for tr in trajs]
    check("B2", "a step (discontinuous) stress-monotone rate integrates to more with larger Z", nondecreasing(vals, 1e-3),
          ", ".join(f"{x:.3f}" for x in vals))


# ============================================================================= Part C
def check_varying_follow_up() -> None:
    """C1, C2: a follow-up factor that varies in time."""
    print("--- Part C: time-varying Z(t)")
    n = 8
    f, g = norton(1.0, n), damage_rate(smde(0.1, 0.3, 0.5), norton(1.0, n))
    Zlo, Zhi, T = 1.5, 4.0, 10.0
    for trial in range(3):
        knots = [random.uniform(Zlo, Zhi) for _ in range(50)]
        Zt = lambda t, knots=knots: knots[min(int(t / T * 49.999), 49)]
        mid, lo, hi = (dwell(E, Zf, f, s0, T, 20000) for Zf in (Zt, lambda t: Zlo, lambda t: Zhi))
        check("C1", f"stress sandwich, random piecewise Z(t) #{trial + 1}", below(lo, mid) and below(mid, hi))
        d = [integrate(tr, g) for tr in (lo, mid, hi)]
        check("C2", f"damage sandwich, random piecewise Z(t) #{trial + 1}", d[0] <= d[1] <= d[2],
              ", ".join(f"{x:.4g}" for x in d))


# ============================================================================= Part D
def check_primary_load() -> None:
    """D1 to D8: relaxation with a primary load."""
    print("--- Part D: relaxation with primary load")
    f, Z, ss, T = norton(1.0, 8), 3.0, 0.6, 200.0
    fl = floor_dwell(E, Z, f, ss, s0, T, 40000)
    old = dwell(E, lambda t: Z, f, s0, T, 40000)
    check("D1", "never undershoots s_ss, never increases",
          min(s for _, s in fl) >= ss - 1e-12 and all(b[1] <= a[1] + 1e-15 for a, b in zip(fl, fl[1:])))
    check("D2", "stress with primary load >= max(relaxation to zero, s_ss)",
          all(fl[k][1] >= max(old[k][1], ss) - 1e-12 for k in range(len(fl))))
    g = damage_rate(smde_shelved(0.1, 0.3, 0.5, 0.02, 0.15), f)
    clip = [(t, max(s, ss)) for t, s in old]
    check("D2b", "damage with primary load >= damage of the clipped history", integrate(clip, g) <= integrate(fl, g),
          f"{integrate(clip, g):.4g} <= {integrate(fl, g):.4g}")
    check("D3", "converges to s_ss", abs(fl[-1][1] - ss) < 1e-3, f"s(T) = {fl[-1][1]:.5f}")
    strain = integrate(fl, f)
    split = f(ss) * T + Z / E * (s0 - fl[-1][1])
    # trapezoid rule on 40000 steps: quadrature error about 5e-6 here, so compare to 1e-5 (relative)
    check("D4", "creep strain = forward creep f(s_ss) T + Zs (s0 - s(T)) / E", abs(strain - split) < 1e-5 * split,
          f"{strain:.6f} vs {split:.6f}")
    for (n, ss) in [(8, 0.6), (5, 0.3), (10.18, 0.8)]:
        f = norton(1.0, n)
        g = damage_rate(smde_shelved(0.1, 0.3, 0.5, 0.02, 0.15), f)
        Zs = [1, 1.5, 2, 3, 5, 10]
        trajs = [floor_dwell(E, Z, f, ss, s0, 30.0, 12000) for Z in Zs]
        check("D5", f"with primary load: stress monotone in Zs (n={n}, s_ss={ss})",
              all(below(a, b, 1e-12) for a, b in zip(trajs, trajs[1:])))
        check("D6", f"with primary load: creep strain monotone in Zs (n={n})", nondecreasing([integrate(tr, f) for tr in trajs]))
        dm = [integrate(tr, g) for tr in trajs]
        check("D7", f"with primary load: shelved-SMDE damage monotone in Zs (n={n})", nondecreasing(dm),
              ", ".join(f"{x:.4g}" for x in dm))
    f = norton(1.0, 8)
    trajs = [floor_dwell(E, 3.0, f, ss, s0i, 30.0, 12000) for ss, s0i in [(0.3, 0.8), (0.5, 0.8), (0.5, 1.0), (0.7, 1.0)]]
    check("D8", "higher primary stress or start stress gives a higher stress history",
          all(below(a, b, 1e-12) for a, b in zip(trajs, trajs[1:])))


# ============================================================================= Part E
def check_damage() -> None:
    """E1 to E12: the damage of a dwell."""
    print("--- Part E: SMDE damage per dwell")
    # E1: a law and a ductility with no closed form
    for Z, T in [(1.0, 0.5), (4.0, 3.0)]:
        f, ef = (lambda s: math.sinh(4 * s)), (lambda r, s: (0.05 + 0.1 * r / (1 + r)) / (1 + s * s))
        traj = dwell(E, lambda t: Z, f, s0, T, 40000)
        by_time, sT, N = integrate(traj, damage_rate(ef, f)), traj[-1][1], 20000
        h = (s0 - sT) / N
        by_stress = Z / E * h * sum(1 / ef(f(s), s) for s in (sT + (i + 0.5) * h for i in range(N)))
        check("E1", f"sinh law, a ductility of rate and stress: damage by time = (Z/E) integral of 1/ductility over stress (Z={Z:g})",
              abs(by_time / by_stress - 1) < 1e-6, f"{by_time:.7g} vs {by_stress:.7g}")
    # E12: a ductility that falls as the stress relaxes, held at a shelf; the shelf is reached in each case
    for name, f, Z, T in [("sinh law", lambda s: math.sinh(4 * s), 3.0, 50.0), ("Norton n=8", norton(1.0, 8), 1.5, 1e4), ("Norton n=3", norton(2.0, 3), 5.0, 1e3)]:
        ef = lambda r, s: max(0.02, 0.5 * r**0.3 * math.exp(-1.0 / s))
        # in w with t = T w^4, which resolves the fast start
        hist = [(T * w**4, s) for w, s in rk4(lambda w, s: -(E / Z) * f(s) * 4 * T * w**3, s0, 1.0, 40000)]
        s = hist[-1][1]
        d, most = integrate(hist, damage_rate(ef, f)), Z * s0 / E / 0.02
        check("E12", f"a ductility never below 0.02: damage at most the follow-up strain over it ({name})",
              d <= most and ef(f(s), s) == 0.02, f"{d:.4g} <= {most:.4g}")
    for (A, n, Z, T, C, n1, m1) in [(1, 8, 2, 3.0, 0.1, 0.3, 0.5), (0.5, 5, 1, 30.0, 0.2, 0.0, 1.0),
                                     (2, 10.18, 4, 1.0, 0.05, 0.6, 0.2), (1, 6, 2, 5.0, 0.1, 1 / 6, 0.0)]:
        f, g = norton(A, n), damage_rate(smde(C, n1, m1), norton(A, n))
        num = integrate(dwell(E, lambda t: Z, f, s0, T, 40000), g)
        quad = damage_def(E, A, n, Z, s0, T, C, n1, m1)
        cf = damage_closed(E, A, n, Z, s0, T, C, n1, m1)
        q = 1 + m1 - n * n1
        check("E3" if abs(q) < 1e-12 else "E2", f"closed form vs ODE time integral and vs quadrature (q = {q:+.3f})",
              abs(num - cf) / cf < 1e-5 and abs(quad - cf) / cf < 1e-6, f"{num:.6g}, {quad:.6g} vs {cf:.6g}")
    check("E2", "closed form gives zero damage for a dwell of zero length", damage_closed(E, 1, 8, 2, s0, 0.0, 0.1, 0.3, 0.5) == 0)

    grid = [x / 200 for x in range(1, 401)]
    for (n, n1, m1) in [(8, 0.3, 0.5), (5, 1.2, 0.0), (8, 0.9, 0.1), (5, 1.0, 0.0), (4, 1.5, 2.0)]:
        p = n * (1 - n1) + m1
        vals = [damage_rate(smde(0.1, n1, m1), norton(1.0, n))(s) for s in grid]
        check("E4", f"damage rate monotone iff p >= 0 (p = {p:+.2f})", nondecreasing(vals) == (p >= 0))
    # E5a to E5d: the rules for combining ductilities, on random power laws and random steps
    points = [0.02 * k for k in range(1, 101)]
    rising = lambda ef, f: nondecreasing([damage_rate(ef, f)(s) for s in points], 1e-12)
    used, idle_max, idle_min = 0, 0, 0
    broken = {"E5a": 0, "E5b": 0, "E5c": 0, "E5d": 0}
    for trial in range(1500):
        n = random.uniform(1, 9)
        f = norton(random.uniform(0.2, 3), n) if trial % 2 else (lambda s, a=random.uniform(1, 4): math.sinh(a * s))
        one, two = (smde(random.uniform(0.05, 0.5), random.uniform(-0.5, 1.6), random.uniform(-3, 3)) for _ in range(2))
        larger, smaller = (lambda r, s: max(one(r, s), two(r, s))), (lambda r, s: min(one(r, s), two(r, s)))
        if rising(one, f) and rising(two, f):
            used += 1
            broken["E5b"] += not rising(larger, f)
            broken["E5c"] += not rising(smaller, f)
        else:
            idle_max += not rising(larger, f)
            idle_min += not rising(smaller, f)
        shelf = random.uniform(0.001, 1)
        broken["E5a"] += not rising(lambda r, s: shelf, f)
        edges = sorted((random.uniform(0, 2), random.uniform(0.1, 0.9)) for _ in range(4))
        falling = lambda s: 0.3 * math.prod(drop for edge, drop in edges if s >= edge)      # positive, falls in steps
        broken["E5d"] += not rising(lambda r, s: falling(s), f)
    check("E5a", "a constant ductility: the damage rate does not fall with stress (1500 random laws)", broken["E5a"] == 0)
    check("E5b", "the larger of two ductilities that each have this property has it",
          broken["E5b"] == 0 and used > 200 and idle_max > 50, f"{used} pairs; {idle_max} other pairs fail")
    check("E5c", "the smaller of two ductilities that each have this property has it",
          broken["E5c"] == 0 and used > 200 and idle_min > 50, f"{used} pairs; {idle_min} other pairs fail")
    check("E5d", "a ductility that falls with stress in steps and does not depend on rate has it (1500 random laws)", broken["E5d"] == 0)
    for (n, n1, m1, eL, eU) in [(8, 0.3, 0.5, 0.02, 0.15), (10.18, 0.5, 1.0, 0.005, 0.3), (5, 0.2, 0.0, 0.05, 0.05)]:
        vals = [damage_rate(smde_shelved(0.1, n1, m1, eL, eU), norton(1.0, n))(s) for s in [0.0] + grid]
        check("E5", f"shelved SMDE damage rate monotone (shelves {eL}-{eU})", nondecreasing(vals))
    for (n, n1, m1, eL, C2, m2) in [(8, 0.3, 0.5, 0.02, 0.01, 1.0), (10.18, 0.5, 1.0, 0.05, 0.02, 2.0), (5, 0.2, 0.0, 0.03, 0.03, 0.0)]:
        ef = smde_r5(0.1, n1, m1, eL, C2, m2)
        vals = [damage_rate(ef, norton(1.0, n))(s) for s in [0.0] + grid]
        check("E8", f"R5-form ductility: damage rate monotone (eL={eL}, C2={C2}, m2={m2})", nondecreasing(vals))
        trajs = [floor_dwell(E, Z, norton(1.0, n), 0.4, s0, 30.0, 12000) for Z in [1, 2, 3, 5]]
        dm = [integrate(tr, damage_rate(ef, norton(1.0, n))) for tr in trajs]
        check("E10", f"R5-form ductility, primary load: damage monotone in Z (n={n})", nondecreasing(dm),
              ", ".join(f"{x:.4g}" for x in dm))
    check("E8", "and the condition m2 >= 0 is not idle: with m2 = -10 the damage rate of the R5 form falls (n=8)",
          not nondecreasing([damage_rate(smde_r5(1e-4, 0.3, 0.5, 1.0, 0.05, -10.0), norton(1.0, 8))(s) for s in grid]))
    f = norton(1.0, 8)
    ef = smde_shelved(0.1, 0.3, 0.5, 0.02, 0.15)
    dm = [integrate(floor_dwell(E, Z, f, 0.4, s0, 30.0, 12000), damage_rate(ef, f)) for Z in [1, 2, 3, 5]]
    check("E9", "shelved SMDE, primary load: damage monotone in Z", nondecreasing(dm), ", ".join(f"{x:.4g}" for x in dm))
    n, n1, m1 = 4, 1.5, 0.0  # p = -2 < 0: tests the "only if" direction of E6
    g = damage_rate(smde(0.1, n1, m1), norton(1.0, n))
    dmg = [integrate(dwell(E, lambda t, Z=Z: Z, norton(1.0, n), s0, 5.0, 8000), g) for Z in [1, 2, 4, 8]]
    check("E6", "p < 0 gives damage DEcreasing in Z (the 'only if' direction)",
          all(a > b for a, b in zip(dmg, dmg[1:])), ", ".join(f"{x:.4g}" for x in dmg))
    f, g = norton(1.0, 8), damage_rate(smde(0.1, 0.3, 0.5), norton(1.0, 8))
    Zbar, sbar, Tbar, N = 4.0, 1.0, 5.0, 12
    env = integrate(dwell(E, lambda t: Zbar, f, sbar, Tbar), g)
    cycles = [(random.uniform(1, Zbar), random.uniform(0.3, sbar), random.uniform(0.1, Tbar)) for _ in range(N)]
    tot = sum(integrate(dwell(E, lambda t, Zi=Zi: Zi, f, si, Ti), g) for Zi, si, Ti in cycles)
    check("E7", "bounding cycle: sum of cycle damages <= N x envelope", tot <= N * env, f"{tot:.4g} <= {N * env:.4g}")
    # E11: damage per dwell divided by Z never rises with Z (no primary load, no strain hardening).
    # It needs no condition on the exponents, so one set has p < 0.
    for (n, n1, m1) in [(8, 0.3, 0.5), (5, 0.5, 0.0), (6, 0.2, 1.0), (4, 1.5, 0.0)]:
        per_Z = [damage_closed(E, 1.0, n, Z, s0, 3.0, 0.1, n1, m1) / Z for Z in [1, 1.5, 2, 3, 5, 10, 30]]
        check("E11", f"damage/Z non-increasing in Z, closed form (n={n}, n1={n1}, m1={m1})",
              all(a >= b for a, b in zip(per_Z, per_Z[1:])), ", ".join(f"{x:.4g}" for x in per_Z))
    f = norton(1.0, 8)
    g = damage_rate(smde_shelved(0.1, 0.3, 0.5, 0.02, 0.15), f)
    per_Z = [integrate(dwell(E, lambda t, Z=Z: Z, f, s0, 5.0, 8000), g) / Z for Z in [1, 2, 4, 8]]
    check("E11", "damage/Z non-increasing in Z, shelved ductility, by time integration",
          all(a >= b for a, b in zip(per_Z, per_Z[1:])), ", ".join(f"{x:.4g}" for x in per_Z))


# ============================================================================= Part F
def argmax_A(E_, n, Z, s0_, T, C, n1, m1):
    lo, hi = -120.0, 20.0
    F = lambda la: damage_closed(E_, math.exp(la), n, Z, s0_, T, C, n1, m1)
    gr = (math.sqrt(5) - 1) / 2
    for _ in range(300):
        c, d = hi - gr * (hi - lo), lo + gr * (hi - lo)
        if F(c) > F(d):
            hi = d
        else:
            lo = c
    return math.exp((lo + hi) / 2)


# F9-F12: the master curve of dwell damage and the bound that needs no creep coefficient
def stress_integral(x, q):
    """Integral of s^(q-1) from x to 1."""
    return -math.log(x) if abs(q) < 1e-12 else (1 - x**q) / q


def master_curve(x, n, n1, m1):
    """Lean: masterCurve, as a function of x = sigma_h / sigma0."""
    return ((x**(1 - n) - 1) / (n - 1)) ** (-n1) * stress_integral(x, 1 + m1 - n * n1)


def reference_damage(E_, Z, s0_, T, C, n1, m1):
    """Lean: dwellRefDamage. It contains no creep law."""
    return (Z * s0_ / E_) / smde(C, n1, m1)(Z * s0_ / (E_ * T), s0_)


def damage_quad(E_, A, n, Z, s0_, T, ef, N=40000):
    """Damage per dwell for Norton creep and any ductility law, by quadrature in time."""
    g = damage_rate(ef, norton(A, n))
    ts = [T * (i / N) ** 3 for i in range(N + 1)]
    vs = [g(norton_relax(E_, A, n, Z, s0_, t)) for t in ts]
    return sum((ts[i + 1] - ts[i]) * (vs[i + 1] + vs[i]) / 2 for i in range(N))


e_low = lambda s: min(0.05, 0.02 * max(s, 1e-9) ** (-1.5))      # positive, does not rise with stress


def check_creep_rate_scatter() -> None:
    """F0 to F12: the scatter of the creep rate, the master curve and its bound."""
    print("--- Part F: creep-rate scatter")
    for (n, Z, T, C, n1, m1, A0) in [(8, 2, 3.0, 0.1, 0.3, 0.5, 1.0), (5, 1, 0.05, 0.1, 0.4, 0.0, 2.0)]:
        p = n * (1 - n1) + m1
        U, N = A0 * T, 40000
        us = [U * (i / N) ** 3 for i in range(N + 1)]
        vs = [((s0**(1 - n) + (n - 1) * (E / Z) * u) ** (1 / (1 - n))) ** p for u in us]
        clock = sum((us[i + 1] - us[i]) * (vs[i + 1] + vs[i]) / 2 for i in range(N)) / (C * A0**n1)
        cf = damage_closed(E, A0, n, Z, s0, T, C, n1, m1)
        check("F0", f"clock form of the damage (n={n}, T={T})", abs(clock - cf) < 1e-6 * cf, f"{clock:.6g} vs {cf:.6g}")
    for (n, Z) in [(8, 2), (1.5, 1)]:
        S = lambda u: (s0**(1 - n) + (n - 1) * E / Z * u) ** (-1 / (n - 1))
        solved = dwell(E, lambda t: Z, norton(4.0, n), s0, 0.5, 20000)     # A = 4 by time integration, read on the clock A t
        check("F0a", f"Norton relaxation depends on A and t only through A t (n={n})",
              max(abs(s - S(4.0 * t)) for t, s in solved) < 1e-9
              and all(abs(norton_relax(E, A, n, Z, s0, u / A) / S(u) - 1) < 1e-13 for u in (0.1, 2.0, 1e3) for A in (0.01, 1.0, 300.0)))
    for (n, Z, T, C, n1, m1, A0) in [(8, 2, 3.0, 0.1, 0.3, 0.5, 1.0), (5, 1, 0.05, 0.1, 0.4, 0.0, 2.0),
                                      (10.18, 3, 100.0, 0.1, 0.25, 1.0, 0.7)]:
        D = lambda A: damage_closed(E, A, n, Z, s0, T, C, n1, m1)
        h = 1e-6 * A0
        fd = (D(A0 + h) - D(A0 - h)) / (2 * h)
        sh = norton_relax(E, A0, n, Z, s0, T)
        formula = (T * damage_rate(smde(C, n1, m1), norton(A0, n))(sh) - n1 * D(A0)) / A0
        check("F1", f"dD/dA = (T*rate_end - n1*D)/A, closed form (n={n}, T={T})",
              abs(fd - formula) <= 1e-5 * max(1, abs(formula)), f"fd {fd:.6g} vs formula {formula:.6g}")
        # the same against the definition (quadrature), not the closed form
        Dq = lambda A: damage_def(E, A, n, Z, s0, T, C, n1, m1)
        hq = 1e-3 * A0
        fdq = (Dq(A0 + hq) - Dq(A0 - hq)) / (2 * hq)
        formq = (T * damage_rate(smde(C, n1, m1), norton(A0, n))(sh) - n1 * Dq(A0)) / A0
        check("F1", f"dD/dA formula against quadrature of the definition (n={n}, T={T})",
              abs(fdq - formq) <= 2e-3 * max(abs(formq), abs(Dq(A0)) / A0), f"fd {fdq:.5g} vs formula {formq:.5g}")
    for n1 in [0.0, -0.1]:
        vals = [damage_closed(E, 0.1 * 1.3**k, 8, 2, s0, 10.0, 0.1, n1, 0.5) for k in range(30)]
        check("F2", f"n1 = {n1} <= 0: damage nondecreasing in A", nondecreasing(vals))
    for (n, n1, m1) in [(8, 0.3, 0.5), (6, 0.1, 0.5), (5, 0.95, 0.0)]:   # q < 0, q > 0, q < 0 near the n1 < 1+m1 edge
        q = 1 + m1 - n * n1
        vals = [damage_closed(E, A, n, 2, s0, 1e5, 0.1, n1, m1) for A in [1.0, 1.5, 2.0]]
        check("F3", f"long dwell, n1 = {n1} > 0 (q = {q:+.2f}): larger A gives LESS damage", vals[0] > vals[1] > vals[2],
              ", ".join(f"{v:.5g}" for v in vals))
    for (n, n1, m1) in [(8, 0.3, 0.5), (5, 0.5, 0.0), (10.18, 0.2, 1.0), (6, 0.1, 0.5), (8, 0.1, 0.5)]:
        As = [10**(-6 + 12 * k / 600) for k in range(601)]
        vals = [damage_closed(E, A, n, 2, s0, 1.0, 0.1, n1, m1) for A in As]
        d = [b - a for a, b in zip(vals, vals[1:])]
        changes = sum(1 for a, b in zip(d, d[1:]) if (a > 0) != (b > 0))
        check("F4", f"damage rises then falls in A, one turning point (n={n}, n1={n1}, m1={m1})",
              changes == 1 and d[0] > 0 and d[-1] < 0, f"sign changes of dD/dA: {changes}")

    for (n, n1, m1) in [(8, 0.3, 0.5), (5, 0.5, 0.0), (10.18, 0.2, 1.0), (6, 0.1, 0.5)]:
        xs = []
        for (E_, Z, s0_, T, C) in [(1, 2, 1, 1, 0.1), (3, 5, 2, 7, 1.0), (160e3, 3, 250, 1e4, 0.02), (1, 1, 0.5, 100, 5)]:
            A = argmax_A(E_, n, Z, s0_, T, C, n1, m1)
            xs.append(norton_relax(E_, A, n, Z, s0_, T) / s0_)
        xr = xstar(n, n1, m1)
        check("F5", f"worst-case ratio x* universal (n={n}, n1={n1}, m1={m1})", max(abs(x - xr) for x in xs) < 1e-4,
              f"x* = {xr:.4f}; argmax gives " + ", ".join(f"{x:.4f}" for x in xs))

    for (n, n1, m1, E_, A, Z, s0_, T, C) in [(8, 0.3, 0.5, 1, 1.0, 2, 1, 3.0, 0.1), (5, 0.4, 1.0, 1, 2.0, 1, 1, 0.05, 0.1),
                                             (5, 0.5, 0.0, 3, 0.02, 5, 2, 7.0, 1.0), (10.18, 0.0, 1.0, 1, 0.7, 3, 1, 100.0, 0.1),
                                             (3, 0.9, 0.0, 1, 5.0, 1, 0.5, 2.0, 5.0)]:
        x = norton_relax(E_, A, n, Z, s0_, T) / s0_
        by_time = damage_def(E_, A, n, Z, s0_, T, C, n1, m1)
        by_curve = reference_damage(E_, Z, s0_, T, C, n1, m1) * master_curve(x, n, n1, m1)
        check("F9", f"damage = reference x master curve at x = {x:.3f} (n={n}, n1={n1}, m1={m1})",
              abs(by_time - by_curve) < 2e-6 * by_curve, f"{by_time:.6g} vs {by_curve:.6g}")
    for (n, n1, m1) in [(8, 0.3, 0.5), (5, 0.5, 0.0), (10.18, 0.2, 1.0), (6, 0.1, 0.5), (5, 0.4, 1.0)]:
        q = 1 + m1 - n * n1
        slope = lambda x: x**q * (1 - x**(n - 1)) - n1 * (n - 1) * stress_integral(x, q)
        xr = xstar(n, n1, m1)
        grid = [slope(k / 2000) for k in range(1, 2000)]
        roots = sum(1 for a, b in zip(grid, grid[1:]) if (a > 0) != (b > 0))
        scale = xr**q * (1 - xr**(n - 1))
        check("F10", f"x* solves the stated equation, and nothing else in (0, 1) does (n={n}, n1={n1}, m1={m1})",
              abs(slope(xr)) < 1e-9 * scale and roots == 1, f"x* = {xr:.6f}, sign changes {roots}")
        worst_excess, at_peak = 0.0, 0.0
        for (E_, Z, s0_, T, C) in [(1, 2, 1, 1, 0.1), (3, 5, 2, 7, 1.0), (160e3, 3, 250, 1e4, 0.02)]:
            bound = reference_damage(E_, Z, s0_, T, C, n1, m1) * master_curve(xr, n, n1, m1)
            Astar = Z * s0_**(1 - n) * (xr**(1 - n) - 1) / ((n - 1) * E_ * T)   # relaxes to x* exactly
            for k in range(-40, 41):
                d = damage_closed(E_, Astar * 10 ** (k / 8), n, Z, s0_, T, C, n1, m1)
                worst_excess = max(worst_excess, d / bound - 1)
            at_peak = max(at_peak, abs(damage_closed(E_, Astar, n, Z, s0_, T, C, n1, m1) / bound - 1))
        check("F10", f"no creep coefficient gives more than reference x peak (n={n}, n1={n1}, m1={m1})",
              worst_excess < 1e-9 and at_peak < 1e-9, f"largest excess {worst_excess:.1e}, at the peak {at_peak:.1e}")
    for (n, n1, m1, A, Z, T, C) in [(8, 0.3, 0.5, 1.0, 2, 3.0, 0.1), (5, 0.5, 0.0, 30.0, 1, 2.0, 0.1), (6, 0.1, 0.5, 0.2, 3, 50.0, 0.1)]:
        plain = damage_quad(E, A, n, Z, s0, T, smde(C, n1, m1))
        sT = norton_relax(E, A, n, Z, s0, T)
        # a lower branch high enough to be active in each case, so that the comparison is not idle
        r5 = damage_quad(E, A, n, Z, s0, T, smde_r5(C, n1, m1, 0.2, 0.15, 1.0))
        check("F11", f"R5-form ductility gives no more damage than its transition term alone (n={n}, n1={n1})",
              r5 < plain, f"{r5:.5g} < {plain:.5g}")
        eL, eU = 0.03, 0.08
        shelved = damage_quad(E, A, n, Z, s0, T, smde_shelved(C, n1, m1, eL, eU))
        strain = Z / E * (s0 - sT)
        check("F12", f"constant shelves: damage <= unshelved + strain/upper shelf, and <= strain/lower shelf (n={n}, n1={n1})",
              shelved <= (plain + strain / eU) * (1 + 1e-9) and shelved <= strain / eL * (1 + 1e-9),
              f"{shelved:.5g} <= min({plain + strain / eU:.5g}, {strain / eL:.5g})")

    # F6-F8: a ductility that depends on stress only; creep laws k * f with k increasing
    ks = [0.2, 0.5, 1.0, 2.0, 5.0]
    for name, base in [("Norton n=8", norton(1.0, 8)), ("sinh law", lambda s: math.sinh(4 * s))]:
        for ss in [0.0, 0.5]:
            dm = []
            for k in ks:
                fk = lambda s, k=k: k * base(s)
                tr = floor_dwell(E, 2.0, fk, ss, s0, 3.0, 30000)
                dm.append(integrate(tr, lambda s, fk=fk: fk(s) / e_low(s)))
            check("F8" if ss > 0 else "F7",
                  f"stress-only ductility, {name}, primary stress {ss}: damage nondecreasing in creep-rate factor",
                  nondecreasing(dm), ", ".join(f"{x:.4g}" for x in dm))
    tr1 = floor_dwell(E, 2.0, norton(1.0, 8), 0.5, s0, 3.0, 30000)
    tr2 = floor_dwell(E, 2.0, norton(2.5, 8), 0.5, s0, 3.0, 30000)
    # step k of the fast dwell is time 3k/30000; the slow dwell reaches the same stress at step 2.5 k
    err = max(abs(tr2[k][1] - tr1[int(2.5 * k)][1]) for k in range(0, 12001, 400))
    check("F6", "law x2.5 = the same stress history on a clock 2.5 times faster", err < 1e-6, f"max diff {err:.1e}")


# ============================================================================= Part G
def sh_restart(Z, A, n, m, T, steps=20000):
    """Law F(s, e) = A s^n e^(-m) with primary creep restarted (eps0 = 0, infinite initial
    rate). The variable y = eps^(m+1) removes the singular start."""
    rhs = lambda t, y: (m + 1) * A * max(s0 - E / Z * max(y, 0.0) ** (1 / (m + 1)), 0.0) ** n
    return [(t, max(y, 0.0) ** (1 / (m + 1))) for t, y in rk4(rhs, 0.0, T, steps)]


def step_law_dwell(Z, T=Fraction(1)):
    """Exact (rational arithmetic) solution for the counterexample in StrainHardening.lean:
    E = sigma0 = 1, eps0 = 0; creep rate 1 for stress > 4/5, 1/2 for stress in (0, 4/5], and 0
    once the creep strain reaches 1/2. Ductility max(1, 2*rate). Returns the strain history
    (breakpoints), the damage, and the damage with the stress-only ductility 1/(1 + stress)."""
    t, e, dmg, dmg_so, hist = Fraction(0), Fraction(0), Fraction(0), Fraction(0), [(Fraction(0), Fraction(0))]
    while t < T and e < Fraction(1, 2):
        fast = 1 - e / Z > Fraction(4, 5)
        r = Fraction(1) if fast else Fraction(1, 2)
        target = min(Fraction(1, 2), Fraction(1, 5) * Z) if fast else Fraction(1, 2)
        de = min(target - e, r * (T - t))
        dmg += de / max(Fraction(1), 2 * r)
        # integral of (1 + sigma) d(eps) over this piece, sigma = 1 - eps/Z
        dmg_so += 2 * de - ((e + de) ** 2 - e ** 2) / (2 * Z)
        t, e = t + de / r, e + de
        hist.append((t, e))
    return hist, dmg, dmg_so


def pl_eval(hist, t):
    for (t0, e0), (t1, e1) in zip(hist, hist[1:]):
        if t0 <= t <= t1:
            return e0 + (e1 - e0) * (t - t0) / (t1 - t0)
    return hist[-1][1]


def system(F, Z, ss, T, E_, s0_, steps, eps0=0.0, power=3):
    """Stress and creep strain of a dwell with primary load and strain hardening (Lean:
    IsSHFloorDwell), by RK4 in w with t = T w^power, which resolves a fast start. The start is
    the first-order solution at a very small creep strain when primary creep is restarted."""
    def rhs(w, s, e):
        dt = power * T * w ** (power - 1)
        r = F(s, eps0 + e)
        return -(E_ / Z) * (r - F(ss, eps0 + e)) * dt, r * dt
    e = 1e-7 * s0_ / E_ if eps0 == 0 else 0.0
    w = (e / F(s0_, e) / T) ** (1 / power) if eps0 == 0 else 0.0
    s, h = s0_, (1.0 - w) / steps
    out = [(T * w**power, s, e)]
    for _ in range(steps):
        a1, b1 = rhs(w, s, e)
        a2, b2 = rhs(w + h / 2, s + h / 2 * a1, e + h / 2 * b1)
        a3, b3 = rhs(w + h / 2, s + h / 2 * a2, e + h / 2 * b2)
        a4, b4 = rhs(w + h, s + h * a3, e + h * b3)
        s, e, w = s + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4), e + h / 6 * (b1 + 2 * b2 + 2 * b3 + b4), w + h
        out.append((T * w**power, s, e))
    return out


def damage_over_strain(hist, F, ef, eps0=0.0):
    """Damage as the sum of (strain step) / (ductility at the middle of the step)."""
    total = 0.0
    for (_, sa, ea), (_, sb, eb) in zip(hist, hist[1:]):
        sm, em = (sa + sb) / 2, eps0 + (ea + eb) / 2
        total += (eb - ea) / ef(F(sm, em), sm)
    return total


two_stage = lambda s, e: max(max(s, 0.0) ** 9.9 / e**1.37, 40.0 * max(s, 0.0) ** 8.2)


def check_strain_hardening() -> None:
    """G0 to G12c and F6c: strain hardening, without and with a primary load."""
    print("--- Part G: strain hardening")
    # RCC-MR-type primary creep: strain ~ t^C2 sigma^n1 gives F = A s^(n1/C2) e^(-(1-C2)/C2)
    C2r, n1r = 0.42131, 4.18
    laws = [("carried-in strain 1e-3, m=0.5", None), ("primary restarted, RCC-MR exponents", (n1r / C2r, (1 - C2r) / C2r)),
            ("primary restarted, n=6, m=0.8", (6.0, 0.8))]
    Zs = [1, 2, 4, 8]
    ef_sh = smde_shelved(0.1, 0.3, 0.5, 0.02, 0.15)
    for name, par in laws:
        if par is None:
            A, n, m, eps0 = 1.0, 8.0, 0.5, 1e-3
            tr = [rk4(lambda t, e, Z=Z: A * max(s0 - E * e / Z, 0.0)**n * (eps0 + e)**(-m), 0.0, 5.0, 20000) for Z in Zs]
        else:
            (n, m), A, eps0 = par, 1.0, 0.0
            tr = [sh_restart(Z, A, n, m, 5.0) for Z in Zs]
        check("G0", f"stress stays non-negative ({name})", all(s0 - E * e / Z >= -1e-12 for Z, trj in zip(Zs, tr) for _, e in trj))
        check("G0a", f"and positive ({name})", all(s0 - E * e / Z > 0 for Z, trj in zip(Zs, tr) for _, e in trj))
        check("G1", f"creep strain monotone in Z ({name})", all(below(a, b, 1e-10) for a, b in zip(tr, tr[1:])))
        sig = [[(t, s0 - E * e / Z) for t, e in trj] for Z, trj in zip(Zs, tr)]
        check("G2", f"stress monotone in Z ({name})", all(below(a, b, 1e-10) for a, b in zip(sig, sig[1:])))
        rate = [[(t, A * max(s0 - E * e / Z, 0.0)**n * (eps0 + e)**(-m)) for t, e in trj[1:]] for Z, trj in zip(Zs, tr)]
        check("G3", f"creep rate monotone in Z at every instant after the start ({name})",
              all(a[1] <= b[1] * (1 + 1e-6) for ra, rb in zip(rate, rate[1:]) for a, b in zip(ra, rb)))
        drate = [[(t, r / ef_sh(r, s0 - E * e / Z)) for (t, r), (_, e) in zip(ra, trj[1:])] for Z, ra, trj in zip(Zs, rate, tr)]
        check("G5", f"shelved-SMDE damage rate monotone in Z at every instant ({name})",
              all(a[1] <= b[1] * (1 + 1e-6) for da, db in zip(drate, drate[1:]) for a, b in zip(da, db)))
        # damage per dwell as an integral over creep strain (bounded integrand, no singular start)
        dm = []
        for Z, trj in zip(Zs, tr):
            eT, N = trj[-1][1], 20000
            tot = 0.0
            for i in range(N):
                e = (i + 0.5) * eT / N
                s = s0 - E * e / Z
                tot += (eT / N) / ef_sh(A * s**n * (eps0 + e)**(-m), s)
            dm.append(tot)
        check("G5b", f"shelved-SMDE damage per dwell monotone in Z ({name})", nondecreasing(dm), ", ".join(f"{x:.4g}" for x in dm))
        if eps0 == 0:
            check("G6a", f"and this damage of a power law from the start is finite and monotone in Z ({name})",
                  nondecreasing(dm) and all(d <= trj[-1][1] / 0.02 for d, trj in zip(dm, tr)))
        else:
            # from the time 0.1 on, where the steps are short against the fast start
            by_time = [integrate([(t, (r, s0 - E * e / Z)) for (t, r), (_, e) in zip(ra[399:], trj[400:])], lambda q: e_low(q[1]) * q[0])
                       for Z, ra, trj in zip(Zs, rate, tr)]
            by_strain = [simpson(lambda x, Z=Z: e_low(s0 - E / Z * x), trj[400][1], trj[-1][1]) for Z, trj in zip(Zs, tr)]
            check("G4a", f"damage per unit strain a function of stress: its integral over time = its integral over creep strain ({name})",
                  all(abs(a / b - 1) < 1e-5 for a, b in zip(by_time, by_strain)), ", ".join(f"{a:.6g}/{b:.6g}" for a, b in zip(by_time, by_strain)))
        # G4: stress-only ductility (lower branch e_low), any hardening law
        dm = []
        for Z, trj in zip(Zs, tr):
            eT, N = trj[-1][1], 20000
            dm.append(sum((eT / N) / e_low(s0 - E * (i + 0.5) * eT / N / Z) for i in range(N)))
        check("G4", f"stress-only ductility: damage per dwell monotone in Z ({name})", nondecreasing(dm),
              ", ".join(f"{x:.4g}" for x in dm))

    h1, d1, so1 = step_law_dwell(Fraction(1))
    h2, d2, so2 = step_law_dwell(Fraction(2))
    times = sorted({t for t, _ in h1 + h2} | {Fraction(1)})
    check("G1", "counterexample law: creep strain still monotone in Z", all(pl_eval(h1, t) <= pl_eval(h2, t) for t in times))
    check("G2", "counterexample law: stress still monotone in Z", all(1 - pl_eval(h1, t) <= 1 - pl_eval(h2, t) / 2 for t in times))
    check("G4", "counterexample law, stress-only ductility: damage still monotone in Z", so1 <= so2, f"{so1} <= {so2}")
    check("G7", "counterexample (saturating creep, rate-dependent ductility): LOWER Z gives MORE damage",
          d1 == Fraction(2, 5) and d2 == Fraction(3, 10), f"Z=1: {d1}, Z=2: {d2}")
    _, d3, _ = step_law_dwell(Fraction(10**9))
    check("G7", "and without relaxation the damage is 1/4", d3 == Fraction(1, 4), f"{d3}")

    # G6: laws that are not powers, with a'/a and c'/c non-increasing and a(s) <= s, and a damage rate that is
    # not creep rate over ductility: continuous, rising in both, and at most 1.3 (1 + rate)
    odd = lambda s, e: max(s, 0.0) ** 6 / (1 + max(s, 0.0)) / (math.sqrt(e) * (1 + e))
    per_time = lambda r, s: 0.3 * r + r * s / (1 + r) + s**2 / (1 + s**2)
    for eps0 in (0.0, 1e-2):
        dm = []
        for Z in (1, 2, 4, 8):
            hist = system(odd, Z, 0.0, 5.0, E, s0, 6000, eps0)
            dm.append(sum((b[2] - a[2]) * 0.3 for a, b in zip(hist, hist[1:]))
                      + sum((b[0] - a[0]) * (per_time(r, s) - 0.3 * r) for a, b in zip(hist, hist[1:])
                            for s, e in [((a[1] + b[1]) / 2, eps0 + (a[2] + b[2]) / 2)] for r in [odd(s, e)]))
        check("G6", f"a separable law and a damage rate that are not powers: the damage is finite and monotone in Z (carried-in strain {eps0:g})",
              nondecreasing(dm) and all(d < 1.3 * 5.0 + 1.3 * 8 * s0 for d in dm), ", ".join(f"{x:.4g}" for x in dm))
    separable = lambda s, e: max(s, 0.0) ** 6 / e**0.8
    for ss, eps0 in [(0.5, 0.0), (0.7, 1e-2)]:
        hist = [system(separable, Z, ss, 5.0, E, s0, 6000, eps0) for Z in (1, 2, 4, 8)]
        check("G8", f"primary load {ss} and hardening: creep strain and stress monotone in Z (carried-in strain {eps0:g})",
              all(x[1] <= y[1] + 1e-6 and x[2] <= y[2] + 1e-6 for a, b in zip(hist, hist[1:]) for x, y in zip(a, b)))
        dm = [damage_over_strain(h, separable, lambda r, s: e_low(s), eps0) for h in hist]
        check("G9", f"and with a stress-only ductility the damage is monotone in Z (primary load {ss})", nondecreasing(dm), ", ".join(f"{x:.4g}" for x in dm))
    mixed = lambda s, e: max(max(s, 0.0) ** 9.9 / e**1.37, 40.0 * max(s, 0.0) ** 8.2)
    for ss, eps0 in [(0.4, 0.0), (0.7, 0.0), (0.7, 1e-2)]:
        hist = [system(mixed, Z, ss, 5.0, E, s0, 8000, eps0) for Z in (1, 2, 4, 8)]
        check("G12", f"larger of a primary and a secondary rate, primary load {ss}: creep strain and stress monotone in Z (carried-in {eps0:g})",
              all(x[1] <= y[1] + 1e-6 and x[2] <= y[2] + 1e-6 for a, b in zip(hist, hist[1:]) for x, y in zip(a, b)))
        dm = [damage_over_strain(h, mixed, lambda r, s: e_low(s), eps0) for h in hist]
        check("G12a", f"and with a stress-only ductility the damage is monotone in Z (primary load {ss}, carried-in {eps0:g})", nondecreasing(dm), ", ".join(f"{x:.4g}" for x in dm))
        grid = [10 ** (-6 + 5 * i / 400) for i in range(401)]
        check("G12b", f"that law: rate and excess over the rate at {ss} do not rise with creep strain (six stresses)",
              all(g(a) >= g(b) - 1e-9 * abs(g(a)) for s in (ss, 1.1 * ss, 1.3 * ss, 2 * ss, 3 * ss, 5 * ss)
                  for g in (lambda e: mixed(s, e), lambda e: mixed(s, e) - mixed(ss, e)) for a, b in zip(grid, grid[1:])))
    plain = lambda s, e: math.sinh(3 * s) / (0.1 + math.sqrt(e))
    check("G12c", "sinh(3 s) / (0.1 + sqrt(e)): the rate and its excess over the rate at 0.4 do not rise with creep strain, and the rate rises with stress",
          all(g(a) >= g(b) for s in (0.4, 0.5, 1.0, 2.0) for g in (lambda e: plain(s, e), lambda e: plain(s, e) - plain(0.4, e))
              for a, b in zip(grid, grid[1:])) and all(0 < plain(a, e) < plain(b, e) for e in grid for a, b in [(0.4, 0.5), (0.5, 1.0), (1.0, 2.0)]))
    slow = system(separable, 2, 0.5, 6.0, E, s0, 6000)
    fast = system(lambda s, e: 3 * separable(s, e), 2, 0.5, 2.0, E, s0, 6000)
    check("F6c", "the law x3 with primary load and hardening: stress and strain at t are those of the first law at 3t",
          all(abs(3 * x[0] - y[0]) < 1e-9 and abs(x[1] - y[1]) < 1e-9 and abs(x[2] - y[2]) < 1e-9 for x, y in zip(fast, slow)))
    square = lambda s, e: s * s / e
    clamp = lambda r, s: max(1.0, min(100.0, r))
    d1, d10 = (damage_over_strain(system(square, Z, 1.0, 240.0, 100.0, 201.0, 40000, power=5), square, clamp) for Z in (1, 10))
    check("G10", "rate s^2/e, primary load, ductility = rate clamped to [1, 100]: Z = 1 gives at least 19 and Z = 10 less than 15",
          d1 >= 19 and d10 < 15, f"Z=1: {d1:.3f}, Z=10: {d10:.3f}")
    for T, eps0 in [(0.02, 0.0), (5.0, 0.0), (5.0, 1e-2)]:
        hist = [system(two_stage, Z, 0.0, T, E, s0, 8000, eps0) for Z in (1, 2, 4, 8)]
        # compared from 1/1000 of the dwell on, where the first-order start no longer matters
        rates = [[two_stage(s, eps0 + e) for t, s, e in h if t > 1e-3 * T] for h in hist]
        check("G11", f"larger of a primary and a secondary rate, no primary load: creep rate monotone in Z (T={T}, carried-in {eps0:g})",
              all(x <= y * (1 + 1e-6) for a, b in zip(rates, rates[1:]) for x, y in zip(a[-5000:], b[-5000:])))
        dm = [damage_over_strain(h, two_stage, ef_sh, eps0) for h in hist]
        check("G11a", f"and the damage with a shelved ductility is monotone in Z (T={T}, carried-in {eps0:g})", nondecreasing(dm), ", ".join(f"{x:.4g}" for x in dm))


# ============================================================================= Part H
def smde_constrained(C, n1, m1, c):
    """Lean: smdeConstrained. c is the multiaxial sensitivity times the held mean stress."""
    return lambda rate, s: C * rate**n1 * s**(-m1) * math.exp(-c / s)


def master_curve_constrained(x, n, n1, m1, a):
    """Lean: masterCurveConstrained."""
    q = 1 + m1 - n * n1
    return ((x**(1 - n) - 1) / (n - 1)) ** (-n1) * simpson(lambda s: s**(q - 1) * math.exp(a * (1 / s - 1)), x, 1)


def reference_damage_constrained(E_, Z, s0_, T, C, n1, m1, c):
    """Lean: dwellRefDamageConstrained."""
    return (Z * s0_ / E_) / smde_constrained(C, n1, m1, c)(Z * s0_ / (E_ * T), s0_)


def slope_sign(x, n, n1, m1, a):
    """Sign of the derivative of the damage with respect to A at relaxation ratio x."""
    q = 1 + m1 - n * n1
    return x**q * math.exp(a / x - a) * (1 - x ** (n - 1)) - n1 * (n - 1) * simpson(lambda s: s ** (q - 1) * math.exp(a / s - a), x, 1, 400)


def check_held_mean_stress() -> None:
    """H1 to H4 and H6: a mean stress that does not relax."""
    print("--- Part H: a mean stress that does not relax (constraint)")
    for (n, n1, m1, E_, A, Z, s0_, T, C, c) in [(8, 0.3, 0.5, 1, 1.0, 2, 1, 3.0, 0.1, 0.4), (5, 0.4, 1.0, 1, 2.0, 1, 1, 0.05, 0.1, 1.5),
                                                (5, 0.5, 0.0, 3, 0.02, 5, 2, 7.0, 1.0, 0.6), (8.2, 0.28, 0.0, 1, 0.5, 3, 1, 10.0, 0.1, 0.0),
                                                (6.1, 0.8366, 4.334, 1, 0.3, 1, 1, 2.0, 0.1, 2.6)]:
        by_time = damage_quad(E_, A, n, Z, s0_, T, smde_constrained(C, n1, m1, c))
        p = n * (1 - n1) + m1
        U, N = A * T, 40000
        us = [U * (i / N) ** 3 for i in range(N + 1)]
        S = [(s0_**(1 - n) + (n - 1) * (E_ / Z) * u) ** (1 / (1 - n)) for u in us]
        vs = [sv**p * math.exp(c / sv) for sv in S]
        clock = sum((us[i + 1] - us[i]) * (vs[i + 1] + vs[i]) / 2 for i in range(N)) / (C * A**n1)
        check("H1", f"clock form of the damage with a held mean stress (n={n}, c/s0={c / s0_:g})",
              abs(clock - by_time) < 1e-6 * by_time, f"{clock:.6g} vs {by_time:.6g}")
        x = norton_relax(E_, A, n, Z, s0_, T) / s0_
        by_curve = reference_damage_constrained(E_, Z, s0_, T, C, n1, m1, c) * master_curve_constrained(x, n, n1, m1, c / s0_)
        check("H4", f"damage = reference x constrained master curve at x = {x:.3f} (n={n}, n1={n1}, m1={m1}, a={c / s0_:g})",
              abs(by_time - by_curve) < 2e-6 * by_curve, f"{by_time:.6g} vs {by_curve:.6g}")
    for (n, n1, m1, Z, T, C) in [(8, 0.3, 0.5, 2, 3.0, 0.1), (5, 0.5, 0.0, 1, 2.0, 0.1), (8.2, 0.28, 0.0, 3, 1.0, 0.1), (6.1, 0.8366, 4.334, 1, 1.0, 0.1)]:
        As = [10 ** (k / 4) for k in range(-12, 13)]
        threshold = 1 + m1 - n1
        for c in (threshold * s0, 1.5 * threshold * s0):
            dm = [damage_quad(E, A, n, Z, s0, T, smde_constrained(C, n1, m1, c)) for A in As]
            check("H2", f"c/s0 = {c / s0:.3f} >= 1 + m1 - n1: damage rises with A over six decades (n={n}, n1={n1}, m1={m1})",
                  all(lo < hi for lo, hi in zip(dm, dm[1:])), f"{dm[0]:.3g} ... {dm[-1]:.3g}")
        free = [damage_quad(E, A, n, Z, s0, T, smde_constrained(C, n1, m1, 0.0)) for A in As]
        check("H2", f"and the condition is not idle: without constraint the damage turns (n={n}, n1={n1}, m1={m1})",
              not all(lo < hi for lo, hi in zip(free, free[1:])))
    over = [damage_quad(E, A, 6, 1, s0, 1.0, smde_constrained(0.1, 1.2, 0.0, 10.0)) for A in (1e-5, 1e-4, 1e-3)]
    check("H2", "and n1 < 1 is not idle: with n1 = 1.2 and c/s0 = 10 the damage falls with A at first",
          over[0] > over[1] > over[2], ", ".join(f"{x:.4g}" for x in over))
    for (n, n1, m1, Z, T, C, c) in [(8.2, 0.28, 0.0, 3, 1.0, 0.1, 0.3), (5, 0.5, 0.0, 1, 2.0, 0.1, 0.1), (6.1, 0.8366, 4.334, 1, 1.0, 0.1, 1.0)]:
        reference = reference_damage_constrained(E, Z, s0, T, C, n1, m1, c)
        found, A = [], 1.0
        for M in (10.0, 1e3, 1e5):
            while damage_quad(E, A, n, Z, s0, T, smde_constrained(C, n1, m1, c)) <= M * reference and A < 1e60:
                A *= 10.0
            found.append(A)
        check("H3", f"c/s0 = {c} > 0: some A gives more than 10, 1e3 and 1e5 times the reference damage (n={n}, n1={n1}, m1={m1})",
              all(A < 1e60 for A in found), "A = " + ", ".join(f"{A:.0e}" for A in found))

    for (n, n1, m1) in [(8.2, 0.28, 0.0), (5, 0.5, 0.0), (6.1, 0.8366, 4.334)]:
        grid = [0.05 + 0.945 * k / 300 for k in range(301)]
        lo, hi = 0.0, 1 + m1 - n1
        for _ in range(25):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if min(slope_sign(x, n, n1, m1, mid) for x in grid) >= 0 else (mid, hi)
        said = []
        for E_, Z, s0_, T, C in [(1, 1, 1, 1.0, 0.1), (3, 5, 2, 0.4, 2.0)]:
            A_at = lambda x: Z * s0_ ** (1 - n) * (x ** (1 - n) - 1) / ((n - 1) * E_ * T)
            for a in (0.9 * hi, 1.1 * hi):
                dm = [reference_damage_constrained(E_, Z, s0_, T, C, n1, m1, a * s0_)
                      * master_curve_constrained(norton_relax(E_, A_at(x), n, Z, s0_, T) / s0_, n, n1, m1, a) for x in reversed(grid[::3])]
                said.append(nondecreasing(dm, 1e-10))
        check("H6", f"one critical constraint {hi:.3f}, at most 1 + m1 - n1 = {1 + m1 - n1:.3f}: the damage turns below it and rises above it (n={n})",
              0 < hi <= 1 + m1 - n1 and said == [False, True] * 2)


# ============================================================================= bands, shelves, records
def shelved_sensitivity(history, factor, T, C, n1, m1, eL, eU, N=20000):
    """k dd/dk by a central difference, and T D(end) - n1 (damage between the shelves). `history(u)`
    gives the creep rate and stress on the clock at factor one."""
    ef = smde_shelved(C, n1, m1, eL, eU)

    def damage(k, between=False):
        total = 0.0
        for i in range(N):
            a, b = T * (i / N) ** 3, T * ((i + 1) / N) ** 3
            r, s = history(k * (a + b) / 2)
            if not between or eL < smde(C, n1, m1)(k * r, s) < eU:
                total += (b - a) * k * r / ef(k * r, s)
        return total
    h = 1e-3
    r, s = history(factor * T)
    return ((damage(factor * (1 + h)) - damage(factor * (1 - h))) / (2 * h),
            T * factor * r / ef(factor * r, s) - n1 * damage(factor, True))


def norton_history(A, n, Z):
    return lambda u: (lambda s: (A * s**n, s))(norton_relax(E, A, n, Z, s0, u))


def clocked(hist, F, eps0):
    """Creep rate and stress against time, from a computed dwell with strain hardening."""
    ts = [h[0] for h in hist]

    def at(u):
        i = min(max(bisect.bisect_right(ts, u), 1), len(ts) - 1)
        (ta, sa, ea), (tb, sb, eb) = hist[i - 1], hist[i]
        w = (u - ta) / (tb - ta)
        s, e = sa + w * (sb - sa), max(ea + w * (eb - ea), 1e-9)
        return F(s, eps0 + e), s
    return at


def check_bands_shelves_records() -> None:
    """F6a to F18b, B5, D4a, H5 and R1 to R3: bands of creep laws, shelves, published records."""
    print("--- Bands of creep laws, shelves, published records")
    for (n, n1, m1) in [(8, 0.3, 0.5), (5, 0.5, 0.0), (6, 0.1, 0.5)]:
        xr = xstar(n, n1, m1)
        kappa = master_curve(xr, n, n1, m1)
        check("F9a", f"constant ductility: the master curve is 1 - x (n={n})",
              all(abs(master_curve(x, n, 0.0, 0.0) - (1 - x)) < 1e-12 for x in (0.1, 0.4, 0.9)))
        check("H4a", f"no held mean stress: the constrained master curve is the free one (n={n})",
              all(abs(master_curve_constrained(x, n, n1, m1, 0.0) / master_curve(x, n, n1, m1) - 1) < 1e-8 for x in (0.3, 0.7)))
        for (Z, T, C, eL, eU) in [(2, 3.0, 0.1, 0.03, 0.08), (3, 0.01, 2.0, 0.05, 10.0)]:
            ref = reference_damage(E, Z, s0, T, C, n1, m1)
            lower, second = Z * s0 / (E * eL), kappa * ref + Z * s0 / (E * eU)
            dm = [damage_quad(E, 10.0**k, n, Z, s0, T, smde_shelved(C, n1, m1, eL, eU), 4000) for k in range(-4, 7)]
            check("F13", f"constant shelves: no creep coefficient gives more than the bound (n={n}, T={T})",
                  max(dm) <= min(lower, second) * (1 + 1e-6), f"{max(dm):.4g} <= min({lower:.4g}, {second:.4g})")
            useful = smde(C, n1, m1)(Z * s0 / (E * T), s0) / eL > kappa / (1 - eL / eU)
            check("F14", f"the second term is the smaller one exactly when the ductility condition holds (n={n}, T={T})",
                  (second < lower) == useful, f"{second < lower}")
        # F15: which end of a band is the worst
        Z, T, C = 2, 3.0, 0.1
        Astar = Z * s0**(1 - n) * (xr**(1 - n) - 1) / ((n - 1) * E * T)
        d = lambda A: damage_closed(E, A, n, Z, s0, T, C, n1, m1)
        for lo, hi in [(0.1, 0.9), (0.5, 3.0), (1.2, 9.0)]:
            band = [Astar * lo * (hi / lo) ** (k / 200) for k in range(201)]
            top = max(d(A) for A in band)
            ends = (d(band[-1]) >= top * (1 - 1e-12), d(band[0]) >= top * (1 - 1e-12))
            said = (norton_relax(E, band[-1], n, Z, s0, T) >= xr * s0, norton_relax(E, band[0], n, Z, s0, T) <= xr * s0)
            check("F15", f"band {lo} to {hi} times A*: the end that is worst is the one the ratio x* names (n={n})", ends == said, f"{ends}")
    for (n, n1, m1) in [(8, 1.0, 0.0), (8, 1.0, 2.0), (5, 1.1, 0.8)]:
        dm = [damage_closed(E, 10 ** (k / 4), n, 2, s0, 1.0, 0.1, n1, m1) for k in range(-12, 13)]
        check("F16", f"n1 >= 1 and n(1-n1)+m1 >= 0: damage does not rise with A (n={n}, n1={n1}, m1={m1})", nondecreasing(dm[::-1]))
    fast, slow = (lambda s: math.sinh(4 * max(s, 0.0))), (lambda s: 2.0 * max(s, 0.0) ** 3)     # sinh(4s) >= 2 s^3 on [0, 1]
    t1, t2 = dwell(E, lambda t: 2.0, fast, s0, 3.0), dwell(E, lambda t: 2.0, slow, s0, 3.0)
    check("F16a", "two different laws: the slower one keeps the higher stress and the larger integral of a rising function",
          below(t1, t2) and integrate(t1, lambda s: s**2.5) <= integrate(t2, lambda s: s**2.5))
    for (n, n1, m1, A, C) in [(8, 0.3, 0.5, 0.7, 0.1), (5, 0.5, 0.0, 3.0, 0.2)]:
        n1b = n1 + 0.2
        m1b, Cb = m1 + 0.2 * n, C * A**n1 / A**n1b      # same q, same C A^n1
        pairs = [(damage_def(E, A, n, Z, s, T, C, n1, m1, 4000), damage_def(E, A, n, Z, s, T, Cb, n1b, m1b, 4000))
                 for (Z, s, T) in [(1, 1.0, 1.0), (4, 0.6, 20.0)]]
        check("F17", f"two sets of ductility constants with one q and one C A^n1 give one damage (n={n})",
              all(abs(a / b - 1) < 1e-10 for a, b in pairs))
    trk = floor_dwell(E, 2.0, norton(2.0, 8), 0.5, s0, 3.0, 30000)
    tr1 = floor_dwell(E, 2.0, norton(1.0, 8), 0.5, s0, 6.0, 30000)      # step k is time k/5000 at factor 1, k/10000 at factor 2
    check("F6a", "law x2 with primary load: the stress at t is the stress of the first law at 2t",
          max(abs(a[1] - b[1]) for a, b in zip(trk, tr1)) < 1e-8)
    A2, A1 = sh_restart(2, 2.0, 6.0, 0.8, 1.0), sh_restart(2, 1.0, 6.0, 0.8, 2.0)
    check("F6b", "the same with strain hardening, primary creep restarted", max(abs(a[1] - b[1]) for a, b in zip(A2, A1)) < 1e-8)

    for (n, n1, m1, A, Z, T, C, eL, eU) in [(8, 0.3, 0.5, 1.0, 2, 3.0, 0.1, 0.045, 0.09), (5, 0.5, 0.0, 30.0, 1, 2.0, 0.1, 0.05, 0.3)]:
        slope, stated = shelved_sensitivity(norton_history(A, n, Z), 1.0, T, C, n1, m1, eL, eU)
        check("F18a", f"Norton creep with shelves: A dd/dA = T D(end) - n1 (damage between the shelves) (n={n})",
              abs(slope - stated) < 2e-3 * abs(stated), f"{slope:.5g} vs {stated:.5g}")
    # not idle: with n n1 = m1 and C A^n1 equal to the lower shelf the two one-sided derivatives differ
    flat = lambda A: damage_quad(E, A, 5, 2, s0, 1.0, smde_shelved(0.02, 0.4, 2.0, 0.02, 0.2), 4000)
    left, right = (flat(1.0) - flat(1 - 1e-4)) / 1e-4, (flat(1 + 1e-4) - flat(1.0)) / 1e-4
    check("F18a", "the condition n n1 != m1 is not idle: with the ductility at the edge of a shelf the slope jumps",
          left > right + 0.1 * abs(left), f"{left:.4g} and {right:.4g}")

    for ss, eps0 in [(0.0, 0.0), (0.4, 0.0), (0.4, 1e-2)]:
        hist = system(two_stage, 2, ss, 2.6, E, s0, 20000, eps0)
        slope, stated = shelved_sensitivity(clocked(hist, two_stage, eps0), 1.3, 1.9, 0.1, 0.3, 0.5, 0.03, 0.2)
        check("F18b", f"a dwell with primary and secondary creep: k dd/dk = T D(end) - n1 (damage between the shelves) (primary stress {ss}, carried-in {eps0:g})",
              abs(slope - stated) < 5e-3 * abs(stated), f"{slope:.5g} vs {stated:.5g}")
    # F18 for a creep rate that is infinite at the start: e = 0.1 u^0.4 on the clock, stress falling with it
    primary = lambda u: (0.04 * u ** (-0.6), s0 - E / 2 * 0.1 * u**0.4)
    slope, stated = shelved_sensitivity(primary, 1.3, 2.0, 0.1, 0.3, 0.5, 0.03, 0.06, 60000)
    check("F18", "primary creep, infinite rate at the start: the same derivative", abs(slope - stated) < 5e-3 * abs(stated), f"{slope:.5g} vs {stated:.5g}")

    rough = lambda t: 1.0 + (t > 0.7) * 2.0
    for h in (lambda s: s**8, lambda s: math.exp(3 * s)):
        check("B5", "a rising function integrated over the dwell is at most its value without relaxation",
              integrate(dwell(E, rough, norton(1.0, 8), s0, 2.0), h) <= 2.0 * h(s0))
    tr = floor_dwell(E, 2.0, norton(1.0, 8), 0.6, s0, 3.0, 30000)
    total = E * integrate(tr, norton(1.0, 8)) / (s0 - tr[-1][1])
    check("D4a", "follow-up factor on the whole creep strain = Zs + E f(ss) t / (stress drop)",
          abs(total - (2.0 + E * 0.6**8 * 3.0 / (s0 - tr[-1][1]))) < 1e-5, f"{total:.6g}")

    for (d1_, d2_, d3_) in [(2 / 3, -1 / 3, -1 / 3), (1 / math.sqrt(3), 0.0, -1 / math.sqrt(3))]:
        alpha, beta, g, sh, C, n1, m1 = 2.38, 1.04, 0.4, 0.3, 0.1, 0.3, 0.5
        mises = lambda a, b, c: math.sqrt(((a - b) ** 2 + (b - c) ** 2 + (c - a) ** 2) / 2)
        lam, top, gap = alpha + 1.5 * beta, max(d1_, d2_, d3_), 0.0
        for s in (1.0, 0.7, 0.3):
            p = [s * d + g * s + sh for d in (d1_, d2_, d3_)]
            factor = math.exp(alpha * (1 - max(p) / mises(*p)) + beta * (0.5 - 3 * (sum(p) / 3) / (2 * mises(*p))))
            const = math.exp(alpha * (1 - top - g) + beta * (0.5 - 1.5 * g))
            gap = max(gap, abs(smde(C, n1, m1)(1e-3, s) * factor / smde_constrained(C * const, n1, m1, lam * sh)(1e-3, s) - 1), abs(mises(*p) - s))
        check("H5", "multiaxial factor of the stress state = constant x exp(-(alpha + 3 beta/2) sigma_h / sigma)", gap < 1e-12, f"{gap:.1e}")

    for (B, bt, Z, T, C, n1, m1) in [(0.05, 30.0, 1, 24.0, 0.1, 0.3, 0.5), (0.08, 5.0, 3, 100.0, 2.0, 0.84, 4.3)]:
        st = lambda t: s0 * (1 - B * math.log(1 + bt * t))
        rt = lambda t: Z * s0 / E * B * bt / (1 + bt * t)
        N = 40000
        ts = [T * (i / N) ** 4 for i in range(N + 1)]
        vs = [rt(t) / smde(C, n1, m1)(rt(t), st(t)) for t in ts]
        by_time = sum((b - a) * (u + v) / 2 for a, b, u, v in zip(ts, ts[1:], vs, vs[1:]))
        U = (1 - st(T) / s0) / B
        curve = B ** (1 - n1) * (math.exp(U) - 1) ** (-n1) * simpson(lambda u: math.exp(n1 * u) * (1 - B * u) ** m1, 0, U)
        stated = reference_damage(E, Z, s0, T, C, n1, m1) * curve
        check("R1", f"damage of a logarithmic record = reference damage x function of B' and x (B'={B})",
              abs(by_time / stated - 1) < 1e-5, f"{by_time:.6g} vs {stated:.6g}")
    for (n, T) in [(8, 1.0), (20, 50.0)]:
        y = math.log(1 + (n - 1) * E * 0.3 / 2 * s0 ** (n - 1) * T) / (n - 1)
        x = norton_relax(E, 0.3, n, 2, s0, T) / s0
        check("R2", f"Norton relaxation is exp(-y), between 1 - y and 1 - y + y^2/2 (n={n})",
              abs(x - math.exp(-y)) < 1e-12 and 1 - y <= x <= 1 - y + y * y / 2, f"y = {y:.3f}")
    for (n, A, R) in [(8, 0.3, 0.2), (5, 2.0, 7.0)]:
        pairs = [(R, 1.0, 1.0), (R * A ** (1 / n), (n - 1) / n, 0.0)]
        check("R3", f"rupture time R/stress from two pairs of exponents, both with q = 2 - n (n={n})",
              all(abs(damage_rate(smde(C, n1, m1), norton(A, n))(s) - s / R) < 1e-12 and abs(1 + m1 - n * n1 - (2 - n)) < 1e-12
                  for C, n1, m1 in pairs for s in (0.3, 1.7)))


# ============================================================================= x* table for the review guide
def print_worst_case_table() -> None:
    """The worst-case relaxation ratio x* = sigma_h/sigma0 (statement F5) for some exponents."""
    print("\n--- Table: worst-case relaxation ratio x* = sigma_h/sigma0 (statement F5)")
    print("   n    n1 \\ m1:   0.0     0.5     1.0")
    for n in [5, 8, 10]:
        for n1 in [0.2, 0.4, 0.6]:
            print(f"  {n:3d}   {n1:.1f}       " + "  ".join(f"{xstar(n, n1, m1):.3f}" for m1 in [0.0, 0.5, 1.0]))


CHECKS = (
    check_comparison,
    check_one_dwell,
    check_order_of_dwells,
    check_varying_follow_up,
    check_primary_load,
    check_damage,
    check_creep_rate_scatter,
    check_strain_hardening,
    check_held_mean_stress,
    check_bands_shelves_records,
)
for run in CHECKS:
    run()
print_worst_case_table()

listed = re.findall(r"^#+ ([A-Z]\d+[a-z]?)\b", (Path(__file__).parents[2] / "statements.md").read_text(encoding="utf-8"), re.M)
unchecked = sorted(set(listed) - {sid for sid, _ in RESULTS})
print(f"\n{len(listed)} statements in statements.md, without a check: {', '.join(unchecked) or 'none'}")
if unchecked or not listed:
    raise SystemExit(1)
failed = sorted({sid for sid, ok in RESULTS if not ok})
print(f"\n{sum(ok for _, ok in RESULTS)}/{len(RESULTS)} checks passed" + (f"; FAILED: {', '.join(failed)}" if failed else ""))
if failed:
    raise SystemExit(1)
