"""Numerical sanity checks for the Topic 1 Lean statements (lean/CreepLean/Topic1/*.lean).

Each check is labelled with the ID of the Lean statement it tests (A4, B0, ..., H4).
A check can only find a counterexample; it cannot prove anything. Statements that Lean has
proved need no numerical support. They are checked anyway: a failure would mean the Lean
definitions do not say what this script (and the reader) think they say.

Every numbered statement is proved in Lean. The one result that is not formalised, the
counterexample for a general strain-hardening law, is checked here in exact arithmetic.

This file is deliberately self-contained: it uses only the Python standard library and its own
integrators, and does not import the `creep_numerics` package. A mistake in the package can
then not hide a mistake here, and the other way round. Units are normalised (E = 1,
sigma0 = 1) unless stated.

Run with any Python 3:   python3 numerics/checks/topic1_statements.py
The exit status is non-zero if any check fails.
"""
import math
import random
from fractions import Fraction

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


def nondecreasing(xs, tol=1e-12):
    return all(a <= b + tol * max(1.0, abs(b)) for a, b in zip(xs, xs[1:]))


def below(tr1, tr2, tol=1e-9):
    return all(a[1] <= b[1] + tol for a, b in zip(tr1, tr2))


E, s0 = 1.0, 1.0

# ============================================================================= Part A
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

# ============================================================================= Part B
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
print("--- Part E: SMDE damage per dwell")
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
print("--- Part F: creep-rate scatter")
for (n, Z, T, C, n1, m1, A0) in [(8, 2, 3.0, 0.1, 0.3, 0.5, 1.0), (5, 1, 0.05, 0.1, 0.4, 0.0, 2.0)]:
    p = n * (1 - n1) + m1
    U, N = A0 * T, 40000
    us = [U * (i / N) ** 3 for i in range(N + 1)]
    vs = [((s0**(1 - n) + (n - 1) * (E / Z) * u) ** (1 / (1 - n))) ** p for u in us]
    clock = sum((us[i + 1] - us[i]) * (vs[i + 1] + vs[i]) / 2 for i in range(N)) / (C * A0**n1)
    cf = damage_closed(E, A0, n, Z, s0, T, C, n1, m1)
    check("F0", f"clock form of the damage (n={n}, T={T})", abs(clock - cf) < 1e-6 * cf, f"{clock:.6g} vs {cf:.6g}")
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


for (n, n1, m1) in [(8, 0.3, 0.5), (5, 0.5, 0.0), (10.18, 0.2, 1.0), (6, 0.1, 0.5)]:
    xs = []
    for (E_, Z, s0_, T, C) in [(1, 2, 1, 1, 0.1), (3, 5, 2, 7, 1.0), (160e3, 3, 250, 1e4, 0.02), (1, 1, 0.5, 100, 5)]:
        A = argmax_A(E_, n, Z, s0_, T, C, n1, m1)
        xs.append(norton_relax(E_, A, n, Z, s0_, T) / s0_)
    xr = xstar(n, n1, m1)
    check("F5", f"worst-case ratio x* universal (n={n}, n1={n1}, m1={m1})", max(abs(x - xr) for x in xs) < 1e-4,
          f"x* = {xr:.4f}; argmax gives " + ", ".join(f"{x:.4f}" for x in xs))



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
e_low = lambda s: min(0.05, 0.02 * max(s, 1e-9) ** (-1.5))      # positive, does not rise with stress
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
print("--- Part G: strain hardening")


def sh_restart(Z, A, n, m, T, steps=20000):
    """Law F(s, e) = A s^n e^(-m) with primary creep restarted (eps0 = 0, infinite initial
    rate). The variable y = eps^(m+1) removes the singular start."""
    rhs = lambda t, y: (m + 1) * A * max(s0 - E / Z * max(y, 0.0) ** (1 / (m + 1)), 0.0) ** n
    return [(t, max(y, 0.0) ** (1 / (m + 1))) for t, y in rk4(rhs, 0.0, T, steps)]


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
    # G4: stress-only ductility (lower branch e_low), any hardening law
    dm = []
    for Z, trj in zip(Zs, tr):
        eT, N = trj[-1][1], 20000
        dm.append(sum((eT / N) / e_low(s0 - E * (i + 0.5) * eT / N / Z) for i in range(N)))
    check("G4", f"stress-only ductility: damage per dwell monotone in Z ({name})", nondecreasing(dm),
          ", ".join(f"{x:.4g}" for x in dm))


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


h1, d1, so1 = step_law_dwell(Fraction(1))
h2, d2, so2 = step_law_dwell(Fraction(2))
times = sorted({t for t, _ in h1 + h2} | {Fraction(1)})
check("G1", "counterexample law: creep strain still monotone in Z", all(pl_eval(h1, t) <= pl_eval(h2, t) for t in times))
check("G2", "counterexample law: stress still monotone in Z", all(1 - pl_eval(h1, t) <= 1 - pl_eval(h2, t) / 2 for t in times))
check("G4", "counterexample law, stress-only ductility: damage still monotone in Z", so1 <= so2, f"{so1} <= {so2}")
check("G5", "counterexample (saturating creep, rate-dependent ductility): LOWER Z gives MORE damage",
      d1 == Fraction(2, 5) and d2 == Fraction(3, 10), f"Z=1: {d1}, Z=2: {d2}")

# ============================================================================= Part H
print("--- Part H: a mean stress that does not relax (constraint)")


def smde_constrained(C, n1, m1, c):
    """Lean: smdeConstrained. c is the multiaxial sensitivity times the held mean stress."""
    return lambda rate, s: C * rate**n1 * s**(-m1) * math.exp(-c / s)


def simpson(f, lo, hi, N=20000):
    h = (hi - lo) / N
    return h / 3 * (f(lo) + f(hi) + 4 * sum(f(lo + (2 * i + 1) * h) for i in range(N // 2))
                    + 2 * sum(f(lo + 2 * i * h) for i in range(1, N // 2)))


def master_curve_constrained(x, n, n1, m1, a):
    """Lean: masterCurveConstrained."""
    q = 1 + m1 - n * n1
    return ((x**(1 - n) - 1) / (n - 1)) ** (-n1) * simpson(lambda s: s**(q - 1) * math.exp(a * (1 / s - 1)), x, 1)


def reference_damage_constrained(E_, Z, s0_, T, C, n1, m1, c):
    """Lean: dwellRefDamageConstrained."""
    return (Z * s0_ / E_) / smde_constrained(C, n1, m1, c)(Z * s0_ / (E_ * T), s0_)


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
for (n, n1, m1, Z, T, C, c) in [(8.2, 0.28, 0.0, 3, 1.0, 0.1, 0.3), (5, 0.5, 0.0, 1, 2.0, 0.1, 0.1), (6.1, 0.8366, 4.334, 1, 1.0, 0.1, 1.0)]:
    reference = reference_damage_constrained(E, Z, s0, T, C, n1, m1, c)
    found, A = [], 1.0
    for M in (10.0, 1e3, 1e5):
        while damage_quad(E, A, n, Z, s0, T, smde_constrained(C, n1, m1, c)) <= M * reference and A < 1e60:
            A *= 10.0
        found.append(A)
    check("H3", f"c/s0 = {c} > 0: some A gives more than 10, 1e3 and 1e5 times the reference damage (n={n}, n1={n1}, m1={m1})",
          all(A < 1e60 for A in found), "A = " + ", ".join(f"{A:.0e}" for A in found))

# ============================================================================= x* table for the review guide
print("\n--- Table: worst-case relaxation ratio x* = sigma_h/sigma0 (statement F5)")
print("   n    n1 \\ m1:   0.0     0.5     1.0")
for n in [5, 8, 10]:
    for n1 in [0.2, 0.4, 0.6]:
        print(f"  {n:3d}   {n1:.1f}       " + "  ".join(f"{xstar(n, n1, m1):.3f}" for m1 in [0.0, 0.5, 1.0]))

failed = sorted({sid for sid, ok in RESULTS if not ok})
print(f"\n{sum(ok for _, ok in RESULTS)}/{len(RESULTS)} checks passed" + (f"; FAILED: {', '.join(failed)}" if failed else ""))
if failed:
    raise SystemExit(1)
