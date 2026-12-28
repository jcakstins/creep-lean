"""Computer algebra for steady loads and locked-in stresses (statement Q in
`lean/Part7/LockedIn.lean`).

Model. First a wall whose modulus changes through its depth y and that stays plane, under a steady
load. Then one bar of the modulus E, held by a structure that lets its stress fall by E / Z for each
unit of creep strain, with the creep rate A sigma^n.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/locked_in.py
"""

import sympy as sp


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The stress of the wall is that of the load plus one that the creep strain e locks in. The load
#    is steady, so any other balanced stress s differs from the stress by x, which carries no load.
#    The strain x / E + e less that of a plane is steady. So the energy of x changes at the rate
#    - int x de/dt (Q1).
t, y = sp.symbols("t y", nonnegative=True)
g = sp.symbols("g", positive=True)
a, kappa = sp.symbols("a kappa", real=True)
modulus = 1 + g * y
crept = sum(sp.Function(f"e_{i}")(t) * y**i for i in range(3))
steady = sum(c * y**i for i, c in enumerate(sp.symbols("m_0:3", real=True)))


def through_wall(field: sp.Expr) -> sp.Expr:
    return sp.integrate(sp.expand(field), (y, 0, 1))


left = modulus * (a + kappa * y - crept - steady)
answer = sp.solve([through_wall(left), through_wall(y * left)], [a, kappa], dict=True)[0]
x = left.subs(answer)
energy = through_wall(sp.cancel(sp.together(x / modulus)) * x) / 2
step(
    "steady load: d/dt W(sigma - s) = - int (sigma - s) de/dt dV",
    is_zero(sp.together(sp.diff(energy, t) + through_wall(x * sp.diff(crept, t)))),
)

# 2. Without a load s = 0 is balanced. For one bar with the start stress S_0 the creep strain has a
#    closed form, and the work of the stress on it is the energy that the bar and its surroundings
#    have lost (Q2). It does not contain the creep law.
E, Z, A, start = sp.symbols("E Z A S_0", positive=True)
power = sp.symbols("k", positive=True)  # n - 1
whole = Z * start / E
grown = 1 + power * A * start ** (power + 1) * t / whole
creep = whole * (1 - grown ** (-1 / power))
left_over = start * grown ** (-1 / power)
step("its stress is S_0 grown^(-1 / k)", is_zero(start - E / Z * creep - left_over))
rate = A * left_over ** (power + 1)
step(
    "the closed form creeps at the rate A sigma^n, n = k + 1",
    is_zero(sp.expand_log(sp.log(sp.diff(creep, t)) - sp.log(rate), force=True)),
)
relative = sp.symbols("x", positive=True)  # t / t_red, with t_red = S_0 / (E A S_0^n)
normalised = (creep / (start / E)).subs(t, relative * start / (E * A * start ** (power + 1)))
step(
    "c E / S_0 = Z (1 - (1 + k x / Z)^(-1 / k)) with x = t / t_red, without S_0",
    is_zero(sp.powsimp(normalised) - Z * (1 - (1 + power * relative / Z) ** (-1 / power))),
)
now = sp.symbols("sigma", positive=True)
work = sp.integrate(now * Z / E, (now, now, start))
step(
    "work on the creep = Z (S_0^2 - sigma^2) / (2 E), for any creep law",
    is_zero(work - Z * (start**2 - now**2) / (2 * E)),
)

# 3. The creep strain by hand (Q3). Choose any stress S. Below it the creep rate r is at most f.
#    Then S r <= sigma r + S f at every instant. The gap between the two sides is a sum of terms
#    that are not negative, above S and below it.
S, r, f, slack, extra = sp.symbols("S r f u v", nonnegative=True)
gap = now * r + S * f - S * r
above = gap.subs(now, S + slack) - slack * r - S * f
step("sigma = S + u: the gap is u r + S f", is_zero(above))
step(
    "sigma < S and r = f - v: the gap is sigma f + (S - sigma) v",
    is_zero(gap.subs(r, f - extra) - now * f - (S - now) * extra),
)

# 4. A metal that creeps l times faster is at the time t where the first one is at l t (Q4).
speed = sp.symbols("l", positive=True)
step(
    "creep(l A, t) = creep(A, l t)",
    is_zero(creep.subs(A, speed * A) - creep.subs(t, speed * t)),
)

# 5. So the share by which the creep strain of the dwell grows for one per cent faster creep is
#    t c'(t) / c(t). It is 1 at the start of the dwell and falls to 0 as the stress relaxes. With
#    n = 5 and one variable w = 4 A S_0^5 t / whole for the time:
w = sp.symbols("w", positive=True)
relaxed = 1 - (1 + w) ** sp.Rational(-1, 4)
share = sp.simplify(w * sp.diff(relaxed, w) / relaxed)
step(
    "that share goes from 1 to 0",
    sp.limit(share, w, 0) == 1 and sp.limit(share, w, sp.oo) == 0,
)
#    In between it is below 1: with (1 + w)^(1 / 4) = 1 + h every term of 1 - share is positive.
h = sp.symbols("h", positive=True)
rest = sp.fraction(sp.cancel(sp.powdenest((1 - share).subs(w, (1 + h) ** 4 - 1), force=True)))
step(
    "and is below 1 in between",
    all(term > 0 for part in rest for term in sp.Poly(part, h).coeffs()),
)
#    The same bar with any exponent n = k + 1: at the start the share is 1.
of_dwell = sp.log(creep.subs(t, w * whole / (power * A * start ** (power + 1))))
step(
    "for any exponent it is 1 at the start",
    sp.simplify(sp.limit(sp.simplify(w * sp.diff(of_dwell, w)), w, 0)) == 1,
)

print("all steps hold")
