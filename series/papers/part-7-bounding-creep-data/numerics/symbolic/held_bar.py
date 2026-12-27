"""Computer algebra for a bar held at a fixed length (statements L in `lean/Part7/HeldBar.lean`).

Model. The bar has the modulus E, the creep strain c since it was held and a delayed elastic strain
x. Its length is fixed at the stress s:

    sigma / E + c + x = s / E.

The delayed strain goes to J times the stress above s_0 with the time constant tau, less a rest q
from before:

    x' = (J (sigma - s_0) - q - x) / tau.

Counted from no stress at all, a part z of it obeys z' = (J sigma - z) / tau, and at the start it is
at most J S, where S is the highest stress that the bar has had.

Each step ends in an assertion that an expression simplifies to zero.

Run from numerics/:   uv run python symbolic/held_bar.py
"""

import sympy as sp

E, tau, J, t, A = sp.symbols("E tau J t A", positive=True)
s, s0, q, sigma, c, x, dc, dx, n = sp.symbols("s s_0 q sigma c x c' x' n", real=True)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The fixed length gives the stress, and its rate is -E times that of the two strains.
held = sp.solve(sp.Eq(sigma / E + c + x, s / E), sigma)[0]
step("sigma = s - E (c + x)", is_zero(held - (s - E * (c + x))))
C, X = sp.Function("C")(t), sp.Function("X")(t)
falls = sp.diff(held.subs({c: C, x: X}), t)
step("sigma' = -E (c' + x')", is_zero(falls + E * (sp.diff(C, t) + sp.diff(X, t))))

# 2. Under a stress that stays at s, from rest at s_0, the delayed strain is a(t) (s - s_0).
a = J * (1 - sp.exp(-t / tau))
most = a * (s - s0)
law = (J * (s - s0) - most) / tau
step("a(t) = J (1 - exp(-t / tau)) solves the law", is_zero(sp.diff(most, t) - law))
step("a'(t) = J / tau exp(-t / tau)", is_zero(sp.diff(a, t) - J / tau * sp.exp(-t / tau)))

# 3. What the delayed strain lacks against that, w = a (s - s_0) - x, is driven by the fall of the
#    stress and by the rest q, both at least 0. So w >= 0. A drive that never falls stays ahead of
#    w, so w' >= 0: the rate of x is at most a' (s - s_0).
w = sp.symbols("w", real=True)
rate_of_x = (J * (sigma - s0) - q - (most - w)) / tau
lack = sp.diff(most, t) - rate_of_x
step("w' = (J (s - sigma) + q - w) / tau", is_zero(lack - (J * (s - sigma) + q - w) / tau))

# 4. What a part can take back. It would fall the fastest under a stress that is at its last value
#    from the start on. From z_0 = J S - q it then goes to J sigma. At the time t it has lost a / J
#    times (z_0 - J sigma), so at most a (S - sigma), because q >= 0.
top, sofar = sp.symbols("S u", real=True)
begun = J * top - q
part = J * sigma + (begun - J * sigma) * sp.exp(-sofar / tau)
step(
    "z = J sigma + (z_0 - J sigma) exp(-u / tau) solves z' = (J sigma - z) / tau",
    is_zero(sp.diff(part, sofar) - (J * sigma - part) / tau),
)
taken = part.subs(sofar, t) - begun
step(
    "z - z_0 = -a (S - sigma) + q (1 - exp(-t / tau))",
    is_zero(taken + a * (top - sigma) - q * (1 - sp.exp(-t / tau))),
)

# 5. If the delayed strain has taken back j (S - sigma), the fixed length gives the stress.
j = sp.symbols("j", nonnegative=True)
left = sp.solve(sp.Eq(sigma, s - E * (c - j * (top - sigma))), sigma)[0]
step(
    "sigma = s - E (c - j (S - s)) / (1 + E j)",
    is_zero(left - (s - E * (c - j * (top - s)) / (1 + E * j))),
)

# 6. The known solution that the program is tested against: Norton creep at the rate A sigma^n.
for power in (3, 5, 8):
    known = (s ** (1 - power) + (power - 1) * A * E * t) ** sp.Rational(1, 1 - power)
    ratio = sp.diff(known, t) / (-E * A * known**power)
    step(f"Norton creep, n = {power}: sigma' = -E A sigma^n", is_zero(sp.powsimp(ratio) - 1))
    step(f"Norton creep, n = {power}: it starts at s", known.subs({t: 0, s: 7}) == 7)

print("all steps hold")
