"""Computer algebra for a bar under a dead load P whose metal changes (`steady_bar` in
`lean/Part8/GrowingMetal.lean`).

Model. At the stress s the metal creeps along the stress, at any rate up to A s^n. The harm is the
rate over delta. The steady trial has the stress P, the only one that balances the load, and does
not creep. Its extra load is k = P delta / n. For a rate y at the stress s the bracket of the gap is

    f = (P - s) y + k y / delta.

Each step ends in an assertion that an expression simplifies to zero.

Run from numerics/:   uv run python symbolic/steady_state.py
"""

import sympy as sp

A, P, n, delta, s, y, T = sp.symbols("A P n delta s y T", positive=True)
k = P * delta / n
bracket = (P - s) * y + k * y / delta


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(expression))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The bracket is linear in the rate, so its largest value is at the fast edge or at no rate.
step("f = y (P + P / n - s)", is_zero(bracket - y * (P + P / n - s)))

# 2. On the fast edge it has one top, at the stress P that the bar has: its slope is positive for
#    s < P and negative for s > P.
edge = bracket.subs(y, A * s**n)
step(
    "d/ds [A s^n (P + P / n - s)] = (n + 1) A s^(n-1) (P - s)",
    is_zero(sp.diff(edge, s) - (n + 1) * A * s ** (n - 1) * (P - s)),
)

# 3. There the bound is the damage of the fastest metal itself.
step("f = k A P^n / delta at s = P", is_zero(edge.subs(s, P) - k * A * P**n / delta))
step("T f / k = T A P^n / delta", is_zero(T * edge.subs(s, P) / k - T * A * P**n / delta))

print("all steps hold")
