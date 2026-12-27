"""Computer algebra for a bar under a dead load P whose metal changes (statement W9 in
`lean/Part8/GrowingMetal.lean`).

Model. The bar may creep at any rate up to y = A x^n at the stress x. The harm is y / delta. The
steady trial has the stress P, the only one that balances the load, and the creep rate r. Its gap is
the largest value of

    f(x) = (P - x) (A x^n - r) + k A x^n / delta,

and the bound on the damage after the time T is T f / k. The energy of the start is zero, because
the bar carries P from the start.

Each step ends in an assertion that an expression simplifies to zero.

Run from numerics/:   uv run python symbolic/steady_state.py
"""

import sympy as sp

A, P, n, k, delta, x, T = sp.symbols("A P n k delta x T", positive=True)
r = sp.symbols("r", real=True)
f = (P - x) * (A * x**n - r) + k * A * x**n / delta


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(expression))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. The trial rate that puts the largest value at the stress that the bar has.
best = sp.solve(sp.diff(f, x).subs(x, P), r)[0]
step("r = A P^n - k n A P^(n-1) / delta", is_zero(best - (A * P**n - k * n * A * P**n / P / delta)))

# 2. There the bound is the damage of the fastest metal itself.
step("T f(P) / k = T A P^n / delta", is_zero(T * f.subs(x, P) / k - T * A * P**n / delta))

# 3. It is a largest value while the extra load is small: k < 2 P delta / (n - 1).
curve = sp.diff(f, x, 2).subs(x, P)
step(
    "f''(P) = -n A P^(n-1) (2 - k (n - 1) / (P delta))",
    is_zero(curve + n * A * P**n / P * (2 - k * (n - 1) / (P * delta))),
)

# 4. For a linear law it is the largest value of all, for every k.
linear = f.subs(n, 1).subs(r, best.subs(n, 1))
gap = linear.subs(x, P) - linear
step("n = 1: f(P) - f(x) = A (x - P)^2", is_zero(gap - A * (x - P) ** 2))

print("all steps hold")
