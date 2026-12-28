"""Computer algebra for the casts (`lean/Part9/Casts.lean`, `lean/Part9/Population.lean`).

Model. The casts are independent and their scores have one distribution without steps. The rank of
a score is the share of all casts below it, and the ranks are spread evenly from 0 to 1. So each
probability is an integral over ranks. Then the limits of the theorems are attained.

Each step ends in an assertion that an expression simplifies to zero.

Run from numerics/:   uv run python symbolic/casts.py
"""

import sympy as sp


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


u, e = sp.symbols("u epsilon", positive=True)
m, i, j = sp.symbols("m i j", integer=True, nonnegative=True)
p, n = sp.symbols("p n", integer=True, positive=True)

# 1. The new cast has the rank u. All m tested ones are below it with the chance u^m.
step(
    "next cast above the highest: int u^m = 1/(m + 1)",
    is_zero(sp.integrate(u**m, (u, 0, 1)) - 1 / (m + 1)),
)

# 2. Exactly i of the tested ones are above it with the chance C(m, i) u^(m - i) (1 - u)^i. Its
#    integral is 1/(m + 1) for every i, so k + 1 of these terms make (k + 1)/(m + 1).
beta = sp.binomial(m, i) * sp.gamma(m - i + 1) * sp.gamma(i + 1) / sp.gamma(m + 2)
step("exactly i above: 1/(m + 1), for every i", sp.gammasimp(beta.rewrite(sp.gamma) * (m + 1)) == 1)
for tested in range(1, 8):
    for place in range(tested):
        chance = sum(
            sp.binomial(tested, a) * u ** (tested - a) * (1 - u) ** a for a in range(place + 1)
        )
        assert sp.integrate(sp.expand(chance), (u, 0, 1)) == sp.Rational(place + 1, tested + 1)
step("next cast above the score at place k: (k + 1)/(m + 1), for up to 7 casts", True)

# 3. The highest of p new casts has the density p u^(p - 1). It is above m tested ones with u^m.
several = sp.integrate(p * u ** (p - 1 + m), (u, 0, 1), conds="none")
step("a cast of p above the highest: p/(m + p)", is_zero(several - p / (m + p)))

# 4. More than the share e of all casts is above the highest score if all m ranks are below 1 - e.
highest = sp.integrate(p * u ** (p - 1), (u, 0, 1 - e), conds="none")
step(
    "confidence: the highest of p ranks is below 1 - e with (1 - e)^p",
    is_zero(highest - (1 - e) ** p),
)
step(
    "59 casts: 0.95^59 < 0.05 <= 0.95^58",
    sp.Rational(95, 100) ** 59 < sp.Rational(5, 100) <= sp.Rational(95, 100) ** 58,
)

# 5. A population of n levels, each with the share 1/n. The new cast is above all m tested ones with
#    the chance sum_j j^m / n^(m + 1), j = 0 ... n - 1, which is at least 1/(m + 1) - 1/n.
for tested in range(1, 9):
    total = sp.summation(j**tested, (j, 0, n - 1)) / n ** (tested + 1)
    rest = sp.expand(sp.simplify(total - sp.Rational(1, tested + 1) + 1 / n) * n ** (tested + 1))
    lowest = sp.Poly(rest.subs(n, n + 1), n)
    assert all(c >= 0 for c in lowest.all_coeffs())
    assert sp.limit(total, n, sp.oo) == sp.Rational(1, tested + 1)
step("n levels: at least 1/(m + 1) - 1/n, and 1/(m + 1) in the limit, for up to 8 casts", True)

print("all steps hold")
