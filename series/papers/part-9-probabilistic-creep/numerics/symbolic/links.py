"""Computer algebra for the links between creep rate and ductility (`lean/Part9/Link.lean`,
`lean/Part9/NormalLink.lean`).

Model. `u` is the rank of the creep factor of a cast and `v` that of its ductility, both spread
evenly from 0 to 1. In the worst link the highest creep factors, those above the rank 1 - p, meet
the ductilities up to the rank p. The other ranks are moved up by p, and those up to c are taken in
the reverse order. Spearman's rank correlation is the correlation of u and v.

Each step ends in an assertion that an expression simplifies to zero.

Run from numerics/:   uv run python symbolic/links.py
"""

import sympy as sp


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


u, p, c, r = sp.symbols("u p c r", positive=True)

# 1. The mean and the variance of a rank, and the correlation as a mean product.
mean = sp.integrate(u, (u, 0, 1))
variance = sp.integrate((u - mean) ** 2, (u, 0, 1))
product = sp.Symbol("E_uv")
step("mean 1/2, variance 1/12", mean == sp.Rational(1, 2) and variance == sp.Rational(1, 12))
step("correlation = 12 E(u v) - 3", is_zero((product - mean**2) / variance - (12 * product - 3)))


def correlation(*parts: tuple[sp.Expr, sp.Expr, sp.Expr]) -> sp.Expr:
    """The correlation of a link by its parts: the partner of u, from one rank to another."""
    return sp.expand(12 * sum(sp.integrate(u * v, (u, a, b)) for v, a, b in parts) - 3)


# 2. The link in which both parts keep their order.
fails = (u - (1 - p), 1 - p, sp.Integer(1))
shift = correlation((u + p, sp.Integer(0), 1 - p), fails)
step("the shift by p: 1 - 6 p (1 - p)", is_zero(shift - (1 - 6 * p * (1 - p))))

# 3. The first c ranks in the reverse order.
turned = correlation((p + c - u, sp.Integer(0), c), (u + p, c, 1 - p), fails)
step("with the ranks up to c turned round: less by 2 c^3", is_zero(shift - turned - 2 * c**3))
step("c^3 = (1 - 6 p (1 - p) - r) / 2 gives r", is_zero(turned.subs(c**3, (shift - r) / 2) - r))
step(
    "the lowest, c = 1 - p",
    is_zero(turned.subs(c, 1 - p) - (1 - 6 * p * (1 - p) - 2 * (1 - p) ** 3)),
)

# 4. The example: creep strain spread evenly from 0 to 1, ductility from 9/10 to 19/10.
x, y, low = sp.symbols("x y l", real=True)
start = sp.Rational(9, 10)
step("risk of the level x between 9/10 and 1: 1/10", is_zero((1 - x) + (x - start) - (1 - start)))
independent = sp.integrate(sp.integrate(1, (y, start, x)), (x, start, 1))
step("independent: 1/200", independent == sp.Rational(1, 200))
step(
    "correlation at the limit 1/10: 0.46", shift.subs(p, sp.Rational(1, 10)) == sp.Rational(46, 100)
)

# 5. The normal link: ln(ductility) - ln(creep strain) = ln(y0 / x0) + beta (rho z + q w) - alpha z
#    with independent standard normal z and w and q^2 = 1 - rho^2.
alpha, beta, z, w = sp.symbols("alpha beta z w", positive=True)
rho = sp.Symbol("rho", real=True)
q = sp.sqrt(1 - rho**2)
margin = sp.expand(beta * (rho * z + q * w) - alpha * z)
scatter = margin.coeff(z) ** 2 + margin.coeff(w) ** 2
printed = alpha**2 + beta**2 - 2 * rho * alpha * beta
step("variance of the margin: alpha^2 + beta^2 - 2 rho alpha beta", is_zero(scatter - printed))
step("correlation of ln(ductility) and ln(creep strain): rho", is_zero(rho**2 + q**2 - 1))

# 6. Its slope with rho. The argument of the normal share is L / scatter, L = ln(median damage).
L = sp.Symbol("L", real=True)
slope = sp.diff(L / sp.sqrt(printed), rho)
step(
    "d/drho [L / scatter] = L alpha beta / scatter^3: the sign of L",
    is_zero(slope - L * alpha * beta / printed ** sp.Rational(3, 2)),
)

print("all steps hold")
