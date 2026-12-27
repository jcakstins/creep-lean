"""Symbolic derivations of Part VI. Each block derives a formula that Lean proves or the solver
uses, and stops with an error if the two disagree.

    uv run python symbolic/growth.py
"""

import sympy as sp

sigma, s0, sT, E, Z, T, t, B = sp.symbols("sigma sigma_0 sigma_T E Z T t B", positive=True)
n, q, m, x, a, a0, c, load, r = sp.symbols("n q m x a a_0 c Lambda r", positive=True)
D, eps, s = sp.symbols("D epsilon_f s", positive=True)


def check(name: str, difference: sp.Expr) -> None:
    if sp.simplify(difference) != 0:
        raise AssertionError(f"{name}: {sp.simplify(difference)}")
    print(f"ok  {name}")


# G0: C* put into the growth law separates into the growth function of the depth and the creep power
p, R, R0 = sp.symbols("p R R_0", positive=True)
law = D * (p * R) ** q / eps
check("G0 growth function times load", sp.expand_power_base(law) - D * R**q / eps * p**q)

# G1: along a crack that grows at g(a)·p^q the resistance passed rises at the rate p^q
g, g1, g2 = (sp.Function(name, positive=True) for name in ("g", "g_1", "g_2"))
depth, power_of = sp.Function("a", positive=True)(t), sp.Function("p", positive=True)(t)
passed = sp.Integral(1 / g(x), (x, a0, depth)).diff(t)
check("G1 balance", passed.subs(sp.diff(depth, t), g(depth) * power_of**q) - power_of**q)

# G3: a step of depth costs more growth load by (g2 - g1)/(g1·g2) in the material with the smaller g
check("G3 cost of a step", 1 / g1(x) - 1 / g2(x) - (g2(x) - g1(x)) / (g1(x) * g2(x)))

# G4 and G5: the slope of depth against growth load is g, so its bend has the sign of the slope of g
curve_of = sp.Function("a", positive=True)(load)
bend = sp.diff(g(curve_of), load).subs(sp.diff(curve_of, load), g(curve_of))
check("G4 bend of the curve", bend.doit() - g(curve_of) * sp.diff(g(x), x).subs(x, curve_of).doit())

# G6 and G7: a growth function of at least m passes b at the growth load (b - a0)/m. One that is
# beta·(b - x) gives a depth that tends to b and does not reach it.
b, beta = sp.symbols("b beta", positive=True)
check("G6 load to a depth", sp.integrate(1 / m, (x, a0, b)) - (b - a0) / m)
nearing = b - (b - a0) * sp.exp(-beta * load)
check("G7 depth that nears b", sp.diff(nearing, load) - beta * (b - nearing))
check("G7 starts at the first depth", nearing.subs(load, 0) - a0)

# W2: creep work of a relaxation dwell. The creep strain is (Z/E) times the stress drop.
work = sp.integrate(sigma * Z / E, (sigma, sT, s0))
check("W2 creep work of a dwell", work - Z * (s0**2 - sT**2) / (2 * E))

# W4: growth load of the short-time transient c/t, with q = 1 - 1/k to keep the integral elementary
k = sp.symbols("k", positive=True)
transient = sp.integrate((c / t) ** (1 - 1 / k), (t, 0, T), conds="none")
check("W4 transient", transient - c ** (1 - 1 / k) * T ** (1 / k) * k)

# W8: Norton creep. With stress as the variable, dt = -(Z/E) dσ/(Bσⁿ). `loss` is the last factor of
# the dwell time, (x^(1-n) - 1)/(n - 1).
loss = sp.symbols("G", positive=True)
power = q + 1 - n * (1 - q)
norton = B ** (q - 1) * Z / E * s0**power * (1 - x**power) / power
piece = ((sigma ** (n + 1) * B) ** q * Z / (E * B * sigma**n)).subs(sigma, x * s0) * s0
slope = sp.powsimp(sp.expand_power_base(sp.diff(norton, x) / piece, force=True), force=True)
check("W8 growth load over the stress", slope + 1)
coefficient = Z / (E * T) * loss * s0 ** (1 - n)  # B, from the dwell time
curve = loss ** (q - 1) * (1 - x**power) / power
ratio = norton.subs(B, coefficient) / ((Z * s0**2 / E) ** q * T ** (1 - q) * curve)
check("W8 master curve", sp.expand_log(sp.log(ratio), force=True))
# For power = 0 the last factor is -ln x. A coefficient exists for every x between 0 and 1.
near = sp.symbols("mu", real=True)
check("W8a last factor for mu = 0", sp.limit((1 - x**near) / near, near, 0) + sp.log(x))
relaxed = s0 ** (1 - n) + (n - 1) * E * coefficient / Z * T
at_end = relaxed.subs(loss, (x ** (1 - n) - 1) / (n - 1)) / (x * s0) ** (1 - n)
check("W7a creep coefficient for a ratio", sp.powsimp(sp.expand(at_end), force=True) - 1)

# W7: the curve has one maximum. With u = x^(1-n) - 1 and r = q(n+1)/(n-1) the last factor of the
# curve is an integral over v from 0 to u, up to n - 1. The slope is zero where h(u) = 1 - q, and
# 1/h(u) is the integral over y from 0 to 1 of ((1+u)/(1+uy))^r. It rises with u, and h falls below
# 1 - q because r > q.
uu, v, y, gap = sp.symbols("u v y delta", positive=True)
r7 = q * (n + 1) / (n - 1)
over_v = ((1 + uu) ** (1 - r7) - 1) / (1 - r7)
check("W7 integral over v", sp.diff(over_v, uu) - (1 + uu) ** (-r7))
last = (1 - ((1 + uu) ** (-1 / (n - 1))) ** power) / power
check(
    "W7 last factor as that integral", sp.powsimp(sp.powdenest((n - 1) * last - over_v, force=True))
)
check(
    "W7 the fraction rises with u",
    sp.diff((1 + uu) / (1 + uu * y), uu) - (1 - y) / (1 + uu * y) ** 2,
)
check("W7 r above q", (r7 - q).subs(n, 1 + gap) - 2 * q / gap)
# h(u) = u·(1 + u)^(-r) over that integral I, so 1/h is the integral over y with v = u·y
rr, inner = sp.symbols("r", positive=True), sp.Function("I", positive=True)(uu)
ends = uu * (1 + uu) ** (-rr) / inner
slope = sp.diff(uu ** (q - 1) * inner, uu).subs(sp.diff(inner, uu), (1 + uu) ** (-rr))
check("W7 slope is zero where h is 1 - q", slope - uu ** (q - 2) * inner * (ends - (1 - q)))
closed = ((1 + uu) ** (1 - rr) - 1) / (1 - rr)
w = sp.symbols("w", positive=True)  # 1/(1 + u), which falls from 1 to 0
of_w = (1 - rr) * (1 - w) / (1 - w ** (1 - rr))
check("W7 h in terms of 1/(1 + u)", ends.subs(inner, closed).subs(uu, 1 / w - 1) - of_w)
check("W7 h starts at 1", sp.limit(of_w, w, 1) - 1)
check(
    "W7 h ends at 1 - r for r below 1",
    sp.limit(of_w.subs(rr, 1 / (1 + gap)), w, 0) - gap / (1 + gap),
)
check("W7 h ends at 0 for r above 1", sp.limit(of_w.subs(rr, 1 + gap), w, 0))

# W6: the interpolation R·σ·r·X/(X - 1) with X = x^(n+1) and x = 1 + (R/R0)·E·r·t/σ joins the
# transient R0·σ²/((n+1)·E·t) at short times and the steady R·σ·r at long times
excess = sp.symbols("z", positive=True)  # x - 1
joined = R * sigma * r * (1 + excess) ** (n + 1) / ((1 + excess) ** (n + 1) - 1)
at = excess * R0 * sigma / (R * E * r)  # the time at which x is 1 + z
early = R0 * sigma**2 / ((n + 1) * E * at)
check("W6 transient at short times", sp.limit(joined * excess, excess, 0) - early * excess)
check("W6 steady value at long times", sp.limit(joined, excess, sp.oo) - R * sigma * r)

# W5: the transient with a driving length R0 of its own, and the follow-up term with R
second = R0**q * (s0**2 / ((n + 1) * E)) ** q * T ** (1 - q) / (1 - q)
first = R**q * (Z * s0**2 / (2 * E)) ** q * T ** (1 - q)
scale = (s0**2 / E) ** q * T ** (1 - q)
for name, part, bracket in (
    ("W5 follow-up term", first, (R * Z / 2) ** q),
    ("W5 transient term", second, R0**q / ((1 - q) * (n + 1) ** q)),
):
    check(name, sp.expand_log(sp.log(part / (scale * bracket)), force=True))

# G8: an error by the factor c in the driving length changes the growth rate by c^q
error = (D * (c * R) ** q / eps) / (D * R**q / eps)
check("G8 error in the driving length", sp.expand_power_base(error, force=True) - c**q)

# G9: the growth load of a step in depth is linear in the ductility. G10: with a ductility above the
# bound eps by the amount delta, the resistance of the bound is passed at p^q eps/(eps + delta)
step = 1 / (D * R**q / eps)
check("G9 linear in the ductility", step - eps * R ** (-q) / D)
speed = D * p**q * R**q / (eps + gap)
check("G10 resistance passed", step * speed - p**q * (1 - gap / (eps + gap)))

# Primary creep, strain ~ t^m: the growth load is T^(mq + 1 - q) times this, and the bound of W1 is
# T^(mq + 1 - q), so this is their ratio
primary = m**q / (m * q + 1 - q)
rate = sp.diff(primary * T ** (m * q + 1 - q), T) / (m * T ** (m - 1)) ** q
check("W1 for primary creep", sp.powsimp(sp.expand_power_base(rate), force=True) - 1)

# L1: single shallow crack, written with u = 1 - q
u = sp.symbols("u", positive=True)
grown = (a0**u + u * c * load) ** (1 / u)
check("L1 rate", sp.powdenest(sp.diff(grown, load) / (c * grown ** (1 - u)), force=True) - 1)
check("L1 starts at the first depth", sp.powdenest(grown.subs(load, 0), force=True) - a0)
check("L2 rate", sp.diff(a0 + c * load, load) - c)

# L3 and L4: the layer creeps k times slower than the bulk at the same stress. `shared` is the creep
# rate that both have, and B the coefficient of the bulk.
shared = sp.symbols("e", positive=True)
bulk_stress, layer_stress = (shared / B) ** (1 / n), (shared / (B / k)) ** (1 / n)
layer_power = layer_stress * shared
for name, other, ratio in (
    ("L3 over the bulk", bulk_stress * shared, k ** (1 / n)),
    (
        "L4 over the layer's law at the bulk stress",
        bulk_stress * (B / k) * bulk_stress**n,
        k ** (1 + 1 / n),
    ),
):
    check(name, sp.expand_log(sp.log(layer_power / (other * ratio)), force=True))

# L6: driving length of deep equal cracks: the crack releases the energy of the strip between them
rate_of_energy = sp.integrate((r / B) ** (1 / n), (r, 0, r))
stress = (r / B) ** (1 / n)
check("L6 crowded driving length", rate_of_energy * s / (stress * r) - n / (n + 1) * s)

# L5: creep strain over ductility when the crack reaches depth b, for any driving length R(x). The
# time follows from the balance of G1 at a steady creep power.
cost = sp.Integral(sp.Function("R", positive=True)(x) ** (-q), (x, a0, b))
hours = eps / D * cost / (sigma * r) ** q
check(
    "L5 ductility drops out",
    sp.expand_power_base(r * hours / eps) - r ** (1 - q) / (D * sigma**q) * cost,
)

print("all steps hold")
