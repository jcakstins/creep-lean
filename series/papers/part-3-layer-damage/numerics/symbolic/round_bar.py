"""Computer algebra for a round test bar with a graded layer (statements T1 to T6 in
`lean/Part3/RoundBar.lean`).

Model. A solid round bar of radius b in tension. Radial, hoop and axial stresses s_r, s_t,
s_z; equilibrium r s_r' = s_t - s_r; no load on the surface. Elastic strain with modulus E
and Poisson's ratio nu; inelastic strain (creep, or plastic strain from loading) with no
change of volume, following the stress deviator. The axial strain is the same at every
radius.

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/round_bar.py
"""

import sympy as sp

r, b, E, lam = sp.symbols("r b E lambda", positive=True)
e, nu, C = sp.symbols("e nu C", real=True)
sz, st, sr, sB, eL, eB = sp.symbols("sigma_z sigma_t sigma_r sigma_B e_L e_B", real=True)


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.expand(expression)) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. T1: no change of volume with one axial strain rate e. The general solution for the
#    radial displacement rate is -e r/2 + C/r, and only C = 0 is finite at the axis.
u = sp.Function("u")
general = sp.dsolve(sp.Eq(u(r).diff(r) + u(r) / r + e, 0), u(r)).rhs
constant = next(iter(general.free_symbols - {r, e}))
step(
    "u' + u/r + e = 0 has the solutions -e r/2 + C/r",
    is_zero(general - (-e * r / 2 + constant / r)),
)
rate = -e * r / 2
step(
    "radial and hoop strain rates are both -e/2",
    is_zero(rate.diff(r) + e / 2) and is_zero(rate / r + e / 2),
)

# 2. T2 and T5: the Levy-Mises rule, rate = lambda * deviator. The rates of T1 give the radial and
#    the hoop stress one value; equilibrium and the free surface then make both zero.
mean = (sr + st + sz) / 3
step(
    "radial rate - hoop rate = lambda (s_r - s_t)",
    is_zero(lam * (sr - mean) - lam * (st - mean) - lam * (sr - st)),
)
sideways = sp.solve([lam * (sr - mean) + e / 2, lam * (st - mean) + e / 2], [sr, st], dict=True)[0]
step(
    "sideways rates of -e/2 give s_r = s_t = s_z - 3 e / (2 lambda)",
    is_zero(sideways[sr] - sideways[st]) and is_zero(sideways[sr] - (sz - 3 * e / (2 * lam))),
)
radial = sp.Function("s_r")
gap = sideways[st] - sideways[sr]
step(
    "equilibrium r s_r' = s_t - s_r with a free surface then gives s_r = 0",
    is_zero(sp.dsolve(sp.Eq(r * radial(r).diff(r), gap), radial(r), ics={radial(b): 0}).rhs),
)
# and the uniaxial state does creep at -1/2 sideways
uniaxial = {sr: 0, st: 0}
step(
    "uniaxial tension: sideways creep rates are -1/2 of the axial rate",
    is_zero((lam * (sr - mean)).subs(uniaxial) + (lam * (sz - mean)).subs(uniaxial) / 2),
)

# 3. T3: what a ductility rule sees of uniaxial tension.
mises = sp.sqrt(((sr - st) ** 2 + (st - sz) ** 2 + (sz - sr) ** 2) / 2)
s = sp.symbols("sigma", positive=True)
state = {sr: 0, st: 0, sz: s}
step("von Mises stress = s", is_zero(mises.subs(state) - s))
step("triaxiality = 1/3", is_zero((mean / mises).subs(state) - sp.Rational(1, 3)))
p, q = sp.symbols("p q", real=True)
exponent = p * (1 - sz / mises) + q * (sp.Rational(1, 2) - 3 * mean / (2 * mises))
step("Spindler's exponent = 0", is_zero(exponent.subs(state)))

# 4. T4: a thin layer on a core in uniaxial tension s_B. The layer has no radial stress and
#    takes the axial and hoop strain of the core.
axial = sp.Eq((sz - nu * st) / E + eL, sB / E + eB)
hoop = sp.Eq((st - nu * sz) / E - eL / 2, -nu * sB / E - eB / 2)
solution = sp.solve((axial, hoop), (sz, st), dict=True)[0]
step(
    "s_t = -(1 - 2 nu)/(2 - nu) (s_z - s_B)",
    is_zero(solution[st] + (1 - 2 * nu) / (2 - nu) * (solution[sz] - sB)),
)
step(
    "s_z - s_B = (1 - nu/2)/(1 - nu^2) E (e_B - e_L)",
    is_zero(solution[sz] - sB - (1 - nu / 2) / (1 - nu**2) * E * (eB - eL)),
)
step("no hoop stress for nu = 1/2", is_zero(solution[st].subs(nu, sp.Rational(1, 2))))
ratio = ((1 - 2 * nu) / (2 - nu)).subs(nu, sp.Rational(3, 10))
step("for nu = 0.3 the ratio is 4/17", ratio == sp.Rational(4, 17))

# 5. What the sideways stresses do to the strain a slice shows: the creep strain of a slice is
#    the common axial strain less its elastic axial strain, and that now has a sideways term.
total, creep = sp.symbols("epsilon epsilon_c", real=True)
elastic_axial = (sz - nu * (sr + st)) / E
bars_in_parallel = total - sz / E
step(
    "creep strain = bars-in-parallel value + nu (s_r + s_t)/E",
    is_zero((total - elastic_axial) - (bars_in_parallel + nu * (sr + st) / E)),
)

print("all steps hold")
