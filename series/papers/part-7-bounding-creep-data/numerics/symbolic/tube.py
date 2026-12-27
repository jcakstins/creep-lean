"""Computer algebra for a long thick tube under internal pressure (statement H in
`lean/Part7/Tube.lean`), from the equations of mechanics to the formula that reduces tube tests.

Model. Radius r from a to b, radial displacement u, principal stresses s_r, s_h (hoop), s_z. Small
strain, no axial strain, no change of volume (elastic strain at Poisson's ratio 1/2, creep strain by
the isotropic flow rule).

Each step ends in an assertion that an expression simplifies to zero; nothing is evaluated in
floating point.

Run from numerics/:   uv run python symbolic/tube.py
"""

import sympy as sp

r, a, b, E, n, p, B = sp.symbols("r a b E n p B", positive=True)
C = sp.symbols("C", real=True)
s_r, s_h, s_z = sp.symbols("s_r s_h s_z", real=True)
rate = sp.symbols("f", positive=True)  # the uniaxial creep rate at the equivalent stress


def is_zero(expression: sp.Expr) -> bool:
    return sp.simplify(sp.powsimp(sp.expand(sp.powdenest(expression, force=True)))) == 0


def step(title: str, holds: bool) -> None:
    print(f"{'ok  ' if holds else 'FAIL'}  {title}")
    if not holds:
        raise SystemExit(1)


# 1. No change of volume and no axial strain: du/dr + u/r = 0, so u = C / r and the hoop strain is
#    C / r^2 (H1). The strain of the tube has one shape and one unknown.
u = sp.Function("u")
solution = sp.dsolve(u(r).diff(r) + u(r) / r, u(r)).rhs
constant = next(iter(solution.free_symbols - {r}))
step("du/dr + u/r = 0 gives u = C / r", is_zero(solution - constant / r))
hoop_strain = C / r**2
step(
    "hoop strain at the bore = (b / a)^2 times that at the outside",
    is_zero(hoop_strain.subs(r, a) - (b / a) ** 2 * hoop_strain.subs(r, b)),
)

# 2. Equilibrium: ds_r/dr = (s_h - s_r) / r, s_r(a) = -p, s_r(b) = 0. Integrated over the wall it
#    says that the integral of (s_h - s_r) / r is p (H2). It is also the principle of virtual work
#    with the strains 1 / r^2 and -1 / r^2 of the one displacement and the weight r dr: for any
#    stresses in equilibrium their work is the change of s_r over the wall.
bent = sp.Function("s_r")(r)
hoop_of = bent + r * sp.diff(bent, r)  # equilibrium
step(
    "the work r (s_h / r^2 - s_r / r^2) is ds_r/dr",
    is_zero(r * (hoop_of / r**2 - bent / r**2) - sp.diff(bent, r)),
)

# 3. The axial stress. Let d = s_z - (s_r + s_h) / 2. Hooke's law at Poisson's ratio 1/2 and the
#    flow rule both give an axial strain in proportion to d (H3). With no axial strain,
#    d / E + e_z = 0 and de_z/dt = g d, so e_z decays from zero and stays zero: d = 0.
half = sp.Rational(1, 2)
d = s_z - (s_r + s_h) / 2
mean = (s_r + s_h + s_z) / 3
step("Hooke: E e_z = d", is_zero(s_z - half * (s_r + s_h) - d))
step("flow rule: 3/2 (s_z - mean) = d", is_zero(sp.Rational(3, 2) * (s_z - mean) - d))

# 4. With s_z halfway, everything depends on s = s_h - s_r (H4).
s = sp.symbols("s", positive=True)
halfway = {s_z: (s_r + s_h) / 2}
von_mises_squared = ((s_r - s_h) ** 2 + (s_h - s_z) ** 2 + (s_z - s_r) ** 2) / 2
step(
    "equivalent stress squared = 3/4 (s_h - s_r)^2",
    is_zero(von_mises_squared.subs(halfway) - sp.Rational(3, 4) * (s_h - s_r) ** 2),
)
elastic = (s_h - half * (s_r + s_z)) / E
step(
    "elastic hoop strain = 3 (s_h - s_r) / (4 E)",
    is_zero(elastic.subs(halfway) - 3 * (s_h - s_r) / (4 * E)),
)
equivalent = sp.sqrt(3) / 2 * s
flow = sp.Rational(3, 2) * rate / equivalent * (s_h - mean).subs(halfway)
step(
    "hoop creep rate = sqrt(3)/2 times the uniaxial rate at the equivalent stress",
    is_zero(flow.subs(s_h, s_r + s) - sp.sqrt(3) / 2 * rate),
)
hoop = sp.symbols("e_h", positive=True)
strain_squared = sp.Rational(2, 3) * (hoop**2 + hoop**2)  # radial strain -e_h, no axial strain
step(
    "equivalent strain = 2 / sqrt(3) times the hoop strain",
    is_zero(sp.sqrt(strain_squared) - 2 / sp.sqrt(3) * hoop),
)

# 5. The steady state for the creep rate B s^n (H6). The hoop creep rate has the shape 1 / r^2, so
#    s falls with r^(-2/n). The pressure fixes its size.
size = sp.symbols("S", positive=True)
shape = size * r ** (-2 / n)
step("(r^(-2/n))^n = 1 / r^2", is_zero((r ** (-2 / n)) ** n - 1 / r**2))
primitive = -n / 2 * size * r ** (-2 / n)
step("d/dr of -n/2 S r^(-2/n) = S r^(-2/n) / r", is_zero(sp.diff(primitive, r) - shape / r))
(found,) = sp.solve(primitive.subs(r, b) - primitive.subs(r, a) - p, size)
step(
    "S = (2 p / n) / (a^(-2/n) - b^(-2/n))",
    is_zero(sp.simplify(found * (a ** (-2 / n) - b ** (-2 / n)) - 2 * p / n)),
)

# 6. The equivalent stress at the bore, with beta = b / a. This is the formula in the NASA reports
#    on tubes (TM X-2346 and the reports it cites).
beta = sp.symbols("beta", positive=True)
bore = (sp.sqrt(3) / 2 * 2 * p / n / (a ** (-2 / n) - b ** (-2 / n)) * a ** (-2 / n)).subs(
    b, beta * a
)
formula = sp.sqrt(3) / n * p * beta ** (2 / n) / (beta ** (2 / n) - 1)
step(
    "bore stress = sqrt(3)/n p beta^(2/n) / (beta^(2/n) - 1)",
    is_zero(sp.simplify(sp.expand_power_base(bore, force=True) / formula - 1)),
)
step(
    "for a thin wall it is sqrt(3)/2 times p r / thickness",
    sp.limit(formula * (beta - 1) / p, beta, 1) == sp.sqrt(3) / 2,
)

# 7. The three stresses in the steady state, which the paper draws. The radial stress follows from
#    equilibrium, the hoop stress from S r^(-2/n), and the axial stress is halfway.
scaled = sp.symbols("x", positive=True)  # b / r
power = scaled ** (2 / n)
whole = beta ** (2 / n) - 1
radial = -p * (power - 1) / whole
hoop_stress = p * (1 - (1 - 2 / n) * power) / whole
step("radial stress at the bore = -p", is_zero(radial.subs(scaled, beta) + p))
step("radial stress outside = 0", is_zero(radial.subs(scaled, 1)))
in_radius = {scaled: b / r}
step(
    "ds_r/dr = (s_h - s_r) / r",
    is_zero(sp.diff(radial.subs(in_radius), r) - ((hoop_stress - radial) / r).subs(in_radius)),
)
step(
    "s_h - s_r at the bore = 2 / sqrt(3) times the bore stress of step 6",
    is_zero((hoop_stress - radial).subs(scaled, beta) - 2 / sp.sqrt(3) * formula),
)
step(
    "s_h - s_r falls with r^(-2/n)",
    is_zero(sp.diff((hoop_stress - radial) / power, scaled)),
)
lame = p / (beta**2 - 1)
step(
    "n = 1 gives Lame's stresses",
    is_zero(hoop_stress.subs(n, 1) - lame * (1 + scaled**2))
    and is_zero(radial.subs(n, 1) - lame * (1 - scaled**2)),
)
step(
    "for n = 2 the hoop stress is the same through the wall",
    sp.diff(hoop_stress.subs(n, 2), scaled) == 0,
)
#    Its slope in r is p (2 / n) (1 - 2 / n) (b / r)^(2 / n) / (r (beta^(2 / n) - 1)), and every
#    factor but 1 - 2 / n is positive. So for n > 2 it rises to the outside, and for n < 2 it falls.
slope = p * 2 / n * (1 - 2 / n) * power.subs(in_radius) / (r * whole)
step(
    "the slope of the hoop stress has the sign of 1 - 2 / n",
    is_zero(sp.diff(hoop_stress.subs(in_radius), r) - slope),
)

# 8. Closed ends (H7). For any radial stress the axial stress halfway, times 2 pi r, is the slope of
#    pi r^2 s_r. Over the wall it adds up to p pi a^2, the pull of the pressure on the ends.
any_radial = sp.Function("s_r")(r)
any_hoop = any_radial + r * sp.diff(any_radial, r)  # equilibrium
step(
    "(s_r + s_h) / 2 * 2 pi r = d/dr of pi r^2 s_r",
    is_zero((any_radial + any_hoop) * sp.pi * r - sp.diff(sp.pi * r**2 * any_radial, r)),
)

print("all steps hold")
