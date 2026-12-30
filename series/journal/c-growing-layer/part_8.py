"""What the article takes from the technical paper on the growing layer (cakstins2026h): numbers,
three tables and five drawings.

The graphs of Figures 2, 3c and 5 are drawn again from the stored results with dashes and markers,
so that they can be read without colour. Figures 3a and b are new. They come from `section`,
which follows the straight section of the article for any ratio of the moduli. So do the numbers
for creep rates that are higher by a factor. runs.json has more solutions for the wall and the tube,
which runs.py makes.
"""

from __future__ import annotations

import json
from pathlib import Path
from statistics import NormalDist

import numpy as np
from articlekit import pipe_table
from matplotlib.colors import to_rgba
from matplotlib.figure import Figure
from paperkit import Context, sig
from paperkit.drawing import AMBER, BLUE, CUT, GREEN, GREY, INK, SMALL, figure, graph_axes, write
from scipy.integrate import solve_ivp

import figures as drawings
import schematic
import tables as paper_tables
from facts import (
    BEFORE,
    BENDS,
    FORMED,
    LIFE,
    LOADING,
    STRAIGHT,
    UNDER,
    Facts,
    facts,
    redistribution_time,
    thousands,
    whole,
)
from part2.carburised_316h import LAYER_MODULUS_RANGE, SPECIMEN_STRESS
from part7 import carburised as c
from part8.layer import Course, hours_of
from part8.thin import STIFFER
from part8.wall import Strip

OWN = json.loads(Path(__file__).with_name("runs.json").read_text("utf-8"))
SHARE = c.LAYER / 3.0  # of the wall of 3 mm
TENSIONS = (80.0, 100.0, 120.0)  # MPa
MODULI = (LAYER_MODULUS_RANGE[0], c.LAYER_MODULUS, LAYER_MODULUS_RANGE[1])

# The looks of the graphs, one for each sequence. Dashes tell them apart without colour.
FORMED_LOOK = dict(color=BLUE, linestyle="-", linewidth=1.6)
BEFORE_LOOK = dict(color=AMBER, linestyle="--", linewidth=1.6)
TOTAL_LOOK = dict(color=GREEN, linestyle="-.", linewidth=1.4)
REFERENCE_LOOK = dict(color=GREY, linestyle=":", linewidth=1.3)
OPEN = dict(markerfacecolor="white", markeredgewidth=1.1)
MODULUS_LOOKS = (
    dict(color=INK, linestyle=":", linewidth=1.4),
    dict(color=INK, linestyle="-", linewidth=1.6),
    dict(color=INK, linestyle="--", linewidth=1.4),
)

EQUATIONS = {
    "eq:rate": r"\dot{\varepsilon} = \frac{\dot{\sigma}}{E(t)} + \dot{c} \qquad \text{(rate form)}",
    "eq:total": r"\varepsilon = \frac{\sigma}{E(t)} + c \qquad \text{(total form)}",
    "eq:formation": r"\varepsilon = \frac{\sigma}{E(t)} + c + \varepsilon_\mathrm{form}, "
    r"\qquad \dot{\varepsilon}_\mathrm{form} = \frac{\dot{E}}{E^2}\,\sigma",
    "eq:section": r"(1 - \phi)\sigma_B + \phi\sigma_L = P, \qquad "
    r"\frac{\dot{\sigma}_B}{E_B} + r_B = \dot{\varepsilon} = \frac{\dot{\sigma}_L}{E_L} + r_L",
    "eq:layer-stress": r"\dot{\sigma}_L = \frac{r_B - r_L}{K}, \qquad "
    r"K = \frac{1}{E_L} + \frac{\phi}{(1 - \phi)E_B}",
    "eq:left": r"\sigma_\mathrm{res} = -\frac{(1 - \phi)(E_L - E_B)}{\phi E_L + (1 - \phi)E_B}\,P",
    "eq:damage": r"D(t) = \int_0^t \frac{q_L}{\delta_L}\, dt",
    "eq:stress-range": r"P \leq \sigma_L \leq s",
    "eq:lag": r"\frac{\sigma_L - P}{E_L(t)} \leq (\varepsilon - \varepsilon_0) - c_L \leq "
    r"\frac{s - P}{E_L(0)} - \frac{s - \sigma_L}{E_L(t)}",
    "eq:strains": r"c_L \leq \varepsilon - \varepsilon_0 \leq t\, f_B(P)",
    "eq:simplified": r"D(t) \leq \frac{\varepsilon - \varepsilon_0}{\delta_{\min}} \leq "
    r"\frac{t\, f_B(P)}{\delta_{\min}}",
    "eq:excess": r"\sigma_L \leq \sigma'_L, \qquad c'_L - c_L \leq "
    r"s \left( \frac{1}{E_B} - \frac{1}{E_L} \right)",
    "eq:face": r"c_\mathrm{face} \leq \varepsilon - \varepsilon_0 \leq t\, f_0(P)",
    "eq:thin": r"\frac{dy}{dx} = \frac{E_L}{E_B} \left( 1 - \frac{y^n}{s_c} \right), \qquad "
    r"\frac{c_L}{P/E_B} = x - \frac{E_B}{E_L} ( y - y(0) )",
    "eq:redistribution": r"x = \frac{t}{t_\mathrm{red}}, \qquad "
    r"t_\mathrm{red} = \frac{P}{E_B\, f_B(P)}",
}
NEW = {
    "over_wall_low": "the homogeneous assessment over the stored damage of the wall",
    "over_wall_high": "the homogeneous assessment over the stored damage of the wall",
    "over_tube": "the homogeneous assessment over the stored damage of the tube",
    "tube_simple": "the stored creep strain of the uncarburised tube over the minimum ductility",
    "total_low": "total form over rate form, from the stored damage of the wall and the tube",
    "total_high": "total form over rate form, from the stored damage of the wall and the tube",
    "bend_over_100": "the largest damage found over the homogeneous assessment, both stored",
    "bend_over_120": "the largest damage found over the homogeneous assessment, both stored",
    "before_over_low": "the same for the pre-carburised layer, least of the wall and the tube",
    "before_over_high": "the same for the pre-carburised layer, most of the wall and the tube",
    "slowest": "the factor of the creep rates times its scatter, both of the technical paper",
    "modulus_low": "Cakstins (2020), Table 4.9, from the package of the paper on two materials",
    "modulus_high": "Cakstins (2020), Table 4.9, from the package of the paper on two materials",
    "specimen_stress": "Cakstins (2020), Section 2.2.4, from the same package",
    **dict.fromkeys(("limit_low", "limit", "limit_high"), "the ratio of the moduli to the power n"),
    **dict.fromkeys(
        ("at_once", "at_once_5", "at_once_10", "margin", "margin_5", "margin_10"),
        "`factors` at 120 MPa, with creep rates multiplied by 1, 5 and 10",
    ),
    "ratio_before": "`section` without the condition that the layer forms under load",
    "ratio_gap": "`section` with a strain of 1e-4 between layer and bulk after loading",
    "ratio_before_gap": "`section` with a strain of 1e-4 between layer and bulk after loading",
    "residual_500": "the solver of the technical paper for twice the time",
    "residual_800": "the solver of the technical paper for 3.2 times the time",
    "gap": "from the moduli and the share of the layer",
    **dict.fromkeys(
        ("signal", "signal_low", "signal_high"),
        "from the modulus, the share of the layer and the yield stress of the bulk",
    ),
    **dict.fromkeys(("share_low", "share_high"), "`left_share` for the ends of the range"),
    **dict.fromkeys(
        ("uncertainty", "uncertainty_low", "uncertainty_high"),
        "`uncertainty` of the signal for one bar",
    ),
    **dict.fromkeys(("bars_needed", "bars_most", "bars_least"), "`bars_for` 20 MPa"),
    **{
        f"{support}_{end}_{limit}": "the two damages of the wall for this modulus, in runs.json"
        for support in ("straight", "bends")
        for end in ("low", "high")
        for limit in ("from", "to")
    },
    **dict.fromkeys(("all_low", "all_high"), "the least and the most of these"),
    "straight_80": "the two stored damages of the straight wall at 80 MPa",
    "bends_80": "the two stored damages of the wall that is free to bend at 80 MPa",
    "over_239_low": "the pre-carburised straight wall over the assessment, in runs.json",
    "over_239_high": "the pre-carburised straight wall over the assessment, in runs.json",
    "over_239_tube": "the pre-carburised layer of the tube over the assessment, in runs.json",
    **dict.fromkeys(("tubes_low", "tubes_high"), "the two damages of the tube, in runs.json"),
    "modulus_at_s": "the modulus for which the initial stress of the layer is its steady stress",
    "lead": "`three_fibres`",
    "front_100": "the damage for a wider front, in runs.json",
    "front_250": "the damage for a wider front, in runs.json",
}


def section(
    modulus: float,
    crept: np.ndarray,
    *,
    before: bool,
    slower: float = c.LAYER_SLOWER,
    gap: float = 0,
) -> tuple[np.ndarray, np.ndarray]:
    """The stress of the layer over P and its creep strain over P / E_B, for a straight section
    under the steady tension P. `crept` are the creep strains of the section without a layer in the
    same unit. The fully formed layer has this modulus in MPa and creeps slower than the bulk by the
    factor `slower`. It is there `before` the load, or it forms at once after the load has come.
    `gap` is the strain, in the same unit, by which the bulk expands more than the layer directly
    after loading."""
    ratio = modulus / c.BULK_MODULUS
    compliance = 1 / ratio + SHARE / (1 - SHARE)
    start = (ratio / (SHARE * ratio + 1 - SHARE) if before else 1.0) + gap / compliance

    def rates(_crept: float, now: np.ndarray) -> list[float]:
        bulk = ((1 - SHARE * now[0]) / (1 - SHARE)) ** c.EXPONENT
        layer = now[0] ** c.EXPONENT / slower
        return [(bulk - layer) / compliance, layer]

    done = solve_ivp(rates, (0, crept[-1]), [start, 0.0], "LSODA", crept, rtol=1e-10, atol=1e-13)
    return done.y[0], done.y[1]


def factors(modulus: float, crept: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """The damage of the layer that is there before the load, and the homogeneous assessment, over
    the damage of the layer that forms at once under load."""
    formed = section(modulus, crept, before=False)[1]
    return section(modulus, crept, before=True)[1] / formed, crept / formed


def reached(tension: float, faster: float = 1.0) -> float:
    """The creep strain of the section without a layer after 250 000 h, over its elastic strain, if
    it creeps faster by this factor."""
    return faster * LIFE / redistribution_time(tension)


def at(modulus: float, tension: float, faster: float = 1.0) -> tuple[float, float]:
    """`factors` after 250 000 h. All creep rates are multiplied by `faster`."""
    sequence, margin = factors(modulus, np.array([reached(tension, faster)]))
    return float(sequence[0]), float(margin[0])


def without_redistribution(modulus: float) -> float:
    """The first of the `factors` as long as no stress has redistributed."""
    ratio = modulus / c.BULK_MODULUS
    return (ratio / (SHARE * ratio + 1 - SHARE)) ** c.EXPONENT


def without_a_condition(*, before: bool, slower: float, gap: float) -> str:
    """The creep strain of the layer over that of the section without a layer after 250 000 h at
    each mean stress, for a section that breaks a condition. `gap` is a strain."""
    ratios = []
    for tension in TENSIONS:
        x = reached(tension)
        apart = gap * c.BULK_MODULUS / tension
        crept = section(c.LAYER_MODULUS, np.array([x]), before=before, slower=slower, gap=apart)[1]
        ratios.append(sig(float(crept[0]) / x, 2))
    return "{}, {} and {}".format(*ratios)


def residual(hours: float) -> float:
    """The stress of the surface of the straight wall at 120 MPa in MPa, if the load is removed
    after these hours and the layer has formed under load in 20 000 h."""
    strip = Strip(Course(FORMED), 120.0)
    question = strip.question(hours_of(strip.course, hours), strip.face())
    path = question.forward()
    unloaded = path.stress[-1] - question.bodies[-1].loaded(question.loads[-1])
    return float(c.STRESS * unloaded[0, 0])


def uncertainty(signal: float, bars: int) -> float:
    """The greatest standard uncertainty of one measurement in MPa with which a difference of this
    size between the means of two sets of `bars` is found at the 5 % level, two-sided, with a
    probability of 90 %. The errors are normally distributed with a known standard deviation."""
    normal = NormalDist()
    return signal / (normal.inv_cdf(0.975) + normal.inv_cdf(0.90)) / np.sqrt(2 / bars)


def bars_for(signal: float, error: float) -> int:
    """How many bars of each kind find this signal with this standard uncertainty in MPa."""
    return next(n for n in range(1, 999) if uncertainty(signal, n) >= error)


def left_share(modulus: float) -> float:
    """The residual compression over the applied tension if the bulk has not crept, Eq. (15)."""
    stiff = SHARE * modulus + (1 - SHARE) * c.BULK_MODULUS
    return (1 - SHARE) * (modulus - c.BULK_MODULUS) / stiff


def modulus_at_steady_stress() -> float:
    """The modulus in MPa for which a pre-carburised layer in a straight section starts at the
    stress s of its steady state. A stiffer layer starts above s."""
    strength = c.LAYER_SLOWER ** (1 / c.EXPONENT)
    steady = strength / (1 - SHARE + SHARE * strength)  # over P
    return steady * (1 - SHARE) * c.BULK_MODULUS / (1 - steady * SHARE)


def three_fibres() -> float:
    """By how much the inelastic strain of the surface exceeds the strain that the section has
    gained, over P / E, in a section that breaks one condition of Theorem 5: the modulus of the
    surface is five times that of the rest directly after loading. The core creeps at a rate in
    proportion to its stress up to P, with a tenth of that slope above. The two outer fibres creep
    at 0, 0.35 and 1 times this rate for the times 3, 9 and 4, so that none is slower than the
    surface. Units: P, the common modulus and the creep rate of the core at P."""
    shares, moduli = np.array([0.01, 0.34, 0.65]), np.array([5.0, 1.0, 1.0])

    def law(stress: np.ndarray) -> np.ndarray:
        return np.minimum(stress, 1 + 0.1 * (stress - 1))

    state = np.array([1.0, 1.0, 1.0, 0.0, 0.0])  # the stresses, the surface's creep, the strain
    for length, part in ((3.0, 0.0), (9.0, 0.35), (4.0, 1.0)):
        slower = np.array([part, part, 1.0])

        def change(_t: float, now: np.ndarray, slower: np.ndarray = slower) -> np.ndarray:
            rate = slower * law(now[:3])
            strain = (shares * moduli) @ rate / (shares @ moduli)
            return np.concatenate([moduli * (strain - rate), [rate[0], strain]])

        run = solve_ivp(change, (0, length), state, "LSODA", rtol=1e-10, atol=1e-12)
        assert run.y[:3].min() > 0, "all fibres stay in tension"
        state = run.y[:, -1]
    return float(state[3] - state[4])


def wall_ratios(modulus: float, straight: bool) -> list[float]:
    """The damage of the pre-carburised wall over that of the wall whose layer forms under load in
    20 000 h, at each mean stress."""
    rows = [r for r in OWN["walls"] if (r["modulus"], r["straight"]) == (modulus, straight)]
    assert [row["tension"] for row in rows] == list(TENSIONS)
    return [row["pre-carburised"] / row["formed under load"] for row in rows]


def simplified(f: Facts, tension: float) -> float:
    """The creep strain of the uncarburised wall over the minimum ductility of the layer."""
    return f.wall(tension, STRAIGHT)["plain"]["damage with the least ductility"]


def simplified_tube(f: Facts) -> float:
    """The same for the flank of the tube, whose uncarburised solution is stored."""
    plain = f.tube["properties"]["nothing"]
    strain = plain["creep strain, %"] / 100
    assert np.isclose(plain["damage"], strain / c.BULK_DUCTILITY), "the bulk's own damage"
    return strain / c.LAYER_DUCTILITY


def tube_crept(f: Facts) -> float:
    """The creep strain of the tube without a layer at the flank, over the elastic strain that
    belongs to its stress after pressurisation."""
    crept = f.tube["properties"]["nothing"]["creep strain, %"] / 100
    return crept / (f.tube_flank_stress / c.BULK_MODULUS)


def found(f: Facts, tension: float, support: str, formed: float) -> dict:
    """The row of the search over uncertain creep rates."""
    return next(
        row
        for row in f.results["known course"]
        if (row["tension"], row["support"], row["formed"]) == (tension, support, formed)
    )


def fastest(f: Facts, tension: float) -> float:
    """The homogeneous assessment with the upper limit of the creep rate of the bulk."""
    rows = [row for row in f.results["any course"] if row["tension"] == tension]
    values = {row["plain and fast, least ductility"] for row in rows}
    assert len(values) == 1, "a wall without a layer does not bend, so the support is irrelevant"
    return values.pop()


def numbers(paper: Context) -> dict[str, str]:
    """Every number that the draft and the checklist print, by the name it has there."""
    f = facts(paper)
    walls = f.results["walls"]
    formed = [f.face(row["tension"], row["support"], FORMED)["damage"] for row in walls]
    over_wall = [
        simplified(f, row["tension"]) / damage for row, damage in zip(walls, formed, strict=True)
    ]
    total = [
        row["total form"]["damage"] / damage for row, damage in zip(walls, formed, strict=True)
    ]
    tube_formed, tube_before = f.tube_course(FORMED), f.tube_course(0.0)
    total.append(f.tube_total["damage"] / tube_formed["damage"])
    one = f.results["one property at a time"]
    straight = f.wall(120.0, STRAIGHT)
    difference = 1 / c.BULK_MODULUS - 1 / c.LAYER_MODULUS
    bars = f.results["bars above yield"]
    share = f.results["layer"]["share of the wall"]
    stiff = share * c.LAYER_MODULUS + (1 - share) * c.BULK_MODULUS
    dwells = {(row["formed"], row["dwells"]): row["damage"] for row in f.results["dwells"]}
    early = next(r for r in f.results["dwells"] if (r["formed"], r["dwells"]) == (FORMED, 10))
    fine = f.results["fineness"]
    for formed_in in (0.0, FORMED):
        change = dwells[formed_in, 10] / dwells[formed_in, 1] - 1
        assert abs(change) < 1e-4, "the text says that ten dwells change less than 0.01 %"
    assert all(
        f.face(row["tension"], row["support"], 0.0)["damage"] < simplified(f, row["tension"])
        for row in walls
    ), "the text says that the homogeneous assessment also covers the pre-carburised walls"
    assert tube_before["damage"] < simplified_tube(f), "and the tube"
    assert all(row["total form"]["damage"] < simplified(f, row["tension"]) for row in walls), (
        "the text says that the homogeneous assessment also covers the total form"
    )
    assert f.tube_total["damage"] < simplified_tube(f), "and that of the tube"
    bend = {
        p: 100 * (found(f, p, BENDS, FORMED)["worst material found"] / fastest(f, p) - 1)
        for p in (100.0, 120.0)
    }
    assert np.isclose(
        section(c.LAYER_MODULUS, np.array([reached(120.0)]), before=True)[1][0]
        * (120.0 / c.BULK_MODULUS / c.LAYER_DUCTILITY),
        f.face(120.0, STRAIGHT, 0.0)["damage"],
    ), "the section is the straight wall that is carburised before it is loaded"
    before_over = [
        100 * (row["worst material found"] / fastest(f, row["tension"]) - 1)
        for row in f.results["known course"]
        if not row["formed"]
    ]
    before_over.append(
        100 * (f.tube_bound(0.0)["worst material found"] / OWN["upper"]["simplified"] - 1)
    )
    assert len(before_over) == 5 and min(before_over) > 0, "exceeded in all five cases"
    for row in OWN["walls"]:
        support = STRAIGHT if row["straight"] else BENDS
        if row["modulus"] == c.LAYER_MODULUS:
            for name, formed_in in (("pre-carburised", 0.0), ("formed under load", FORMED)):
                stored = f.face(row["tension"], support, formed_in)["damage"]
                assert np.isclose(row[name], stored), "runs.py has the wall of the paper"
        assert row["formed under load"] < simplified(f, row["tension"]), "the text says so"
    walls_of = {
        (modulus, straight): wall_ratios(modulus, straight)
        for modulus in MODULI
        for straight in (True, False)
    }
    low, high = MODULI[0], MODULI[-1]
    stiffest = {
        straight: [
            row["pre-carburised"] / simplified(f, row["tension"])
            for row in OWN["walls"]
            if row["modulus"] == high and row["straight"] == straight
        ]
        for straight in (True, False)
    }
    assert min(stiffest[True]) > 1 > max(stiffest[False]), "the text says so of 239 GPa"
    of_tube = {(row["modulus"], row["formed"]): row["damage"] for row in OWN["tubes"]}
    tubes = [of_tube[modulus, 0.0] / of_tube[modulus, FORMED] for modulus in (low, high)]
    assert tubes[0] < f.tube_times_less < tubes[1], "these are the ends of the range"
    assert max(of_tube[low, 0.0], of_tube[high, FORMED]) < simplified_tube(f)
    assert of_tube[high, 0.0] > simplified_tube(f), "the text says so of 239 GPa"
    once = {faster: at(c.LAYER_MODULUS, 120.0, faster) for faster in (1.0, 5.0, 10.0)}
    assert np.isclose(share, SHARE)
    signals = [c.BULK_YIELD * left_share(modulus) for modulus in MODULI]
    fronts = {row["front"]: row["damage"] for row in OWN["fronts"]}
    assert np.isclose(fronts[0.05], tube_formed["damage"], rtol=1e-4), "the run of the paper"
    lowered = {width: 100 * (1 - damage / fronts[0.05]) for width, damage in fronts.items()}
    assert lowered[0.1] > 0 and lowered[0.25] > 0, "the text says that a wider front lowers it"
    upper = OWN["upper"]["simplified"]
    assert f.tube_bound(FORMED)["worst material found"] < upper, "the text says so of the tube"
    assert f.tube_bound(0.0)["worst material found"] > upper, "and this of the other sequence"
    return {
        "wall_low": sig(min(f.all_times_less), 2),
        "wall_high": sig(max(f.all_times_less), 2),
        "tube_less": sig(f.tube_times_less, 2),
        "initial_ratio": sig(f.apart_at_first, 2),
        "steady": f"{f.results['thin layer']['steady stress']:.2f}",
        "difference": f"{1e6 * difference:.2f}",
        "x_80": sig(f.wall(80.0, STRAIGHT)["plain"]["over the elastic strain"], 2),
        "x_120": sig(straight["plain"]["over the elastic strain"], 2),
        "t_red": thousands(float(sig(redistribution_time(120.0), 2))),
        "t_red_tube": thousands(float(sig(redistribution_time(f.tube_flank_stress), 2))),
        "spread": sig(100 * f.spread_of_courses, 2),
        "over_wall_low": sig(min(over_wall), 2),
        "over_wall_high": sig(max(over_wall), 2),
        "simple_120": sig(simplified(f, 120.0), 2),
        "over_tube": sig(simplified_tube(f) / tube_formed["damage"], 2),
        "tube_simple": sig(simplified_tube(f), 2),
        "total_low": sig(min(total), 2),
        "total_high": sig(max(total), 2),
        "total_120": sig(straight["total form"]["damage"], 2),
        "before_120": sig(f.face(120.0, STRAIGHT, 0.0)["damage"], 2),
        "formed_120": sig(f.face(120.0, STRAIGHT, FORMED)["damage"], 2),
        "plain_120": sig(one["nothing"][UNDER]["damage"], 2),
        "modulus_factor": sig(
            one["modulus"][BEFORE]["damage"] / one["nothing"][BEFORE]["damage"], 2
        ),
        "rate_factor": sig(one["nothing"][UNDER]["damage"] / one["creep rate"][UNDER]["damage"], 2),
        "ductility_factor": sig(
            one["ductility"][UNDER]["damage"] / one["nothing"][UNDER]["damage"], 2
        ),
        "tube_before": sig(tube_before["damage"], 2),
        "tube_formed": sig(tube_formed["damage"], 2),
        "tube_2000": sig(f.tube_course(2000.0)["damage"], 2),
        "tube_100000": sig(f.tube_course(100000.0)["damage"], 2),
        "flank_before": whole(tube_before["stress"][tube_before["hours"].index(LOADING)]),
        "flank": whole(f.tube_flank_stress),
        "pressure_before": sig(f.tube_pressure(0.0)["damage"], 2),
        "pressure_formed": sig(f.tube_pressure(FORMED)["damage"], 2),
        "worst_120": sig(found(f, 120.0, STRAIGHT, FORMED)["worst material found"], 2),
        "bend_over_100": sig(bend[100.0], 1),
        "bend_over_120": sig(bend[120.0], 2),
        "before_over_low": whole(min(before_over)),
        "before_over_high": whole(max(before_over)),
        "tube_bound_formed": sig(f.tube_bound(FORMED)["bound"], 2),
        "tube_bound_before": sig(f.tube_bound(0.0)["bound"], 2),
        "slowest": whole(c.LAYER_SLOWER * c.OPEN),
        "modulus_low": whole(MODULI[0] / 1e3),
        "modulus_high": whole(MODULI[-1] / 1e3),
        "specimen_stress": whole(SPECIMEN_STRESS),
        "limit_low": sig(without_redistribution(MODULI[0]), 2),
        "limit": sig(without_redistribution(c.LAYER_MODULUS), 2),
        "limit_high": sig(without_redistribution(MODULI[-1]), 2),
        "at_once": sig(once[1.0][0], 2),
        "at_once_5": sig(once[5.0][0], 2),
        "at_once_10": sig(once[10.0][0], 2),
        "margin": sig(once[1.0][1], 2),
        "margin_5": sig(once[5.0][1], 2),
        "margin_10": sig(once[10.0][1], 2),
        "ratio_before": without_a_condition(before=True, slower=1.0, gap=0.0),
        "ratio_gap": without_a_condition(before=False, slower=3.0, gap=1e-4),
        "ratio_before_gap": without_a_condition(before=True, slower=c.LAYER_SLOWER, gap=1e-4),
        "residual_500": sig(residual(500000.0), 2),
        "residual_800": sig(residual(800000.0), 2),
        "gap": whole((c.LAYER_MODULUS / stiff - 1) * 120.0),
        "signal_low": whole(signals[0]),
        "signal": whole(signals[1]),
        "signal_high": whole(signals[2]),
        "share_low": f"{left_share(low):.2f}",
        "share_high": f"{left_share(high):.2f}",
        "uncertainty_low": sig(uncertainty(signals[0], 1), 2),
        "uncertainty": sig(uncertainty(signals[1], 1), 2),
        "uncertainty_high": sig(uncertainty(signals[2], 1), 2),
        "bars_most": str(bars_for(signals[0], 20.0)),
        "bars_needed": str(bars_for(signals[1], 20.0)),
        "bars_least": str(bars_for(signals[2], 20.0)),
        "straight_low_from": sig(min(walls_of[low, True]), 2),
        "straight_low_to": sig(max(walls_of[low, True]), 2),
        "straight_high_from": sig(min(walls_of[high, True]), 2),
        "straight_high_to": sig(max(walls_of[high, True]), 2),
        "bends_low_from": sig(min(walls_of[low, False]), 2),
        "bends_low_to": sig(max(walls_of[low, False]), 2),
        "bends_high_from": sig(min(walls_of[high, False]), 2),
        "bends_high_to": sig(max(walls_of[high, False]), 2),
        "all_low": sig(min(min(ratios) for ratios in walls_of.values()), 2),
        "all_high": sig(max(max(ratios) for ratios in walls_of.values()), 2),
        "straight_80": sig(walls_of[c.LAYER_MODULUS, True][0], 2),
        "bends_80": sig(walls_of[c.LAYER_MODULUS, False][0], 2),
        "over_239_low": sig(min(stiffest[True]), 2),
        "over_239_high": sig(max(stiffest[True]), 2),
        "over_239_tube": sig(of_tube[high, 0.0] / simplified_tube(f), 2),
        "tubes_low": sig(tubes[0], 2),
        "tubes_high": sig(tubes[1], 2),
        "modulus_at_s": whole(modulus_at_steady_stress() / 1e3),
        "lead": sig(three_fibres(), 2),
        "front_100": sig(lowered[0.1], 1),
        "front_250": sig(lowered[0.25], 2),
        "bound_straight": sig(f.results["any course"][2]["bound"], 2),
        "bound_bend": sig(f.results["any course"][3]["bound"], 2),
        "residual_120": whole(f.face(120.0, STRAIGHT, FORMED)["stress of the face without load"]),
        "residual_early": whole(early["load off"][0]),
        "residual_total": whole(straight["total form"]["stress of the face without load"]),
        "residual_formula": whole(-(1 - share) * (c.LAYER_MODULUS - c.BULK_MODULUS) / stiff * 120),
        "residual_share": f"{(1 - share) * (c.LAYER_MODULUS - c.BULK_MODULUS) / stiff:.2f}",
        "increment_wall": f"{c.LAYER_MODULUS / stiff:.2f}",
        "increment_thin": f"{STIFFER:.2f}",
        "swelling": sig(f.swelling, 1),
        "fine_slices": sig(100 * abs(fine["slices"] / fine["usual"] - 1), 1),
        "fine_steps": sig(100 * abs(fine["steps"] / fine["usual"] - 1), 1),
        "fine_tube": sig(100 * abs(f.tube["steps"]["damage"] / tube_formed["damage"] - 1), 1),
        "cube_total": whole(f.results["held cube"]["as it stands"][-1]),
        "cube_rate": whole(f.results["held cube"]["with the formation strain"][-1]),
        "bar_layer": whole(bars[0]["stress of the layer at the start"]),
        "bar_bulk": whole(bars[0]["stress of the metal at the start"]),
        "bar_most": f"{max(row['creeps more by, %'] for row in bars):.2f}",
        "bar_least": f"{min(row['creeps more by, %'] for row in bars):.2f}",
    }


def damage_table(f: Facts) -> str:
    """The wall and the tube in one table: the homogeneous assessment and the three solutions."""
    rows = []
    for row in f.results["walls"]:
        support = "straight" if row["support"] == STRAIGHT else "free to bend"
        rows.append(
            (
                f"Wall, {row['tension']:.0f} MPa, {support}",
                sig(row["plain"]["over the elastic strain"], 2),
                sig(simplified(f, row["tension"]), 2),
                sig(f.face(row["tension"], row["support"], 0.0)["damage"], 2),
                sig(f.face(row["tension"], row["support"], FORMED)["damage"], 2),
                sig(row["total form"]["damage"], 2),
            )
        )
    rows.append(
        (
            "Tube, flank",
            sig(tube_crept(f), 2),
            sig(simplified_tube(f), 2),
            sig(f.tube_course(0.0)["damage"], 2),
            sig(f.tube_course(FORMED)["damage"], 2),
            sig(f.tube_total["damage"], 2),
        )
    )
    heads = ["Component", "$x$", "Homogeneous assessment", "Pre-carburised layer"]
    heads += ["Layer formed under load", "Layer formed under load, total form"]
    return pipe_table(heads, rows, (30, 9, 15, 15, 15, 16))


def uncertain_table(f: Facts) -> str:
    """The largest damage that the search over uncertain creep rates found, beside the simplified
    assessment with the upper limit of the creep rate of the bulk."""
    rows = [
        (
            f"Wall, {tension:.0f} MPa, {'straight' if support == STRAIGHT else 'free to bend'}",
            fastest(f, tension),
            found(f, tension, support, FORMED),
            found(f, tension, support, 0.0),
        )
        for tension in (100.0, 120.0)
        for support in (STRAIGHT, BENDS)
    ]
    upper = OWN["upper"]["simplified"]
    rows.append(("Tube, flank", upper, f.tube_bound(FORMED), f.tube_bound(0.0)))
    heads = ["Component", "Homogeneous assessment, upper limit of the creep rate"]
    heads += ["Formed under load, reference creep rates", "Formed under load, largest found"]
    heads += ["Pre-carburised, largest found"]
    cells = [
        (
            name,
            sig(simple, 2),
            sig(formed["middle run"], 2),
            sig(formed["worst material found"], 2),
            sig(before["worst material found"], 2),
        )
        for name, simple, formed, before in rows
    ]
    return pipe_table(heads, cells, (26, 21, 19, 17, 17))


def tables(paper: Context) -> dict[str, str]:
    f = facts(paper)
    made = paper_tables.properties()
    return {
        "properties": pipe_table(
            made.columns, made.rows, (32, 12, 12, 34), {"@eq:rate": "Section 2.2"}
        ),
        "damage": damage_table(f),
        "uncertain": uncertain_table(f),
    }


def thin_layer(f: Facts) -> Figure:
    """The thin layer without units: its stress and its creep strain."""
    r = f.results["thin layer"]
    crept = np.array(r["creep without a layer"])
    fig, (stress, strain) = figure(0.46, (1.0, 1.0))
    graph_axes(stress, "(a) Stress of the layer", "$x$", r"$\sigma_L / P$")
    graph_axes(strain, "(b) Creep strain of the layer", "$x$", r"$c_L / c_{\mathrm{plain}}$")
    for name, look in ((BEFORE, BEFORE_LOOK), (UNDER, FORMED_LOOK)):
        stress.plot(crept, r[f"stress, {name}"], **look)
        strain.plot(crept, np.divide(r[name], crept), **look)
    for ax in (stress, strain):
        ax.set_xscale("log")
        ax.set_xlim(0.01, 30)
        drawings._ticks(ax.xaxis, (0.01, 0.1, 1, 10))
    stress.axhline(r["steady stress"], **REFERENCE_LOOK)
    write(stress, 0.012, r["steady stress"] + 0.018, "steady state, $s/P$", ha="left")
    stress.set_ylim(0.98, 1.42)
    write(stress, 0.012, STIFFER - 0.032, "pre-carburised", ha="left")
    write(stress, 0.33, 1.12, "formed under load", ha="left")
    strain.set_ylim(0, 1.08)
    write(strain, 0.012, 0.90, "pre-carburised", ha="left")
    write(strain, 0.75, 0.40, "formed under load", ha="left")
    places = [f.wall(p, STRAIGHT)["plain"]["over the elastic strain"] for p in (100.0, 120.0)]
    x = [value for at in places for value in (at, at, np.nan)]
    strain.plot(x, [0, 0.26, np.nan] * 2, **REFERENCE_LOOK)
    for at, name in zip(places, ("100 MPa", "120 MPa"), strict=True):
        write(strain, at, 0.30, name, fontsize=7)
    return fig


def wall(f: Facts) -> tuple[Figure, list]:
    """The factors against the accumulated creep for three moduli of the layer, with the wall and
    the tube among them, and the damage by the time of forming."""
    fig, (sequence, margin) = figure(0.80, (1.0, 1.0))
    grid = fig.add_gridspec(2, 2, height_ratios=(1.0, 1.0))
    sequence.set_subplotspec(grid[0, 0])
    margin.set_subplotspec(grid[0, 1])
    by_time, words = fig.add_subplot(grid[1, 0]), fig.add_subplot(grid[1, 1])
    graph_axes(sequence, "(a) Pre-carburised / formed under load", "$x$", "ratio of the damage")
    graph_axes(margin, "(b) Homogeneous / formed under load", "$x$", "ratio of the damage")
    rows = [("panel", "curve", "x", "y")]
    crept = np.geomspace(1e-3, 3, 200)
    lines = []
    for modulus, look in zip(MODULI, MODULUS_LOOKS, strict=True):
        name = f"$E_L$ = {modulus / 1e3:.0f} GPa"
        both = factors(modulus, crept)
        for panel, ax, ratio in zip("ab", (sequence, margin), both, strict=True):
            (drawn,) = ax.plot(crept, ratio, label=name, **look)
            rows += [
                (panel, f"{modulus / 1e3:.0f} GPa", f"{x:.6g}", f"{y:.6g}")
                for x, y in zip(crept, ratio, strict=True)
            ]
        lines.append(drawn)
    points = [
        ("wall, straight", "o", BLUE, *_wall_factors(f, STRAIGHT)),
        ("wall, free to bend", "s", BLUE, *_wall_factors(f, BENDS)),
        ("tube, flank", "D", AMBER, *_tube_factors(f)),
    ]
    marks = []
    for name, marker, color, x, first, second in points:
        look = dict(color=color, linestyle="none", markersize=5, label=name, marker=marker)
        for panel, ax, ratio in zip("ab", (sequence, margin), (first, second), strict=True):
            (drawn,) = ax.plot(x, ratio, **look)
            rows += [(panel, name, f"{a:.6g}", f"{b:.6g}") for a, b in zip(x, ratio, strict=True)]
        marks.append(drawn)
    for ax in (sequence, margin):
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(1e-3, 3)
        drawings._ticks(ax.xaxis, (0.001, 0.01, 0.1, 1))
    sequence.set_ylim(1, 60)
    drawings._ticks(sequence.yaxis, (1, 2, 5, 10, 20, 50))
    margin.set_ylim(1, 30)
    drawings._ticks(margin.yaxis, (1, 2, 5, 10, 20))
    for tension in TENSIONS:
        write(sequence, reached(tension), 1.35, f"{tension:.0f} MPa", fontsize=SMALL - 0.5)

    load, unit = 120.0, redistribution_time(120.0)
    end = LIFE / unit
    graph_axes(by_time, "(c) Damage, wall at 120 MPa", drawings.FORMATION_TIME, "$D$")
    held = []
    for support, marker, style, upturned in ((STRAIGHT, "o", "-", "^"), (BENDS, "s", "--", "v")):
        row = f.wall(load, support)
        made = [course for course in row["courses"] if course["formed"]]
        name = "straight" if support == STRAIGHT else "free to bend"
        series = (
            (
                "formed under load",
                [course["formed"] / unit for course in made],
                [course["damage"] for course in made],
                dict(marker=marker, color=BLUE, linewidth=1.3, linestyle=style, markersize=5),
            ),
            (
                "pre-carburised",
                [-0.05 * end],
                [row["courses"][0]["damage"]],
                dict(marker=marker, color=AMBER, linestyle="none", markersize=5.5) | OPEN,
            ),
            (
                "total form",
                [FORMED / unit],
                [row["total form"]["damage"]],
                dict(marker=upturned, color=GREEN, linestyle="none", markersize=6) | OPEN,
            ),
        )
        for kind, x, y, look in series:
            held += by_time.plot(x, y, label=f"{kind}, {name}", **look)
            rows += [
                ("c", f"{kind}, {name}", "" if a < 0 else f"{a:.6g}", f"{b:.6g}")
                for a, b in zip(x, y, strict=True)
            ]
    plain = simplified(f, load)
    held.append(by_time.axhline(plain, label="homogeneous assessment", **REFERENCE_LOOK))
    rows.append(("c", "homogeneous assessment", "", f"{plain:.6g}"))
    by_time.set_yscale("log")
    by_time.set_ylim(8e-4, 2.6e-2)
    by_time.set_xlim(-0.11 * end, 1.04 * end)
    drawings._ticks(by_time.xaxis, (0, 0.05, 0.1, 0.15))
    drawings._ticks(by_time.yaxis, (0.001, 0.003, 0.01))
    words.set_axis_off()
    style = dict(fontsize=SMALL, frameon=False, handlelength=2.6)
    margin.legend(handles=lines + marks, loc="lower left", borderaxespad=0.2, **style)
    words.legend(handles=held, title="Symbols in (c)", loc="center left", **style)
    return fig, rows


def _wall_factors(f: Facts, support: str) -> tuple[list, list, list]:
    """Where the wall stands in Figures 3a and b: x and the two factors at each mean stress."""
    x = [f.wall(p, support)["plain"]["over the elastic strain"] for p in TENSIONS]
    formed = [f.face(p, support, FORMED)["damage"] for p in TENSIONS]
    before = [f.face(p, support, 0.0)["damage"] for p in TENSIONS]
    return (
        x,
        np.divide(before, formed).tolist(),
        np.divide([simplified(f, p) for p in TENSIONS], formed).tolist(),
    )


def _tube_factors(f: Facts) -> tuple[list, list, list]:
    """The same for the flank of the tube."""
    formed = f.tube_course(FORMED)["damage"]
    before = f.tube_course(0.0)["damage"]
    return [tube_crept(f)], [before / formed], [simplified_tube(f) / formed]


def tube_section() -> Figure:
    """The section across the tube, with a darker layer."""
    fig = drawings.tube_section()
    for ax in fig.axes:
        for faces in ax.collections:
            fills = faces.get_facecolor()
            light = np.all(np.isclose(fills, to_rgba(schematic.LAYER)), axis=1)
            assert light.any(), "the elements of the layer"
            faces.set_facecolor(np.where(light[:, None], to_rgba(BLUE), to_rgba(CUT)))
    return fig


def tube(f: Facts) -> tuple[Figure, list]:
    """The flank of the tube through its life, for each formation time of the layer."""
    fig, (stress, damage) = figure(0.50, (1.0, 1.1))
    load = f.tube_flank_stress
    unit = redistribution_time(load)
    end = LIFE / unit
    relative = r"$\sigma / \sigma_{\mathrm{fl}}$"
    graph_axes(stress, "(a) Stress of the layer", drawings.RELATIVE_TIME, relative)
    graph_axes(damage, "(b) Creep damage of the layer", drawings.RELATIVE_TIME, "$D$")
    marks = dict(markevery=4, markersize=4.5)
    looks = {
        "pre-carburised": (f.tube_course(0.0), BEFORE_LOOK),
        "formed in 2 000 h": (f.tube_course(2000.0), FORMED_LOOK | marks | dict(marker="^")),
        "formed in 20 000 h": (f.tube_course(FORMED), FORMED_LOOK),
        "formed in 100 000 h": (
            f.tube_course(100000.0),
            FORMED_LOOK | marks | dict(marker="o") | OPEN,
        ),
        "total form, 20 000 h": (f.tube_total, TOTAL_LOOK),
    }
    rows = [("panel", "curve", "x", "y")]
    for name, (row, look) in looks.items():
        time = np.divide(row["hours"], unit)
        loaded = np.array(row["hours"]) >= LOADING
        level = np.divide(row["stress"], load)
        stress.plot(time[loaded], level[loaded], **look)
        damage.plot(time[loaded], np.array(row["damage by then"])[loaded], **look)
        rows += [
            ("a", name, f"{t:.6g}", f"{y:.6g}")
            for t, y in zip(time[loaded], level[loaded], strict=True)
        ]
        rows += [
            ("b", name, f"{t:.6g}", f"{y:.6g}")
            for t, y in zip(time, row["damage by then"], strict=True)
        ]
    plain = f.tube["properties"]["nothing"]
    time = np.divide(plain["hours"], unit)
    simple = np.multiply(plain["damage by then"], c.BULK_DUCTILITY / c.LAYER_DUCTILITY)
    assert np.isclose(simple[-1], simplified_tube(f))
    damage.plot(time, simple, **REFERENCE_LOOK)
    rows += [
        ("b", "homogeneous assessment", f"{t:.6g}", f"{y:.6g}")
        for t, y in zip(time, simple, strict=True)
    ]
    for ax in (stress, damage):
        ax.set_xlim(0, end)
    write(stress, 0.42 * end, 147 / load, "pre-carburised", ha="left")
    write(stress, 0.42 * end, 134 / load, "total form", ha="left")
    write(stress, 0.42 * end, 111.5 / load, "formed under load", ha="left")
    stress.set_ylim(108 / load, 150 / load)
    write(damage, 0.62 * end, 0.0083, "homogeneous assessment", ha="right")
    write(damage, 0.99 * end, 0.0077, "pre-carburised", ha="right")
    write(damage, 0.80 * end, 0.0030, "total form", ha="left")
    write(damage, 0.98 * end, 0.00155, "formed under load", ha="right")
    damage.set_ylim(0, 0.0112)
    return fig, rows


def figures(paper: Context) -> dict[str, object]:
    f = facts(paper)
    return {
        "fig-1": schematic.problem(),
        "fig-2": thin_layer(f),
        "fig-3": wall(f),
        "fig-4": tube_section(),
        "fig-5": tube(f),
    }
