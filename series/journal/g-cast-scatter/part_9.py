"""What the article takes from Part IX: its numbers, its tables and its figures.

The figures of the paper are drawn again with larger words, and with lines and markers that can be
told apart without colour. Not in the paper are the effect of yielding and of the exponents
(`yielding.py`), the cast 807, the scatter of the reduction, casts whose life and creep rate are
drawn independently, the elongation of the specimens, and the long tests above and below 69 MPa.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np
from articlekit import pipe_table
from matplotlib.lines import Line2D
from matplotlib.text import Text
from paperkit import Context, sig
from paperkit.drawing import AMBER, BLUE, GREEN, GREY, INK, SMALL, figure, graph_axes, write
from scipy import stats

import figures as paper_figures
import schematic
from facts import CONSTANT, HELD, NAMES, PLATE, TUBE, Facts, facts, percent
from part9 import steel
from part9.cases import redistribution_time
from part9.component import PointDamage
from part9.population import deviation, scatter

sys.path.append(str(Path(__file__).parent))
import yielding

OWN = json.loads(yielding.TARGET.read_text("utf-8"))
SHAPES = {TUBE: "tube", PLATE: "plate"}
n, m = steel.RATE_EXPONENT, steel.LIFE_EXPONENT
TIMES = yielding.TIMES
LOAD = 0.7  # over the limit load, the case that the text quotes for a component that yields
YIELD = (70.0, 105.0)  # MPa, two casts at 593 °C, Sikka et al. (1977)
LOWEST = ("796", 35.0, 1.7e-6)  # cast, MPa, % per h: ORNL/TM-9896, Table 8, not in `long.csv`
AT_BORE = 8 * math.log(2) / 3  # the elastic stress over the reference stress, at the bore itself
LOOKS = {
    CONSTANT: dict(color=INK, linestyle="-"),
    TUBE: dict(color=BLUE, linestyle="--"),
    PLATE: dict(color=AMBER, linestyle="-."),
    HELD: dict(color=GREEN, linestyle=":"),
}
MARKS = {CONSTANT: "o", TUBE: "s", PLATE: "^", HELD: "D"}
SIZE = 5.5

COMPUTED = "computed here from the stored results"
OF_DATA = "computed here from the data of the paper"
OF_RANKS = "computed here from the ranks alone"
YIELDING = "computed in yielding.py"
NEW = {
    "sd_rate": "stored, and printed only as the ratio of T1",
    "sd_independent": COMPUTED,
    "ratio_low": YIELDING,
    "ratio_high": YIELDING,
    "elongation": OF_DATA,
    "corr_elongation": OF_DATA,
    "corr_ductility": OF_DATA,
    "half_elongation": OF_DATA,
    "half_ductility": OF_DATA,
    "sd_life_tests": OF_DATA,
    "reference_low": COMPUTED,
    "reference_high": COMPUTED,
    "long_count": OF_DATA,
    "long_inside": OF_DATA,
    "long_chance": OF_DATA,
    "slow_807": OF_DATA,
    "slow_845": OF_DATA,
    "t_807": OF_DATA,
    "t_845": OF_DATA,
    "lowest_stress": "a test of the source that the paper does not use",
    "lowest_times": "the same test against the mean law and the bars of its cast",
    "life_807": OF_DATA,
    "rate_807": OF_DATA,
    "rate_807_bars": OF_DATA,
    "lives_807": OF_DATA,
    "ductilities_807": OF_DATA,
    "factor_all": OF_DATA,
    "factor_max": "stored, and used in the paper only as a factor",
    "share_groups": OF_RANKS,
    "share_confidence": OF_RANKS,
    "bars_above": OF_DATA,
    "first_bore": "the closed form of the elastic tube",
    "first_plate": COMPUTED,
    "tube_load_low": COMPUTED,
    "tube_load_high": COMPUTED,
    "plate_load_low": COMPUTED,
    "plate_load_high": COMPUTED,
    "stress_first_high": COMPUTED,
    "time_tube_first": COMPUTED,
    "time_plate_first": COMPUTED,
    "time_yielded": COMPUTED,
    "time_yielded_low": COMPUTED,
    "red_tube_yield": YIELDING,
    "red_plate_yield": YIELDING,
    "red_tube_yield_range": YIELDING,
    "red_plate_yield_range": YIELDING,
    "red_tube_range": COMPUTED,
    "red_plate_range": COMPUTED,
    "red_tube_all": COMPUTED,
    "red_plate_all": COMPUTED,
    "red_tube_yield_all": YIELDING,
    "red_plate_yield_all": YIELDING,
    "red_tube_limit": YIELDING,
    "sd_tube_yield": YIELDING,
    "sd_plate_yield": YIELDING,
    "scaling_yield": YIELDING,
    "second_method": YIELDING,
    "read_error": YIELDING,
    "harder_early": YIELDING,
    "harder_one": YIELDING,
    "over_factor": YIELDING,
    "ratio_error_low": COMPUTED,
    "ratio_error_high": COMPUTED,
    "ratio_with_807": COMPUTED,
    "ratio_with_807_bars": COMPUTED,
    "two_tubes": OF_RANKS,
    "hoop_low": COMPUTED,
    "hoop_high": COMPUTED,
    "axial_low": COMPUTED,
    "axial_high": COMPUTED,
    "turned_low": COMPUTED,
    "turned_high": COMPUTED,
}

EQUATIONS = {
    "eq:cast": r"D_{k,y}(T) = \frac{1}{y} \, D\left( \frac{y}{k} \, T \right) .",
    "eq:between": r"\min\left( \frac{k}{k'}, \frac{y}{y'} \right) D_{k,y}(T) \leq D_{k',y'}(T) "
    r"\leq \max\left( \frac{k}{k'}, \frac{y}{y'} \right) D_{k,y}(T) .",
    "eq:variance": r"\mathrm{Var} \ln D_{k,y}(T) \leq \mathrm{Var} \ln k + \mathrm{Var} \ln y .",
    "eq:power": r"\mathrm{Var} \ln D_{k,y}(T) = \kappa^2 \, \mathrm{Var} \ln k + (1 - \kappa)^2 \, "
    r"\mathrm{Var} \ln y + 2 \kappa (1 - \kappa) \, \mathrm{Cov}(\ln k, \ln y) .",
    "eq:least": r"\kappa_* = \frac{\mathrm{Var} \ln y - \mathrm{Cov}(\ln k, \ln y)}"
    r"{\mathrm{Var} \ln k + \mathrm{Var} \ln y - 2 \, \mathrm{Cov}(\ln k, \ln y)} ,",
    "eq:independent": r"\mathrm{Var} \ln D_{k,y}(T) = \mathrm{Var} \ln k + \mathrm{Var} \ln "
    r"\frac{D(e T)}{e} \geq \mathrm{Var} \ln k , \quad e = \frac{y}{k} .",
    "eq:strength": r"k = S^m , \quad \frac{y}{k} = S^{-n} , \quad y = S^{m - n} .",
    "eq:strength-limit": r"s_D \leq \max\left( |m|, |m - n| \right) s_S .",
    "eq:strength-power": r"s_D = \left| n (1 - \kappa) - m \right| s_S .",
}


# ------------------------------------------------------------------------------------ the results


def casts(all_19: bool = False) -> np.ndarray:
    """The life ratio and the ductility ratio of the 18 casts, or of these and the cast 807."""
    found = yielding.casts()
    return np.vstack([found, yielding.cast_807()]) if all_19 else found


def held_bar() -> PointDamage:
    """The bar at constant strain from its closed form, against the time over the redistribution
    time."""
    time, power = np.geomspace(1e-6, 60, 4000), 1 - m / (n - 1)
    return PointDamage(time, (1 + (n - 1) * time) ** power - 1)


def at_load(name: str, load: float) -> PointDamage:
    """The tube or the plate at this load over the limit load. With the load 0 nothing yields."""
    assert load in yielding.LOADS
    return yielding.stored(SHAPES[name], load, OWN)


def without_yielding(f: Facts, name: str) -> PointDamage:
    """The damage in a component against the time over the redistribution time. The scatter from it
    is that of the paper."""
    if name == CONSTANT:
        time = np.geomspace(1e-6, 60, 50)
        return PointDamage(time, time)
    point = held_bar() if name == HELD else at_load(name, 0.0)
    ours = [scatter(point, time, casts())["deviation"] for time in TIMES]
    stored = [f.scatter(name, time)["deviation"] for time in TIMES]
    assert np.allclose(ours, stored, rtol=2e-3), "the scatter is not that of the paper"
    return point


def highest(f: Facts, name: str) -> list[float]:
    """The highest damage of the 19 casts over that of the reference material, at each time."""
    point, (life, ductility) = without_yielding(f, name), casts(all_19=True).T
    return [float(np.max(point.cast(time, life, ductility)) / point.at(time)) for time in TIMES]


def reduction(point: PointDamage, time: float, of: np.ndarray) -> float:
    """The scatter of the life of these casts over that of their damage."""
    return float(deviation(of[:, 0]) / deviation(point.cast(time, *of.T)))


def interval(point: PointDamage, time: float) -> str:
    """The 95 % interval of the reduction if 18 casts are drawn again and again from the 18."""
    draw, of = np.random.default_rng(1), casts()
    found = [reduction(point, time, of[draw.integers(len(of), size=len(of))]) for _ in range(5000)]
    low, high = np.percentile(found, [2.5, 97.5])
    return f"{low:.1f} to {high:.1f}"


def drawn_independently() -> float:
    """The scatter of the damage in the tube at the redistribution time if any life of the 18 casts
    goes with any of their creep rates."""
    life, rate = steel.cast_factors()
    lives, rates = (x.ravel() for x in np.meshgrid(life, rate))
    found = float(deviation(at_load(TUBE, 0.0).cast(1.0, lives, lives * rates)))
    assert found > float(deviation(life)), "it is never less than the scatter of the life"
    return found


def elongations() -> dict[str, float]:
    """The elongation at rupture of the 83 bars against the product of the life and the creep rate.
    The correlations and the scatter are those within each stress. `half` is the scatter of the
    damage if the creep strain grows with the square root of time."""
    bars = steel.bars()
    rows = [row for row in steel.table("bars") if row["temperature"] == "593"]
    assert [row["cast"] for row in rows] == [bar.cast for bar in bars]
    stress = np.array([bar.stress for bar in bars])

    def within(values: list[float]) -> np.ndarray:
        logs = np.log(values)
        for one in set(stress):
            logs[stress == one] -= logs[stress == one].mean()
        return logs

    life, rate = within([bar.life for bar in bars]), within([bar.rate for bar in bars])
    measured = [float(row["elongation"]) for row in rows]
    longer, ductility = within(measured), life + rate
    ratio = [e / (bar.life * bar.rate) for e, bar in zip(measured, bars, strict=True)]
    return {
        "ratio": float(np.median(ratio)),
        "correlation": float(np.corrcoef(life, longer)[0, 1]),
        "correlation of the product": float(np.corrcoef(life, ductility)[0, 1]),
        "life": float(np.std(life)),
        "half": float(np.std(rate / 2 - longer)),
        "half of the product": float(np.std(rate / 2 - ductility)),
    }


def against_the_mean_law(cast: str, stress: float, rate: float) -> tuple[float, float]:
    """The creep rate of a long test over the mean law times the ratio of its cast in the bars at
    207 and 241 MPa, and the logarithm of this over the scatter of repeated tests."""
    own = [math.log(bar.rate_ratio) for bar in steel.bars() if bar.cast == cast]
    apart = math.log(rate / steel.mean_rate(stress)) - sum(own) / len(own)
    return math.exp(apart), apart / steel.repeats("rate").deviation / math.sqrt(1 + 1 / len(own))


def of_the_long_tests() -> dict[str, str]:
    """All long tests from 69 to 117 MPa, and the one at 35 MPa. This was added to the plan."""
    limit = stats.t.ppf((1 + steel.LEVEL) / 2, steel.repeats("rate").freedom)
    rows = [(r["cast"], float(r["stress"]), float(r["rate"])) for r in steel.table("long")]
    found = {row: against_the_mean_law(*row) for row in rows}
    outside = {row[0]: found[row] for row in rows if abs(found[row][1]) > limit}
    assert {row[1] for row in rows if abs(found[row][1]) > limit} == {110.0}, "the text says so"
    assert set(outside) == {"807", "845"} and len(found) == len(rows), "the text says so"
    assert {row[1] for row in rows if row[0] == "796"} == {69.0, 83.0}, "the text says so"
    assert {row[0] for row in rows if row[1] == 83} == {"796"}, "no ratio of two casts at 83 MPa"
    faster, apart = against_the_mean_law(*LOWEST)
    assert apart > limit, "the text says that it lies outside too"
    return {
        "long_count": str(len(rows)),
        "long_inside": str(len(rows) - len(outside)),
        "long_chance": f"{100 * stats.binom.sf(1, len(rows), 1 - steel.LEVEL):.0f}",
        "lowest_stress": f"{LOWEST[1]:.0f}",
        "lowest_times": sig(faster, 2),
        **{f"slow_{cast}": sig(1 / ratio, 2) for cast, (ratio, _) in outside.items()},
        **{f"t_{cast}": f"$-{abs(value):.1f}$" for cast, (_, value) in outside.items()},
    }


def single_ratio(rate_of_807: float) -> float:
    """The scatter of life over that of creep rate if the cast 807 is not left out."""
    life, rate = steel.cast_factors()
    lives, rates = np.append(life, yielding.cast_807()[0]), np.append(rate, rate_of_807)
    return float(deviation(lives) / deviation(rates))


def of_the_tubes(f: Facts) -> tuple[list[float], list[float]]:
    """The scatter factors of the tubes with a hoop stress of at least the axial one, and of the
    others."""
    factors = f.results["tests"]["tubes"]["factors"]
    rows = {row["tube"]: float(row["hoop"]) >= float(row["axial"]) for row in steel.table("tubes")}
    return (
        [factors[name] for name, hoop in rows.items() if hoop],
        [factors[name] for name, hoop in rows.items() if not hoop],
    )


def turned_stresses() -> list[float]:
    """The life of a tube over that of another one with the hoop and the axial stress exchanged, and
    so with the same von Mises stress, for the tubes with the lower hoop stress."""
    lives = {
        (float(row["hoop"]), float(row["axial"])): float(row["life"])
        for row in steel.table("tubes")
    }
    return sorted(
        life / lives[axial, hoop]
        for (hoop, axial), life in lives.items()
        if hoop < axial and (axial, hoop) in lives
    )


def power_of_ten(value: float) -> str:
    """A time in h, with one figure."""
    figure, power = f"{value:.0e}".split("e")
    return rf"{figure} \times 10^{{{int(power)}}}"


def of_yield_stresses(name: str, load: float, time: float) -> dict:
    rows = OWN["yield stresses"][SHAPES[name]]
    return next(r for r in rows if r["load over limit load"] == load and r["time"] == time)


def numbers(paper: Context) -> dict[str, str]:
    """Every number that the draft and the checklist print, by the name it has there."""
    f = facts(paper)
    found = of_the_scatter(f) | of_yielding(f) | of_the_19(f) | of_the_comparison(f)
    found |= of_the_long_tests()
    long = elongations()
    return found | {
        "elongation": f"{long['ratio']:.1f}",
        "corr_elongation": f"$-{abs(long['correlation']):.2f}$",
        "corr_ductility": f"$-{abs(long['correlation of the product']):.2f}$",
        "half_elongation": f"{long['half']:.2f}",
        "half_ductility": f"{long['half of the product']:.2f}",
        "sd_life_tests": f"{long['life']:.2f}",
    }


def of_the_scatter(f: Facts) -> dict[str, str]:
    r = f.results
    names = {"tube": TUBE, "plate": PLATE, "held": HELD}
    others = [row["deviation over that of the life"][1] for row in OWN["exponents"]]
    assert f.scatter(TUBE)["limit"] > r["casts"]["deviation of life"], "the text says so"
    return {
        f"red_{short}_{word}": sig(f.reduction(name, time), 2)
        for short, name in names.items()
        for word, time in (("early", 0.1), ("one", 1.0), ("late", 10.0))
    } | {
        "sd_life": f"{r['casts']['deviation of life']:.2f}",
        "sd_ductility": f"{r['casts']['deviation of ductility']:.2f}",
        "sd_rate": f"{f.one['deviation of rate']:.2f}",
        "corr_life_ductility": f"$-{abs(r['casts']['correlation']):.2f}$",
        "corr_life_rate": f"$-{abs(f.one['correlation']):.2f}$",
        "spread_life": sig(f.spread["life"], 2),
        "spread_rate": sig(f.spread["rate"], 2),
        "spread_ductility": sig(f.spread["ductility"], 2),
        "limit": f"{f.scatter(TUBE)['limit']:.2f}",
        "kappa_star": f"{r['casts']['least scatter']['weight of life']:.2f}",
        "kappa_zero": f"{f.least_weight:.2f}",
        "error_early": f"{100 * max(f.formula_errors(0.1)):.0f}",
        "error_one": f"{100 * max(f.formula_errors(1.0)):.0f}",
        "error_late": f"{100 * max(f.formula_errors(10.0)):.0f}",
        "sd_tube": f"{f.scatter(TUBE)['deviation']:.2f}",
        "sd_plate": f"{f.scatter(PLATE)['deviation']:.2f}",
        "sd_held": f"{f.scatter(HELD)['deviation']:.2f}",
        "sd_independent": f"{drawn_independently():.2f}",
        "kappa_end": f"{1 - m / (n - 1):.2f}",
        "ratio_low": f"{min(others):.2f}",
        "ratio_high": f"{max(others):.2f}",
    }


def of_yielding(f: Facts) -> dict[str, str]:
    """The tube and the plate at the load `LOAD`, and the loads and times at which they yield."""
    first = {TUBE: 1 / AT_BORE, PLATE: 1 / f.component(PLATE)["first stress"]}
    ring = 1 / f.component(TUBE)["first stress"]
    assert abs(ring / (first[TUBE] * 1.025**2) - 1) < 2e-3, "the point is the middle of a ring"
    reference = {name: f.component(name)["reference stress"] for name in (TUBE, PLATE)}
    initial = [
        f.component(name)["reference stress"] * f.component(name)["first stress"] for name in NAMES
    ]
    assert min(initial) > YIELD[1], "the text says that all four would yield"
    rows = [row for name in SHAPES.values() for row in OWN[name]]
    assert all(row["largest rise of the mean damage rate in a step"] < 1e-6 for row in rows)
    assert reduction(at_load(PLATE, 0.9), 1.0, casts()) < 1.005, "no reduction remains"

    found = {}
    for short, name in (("tube", TUBE), ("plate", PLATE)):
        free, yielded = at_load(name, 0.0), at_load(name, LOAD)
        found |= {
            f"red_{short}_range": interval(free, 1.0),
            f"red_{short}_all": sig(reduction(free, 1.0, casts(all_19=True)), 2),
            f"red_{short}_yield": sig(reduction(yielded, 1.0, casts()), 2),
            f"red_{short}_yield_range": interval(yielded, 1.0),
            f"red_{short}_yield_all": sig(reduction(yielded, 1.0, casts(all_19=True)), 2),
            f"sd_{short}_yield": f"{scatter(yielded, 1.0, casts())['deviation']:.2f}",
            f"time_{short}_first": power_of_ten(redistribution_time(first[name] * YIELD[1])),
            f"{short}_load_low": f"{reference[name] / YIELD[1]:.1f}",
            f"{short}_load_high": f"{reference[name] / YIELD[0]:.1f}",
        }
    apart = OWN["yield stresses"]
    early, one = (of_yield_stresses(TUBE, 0.8, time) for time in TIMES[:2])
    over = [
        r["damage over the scatter factor, any pairing"] for s in SHAPES.values() for r in apart[s]
    ]
    return found | {
        "first_bore": f"{first[TUBE]:.2f}",
        "first_plate": f"{first[PLATE]:.2f}",
        "stress_first_low": f"{min(initial):.0f}",
        "stress_first_high": f"{max(initial):.0f}",
        "reference_low": f"{first[PLATE] * YIELD[1]:.0f}",
        "reference_high": f"{LOAD * YIELD[1]:.0f}",
        "time_yielded": power_of_ten(redistribution_time(LOAD * YIELD[1])),
        "time_yielded_low": power_of_ten(redistribution_time(LOAD * YIELD[0])),
        "red_tube_limit": sig(reduction(at_load(TUBE, 0.9), 1.0, casts()), 2),
        "scaling_yield": rounded_up(max(row["largest difference"] for row in OWN["scaling"])),
        "second_method": rounded_up(OWN["second method"]["largest difference"]),
        "read_error": rounded_up(apart["largest error of reading between the loads"]),
        "harder_early": f"{early['damage at 1.5 times the yield stress']:.1f}",
        "harder_one": f"{one['damage at 1.5 times the yield stress']:.1f}",
        "over_factor": f"{max(over):.1f}",
    }


def rounded_up(share: float) -> str:
    """A share in per cent with one figure that is not below it."""
    unit = 10 ** math.floor(math.log10(100 * share))
    return f"{math.ceil(100 * share / unit) * unit:.4g}"


def of_the_19(f: Facts) -> dict[str, str]:
    """The cast 807, the highest scatter factor, and what the tests of all casts say of others."""
    life, ductility = yielding.cast_807()
    (row,) = (row for row in steel.table("laws") if row["cast"] == "807")
    own = [bar for bar in steel.bars() if bar.cast == "807"]
    lives, ductilities = ([getattr(b, k) for b in own] for k in ("life_ratio", "ductility_ratio"))
    every = casts(all_19=True)
    assert life == every[:, 0].min(), "it is the cast with the shortest lives"
    assert min(lives) < life < max(lives), "the text says that the factor agrees with the tests"
    factors = np.max(1 / every, axis=1)
    factor = float(factors.max())
    assert factor == 1 / life and min(ductilities) * factor > 1, "the life governs"
    assert abs(factors[:-1].max() - f.results["casts"]["highest scatter factor"]) < 1e-9
    others = [b.scatter_factor for b in steel.bars() if b.cast != steel.REFERENCE_TUBE]
    tubes = f.results["tests"]["tubes"]["factors"].values()
    assert (len(others), len(tubes)) == (78, 10), "the text says so"
    assert sum(value > factor for value in tubes) == 5, "the text says half of the tubes"
    drawn = f.results["drawn casts"]["untested cast"]["shares"]
    count = len(every)
    return {
        "life_807": f"{life:.3f}",
        "rate_807": sig(float(row["rate"]), 3),
        "rate_807_bars": f"{ductility / life:.1f}",
        "lives_807": f"{min(lives):.2f} to {max(lives):.2f}",
        "ductilities_807": f"{min(ductilities):.1f} to {max(ductilities):.1f}",
        "factor_all": f"{factor:.2f}",
        "factor_max": f"{factors[:-1].max():.2f}",
        "population": percent(drawn["any of them"]),
        "share_groups": f"{100 * (count / (count + 1)) ** count:.0f}",
        "share_confidence": f"{100 * (1 - 0.05 ** (1 / count)):.1f}",
        "bars_above": str(sum(value > factor for value in others)),
    }


def of_the_comparison(f: Facts) -> dict[str, str]:
    one, checks = f.one, f.results["tests"]
    error = 1.96 * math.sqrt((1 - one["correlation"] ** 2) / (one["casts"] - 1))
    life, ductility = yielding.cast_807()
    (row,) = (row for row in steel.table("laws") if row["cast"] == "807")
    hoop, axial = of_the_tubes(f)
    turned = turned_stresses()
    assert len(turned) == 2, "the text says two pairs"
    tubes, holds = checks["tubes"], checks["holds"]
    assert len(tubes["above"]) == 2, "the text says two tubes"
    above = [h["damage ratio"] > max(h["ratio of lives"], h["ratio of ductilities"]) for h in holds]
    below = [h["damage ratio"] < min(h["ratio of lives"], h["ratio of ductilities"]) for h in holds]
    assert not any(below) and all(h["damage ratio"] > 1 for h in holds), "so the text"
    slow = next(h for h in holds if h["cast"] == "807" and h["hold"] == 60)
    long_tests = {row["cast"]: row for row in checks["long tests"]}
    return {
        "slope_model": f"{one['ratio of exponents']:.3f}",
        "slope_tests": f"{one['ratio']:.3f}",
        "ratio_error_low": f"{one['ratio'] * math.exp(-error):.2f}",
        "ratio_error_high": f"{one['ratio'] * math.exp(error):.2f}",
        "ratio_with_807": f"{single_ratio(float(row['rate'])):.2f}",
        "ratio_with_807_bars": f"{single_ratio(ductility / life):.2f}",
        "ductility_model": f"{abs(m - n) * one['deviation of strength']:.2f}",
        "repeat_life": f"{checks['repeats']['life']['deviation']:.2f}",
        "repeat_ductility": f"{checks['repeats']['ductility']['deviation']:.2f}",
        "repeat_rate": f"{checks['repeats']['rate']['deviation']:.2f}",
        "tubes_above_low": f"{min(tubes['factors'][name] for name in tubes['above']):.2f}",
        "tubes_above_high": f"{max(tubes['factors'][name] for name in tubes['above']):.2f}",
        "bars_highest": f"{tubes['highest of bars']:.2f}",
        "own_bars_low": f"{min(tubes['of the bars of the same cast']):.2f}",
        "own_bars_high": f"{max(tubes['of the bars of the same cast']):.2f}",
        "tubes_chance": f"{100 * 10 / 88:.1f}",
        "two_tubes": f"{100 * 10 / 88 * 9 / 87:.1f}",
        "hoop_low": f"{min(hoop):.2f}",
        "hoop_high": f"{max(hoop):.2f}",
        "axial_low": f"{min(axial):.2f}",
        "axial_high": f"{max(axial):.2f}",
        "turned_low": sig(turned[0], 2),
        "turned_high": sig(turned[1], 2),
        "holds": str(len(holds)),
        "holds_within": str(len(holds) - sum(above)),
        "hold_807": f"{slow['damage ratio']:.1f}",
        "hold_807_life": f"{slow['ratio of lives']:.2f}",
        "hold_807_ductility": f"{slow['ratio of ductilities']:.1f}",
        "long_544": sig(long_tests["544"]["long"], 2),
        "short_544": sig(long_tests["544"]["short"], 2),
        "long_807": sig(long_tests["807"]["long"], 2),
        "short_807": sig(long_tests["807"]["short"], 2),
        "long_845": sig(long_tests["845"]["long"], 2),
        "short_845": sig(long_tests["845"]["short"], 2),
    }


# ------------------------------------------------------------------------------------- the tables


def tables(paper: Context) -> dict[str, str]:
    f = facts(paper)
    first = {
        CONSTANT: "1.00",
        TUBE: f"{1 / AT_BORE:.2f}",
        PLATE: f"{1 / f.component(PLATE)['first stress']:.2f}",
        HELD: "–",
    }
    words = {
        CONSTANT: "Bar, constant stress",
        TUBE: "Tube, near the bore",
        PLATE: "Plate, edge of the hole",
        HELD: "Bar, constant strain",
    }
    components = []
    for name in NAMES:
        case = f.component(name)
        most = highest(f, name)
        stress = np.interp(np.log(TIMES), np.log(case["relative times"]), case["stress"])
        for place, time in enumerate(TIMES):
            top = place == 0
            row = f.scatter(name, time)
            components.append(
                (
                    words[name] if top else "",
                    first[name] if top else "",
                    f"{case['first stress']:.2f}" if top else "",
                    f"{time:g}",
                    f"{stress[place]:.2f}",
                    f"{row['weight of life']:.2f}",
                    f"{row['deviation']:.2f}",
                    f"{most[place]:.2f}",
                )
            )
    return {
        "components": pipe_table(
            [
                "Component",
                "First yield",
                r"$\sigma_0/\sigma_\mathrm{ref}$",
                r"$t/t_\mathrm{red}$",
                r"$\sigma/\sigma_\mathrm{ref}$",
                r"$\kappa$",
                r"$s_D$",
                "Highest damage",
            ],
            components,
            (28, 13, 11, 10, 11, 10, 10, 17),
        ),
        "yields": yields(f),
        "comparisons": comparisons(f),
    }


def yields(f: Facts) -> str:
    """The reduction of the scatter if the yield stress differs between the casts."""
    life = f.results["casts"]["deviation of life"]
    rows = []
    for name, words in ((TUBE, "Tube, near the bore"), (PLATE, "Hole in the plate")):
        for time in TIMES[:2]:
            row = of_yield_stresses(name, LOAD, time)
            low, high = (life / value for value in reversed(row["unrelated, 95 %"]))
            rows.append(
                (
                    words,
                    f"{time:g}",
                    f"{life / row['one yield stress']:.1f}",
                    f"{life / row['proportional']:.1f}",
                    f"{life / row['unrelated, mean']:.1f} ({low:.1f} to {high:.1f})",
                )
            )
    heads = [
        "Component",
        r"$t/t_\mathrm{red}$",
        "One yield stress",
        "Yield stress proportional to creep strength",
        "Yield stress unrelated to creep strength",
    ]
    return pipe_table(heads, rows, (22, 12, 16, 25, 25))


def comparisons(f: Facts) -> str:
    """The table of the paper with what is said against the agreement in its last column."""
    checks = f.results["tests"]
    one, two = f.one, checks["two stresses"]
    received, reannealed = (checks["untested cast"][key][0] for key in ("received", "reannealed"))
    tubes, holds, long = checks["tubes"], checks["holds"], checks["long tests"]
    assert two["life"]["agrees"] and two["ductility"]["agrees"] and not tubes["agrees"]
    assert all(row["agrees"] for rows in checks["untested cast"].values() for row in rows)
    assert all(row["agrees"] for row in (*holds, *long))
    inside = sum(
        min(row["ratio of lives"], row["ratio of ductilities"])
        <= row["damage ratio"]
        <= max(row["ratio of lives"], row["ratio of ductilities"])
        for row in holds
    )
    rows = [
        (
            "T1",
            "Scatter of life over scatter of creep rate, without cast 807",
            f"{one['ratio of exponents']:.3f}",
            f"{one['ratio']:.3f}",
            "Known beforehand",
        ),
        (
            "T2",
            "Change of the ratios between 207 and 241 MPa: variance over that of repeated tests",
            f"Below {two['life']['limit']:.2f}",
            f"Life {two['life']['F']:.2f}, ductility {two['ductility']['F']:.2f}",
            "Yes",
        ),
        (
            "T3",
            "Casts at 207 MPa above the highest scatter factor of the other casts at 241 MPa",
            f"At most {received['limit']} as received, {reannealed['limit']} reannealed",
            f"{received['above']} and {reannealed['above']}",
            "Yes",
        ),
        (
            "T4",
            "Pressurised tubes above the highest scatter factor of the bars of the other casts",
            "None",
            f"{len(tubes['above'])} of {len(tubes['factors'])}",
            "No",
        ),
        (
            "T5",
            "Creep damage of strain cycles with a hold, ratio of two casts",
            "Between the inverse ratios of life and of ductility",
            f"{len(holds)} of {len(holds)} within the scatter of the tests, "
            f"{inside} of {len(holds)} between the limits themselves",
            "Weak, and the cycles are not a steady load",
        ),
        (
            "T6",
            "Creep rate ratio of two casts at 69 MPa against that at 207 and 241 MPa",
            "Equal within the scatter of repeated tests",
            f"{len(long)} of {len(long)}",
            "Yes. Other stresses: Section 5.3",
        ),
    ]
    heads = ["Test", "Quantity", "Prediction", "Measured", "Agreement"]
    return pipe_table(heads, rows, (6, 36, 24, 24, 20))


# ------------------------------------------------------------------------------------ the figures


def _time_axis(ax, title: str, name: str) -> None:
    paper_figures._against_time(ax, title, name)


def history(f: Facts):
    fig, (stress, weight) = figure(0.50, (1.0, 1.0))
    _time_axis(stress, "(a) Stress", r"$\sigma\,/\,\sigma_{\mathrm{ref}}$")
    _time_axis(weight, "(b) Weight of life", r"$\kappa$")
    words = {
        "stress": {
            CONSTANT: (1.4e-3, 0.85),
            TUBE: (1.4e-3, 1.33),
            PLATE: (6e-3, 1.85),
            HELD: (0.09, 0.55),
        },
        "weights": {
            CONSTANT: (1.4e-3, 1.06),
            TUBE: (4.2e-3, 0.70),
            PLATE: (1.4e-3, 0.33),
            HELD: (0.05, 0.30),
        },
    }
    for ax, key in ((stress, "stress"), (weight, "weights")):
        for name, look in LOOKS.items():
            case = f.component(name)
            ax.plot(case["relative times"], case[key], linewidth=1.6, **look)
            write(ax, *words[key][name], paper_figures.SHORT[name], ha="left")
    stress.set_ylim(0, 2.8)
    weight.set_ylim(0, 1.2)
    paper_figures._ticks(weight.yaxis, (0, 0.25, 0.5, 0.75, 1))
    return fig


def spread(f: Facts):
    fig, (course, weights) = figure(0.50, (1.0, 1.0))
    limit = f.scatter(CONSTANT)["limit"]
    _time_axis(course, "(a) Against time", r"standard deviation of $\ln D_{k,y}$")
    words = {
        CONSTANT: (1.4e-3, 0.99),
        TUBE: (9e-3, 0.70),
        PLATE: (1.4e-3, 0.32),
        HELD: (0.17, 0.88),
    }
    for name, look in LOOKS.items():
        case = f.component(name)
        course.plot(case["relative times"], case["deviations"], linewidth=1.6, **look)
        write(course, *words[name], paper_figures.SHORT[name], ha="left")
    graph_axes(weights, "(b) Against the weight of life", r"$\kappa$")
    weight = np.linspace(0, 1, 200)
    weights.plot(weight, f.deviation(weight), color=INK, linewidth=1.4)
    weights.plot(weight, f.deviation_of_strength(weight), color=GREY, linewidth=1.3, linestyle="--")
    for name, look in LOOKS.items():
        rows = [f.scatter(name, at) for at in TIMES]
        weights.plot(
            [row["weight of life"] for row in rows],
            [row["deviation"] for row in rows],
            MARKS[name],
            color=look["color"],
            markersize=6,
            markeredgecolor="white",
            markeredgewidth=0.6,
            clip_on=False,
        )
    for ax, at, ticks in (
        (course, 1.4e-3, np.geomspace(1e-3, 10, 17)),
        (weights, 0.02, np.linspace(0, 1, 17)),
    ):
        ax.plot(
            ticks,
            np.full(17, limit),
            color=GREY,
            linewidth=0.9,
            linestyle="-",
            marker="|",
            markersize=5,
        )
        write(ax, at, limit + 0.05, "upper limit", ha="left")
        ax.set_ylim(0, 1.3)
    write(weights, 0.50, 0.70, "power of time", ha="right")
    write(weights, 0.66, 0.34, "single strength", ha="left")
    weights.set_xlim(0, 1.03)
    paper_figures._ticks(weights.xaxis, (0, 0.25, 0.5, 0.75, 1))
    return fig


def with_yielding(f: Facts):
    """The scatter of the 18 casts against the load over the limit load."""
    fig, panels = figure(0.50, (1.0, 1.0))
    looks = (
        dict(color=GREEN, linestyle=":", marker="^", markerfacecolor="white"),
        dict(color=INK, linestyle="-", marker="o"),
        dict(color=BLUE, linestyle="--", marker="s", markerfacecolor="white"),
    )
    titles = {TUBE: "(a) Tube", PLATE: "(b) Plate with a hole"}
    first = {TUBE: 1 / AT_BORE, PLATE: 1 / f.component(PLATE)["first stress"]}
    rows = [("component", "load over limit load", "time over redistribution time", "s_D")]
    for ax, (name, title) in zip(panels, titles.items(), strict=True):
        graph_axes(ax, title, r"load / limit load, $F / F_{\mathrm{L}}$")
        for time, look in zip(TIMES, looks, strict=True):
            values = [
                scatter(at_load(name, load), time, casts())["deviation"] for load in yielding.LOADS
            ]
            ax.plot(yielding.LOADS, values, linewidth=1.4, markersize=SIZE, clip_on=False, **look)
            rows += [
                (name, load, time, f"{value:.4g}")
                for load, value in zip(yielding.LOADS, values, strict=True)
            ]
        ax.axvline(first[name], color=GREY, linewidth=0.9, linestyle=":")
        write(ax, first[name] - 0.02, 0.10, "first yield", ha="right")
        ax.axhline(
            f.results["casts"]["deviation of life"], color=GREY, linewidth=1.0, linestyle="-."
        )
        write(ax, 0.02, 1.12, "creep test", ha="left")
        ax.set_xlim(0, 1)
        ax.set_ylim(0, 1.3)
        paper_figures._ticks(ax.xaxis, (0, 0.2, 0.4, 0.6, 0.8, 1))
    panels[0].set_ylabel(r"standard deviation of $\ln D_{k,y}$", fontsize=SMALL + 0.5)
    names = [rf"${time:g}\,t_{{\mathrm{{red}}}}$" for time in TIMES]
    handles = [
        Line2D([], [], linewidth=1.4, markersize=SIZE, label=name, **look)
        for name, look in zip(names, looks, strict=True)
    ]
    panels[0].legend(
        handles=handles, fontsize=SMALL, frameon=False, loc="lower left", bbox_to_anchor=(0, 0.02)
    )
    return fig, rows


def of_tests(f: Facts):
    fig, (left, right) = figure(0.50, (1.0, 1.0))
    life, rate = steel.cast_factors()
    graph_axes(left, "(a) Life ratio $k$", r"creep rate ratio, $y / k$")
    left.set_xscale("log")
    left.set_yscale("log")
    reach_ = np.array([0.03, 9.0])
    left.plot(reach_, reach_ ** -(m / n), color=INK, linewidth=1.2)
    left.plot(rate, life, "o", color=BLUE, markersize=6, markeredgecolor="white")
    write(left, 0.5, 3.6, "single strength", ha="left")
    left.set_xlim(0.02, 12)
    left.set_ylim(0.1, 20)
    paper_figures._ticks(left.xaxis, (0.03, 0.1, 0.3, 1, 3, 10))
    paper_figures._ticks(left.yaxis, (0.1, 0.3, 1, 3, 10))

    tubes = f.results["tests"]["tubes"]
    others = [bar.scatter_factor for bar in steel.bars() if bar.cast != steel.REFERENCE_TUBE]
    hoop, axial = of_the_tubes(f)
    groups = (
        (0, others, "o", BLUE, BLUE),
        (1, tubes["of the bars of the same cast"], "D", GREEN, GREEN),
        (2, hoop, "s", AMBER, AMBER),
        (2, axial, "s", AMBER, "white"),
    )
    graph_axes(right, "(b) Scatter factor")
    right.set_yscale("log")
    for place, values, mark, color, face in groups:
        values = np.sort(values)
        many = len(values) > 12
        aside = (
            0.62 * ((np.arange(len(values)) * 0.618034) % 1 - 0.5)
            if many
            else np.linspace(-0.2, 0.2, len(values))
        )
        style = dict(markerfacecolor=face, markeredgecolor="white" if face != "white" else color)
        right.plot(place + aside, values, mark, color=color, markersize=SIZE, **style)
    right.axhline(tubes["highest of bars"], color=GREY, linewidth=1.0, linestyle="--")
    right.set_xlim(-0.5, 2.5)
    right.set_ylim(0.5, 6)
    names = ("bars,\nother casts", "bars,\ncast 796", "tubes,\ncast 796")
    paper_figures._ticks(right.xaxis, (0, 1, 2), names)
    paper_figures._ticks(right.yaxis, (0.5, 1, 2, 4))
    return fig


def model():
    """The drawing of the paper with larger words."""
    fig = schematic.model()
    for words in fig.findobj(Text):
        words.set_fontsize(1.25 * words.get_fontsize())
    return fig


def figures(paper: Context) -> dict:
    f = facts(paper)
    return {
        "fig-1": model(),
        "fig-2": history(f),
        "fig-3": spread(f),
        "fig-4": with_yielding(f),
        "fig-5": of_tests(f),
    }
