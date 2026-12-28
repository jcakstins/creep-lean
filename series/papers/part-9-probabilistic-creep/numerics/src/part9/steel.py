"""Creep tests of Type 304 steel at 593 °C on 20 casts, and what the model says about them. The plan
and the criteria are in `comparison-plan.md`. The tables in `data/` come from these sources:

- `bars.csv`: Sikka, McCoy, Booker and Brinkman 1975, in the data set
  https://doi.org/10.24435/materialscloud:99-xr (CC BY 4.0). MPa, h, % per h, %.
- `laws.csv` and the mean laws below: ORNL-5604, Table 8. Two factors for each cast.
- `long.csv`: ORNL/TM-9896, Table 8. MPa, % per h, h. The creep rate of the cast 807 at 110 MPa is
  that of the printed page and agrees with its strain. The text layer of the scan has another.
- `tubes.csv`: OSTI 5587717, Table 3.2, tubes of the cast 9T2796 under constant loads. Stresses at
  the mean diameter. The tube BWTR-11, whose loads were changed, is left out.
- `cycles.csv`: ANL-76-95, Table I, and for two tests of the cast 813 ANL-78-59, Table IV. Total
  strain range between 0.97 and 1.05 %, solution annealed and aged. %, 1/s, minutes at the highest
  strain, cycles to failure."""

from __future__ import annotations

import csv
import math
from collections import defaultdict
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from importlib.resources import files

import numpy as np
from scipy import stats

LIFE_EXPONENT = 7.55519
RATE_EXPONENT = 9.70335
REFERENCE_TUBE = "796"
LEVEL = 0.95


def mean_life(stress):
    """The mean life in h at a stress in MPa."""
    return 7.24031e19 * stress**-LIFE_EXPONENT


def mean_rate(stress):
    """The mean of the minimum creep rate in % per h at a stress in MPa."""
    return 1.06345e-24 * stress**RATE_EXPONENT


def table(name: str) -> list[dict[str, str]]:
    text = (files("part9") / "data" / f"{name}.csv").read_text(encoding="utf-8")
    return list(csv.DictReader(text.splitlines()))


@dataclass(frozen=True)
class Bar:
    """A creep test to rupture at a constant load."""

    cast: str
    condition: str
    stress: float
    life: float
    rate: float

    @property
    def life_ratio(self) -> float:
        return self.life / mean_life(self.stress)

    @property
    def rate_ratio(self) -> float:
        return self.rate / mean_rate(self.stress)

    @property
    def ductility_ratio(self) -> float:
        """The ductility is the life times the creep rate, so the ratios keep the same relation."""
        return self.life_ratio * self.rate_ratio

    @property
    def scatter_factor(self) -> float:
        return max(1 / self.life_ratio, 1 / self.ductility_ratio)


def bars() -> list[Bar]:
    return [
        Bar(
            row["cast"],
            row["condition"],
            float(row["stress"]),
            float(row["life"]),
            float(row["rate"]),
        )
        for row in table("bars")
        if row["temperature"] == "593"
    ]


Quantity = Callable[[Bar], float]
QUANTITIES: dict[str, Quantity] = {
    "life": lambda bar: math.log(bar.life_ratio),
    "ductility": lambda bar: math.log(bar.ductility_ratio),
    "rate": lambda bar: math.log(bar.rate_ratio),
}


@dataclass(frozen=True)
class Repeats:
    """The scatter of repeated tests: the standard deviation of a logarithm, and the number of
    degrees of freedom that it rests on."""

    deviation: float
    freedom: int

    @classmethod
    def of(cls, groups: Iterable[Iterable[float]]) -> Repeats:
        squares, freedom = 0.0, 0
        for group in groups:
            values = np.array(list(group))
            squares += float(np.sum((values - values.mean()) ** 2))
            freedom += len(values) - 1
        return cls(math.sqrt(squares / freedom), freedom)


def cells(tests: list[Bar]) -> dict[tuple[str, str, float], list[Bar]]:
    """The tests on one cast in one condition at one stress."""
    found = defaultdict(list)
    for bar in tests:
        found[bar.cast, bar.condition, bar.stress].append(bar)
    return dict(found)


def repeats(quantity: str) -> Repeats:
    return Repeats.of(map(QUANTITIES[quantity], cell) for cell in cells(bars()).values())


def cast_factors() -> tuple[np.ndarray, np.ndarray]:
    """The life ratio and the creep rate ratio of each cast, from all its tests. The cast 807 has a
    misprint in one of the factors, so it is left out."""
    rows = [row for row in table("laws") if row["cast"] != "807"]
    life, rate = (np.array([float(row[key]) for row in rows]) for key in ("life", "rate"))
    return life, rate


def one_strength() -> dict:
    """V1: the scatter of the life over that of the creep rate between the casts, and the ratio of
    the exponents. The deviations are those of the tested casts, taken as the population. The slopes
    are those of the life over the creep rate by least squares, with all errors in the life and with
    all errors in the creep rate."""
    life, rate = np.log(cast_factors())
    strength = {"life": life / LIFE_EXPONENT, "rate": -rate / RATE_EXPONENT}
    slopes = [-stats.linregress(rate, life).slope, -1 / stats.linregress(life, rate).slope]
    return {
        "casts": len(life),
        "deviation of life": float(np.std(life)),
        "deviation of rate": float(np.std(rate)),
        "deviation of ductility": float(np.std(life + rate)),
        "ratio": float(np.std(life) / np.std(rate)),
        "ratio of exponents": LIFE_EXPONENT / RATE_EXPONENT,
        "slopes": [float(slope) for slope in slopes],
        "correlation": float(np.corrcoef(life, rate)[0, 1]),
        "mean strength": float(np.mean(strength["life"])),
        "deviation of strength": float(np.std(strength["life"])),
        "deviation of strength from rate": float(np.std(strength["rate"])),
        "difference of strengths": float(np.std(strength["life"] - strength["rate"])),
    }


def two_stresses(quantity: str) -> dict:
    """V2: whether a cast has the same ratio at 207 and 241 MPa. The mean square of the differences,
    each over what repeated tests would give, is an F ratio."""
    value, groups = QUANTITIES[quantity], cells(bars())
    scatter, differences, pairs = repeats(quantity), [], []
    for (cast, condition, stress), low in groups.items():
        high = groups.get((cast, condition, 241.0))
        if stress != 207 or high is None:
            continue
        pairs.append([np.mean([value(bar) for bar in cell]) for cell in (low, high)])
        differences.append((pairs[-1][0] - pairs[-1][1]) / math.sqrt(1 / len(low) + 1 / len(high)))
    ratio = float(np.mean(np.square(differences))) / scatter.deviation**2
    limit = float(stats.f.ppf(LEVEL, len(differences), scatter.freedom))
    return {
        "pairs": len(differences),
        "F": ratio,
        "limit": limit,
        "correlation": float(np.corrcoef(np.transpose(pairs))[0, 1]),
        "agrees": ratio <= limit,
    }


def first_factors(condition: str, stress: float) -> dict[str, float]:
    """The scatter factor of each cast from its first test in the file."""
    groups = cells(bars())
    return {
        cast: cell[0].scatter_factor
        for (cast, state, level), cell in groups.items()
        if (state, level) == (condition, stress)
    }


def untested_cast(condition: str) -> list[dict]:
    """V3: each cast in turn is the untested one, with its test at 207 MPa, and the other casts have
    their tests at 241 MPa. For each rank: the casts above it, the count that the theorem allows on
    average, and the 95 % point."""
    tested, next_ones = first_factors(condition, 241), first_factors(condition, 207)
    ranks = []
    for j in range(len(tested) - 1):
        above = sum(
            factor > sorted((x for name, x in tested.items() if name != cast), reverse=True)[j]
            for cast, factor in next_ones.items()
            if len(tested) - (cast in tested) > j
        )
        chance = min(1.0, (j + 1) / len(tested))
        limit = int(stats.binom.ppf(LEVEL, len(next_ones), chance))
        ranks.append(
            {
                "above": int(above),
                "expected": len(next_ones) * chance,
                "limit": limit,
                "agrees": above <= limit,
            }
        )
    return ranks


def tubes() -> dict:
    """V4: the mean life at the von Mises stress over the life of each tube, against the highest
    scatter factor of the bars of the other casts."""
    factors = {
        row["tube"]: float(mean_life(float(row["mises"]))) / float(row["life"])
        for row in table("tubes")
    }
    highest = max(bar.scatter_factor for bar in bars() if bar.cast != REFERENCE_TUBE)
    own = [bar.scatter_factor for bar in bars() if bar.cast == REFERENCE_TUBE]
    above = [name for name, factor in factors.items() if factor > highest]
    return {
        "factors": factors,
        "highest of bars": highest,
        "of the bars of the same cast": own,
        "above": above,
        "agrees": not above,
    }


def cycle_groups() -> dict[tuple[str, bool, float], list[float]]:
    """The logarithms of the lives in cycles of a cast, for fast or slow strain and each hold."""
    found = defaultdict(list)
    for row in table("cycles"):
        key = row["cast"], float(row["rate"]) > 1e-3, float(row["hold"])
        found[key].append(math.log(float(row["life"])))
    return dict(found)


def holds(draws: int = 20000, seed: int = 9) -> list[dict]:
    """V5: the damage of a hold in the cast 9T2796 over that in another cast, against the ratios of
    the lives and of the ductilities in the bars. The intervals hold the scatter of repeated tests.
    Where a cast lives as long with the hold as without, no upper end of the interval exists."""
    groups, rng = cycle_groups(), np.random.default_rng(seed)
    scatter = Repeats.of(groups.values()).deviation
    of_cast = defaultdict(list)
    for bar in bars():
        of_cast[bar.cast].append(bar)

    def damage(cast: str, fast: bool, hold: float) -> tuple[float, np.ndarray]:
        lives = [groups[cast, fast, held] for held in (hold, 0.0)]
        centre = [np.mean(life) for life in lives]
        with_hold, without = (
            middle + scatter / math.sqrt(len(life)) * rng.standard_normal(draws)
            for middle, life in zip(centre, lives, strict=True)
        )
        drawn = np.exp(-with_hold) - np.exp(-without)
        return math.exp(-centre[0]) - math.exp(-centre[1]), np.maximum(drawn, 0)

    rows = []
    for (cast, fast, hold), lives in groups.items():
        if cast == REFERENCE_TUBE or not hold or (REFERENCE_TUBE, fast, hold) not in groups:
            continue
        ours, our_draws = damage(REFERENCE_TUBE, fast, hold)
        other, other_draws = damage(cast, fast, hold)
        with np.errstate(divide="ignore", invalid="ignore"):
            ratios = np.where(other_draws > 0, our_draws / other_draws, np.inf)
        low, high = np.quantile(ratios, [(1 - LEVEL) / 2, (1 + LEVEL) / 2], method="nearest")
        limits, wide = {}, []
        for name in ("life", "ductility"):
            mine, theirs = (
                [QUANTITIES[name](bar) for bar in of_cast[c]] for c in (REFERENCE_TUBE, cast)
            )
            step = 1.96 * repeats(name).deviation * math.sqrt(1 / len(mine) + 1 / len(theirs))
            middle = np.mean(theirs) - np.mean(mine)
            limits[name] = math.exp(middle)
            wide += [math.exp(middle - step), math.exp(middle + step)]
        rows.append(
            {
                "cast": cast,
                "hold": hold,
                "strain rate": 4e-3 if fast else 4e-5,
                "tests": len(lives),
                "damage ratio": ours / other,
                "from": float(low),
                "to": float(high) if math.isfinite(high) else None,
                "ratio of lives": limits["life"],
                "ratio of ductilities": limits["ductility"],
                "limits with scatter": [min(wide), max(wide)],
                "agrees": bool(low <= max(wide) and high >= min(wide)),
            }
        )
    return rows


def long_tests(stress: float = 69) -> list[dict]:
    """V6: the creep rate of a cast over that of 9T2796 in the long tests, against the same ratio in
    the short ones."""
    scatter, short, long = repeats("rate").deviation, defaultdict(list), defaultdict(list)
    for bar in bars():
        short[bar.cast].append(QUANTITIES["rate"](bar))
    for row in table("long"):
        if float(row["stress"]) == stress:
            long[row["cast"]].append(math.log(float(row["rate"])))
    rows = []
    for cast in sorted(set(long) - {REFERENCE_TUBE}):
        groups = [long[cast], long[REFERENCE_TUBE], short[cast], short[REFERENCE_TUBE]]
        means = [np.mean(group) for group in groups]
        allowed = scatter * math.sqrt(sum(1 / len(group) for group in groups))
        apart = (means[0] - means[1] - means[2] + means[3]) / allowed
        rows.append(
            {
                "cast": cast,
                "long": math.exp(means[0] - means[1]),
                "short": math.exp(means[2] - means[3]),
                "deviations apart": float(apart),
                "agrees": bool(abs(apart) <= stats.t.ppf((1 + LEVEL) / 2, repeats("rate").freedom)),
            }
        )
    return rows
