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
from scipy import optimize, stats

LIFE_EXPONENT = 7.55519
RATE_EXPONENT = 9.70335
REFERENCE_TUBE = "796"
LEVEL = 0.95
NODES = 40  # of the integration over one life in cycles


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


@dataclass(frozen=True)
class HoldDamage:
    """The damage of a hold in one cast, `1 / N - 1 / N0`. The logarithms of `N` and `N0`, the
    lives in cycles with and without the hold, are normal with these means and deviations."""

    with_hold: tuple[float, float]
    without: tuple[float, float]

    @property
    def middle(self) -> float:
        return math.exp(-self.with_hold[0]) - math.exp(-self.without[0])

    @property
    def share_without_damage(self) -> float:
        """The probability that the life with the hold is not the shorter one."""
        (life, wide), (free, apart) = self.with_hold, self.without
        return float(stats.norm.cdf((life - free) / math.hypot(wide, apart)))

    def share_below(self, damage: np.ndarray) -> np.ndarray:
        """The probability that the damage is at most a value that is not negative: the mean over
        the life without the hold, by the rule of Gauss and Hermite."""
        (life, wide), (free, apart) = self.with_hold, self.without
        places, weights = np.polynomial.hermite_e.hermegauss(NODES)
        rate = damage[..., None] + np.exp(-free - apart * places)
        return stats.norm.cdf((life + np.log(rate)) / wide) @ (weights / weights.sum())

    def nodes(self) -> tuple[np.ndarray, np.ndarray]:
        """Values of the damage where it is positive, with their probabilities. `apart` is the
        logarithm of `N0 / N`, and the cube puts nodes close to the damage 0."""
        (life, wide), (free, width) = self.with_hold, self.without
        both, middle = math.hypot(wide, width), free - life
        places, weights = np.polynomial.legendre.leggauss(5 * NODES)
        unit, top = (places + 1) / 2, max(middle + 9 * both, 9 * both)
        apart = top * unit**3
        share = weights / 2 * 3 * top * unit**2 * stats.norm.pdf(apart, middle, both)
        z, other = np.polynomial.hermite_e.hermegauss(NODES)
        mean = life - (apart - middle) * wide**2 / both**2
        lives = mean[:, None] + wide * width / both * z
        damage = -np.exp(-lives) * np.expm1(-apart)[:, None]
        return damage, share[:, None] * other / other.sum()


def ratio_quantile(ours: HoldDamage, other: HoldDamage, share: float) -> float:
    """The quantile of the ratio of two independent damages, by integration. A negative damage
    counts as 0, and a ratio to the damage 0 is infinite."""
    if 1 - other.share_without_damage <= share:
        return math.inf
    damage, weights = other.nodes()

    def excess(logarithm: float) -> float:
        return float((ours.share_below(math.exp(logarithm) * damage) * weights).sum()) - share

    return math.exp(optimize.brentq(excess, math.log(1e-9), math.log(1e9), xtol=1e-12))


def hold_damages() -> dict[tuple[str, bool, float], HoldDamage]:
    """The damage of each hold in each cast, with the scatter of repeated fatigue tests."""
    groups = cycle_groups()
    scatter = Repeats.of(groups.values()).deviation

    def spread(lives: list[float]) -> tuple[float, float]:
        return float(np.mean(lives)), scatter / math.sqrt(len(lives))

    return {
        (cast, fast, hold): HoldDamage(spread(lives), spread(groups[cast, fast, 0.0]))
        for (cast, fast, hold), lives in groups.items()
        if hold
    }


def holds() -> list[dict]:
    """V5: the damage of a hold in the cast 9T2796 over that in another cast, against the ratios of
    the lives and of the ductilities in the bars. The intervals hold the scatter of repeated tests.
    An interval has no upper end if the other cast lives as long with the hold as without in more
    than the share of the repeated tests that lies above the interval."""
    groups, damages = cycle_groups(), hold_damages()
    of_cast = defaultdict(list)
    for bar in bars():
        of_cast[bar.cast].append(bar)
    rows = []
    for (cast, fast, hold), other in damages.items():
        if cast == REFERENCE_TUBE or (REFERENCE_TUBE, fast, hold) not in damages:
            continue
        ours = damages[REFERENCE_TUBE, fast, hold]
        low, high = (ratio_quantile(ours, other, (1 + side * LEVEL) / 2) for side in (-1, 1))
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
                "tests": len(groups[cast, fast, hold]),
                "damage ratio": ours.middle / other.middle,
                "from": low,
                "to": high if math.isfinite(high) else None,
                "share without damage": other.share_without_damage,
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
