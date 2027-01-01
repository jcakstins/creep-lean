"""The tables of tests, and the comparisons by a second route or by hand."""

import math
import statistics

import numpy as np
import pytest

from part9 import steel
from part9.component import PointDamage
from part9.population import (
    drawn,
    failures,
    least_scatter,
    scatter,
    share_above,
    share_beyond,
    share_that_fails,
)


def test_the_tables_hold_the_tests_that_the_plan_names():
    tests = steel.bars()
    assert (len(tests), len({bar.cast for bar in tests})) == (83, 20)
    assert {bar.stress for bar in tests} == {207, 241}
    assert len(steel.table("tubes")) == 10


def test_mean_laws_by_hand():
    # ln 207 = 5.33272. Life: 45.72878 - 7.55519 * 5.33272 = 5.43907. Rate: -55.20052 + 51.74525.
    assert steel.mean_life(207) == pytest.approx(math.exp(5.43907), rel=1e-3)
    assert steel.mean_rate(207) == pytest.approx(math.exp(-3.45527), rel=1e-3)


def test_the_ratios_of_a_bar_by_hand():
    bar = next(b for b in steel.bars() if (b.cast, b.condition) == ("086", "received"))
    assert (bar.stress, bar.life, bar.rate) == (207, 331.8, 0.014)
    # 331.8 h over 230.2 h, and 331.8 h * 0.014 % / h = 4.645 % over 230.2 * 0.031579 = 7.270 %
    assert bar.life_ratio == pytest.approx(1.4413, rel=1e-3)
    assert bar.ductility_ratio == pytest.approx(0.6390, rel=1e-3)
    assert bar.scatter_factor == pytest.approx(1.565, rel=1e-3)


def test_repeated_tests_from_all_pairs():
    """The sum of squares about the mean is the sum over all pairs over their number of tests."""
    groups = [[1.0, 2.0, 4.0], [3.0, 5.0], [7.0]]
    squares = (1 + 4 + 9) / 3 + 4 / 2
    found = steel.Repeats.of(groups)
    assert (found.deviation, found.freedom) == (pytest.approx(math.sqrt(squares / 3)), 3)


def test_one_strength_by_the_standard_library():
    rows = [row for row in steel.table("laws") if row["cast"] != "807"]
    life = [math.log(float(row["life"])) for row in rows]
    rate = [math.log(float(row["rate"])) for row in rows]
    found = steel.one_strength()
    assert found["ratio"] == pytest.approx(statistics.pstdev(life) / statistics.pstdev(rate))
    assert found["correlation"] == pytest.approx(statistics.correlation(life, rate))
    # the slopes of the two regression lines are the ratio times and over the correlation
    correlation = -statistics.correlation(life, rate)
    slopes = [found["ratio"] * correlation, found["ratio"] / correlation]
    assert found["slopes"] == pytest.approx(slopes)
    # one strength gives the ratio of the exponents: 7.55519 / 9.70335
    assert found["ratio of exponents"] == pytest.approx(0.77862, rel=1e-4)


@pytest.mark.parametrize("quantity", ["life", "ductility"])
def test_two_stresses_from_the_sums_of_squares(quantity: str):
    """The square of the difference of two stresses, over its share of the variance, is the sum of
    squares about the common mean less the sums about the two means."""
    ratio = {"life": lambda bar: bar.life_ratio, "ductility": lambda bar: bar.ductility_ratio}
    groups: dict[tuple[str, str], dict[float, list[float]]] = {}
    for bar in steel.bars():
        group = groups.setdefault((bar.cast, bar.condition), {})
        group.setdefault(bar.stress, []).append(math.log(ratio[quantity](bar)))

    def squares(values: list[float]) -> float:
        return len(values) * statistics.pvariance(values)

    within = [values for group in groups.values() for values in group.values()]
    freedom = sum(len(values) - 1 for values in within)
    between = [
        squares([x for values in group.values() for x in values])
        - sum(map(squares, group.values()))
        for group in groups.values()
        if len(group) == 2
    ]
    found = steel.two_stresses(quantity)
    assert (found["pairs"], freedom) == (33, 11)
    assert found["F"] == pytest.approx(
        statistics.mean(between) / (sum(map(squares, within)) / freedom)
    )
    assert found["limit"] == pytest.approx(2.56, abs=0.02)  # tables of F: 33 and 11 degrees


def test_a_long_test_by_hand():
    found = next(row for row in steel.long_tests() if row["cast"] == "544")
    # at 69 MPa: 2.0e-6 over the geometric mean of 1.7e-6 and 1.25e-6 % per hour
    assert found["long"] == pytest.approx(2.0 / math.sqrt(1.7 * 1.25))
    # the short tests of the two casts, at 207 and 241 MPa, over the mean law at each stress
    step = (241 / 207) ** 9.70335
    of_544 = statistics.geometric_mean([0.017, 0.19 / step, 0.022, 0.19 / step])
    of_796 = statistics.geometric_mean([0.032, 0.045, 0.061, 0.044 / step, 0.35 / step])
    assert found["short"] == pytest.approx(of_544 / of_796)


@pytest.mark.parametrize("condition", ["received", "reannealed"])
def test_untested_casts_from_their_places(condition: str):
    """A cast is above the factor of rank j if at most j of the other casts are as high as it."""
    tested, next_ones = steel.first_factors(condition, 241), steel.first_factors(condition, 207)
    places = [
        sum(factor <= x for other, x in tested.items() if other != cast)
        for cast, factor in next_ones.items()
    ]
    for j, rank in enumerate(steel.untested_cast(condition)):
        assert rank["above"] == sum(place <= j for place in places)


def test_the_life_of_a_tube_by_hand():
    # von Mises stress for hoop 151 and axial 75 MPa: sqrt(151^2 - 151 * 75 + 75^2) = 130.8 MPa
    row = next(row for row in steel.table("tubes") if row["tube"] == "BWTR-2")
    hoop, axial = float(row["hoop"]), float(row["axial"])
    assert float(row["mises"]) == pytest.approx(
        math.hypot(hoop - axial / 2, axial * 0.75**0.5), 0.01
    )
    # ln 130 = 4.86753, so the mean life is exp(45.72878 - 36.77512) = 7736 h, over 1713 h
    assert steel.tubes()["factors"]["BWTR-2"] == pytest.approx(4.516, rel=1e-3)


def test_the_damage_of_a_hold_by_hand():
    row = next(r for r in steel.holds() if r["cast"] == "845" and r["hold"] == 60)
    # 796: 305 cycles with the hold, sqrt(851 * 1105) = 969.7 without; 845: 767 and 1733.8
    by_hand = (1 / 305 - 1 / 969.7) / (1 / 767 - 1 / 1733.8)
    assert row["damage ratio"] == pytest.approx(by_hand, rel=1e-3)


def drawn_damage(hold: steel.HoldDamage, rng: np.random.Generator, n: int) -> np.ndarray:
    return np.maximum(
        np.exp(-rng.normal(*hold.with_hold, n)) - np.exp(-rng.normal(*hold.without, n)), 0
    )


@pytest.mark.parametrize(
    "cast, fast, hold", [("807", False, 60), ("813", False, 60), ("845", True, 10)]
)
def test_the_interval_of_a_hold_is_that_of_drawn_lives(cast, fast, hold):
    """The share of drawn ratios below an end of the interval is that of the end, within four
    standard errors of 400,000 draws."""
    damages, rng, n = steel.hold_damages(), np.random.default_rng(1), 400_000
    ours, other = damages[steel.REFERENCE_TUBE, fast, hold], damages[cast, fast, hold]
    mine, theirs = drawn_damage(ours, rng, n), drawn_damage(other, rng, n)
    for share in (0.025, 0.5, 0.975):
        end = steel.ratio_quantile(ours, other, share)
        below = np.mean((theirs > 0) & (mine <= end * theirs))
        assert abs(below - share) < 4 * math.sqrt(share * (1 - share) / n)
    empty = other.share_without_damage
    assert abs(np.mean(theirs == 0) - empty) < 4 * math.sqrt(empty * (1 - empty) / n)


def test_an_interval_has_an_upper_end_if_the_other_cast_has_damage_often_enough():
    for row in steel.holds():
        assert (row["to"] is None) == (row["share without damage"] >= (1 - steel.LEVEL) / 2)


def test_the_ends_do_not_depend_on_the_nodes(monkeypatch):
    damages = steel.hold_damages()
    ends = []
    for nodes in (20, steel.NODES):
        monkeypatch.setattr(steel, "NODES", nodes)
        ends.append(
            steel.ratio_quantile(damages["796", False, 60], damages["807", False, 60], 0.975)
        )
    assert ends[0] == pytest.approx(ends[1], rel=1e-5)


def power_of_time(power: float) -> PointDamage:
    times = np.geomspace(1e-6, 1e6, 4001)
    return PointDamage(times, 0.1 * times**power)


def test_scatter_of_a_power_of_time():
    """Four casts by hand: ln k = ±1 and ln y = ±1/2 with all signs, and damage as the fourth root
    of time, so the variance is 1/16 + (9/16) (1/4) = 13/64."""
    casts = np.exp([[a, b / 2] for a in (1, -1) for b in (1, -1)])
    found = scatter(power_of_time(0.25), 1.0, casts)
    for name in ("deviation", "from the weights", "without the link"):
        assert found[name] == pytest.approx(math.sqrt(13 / 64), rel=1e-4), name
    assert found["limit"] == pytest.approx(math.sqrt(5 / 4))


def test_least_scatter_against_a_search():
    """The logarithms (0, 1), (1, 0) and (2, 2) have the variances 2/3 and the covariance 1/3, so
    the least scatter is at the weight 1/2. Other casts are compared with all weights on a grid."""
    by_hand = least_scatter(np.exp([[0, 1], [1, 0], [2, 2]]))
    assert by_hand["weight of life"] == pytest.approx(1 / 2)
    assert by_hand["deviation"] == pytest.approx(math.sqrt(1 / 2))
    casts = drawn(
        50, np.zeros(2), np.array([[1, -0.4], [-0.4, 0.3]]), math.inf, np.random.default_rng(4)
    )
    found = least_scatter(casts)
    weights = np.linspace(-1, 2, 3001)
    deviations = [np.std(w * np.log(casts[:, 0]) + (1 - w) * np.log(casts[:, 1])) for w in weights]
    assert found["weight of life"] == pytest.approx(weights[np.argmin(deviations)], abs=1e-3)
    # the grid misses the least weight by up to 0.0005, which adds less than 1e-5 to the deviation
    assert min(deviations) - 1e-5 < found["deviation"] <= min(deviations)


def test_drawn_casts_have_the_asked_deviations_and_the_allowed_share():
    rng, covariance = np.random.default_rng(3), np.array([[0.25, -0.2], [-0.2, 1.0]])
    casts = drawn(200_000, np.zeros(2), covariance, math.inf, rng)
    np.testing.assert_allclose(np.cov(np.log(casts).T), covariance, atol=0.01)
    found = share_above({"root": (power_of_time(0.5), 1.0)}, 19, casts)
    # ten thousand groups: a share of 0.05 has a standard error of 0.0022
    assert found["shares"]["scatter factor itself"] == pytest.approx(0.05, abs=0.01)
    assert found["shares"]["root"] <= found["shares"]["any of them"] <= 0.05 + 0.01


def test_failures_of_a_power_of_time():
    """Damage 0.1 sqrt(t) and the exponents n = 10 and m = 8: the damage of a cast is
    0.1 S^(10/2 - 8) = 0.1 S^-3, so it fails below S = 0.1^(1/3) = 0.4642."""
    strength = np.array([0.46, 0.47, 1.0, 3.0])
    found = failures(power_of_time(0.5), 1.0, strength, 8.0, 10.0)
    assert found["failed"] == 0.25
    assert found["low"] == pytest.approx(0.1 ** (1 / 8), rel=1e-4)
    assert found["high"] == pytest.approx(0.1**-0.5, rel=1e-4)


def test_share_beyond_two_limits():
    """One standard deviation below the mean and two above: 0.158655 + 0.022750 from tables of the
    normal distribution."""
    found = share_beyond(math.exp(0.3 - 0.5), math.exp(0.3 + 2 * 0.5), 0.3, 0.5)
    assert found == pytest.approx(0.158655 + 0.022750, abs=1e-6)


def test_links_by_hand():
    """Three casts and damage as the time: the creep strain is 0.1 y / k, so 0.5, 1 and 2 here. The
    ductilities 1.5, 0.8 and 3 are paired so that the second cast fails. Of the nine pairs three
    fail: 1 with 0.8, and 2 with 1.5 and 0.8. The worst link has two failures, for example at the
    level 0.8, which two strains pass and one ductility does not, or at the level 1.5: 1 + 2."""
    strain, ductility = np.array([0.5, 1, 2]), np.array([1.5, 0.8, 3])
    casts = np.stack([0.1 * ductility / strain, ductility], axis=1)
    found = share_that_fails(power_of_time(1.0), 1.0, casts)
    assert found["own link"] == pytest.approx(1 / 3)
    assert found["no link"] == pytest.approx(3 / 9)
    assert found["worst link"] == pytest.approx(2 / 3)
