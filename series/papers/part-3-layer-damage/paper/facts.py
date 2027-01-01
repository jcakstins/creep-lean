"""Numbers that more than one section quotes, each worked out once from the stored results."""

from __future__ import annotations

import math
from dataclasses import dataclass

from paperkit import (
    Context,
    sig,
)


def signed(value: float, digits: int = 2) -> str:
    """`value` to `digits` significant figures with a true minus sign."""
    return sig(value, digits).replace("-", "\u2212")


def span(values, digits: int = 2) -> str:
    """The range of `values` in words: "1.4 to 2.3"."""
    low, high = signed(min(values), digits), signed(max(values), digits)
    return low if low == high else f"{low} to {high}"


def upper(value: float, digits: int = 2) -> str:
    """A positive `value` to `digits` significant figures, rounded up: for "at most"."""
    unit = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.ceil(value / unit) * unit, digits)


@dataclass(frozen=True)
class Facts:
    tests: int
    pairs: int
    pairs_deeper_when_slower: int
    pairs_at_two_stresses: int  # the two tests of a pair were at different stresses
    rate_ratios: list[float]  # faster over slower, for pairs interrupted at one strain
    depth_ratios: list[float]  # slower over faster
    full: list[dict]  # the treatments with six or more tests
    earliest: dict  # the test interrupted at the smallest creep strain
    surface_factors: list[float]  # damage rate at the surface over that of a uniform layer
    surface_stress_factors: list[float]  # the same for the steady-state stress
    crack_depths: list[float]  # mean crack depths of the tests, µm
    carburised_depths: list[float]  # of the four treatments, µm
    deepest_through: list[float]  # % creep strain: least at which the deepest crack was through
    lag_at_test_stress: list[float]  # % strain, High Mn layers hardened under 240 MPa
    lag_at_low_stress: list[float]  # % strain, under 100 MPa
    precarburised: list[float]  # % strain, start over-strain of the layer in Part II's cases
    cases: int  # of Part II with a layer stronger than its weakest value
    weaker_cases: int  # of Part II with that weakest value; in all of them the layer sheds load
    more: list[float]  # % strain, (start stress of the layer - load) / E, where the layer sheds
    more_at_test_stress: list[float]  # the same at 240 MPa
    more_when_steady: list[float]  # the same where the layer starts below its steady stress
    modulus_ratio: float  # layer over bulk
    formed_stiffer: dict[float, list[float]]  # % strain, by load: final lag with that ratio
    more_when_steady_stiffer: list[float]  # % strain, limits of more_when_steady with that ratio


def facts(paper: Context) -> Facts:
    results = paper.results
    rows = results["cracking_against_strain"]["rows"]
    pairs = [pair for row in rows for pair in row["same_strain_pairs"]]
    tests = [test for row in rows for test in row["tests"]]
    service = results["carburised_in_service"]["rows"]
    earlier = paper.sources.earlier(2)
    weakest = earlier["published_tests"]["earlier_value"]["strength_ratio"]
    cases = [row for row in earlier["cases"]["rows"] if row["strength_ratio"] > weakest + 1e-9]
    weaker = [row for row in earlier["cases"]["rows"] if row not in cases]
    assert all(row["layer_sheds"] for row in weaker)
    more = [
        (row["load"], 100 * (row["start_stresses"][1] - row["load"]) / results["modulus"])
        for row in cases
        if row["layer_sheds"]
    ]
    gains = [row for row in cases if not row["layer_sheds"]]
    lags = [100 * r["lag_bound"] for r in service if r["load"] == 240.0]
    ratio = results["modulus_ratio"]
    assert math.isclose(ratio, earlier["cases"]["modulus_ratio"])
    formed_stiffer = {
        load: [
            100 * lag["final"]
            for row in service
            if row["load"] == load
            for lag in row["lag_with_layer_modulus"].values()
        ]
        for load in (100.0, 240.0)
    }
    # with both layers steady: from (start - load) / (layer's modulus), if the lag of the layer
    # formed under load has its least value, to the sum of @eq:difference with its largest
    in_percent = 100 / results["modulus"]
    steady_stiffer = [
        in_percent * value
        for row in gains
        for start, steady in ((row["start_stresses"][1], row["steady_stresses"][1]),)
        for value in (
            (start - row["load"]) / ratio,
            (start - steady) / ratio + steady - row["load"],
        )
    ]
    return Facts(
        tests=results["tests"],
        pairs=len(pairs),
        pairs_deeper_when_slower=sum(pair["depth_ratio"] > 1.0 for pair in pairs),
        pairs_at_two_stresses=sum(len(set(pair["stresses"])) == 2 for pair in pairs),
        rate_ratios=[pair["rate_ratio"] for pair in pairs],
        depth_ratios=[pair["depth_ratio"] for pair in pairs],
        full=[row for row in rows if len(row["tests"]) >= 6],
        earliest=min(tests, key=lambda test: test["creep_strain"]),
        surface_factors=[
            factor
            for row in results["uniform_layer_damage"]["rows"]
            for factor in row["damage_rate_factor"]
        ],
        surface_stress_factors=[
            factor
            for row in results["uniform_layer_damage"]["rows"]
            for factor in row["surface_over_mean_strength"]
        ],
        crack_depths=[1000 * test["mean_crack"] for test in tests],
        carburised_depths=[1000 * row["carburised_depth"] for row in rows],
        deepest_through=[
            min(
                test["creep_strain"]
                for test in row["tests"]
                if test["deepest_crack"] >= row["carburised_depth"]
            )
            for row in rows
        ],
        lag_at_test_stress=lags,
        lag_at_low_stress=[100 * r["lag_bound"] for r in service if r["load"] == 100.0],
        precarburised=[
            in_percent * (row["start_stresses"][1] - row["steady_stresses"][1]) / ratio
            for row in cases
        ],
        cases=len(cases),
        weaker_cases=len(weaker),
        more=[strain for _, strain in more],
        more_at_test_stress=[strain for load, strain in more if load == 240.0],
        more_when_steady=[
            100 * (row["start_stresses"][1] - row["load"]) / results["modulus"] for row in gains
        ],
        modulus_ratio=ratio,
        formed_stiffer=formed_stiffer,
        more_when_steady_stiffer=steady_stiffer,
    )
