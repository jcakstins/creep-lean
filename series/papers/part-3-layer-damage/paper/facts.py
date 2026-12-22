"""Numbers that more than one section quotes, each worked out once from the stored results."""

from __future__ import annotations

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


@dataclass(frozen=True)
class Facts:
    tests: int
    pairs: int
    pairs_deeper_when_slower: int
    rate_ratios: list[float]  # faster over slower, for pairs interrupted at one strain
    depth_ratios: list[float]  # slower over faster
    full: list[dict]  # the treatments with six or more tests
    earliest: dict  # the test interrupted at the smallest creep strain
    surface_factors: list[float]  # damage rate at the surface over that of a uniform layer
    surface_stress_factors: list[float]  # the same for the steady-state stress
    crack_depths: list[float]  # mean crack depths of the tests, µm
    carburised_depths: list[float]  # of the four treatments, µm
    deepest_through: list[float]  # % creep strain: least at which the deepest crack was through
    lag_at_test_stress: list[float]  # % strain, layer hardened under 240 MPa
    lag_at_low_stress: list[float]  # % strain, under 100 MPa
    precarburised: list[float]  # % strain, start over-strain of the layer in Part II's cases
    specimen_over_plant: float  # % strain: largest over-strain plus largest lag at 240 MPa


def facts(paper: Context) -> Facts:
    results = paper.results
    rows = results["cracking_against_strain"]["rows"]
    pairs = [pair for row in rows for pair in row["same_strain_pairs"]]
    tests = [test for row in rows for test in row["tests"]]
    service = results["carburised_in_service"]["rows"]
    earlier = paper.sources.earlier(2)
    weakest = earlier["published_tests"]["earlier_value"]["strength_ratio"]
    over_strains = [
        100 * row["layer_over_strain"]
        for row in earlier["cases"]["rows"]
        if row["strength_ratio"] > weakest + 1e-9
    ]
    lags = [100 * r["lag_bound"] for r in service if r["load"] == 240.0]
    return Facts(
        tests=results["tests"],
        pairs=len(pairs),
        pairs_deeper_when_slower=sum(pair["depth_ratio"] > 1.0 for pair in pairs),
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
        precarburised=over_strains,
        specimen_over_plant=max(over_strains) + max(lags),
    )
