"""Numbers that more than one section quotes, each worked out once from the stored results."""

from __future__ import annotations

import math
from dataclasses import dataclass

from paperkit import (
    Context,
    sig,
)

# The keys under which study.py stores the three exponential factors. Its names for the two
# pairs of Spindler's constants say which goes with a ductility that depends on rate. That
# attribution could not be verified (the source was not read, and two reviews disagree on
# which steel each pair belongs to), so the paper names the pairs by their values alone.
SPINDLER_LOW = "ductility depends on rate"  # p = 2.38, q = 1.04
SPINDLER_HIGH = "ductility does not depend on rate"  # p = 0.15, q = 1.25
RICE_TRACEY = "Rice and Tracey"  # p = 0, q = 1


def signed(value: float, digits: int = 2) -> str:
    """`value` to `digits` significant figures with a true minus sign."""
    return sig(value, digits).replace("-", "\u2212")


def span(values, digits: int = 2) -> str:
    """The range of `values` in words: "1.4 to 2.3"."""
    low, high = signed(min(values), digits), signed(max(values), digits)
    return low if low == high else f"{low} to {high}"


@dataclass(frozen=True)
class Factor:
    """A published multiaxial ductility factor at the free surface of the tube, and the hoop
    creep strain at which it puts cracking through the layer."""

    name: str
    form: str  # the factor in Typst maths, with T for the triaxiality
    value: float  # at the free surface
    hoop_strain: list[float]  # %, one for each tube and treatment
    uniaxial: float = 1.0  # what the form gives in uniaxial tension
    key: str = ""  # the key of study.py, for a factor it stores


@dataclass(frozen=True)
class Facts:
    wall: float  # mm
    radius_ratios: list[float]
    creep_exponent: float
    shapes: list[dict]  # every tube, layer and profile shape: one row of steady-state numbers
    layered_runs: list[dict]  # solver runs with a layer
    plain_runs: list[dict]  # solver runs without one
    factors: list[Factor]  # in the order of their value at the free surface
    diffusion: tuple[float, float]  # two forms for cavity growth by diffusion, left out
    geometry: list[float]  # hoop strain of the surface over equivalent strain at the depth
    uniaxial_strain: list[float]  # % creep strain at which the mean crack reaches the depth
    deepest_strain: list[float]  # % creep strain of the first test with a crack beyond it
    reference_stress: float
    ductility_reduction: float

    def over(self, key: str) -> list[float]:
        return [row[key] for row in self.shapes]

    def lags(self) -> list[float]:
        """% strain by which the surface layer ends behind what the diameter records."""
        return [100 * case["surface_lag_end"] for run in self.layered_runs for case in run]

    def highest_triaxiality(self) -> float:
        """The highest triaxiality the solver saw at the surface before the steady state."""
        runs = self.layered_runs + self.plain_runs
        return max(case["surface_triaxiality_largest"] for run in runs for case in run)

    def excess_at_depth(self) -> float:
        """The most by which a stored factor at the carburised depth exceeds its value at the
        free surface, as a fraction, over the tubes, the layers and the shapes."""
        return max(
            shape["depth_factor"][factor.key] / factor.value - 1.0
            for shape in self.shapes
            for factor in self.factors
            if factor.key
        )

    def stored(self, key: str) -> Factor:
        """A factor that study.py stores, by its key there."""
        return next(factor for factor in self.factors if factor.key == key)

    def hoop_strains(self) -> list[float]:
        """Every predicted hoop strain: all the factors, tubes and treatments."""
        return [strain for factor in self.factors for strain in factor.hoop_strain]


def _factors(results: dict) -> list[Factor]:
    """The published factors at the stress state of the free surface. The three exponential
    ones are stored by study.py; the others are evaluated here from their published forms,
    with the triaxiality and the creep exponent of the stored results."""
    steady = results["steady_state"]
    triaxiality = steady["surface_triaxiality"]
    exponent = (results["creep_exponent"] - 0.5) / (results["creep_exponent"] + 0.5)
    cracking = results["cracking_in_a_tube"]["rows"]

    def stored(name: str, key: str, form: str) -> Factor:
        strains = [row["hoop_strain"][key] for row in cracking]
        return Factor(name, form, steady["surface_factor"][key], strains, key=key)

    def evaluated(name: str, form: str, value: float, uniaxial: float = 1.0) -> Factor:
        # the product of study.py's cracking_in_a_tube, with this factor in place of Spindler's
        strains = [
            row["strain_over_ductility"] * value * row["uniaxial_strain"] for row in cracking
        ]
        return Factor(name, form, value, strains, uniaxial)

    def kim(t: float) -> float:
        return 1.609 * math.exp(-1.5 * t) + 0.162

    factors = [
        stored("Spindler, $p = 2.38$, $q = 1.04$", SPINDLER_LOW, "@eq:spindler"),
        evaluated(
            "Cocks and Ashby",
            "$sinh(2 k \\/ 3) \\/ sinh(2 k T)$",
            math.sinh(2 * exponent / 3) / math.sinh(2 * exponent * triaxiality),
        ),
        evaluated("Manjoine, first form", "$1 \\/ (3 T)$", 1 / (3 * triaxiality)),
        evaluated("Manjoine, second form", "$2^(1 - 3 T)$", 2 ** (1 - 3 * triaxiality)),
        stored("Spindler, $p = 0.15$, $q = 1.25$", SPINDLER_HIGH, "@eq:spindler"),
        evaluated(
            "Wen and Tu",
            "$exp(2 k \\/ 3 - 2 k T)$",
            math.exp(2 * exponent / 3 - 2 * exponent * triaxiality),
        ),
        stored("Rice and Tracey", RICE_TRACEY, "$exp(1 \\/ 2 - 3 T \\/ 2)$"),
        evaluated(
            "Kim et al.",
            "$1.609 exp(-3 T \\/ 2) + 0.162$",
            kim(triaxiality),
            uniaxial=kim(1 / 3),
        ),
    ]
    return sorted(factors, key=lambda factor: factor.value)


def _diffusion(steady: dict) -> tuple[float, float]:
    """The two forms for cavity growth by diffusion at the free surface: the von Mises stress
    over the largest principal stress, and two thirds of the von Mises stress over the
    largest principal stress less the mean stress."""
    principal, mean = steady["surface_principal_ratio"], steady["surface_triaxiality"]
    return 1 / principal, 2 / (3 * (principal - mean))


def _deepest(earlier: dict, conditions: set[str]) -> list[float]:
    """For each treatment, the lowest creep strain (%) of a sectioned test of Part III whose
    deepest crack is at or beyond the carburised depth."""
    return [
        min(
            test["creep_strain"]
            for test in row["tests"]
            if test["deepest_crack"] >= row["carburised_depth"]
        )
        for row in earlier["cracking_against_strain"]["rows"]
        if row["condition"] in conditions
    ]


def facts(paper: Context) -> Facts:
    results = paper.results
    steady = results["steady_state"]
    runs = results["before_the_steady_state"]["rows"]
    cracking = results["cracking_in_a_tube"]["rows"]
    return Facts(
        wall=results["wall"],
        radius_ratios=sorted({row["radius_ratio"] for row in steady["rows"]}),
        creep_exponent=results["creep_exponent"],
        shapes=[shape for row in steady["rows"] for shape in row["by_shape"].values()],
        layered_runs=[list(r["cases"].values()) for r in runs if r["strength_ratio"] > 1.0],
        plain_runs=[list(r["cases"].values()) for r in runs if r["strength_ratio"] == 1.0],
        factors=_factors(results),
        diffusion=_diffusion(steady),
        geometry=[row["strain_over_ductility"] for row in cracking],
        uniaxial_strain=[row["uniaxial_strain"] for row in cracking],
        deepest_strain=_deepest(paper.sources.earlier(3), {row["condition"] for row in cracking}),
        reference_stress=results["before_the_steady_state"]["reference_stress"],
        ductility_reduction=steady["ductility_reduction"],
    )
