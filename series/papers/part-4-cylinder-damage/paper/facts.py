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


def upper(value: float, digits: int = 2) -> str:
    """A positive `value` to `digits` significant figures, rounded up: for "within"."""
    unit = 10.0 ** (math.floor(math.log10(value)) + 1 - digits)
    return sig(math.ceil(value / unit) * unit, digits)


@dataclass(frozen=True)
class Factor:
    """A published multiaxial ductility factor at the free surface of the tube, and the hoop
    creep strain at which it puts cracking through the layer."""

    name: str
    form: str  # the factor in Typst maths, with T for the triaxiality
    key: str  # its key in study.py
    value: float  # at the free surface
    uniaxial: float  # what the form gives in uniaxial tension
    hoop_strain: list[float]  # %, one for each tube and treatment


@dataclass(frozen=True)
class Facts:
    wall: float  # mm
    radius_ratios: list[float]
    creep_exponent: float
    shapes: list[dict]  # every tube, layer and profile shape: one row of steady-state numbers
    layered_runs: list[tuple[float, list[dict]]]  # solver runs with a layer: its modulus, cases
    plain_runs: list[list[dict]]  # solver runs without one
    factors: list[Factor]  # in the order of their value at the free surface
    diffusion: list[float]  # two forms for cavity growth by diffusion, left out
    surface_triaxiality: float  # at the free surface in the steady state
    geometry: list[float]  # hoop strain of the surface over equivalent strain at the depth
    uniaxial_strain: list[float]  # % creep strain at which the mean crack reaches the depth
    deepest_strain: list[float]  # % creep strain of the first test with a crack beyond it
    extrapolated: tuple[str, float]  # the treatment whose strain is beyond its tests, and their end
    reference_stress: float
    solver_depth: float  # mm, of the layer in the solver runs
    solver_strengths: list[float]  # of that layer, over the strength of the bulk
    ductility_reduction: float

    @property
    def radius_ratio_without_tension(self) -> float:
        """The ratio of the radii at which the triaxiality at the bore of a uniform wall is zero:
        the right-hand side of @eq:layer at r = a is minus one over the root of three."""
        n = self.creep_exponent
        return (1.0 - 1.0 / n) ** (-n / 2.0)

    def over(self, key: str) -> list[float]:
        return [row[key] for row in self.shapes]

    def lags(self, modulus_ratio: float) -> list[float]:
        """% strain by which the surface layer ends behind what the diameter records, for a layer
        with this multiple of the modulus of the bulk."""
        return [
            100 * case["surface_lag_end"]
            for ratio, run in self.layered_runs
            for case in run
            if ratio == modulus_ratio
        ]

    def elastic_shares_of_the_lags(self) -> list[float]:
        """The elastic part of each lag, as a fraction: what is left of the lag if the creep
        strain of the surface takes the place of its whole gain in strain is the creep part."""
        return [
            1.0 - case["surface_lag_end_against_creep_strain"] / case["surface_lag_end"]
            for _, run in self.layered_runs
            for case in run
        ]

    def highest_triaxiality(self) -> float:
        """The highest triaxiality the solver saw at the surface before the steady state."""
        runs = [run for _, run in self.layered_runs] + self.plain_runs
        return max(case["surface_triaxiality_largest"] for run in runs for case in run)

    def excess_at_depth(self) -> float:
        """The most by which a factor at the carburised depth exceeds its value at the free
        surface, as a fraction, over the factors, the tubes, the layers and the shapes."""
        return max(
            shape["depth_factor"][factor.key] / factor.value - 1.0
            for shape in self.shapes
            for factor in self.factors
        )

    def stored(self, key: str) -> Factor:
        """The factor with this key in study.py."""
        return next(factor for factor in self.factors if factor.key == key)

    def hoop_strains_for(self, ductility: float) -> list[float]:
        """The predicted hoop strains if every uniaxial strain is `ductility`, in %."""
        return [
            strain * ductility / uniaxial
            for factor in self.factors
            for strain, uniaxial in zip(factor.hoop_strain, self.uniaxial_strain, strict=True)
        ]

    def hoop_strains(self) -> list[float]:
        """Every predicted hoop strain: all the factors, tubes and treatments."""
        return [strain for factor in self.factors for strain in factor.hoop_strain]


# The name and the form of each factor, by its key in study.py.
FORMS = {
    SPINDLER_LOW: ("Spindler, $p = 2.38$, $q = 1.04$", "@eq:spindler"),
    "Cocks and Ashby": ("Cocks and Ashby", "$sinh(2 k \\/ 3) \\/ sinh(2 k T)$"),
    "Manjoine, first form": ("Manjoine, first form", "$1 \\/ (3 T)$"),
    "Manjoine, second form": ("Manjoine, second form", "$2^(1 - 3 T)$"),
    SPINDLER_HIGH: ("Spindler, $p = 0.15$, $q = 1.25$", "@eq:spindler"),
    "Wen and Tu": ("Wen and Tu", "$exp(2 k \\/ 3 - 2 k T)$"),
    RICE_TRACEY: ("Rice and Tracey", "$exp(1 \\/ 2 - 3 T \\/ 2)$"),
    "Kim et al.": ("Kim et al.", "$1.609 exp(-3 T \\/ 2) + 0.162$"),
}


def _factors(results: dict) -> list[Factor]:
    """The published factors at the stress state of the free surface, lowest first."""
    steady = results["steady_state"]
    cracking = results["cracking_in_a_tube"]["rows"]
    assert steady["surface_factor"].keys() == FORMS.keys()
    factors = [
        Factor(
            name,
            form,
            key,
            steady["surface_factor"][key],
            steady["uniaxial_factor"][key],
            [row["hoop_strain"][key] for row in cracking],
        )
        for key, (name, form) in FORMS.items()
    ]
    return sorted(factors, key=lambda factor: factor.value)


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


def _extrapolated(earlier: dict, conditions: set[str]) -> tuple[str, float]:
    """The one treatment whose creep strain at the carburised depth, read from the fitted line, is
    beyond the largest creep strain (%) of its tests, and that largest strain."""
    beyond = [
        (row["condition"], largest)
        for row in earlier["cracking_against_strain"]["rows"]
        if row["condition"] in conditions
        and row["strain_at_carburised_depth"]
        > (largest := max(test["creep_strain"] for test in row["tests"]))
    ]
    (only,) = beyond
    return only


def facts(paper: Context) -> Facts:
    results = paper.results
    steady = results["steady_state"]
    runs = results["before_the_steady_state"]["rows"]
    cracking = results["cracking_in_a_tube"]["rows"]
    conditions = {row["condition"] for row in cracking}
    return Facts(
        wall=results["wall"],
        radius_ratios=sorted({row["radius_ratio"] for row in steady["rows"]}),
        creep_exponent=results["creep_exponent"],
        shapes=[shape for row in steady["rows"] for shape in row["by_shape"].values()],
        layered_runs=[
            (r["modulus_ratio"], list(r["cases"].values()))
            for r in runs
            if r["strength_ratio"] > 1.0
        ],
        plain_runs=[list(r["cases"].values()) for r in runs if r["strength_ratio"] == 1.0],
        factors=_factors(results),
        diffusion=steady["diffusion_factor"],
        surface_triaxiality=steady["surface_triaxiality"],
        geometry=[row["strain_over_ductility"] for row in cracking],
        uniaxial_strain=[row["uniaxial_strain"] for row in cracking],
        deepest_strain=_deepest(paper.sources.earlier(3), conditions),
        extrapolated=_extrapolated(paper.sources.earlier(3), conditions),
        reference_stress=results["before_the_steady_state"]["reference_stress"],
        solver_depth=results["before_the_steady_state"]["depth"],
        solver_strengths=[r["strength_ratio"] for r in runs if r["strength_ratio"] > 1.0],
        ductility_reduction=steady["ductility_reduction"],
    )
