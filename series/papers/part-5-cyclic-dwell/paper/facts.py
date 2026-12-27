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
    results: dict

    @property
    def exponent(self) -> float:
        return self.results["exponent"]

    @property
    def rate_factor(self) -> float:
        return self.results["rate_factor"]

    @property
    def strength_ratio(self) -> float:
        """Creep strength of the layer over the bulk's: the rate factor to the power 1/n."""
        return self.results["strength_ratio"]

    @property
    def surface_yield(self) -> float:
        return self.results["surface_yield"]

    @property
    def stiffness_ratio(self) -> float:
        """Modulus of the layer over the bulk's."""
        return self.results["stiffness_ratio"]

    @property
    def steel(self) -> dict:
        return self.results["steel"]

    @property
    def surface(self) -> dict:
        """The surface of the layer with the stiffness that the paper takes for it."""
        rows = self.results["stiffness"]["rows"]
        return next(r for r in rows if r["ratio"] == self.stiffness_ratio)

    def yield_strain(self) -> float:
        """The bulk yield strain of the cast, as a fraction."""
        return self.steel["yield_strain"]

    def percent(self, strain_range: float) -> str:
        """A strain range in bulk yield strains as per cent for the cast, to two decimal places."""
        return f"{100 * self.yield_strain() * strain_range:.2f}"

    def cycle_row(self, strain_range: float) -> dict:
        return next(r for r in self.results["cycle"]["rows"] if r["strain_range"] == strain_range)

    def solver(self, strain_range: float, key: str, yield_stress: float) -> float:
        """A solver number of the cycle study for the slice nearest to `yield_stress`."""
        yields = self.results["cycle"]["solver_yields"]
        index = min(range(len(yields)), key=lambda i: abs(yields[i] - yield_stress))
        return self.cycle_row(strain_range)[key][index]

    def follow_up(self, factor: float, strain_range: float) -> dict:
        return next(
            r
            for r in self.results["follow_up"]["rows"]
            if r["follow_up"] == factor and r["strain_range"] == strain_range
        )

    def transient(self, strain_range: float) -> dict:
        return next(
            r for r in self.results["transient"]["rows"] if r["strain_range"] == strain_range
        )


def facts(paper: Context) -> Facts:
    return Facts(paper.results)
