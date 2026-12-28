"""Section 11: limitations and further work."""

from __future__ import annotations

from paperkit import Context, bullets, text

from facts import facts
from part9 import cases


def section(paper: Context) -> list:
    n, f = paper.numbered, facts(paper)
    bars = f.results["bars"]
    return [
        "## Limitations and further work {#sec:limits}",
        bullets(
            f"**Constant ratios.** {n.name('cast')} and the results derived from it require that "
            "the life ratio and the ductility ratio of a cast do not depend on stress or strain. "
            "The tests support this only between 207 and 241 MPa for both ratios and down to 69 "
            "MPa for the creep rate of three casts. If primary creep or the stress dependence "
            f"differ between casts, only {n.name('component')}, {n.name('unpaired')} and the "
            "results on ranks apply.",
            "**Steady operation.** Loads, thermal strains and temperature are constant. Cyclic "
            "operation, in which the stress is restored at each start-up, is covered only if the "
            "material does not yield and the elastic constants do not vary with the temperature, "
            "and only by "
            f"{n.name('component')} and {n.name('unpaired')}.",
            f"**Decreasing mean damage rate.** {n.name('between')}, {n.name('variance')}, part "
            f"(i) of {n.name('scatter')}, {n.name('failure')} and {n.name('untested')} need not "
            "hold at positions where the mean damage rate increases. The condition must be "
            "verified on the reference solution.",
            "**Probability statements.** The bounds for untested casts apply to the joint "
            "selection of tested and untested casts and presuppose that these are exchangeable. "
            "This requires the same specification, product form and heat treatment. The comparison "
            "with the tubes indicates that a different product form or stress state violates the "
            "condition. The reference material must be fixed before the tests. In the comparison "
            "the mean laws had been fitted to data that include the casts considered.",
            "**Single test per cast.** A score from a single specimen includes the scatter within "
            f"the cast. {n.name('untested')} then applies to scores that are obtained in the same "
            "way for the untested cast.",
            "**Damage model.** Damage is creep strain divided by ductility at the von Mises "
            "stress. The effects of stress triaxiality and of a strain rate dependence that "
            "differs between casts, the coupling of damage and deformation, and crack growth are "
            "not covered.",
            "**Ductility.** The ductility is the product of life and minimum creep rate. It is "
            "lower than the elongation at rupture and is defined only by tests to rupture. The "
            "short-term tests at 207 and 241 MPa do not establish the ductility at the lower "
            "stresses of service.",
            "**Numerical application.** The mean laws are extrapolated below 69 MPa, the lowest "
            "stress of the tests considered. Yielding is excluded, although the initial stresses "
            "in the components exceed the yield stress of the steel, which is 70 to 105 MPa at "
            "593 °C for two of the casts [@sikka1977]. The "
            f"elastic modulus of {cases.MODULUS / 1e3:.0f} GPa is assumed. The components "
            "illustrate the theory and are not assessments.",
            f"**Size of the data set.** The {f.results['casts']['number']} casts and "
            f"{bars['number']} tests are from one steel at one temperature. The standard deviation "
            "of repeated tests has 11 degrees of freedom. The agreement in T1 is that of a single "
            "ratio.",
            "**Finite element discretisation.** The theorems on components are proved for a body "
            "with a finite number of integration points and for small strains. The "
            "discretisation error is additional.",
        ),
        text(
            "**Sources not consulted.** The R5 procedure was not available. Of the publications",
            "cited in @sec:introduction, [@tuck2021; @chavoshi2023; @fu2024; @fu2026;",
            "@wilshire2008; @broberg1978; @popov2012] were consulted only as abstracts or through",
            "later descriptions, and [@wang2023] through the thesis [@wang2023thesis]. An answer",
            "to an open question of @tbl:gaps may exist in these sources or in sources that were",
            "not identified.",
        ),
        text(
            "**Further work.** The most direct test of the theory is a comparison of scatter:",
            "creep tests and relaxation tests with an identical set of casts, for which",
            f"{n.name('scatter')} and {n.name('heldbar')} predict a much lower scatter of the",
            "damage in relaxation. An application to Type 316H steel requires paired values of",
            "life and minimum creep rate for each cast. For six batches of a steel of the Type",
            "316 composition range Evans [@evans2024] obtained between 0.56 and 0.62 for the",
            "exponent of the Monkman–Grant relation. In the single-strength model this exponent",
            "is $m \\/ n$, so that the least scatter would occur at a weight of life of",
            "approximately 0.4. This has not been tested. On the theoretical side, the extension",
            "of the limits to cyclic loading and to positions with an increasing damage rate",
            "remains open, as does the origin of the scatter in ductility that a single strength",
            "does not explain.",
        ),
    ]
