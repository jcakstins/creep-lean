"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

from facts import HELD, PLATE, TUBE, facts

TITLE = "Scatter of creep damage between casts"
SUBTITLE = (
    "Analytical model, distribution-free bounds and comparison with tests on Type 304 stainless "
    "steel"
)
DATE = "28 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = f"Draft of {DATE}. Not peer reviewed and not submitted anywhere."


def section(paper: Context) -> list:
    assert all(statement.proved for statement in paper.sources.statements.values())
    f = facts(paper)
    one, tubes = f.one, f.results["tests"]["tubes"]
    return [
        tb.note(
            "**Produced with AI.** Claude, an AI model made by Anthropic, wrote the proofs, the "
            "code and the text of this paper under the author's direction. A computer program "
            "checked the proofs. It did not check the assumptions. The principal ones are "
            "listed under Limitations. The author has not yet read this draft, and it needs "
            "review by a specialist.",
            kind="warning",
        ),
        "---",
        text(
            "**Abstract.** Austenitic stainless steel components of nuclear power plants operate",
            "at temperatures at which creep damage limits their life. The rupture life of one",
            f"steel differs between casts by a factor of up to {sig(f.spread['life'], 2)} at",
            "equal stress and temperature. Probabilistic assessments propagate this scatter by",
            "Monte Carlo analysis with assumed distributions and correlations, and no analytical",
            "relation between the scatter of creep tests and that of the damage in a component",
            "was identified. The present work derives such a relation for components under",
            "steady loads and temperatures. Each cast is described by the ratios of its life and",
            "of its creep ductility to those of a reference material, which are assumed to be",
            "independent of stress and strain. If the mean damage rate at a position does not",
            "increase with time in the reference material, the damage of two casts differs by a",
            "factor between the inverse ratio of their lives and the inverse ratio of their",
            "ductilities. The weights of the two are given by one number, the damage rate",
            "divided by the mean damage rate. If the casts differ in a single strength and the",
            "damage grows as a power of time, the scatter vanishes for one value of the power.",
            "Under the same condition on the mean damage rate, and without an assumed",
            "distribution, tests on $m$ casts bound the damage in any number of components of a",
            "further cast, exchangeable with them, with a probability of exceedance of at most",
            "$1 \\/ (m + 1)$. For an unknown dependence of creep rate and ductility the least",
            "favourable failure probability is obtained. For continuous",
            "distributions it is compatible with an interval of rank correlations, which is wide",
            "at low failure probabilities. All theorems are proved in",
            f"Lean 4. For {f.results['casts']['number']} casts of Type 304 steel at 593 °C the",
            "computed standard deviation of the logarithm of the damage at the redistribution time",
            "is lower than that of the life in the creep test by a factor of",
            f"{sig(f.reduction(TUBE), 2)} at the bore of a pressurised tube,",
            f"{sig(f.reduction(PLATE), 2)} at a hole in a plate and {sig(f.reduction(HELD), 2)} in",
            "a bar at constant strain. At ten times this time the factor is",
            f"{sig(f.reduction(TUBE, 10), 2)} in the tube and {sig(f.reduction(PLATE, 10), 2)} in",
            "the plate, which carry a primary load, and",
            f"{sig(f.reduction(HELD, 10), 2)} in the bar. If the creep and damage rates are powers",
            "of the stress, these factors are independent of the load level. The measured ratio",
            f"between the scatter of life and of creep rate, {one['ratio']:.2f}, agrees with",
            "that of a single strength. Of six comparisons with published tests one fails:",
            f"{len(tubes['above'])} of {len(tubes['factors'])} pressurised tubes exceed the",
            "bound derived from bars of other casts, which indicates that the tested specimens",
            "must represent the product form. The results indicate that for this steel the",
            "scatter of rupture data overestimates that of creep damage where stress relaxes.",
        ),
        text(
            "**Keywords:** creep; cast-to-cast variability; probabilistic assessment; creep",
            "damage; ductility exhaustion; stress relaxation; distribution-free bounds; Type 304",
            "stainless steel; formal proof; Lean 4.",
        ),
        "---",
    ]
