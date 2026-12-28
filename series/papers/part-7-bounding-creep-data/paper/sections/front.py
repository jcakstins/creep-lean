"""The title block and the abstract."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

from facts import BENDS, FLANK, STRAIGHT, facts, percent, span

TITLE = "Creep damage bounds for a material scatter band"
SUBTITLE = (
    "Bounds on displacement and ductility-exhaustion damage for general bodies and finite element "
    "models in small strain, with application to carburised Type 316H steel"
)
DATE = "28 December 2026"
AUTHORS = "**Janis Cakstins**"
STATUS = f"Draft of {DATE}. Not peer reviewed and not submitted anywhere."


def section(paper: Context) -> list:
    assert all(statement.proved for statement in paper.sources.statements.values())
    f = facts(paper)
    low, high = 100 * min(f.shares_that_matter[BENDS]), 100 * max(f.shares_that_matter[STRAIGHT])
    return [
        tb.note(
            "**Produced with AI.** Claude, an AI model made by Anthropic, wrote the proofs, the "
            "code and the text of this paper under the author's direction. A computer program "
            "checked the proofs. It did not check the assumptions. The principal ones are "
            "listed under Limitations. The author has read an earlier version of this draft but "
            "has not compared its results with the Lean statements, and it needs review by a "
            "specialist.",
            kind="warning",
        ),
        "---",
        text(
            "**Abstract.** In the UK's advanced gas-cooled reactors (AGRs), Type 316H stainless",
            "steel boiler components operate at approximately 550 °C in a carbon dioxide coolant",
            "that carburises the exposed surface. Creep rates of one steel can differ by a factor",
            "of ten between tests. This scatter is commonly treated by two analyses, with the",
            "slowest and the fastest data, between which the actual response is assumed to lie.",
            "The present work establishes when this is valid. It is proved that the two solutions",
            "bound the creep strain of every material whose creep rate remains in the scatter",
            "band if the structure has a single displacement (bars in parallel, a shaft, a long",
            "tube of incompressible material), if no stress is compressive and if the limits of",
            "the band do not decrease with stress. (At a point in compression the fast solution",
            "takes the slowest data.) With the minimum ductility they also bound the creep",
            "damage, if the load and the temperatures are steady and there is no creep at zero",
            "stress. Among structures with one stress at each point, only sets of such structures",
            "have this property. In a section free to bend, a material with a lower creep",
            "rate can accumulate more creep strain. For general structures a bound of another",
            "kind is derived. It requires one solution of the model, for any material, and one",
            "scalar at each integration point that measures its departure from the band. It",
            "bounds a displacement, a mean strain or the mean creep damage of a region for every",
            "material in the band, in any finite element model with positive integration weights,",
            "small strains, linear elasticity and von Mises creep. The bound is derived for a",
            "continuous body from weak forms of equilibrium and of creep damage. It covers",
            "start-up and shut-down, thermal stress, residual stress of which only the energy is",
            "limited, and materials that yield in every cycle and harden in proportion to the",
            "plastic strain. In a body without load, the creep work of a self-equilibrated stress",
            "does not exceed the energy stored initially, for any creep law, while the",
            "temperatures are steady. In the cases computed, the scatter in creep rate has much",
            "less influence for such a stress than for that of a load. All theorems are proved in",
            "Lean 4. The bound is computed for a beam section, a plate with a hole, a steam pipe",
            "and a branched boiler tube, and verified against CalculiX. The band is compared with",
            "published tests of tubes and of relaxation. For a carburised layer on Type 316H",
            "steel, the creep rate is known from one test and is left open by a factor of nearly",
            f"{f.layer_width}. In a wall free to bend, the damage from the homogeneous",
            f"assessment with the fastest data is then {span(f.wall_missed)} % below that of a",
            f"material in the band. The bound is at most {percent(max(f.wall_excess))} % above",
            "such a material. By a rule proved for a thin layer on a flat wall under tension in",
            "steady-state creep, and published tests of carburised bars, the layer changes the",
            "mean creep of the sixth of the wall farthest from it by 10 % once its area fraction",
            f"reaches between {low:.1f} and {high:.1f} %. The layer itself, which has a lower",
            "ductility, accumulates more damage than uncarburised material at any small area",
            "fraction. For the boiler tube under steady pressure, the mean creep damage of the",
            "layer at its most highly stressed location is at most",
            f"{sig(f.tube_bounds[FLANK]['bound'], 2)} after 250 000 hours for every creep rate in",
            "the band.",
        ),
        text(
            "**Keywords:** creep; material scatter; energy bounds; finite element analysis; creep",
            "damage; ductility exhaustion; carburisation; Type 316H stainless steel; formal proof;",
            "Lean 4.",
        ),
        "---",
    ]
