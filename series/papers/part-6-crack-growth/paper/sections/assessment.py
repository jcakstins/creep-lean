"""Section 8: what the results could change in an assessment, and a word on fracture."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, steps, text

import tables
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    strength = f.results["fracture"]["strength_ratio"]
    return [
        "## What this could change in an assessment {#sec:assessment}",
        text(
            "These are proposals for a specialist to judge. They have not been compared with the",
            "text of R5 or R6.",
        ),
        steps(
            "*Screen a dwell without a creep law.* @eq:total needs the start stress, the modulus, "
            "the follow-up factor, the dwell length and the creep exponent. For a given "
            "start stress and growth law, a crack that is acceptable with it is acceptable for "
            "every creep law and hardening rule.",
            "*Do not assume that a fast-creeping cast is the worst case.* For growth in a dwell "
            "the "
            f"worst cast relaxes the stress to one ratio ({n.name('worst')}).",
            "*Check the driving length of a shallow crack.* The elastic $K$ with the remote stress "
            "gave a $C^*$ too low by a factor of "
            f"{sig(f.single(f.results['exponent']) / f.cracks['reference_factor'], 2)} "
            f"at $n = {f.results['exponent']:g}$ in plane strain.",
            "*Ask how many cracks a test piece had.* Growth data from test pieces with many cracks "
            "should be corrected for spacing before they are used for one crack.",
            "*In a layer, use the stress of the layer with the creep law of the layer,* or bulk "
            f"values for both. Do not mix them ({n.name('powers')}).",
            "*Do not claim arrest from a step in ductility* "
            f"({n.name('arrest')}). Claim the slower rate.",
            "*Treat the start of the crack in the layer as the event that matters.* Once there is "
            "a crack, the ductility left in the layer gives little more life "
            f"({n.name('used')}).",
        ),
        "### Fracture {#sec:fracture}",
        text(
            "A cracked component can also fail by fracture. A fracture assessment weighs $K$",
            "against toughness and the load against the limit load of the cracked section, the",
            "load ratio $L_r$. A hard layer raises the limit load. Take the wall as a strip of",
            "thickness $T_w$ with a layer of $M_y$ times the bulk yield stress. The limit load is",
            "then at most $1 + (M_y - 1) t_L \\/ T_w$ times that of bulk material, so bulk values",
            "give a load ratio that is too high, on the safe side, by at most",
        ),
        tb.equation('(L_r^"bulk") / L_r - 1 <= (M_y - 1) t_L / T_w', label="eq:lr"),
        text(
            "With the published proof stresses of layer and bulk [@eatonmckay2022],",
            f"$M_y = {sig(strength, 2)}$, the error is large only for thin walls (@tbl:walls).",
            "This is a hand estimate and is not in Lean. The toughness of the carburised layer,",
            "and the effect of the change in yield stress on the crack tip, are open. The",
            "second matters most for a crack whose tip is near the edge of the layer.",
        ),
        tables.walls(f),
    ]
