"""Section 7: the conclusions."""

from __future__ import annotations

from paperkit import Context, sig, steps, text

from facts import facts, span


def section(paper: Context) -> list:
    f = facts(paper)
    t = f.tests
    crowded = t["against_deepest"]["crowded"]
    used = f.layer["used_ductility_at_edge"]
    cautious, hardened = (f.results["fracture"][k] for k in ("cautious", "hardened"))
    return [
        "## Conclusions {#sec:conclusions}",
        text(
            "A general model of creep crack growth up to fracture was derived and applied to",
            "carburised steel.",
        ),
        steps(
            "The depth of the crack depends on the load history through one number, the growth "
            "load. This holds for any history and any profile of ductility.",
            "The ductility is a variable of the model. The life is in proportion to it, and one "
            "mean value stands for any profile. A lower bound on it is safe, whatever the "
            "ductility depends on.",
            "The growth load of a relaxation dwell has an upper bound that needs no creep law. For "
            "a published creep law of Type 316H it is two to three times too high. The transient "
            "at the crack tip adds a term of like size.",
            "For Norton creep the growth in a dwell is greatest at one relaxation ratio. Creep "
            "that is faster than this gives less growth.",
            "More ductile material at depth slows a crack and does not stop it.",
            "The share of a layer's ductility that is used up when a crack has crossed the layer "
            "does not depend on that ductility. For the conditions of the tests it is "
            f"{sig(100 * min(u['least'] for u in used), 1)} to "
            f"{sig(100 * max(u['most'] for u in used), 1)} %.",
            "Equal cracks closer than about eight times their depth have a $C^*$ set by their "
            "spacing. At the spacings of the tests a crack 0.2 mm deep and alone would grow "
            f"{span(f.isolated(0.2))} times faster than one in the row.",
            "The end of growth matters less than its start. The share of the life beyond a given "
            "depth is at most its share of the length. For a crack that is shallow against the "
            "wall it is also at least its share of the logarithm. Both hold for any growth "
            "constants and "
            "spacing.",
            "In a wall thinner than a limit that is in proportion to the toughness, the ligament "
            "collapses before the crack fractures, whatever the stress. With half of the lowest "
            "toughness found for crept Type 316H the limit is "
            f"{sig(cautious['wall'], 2)} mm for a crack ten times as long as deep and "
            f"{sig(cautious['wall_along'], 2)} mm for a crack along the whole tube. If the steel "
            f"has hardened by half, the two are {sig(hardened['wall'], 2)} and "
            f"{sig(hardened['wall_along'], 2)} mm.",
            "A strong layer that has been crossed acts on $K$ like a small extra depth, about "
            "$(M - 1) t_L$, and no longer adds to the limit load. A fracture assessment with bulk "
            "properties and this depth is safe, and the toughness of the layer is not needed.",
            f"In {t['count']} published tests on carburised Type 316H, the deepest cracks of the "
            f"0.14 mm layers rise in a straight line with the growth load, from "
            f"{sig(t['line']['thick']['start'], 2)} mm. A brittle layer and close neighbours "
            "together explain this, and neither does alone. With the growth constants of the "
            "literature, and cracks that start with the test, the depths imply a bulk ductility of "
            "at least "
            f"{sig(100 * f.least_implied(), 2)} %, with no trend with creep rate. With a measured "
            f"value of {100 * f.results['ductility']['bulk']:.0f} % the predicted depths are "
            f"{span([crowded[0]['least'], crowded[1]['most']])} times the measured ones.",
        ),
        text(
            "Three kinds of test would help most: crack growth in carburised steel, the time to",
            "form the first crack, and growth of a crack in a specimen that relaxes. For thick",
            "sections a toughness of crept steel at 550 °C is needed as well.",
        ),
    ]
