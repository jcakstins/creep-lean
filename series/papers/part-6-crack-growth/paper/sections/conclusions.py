"""Section 7: the conclusions."""

from __future__ import annotations

from paperkit import Context, hours, sig, steps, text

from facts import facts, span


def section(paper: Context) -> list:
    f = facts(paper)
    t = f.tests
    crowded = t["against_deepest"]["crowded"]
    used = f.layer["used_ductility_at_edge"]
    lengths = [row["hours"] for row in f.dwell["rows"]]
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
            "The ductility is a variable of the model. The growth load to a given depth is in "
            "proportion to it, and one mean value stands for the profile down to that depth. A "
            "lower bound on it is safe, whatever the ductility depends on.",
            "The growth load of a relaxation dwell has an upper bound that needs no creep law. For "
            f"dwells of {hours(min(lengths))} to {hours(max(lengths))} h from "
            f"{f.dwell['start_stress']:.0f} MPa, with a follow-up factor of 1 or 3 and with a "
            "published creep law of Type 316H, it is two to three times too high. After an elastic "
            "start the transient at the crack tip adds a second term to the bound, of like size "
            "for a shallow crack.",
            "For Norton creep with a given exponent, and a dwell of given start stress, follow-up "
            "factor and length, the growth load is greatest at one relaxation ratio. A higher "
            "creep coefficient than the one that gives it means less growth.",
            "More ductile material at depth slows a crack and does not stop it.",
            "At a steady stress and creep rate, the share of a layer's ductility that is used up "
            "between the start of growth and the crossing of the layer "
            "does not depend on that ductility. For the conditions of the tests, and a crack that "
            f"starts at {f.results['first_depth']:g} mm, it is "
            f"{sig(100 * min(u['least'] for u in used), 1)} to "
            f"{sig(100 * max(u['most'] for u in used), 1)} %.",
            "At the creep exponent of this steel, equal cracks closer than about eight times their "
            "depth have a $C^*$ set by their spacing. At the spacings of the tests a crack 0.2 mm "
            f"deep and alone would grow {span(f.isolated(0.2))} times as fast as one in the row.",
            "In uniform material the end of growth matters less than its start. Count the life in "
            "growth load. If the growth function does not fall with depth, the share of the life "
            "beyond a given depth is at most its share of the length. For a crack in uniform "
            "material that is shallow against the wall, and $q$ from 0 to 1, it is also at least "
            "its share of the logarithm. Both hold for any $D$ and spacing.",
            "In a wall that cannot rotate and is no thicker than a limit in proportion to the "
            "toughness $J$, the ligament collapses before the crack fractures, at any stress, for "
            "cracks up to 0.8 of the wall. For long cracks the limit load is still taken as that "
            "of a wall that cannot rotate. "
            "With half of the lowest toughness found for crept Type 316H, which was measured at "
            "room temperature, the limit at 550 °C for a tube with an inner radius of ten times "
            f"the wall is {sig(cautious['wall'], 2)} mm for a crack ten times as long as deep and "
            f"{sig(cautious['wall_along'], 2)} mm for a crack along the whole tube. If the steel "
            f"has hardened by half, the two are {sig(hardened['wall'], 2)} and "
            f"{sig(hardened['wall_along'], 2)} mm.",
            "A strong layer that has been crossed no longer adds to the limit load. For cracks "
            "whose weight function does not fall towards the tip, it raises $K$ by no more than "
            "the greater depth $a_e = (a + delta)^2 \\/ a$ would, with $delta = V (M - 1) t_L$, "
            "and a fracture assessment with bulk properties and the depth $a_e$ in $K$ is safe. "
            "Once the crack is much deeper than the layer, $a_e$ is about $2 delta$ more than $a$. "
            "Deep cracks can break the condition on the weight, and sooner where the wall can "
            "rotate, as at a long crack along a tube. The toughness of the layer is not needed if "
            "the bulk can arrest a crack as deep as the layer.",
            f"In {t['count']} published tests on carburised Type 316H, the deepest cracks of the "
            f"0.14 mm layers rise in a straight line with the growth load, from "
            f"{sig(t['line']['thick']['start'], 2)} mm for $q = {f.q:g}$. For cracks that start "
            "far shallower, and with the growth constants and the ductility of the literature, a "
            "brittle layer and close neighbours together explain this, and neither does alone. "
            "With the same growth constants, and cracks that start with the test, the depths imply "
            "a bulk ductility of at least "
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
