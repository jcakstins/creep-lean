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
            "carburised Type 316H steel. The conclusions are as follows.",
        ),
        steps(
            "The crack depth depends on the load history through a single scalar, the growth "
            "load. This holds for any history and any profile of ductility.",
            "The ductility is a variable of the model. The growth load to a given depth is "
            "proportional to it, and one mean value represents the profile down to that depth. A "
            "lower bound on it is conservative, irrespective of the variables on which the "
            "ductility depends.",
            "For a constant follow-up factor and a stress that does not become compressive, the "
            "growth load of a relaxation dwell has an upper bound that is independent of the "
            f"creep law. For dwells of {hours(min(lengths))} to {hours(max(lengths))} h from "
            f"{f.dwell['start_stress']:.0f} MPa, with a follow-up factor of 1 or 3 and with a "
            "published creep law of Type 316H steel, it is too high by a factor of two to three. "
            "After an elastic start the transient at the crack tip adds a second term to the "
            "bound, of similar magnitude for a shallow crack.",
            "For Norton creep with a given exponent, and a dwell of given initial stress, "
            "follow-up factor and duration, the growth load is greatest at one relaxation ratio. "
            "A creep coefficient higher than the one that gives this ratio results in less "
            "growth.",
            "More ductile material at depth slows a crack but does not arrest it.",
            "At a steady stress and creep rate, the fraction of the ductility of a layer that is "
            "exhausted between the start of growth and the penetration of the layer is "
            "independent of this ductility. For the conditions of the tests, and a crack with an "
            f"initial depth of {f.results['first_depth']:g} mm, it is "
            f"{sig(100 * min(u['least'] for u in used), 1)} to "
            f"{sig(100 * max(u['most'] for u in used), 1)} %.",
            "At the creep exponent of this steel, the $C^*$ of equal cracks closer than about "
            "eight times their depth is governed by their spacing. At the spacings of the tests a "
            f"single crack 0.2 mm deep would grow {span(f.isolated(0.2))} times as fast as one in "
            "the array.",
            "In uniform material the end of growth has less influence on the life than its start, "
            "if the life is expressed as growth load. If the growth function does not decrease "
            "with depth, the fraction of the life beyond a given depth is at most the "
            "corresponding fraction of the length. For a crack in uniform material that is "
            "shallow relative to the wall, and $q$ from 0 to 1, it is also at least the "
            "corresponding fraction of the logarithm. Both limits hold for any $D$ and spacing.",
            "In a wall that is restrained against rotation and is no thicker than a limit "
            "proportional to the toughness $J$, the ligament collapses before the crack "
            "fractures, at any stress, for cracks up to 0.8 of the wall thickness. For long "
            "cracks the limit load is still taken as that of a wall that is restrained against "
            "rotation. With half of the lowest toughness found for crept Type 316H steel, which "
            "was measured at room temperature, the limit at 550 °C for a tube with an inner "
            f"radius of ten times the wall thickness is {sig(cautious['wall'], 2)} mm for a crack "
            f"ten times as long as deep and {sig(cautious['wall_along'], 2)} mm for an axial "
            "crack along the whole tube. If the proof stress has increased by half through "
            f"hardening, the two limits are {sig(hardened['wall'], 2)} and "
            f"{sig(hardened['wall_along'], 2)} mm.",
            "A layer of higher strength that has been penetrated no longer contributes to the "
            "limit load. For a sharp layer with $M$ times the stress of the bulk and cracks whose "
            "weight function does not decrease towards the tip, it raises $K$ by no more than the "
            "greater depth $a_e = (a + delta)^2 \\/ a$ would, with $delta = V (M - 1) t_L$, and a "
            "fracture assessment with bulk properties and the depth $a_e$ in $K$ is conservative. "
            "Once the crack is much deeper than the layer, $a_e$ exceeds $a$ by about $2 delta$. "
            "Deep cracks can violate the condition on the weight function, and at smaller depths "
            "where the wall can rotate, as at a long axial crack in a tube. The toughness of the "
            "layer is not required if the bulk can arrest a crack as deep as the layer.",
            f"In {t['count']} published tests on carburised Type 316H steel, the depth of the "
            "deepest cracks of the 0.14 mm layers increases linearly with the growth load, from "
            f"{sig(t['line']['thick']['start'], 2)} mm for $q = {f.q:g}$. For cracks with a far "
            "smaller initial depth, and with the growth constants and the ductility of the "
            "literature, a brittle layer and closely spaced cracks together explain this, and "
            "neither does alone. With the same growth constants, and cracks that start with the "
            "test, the depths imply a bulk ductility of at least "
            f"{sig(100 * f.least_implied(), 2)} %, with no trend with creep rate. With a measured "
            f"value of {100 * f.results['ductility']['bulk']:.0f} % the predicted depths are "
            f"{span([crowded[0]['least'], crowded[1]['most']])} times the measured ones.",
        ),
        text(
            "Three types of test would reduce the main uncertainties: crack growth in carburised",
            "steel, the time to initiation of the first crack, and crack growth in a specimen",
            "under relaxation. For thick sections the toughness of crept steel at 550 °C is",
            "required as well.",
        ),
    ]
