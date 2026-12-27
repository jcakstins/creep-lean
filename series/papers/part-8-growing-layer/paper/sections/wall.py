"""Section 5: a flat wall whose face carburises, computed."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, text

import figures
import tables
from facts import BEFORE, FORMED, STRAIGHT, UNDER, facts, percent, thousands, whole
from part7.carburised import BULK_YIELD, OPEN, SCATTER


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)

    def damage(changed: str, history: str) -> float:
        return f.results["one property at a time"][changed][history]["damage"]

    before, under = f.face(120.0, STRAIGHT, 0.0), f.face(120.0, STRAIGHT, FORMED)
    total = f.wall(120.0, STRAIGHT)["total form"]
    plain = f.wall(120.0, STRAIGHT)["plain"]
    dwells = {(row["formed"], row["dwells"]): row for row in f.results["dwells"]}
    off = dwells[FORMED, 10]["load off"]
    apart = max(
        abs(dwells[formed, 10]["damage"] / dwells[formed, 1]["damage"] - 1)
        for formed in (0.0, FORMED)
    )
    known = [row for row in f.results["known course"] if row["formed"]]
    excess = [row["bound"] / row["worst material found"] for row in known]
    worst = next(r for r in known if (r["tension"], r["support"]) == (120.0, STRAIGHT))
    usual = next(
        r for r in f.results["any course"] if (r["tension"], r["support"]) == (120.0, STRAIGHT)
    )["plain and fast, least ductility"]
    return [
        "## A flat wall {#sec:wall}",
        text(
            "The wall is 3 mm thick and has a layer of 0.25 mm on one face. It stays straight, or",
            "it is free to bend. The mean stress is 80, 100 or 120 MPa for 250 000 hours, below",
            f"the yield stress of the metal of {BULK_YIELD:.0f} MPa. @tbl:properties gives the",
            "steel before and after the change. The wall is cut into thin slices, and each follows",
            "the rate form @eq:rate.",
        ),
        tables.properties(),
        text(
            "The layer starts at the face when the load comes. Its depth grows with the square",
            f"root of time, as diffusion lets it, and is complete after {thousands(FORMED)} hours",
            "or another time. In a front of 0.05 mm the metal changes step by step into that of",
            "the layer.",
        ),
        "### What the order of loading and carburising does",
        tables.walls(f),
        text(
            "@tbl:walls and @fig:wall show the result. The layer that forms under load is damaged",
            f"{sig(min(f.all_times_less), 2)} to {sig(max(f.all_times_less), 2)} times less than",
            "the one that was there before. The reason is the start. In the straight wall at 120",
            f"MPa the layer that was there before ends at {before['stress of the face']:.0f} MPa",
            "and has carried nearly that all its life. The other one starts at 120 MPa and ends at",
            f"{under['stress of the face']:.0f} MPa.",
        ),
        tb.figure(
            figures.wall(f),
            caption=(
                "A flat wall of 3 mm with a layer of 0.25 mm on one face under a mean stress of "
                "120 MPa at 550 °C. (a) and (b): the wall stays straight, and the layer is there "
                f"before the load or forms under it in {thousands(FORMED)} hours. (c) The damage "
                "of the face over the time in which the layer forms. Circles: straight. Squares: "
                "free to bend. Amber: there before the load. Blue: formed under load. Green: the "
                "total form."
            ),
            label="fig:wall",
        ),
        bullets(
            "**How long the layer takes hardly matters.** From 2 000 to 250 000 hours the damage "
            f"changes by at most {percent(f.spread_of_courses)} % (@fig:wall c). What matters is "
            "that the load came first.",
            "**The total form hides the difference.** It gives the layer that forms under load a "
            f"damage of {sig(total['damage'], 2)}, as if it had been there before "
            f"({sig(before['damage'], 2)}). The rate form gives {sig(under['damage'], 2)}.",
            "**The usual assessment is safe here, for both.** It gives "
            f"{sig(plain['damage with the least ductility'], 2)}. For a layer that changes all at "
            f"once in a wall that stays straight this is {n.name('usual')}. The layer that was "
            "there before is its case (b), because the modulus alone lifts it less than steady "
            "creep does in the end.",
            "**Stops and starts add nothing.** With ten dwells in place of one the damage changes "
            f"by less than {sig(max(100 * apart, 0.01), 1)} %. Without creep, taking the load off "
            "and bringing it back is elastic, and it brings back the stress that was there.",
        ),
        "### Which property does it",
        tables.one_at_a_time(f),
        text(
            "@tbl:one-at-a-time changes one property at a time. *The modulus* multiplies the",
            "damage by",
            sig(damage("modulus", BEFORE) / damage("nothing", BEFORE), 2),
            "if the layer is there before the load. If it forms under load, the modulus does",
            "nothing, because no load is added after it has grown. *The ductility* and *the creep",
            "rate* act through the instant, so for them the order does not matter. The slower",
            "creep lowers the damage by a factor of",
            f"{sig(damage('nothing', UNDER) / damage('creep rate', UNDER), 2)},",
            "and the smaller ductility raises it by",
            f"{sig(damage('ductility', UNDER) / damage('nothing', UNDER), 2)}.",
            "While the creep strain is small, the slower creep wins, and the layer that forms",
            "under load is *less* damaged than the plain wall:",
            f"{sig(damage('all four', UNDER), 2)} against {sig(damage('nothing', UNDER), 2)}. For",
            "a layer that was there before, the modulus turns this round: it takes",
            f"{sig(damage('all four', BEFORE), 2)}.",
        ),
        "### Bounds when the creep rates are open {#sec:wall-bounds}",
        text(
            f"The creep rate of the metal is now open within a factor of {SCATTER:.0f} either way,",
            f"and that of the finished layer within {OPEN:.0f}, because its value rests on one",
            "test. While the metal changes, the factor goes from one to the other by equal",
            "factors, as the creep rate does. So the layer may at all times creep as fast as the",
            "fastest metal. @tbl:bounds gives the bound of @sec:one-run and the worst metal that a",
            "search found.",
        ),
        tables.bounds(f),
        text(
            f"For a layer that forms under load in the wall the bound is {sig(min(excess), 2)} to",
            f"{sig(max(excess), 2)} times the worst metal found. With such wide bands the bound is",
            "far above the damage at the usual creep rates, and so is the worst metal. Most of",
            "this is the scatter and not the theorem.",
        ),
        tables.every_course(f),
        text(
            "@tbl:every-course gives the bounds that hold for every course of the change. For the",
            "straight wall the first column is the usual assessment with the fastest metal, case",
            f"(a) of {n.name('usual')}. It is proved for a layer and a metal that each have one",
            f"law at all depths. At 120 MPa it is {sig(usual, 2)}, and the search of @tbl:bounds",
            f"found a metal within {sig(100 * abs(worst['worst material found'] / usual - 1), 1)}",
            "% of it. The second column has no condition on where the metal creeps slowly and",
            "where fast.",
        ),
        "### What is left when the load is taken off {#sec:left}",
        text(
            "Take the load off after 250 000 hours. All of the wall springs back elastically, the",
            "stiffer layer with a larger change of stress. A layer that was there before the load",
            "had gained this extra stress when the load came, and loses it again: next to nothing",
            "is left. A layer that formed under load never had it. It is left in *compression*",
            f"(@tbl:walls): {whole(under['stress of the face without load'])} MPa at 120 MPa, and",
            f"{whole(off[0])} MPa if the load is taken off after 25 000 hours. If the wall stays",
            "straight and the metal has not crept, the stress left is",
        ),
        tb.equation(
            'sigma_"left" = -(1 - phi) (E_L - E_B) / (phi E_L + (1 - phi) E_B) thin P .',
            label="eq:left",
        ),
        text(
            "It does not depend on the creep law, and it can be measured. The total form gives",
            f"{abs(total['stress of the face without load']):.0f} MPa of tension in its place.",
        ),
    ]
