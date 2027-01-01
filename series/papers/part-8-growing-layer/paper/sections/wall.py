"""Section 5: numerical application to a flat wall with a carburised surface."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, text

import figures
import tables
from facts import (
    BEFORE,
    FORMED,
    LIFE,
    STRAIGHT,
    UNDER,
    facts,
    redistribution_time,
    thousands,
    upper,
    whole,
)
from part7.carburised import BULK_YIELD, OPEN, SCATTER


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    unit = redistribution_time(120.0)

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
        "## Application to a flat wall {#sec:wall}",
        "### Model",
        text(
            "The wall is 3 mm thick and has a layer of 0.25 mm on one face. It is either",
            "constrained to remain straight or free to bend. The mean stress is 80, 100 or 120",
            "MPa for 250 000 hours, which is below the yield stress of the bulk of",
            f"{BULK_YIELD:.0f} MPa. @tbl:properties gives the properties of the steel before and",
            "after carburisation. The wall is divided into thin slices, each of which follows",
            "the rate form @eq:rate.",
        ),
        tables.properties(),
        text(
            "The layer starts to grow at the surface at load application. Its depth is",
            "proportional to the square root of time, as for diffusion-controlled growth, and is",
            f"complete after {thousands(FORMED)} hours or another specified time. Within a front",
            "of 0.05 mm the properties change progressively from those of the bulk to those of",
            "the layer.",
        ),
        "### Effect of the sequence of loading and carburisation",
        tables.walls(f),
        text(
            "The results are given in @tbl:walls and @fig:wall. The creep damage of the layer",
            "formed under load is lower than that of the pre-carburised layer by a factor of",
            f"{sig(min(f.all_times_less), 2)} to {sig(max(f.all_times_less), 2)}. The difference",
            "originates from the initial stress. In the straight wall at 120 MPa the stress of",
            f"the pre-carburised layer is {before['stress of the face']:.0f} MPa at the end of",
            "life and is close to this value throughout. The stress of the layer formed under",
            f"load starts at 120 MPa and reaches {under['stress of the face']:.0f} MPa.",
        ),
        text(
            "In @fig:wall the stress is divided by the mean stress $P$, the creep strain by the",
            "elastic strain $P \\/ E_B$ of the uncarburised wall and the time by the",
            "redistribution time of @eq:redistribution, which is",
            f"{thousands(float(sig(unit, 2)))} hours at 120 MPa. The period of 250 000 hours is",
            f"therefore only {sig(LIFE / unit, 2)} redistribution times. This is the reason for",
            "the lasting effect of the initial stress. At 80 MPa the period is",
            f"{sig(LIFE / redistribution_time(80.0), 1)} redistribution times.",
        ),
        tb.figure(
            figures.wall(f),
            caption=(
                "Flat wall of 3 mm with a layer of 0.25 mm on one face under a mean stress of "
                "$P = 120$ MPa at 550 °C, against the time $t$ divided by the redistribution time "
                f'$t_"red" =$ {thousands(float(sig(unit, 2)))} hours. The curves end at 250 000 '
                "hours. (a) Stress $sigma$ over $P$ and (b) creep strain $c$ over the elastic "
                "strain $P \\/ E_B$ at the surface of the straight wall, for a pre-carburised "
                f"layer and a layer formed under load in {thousands(FORMED)} hours. (c) Creep "
                "damage at the surface after 250 000 hours "
                f'($t = {sig(LIFE / unit, 2)} thin t_"red"$) as a function of the formation time '
                "of the layer. Circles: straight. "
                "Squares: free to bend. Amber: pre-carburised. Blue: formed under load. Green: "
                "total form."
            ),
            label="fig:wall",
        ),
        bullets(
            "**Formation time.** For formation times between 2 000 and 250 000 hours the damage "
            f"varies by at most {upper(100 * f.spread_of_courses)} % (@fig:wall c). The governing "
            "factor is that the load precedes the formation of the layer.",
            "**Total form.** With the total form the damage of the layer formed under load is "
            f"{sig(total['damage'], 2)}, which is close to the value of the pre-carburised layer "
            f"({sig(before['damage'], 2)}). The rate form gives {sig(under['damage'], 2)}.",
            "**Homogeneous assessment.** The homogeneous assessment with reduced ductility "
            f"gives {sig(plain['damage with the least ductility'], 2)} and is conservative for "
            "both sequences. For a layer whose properties change simultaneously over its depth "
            f"in a wall that remains straight this is {n.name('usual')}. The pre-carburised "
            "layer corresponds to case (b) of that corollary, because the stress increase "
            "caused by the modulus is smaller than that attained in steady-state creep.",
            "**Load cycles.** With ten dwells in place of one the damage changes by less than "
            f"{sig(max(100 * apart, 0.01), 1)} %. In the absence of creep, unloading and reloading "
            "are elastic and restore the previous stress.",
        ),
        "### Contribution of the individual properties",
        tables.one_at_a_time(f),
        text(
            "In @tbl:one-at-a-time one property is changed at a time. In the pre-carburised",
            "layer the higher modulus increases the damage by a factor of",
            f"{sig(damage('modulus', BEFORE) / damage('nothing', BEFORE), 2)}. In the layer",
            "formed under load the modulus has no effect, because no load is added after it has",
            "increased. The ductility and the creep rate act through their current values, so",
            "that their effect is independent of the sequence. The lower creep rate reduces the",
            "damage by a factor of",
            f"{sig(damage('nothing', UNDER) / damage('creep rate', UNDER), 2)}, and the lower",
            "ductility increases it by a factor of",
            f"{sig(damage('ductility', UNDER) / damage('nothing', UNDER), 2)}. At small creep",
            "strains the effect of the creep rate prevails, and the damage of the layer formed",
            "under load is lower than that of the uncarburised wall,",
            f"{sig(damage('all four', UNDER), 2)} against {sig(damage('nothing', UNDER), 2)}. In",
            "the pre-carburised layer the effect of the modulus reverses this ranking, and the",
            f"damage is {sig(damage('all four', BEFORE), 2)}.",
        ),
        "### Bounds for uncertain creep rates {#sec:wall-bounds}",
        text(
            "The creep rate of the bulk is now considered uncertain by a factor of",
            f"{SCATTER:.0f} in either direction, and that of the fully formed layer by a factor",
            f"of {OPEN:.0f}, since its value is based on a single test. During the property",
            "change the factor varies geometrically between the two values, as does the creep",
            "rate. The creep rate of the layer may therefore at all times be as high as the",
            "upper bound for the bulk. @tbl:bounds gives the bound of @sec:one-run and the",
            "largest damage found by a numerical search over materials within the bands.",
        ),
        tables.bounds(f),
        text(
            "For a layer formed under load in the wall the bound exceeds the largest damage",
            f"found by a factor of {sig(min(excess), 2)} to {sig(max(excess), 2)}. Both are",
            "considerably higher than the damage at the reference creep rates. Most of this",
            "difference is due to the width of the bands and not to the bound.",
        ),
        tables.every_course(f),
        text(
            "@tbl:every-course gives the bounds that hold for arbitrary kinetics. For the",
            "straight wall the first column is the homogeneous assessment with the upper bound",
            f"of the creep rate, case (a) of {n.name('usual')}. It is proved for a layer and a",
            "bulk that each have a single creep law over their depth. At 120 MPa it is",
            f"{sig(usual, 2)}, and the search of @tbl:bounds found a material within",
            f"{upper(100 * abs(worst['worst material found'] / usual - 1))} % of this value.",
            "The second column requires no condition on the spatial distribution of the creep",
            "rate.",
        ),
        "### Residual stress after unloading {#sec:left}",
        text(
            "The load is removed after 250 000 hours. The wall unloads elastically, and the",
            "change of stress is larger in the layer because of its higher modulus. A",
            "pre-carburised layer acquired this additional stress during loading and loses it",
            "during unloading, so that the residual stress is close to zero. A layer formed",
            "under load did not acquire it and is left in compression (@tbl:walls):",
            f"{whole(under['stress of the face without load'])} MPa for the straight wall at 120",
            f"MPa, and {whole(off[0])} MPa if the load is removed after 25 000 hours. For a wall",
            "that remains straight and a bulk that has not crept, the residual stress is",
        ),
        tb.equation(
            'sigma_"res" = -(1 - phi) (E_L - E_B) / (phi E_L + (1 - phi) E_B) thin P .',
            label="eq:left",
        ),
        text(
            "It is independent of the creep law and is measurable. The total form predicts a",
            f"tensile stress of {abs(total['stress of the face without load']):.0f} MPa instead.",
        ),
    ]
