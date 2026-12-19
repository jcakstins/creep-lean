"""The part of the numerical study that concerns the supporting rules: the size of the
follow-up effect, the combination that no theorem covers, and where a follow-up factor comes
from. It closes Appendix A. Every number is read from results.json."""

from __future__ import annotations

import math

import tabard as tb

import figures
import tables
from context import Context
from sources import number
from wording import percent_more, sig, text


def blocks(paper: Context) -> list:
    return [*_follow_up(paper), *_stepped_bar(paper)]


def _follow_up(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    follow_ups = [number(z) for z in results["follow_up_benefit"]["follow_ups"]]
    index = {z: follow_ups.index(z) for z in follow_ups}
    at_1500 = tables.benefit_rows(results, 1500.0)
    step = [row["damage"][index[5.0]] / row["damage"][index[3.0]] for row in at_1500]
    pure = [row["damage"][index[1.0]] / row["damage"][index[3.0]] for row in at_1500]
    none = [row["damage"][index[math.inf]] / row["damage"][index[3.0]] for row in at_1500]
    largest_finite_strain = max(
        row["creep_strain"][i]
        for row in at_1500
        for i, z in enumerate(follow_ups)
        if not math.isinf(z)
    )
    relaxation = {number(curve["follow_up"]): curve for curve in results["curves"]["relaxation"]}
    scan = results["follow_up_scan"]
    restarted = scan["proportional_growth"]["primary_creep_restarted"]
    carried = scan["proportional_growth"]["creep_strain_carried_in"]
    return [
        n.study_heading("study-follow-up", "Numerical study: the size of the follow-up effect"),
        text(
            "With the data and the method of @sec:data, @fig:relax shows one dwell of 1500 h",
            "from 300 MPa with a primary stress of",
            f"{results['follow_up_benefit']['primary_stress']:g} MPa. With $Z = 1$ the",
            f"stress falls to {relaxation[1.0]['stress'][-1]:.0f} MPa, and with $Z = 10$ it is",
            f"still at {relaxation[10.0]['stress'][-1]:.0f} MPa. The damage of the dwell is",
            f"{sig(relaxation[1.0]['damage'][-1])} for $Z = 1$,",
            f"{sig(relaxation[3.0]['damage'][-1])} for $Z = 3$ and",
            f"{sig(relaxation[10.0]['damage'][-1])} for $Z = 10$.",
        ),
        tb.figure(
            figures.relaxation(results),
            caption=(
                "Stress (top) and accumulated creep damage (bottom) through a dwell of 1500 h "
                "from 300 MPa, for three elastic follow-up factors and for no relaxation. "
                "Mean Type 316H data at 550 °C, primary creep restarted. The time axis and "
                "the damage axis are logarithmic."
            ),
            label="fig:relax",
        ),
        text(
            "@tbl:benefit gives the damage per dwell for five start stresses, and",
            "@fig:follow shows it against $Z$. Raising $Z$ from 3 to 5 raises the damage per",
            f"dwell by {percent_more(min(step))} to {percent_more(max(step))} %. Pure",
            f"relaxation, $Z = 1$, gives {sig(min(pure), 2)} to {sig(max(pure), 2)} of the",
            f"damage at $Z = 3$. Neglecting relaxation costs a factor of {sig(min(none), 2)}",
            f"at the lowest start stress and {sig(max(none), 2)} at the highest. The",
            "follow-up factor is therefore a first-order input to the damage. For finite $Z$",
            f"the creep strain of the dwell is at most {sig(100 * largest_finite_strain, 2)} %,",
            "inside the stated validity of the creep law.",
        ),
        tables.benefit(results, 1500.0),
        tb.figure(
            figures.damage_against_follow_up(results),
            caption=(
                "Creep damage per dwell against the elastic follow-up factor, for four "
                "start-of-dwell stresses. Dwell of 1500 h, primary stress 60 MPa, mean Type "
                "316H data at 550 °C. Both axes are logarithmic."
            ),
            label="fig:follow",
        ),
        text(
            "**The combination that no theorem covers.** A primary load together with strain",
            "hardening, a two-branch creep law and a rate-dependent ductility is what",
            "practice uses, and no result of this appendix covers it. It was scanned over",
            f"{scan['cases']} cases: three stress exponents of the ductility (0, 1 and 2),",
            "four start stresses from 150 to 400 MPa, dwells of 500 and 10 000 h, primary",
            "stresses of 0, 60 and 100 MPa, primary creep restarted or 1 % creep strain",
            "carried in, and creep-rate factors of 0.17, 1 and 6. Each case was run at seven",
            "values of $Z$ from 1 to no relaxation. The damage was non-decreasing in $Z$ in",
            f"{scan['non_decreasing']} of the {scan['cases']} cases. That is evidence, not",
            "proof.",
        ),
        text(
            f"**{n.name('proportional')} outside its hypotheses.** The same scan tests",
            "whether damage grows at most in proportion to $Z$ when the creep law hardens.",
            f"With 1 % creep strain carried in it did in all {carried['cases']} cases. With",
            "primary creep restarted it did not: between successive values of $Z$ the damage",
            f"grew faster than $Z$ in {restarted['above_proportional']} of",
            f"{restarted['cases']} cases, by up to",
            f"{percent_more(restarted['largest_growth_over_proportional'])} %. The",
            "proportional bound is a theorem only without hardening and without a primary",
            "load.",
        ),
    ]


def _stepped_bar(paper: Context) -> list:
    results, n = paper.results, paper.numbered
    bar = results["stepped_bar"]
    agreement = max(
        abs(row["bar_damage_elastic_shank"] / row["dwell_model_damage"] - 1) for row in bar
    )
    assert agreement < 1e-8, "the text says the two agree to eight significant figures"
    drop = [1 - row["bar_damage_creeping_shank"] / row["dwell_model_damage"] for row in bar]
    return [
        n.study_heading(
            "study-stepped-bar", "Numerical study: where a follow-up factor comes from"
        ),
        text(
            "The dwell model takes $Z$ as given. Consider a bar with a gauge length of",
            "10 mm in series with a shank of twice the cross-section, pulled until the gauge",
            "stress is 300 MPa and then held at fixed overall length for 1500 h. If the",
            "shank is elastic, the follow-up factor seen by the gauge is the elastic",
            "compliance of the whole bar divided by that of the gauge, and the dwell model",
            "with that factor reproduces the bar to eight significant figures (@tbl:bar). If",
            "the shank is made of the same steel it creeps too, at half the stress, and the",
            "factor that the gauge sees is the elastic value divided by",
            "$1 + L_s dot(epsilon)_s \\/ (L_g dot(epsilon)_g)$, with $L$ the lengths and",
            "$dot(epsilon)$ the creep rates of shank and gauge. It is never above the elastic",
            f"value, and the damage in the gauge is {100 * min(drop):.0f} to",
            f"{100 * max(drop):.0f} % lower than the dwell model with the elastic factor",
            "gives. A follow-up factor taken from elastic compliances is therefore an upper",
            "bound when the rest of the structure creeps as well. For a creep law without",
            f"hardening that follows from {n.name('follow-up')}(ii); for the hardening law",
            "used here it is a numerical observation.",
        ),
        tables.stepped_bar(results),
    ]
