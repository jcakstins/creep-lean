"""Section 6: numerical application to a branched boiler tube."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, text

import figures
from facts import FORMED, facts, redistribution_time, thousands, whole
from part7.carburised import BULK_YIELD
from part8.tube import model


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    unit = redistribution_time(f.tube_flank_stress)
    before, under = f.tube_course(0.0), f.tube_course(FORMED)
    slowest, quickest = f.tube_course(100000.0), f.tube_course(2000.0)
    alone = f.tube["properties"]
    harder = {formed: f.tube_pressure(formed) for formed in (0.0, FORMED)}
    finer = f.tube["steps"]["damage"] / under["damage"] - 1
    bound = f.tube_bound(FORMED)
    loaded = len([hour for hour in before["hours"] if hour <= 10])
    return [
        "## Application to a branched boiler tube {#sec:tube}",
        "### Model",
        text(
            "The second application is the branched boiler tube analysed in [@cakstins2026g],",
            "with the dimensions given in [@cakstins2020]. The tube has an outside diameter of",
            "50.8 mm and a wall thickness of 5.38 mm, and the branch an outside diameter of 38.1",
            "mm and a wall thickness of 4.06 mm. The outer surface is exposed to the carburising",
            "gas and carries the layer of 0.25 mm. The internal pressure $p$ is 12.9 MPa, and the",
            "end faces carry the axial load of closed ends. By symmetry one quarter is modelled,",
            f"with {thousands(len(model().solid.cells))} ten-node tetrahedra. The quantity of",
            "interest is the mean creep damage of the layer within 4 mm of the most highly",
            "stressed point on the flank (@fig:section).",
        ),
        text(
            "The stress field is non-uniform, and the bulk yields locally at the edge of the",
            f"bores during pressurisation, at a yield stress of {BULK_YIELD:.0f} MPa. The layer",
            "forms simultaneously over the whole outer surface. The pressure is applied over 10",
            "hours and is then constant for 250 000 hours.",
        ),
        text(
            f"The analyses use {loaded - 1} time steps for the loading and 20 thereafter. Doubling",
            f"both numbers changes the damage by {sig(abs(100 * finer), 1)} %. The discretisation",
            "error of this mesh was quantified in [@cakstins2026g].",
        ),
        tb.figure(
            figures.tube_section(),
            caption=(
                "Cross-section of the branched boiler tube through the axis of the branch, with "
                "the finite element mesh. (a) Complete section. Tube: outside diameter 50.8 mm, "
                "wall thickness 5.38 mm. Branch: outside diameter 38.1 mm, wall thickness 4.06 "
                "mm, truncated in the drawing. The layer of 0.25 mm on the outer surface is "
                "shown in blue. (b) Flank, with the region over which the damage is averaged. "
                "The element faces are curved, so that the surfaces are smooth."
            ),
            label="fig:section",
        ),
        tb.figure(
            figures.tube(f),
            caption=(
                "Response of the layer at the flank of the boiler tube of @fig:section under a "
                "constant internal pressure of 12.9 MPa at 550 °C, against the time $t$ divided by "
                f'the redistribution time $t_"red" =$ {thousands(float(sig(unit, 2)))} hours. The '
                "curves end at 250 000 hours. (a) Mean von Mises stress $sigma$ divided by the "
                f"stress $sigma_f = {whole(f.tube_flank_stress)}$ MPa of the uncarburised layer "
                "after pressurisation. (b) Mean creep damage. Blue: layer formed "
                "under load in 2 000 hours (solid), 20 000 "
                "hours (dashed) and 100 000 hours (dotted). Amber: pre-carburised layer. Green: "
                "total form."
            ),
            label="fig:tube",
        ),
        "### Results",
        text(
            "As the reference stress for @fig:tube the mean von Mises stress $sigma_f =",
            f"{whole(f.tube_flank_stress)}$ MPa at the flank after pressurisation is used, before",
            "the layer forms. The redistribution time of @eq:redistribution with $P = sigma_f$ is",
            f"{thousands(float(sig(unit, 2)))} hours, so that 250 000 hours are",
            f"{sig(f.tube_flank_creep, 2)} redistribution times.",
        ),
        bullets(
            "**Sequence of loading and carburisation.** The final damage of the pre-carburised "
            f"layer is {sig(before['damage'], 2)}, and that of the layer formed in "
            f"{thousands(FORMED)} hours is {sig(under['damage'], 2)}, which is lower by a "
            f"factor of {sig(f.tube_times_less, 2)}. The initial stresses are "
            f"{before['stress'][8]:.0f} MPa and {under['stress'][8]:.0f} MPa respectively, and "
            "creep causes little redistribution of either.",
            f"**Formation time.** The damage is {sig(quickest['damage'], 2)} for a formation "
            f"time of 2 000 hours and {sig(slowest['damage'], 2)} for 100 000 hours. Slower "
            "formation gives slightly higher damage, because the uncarburised material creeps "
            "at a higher rate until its properties change.",
            "**Total form.** The total form gives a damage of "
            f"{sig(f.tube_total['damage'], 2)}. The stress increases with the modulus at "
            "constant load (@fig:tube a).",
            "**Increased pressure.** At 1.3 times the pressure the extent of yielding "
            f"increases. The damage is {sig(harder[0.0]['damage'], 2)} for the pre-carburised "
            f"layer and {sig(harder[FORMED]['damage'], 2)} for the layer formed under load, "
            "which is lower by a factor of "
            f"{sig(harder[0.0]['damage'] / harder[FORMED]['damage'], 2)}.",
            "**Individual properties** (@tbl:one-at-a-time). The modulus and the yield stress "
            "have no effect if they change after pressurisation. The damage is "
            f"{sig(alone['modulus']['damage'], 2)} and "
            f"{sig(alone['yield stress']['damage'], 2)} respectively, against "
            f"{sig(alone['nothing']['damage'], 2)} without any change.",
            "**Residual stress after depressurisation.** The hoop stress of the layer at the flank "
            f"is {whole(under['hoop stress after the pressure is off'])} MPa for the layer formed "
            f"under load and {whole(before['hoop stress after the pressure is off'])} MPa for the "
            "pre-carburised layer.",
            "**Bound on the damage.** For all creep rates within the bands of @tbl:bounds the "
            f"damage of the layer formed under load is at most {sig(bound['bound'], 2)} by "
            f"{n.name('damage')}. The mean damage of the region therefore remains well below "
            "unity over this period for every material in the bands. The bound is not sharp: "
            f"the largest damage found is {sig(bound['worst material found'], 2)}, which is "
            f"lower by a factor of {sig(f.tube_excess(FORMED), 2)}. Part of the difference is "
            "due to the trial solution, which was not optimised (Appendix B). For the same tube "
            "with constant moduli such an optimisation reduced the bound by a factor of "
            "approximately two [@cakstins2026g].",
        ),
    ]
