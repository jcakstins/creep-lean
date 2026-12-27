"""Section 6: a boiler tube with a branch whose layer forms in service."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, bullets, sig, text

import figures
from facts import FORMED, facts, thousands, whole
from part7.carburised import BULK_YIELD
from part8.tube import model


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    before, under = f.tube_course(0.0), f.tube_course(FORMED)
    slowest, quickest = f.tube_course(100000.0), f.tube_course(2000.0)
    alone = f.tube["properties"]
    harder = {formed: f.tube_pressure(formed) for formed in (0.0, FORMED)}
    finer = f.tube["steps"]["damage"] / under["damage"] - 1
    bound = f.tube_bound(FORMED)
    loaded = len([hour for hour in before["hours"] if hour <= 10])
    return [
        "## A boiler tube with a branch {#sec:tube}",
        text(
            "The second part is the tube of Part VII [@cakstins2026g], with the sizes of the",
            "author's thesis [@cakstins2020]. The tube is Ø50.8 mm with a wall of 5.38 mm, the",
            "branch Ø38.1 mm with a wall of 4.06 mm. The gas is outside, and so is the layer of",
            "0.25 mm. The pressure inside is 12.9 MPa, and the cut ends carry the pull of closed",
            f"ends. By symmetry a quarter is modelled, with {thousands(len(model().solid.cells))}",
            "tetrahedra of ten nodes. We ask for the mean creep damage of the layer within 4 mm of",
            "the point on its flank where it is stressed most (@fig:section).",
        ),
        text(
            "Here the stresses differ from place to place, and at the edge of the bores the metal",
            f"yields when the pressure comes, at {BULK_YIELD:.0f} MPa. The layer forms outside at",
            "the same time everywhere. After the pressure has risen in 10 hours, it is steady for",
            "250 000 hours.",
        ),
        text(
            f"The runs have {loaded - 1} time steps for the loading and 20 after it. With twice as",
            f"many of each the damage changes by {sig(abs(100 * finer), 1)} %. Part VII measured",
            "the error of this mesh.",
        ),
        tb.figure(
            figures.tube_section(),
            caption=(
                "The boiler tube in the section across, through the axis of the branch, with the "
                "finite element mesh. Tube Ø50.8 with a wall of 5.38, branch Ø38.1 with a wall of "
                "4.06, all in mm; the branch goes on above the drawing. The layer of 0.25 mm on "
                "the outside is blue. (b) The flank, and the region whose mean damage is asked "
                "for. The faces of the elements are curved, so the surfaces are smooth."
            ),
            label="fig:section",
        ),
        tb.figure(
            figures.tube(f),
            caption=(
                "The layer at the flank of the boiler tube of @fig:section under a steady pressure "
                "of 12.9 MPa at 550 °C. (a) Its mean stress of von Mises. (b) Its mean creep "
                "damage. Solid blue: the layer forms in 2 000 hours, dashed in 20 000, dotted in "
                "100 000."
            ),
            label="fig:tube",
        ),
        bullets(
            "**The order matters as in the wall.** The layer that was there before the load ends "
            f"with a damage of {sig(before['damage'], 2)}. The one that forms in "
            f"{thousands(FORMED)} hours ends with {sig(under['damage'], 2)}, which is "
            f"{sig(f.tube_times_less, 2)} times less. The first starts at "
            f"{before['stress'][8]:.0f} MPa, the second at {under['stress'][8]:.0f} MPa, and "
            "creep hardly moves either.",
            f"**The time it takes hardly matters.** For 2 000 hours the damage is "
            f"{sig(quickest['damage'], 2)}, for 100 000 hours {sig(slowest['damage'], 2)}. A slow "
            "layer is damaged a little more, because plain metal creeps faster until it has "
            "changed.",
            f"**The total form hides it here too.** It gives {sig(f.tube_total['damage'], 2)}. In "
            "@fig:tube a the stress climbs with the modulus while nothing is added to the load.",
            "**A higher pressure.** At 1.3 times the pressure more metal yields. The damage is "
            f"{sig(harder[0.0]['damage'], 2)} if the layer is there before and "
            f"{sig(harder[FORMED]['damage'], 2)} if it forms under load, which is "
            f"{sig(harder[0.0]['damage'] / harder[FORMED]['damage'], 2)} times less.",
            "**One property at a time** (@tbl:one-at-a-time). The modulus and the yield stress do "
            "nothing if they change after the pressure has come: the damage stays at "
            f"{sig(alone['modulus']['damage'], 2)} and {sig(alone['yield stress']['damage'], 2)}, "
            f"against {sig(alone['nothing']['damage'], 2)} without any change.",
            "**What is left when the pressure is off.** The hoop stress of the layer at the flank "
            f"is {whole(under['hoop stress after the pressure is off'])} MPa if it formed under "
            f"load and {whole(before['hoop stress after the pressure is off'])} MPa if it was "
            "there before.",
            "**The bound.** For every creep rate in the wide bands of @tbl:bounds the damage of "
            f"the layer that forms under load is at most {sig(bound['bound'], 2)} by "
            f"{n.name('damage')}. So for no metal in the bands does the mean damage of the region "
            "come near one in this time. But the bound is loose. The worst metal found "
            f"has {sig(bound['worst material found'], 2)}, which is "
            f"{sig(f.tube_excess(FORMED), 2)} times less. The trial is a part of the reason: no "
            "search improved it (Appendix B). Such a search about halved the bound of this tube "
            "in Part VII [@cakstins2026g].",
        ),
    ]
