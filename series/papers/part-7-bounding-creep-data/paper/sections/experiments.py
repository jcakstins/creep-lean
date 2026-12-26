"""Section 6: the band against published tests."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, sig, text

import figures
import schematic
from facts import facts, percent


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    heats = f.tubes[:2]
    among = sum(row["among the tests"] for row in heats)
    held = sum(row["among and inside"] for row in heats)
    outside = sum(row["number"] for row in heats) - among
    outside_in = sum(row["inside the two runs"] for row in heats) - held
    worst_among = max(row["greatest measured over fast run, among"] for row in heats)
    assert held == among - 1
    thick = f.tubes[2]
    checks = f.relaxation["reloaded runs"]
    best, bare = checks["band of the creep tests"], checks["creep before the run left out"]
    return [
        "## Published tests {#sec:tests}",
        text(
            "The theorems start from one assumption about the metal: that a band from simple tests",
            "still holds in another test. This can only be tested. Two sets of published tests",
            "allow it. In both the band was fixed from one kind of test and nothing was fitted to",
            "the other kind. Both structures have one displacement, so two runs bound them, and",
            "the tests check the band rather than the bound of @sec:one.",
        ),
        "### Tubes under internal pressure {#sec:tubes}",
        n.statement(
            "tube",
            """Let a long tube with bore radius $a$ and outer radius $b$ be incompressible and
            without axial strain (@fig:tube). Its hoop strain at the radius $r$ is $(a \\/ r)^2$
            times that at the bore. Its axial stress stays halfway between the other two. This is
            the pull of closed ends, so such a tube does not grow longer. Its creep rate depends
            on $sigma_theta - sigma_r$ alone, and the pressure is $integral_a^b (sigma_theta -
            sigma_r) dif r \\/ r$. So the tube has one displacement, and two runs bound every
            material. For the rate $A sigma^n$ the steady equivalent stress at the bore is""",
            """$display(macron(sigma)_a = sqrt(3) / n thin p thin beta^(2\\/n) / (beta^(2\\/n) -
            1))$ with $beta = b \\/ a$.""",
        ),
        tb.figure(
            schematic.thick_tube(f.thick_ratio, f.thick_exponent),
            caption=(
                "A long tube with closed ends under the pressure $p$. It has the wall of the thick "
                "tubes of N-155, which were 6.35 mm in diameter outside with a wall of 1.22 mm, so "
                f"$b \\/ a = {f.thick_ratio:.2f}$. (a) Section across the tube. (b) Section along "
                "its axis, with the middle and the gas inlet left out. The round wall is cut twice "
                "and shows as two straight walls. The hoop stress $sigma_theta$ acts along the "
                "wall, the radial stress $sigma_r$ through it and the axial stress $sigma_z$ along "
                "the tube. Arrows show tension. (c) The stresses over the pressure, from the bore "
                "($r \\/ a = 1$) to the outside, at the first loading (dashed) and in steady creep "
                f"with $n = {f.thick_exponent:.1f}$ (full). In this form they depend on $b \\/ a$ "
                "and $n$ only, and not on the size of the tube or the pressure. The radial stress "
                "presses. Creep moves the largest hoop stress from the bore to the outside."
            ),
            label="fig:tube",
        ),
        text(
            "NASA tested tubes of two alloys until they failed, and measured how much they had",
            "grown [@gumto1971; @morris1969]. Each tube had a welded plug at one end and an inlet",
            "for the gas at the other. For Haynes 25 the band comes from 40 tests of sheet: a",
            "power law fitted to the rates, and the scatter that takes in every test. For N-155 it",
            "comes from 18 thin tubes. @fig:tubes compares each tube with its slow and its fast",
            "run.",
        ),
        tb.figure(
            figures.tubes(paper.results),
            caption=(
                "Bore strain at failure of each tube, measured, over the strain of its fast run "
                "[@gumto1971; @morris1969]. Each run has the measured size of its tube: about 9.6 "
                "mm in diameter outside and $b \\/ a = 1.15$ for Haynes 25, 6.35 mm and $b \\/ a "
                f"= {f.thick_ratio:.2f}$ for N-155. Below the line at 1 the fast run is safe. The "
                "bars reach down to its slow run. Filled: temperature and stress lie among the "
                "tests that gave the band. Open: the band is extrapolated."
            ),
            label="fig:tubes",
        ),
        text(
            f"Of the {among} tubes of Haynes 25 whose temperature and stress lie among the sheet",
            f"tests, {held} are inside, and one is {percent(worst_among - 1)} % above. Of the",
            f"{outside} others only {outside_in} are inside; the rest crept up to {f.worst_tube}",
            f"times as much as the fast run. Of the {thick['number']} thick tubes of N-155,",
            f"{thick['inside the two runs']} are inside. **Where the band was measured it held.",
            "Where one power law was stretched to lower stress it failed, on the unsafe side.**",
            f"The band is wide: its fast curve is {f.sheet_width} times its slow one.",
        ),
        n.statement(
            "life",
            """Let a life end when the creep strain at a point reaches a limit, which itself lies in
            a known range, and let two runs bound that strain. Then (a) the life lies between that
            of the fast run with the lowest limit and that of the slow run with the highest. (b) If
            the slow run has reached the highest limit of one mechanism before the fast run reaches
            the lowest limit of another, the first comes first in every material. (c) A strain
            measured outside the two runs rejects the band, the geometry, the load or the mechanism,
            and no new fit inside the band can explain it.""",
        ),
        text(
            "By (c) the open points above the line in @fig:tubes are not scatter. They say that",
            "the power law is wrong at low stress.",
        ),
        "### Relaxation of a steel {#sec:relaxation}",
        n.statement(
            "held",
            """A bar is held at a fixed length from the stress $sigma_0$ on, so that
            $sigma = sigma_0 - E (c + a)$ with the creep strain $c$ and the delayed elastic strain
            $a$. Let the creep rate lie between two curves that do not decrease with stress nor
            increase with creep strain, and let $0 <= a <= macron(a)$ with a known rate. Then the
            stress is at least that of the fast run with the delayed strain $macron(a)$, and at most
            that of the slow run whose stress is reduced by all of $macron(a)$. If the stress does
            not rise after a reload, the delayed strain is at most what a creep test shows for the
            same step of stress.""",
        ),
        tb.figure(
            schematic.held_bar(),
            caption=(
                "Relaxation. (a) A bar held at a fixed length creeps, and the creep strain $c$ "
                "and the delayed elastic strain $a$ take over elastic strain. (b) Its stress "
                "falls (sketch)."
            ),
            label="fig:held",
        ),
        text(
            "Ripamonti published creep and relaxation tests of the steel X20Cr13 at 500 °C",
            "[@ripamonti2024]: four creep tests, and two more bars that were loaded to 270 or 300",
            "MPa and held, again and again, 15 runs in all. The band comes from the creep tests",
            f"alone. It has a factor of {f.relaxation['factor of the band']:.1f} either way, and",
            "its delayed strain was measured on the creep bars after unloading. From a relaxation",
            "run only the first stress and the history before it are used.",
        ),
        tb.figure(
            figures.relaxation(paper.results),
            caption=(
                "Four of the 15 relaxation runs of X20Cr13 at 500 °C [@ripamonti2024] with the "
                "limits from creep tests alone (shaded). The stress is the same throughout a bar, "
                "so its size does not matter. Dashed: the lower limit without the delayed elastic "
                "strain."
            ),
            label="fig:relaxation",
        ),
        text(
            f"In the 13 runs after a reload {best['readings inside']} of {best['readings']}",
            "readings are inside the limits, and the largest miss is",
            f"{sig(best['largest miss'], 1)} MPa. Without the delayed strain the bars that were",
            "held at once lost stress faster than any material in the band. That was found first,",
            "and the delayed strain was added for it. The two first loadings leave the limits only",
            "at the very start, below the strain at which the creep tests start. The comparison",
            f"can fail: if the creep before each run is left out, only {bare['readings inside']}",
            "readings are inside.",
        ),
        text(
            "So creep tests under constant load did bound relaxation for this steel, within wide",
            "limits. A test of a structure that two runs do not bound, such as a beam that",
            "stretches and bends, was not found.",
        ),
    ]
