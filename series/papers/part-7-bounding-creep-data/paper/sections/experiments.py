"""Section 8: the band against published tests."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, sig, text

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
    past = f.relaxation["a steel with the past of the bars"]
    growing = past["runs with a part still growing at the reload"]
    below, over = past["furthest beyond the limits, fast and slow edge"]
    assert over < 1e-6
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
            """Let a long tube with bore radius $a$ and outer radius $b > a$ (@fig:tube) have one
            modulus, no axial strain and no thermal strain, be incompressible in elastic strain and
            in creep, and creep along the deviator of its stress. Its hoop strain at the radius $r$
            is $(a \\/ r)^2$ times that at the bore. Its axial stress stays halfway between the
            other two. This gives the pull of closed ends, so such a tube does not grow longer. The
            pressure is $integral_a^b (sigma_theta - sigma_r) dif r \\/ r$, and the equivalent
            stress is $sqrt(3) \\/ 2$ times the size of $sigma_theta - sigma_r$. Let the uniaxial
            curves of the band not decrease with stress and be zero at zero stress, and let the
            creep rates be bounded. Then the tube is a body with one displacement, and two runs
            bound the hoop creep strain and the hoop strain of every material, under any pressure.
            As in @sec:two they follow the curves with their sign: where the hoop stress is below
            the radial stress, the fast run takes the slower metal. For the rate $A sigma^n$ with $n
            > 0$ the steady equivalent stress at the bore is""",
            """$display(macron(sigma)_a = sqrt(3) / n thin p thin beta^(2\\/n) / (beta^(2\\/n) -
            1))$ with $beta = b \\/ a$.""",
        ),
        proof(
            "Without a change of volume and axial strain the radial displacement $u$ obeys $dif u",
            "\\/ dif r + u \\/ r = 0$, so $u$ falls with $1 \\/ r$ and the hoop strain $u \\/ r$",
            "with $1 \\/ r^2$. Equilibrium is $r thin dif sigma_r \\/ dif r = sigma_theta -",
            "sigma_r$. Its integral from $sigma_r = -p$ at the bore to $sigma_r = 0$ outside is",
            "the pressure. Let $d = sigma_z - (sigma_r + sigma_theta) \\/ 2$. The axial elastic",
            "strain is $d \\/ E$ and the axial creep rate is $d$ times a number that is not",
            "negative. Their sum is zero, so $d$ is zero at the start and can only move towards",
            "zero. Hence $d = 0$, and the von Mises stress is $sqrt(3)\\/2 thin abs(Delta)$ with",
            "$Delta = sigma_theta - sigma_r$. The elastic hoop strain is $3 Delta \\/ (4 E)$, and",
            "the hoop creep rate is $sqrt(3)\\/2$ times the uniaxial rate at the von Mises stress,",
            "with the sign of $Delta$. So each radius is a point with the one stress $Delta$ and",
            f"$b = 1 \\/ r^2$, and {n.name('two-runs')} applies. As $2 pi r sigma_z = dif (pi r^2",
            "sigma_r) \\/ dif r$, the axial force in the wall is $pi a^2 p$, the pull on the",
            "closed ends. In the steady state the creep rate has the shape $1 \\/ r^2$, so $Delta",
            "= D r^(-2\\/n)$. The pressure $n \\/ 2 thin D (a^(-2\\/n) - b^(-2\\/n))$ gives $D$,",
            "and $sqrt(3)\\/2 thin D a^(-2\\/n)$ is the stated stress.",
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
            measured outside the two runs shows that one of the assumptions is wrong: the band, the
            geometry, the elastic moduli, the load, the start or the mechanism. No new fit inside
            the band can explain it.""",
        ),
        proof(
            'Let $c$ be the creep strain of a material and $L$ its limit, so that $c^"slow" <= c',
            '<= c^"fast"$ and $L_min <= L <= L_max$. (a) When the slow run has reached $L_max$,',
            'then $c >= c^"slow" >= L_max >= L$. When the material has reached $L$, then $c^"fast"',
            ">= c >= L >= L_min$. (b) At the time when the slow run reaches the highest limit of",
            "the first mechanism, the first has come by (a). The fast run has not reached the",
            "lowest limit of the second, so by (a) the second has not come. (c) Every material",
            "that meets the assumptions is inside the two runs.",
        ),
        text(
            "By (c) the open points above the line in @fig:tubes are not scatter. They say that",
            "the power law is wrong at low stress, if the tubes, their moduli, their load, their",
            "start and the mechanism are as assumed.",
        ),
        "### Relaxation of a steel {#sec:relaxation}",
        n.statement(
            "held",
            """A bar is held at a fixed length from the stress $sigma_0$ on, so that $sigma =
            sigma_0 - E (c + a)$ with the creep strain $c$ and the delayed elastic strain $a$ since
            then. Let the creep rate lie between two curves that do not decrease with stress nor
            increase with creep strain. Let $a <= macron(a)$, and let the rate of $a$ be at most
            that of $macron(a)$. As the stress falls, delayed strain may come back. Let $a >= - j
            (sigma_m - sigma)$, where $sigma_m >= sigma_0$ is the highest stress that the bar has
            had and $j >= 0$ may change with time. Let the fast run have the delayed strain
            $macron(a)$, and let the slow run creep under the stress $sigma_0 - E (c^"slow" +
            macron(a))$. Then""",
            """$display(sigma_0 - E (c^"fast" + macron(a)) <= sigma <= sigma_0 - E thin (c^"slow" -
            j (sigma_m - sigma_0)) / (1 + E j).)$""",
            """Let the delayed strain be a sum of parts, each of which tends to $J_k >= 0$ times the
            stress with a time constant $tau_k > 0$, and let the stress not rise. Then $a$ stays
            above that limit with $j = sum_k J_k (1 - e^(-t \\/ tau_k))$, the delayed strain of a
            creep test for each unit of stress. Let the bar also have rested at the stress $sigma_r$
            before it was loaded to $sigma_0$, so long that no part was still growing. Then $a$ and
            its rate are at most $macron(a) = j (sigma_0 - sigma_r)$ and its rate, what a creep test
            shows for the same step of stress.""",
        ),
        proof(
            '*The lower limit.* Take an instant at which $c + a$ is greater than $c^"fast" +',
            "macron(a)$. The bar then has less stress than the fast run, and as $a <= macron(a)$",
            "it has more creep strain. So it creeps no faster, and its delayed strain grows no",
            "faster. The excess cannot grow, and it starts from zero, so there is none. *The upper",
            'limit.* Take an instant at which $c < c^"slow"$. Then the stress is at least $sigma_0',
            '- E (c^"slow" + macron(a))$, under which the slow run creeps. So the bar creeps no',
            'more slowly than the slow run, and in the same way $c >= c^"slow"$ at all times. So',
            '$sigma = sigma_0 - E (c + a) <= sigma_0 - E c^"slow" + E j (sigma_m - sigma)$. Solve',
            "this for $sigma$. *What comes back.* At the start part $k$ is some $z_0 <= J_k",
            "sigma_m$, as the bar has had no higher stress. Up to the time $t$ the stress is at",
            "least $sigma = sigma (t)$. So the part is at least what it would be under this stress",
            "all the time, $J_k sigma + (z_0 - J_k sigma) e^(-t \\/ tau_k)$, and has lost at most",
            "$(z_0 - J_k sigma) (1 - e^(-t \\/ tau_k)) <= J_k (1 - e^(-t \\/ tau_k)) (sigma_m -",
            "sigma)$. *What is added.* Since the reload part $k$ has gained $y$. It moves at the",
            "rate $z \\/ tau_k$, where $z = J_k (sigma - sigma_r) - q - y$ is what it lacks and $q",
            ">= 0$ is what it still had to lose at the reload. As $sigma <= sigma_0$, $dot(y) <=",
            "(J_k (sigma_0 - sigma_r) - y) \\/ tau_k$, so $y <= J_k (sigma_0 - sigma_r) (1 - e^(-t",
            "\\/ tau_k))$. As the stress does not rise, $dot(z) <= - z \\/ tau_k$, so $z <= J_k",
            "(sigma_0 - sigma_r) e^(-t \\/ tau_k)$, which limits the rate.",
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
            f"alone. It has a factor of {f.relaxation['factor of the band']:.1f} either way. The",
            "delayed strain was measured on the creep bars after unloading, and we take the",
            "largest of the four. It is known for 40 hours and taken as constant after that. From",
            "a relaxation run only the first stress and the history before it are used. Some bars",
            "were held under the first stress for hours before the length was fixed. Then",
            "$macron(a)$ counts from the reload, and what it had reached when the length was fixed",
            "is taken off, because the limit on its rate holds from the reload on. In a first",
            "loading we count the delayed strain as creep, because the creep curves contain it.",
            f"{n.name('held')} does not cover this. It is an assumption.",
        ),
        tb.figure(
            figures.relaxation(paper.results),
            caption=(
                "Four of the 15 relaxation runs of X20Cr13 at 500 °C [@ripamonti2024] with the "
                f"limits of {n.name('held')} from creep tests alone (shaded). The stress is the "
                "same throughout a bar, so its size does not matter. Dashed: the lower limit "
                "without the delayed elastic strain."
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
            f"One condition of {n.name('held')} is not met in every run. By a fit of such parts",
            "to the mean delayed strain, some slow part was still growing at the reload in",
            f"{growing} of the 13 runs, left over from the first loading.",
            "It hardly matters: a calculated bar with this history that creeps",
            "on the fast edge of the band is never more than",
            f"{sig(below, 1)} MPa below the lower limit. One on the slow edge stays below the",
            "upper limit.",
        ),
        text(
            "So creep tests under constant load did bound relaxation for this steel, within wide",
            "limits. A test of a structure that two runs do not bound, such as a beam that",
            "stretches and bends, was not found.",
        ),
    ]
