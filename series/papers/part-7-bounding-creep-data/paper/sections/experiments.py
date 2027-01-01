"""Section 8: comparison of the band with published tests."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, proof, sig, text

import figures
import schematic
from facts import facts, percent, upper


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
        "## Comparison with published tests {#sec:tests}",
        text(
            "The theorems assume that a scatter band derived from one type of test remains valid",
            "under other test conditions. This assumption concerns the material and can only be",
            "examined by experiment. Two sets of published tests are suitable for this purpose. In",
            "both cases the band was derived from one type of test, and no parameter was fitted to",
            "the other type. Both structures have a single displacement, so that two solutions",
            "bound their response. The tests therefore examine the band and not the bound of",
            "@sec:one.",
        ),
        "### Tubes under internal pressure {#sec:tubes}",
        text(
            "The internal pressure is $p$, and $sigma_theta$, $sigma_r$ and $sigma_z$ are the",
            "hoop, radial and axial stress of the tube (@fig:tube).",
        ),
        n.statement(
            "tube",
            """Let a long tube with bore radius $a$ and outer radius $b > a$ (@fig:tube) have one
            modulus, no axial strain and no thermal strain, be incompressible in elastic strain and
            in creep, and creep along the deviator of its stress. Its hoop strain at the radius $r$
            is $(a \\/ r)^2$ times that at the bore. Its axial stress is always the mean of the
            other two. This gives the axial force of closed ends, so such a tube does not elongate.
            The pressure is $integral_a^b (sigma_theta - sigma_r) dif r \\/ r$, and the equivalent
            stress is $sqrt(3) \\/ 2$ times the magnitude of $sigma_theta - sigma_r$. Let the
            uniaxial curves of the band not decrease with stress and be zero at zero stress, and let
            the creep rates be bounded. Then the tube is a body with a single displacement, and the
            two solutions bound the hoop creep strain and the hoop strain of every material, under
            any pressure. As in @sec:two they follow the curves with their sign: where the hoop
            stress is below the radial stress, the fast solution takes the lower creep rate. For the
            rate $A sigma^n$ with $n > 0$ the steady-state equivalent stress at the bore is""",
            """$display(macron(sigma)_a = sqrt(3) / n thin p thin beta^(2\\/n) / (beta^(2\\/n) -
            1))$ with $beta = b \\/ a$.""",
        ),
        proof(
            "Without a change of volume and axial strain the radial displacement $u$ satisfies",
            "$dif u \\/ dif r + u \\/ r = 0$, so $u$ is proportional to $1 \\/ r$ and the hoop",
            "strain $u \\/ r$ to $1 \\/ r^2$. Equilibrium is $r thin dif sigma_r \\/ dif r =",
            "sigma_theta - sigma_r$. Its integral from $sigma_r = -p$ at the bore to $sigma_r = 0$",
            "at the outer surface is the pressure. Let $d = sigma_z - (sigma_r + sigma_theta) \\/",
            "2$. The axial elastic strain is $d \\/ E$ and the axial creep rate is $d$ times a",
            "number that is not negative. The sum of the two strains is zero, so $d$ is zero",
            "initially and can only move towards zero. Hence $d = 0$, and the von Mises stress is",
            "$sqrt(3)\\/2 thin abs(Delta)$ with $Delta = sigma_theta - sigma_r$. The elastic hoop",
            "strain is $3 Delta \\/ (4 E)$, and the hoop creep rate is $sqrt(3)\\/2$ times the",
            "uniaxial rate at the von Mises stress, with the sign of $Delta$. So each radius is a",
            "point with the single stress $Delta$ and $b = 1 \\/ r^2$, and",
            f"{n.name('two-runs')} applies. As $2 pi r sigma_z = dif (pi r^2 sigma_r) \\/ dif r$,",
            "the axial force in the wall is $pi a^2 p$, the force on the closed ends. In the",
            "steady state the creep rate is proportional to $1 \\/ r^2$, so $Delta = D",
            "r^(-2\\/n)$. The pressure $n \\/ 2 thin D (a^(-2\\/n) - b^(-2\\/n))$ gives $D$, and",
            "$sqrt(3)\\/2 thin D a^(-2\\/n)$ is the stated stress.",
        ),
        tb.figure(
            schematic.thick_tube(f.thick_ratio, f.thick_exponent),
            caption=(
                "Long tube with closed ends under the pressure $p$. The wall is that of the thick "
                "N-155 tubes, with an outer diameter of 6.35 mm and a wall thickness of 1.22 mm, "
                f"so that $b \\/ a = {f.thick_ratio:.2f}$. (a) Cross-section. (b) Longitudinal "
                "section, with the central part and the gas inlet omitted. The hoop stress "
                "$sigma_theta$ acts along the circumference, the radial stress $sigma_r$ through "
                "the wall and the axial stress $sigma_z$ along the tube. Arrows indicate tension. "
                "(c) Stresses normalised by the pressure, from the bore ($r \\/ a = 1$) to the "
                "outer surface, at first loading (dashed) and in steady-state creep with $n = "
                f"{f.thick_exponent:.1f}$ (solid). In this form they depend on $b \\/ a$ and $n$ "
                "only, and not on the size of the tube or the pressure. The radial stress is "
                "compressive. Creep moves the location of the largest hoop stress from the bore to "
                "the outer surface."
            ),
            label="fig:tube",
            place="top",
        ),
        text(
            "NASA tested tubes of two alloys to failure and measured the increase of their",
            "diameter [@gumto1971; @morris1969]. Each tube had a welded plug at one end and a gas",
            "inlet at the other. For Haynes 25 the band is derived from 40 tests of sheet: a power",
            "law fitted to the creep rates, with a scatter that includes every test. For N-155 it",
            "is derived from 18 thin tubes. In @fig:tubes each tube is compared with its slow and",
            "its fast solution.",
        ),
        tb.figure(
            figures.tubes(paper.results),
            caption=(
                "Measured bore strain at failure of each tube, normalised by the strain of its "
                "fast solution [@gumto1971; @morris1969]. Each solution is for the measured size "
                "of the tube: an outer diameter of about 9.6 mm and $b \\/ a = 1.15$ for Haynes "
                f"25, and 6.35 mm and $b \\/ a = {f.thick_ratio:.2f}$ for N-155. Below the line at "
                "1 the fast solution is conservative. The lower ends of the bars mark the slow "
                "solution. Filled symbols: temperature and stress within the range of the tests "
                "from which the band was derived. Open symbols: extrapolated band."
            ),
            label="fig:tubes",
        ),
        text(
            f"Of the {among} Haynes 25 tubes whose temperature and stress lie within the range",
            f"of the sheet tests, {held} lie between the two solutions, and one is",
            f"{percent(worst_among - 1)} % above. Of the {outside} others only {outside_in} lie",
            f"between them; the remainder reached up to {f.worst_tube} times the strain of the",
            f"fast solution. All {thick['number']} thick N-155 tubes are outside the range of",
            f"the tests of thin tubes. Of these, {thick['inside the two runs']} lie between the",
            f"two solutions, and {thick['above the fast run']} are up to",
            f"{percent(thick['greatest measured over fast run'] - 1)} % above. **Within the",
            "range of the tests from which it was derived the band is confirmed, with one",
            "exception. The extrapolation of a single power law to lower stress is not",
            "confirmed, and the error is non-conservative.** The band of Haynes 25 is wide: its",
            f"upper curve is {f.sheet_width} times its lower curve. For N-155 the factor is",
            f"{f.thin_tube_width}.",
        ),
        n.statement(
            "life",
            """Let a life end when the creep strain at a point reaches a limit, which itself lies in
            a known range, and let the two solutions bound that strain. Then (a) the life lies
            between that of the fast solution with the lowest limit and that of the slow solution
            with the highest. (b) If the slow solution has reached the highest limit of one
            mechanism before the fast solution reaches the lowest limit of another, the first
            mechanism occurs first in every material. (c) A strain measured outside the two
            solutions by more than the error of the measurement shows that one of the assumptions is
            wrong: the band, the geometry, the elastic moduli, the load, the initial state or the
            mechanism. No new fit inside the band can explain it.""",
        ),
        proof(
            'Let $c$ be the creep strain of a material and $L$ its limit, so that $c^"slow" <= c',
            '<= c^"fast"$ and $L_min <= L <= L_max$. (a) When the slow solution has reached',
            '$L_max$, then $c >= c^"slow" >= L_max >= L$. When the material has reached $L$, then',
            '$c^"fast" >= c >= L >= L_min$. (b) At the time when the slow solution reaches the',
            "highest limit of the first mechanism, the first mechanism has occurred by (a). The",
            "fast solution has not reached the lowest limit of the second, so by (a) the second",
            "has not occurred. (c) Every material that meets the assumptions lies between the two",
            "solutions.",
        ),
        text(
            "By (c) the open symbols above the line in @fig:tubes cannot be attributed to",
            "scatter within the band, if the error of the measurement is smaller than their",
            "distance from the line. They show that the extrapolated band is not valid there, if",
            "the tubes, their moduli, their load, their initial state and the mechanism are as",
            "assumed. Whether the power law or the width of the scatter is the cause is not",
            "determined.",
        ),
        "### Stress relaxation of X20Cr13 steel {#sec:relaxation}",
        n.statement(
            "held",
            """A bar is held at a fixed length from the stress $sigma_0$ on, so that $sigma =
            sigma_0 - E (c + a)$ with the creep strain $c$ and the delayed elastic strain $a$ since
            then. Let the creep rate lie between two curves that do not decrease with stress nor
            increase with creep strain. Let $a <= macron(a)$, and let the rate of $a$ be at most
            that of $macron(a)$. As the stress decreases, delayed strain may be recovered. Let $a >=
            - j (sigma_m - sigma)$, where $sigma_m >= sigma_0$ is the highest stress that the bar
            has had and $j >= 0$ may change with time. Let the fast solution have the delayed strain
            $macron(a)$, and let the slow solution creep under the stress $sigma_0 - E (c^"slow" +
            macron(a))$. Then""",
            """$display(sigma_0 - E (c^"fast" + macron(a)) <= sigma <= sigma_0 - E thin (c^"slow" -
            j (sigma_m - sigma_0)) / (1 + E j).)$""",
            """Let the delayed strain be a sum of parts, each of which tends to $J_k >= 0$ times the
            stress with a time constant $tau_k > 0$, and let the stress not increase. Then $a$ stays
            above that limit with $j = sum_k J_k (1 - e^(-t \\/ tau_k))$, the delayed strain of a
            creep test for each unit of stress. Let the bar also have been held at the stress
            $sigma_r$ before it was loaded to $sigma_0$, so long that no part was still increasing.
            Then $a$ and its rate are at most $macron(a) = j (sigma_0 - sigma_r)$ and its rate, as
            measured in a creep test for the same step of stress.""",
        ),
        proof(
            '*Lower limit.* Consider a time at which $c + a$ is greater than $c^"fast" +',
            "macron(a)$. The bar then has less stress than the fast solution, and as $a <=",
            "macron(a)$ it has more creep strain. So its creep rate is not higher, and its delayed",
            "strain does not increase faster. The excess cannot increase, and it is zero",
            "initially, so there is none. *Upper limit.* Consider a time at which $c <",
            'c^"slow"$. Then the stress is at least $sigma_0 - E (c^"slow" + macron(a))$, under',
            "which the slow solution creeps. So the creep rate of the bar is not lower than that",
            'of the slow solution, and in the same way $c >= c^"slow"$ at all times. So $sigma =',
            'sigma_0 - E (c + a) <= sigma_0 - E c^"slow" + E j (sigma_m - sigma)$, which is solved',
            "for $sigma$. *Recovered strain.* Initially part $k$ is some $z_0 <= J_k sigma_m$, as",
            "the bar has had no higher stress. Up to the time $t$ the stress is at least $sigma =",
            "sigma (t)$. So the part is at least what it would be under this stress all the time,",
            "$J_k sigma + (z_0 - J_k sigma) e^(-t \\/ tau_k)$, and has decreased by at most $(z_0",
            "- J_k sigma) (1 - e^(-t \\/ tau_k)) <= J_k (1 - e^(-t \\/ tau_k)) (sigma_m - sigma)$.",
            "*Added strain.* Let $y$ be the increase of part $k$ since the reloading. Its rate is",
            "$z \\/ tau_k$, where $z = J_k (sigma - sigma_r) - q - y$ is its distance from the",
            "limiting value and $q >= 0$ is the decrease still outstanding at the reloading. As",
            "$sigma <= sigma_0$, $dot(y) <= (J_k (sigma_0 - sigma_r) - y) \\/ tau_k$, so $y <= J_k",
            "(sigma_0 - sigma_r) (1 - e^(-t \\/ tau_k))$. As the stress does not increase,",
            "$dot(z) <= - z \\/ tau_k$, so $z <= J_k (sigma_0 - sigma_r) e^(-t \\/ tau_k)$, which",
            "limits the rate.",
        ),
        tb.figure(
            schematic.held_bar(),
            caption=(
                "Stress relaxation (schematic). (a) Bar held at a fixed length, in which the creep "
                "strain $c$ and the delayed elastic strain $a$ replace elastic strain. (b) Stress "
                "against time."
            ),
            label="fig:held",
        ),
        text(
            "Ripamonti published creep and relaxation tests of the steel X20Cr13 at 500 °C",
            "[@ripamonti2024]: four creep tests, and tests of two further bars that were",
            "repeatedly loaded to 270 or 300 MPa and held at a fixed length, 15 relaxation tests",
            "in all. The band is derived from the creep tests alone and extends by a factor of",
            f"{f.relaxation['factor of the band']:.1f} above and below its middle. The delayed",
            "strain was measured on the creep specimens after unloading, and the largest of the",
            "four values is used. It is known for 40 hours and is taken as constant thereafter.",
            "Of each relaxation test only the initial stress and the preceding history are used.",
            "Some bars were held under the initial stress for hours before the length was fixed.",
            "In these cases $macron(a)$ is counted from the reloading, and the value reached when",
            "the length was fixed is subtracted, because the limit on its rate holds from the",
            "reloading on. In a first loading the delayed strain is counted as creep, because it",
            f"is contained in the creep curves. {n.name('held')} does not cover this, and it is an",
            "assumption.",
        ),
        tb.figure(
            figures.relaxation(paper.results),
            caption=(
                "Four of the 15 relaxation tests of X20Cr13 at 500 °C [@ripamonti2024] and the "
                f"limits of {n.name('held')} derived from creep tests alone (shaded). The stress "
                "is uniform in the bar, so the result does not depend on its size. Dashed: lower "
                "limit without the delayed elastic strain."
            ),
            label="fig:relaxation",
        ),
        text(
            f"In the 13 tests after a reloading, {best['readings inside']} of {best['readings']}",
            "readings lie within the limits, and the largest deviation is",
            f"{sig(best['largest miss'], 1)} MPa. If the delayed strain is neglected, the stress",
            "of the bars whose length was fixed immediately decreased faster than for any material",
            "in the band. This was found first, and the delayed strain was introduced as a",
            "consequence. The two first loadings deviate from the limits only at the very",
            "beginning, below the strain at which the creep tests start. The comparison is able to",
            "reject the model: if the creep before each test is neglected, only",
            f"{bare['readings inside']} readings lie within the limits.",
        ),
        text(
            f"One condition of {n.name('held')} is not met in every test. According to a fit of",
            "such parts to the mean delayed strain, a slow part was still increasing at the",
            f"reloading in {growing} of the 13 tests, as a result of the first loading. Its effect",
            "is small: the calculated stress of a bar with this history and the highest creep rate",
            f"of the band is never more than {upper(below, 1)} MPa below the lower limit. For the",
            "lowest creep rate it remains below the upper limit.",
        ),
        text(
            "For this steel, creep tests under constant load therefore bounded the relaxation,",
            "within wide limits and except for the readings outside them. No published test was",
            "identified of a structure for which two solutions do not provide a bound, such as a",
            "beam that is free to extend and bend.",
        ),
    ]
