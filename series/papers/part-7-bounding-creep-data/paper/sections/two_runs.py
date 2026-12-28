"""Section 3: the bounds from the solutions for the slowest and the fastest creep data."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, closing, proof, sig, text

import schematic
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Bounds from two solutions {#sec:two}",
        text(
            "In this section the stress state at each point is described by a single scalar",
            "stress, for which a positive direction is chosen. The *slow solution* follows the",
            "lower curve $g$ of @eq:one-stress at every point and the *fast solution* the upper",
            "curve $h$. At a point in tension these correspond to the lowest and the highest creep",
            "rate. In compression the creep rate is negative, so that the upper curve corresponds",
            "to the lowest magnitude of the creep rate. The conditions are established under which",
            'the creep strain of every material in the band lies between $c_i^"slow"$ and',
            '$c_i^"fast"$.',
        ),
        "### Structures with a single displacement",
        text(
            "In a structure with a single displacement $w$ the distribution of the strains is",
            "fixed: $epsilon_i = b_i w$ with constants $b_i >= 0$ that are not all zero. Their",
            "sign is determined by the choice of the positive direction at each point. For bars in",
            "parallel $b_i = 1$. For a shaft in torsion $b_i$ is proportional to the radius, for a",
            "beam with a fixed neutral axis to the distance from this axis, and for a long tube of",
            "incompressible material under pressure to $1 \\/ r^2$. The redistribution matrix of",
            "such a structure has no negative entry:",
        ),
        tb.equation(
            "R_(i j) = b_i (W_j b_j) / (sum_k W_k b_k^2) >= 0, quad quad W_j = phi_j E_j.",
            label="eq:one-parameter",
        ),
        n.statement(
            "two-runs",
            """Let $R_(i j) >= 0$ for all $i != j$, and let $g_i (dot, t) <= h_i (dot, t)$ be curves
            that do not decrease with stress. Then for every material in the band, at every point
            and time,""",
            """$display(c_i^"slow" (t) <= c_i (t) <= c_i^"fast" (t).)$""",
            """This holds for every structure with a single displacement and $b_i >= 0$, under loads
            and prescribed strains that may vary and reverse. For such a structure the displacement
            also lies between those of the two solutions. The result also holds for a continuous
            body with a single displacement if the creep rates of the material and of the two
            solutions at a point never differ by more than a number $mu$, and $phi b E mu$ has a
            finite integral over the body.""",
        ),
        proof(
            "A material is compared with the fast solution. There are numbers $v_i > 0$ with",
            "$sum_j R_(i j) v_j <= v_i$. For a single displacement let $v_i = b_i$, for which both",
            "sides are equal by @eq:one-parameter, or $v_i = 1$ at a point with $b_i = 0$, where",
            "the left side is zero. Every other structure with $R_(i j) >= 0$ is a set of such",
            f'structures ({n.name("exactly")}). Let $d_i = (c_i - c_i^"fast") \\/ v_i$, which is',
            "zero initially. Consider a time at which some $d_i$ is positive and the largest of",
            f"all. By {n.name('mesh')} the stresses differ by",
            end=False,
        ),
        tb.equation(
            'sigma_i - sigma_i^"fast" = E_i (sum_j R_(i j) v_j d_j - v_i d_i) '
            "<= E_i d_i (sum_j R_(i j) v_j - v_i) <= 0,",
            label="eq:two-runs-proof",
        ),
        closing(
            "because $R_(i j) >= 0$ and $d_j <= d_i$. The stress of the material at this point",
            "does not exceed that of the fast solution, so by the band and the curve, which does",
            'not decrease, $dot(c)_i <= h_i (sigma_i) <= h_i (sigma_i^"fast") = dot(c)_i^"fast"$,',
            "and $d_i$ does not increase. The largest $d_i$ can therefore never become positive.",
            "The comparison with the slow solution is analogous. The displacement follows from $K",
            "w = Q + sum_i phi_i b_i E_i (c_i + m_i)$ with $K = sum_i phi_i E_i b_i^2$ and the",
            "work $Q$ of the load for $w = 1$. As $b_i >= 0$, it lies between those of the two",
            "solutions if the creep strains do.",
        ),
        text(
            "*Continuous body.* In a continuous body the largest value need not be attained at a",
            "point. Let $d$ be the difference of the creep strains of the material and the fast",
            "solution, $D$ that of the displacements, and $macron(D) (t) >= 0$ the largest $D$ up",
            "to the time $t$. Where $d > b macron(D)$ the stress of the material is lower than",
            "that of the fast solution, so $d$ does not increase. Hence $d <= b macron(D)$",
            "everywhere. Consider a time at which $D = macron(D)$. As $K D$ is the integral of",
            "$phi b E d$, and $K$ that of $phi b^2 E$, $d = b D$ at almost every point where $b >",
            "0$. There the stresses are equal, and $d$ does not increase. So $D$ does not increase",
            "at its largest value and never becomes positive. The number $mu$ is required for the",
            "rate of $D$, which is the integral of the rate of $d$.",
        ),
        text(
            'The two solutions also bound the stress, which lies between $sigma_i^"slow" - E_i',
            'Delta_i$ and $sigma_i^"fast" + E_i Delta_i$, with the difference $Delta_i =',
            'c_i^"fast" - c_i^"slow"$ of the creep strains of the two solutions. If this',
            "difference is large, the limits are wide.",
        ),
        text(
            "The theorem concerns the creep strain. Damage is the integral of the magnitude of the",
            "creep rate, and it therefore also increases while the creep strain at a point",
            "decreases. The highest creep rates throughout the structure are then not necessarily",
            "the most adverse case. Consider two equal bars that are joined at both ends and carry",
            "no load. A prescribed strain places the first in tension and the second in",
            "compression, and their stresses relax by creep at rates of $a_1$ and $a_2$ times the",
            "stress. The creep strain of the first bar tends to $2 a_1 \\/ (a_1 + a_2)$ times its",
            "initial elastic strain. The damage of the first bar is therefore larger if the second",
            "bar creeps slowly than if it creeps fast. The highest creep rates are the most",
            "adverse case where no stress is negative:",
        ),
        n.statement(
            "two-runs-damage",
            """Let a structure have a single displacement and $b_i >= 0$, under a load and
            prescribed strains that do not change with time. Let the curves $g_i <= h_i$ not
            decrease with stress and be zero at zero stress, and let no stress be negative
            initially. Then no stress is negative at any time in any material in the band. Let $c_i$
            be the equivalent creep strain, so that the damage increases at the rate $abs(dot(c)_i)
            \\/ epsilon_(f,i)$. If the ductility is never below $epsilon_(f,i)^min > 0$, the damage
            is at most that of the fast solution with this ductility:""",
            """$display(omega_i (T) <= (c_i^"fast" (T)) / epsilon_(f,i)^min.)$""",
            f"""With a constant ductility $epsilon_(f,i)$ the damage is at least $c_i^"slow" (T)
            \\/ epsilon_(f,i)$. Both limits hold in every structure of {n.name("two-runs")}, under
            any load, at a point whose creep rate is never negative.""",
        ),
        proof(
            "Let $N = sum phi_i b_i thin abs(sigma_i)$ be the total compression over the points",
            "with $sigma_i < 0$, with 1 in place of $b_i$ where $b_i = 0$. It is zero initially.",
            "Under a steady load $dot(sigma)_i = E_i (b_i dot(w) - dot(c)_i)$ with $K dot(w) =",
            "sum_j phi_j b_j E_j dot(c)_j$ and $K = sum_j phi_j E_j b_j^2$. $N$ changes with the",
            "*compressed* points: those with $sigma_i < 0$, and those with $sigma_i = 0$ whose",
            "stress is decreasing. Let $A$ and $L$ be the parts of the two sums from these points.",
            "Their creep rates are negative or zero, so $A <= 0$, and those of the other points",
            "are not negative, so $K dot(w) >= A$. Therefore $dot(N) <= A - L dot(w) <= A (1 - L",
            "\\/ K) <= 0$, and $N$ remains zero. Hence $dot(c)_i >= 0$ everywhere, and the damage",
            "is at most $integral_0^T dot(c)_i dif t \\/",
            f"epsilon_(f,i)^min = c_i (T) \\/ epsilon_(f,i)^min$, and by {n.name('two-runs')} $c_i",
            '(T) <= c_i^"fast" (T)$. The lower limit follows analogously.',
        ),
        "### General structures with one stress at each point",
        n.statement(
            "exactly",
            """Let a positive direction be chosen at each point. The two solutions bound the creep
            strain of every material, for every load, every prescribed strain and every band of
            curves that do not decrease with stress, if and only if $R_(i j) >= 0$ for all $i != j$
            in these directions. Such directions can be chosen if and only if the points fall into
            groups, each of which is a structure with a single displacement, independent of the
            others.""",
        ),
        n.statement(
            "slower",
            """Let $R_(i j) < 0$ in the chosen directions, for two points $i != j$. Let a creep law
            increase with stress, have a continuous slope and be zero at zero stress, and let a
            constant load produce a stress at $j$ in its positive direction. Let two materials
            follow the law
            everywhere, except that the second creeps faster at $j$ by a constant factor. For some
            time after loading the material that creeps *more slowly* has the larger creep strain at
            $i$, in the positive direction. For a beam section with fibres at three or more depths
            that is free to extend and bend, the two solutions do not bound the creep strain of
            every material, whatever directions are chosen.""",
        ),
        proof(
            "*Effect of a slower creep rate.* Both materials start at the same stresses. Initially",
            "the rate of the stress at $i$ differs by $E_i R_(i j) (dot(c)'_j - dot(c)_j) < 0$,",
            "where the prime denotes the faster material. The stress at $i$ is therefore lower in",
            "the faster material immediately after the start. The law increases with stress, so",
            "its creep strain at $i$ is then smaller. This is the first part of",
            f"{n.name('slower')}, and it shows that in {n.name('exactly')} the condition is",
            "necessary.",
            head=f"Proof of {n.name('exactly')} and {n.name('slower')}.",
            end=False,
        ),
        text(
            "*Form of the structure.* Let $R_(i j) >= 0$ for all $i != j$. Also $R_(i i) >= 0$, as",
            f"$R$ is a symmetric projection ({n.name('mesh')}). Two points are assigned to one",
            "group if $R_(i j) > 0$. This is equivalent to $R_(j i) > 0$, and the relation is",
            "transitive, because $R_(i k) = sum_l R_(i l) R_(l k) >= R_(i j) R_(j k)$. As $R R =",
            "R$, every column $x$ of $R$ satisfies $R x = x$. Let $x$ and $y$ be two columns of",
            "one group. They are positive in the group and zero outside it. Let $lambda$ be the",
            "smallest of $x_k \\/ y_k$ in the group. Then $z = x - lambda y >= 0$ is zero at some",
            "point $k$ of the group, and $0 = z_k = sum_l R_(k l) z_l$ with $R_(k l) > 0$ makes",
            "$z$ zero everywhere. A point with $R_(i i) = 0$ has a column of zeros and forms a",
            "group of its own, with $b_i = 0$. So all columns of a group are multiples of one",
            "column $b$, and by the symmetry $R_(i j)$ has the form of @eq:one-parameter. This is",
            "a known property of non-negative projections [@flor1969]. Conversely, for each group",
            "with this form the two solutions bound the creep strain, by the proof of",
            f"{n.name('two-runs')}. So the condition is also sufficient.",
        ),
        closing(
            "*Beam section.* Let $y_i$ be the depth from the centroid of the stiffness, so that",
            "$sum_i W_i y_i = 0$. The compatible strain distributions are $1$ and $y$, and $R_(i",
            "j) = W_j (1 \\/ W + y_i y_j \\/ I)$ with $W = sum_k W_k$ and $I = sum_k W_k y_k^2$.",
            "In a group with a single displacement $R_(i i) R_(j j) = R_(i j) R_(j i)$. Here the",
            "difference of the two sides is $W_i W_j (y_i - y_j)^2 \\/ (W I)$. So fibres at",
            "different depths are in different groups, and $y_i y_j = - I \\/ W$ for them. For",
            "three depths this gives $y_1 (y_2 - y_3) = 0$, so $y_1 = 0$, which contradicts $y_1",
            "y_2 = - I \\/ W$.",
        ),
        text(
            "The condition involves only the elastic stiffness and can therefore be evaluated",
            "before any creep analysis. In a solid each point carries several stress components,",
            "and no such condition is available. The results in @sec:fe show that solids also",
            "admit materials whose response exceeds that of the fast solution.",
        ),
        "### Example of three fibres {#sec:fibres}",
        text(
            "Three equal fibres at the depths $y = 1, 0, -1$ carry the mean stress $sigma_N$ in",
            "tension without a moment, and the creep rate of fibre 3 is $k < 1$ times that of the",
            "others at equal stress (@fig:fibres). Equilibrium of force and moment gives the",
            "stresses $(1 + x, 1 - 2 x, 1 + x) sigma_N$. Since the section remains plane, the",
            "three creep rates at steady state lie on a straight line. For a creep rate",
            "proportional to $sigma^n$ this gives",
        ),
        tb.figure(
            schematic.three_fibres(0.5),
            caption=(
                "Three equal fibres at the spacing $b$ under a tension $N$, joined by end plates "
                "that remain plane "
                "and are free to rotate. At equal stress fibre 3 creeps at half the rate of the "
                "others. (a) Geometry. (b) Creep rate and (c) stress at steady state in linear "
                "creep, normalised by the values $dot(epsilon)_N$ and $sigma_N$ for three fibres "
                "with equal creep rates. The "
                "creep rate of fibre 1, whose material is unchanged, is higher by 9 %."
            ),
            label="fig:fibres",
        ),
        tb.equation(
            "(1 + k) (1 + x)^n = 2 (1 - 2 x)^n quad ==> quad "
            "x = (q - 1) / (1 + 2 q), quad q = (2 / (1 + k))^(1\\/n) > 1.",
            label="eq:fibres",
        ),
        n.statement(
            "fibres",
            """Let fibre 3 creep $k$ times as fast as the others, $0 <= k < 1$. In the steady state
            of the creep law $A sigma^n$ with $n > 0$ fibre 1 creeps $(1 + x)^n > 1$ times as fast
            as for three fibres with equal creep rates. For $n = 1$ its creep strain is larger than
            in that case at every time after loading, and its stress tends to $6 \\/ (5 + k)$ times
            $sigma_N$.""",
        ),
        text(
            f"For $k = 1\\/2$ the increase is {f.fibre(1, 0.5)} % for $n = 1$ and",
            f"{f.fibre(10, 0.5)} % for $n = 10$. For $k = 0$ it is {f.fibre(1, 0.0)} % and",
            f"{f.fibre(10, 0.0)} %. The slow fibre restrains the section on its side, the section",
            "rotates, and the strain on the opposite side increases. The fast solution is not the",
            "most adverse case. For a section of six fibres with some bending and data within a",
            "factor of 2, the most adverse material found has",
            f"{sig(f.least, 2)} times the strain of the fast solution at the least stressed face",
            "(@tbl:close).",
        ),
    ]
