"""Section 3: when the slow run and the fast run bound every material."""

from __future__ import annotations

import tabard as tb
from paperkit import Context, closing, proof, sig, text

import schematic
from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Two runs {#sec:two}",
        text(
            "In this section every point carries one stress, with a positive direction that we",
            "choose. The *slow run* follows the lower curve $g$ of @eq:one-stress at every point",
            "and the *fast run* the upper curve $h$. For a point in tension these are the slowest",
            "and the fastest metal. In compression the creep rate is negative, so there the upper",
            "curve is the metal that creeps more slowly. We ask when the creep strain of every",
            'material in the band lies between $c_i^"slow"$ and $c_i^"fast"$.',
        ),
        "### Structures with one displacement",
        text(
            "In a structure with one displacement $w$ all strains keep one shape: $epsilon_i = b_i",
            "w$ with fixed numbers $b_i >= 0$, not all zero. Their sign is the choice of the",
            "direction at each point. Bars in parallel have $b_i = 1$. A shaft in torsion has",
            "$b_i$ in proportion to the radius, a beam with a fixed neutral axis to the distance",
            "from it, and a long tube of incompressible metal under pressure to $1 \\/ r^2$. Their",
            "redistribution matrix has no negative entry:",
        ),
        tb.equation(
            "R_(i j) = b_i (W_j b_j) / (sum_k W_k b_k^2) >= 0, quad quad W_j = phi_j E_j.",
            label="eq:one-parameter",
        ),
        n.statement(
            "two-runs",
            """Let $R_(i j) >= 0$ for all $i != j$, and let $g_i (dot, t) <= h_i (dot, t)$ be curves
            that do not decrease with stress. Then for every material in the band, at every point
            and instant,""",
            """$display(c_i^"slow" (t) <= c_i (t) <= c_i^"fast" (t).)$""",
            """This holds for every structure with one displacement and $b_i >= 0$, under loads and
            given strains that may vary and reverse. There the displacement lies between those of
            the two runs as well. It also holds for a continuous body with one displacement, without
            a mesh, if the creep rates of the material and of the two runs at a point never differ
            by more than a number $mu$, and $phi b E mu$ has a finite integral over the body.""",
        ),
        proof(
            "Compare a material with the fast run. There are numbers $v_i > 0$ with $sum_j R_(i j)",
            "v_j <= v_i$. For one displacement take $v_i = b_i$, for which both sides are equal by",
            "@eq:one-parameter, or $v_i = 1$ at a point with $b_i = 0$, where the left side is",
            "zero. Every other structure with $R_(i j) >= 0$ is a set of such structures",
            f'({n.name("exactly")}). Put $d_i = (c_i - c_i^"fast") \\/ v_i$, which is zero at',
            "the start. Take an instant at which some $d_i$ is positive and the largest of all. By",
            f"{n.name('mesh')} the stresses differ by",
            end=False,
        ),
        tb.equation(
            'sigma_i - sigma_i^"fast" = E_i (sum_j R_(i j) v_j d_j - v_i d_i) '
            "<= E_i d_i (sum_j R_(i j) v_j - v_i) <= 0,",
            label="eq:two-runs-proof",
        ),
        closing(
            "because $R_(i j) >= 0$ and $d_j <= d_i$. The material has no more stress there than",
            "the fast run, so by the band and the curve, which does not decrease,",
            '$dot(c)_i <= h_i (sigma_i) <= h_i (sigma_i^"fast") = dot(c)_i^"fast"$, and $d_i$ does',
            "not grow. The largest $d_i$ can therefore never rise above zero. The slow run is",
            "compared in the same way. The displacement follows from $K w = Q + sum_i phi_i b_i",
            "E_i (c_i + m_i)$ with $K = sum_i phi_i E_i b_i^2$ and the work $Q$ of the load for $w",
            "= 1$. As $b_i >= 0$, it lies between those of the two runs if the creep strains do.",
        ),
        text(
            "*A continuous body.* There the largest value need not be reached at a point. Let $d$",
            "be the difference of the creep strains of the material and the fast run, $D$ that of",
            "the displacements, and $macron(D) (t) >= 0$ the largest $D$ up to the time $t$. Where",
            "$d > b macron(D)$ the material has less stress than the fast run, so $d$ does not",
            "grow. Hence $d <= b macron(D)$ everywhere. Now take an instant at which $D =",
            "macron(D)$. As $K D$ is the integral of $phi b E d$, and $K$ that of $phi b^2 E$, $d",
            "= b D$ at almost every point where $b > 0$. There the stresses are equal, and $d$",
            "does not grow. So $D$ does not grow at its largest value and never rises above zero.",
            "The number $mu$ is needed for the rate of $D$, which is the integral of the rate of",
            "$d$.",
        ),
        text(
            'The two runs also limit the stress. It lies between $sigma_i^"slow" - E_i Delta_i$',
            'and $sigma_i^"fast" + E_i Delta_i$, with the difference $Delta_i = c_i^"fast" -',
            'c_i^"slow"$ of the creep strains of the two runs. This difference can be large, and',
            "then the limits are wide.",
        ),
        text(
            "The theorem is about the creep strain. Damage adds up the size of the creep rate, so",
            "it also grows while a point creeps back. Everything fast is then not always the worst",
            "case. Take two equal bars that are joined at both ends and carry no load. A given",
            "strain pulls the first and pushes the second, and their stresses relax by creep at",
            "$a_1$ and $a_2$ times the stress. In the end the first bar has crept by $2 a_1 \\/",
            "(a_1 + a_2)$ times its elastic strain at the start. So it has more damage beside a",
            "slow bar than beside a fast one. Everything fast is the worst case where no stress is",
            "negative:",
        ),
        n.statement(
            "two-runs-damage",
            """Take a structure with one displacement and $b_i >= 0$, under a load and given strains
            that do not change with time. Let the curves $g_i <= h_i$ not decrease with stress and
            be zero at zero stress, and let no stress be negative at the start. Then no stress is
            ever negative in any material in the band. Let $c_i$ be the equivalent creep strain, so
            that the damage grows at the rate $abs(dot(c)_i) \\/ epsilon_(f,i)$. If the ductility is
            never below $epsilon_(f,i)^min > 0$, the damage is at most that of the fast run with
            this ductility:""",
            """$display(omega_i (T) <= (c_i^"fast" (T)) / epsilon_(f,i)^min.)$""",
            f"""With a constant ductility $epsilon_(f,i)$ the damage is at least $c_i^"slow" (T)
            \\/ epsilon_(f,i)$. Both limits hold in every structure of {n.name("two-runs")}, under
            any load, at a point whose creep rate is never negative.""",
        ),
        proof(
            "Follow the total compression $N = sum phi_i b_i thin abs(sigma_i)$ over the points",
            "with $sigma_i < 0$, with 1 in place of $b_i$ where $b_i = 0$. It is zero at the",
            "start. Under a steady load $dot(sigma)_i = E_i (b_i dot(w) - dot(c)_i)$ with $K",
            "dot(w) = sum_j phi_j b_j E_j dot(c)_j$ and $K = sum_j phi_j E_j b_j^2$. $N$ changes",
            "with the points that are *pushed*: those with $sigma_i < 0$, and those with $sigma_i",
            "= 0$ whose stress is falling. Let $A$ and $L$ be the parts of the two sums from these",
            "points. They creep backwards or not at all, so $A <= 0$, and the others do not creep",
            "backwards, so $K dot(w) >= A$. Therefore $dot(N) <= A - L dot(w) <= A (1 - L \\/ K)",
            "<= 0$, and $N$ stays zero. So $dot(c)_i >= 0$ everywhere, and the damage is at most",
            "$integral_0^T dot(c)_i dif t \\/",
            f"epsilon_(f,i)^min = c_i (T) \\/ epsilon_(f,i)^min$, and by {n.name('two-runs')} $c_i",
            '(T) <= c_i^"fast" (T)$. The lower limit follows in the same way.',
        ),
        "### Every other structure",
        n.statement(
            "exactly",
            """Let a positive direction be chosen at each point. Two runs bound every material, for
            every load, every given strain and every band of curves that do not decrease with
            stress, if and only if $R_(i j) >= 0$ for all $i != j$ in these directions. Such
            directions can be chosen if and only if the points fall into groups, each of which is a
            structure with one displacement, independent of the others.""",
        ),
        n.statement(
            "slower",
            """Let $R_(i j) < 0$ in the chosen directions, for two points $i != j$. Take a creep law
            that increases with stress, has a continuous slope and is zero at zero stress, and a
            constant load that stresses $j$ in its positive direction. Let two materials follow the
            law everywhere, except that the second creeps faster at $j$ by a constant factor. For
            some time after loading the *slower* material has more creep strain at $i$, in the
            positive direction. No beam section with fibres at three or more depths that can stretch
            and bend is bounded by two runs, whatever directions are chosen.""",
        ),
        proof(
            "*A slower material can creep more.* Both materials start at the same stresses. At the",
            "start the rate of the stress at $i$ differs by $E_i R_(i j) (dot(c)'_j - dot(c)_j) <",
            "0$, where the prime marks the faster material. So the stress at $i$ is lower in the",
            "faster material just after the start. The law increases with stress, so its creep",
            f"strain falls behind there. This is the first part of {n.name('slower')}, and it",
            f"shows that in {n.name('exactly')} the condition is necessary.",
            head=f"Proof of {n.name('exactly')} and {n.name('slower')}.",
            end=False,
        ),
        text(
            "*The form of the structure.* Let $R_(i j) >= 0$ for all $i != j$. Also $R_(i i) >=",
            f"0$, as $R$ is a symmetric projection ({n.name('mesh')}). Put two points in one group",
            "if $R_(i j) > 0$. This is the same for $R_(j i)$, and it carries on from pair to",
            "pair, because $R_(i k) = sum_l R_(i l) R_(l k) >= R_(i j) R_(j k)$. As $R R = R$,",
            "every column $x$ of $R$ has $R x = x$. Take two columns $x$ and $y$ of one group.",
            "They are positive in the group and zero outside it. Let $lambda$ be the least of $x_k",
            "\\/ y_k$ in the group. Then $z = x - lambda y >= 0$ is zero at some point $k$ of the",
            "group, and $0 = z_k = sum_l R_(k l) z_l$ with $R_(k l) > 0$ makes $z$ zero",
            "everywhere. A point with $R_(i i) = 0$ has a column of zeros and is a group of its",
            "own, with $b_i = 0$. So all columns of a group are multiples of one column $b$, and",
            "by the symmetry $R_(i j)$ has the form of @eq:one-parameter. This is a known fact",
            "about non-negative projections [@flor1969]. On the other hand each group with this",
            f"form is bounded by two runs, by the proof of {n.name('two-runs')}. So the condition",
            "is also sufficient.",
        ),
        closing(
            "*The section.* Let $y_i$ be the depth from the centroid of the stiffness, so that",
            "$sum_i W_i y_i = 0$. The strains that fit together are $1$ and $y$, and $R_(i j) =",
            "W_j (1 \\/ W + y_i y_j \\/ I)$ with $W = sum_k W_k$ and $I = sum_k W_k y_k^2$. In a",
            "group with one displacement $R_(i i) R_(j j) = R_(i j) R_(j i)$. Here the difference",
            "of the two sides is $W_i W_j (y_i - y_j)^2 \\/ (W I)$. So fibres at different depths",
            "are in different groups, and $y_i y_j = - I \\/ W$ for them. For three depths this",
            "gives $y_1 (y_2 - y_3) = 0$, so $y_1 = 0$, which contradicts $y_1 y_2 = - I \\/ W$.",
        ),
        text(
            "The test needs the elastic stiffness only, so it can be made before any creep run. In",
            "a solid every point carries several stresses, and we have no such test. @sec:fe",
            "shows that materials beyond the fast run exist there too.",
        ),
        "### An example by hand {#sec:fibres}",
        text(
            "Let three equal fibres at the depths $y = 1, 0, -1$ carry the mean stress $sigma_N$",
            "in tension without a moment, and let fibre 3 creep $k < 1$ times as fast as the",
            "others (@fig:fibres). Balance of force and moment gives the stresses $(1 + x, 1 - 2",
            "x, 1 + x) sigma_N$. In the steady state the three creep rates lie on a straight line,",
            "as the section stays flat. For a creep rate in proportion to $sigma^n$ this reads",
        ),
        tb.figure(
            schematic.three_fibres(0.5),
            caption=(
                "Three equal fibres under a tension $N$, joined by end plates that stay flat and "
                "may turn. Fibre 3 creeps at half the rate of the others at the same stress. "
                "Shown is the steady state in linear creep, over the values that all three have "
                "when they creep alike: fibre 1, which is unchanged, creeps 9 % more."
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
            as when all three creep alike. For $n = 1$ it has more creep strain than then at every
            instant after loading, and its stress tends to $6 \\/ (5 + k)$ times $sigma_N$.""",
        ),
        text(
            f"For $k = 1\\/2$ the excess is {f.fibre(1, 0.5)} % for $n = 1$ and {f.fibre(10, 0.5)}",
            f"% for $n = 10$; for $k = 0$ it is {f.fibre(1, 0.0)} and {f.fibre(10, 0.0)} %. The",
            "slow fibre holds the section back on its side, the section turns, and the far side is",
            "stretched more. The fast run is not the worst case. In a section of six fibres with",
            "some bending and data within a factor of 2, the worst material that we found has",
            f"{sig(f.least, 2)} times the strain of the fast run at the least stressed face",
            "(@tbl:close).",
        ),
    ]
