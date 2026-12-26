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
            "The *slow run* follows the lower curve $g$ at every point and the *fast run* the",
            "upper curve $h$. In this section every point carries one stress. We ask when the",
            "creep",
            'strain of every material in the band lies between $c_i^"slow"$ and $c_i^"fast"$.',
        ),
        "### Structures with one displacement",
        text(
            "In a structure with one displacement $w$ all strains keep one shape: $epsilon_i = b_i",
            "w$ with fixed numbers $b_i$, taken as positive by the choice of the direction at each",
            "point. Bars in parallel have $b_i = 1$. A shaft in torsion has $b_i$ in proportion to",
            "the radius, a beam with a fixed neutral axis to the depth, and a long tube of",
            "incompressible metal under pressure to $1 \\/ r^2$. Their redistribution matrix has",
            "no negative entry:",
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
            """This holds for every structure with one displacement, under loads and thermal strains
            that may vary and reverse. There the displacement lies between those of the two runs as
            well. It also holds for a continuous body with one displacement, without a mesh.""",
        ),
        proof(
            "Compare a material with the fast run. There is a strain field $v_i > 0$ that fits",
            "together, so that $sum_j R_(i j) v_j = v_i$. Put",
            '$d_i = (c_i - c_i^"fast") \\/ v_i$, which is zero at the start. Take an instant at',
            "which some $d_i$ is positive and the largest of all. By @sec:model the stresses",
            "differ by",
            end=False,
        ),
        tb.equation(
            'sigma_i - sigma_i^"fast" = E_i (sum_j R_(i j) v_j d_j - v_i d_i) '
            "<= E_i d_i (sum_j R_(i j) v_j - v_i) = 0,"
        ),
        closing(
            "because $R_(i j) >= 0$ and $d_j <= d_i$. The material has no more stress there than",
            "the fast run, so by the band and the monotone curve",
            '$dot(c)_i <= h_i (sigma_i) <= h_i (sigma_i^"fast") = dot(c)_i^"fast"$, and $d_i$ does',
            "not grow. The largest $d_i$ can therefore never rise above zero. The slow run is",
            "compared in the same way. For a continuous body the largest value need not be reached",
            "at a point, and the Lean proof works with a record over time instead.",
        ),
        text(
            "The two runs also give limits on the stress, but wide ones: the elastic stress of the",
            "difference of their creep strains, which grows with time.",
        ),
        "### Every other structure",
        n.statement(
            "exactly",
            """Two runs bound every material, for every load and every band of monotone curves, if
            and only if a positive direction can be chosen at each point so that $R_(i j) >= 0$ for
            all $i != j$. This is so if and only if the points fall into groups, each of which is a
            structure with one displacement, independent of the others.""",
        ),
        n.statement(
            "slower",
            """Let $R_(i j) < 0$. Take any increasing, smooth creep law, a constant load that
            stresses $j$, and two materials that follow the law everywhere, except that the second
            creeps faster at $j$ by any factor. For some time after loading the *slower* material
            has more creep strain at $i$. No beam section with fibres at three or more depths that
            can stretch and bend is bounded by two runs.""",
        ),
        proof(
            "Both materials start at the same stresses. The rate of the stress at $i$ differs by",
            "$E_i R_(i j) (dot(c)'_j - dot(c)_j) < 0$, where the prime marks the faster material.",
            "So the stress at $i$ is lower in the faster material just after the start, and its",
            f"creep strain falls behind there. This is {n.name('slower')}, and it shows that",
            f"non-negative entries are necessary in {n.name('exactly')}. They are sufficient by",
            f"{n.name('two-runs')}. For the form of the structure, $R$ is a projection, symmetric",
            "for the elastic energy, without negative entries. Such a matrix is a set of separate",
            "blocks of the form of @eq:one-parameter, a fact known from the theory of non-negative",
            "matrices [@flor1969].",
            head="Proof of both.",
        ),
        text(
            "The test needs the elastic stiffness only, so it can be made before any creep run. In",
            "a solid every point carries several stresses, and there is no such test. @sec:fe",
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
            """In the steady state fibre 1 creeps $(1 + x)^n > 1$ times as fast as when all three
            creep alike, for every $n >= 1$ and $0 <= k < 1$. For $n = 1$ this holds from the start
            of creep on, and the stress of fibre 1 rises to $6 \\/ (5 + k)$ times $sigma_N$.""",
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
