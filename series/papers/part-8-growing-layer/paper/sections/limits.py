"""Section 9: the limits, and what comes next."""

from __future__ import annotations

from paperkit import Context, bullets, text

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Limits {#sec:limits}",
        bullets(
            "**The rate form is an assumption.** It says that new stiffness forms free of stress, "
            "and that the metal keeps the stress it has. It has not been tested for a carburised "
            "layer. @sec:test says how it could be.",
            "**The hardening follows a law in rates, too.** The theorems for a metal that hardens "
            "need the back stress of @eq:back, and this is an assumption as well. A program that "
            "sets $X = H(t) p$ is outside them if $H$ changes. The numbers of @sec:wall and "
            "@sec:tube have no hardening, and those of @tbl:bars have a yield stress that rises "
            "with the plastic strain.",
            "**Swelling is left out of the numbers.** Carbon takes up room, so the layer wants to "
            "grow and is pressed by the metal below. This lowers the tension in the layer. The "
            f"theorems of @sec:bounds allow for it, if truth and trial have the same swelling. "
            f"{n.name('locked-in')} and {n.name('every-course')} need a swelling that no longer "
            "changes, because a layer that swells while it forms puts energy in. The theorems of "
            "@sec:layer and the numbers leave it out. A swelling of 0.01 % alone would change the "
            f"stress of a thin layer that is held in one direction by about {f.swelling:.0f} MPa.",
            f"**The sharper results are for steady tension.** {n.name('stress')} to "
            f"{n.name('inwards')} are for a section that stays straight under a steady load. The "
            "creep rate of the metal below the layer depends on its stress alone, so the faster "
            "creep of a new metal is left out. That of the layer may also change with time. "
            f"All but {n.name('inwards')} are for a layer that changes all at once over its depth. "
            "For one that grows inwards only the bound on the face is proved, and only with one "
            "modulus for all fibres that stays the same. A layer that grows inwards while its "
            "modulus grows is computed and not proved. The bound on the face is not true "
            "there without a further condition: with a creep rate that is flat just below the mean "
            "stress and steep above it, a face that is not at all times the slowest fibre can "
            "creep more than the plain metal would. The tube shows the behaviour "
            "of the straight section, but there it is computed and not proved.",
            f"**One steady state for every course.** {n.name('every-course')} needs a stress that "
            "stays the same and a strain rate that a movement can produce. The trials that we "
            "computed are for walls. In a solid part the creep strain keeps its volume, which "
            "makes such a trial harder to find.",
            "**The bounds are wide** if the creep rates are open within wide bands (@tbl:bounds), "
            "and most of all for the tube, whose trial was not improved by a search.",
            "**Only growth.** The modulus of elasticity and that of the hardening may not fall. "
            "Damage that softens the metal elastically is not covered, nor is a layer that cracks "
            "or falls off.",
            "**The data of the layer** come from the thesis: one modulus, one creep test and one "
            "ductility. The ratio $E_L \\/ E_B$ counts with the power $n$ at first (@sec:thin), so "
            "the factors between the two histories depend strongly on it.",
            "**The path of the change** between metal and layer, and the growth with the square "
            "root of time, are our choices. The damage hardly depends on the time that the layer "
            "takes.",
            "**No oxide, no cracks, no thinning.** Creep damage is counted by ductility exhaustion "
            "with a ductility that does not depend on the strain rate or on the state of stress.",
            "**Finite element models.** The theorems of @sec:bounds are proved for a body with "
            "finitely many integration points and for small strains. The error of the mesh comes "
            "on top.",
        ),
        text(
            "**Sources not read.** R5 itself. Of the works by Bažant [@bazant1979;",
            "@bazantprasannan1989], Martin, Leckie and Ponter [@martin1966; @leckiemartin1967;",
            "@ponter1974], Hossain and others [@hossain2009] and Nasser and others [@nasser2016]",
            "we read abstracts or later descriptions only. A study by Rafferty and others",
            "[@rafferty2023] reports that the hardness below the oxide depends on the stress that",
            "acts while the steel carburises; we read its abstract. An earlier bound for a",
            "creeping body whose stiffness grows may exist in sources that we did not find.",
        ),
        text(
            "**Next.** The first step is the test of @sec:test. If it confirms the rate form, a",
            "creep test of a bar that was carburised under load would show directly how much later",
            "its layer cracks. On the side of theory, the open question is a sharp version of",
            f"{n.name('lag')} for any body. On the side of computing, it is a search for better",
            "trials when the metal yields and changes at the same time.",
        ),
    ]
