"""Section 1: the question, what is claimed and what is already known."""

from __future__ import annotations

from paperkit import Context, bullets, steps, text

from facts import facts, span


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    slow = f.isolated(0.2)
    return [
        "## Introduction {#sec:introduction}",
        text(
            "Parts I to V of this series stop when damage reaches one. A component does not stop",
            "there. It goes on with a crack, and the assessment then asks how deep the crack will",
            "be. This part asks that question of a general model first. The stress may relax, the",
            "ductility may change with depth, and other cracks may be near. The results are then",
            "applied to a carburised layer on Type 316H, where all three can happen at once, and",
            "compared with tests.",
        ),
        text("**What is claimed.** None of these was found stated in the sources read."),
        steps(
            "*A bound on growth in a dwell without a creep law.* The growth load of a dwell is at "
            "most $(Z sigma_0^2 \\/ 2 E)^q T^(1 - q)$, whatever the creep law "
            f"({n.name('any-law')}). The transient at the crack tip adds a fixed amount "
            f"({n.name('transient')}). For Norton creep the growth has a greatest value over all "
            f"creep coefficients ({n.name('worst')}).",
            "*Slowing is not arrest.* A crack stops only if its growth rate falls to zero with "
            f"depth. A higher ductility below a layer slows it by a factor ({n.name('arrest')}). "
            "The shape of a measured growth curve shows whether the growth rate rises or falls "
            f"with depth ({n.name('shape')}).",
            "*The ductility of a layer does not decide how much of it is used up when the crack "
            f"has crossed* ({n.name('used')}).",
            "*Close neighbours take over from depth.* Equal cracks closer than about eight times "
            "their depth have a $C^*$ set by their spacing (@sec:driving, computed). At the "
            "crack spacing of the tests a crack 0.2 mm deep and alone would grow "
            f"{span(slow)} times faster than one in the row.",
            "*The tests.* For layers of 0.14 mm the depth of the deepest crack rises in a straight "
            "line with the growth load. A brittle layer and close neighbours together explain "
            "this, "
            "and neither does alone (@sec:tests, observed).",
        ),
        text("**What is already known.**"),
        bullets(
            "*The growth law.* Creep crack growth is correlated with a power of $C^*$, and the "
            "rate is taken as inversely proportional to creep ductility [@nikbin1986; "
            "@zhou2020]. $C^*$ is estimated from a reference stress and its creep rate, and for "
            "relaxing loads from $C(t)$ [@hughes2019].",
            "*The transient.* After an elastic start the crack-tip field is stronger than the "
            "steady one and decays in inverse proportion to time [@riedel1980].",
            "*Separation.* Integrating a growth law by separating depth from load is standard "
            f"practice. {n.name('separation')} states it for any history and any profile of "
            "material.",
            "*The carburised layer.* An internal report of 2014 expects creep crack growth to "
            "rise as ductility falls, notes that the relation may not hold for a carburised grain "
            "boundary, and expects the layer to matter for the stress only while the crack is "
            "inside it [@chevalier2014, Section 8.2]. An internal report of 2018 records that "
            "cracks had been assumed to stop near the carburised depth, and that newer tests "
            "challenge this [@chevalier2018].",
        ),
        text(
            "New here means not found in the sources that could be read for this work. R5 and R6",
            "themselves were not available. Interaction between two or a few cracks in creep is a",
            "studied subject and was not reviewed in full.",
        ),
    ]
