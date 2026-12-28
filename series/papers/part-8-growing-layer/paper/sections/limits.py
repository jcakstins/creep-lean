"""Section 9: limitations and further work."""

from __future__ import annotations

from paperkit import Context, bullets, text

from facts import facts


def section(paper: Context) -> list:
    n = paper.numbered
    f = facts(paper)
    return [
        "## Limitations and further work {#sec:limits}",
        bullets(
            "**Rate form of the elastic law.** It is assumed that new stiffness forms free of "
            "stress and that the existing material retains its stress. The assumption has not "
            "been tested for a carburised layer. An experimental test is proposed in @sec:test.",
            "**Rate form of the hardening law.** The theorems for a hardening material require "
            "the back stress of @eq:back, which is likewise an assumption. A program that "
            "evaluates $X = H(t) p$ is outside their scope if $H$ changes. The numerical "
            "results of @sec:wall and @sec:tube are for a material without hardening, and those "
            "of @tbl:bars for a yield stress that increases with the plastic strain.",
            "**Swelling.** The uptake of carbon increases the volume of the layer, which is "
            "constrained by the bulk. This reduces the tension in the layer and is omitted from "
            "the numerical results. The theorems of @sec:bounds admit swelling if the actual "
            f"and the trial solution have the same swelling. {n.name('locked-in')} and "
            f"{n.name('every-course')} require a swelling that is constant in time, because a "
            "layer that swells while it forms can supply energy. The theorems of @sec:layer and "
            "the numerical results exclude it. A swelling strain of 0.01 % would change the "
            "stress of a thin layer that is constrained in one direction by about "
            f"{f.swelling:.0f} MPa.",
            f"**Steady tension.** {n.name('stress')} to {n.name('inwards')} apply to a section "
            "that remains straight under a steady load. The creep rate of the bulk depends on "
            "its stress alone, so that primary creep of the bulk is excluded. The creep rate of "
            "the layer may also vary with time. All of these results except "
            f"{n.name('inwards')} are for a layer whose properties change simultaneously over "
            "its depth. For a layer that grows inwards only the bound at the surface is proved, "
            "and only for a modulus that is uniform and constant in time. A layer that grows "
            "inwards with an increasing modulus is computed and not proved. The bound at the "
            "surface does not hold in that case without a further condition: if the creep rate "
            "is nearly constant just below the mean stress and increases steeply above it, a "
            "surface fibre that is not at all times the one with the lowest creep rate can "
            "accumulate more creep strain than the uncarburised section. The tube shows the "
            "same behaviour as the straight section, but this is computed and not proved.",
            f"**Steady trial field.** {n.name('every-course')} requires a stress that is "
            "constant in time and a strain rate that is kinematically admissible. The trial "
            "fields computed here are for walls. In a three-dimensional body creep preserves "
            "volume, which makes a suitable trial field more difficult to construct.",
            "**Sharpness of the bounds.** The bounds are wide if the creep rates are uncertain "
            "within wide bands (@tbl:bounds), in particular for the tube, whose trial solution "
            "was not optimised.",
            "**Monotonic growth of the moduli.** The elastic and the hardening modulus do not "
            "decrease. Damage that reduces the elastic stiffness, cracking of the layer and "
            "spallation are not covered.",
            "**Material data of the layer.** The data are taken from [@cakstins2020] and "
            "comprise one modulus, one creep test and one ductility. The initial ratio of the "
            "creep rates depends on $E_L \\/ E_B$ raised to the power $n$ (@sec:thin), so that "
            "the computed factors between the two sequences are sensitive to this ratio.",
            "**Kinetics of the property change.** The variation of the properties between bulk "
            "and layer and the growth with the square root of time are assumptions. The "
            "computed damage depends only weakly on the formation time.",
            "**Oxidation, cracking and loss of section.** These are not modelled. Creep damage is "
            "evaluated by ductility exhaustion with a ductility that is independent of the strain "
            "rate and of the stress state.",
            "**Finite element discretisation.** The theorems of @sec:bounds are proved for a "
            "body with a finite number of integration points and for small strains. The "
            "discretisation error is additional.",
        ),
        text(
            "**Sources not consulted.** The R5 procedure was not available. The works by Bažant",
            "[@bazant1979; @bazantprasannan1989], Martin, Leckie and Ponter [@martin1966;",
            "@leckiemartin1967; @ponter1974], Hossain et al. [@hossain2009] and Nasser et al.",
            "[@nasser2016] were consulted only as abstracts or through later descriptions.",
            "Rafferty et al. [@rafferty2023] report that the hardness below the oxide depends on",
            "the stress acting during carburisation, and only the abstract was available. An",
            "earlier bound for a creeping body with increasing stiffness may exist in sources",
            "that were not identified.",
        ),
        text(
            "**Further work.** The first requirement is the experimental test of @sec:test. If",
            "it supports the rate form, a creep test on a specimen carburised under load would",
            "establish directly the extent to which cracking of the layer is delayed. On the",
            f"theoretical side, a sharp form of {n.name('lag')} for a general body remains open.",
            "On the computational side, improved trial solutions are required for materials that",
            "yield while their properties change.",
        ),
    ]
