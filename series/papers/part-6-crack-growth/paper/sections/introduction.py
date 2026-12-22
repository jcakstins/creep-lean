"""Section 1: the problem, the literature it rests on, and the aim."""

from __future__ import annotations

from paperkit import Context, bullets, steps, text


def section(paper: Context) -> list:
    return [
        "## Introduction {#sec:introduction}",
        "### The problem {#sec:problem}",
        text(
            "High-temperature plant is assessed for creep damage first. When the damage reaches",
            "its limit, a crack is taken to have started. Many components still have useful life",
            "at that point. The assessment then asks how fast the crack grows and how deep it will",
            "be at the end of service [@hughes2019]. The laws of creep crack growth come mostly",
            "from laboratory specimens with one crack, one material and a steady load. Components",
            "differ from these in three ways.",
        ),
        bullets(
            "*The stress changes.* A stress that is set by strain, such as a thermal stress, "
            "relaxes during each dwell at temperature.",
            "*The material changes with depth.* The surface of Type 316H steel in hot carbon "
            "dioxide takes up carbon and becomes hard and brittle.",
            "*Cracks have neighbours.* A brittle surface can crack in many places at once.",
        ),
        text(
            "All three can occur together in the boilers of the UK's advanced gas-cooled reactors,",
            "where many components are made from Type 316H and exposed to carbon dioxide on the",
            "outside [@eatonmckay2022].",
        ),
        "### Background {#sec:background}",
        text(
            "**Creep crack growth.** In material that creeps by a power law, the steady fields of",
            "stress and strain rate at a crack tip have the same shape for every geometry. One",
            "parameter sets their strength. This is $C^*$, the counterpart in creep of the $J$",
            "integral [@rice1968; @webster1994]. Growth rates measured on specimens of different",
            "shapes fall together when plotted against $C^*$, and follow a power of it slightly",
            "below one [@webster1994]. Nikbin, Smith and Webster [@nikbin1986] explained this with",
            "a small zone ahead of the tip that fails when its creep ductility is used up. The",
            "growth rate is then inversely proportional to the ductility. With constants fixed for",
            "a wide range of metals, this gives one approximate law for plane stress and one for",
            "plane strain, 50 times faster [@webster1994]. Zhou et al. [@zhou2020] used the same",
            "family of models for ex-service Type 316H at 550 °C.",
        ),
        text(
            "**Estimates of $C^*$.** For components $C^*$ is commonly estimated from the reference",
            "stress, the creep rate at that stress and the elastic stress intensity factor",
            "[@hughes2019]. For a crack in a large body of power-law material, He and Hutchinson",
            "[@he1981] gave accurate solutions that depend on the creep exponent.",
        ),
        text(
            "**Stress that relaxes.** Just after loading, the field at the tip is elastic. It",
            "relaxes towards the steady field, and its strength $C(t)$ at first falls in inverse",
            "proportion to time [@riedel1980]. Simple interpolations join the early and the steady",
            "value [@webster1994; @hughes2019]. When strain and not load is held, the load relaxes",
            "too. The rest of the structure is elastic and goes on straining the creeping region",
            "as it does so. This is elastic follow-up. It is measured by a factor $Z$, the creep",
            "strain gained over the elastic strain lost [@hughes2019]. In tests with dwells at a",
            "fixed displacement, load and growth rate fall together, and the growth rate at a",
            "given $C^*$ is that of tests under constant load [@webster1994, Section 6.6]. In",
            "Type 316H at 550 °C, cracks have been grown by several millimetres in specimens",
            "loaded by wedges or by the residual stress of a weld [@kapadia2015]. To calculate",
            "such growth, the creep rate must be known throughout the dwell. It depends on",
            "primary creep, on hardening from earlier dwells and on the cast of steel.",
        ),
        text(
            "**Neighbouring cracks.** Cracks side by side shield each other. Katinić et al.",
            "[@katinic2014] computed $C^*$ for two equal, parallel edge cracks in a plate. The",
            "interaction was stronger in creep than in elastic material and grew with the creep",
            "exponent.",
        ),
        text(
            "**Fracture.** A growing crack ends in fracture or collapse. The European procedure",
            "SINTAP/FITNET [@zerbst2007] and R6 judge both with one diagram, from the stress",
            "intensity factor, the toughness, the load and the limit load. Where two materials",
            "differ in strength, the procedure corrects the limit load. It is also safe to use the",
            "weaker material throughout [@zerbst2007, Section 6.11]. A crack that leaves a",
            "hardened surface layer is named as a case in which a running crack can stop",
            "[@zerbst2007, Section 6.9]. How the stress of such a layer enters the stress",
            "intensity factor is not treated there.",
            "New Type 316 steel is tough. Long ageing lowers its toughness, and that of weld metal",
            "more [@huang1995]. In Type 316H creep damage ahead of a crack lowers it most",
            "[@mehmanparast2018].",
        ),
        text(
            "**Carburised Type 316H.** In hot carbon dioxide the steel oxidises, and carbon enters",
            "beneath the oxide and forms carbides at the grain boundaries. The carburised layer is",
            "a fraction of a millimetre deep in the tests used here. It is harder than the bulk",
            "and at moderate stress it slows the creep of the test piece [@eatonmckay2022]. It",
            "is also brittle. In steel carburised before the test, cracks were seen along grain",
            "boundaries of the layer at 0.5 % creep strain, and at 1 % their average depth was",
            "close to that of the layer [@eatonmckay2022]. Biglari and Nikbin [@biglari2015]",
            "combined the diffusion of carbon with a damage model to predict multiple cracking.",
            "In pressurised gas, carbon also enters at the tip of a crack [@zimina2025]. For",
            "assessment, a report of 2014 expects cracks to grow faster where the ductility is",
            "lower, and the higher stress of the layer to matter only while the tip is inside it",
            "[@chevalier2014, Section 8.2]. Cracks have also been assumed to stop near the",
            "depth of the layer, which later tests put in doubt [@chevalier2018].",
        ),
        "### Aim {#sec:aim}",
        text(
            "Growth in these conditions can be calculated case by case, from a creep law, a load",
            "history and a crack geometry. A single calculation does not show what holds in",
            "general. Four questions are asked here.",
        ),
        steps(
            "How far can a crack grow in a relaxation dwell when the creep law is uncertain?",
            "Does a crack that reaches more ductile material stop, or does it only slow down?",
            "How do a brittle layer and neighbouring cracks together set the depth that is "
            "measured in a test?",
            "Once a crack has come through a hard layer, does the layer still affect how the wall "
            "fails?",
        ),
        text(
            "The aim is to answer them with one general model of growth up to fracture, and",
            "then to apply the model to carburised Type 316H. The author's earlier work treats",
            "creep damage in such a layer before it cracks [@cakstins2026c]. The present paper",
            "starts from a crack. @sec:methods defines the model and the methods. @sec:results",
            "derives the general results, @sec:layer applies them to a carburised layer, and",
            "@sec:tests compares them with published tests. @sec:discussion discusses their use",
            "and their limits.",
        ),
    ]
