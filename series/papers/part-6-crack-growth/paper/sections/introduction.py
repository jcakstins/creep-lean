"""Section 1: background, literature, objectives and contributions."""

from __future__ import annotations

from paperkit import Context, bullets, steps, text


def section(paper: Context) -> list:
    n = paper.numbered
    dwell = f"{n.name('any-law')} and {n.name('transient')}"
    return [
        "## Introduction {#sec:introduction}",
        "### Background {#sec:problem}",
        text(
            "The assessment of high-temperature plant considers creep damage first. When the",
            "damage reaches its limit, a crack is assumed to have initiated. Many components",
            "retain useful life at this point, and the assessment then addresses the rate of crack",
            "growth and the crack depth at the end of service [@hughes2019]. The laws of creep",
            "crack growth are derived mostly from laboratory specimens with a single crack, a",
            "single material and a steady load. Components in service differ from these in three",
            "respects.",
        ),
        bullets(
            "*Varying stress.* A stress that is controlled by strain, such as a thermal stress, "
            "relaxes during each dwell at temperature.",
            "*Material variation with depth.* The surface of Type 316H steel is carburised in "
            "carbon dioxide at high temperature and becomes hard and brittle.",
            "*Multiple cracks.* A brittle surface layer can crack at many locations "
            "simultaneously.",
        ),
        text(
            "All three can occur together in the boilers of the UK's advanced gas-cooled reactors",
            "(AGRs), in which many components are made from Type 316H steel and are exposed to",
            "carbon dioxide on the outside [@eatonmckay2022].",
        ),
        "### Previous work {#sec:background}",
        text(
            "**Creep crack growth.** In a material that creeps according to a power law, the",
            "steady-state fields of stress and strain rate at a crack tip have the same form for",
            "every geometry, and a single parameter determines their amplitude. This parameter is",
            "$C^*$, the counterpart in creep of the $J$ integral [@rice1968; @webster1994]. Growth",
            "rates measured on specimens of different geometries correlate with $C^*$ and follow a",
            "power of it slightly below one [@webster1994]. Nikbin, Smith and Webster",
            "[@nikbin1986] explained this by a small zone ahead of the tip that fails when its",
            "creep ductility is exhausted. The growth rate is then inversely proportional to the",
            "ductility. With constants fixed for a wide range of metallic materials, this gives",
            "one approximate law for plane stress and one for plane strain, which is 50 times",
            "faster [@webster1994]. Zhou et al. [@zhou2020] applied the same family of models to",
            "ex-service Type 316H steel at 550 °C.",
        ),
        text(
            "**Estimates of $C^*$.** For components $C^*$ is commonly estimated from the reference",
            "stress, the creep rate at this stress and the elastic stress intensity factor",
            "[@hughes2019]. For a crack in a large body of power-law material, He and Hutchinson",
            "[@he1981] gave accurate solutions that depend on the creep exponent.",
        ),
        text(
            "**Relaxing stress.** Immediately after loading the crack-tip field is elastic. It",
            "relaxes towards the steady-state field, and its amplitude $C(t)$ initially decreases",
            "in inverse proportion to time [@riedel1980]. Simple interpolations connect the",
            "short-time and the steady-state value [@webster1994; @hughes2019]. When strain and",
            "not load is held constant, the load relaxes as well. The remainder of the structure",
            "is elastic and continues to strain the creeping region during this relaxation. The",
            "effect is termed elastic follow-up and is quantified by a factor $Z$, the ratio of",
            "the creep strain gained to the elastic strain lost [@hughes2019]. In tests with",
            "dwells at constant displacement, load and growth rate decrease together, and the",
            "growth rate at a given $C^*$ is that of tests under constant load [@webster1994,",
            "Section 6.6]. In Type 316H steel at 550 °C, cracks have been grown by several",
            "millimetres in specimens loaded by wedges or by the residual stress of a weld",
            "[@kapadia2015]. The calculation of such growth requires the creep rate throughout the",
            "dwell, which depends on primary creep, on hardening from previous dwells and on the",
            "cast of steel.",
        ),
        text(
            "**Interacting cracks.** Parallel cracks shield each other. Katinić et al.",
            "[@katinic2014] computed $C^*$ for two equal, parallel edge cracks in a plate. The",
            "interaction was stronger in creep than in elastic material and increased with the",
            "creep exponent.",
        ),
        text(
            "**Fracture.** Crack growth ends in fracture or plastic collapse. The European",
            "procedure SINTAP/FITNET [@zerbst2007] and R6 assess both with a single diagram, on",
            "the basis of the stress intensity factor, the toughness, the load and the limit load.",
            "If two materials differ in strength, the procedure corrects the limit load. It also",
            "regards the use of the weaker material throughout as conservative [@zerbst2007,",
            "Section 6.11]. A crack that leaves a hardened surface layer is named as a case in",
            "which a running crack can arrest [@zerbst2007, Section 6.9]. The contribution of the",
            "stress of such a layer to the stress intensity factor is not treated there. New Type",
            "316 steel has a high toughness. Long-term ageing reduces this toughness, and that of",
            "weld metal to a greater extent [@huang1995]. In Type 316H steel the largest reduction",
            "is caused by creep damage ahead of a crack [@mehmanparast2018].",
        ),
        text(
            "**Carburised Type 316H steel.** In carbon dioxide at high temperature the steel",
            "oxidises, and carbon enters beneath the oxide and forms carbides at the grain",
            "boundaries. The carburised layer is a fraction of a millimetre deep in the tests",
            "considered here. It is harder than the bulk, and at moderate stress it reduces the",
            "creep rate of the specimen [@eatonmckay2022]. It is also brittle. In steel carburised",
            "before testing, cracks were observed along grain boundaries of the layer at a creep",
            "strain of 0.5 %, and at 1 % their average depth was close to that of the layer",
            "[@eatonmckay2022]. Biglari and Nikbin [@biglari2015] combined the diffusion of carbon",
            "with a damage model to predict multiple cracking. In pressurised gas, carbon also",
            "enters at the tip of a crack [@zimina2025]. For assessment, a report of 2014 expects",
            "cracks to grow faster where the ductility is lower, and the higher stress of the",
            "layer to have an effect only while the tip is within the layer [@chevalier2014,",
            "Section 8.2]. Cracks have also been assumed to arrest near the depth of the layer,",
            "which later tests put in doubt [@chevalier2018].",
        ),
        "### Objectives and contributions {#sec:aim}",
        text(
            "Growth under these conditions can be calculated for an individual case from a creep",
            "law, a load history and a crack geometry. A single calculation does not establish",
            "which results are general. The objective of the present work is a general model of",
            "crack growth up to fracture and its application to carburised Type 316H steel. The",
            "growth rate is taken as proportional to $(C^*)^q$ with a constant exponent $q$",
            "(@eq:law), and the growth load is the integral over time of the creep power to the",
            "power $q$ (@eq:load). Four aspects are examined.",
        ),
        steps(
            f"""*Growth in a relaxation dwell.* The growth load is estimated without a creep law.
            {paper.claim("dwell-bound", see=dwell)}""",
            f"""*Growth into more ductile material.* The effect of a step in ductility is
            determined. {paper.claim("arrest", see=n.name("arrest"))} A sufficient condition for
            arrest is also derived.""",
            "*Combined effect of a brittle layer and neighbouring cracks.* Their influence on the "
            "crack depth measured in a test is determined by comparison with published tests "
            "(@sec:tests).",
            "*Fracture after penetration of a hard layer.* The remaining influence of the layer "
            "on the failure of the wall is determined (@sec:strong).",
        ),
        text(
            "Creep damage in such a layer before cracking was treated in [@cakstins2026c]. The",
            "present work starts from an existing crack. @sec:methods defines the model and the",
            "methods. @sec:results derives the general results, @sec:layer applies them to a",
            "carburised layer, and @sec:tests compares them with published tests. @sec:discussion",
            "discusses the implications for assessment and the limitations.",
        ),
        "### Formal verification",
        text(
            "The numbered results are derived in the text and proved in Lean 4, a proof assistant",
            "[@demoura2021], with the library Mathlib [@mathlib2020]. The statement and its proof",
            "are written in a formal language, and every step is checked by a small, fixed",
            "program. This guards against errors of algebra and against unstated conditions. What",
            "is not proved in Lean is named in Appendix A. The formulas are also checked by",
            "computer algebra, and the solvers are tested against them. The verification concerns",
            "the model and not the material: whether the model describes the steel can only be",
            "established by tests. The proofs were generated by an AI model, as described in",
            "@sec:ai.",
        ),
    ]
